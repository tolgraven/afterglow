'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const http = require('node:http');
const path = require('node:path');

const [repository, bundle, playwright] = process.argv.slice(2);
const {createWorker, launchOwned} = require(path.join(repository, 'resources/devices/push-display/worker.cjs'));
const {chromium} = require(playwright);
const proof = __dirname;
const replay = JSON.parse(fs.readFileSync(path.join(proof, 'replay.json'), 'utf8'));
const staticRoot = path.join(repository, 'resources');
const contentTypes = {'.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css', '.json': 'application/json',
                      '.woff2': 'font/woff2', '.png': 'image/png', '.svg': 'image/svg+xml'};
const server = http.createServer((request, response) => {
  const url = new URL(request.url, 'http://127.0.0.1');
  const filename = url.pathname === '/push-display' ? path.join(staticRoot, 'studio/index.html')
    : url.pathname === '/studio/js/main.js' ? bundle
    : url.pathname.startsWith('/studio/') ? path.resolve(staticRoot, `.${url.pathname}`) : null;
  if (!filename || (filename !== bundle && !filename.startsWith(`${staticRoot}/studio/`)) ||
      !fs.existsSync(filename) || !fs.statSync(filename).isFile()) {
    response.writeHead(404).end();
    return;
  }
  response.setHeader('content-type', contentTypes[path.extname(filename)] || 'application/octet-stream');
  fs.createReadStream(filename).pipe(response);
});

server.listen(0, '127.0.0.1', async () => {
  let worker;
  try {
    const origin = `http://127.0.0.1:${server.address().port}`;
    let page;
    const errors = [];
    worker = await createWorker({url: `${origin}/push-display`, executablePath: '/usr/bin/chromium', noSandbox: true,
                                 startupTimeoutMs: 15000, captureTimeoutMs: 7000, sceneStartupTimeoutMs: 40000}, async options => {
      const browser = await launchOwned(chromium, options);
      return {close: browser.close, async newContext(settings) {
        const context = await browser.newContext(settings);
        await context.route('**/*', route => new URL(route.request().url()).origin === origin ? route.continue() : route.abort());
        context.on('page', opened => {
          page = opened;
          page.on('pageerror', error => errors.push(error.message));
          page.on('response', response => {if (response.status() >= 400) errors.push(`${response.status()} ${response.url()}`);});
        });
        return context;
      }};
    });
    const results = [];
    for (const state of replay.states) {
      for (const mode of ['parameters', 'room']) {
        const selector = mode === 'room' ? '.push-room-parameter' : '.push-parameter';
        const capture = await worker.capture(state[mode]);
        const dom = await page.locator(selector).evaluateAll(cols => cols.map(el => ({
          index: Number(el.dataset.encoder), empty: el.classList.contains('empty'), touched: el.classList.contains('touched'),
          label: el.querySelector('.push-room-parameter-label,.push-parameter-label')?.textContent?.trim(),
          component: el.querySelector('.push-room-parameter-component,.push-component')?.textContent?.trim(),
          value: el.querySelector('.push-room-parameter-value,.push-axis-reading')?.textContent?.trim(),
          x: el.getBoundingClientRect().left
        })));
        assert.equal(dom.length, 8, `${mode} ${state.state}`);
        assert.deepEqual(dom.filter(row => !row.empty).map(row => row.index), [1, 4, 6, 7]);
        assert.deepEqual(dom.filter(row => row.touched).map(row => row.index), [...state['touched-slots']].sort());
        assert.equal(dom[6].label, 'Level');
        for (const index of [1, 4, 7]) assert.equal(dom[index].label, 'Offset');
        if (mode === 'room') {
          const shown = index => Number(dom[index].value);
          assert.ok(Math.abs(shown(1) - state.offset[2]) < 0.01, JSON.stringify(dom));
          assert.ok(Math.abs(shown(4) - state.offset[1]) < 0.01, JSON.stringify(dom));
          assert.ok(Math.abs(shown(6) - state.level) < 0.01, JSON.stringify(dom));
          assert.equal(shown(7), shown(1));
          assert.equal(await page.locator('.push-scene canvas').count(), 1);
        }
        const filename = `${state.state}-${mode}.png`;
        fs.writeFileSync(path.join(proof, filename), Buffer.from(capture.png, 'base64'));
        results.push({state: state.state, mode, filename, width: capture.width, height: capture.height, slots: dom});
      }
    }
    assert.deepEqual(errors, []);
    fs.writeFileSync(path.join(proof, 'browser.json'), JSON.stringify(results, null, 2));
    console.log(`Verified ${results.length} 960×160 screenshots and their DOM slots.`);
  } catch (error) {
    console.error(error);
    process.exitCode = 1;
  } finally {
    await worker?.close();
    server.close();
  }
});

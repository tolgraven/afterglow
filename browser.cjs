const assert = require('node:assert/strict');
const fs = require('node:fs');
const http = require('node:http');
const path = require('node:path');
const evidence = __dirname;
const [bundle, studioResources, playwright = 'playwright-core'] = process.argv.slice(2);
const { chromium } = require(playwright);
const projections = Object.fromEntries([160, 170].map(tick => [
  `/${tick}`, fs.readFileSync(path.join(evidence, `projection-${tick}.edn`), 'utf8')
]));
const assets = {
  '/bundle/main.js': ['application/javascript', path.join(bundle, 'main.js')],
  '/styles.css': ['text/css', path.join(studioResources, 'styles.css')],
  '/bruvbox.css': ['text/css', path.join(studioResources, 'bruvbox.css')],
  '/operator-history.css': ['text/css', path.join(studioResources, 'operator-history.css')]
};
const server = http.createServer((request, response) => {
  const projection = projections[request.url];
  if (projection) {
    response.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' });
    response.end(`<meta charset="utf-8"><link rel="stylesheet" href="/styles.css"><link rel="stylesheet" href="/bruvbox.css"><link rel="stylesheet" href="/operator-history.css"><div id="app"></div><script>window.historyProjection=${JSON.stringify(projection).replace(/</g, '\\u003c')};</script><script src="/bundle/main.js"></script>`);
    return;
  }
  const asset = assets[request.url];
  if (asset) {
    response.writeHead(200, { 'Content-Type': asset[0] });
    response.end(fs.readFileSync(asset[1]));
  } else {
    response.writeHead(404).end();
  }
});

(async () => {
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  let browser;
  try {
    browser = await chromium.launch({ executablePath: '/usr/bin/chromium', args: ['--no-sandbox'] });
    const page = await browser.newPage({ viewport: { width: 960, height: 650 } });
    const errors = [];
    page.on('pageerror', error => errors.push(String(error)));
    const url = `http://127.0.0.1:${server.address().port}`;
    await page.goto(`${url}/160`);
    const dialog = page.getByRole('dialog', { name: 'Operator history' });
    const row = page.locator('[data-history-node="1"]');
    const component = row.getByText('offset · component 2', { exact: true });
    await component.waitFor();
    await component.click();
    await page.getByRole('heading', { name: 'Preview · offset · component 2' }).waitFor();
    const details = page.getByRole('complementary', { name: 'History preview' });
    for (const value of ['0.5', '0.75']) await details.getByText(value, { exact: true }).waitFor();
    await row.getByText('Current', { exact: true }).waitFor();
    await dialog.screenshot({ path: path.join(evidence, 'studio-committed-y.png') });
    await page.getByRole('button', { name: 'Undo', exact: true }).click();
    const command = await page.evaluate(() => window.lastHistoryCommand);
    assert.equal(command.op, ':history/undo');
    assert.equal(command['expected-cursor'], 1);
    assert.equal(command['expected-history-position'], 1);
    assert.equal(command['target-id'], 0);
    await page.goto(`${url}/170`);
    await page.locator('[data-history-node="0"]').getByText('Current', { exact: true }).waitFor();
    await component.click();
    await page.getByRole('heading', { name: 'Preview · offset · component 2' }).waitFor();
    assert.equal(await page.getByRole('button', { name: 'Apply to show' }).isEnabled(), true);
    await dialog.screenshot({ path: path.join(evidence, 'studio-after-undo.png') });
    assert.deepEqual(errors, []);
    console.log(JSON.stringify({ row: await component.innerText(), before: 0.5, after: 0.75,
                                 command, savedNodeRemainsAfterUndo: true, errors }));
  } finally {
    if (browser) await browser.close();
    await new Promise(resolve => server.close(resolve));
  }
})().catch(error => { console.error(error); process.exitCode = 1; });

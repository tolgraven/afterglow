from pathlib import Path
import re
from PIL import Image, ImageDraw, ImageFont
root=Path(__file__).parent
regular='/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf'
bold=regular.replace('.ttf','-Bold.ttf')
def font(n,b=False): return ImageFont.truetype(bold if b else regular,n)
def panel(index):
    im=Image.new('RGB',(890,360),'#121926'); d=ImageDraw.Draw(im)
    d.text((32,22),'When the last MIDI packet is lost',font=font(31,True),fill='#fafafa')
    d.text((33,76),'Drops reported while the input is still open',font=font(20),fill='#c1cbd9')
    for j,(scenario,label) in enumerate([('','Final packet'),('-burst','Three drops')]):
        y=142+j*82
        d.text((33,y),label,font=font(19,True),fill='#eef2fb')
        for k,key in enumerate(['old','new']):
            count,expected=re.search(r'EOF: (\d+) \(actual (\d+)\)', (root/(key+scenario+'.log')).read_text()).groups()
            x=295+k*268; active=index in (2,k)
            color=(['#f5aa8b','#7ee1bb'][k] if active else '#718092')
            d.text((x,y),f'{count} of {expected} reported',font=font(20,True),fill=color)
            d.text((x,y+32),['Previous writer','Corrected writer'][k],font=font(14),fill=color)
    d.line((32,298,858,298),fill='#4e5e70')
    d.text((33,313),'240 queued MIDI messages delivered in every trial   ·   Captured POSIX pipe output',font=font(16),fill='#b7c3d2')
    return im
panel(2).save(root/'packet-loss.png')
frames=[panel(i) for i in [0,1,2]]
frames[0].save(root/'packet-loss.gif',save_all=True,append_images=frames[1:],duration=[1600,1600,1800],loop=0)

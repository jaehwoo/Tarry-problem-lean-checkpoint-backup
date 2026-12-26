#!/usr/bin/env python3
"""Rebuild the Paper II regular-state checkpoint or re-audit hash-matched objects."""
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess, sys
ROOT = Path(__file__).resolve().parent
def check(b,msg):
    if not b: raise RuntimeError(str(msg))
def verify(p,dg):
    with p.open('rb') as f: check(hashlib.file_digest(f,'sha256').hexdigest()==dg,p)
def read(k):return json.loads((ROOT/k).read_text())
def lines(k):return (ROOT/k).read_text().splitlines()
def rel(m):return m.replace('.','/')+'.olean'
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('output',type=Path,nargs='?')
    p.add_argument('--verify-only',action='store_true')
    p.add_argument('--inputs-only',action='store_true')
    p.add_argument('--baseline',type=Path,default=ROOT/'baseline')
    p.add_argument('--objects',type=Path,nargs='+',help='Use the original, hash-matched .olean files instead of compiling.')
    a=p.parse_args()
    for line in lines('SHA256SUMS'):
        dg,k=line.split('  ',1)
        f=ROOT/k
        check(f.resolve()==f and ROOT in f.parents,k)
        verify(f,dg)
    info=read('objects.json')
    old=lines('parent-order.txt')
    new=lines('order.txt')
    check(len(old+new)==len(set(old+new))==len(info),'inconsistent build order')
    forbid=re.compile(r'\b(?:sorry|sorryAx|admit|axiom|unsafe|partial|native_decide|ofReduceBool|ofReduceNat|set_option|implemented_by|run_tac|run_cmd|opaque|extern|elab|macro)\b|#eval\b')
    for m in old+new:
        src=ROOT/('parent' if m in old else 'proof')/(m+'.lean')
        verify(src,info[m]['source'])
        check(not forbid.search(src.read_text()),src)
    for t in sorted((ROOT/'tests').glob('*.py')):
        got=subprocess.check_output([sys.executable,'-B',t.name],cwd=t.parent)
        check(got==t.with_suffix('.log').read_bytes(),t)
    print('Manifest, proof source checks and regression tests passed.',flush=True)
    if a.verify_only:return
    check(a.output is not None,'Supply an empty output directory')
    job=a.output.resolve()
    job.mkdir(exist_ok=True,parents=True)
    check(not list(job.iterdir()),'Output directory must be empty')
    upstream=job/'upstream'
    build=job/'build'
    build.mkdir()
    logs=job/'logs'
    logs.mkdir()
    env={k:v for k,v in os.environ.items() if not k.startswith('LEAN_')}
    env['LEAN_NUM_THREADS']='1'
    lean=os.environ.get('PORTFOLIO_LEAN','lean')
    prefix=Path(subprocess.check_output([lean,'--print-prefix'],env=env,text=True).strip())
    binary=prefix/'bin/lean'
    pins=read('toolchain.json')
    check(subprocess.check_output([binary,'--version'],env=env,text=True).strip()==pins['compiler'],'Lean version')
    revs={v['name']:v['rev'] for v in read('lake-manifest.json')['packages']}
    check(revs==pins['dependency_pins'],'Package revisions')
    pkg=Path(os.environ.get('PORTFOLIO_PACKAGES',ROOT/'.lake/packages')).resolve()
    roots=[ROOT/'overrides',prefix/'lib/lean']+[pkg/m/'.lake/build/lib/lean' for m in sorted(revs)]
    def link(src,dst,dg):
        verify(src,dg)
        dst.parent.mkdir(parents=True,exist_ok=True)
        dst.symlink_to(src.resolve())
    runtime=read('runtime.json')
    verify(binary,runtime.pop('bin/lean'))
    for m,dg in runtime.items():
        src=next((r/rel(m) for r in roots if (r/rel(m)).is_file()),None)
        check(src is not None,'Missing pinned upstream module '+m)
        link(src,upstream/rel(m),dg)
    for k,dg in read('baseline.json').items():
        b=Path(k).relative_to('baseline')
        link(a.baseline/b,upstream/b,dg)
    env['LEAN_PATH']=os.pathsep.join(map(str,[build,upstream]))
    print('Verified compiler,',len(runtime),'runtime objects and',len(read('baseline.json')),'Paper I objects.',flush=True)
    if a.inputs_only:return
    def run(argv,log):
        with log.open('w') as out:
            result=subprocess.run(argv,env=env,cwd=job,stdout=out,stderr=subprocess.STDOUT,timeout=1800)
        data=log.read_text()
        check(result.returncode==0 and not re.search(r'error:|warning:|sorryAx|ofReduceBool|ofReduceNat',data),log)
        return data
    for m in old+new:
        if a.objects:
            obj=next((r/rel(m) for r in a.objects if (r/rel(m)).is_file()),None)
            check(obj is not None,'Missing '+m)
            link(obj,build/rel(m),info[m]['object'])
            continue
        src=ROOT/('parent' if m in old else 'proof')/(m+'.lean')
        flags=['-j1','-t0','-DmaxHeartbeats=200000','-DmaxRecDepth=512']
        if m in new or m=='QBridge':flags.append('-DElab.async=false')
        print('Compile',m,flush=True)
        run([binary,*flags,'--root='+str(src.parent),'-o',build/rel(m),src],logs/(m+'.log'))
    data=run([binary,'-j1','-t0','-DElab.async=false',ROOT/'audit/Audit.lean'],logs/'audit.log')
    check('PASS:' in data,'Audit did not pass')
    for name in ('closure-summary.txt','loaded-project-modules.txt','all-imports.txt'):
        check(sorted((job/'evidence'/name).read_text().splitlines())==sorted(lines('audit/evidence/'+name)),name)
    print((job/'evidence/closure-summary.txt').read_text(),end='')
if __name__=='__main__':main()

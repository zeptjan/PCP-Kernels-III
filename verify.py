"""From-source audit of Paper III. Only Python's standard library is required."""
from pathlib import Path
import argparse, ast, csv, hashlib, os, re, shutil, subprocess, sys, tempfile
from itertools import product

ROOT = Path(__file__).resolve().parent
MODULES = """F1 Structure Model Orders Positive Encoding Gap Subdivision Six
Theorem15 SimulationLaw Recognize Dynamic Obstructions Classification Local
Bridge Richardson Survival Cycles Subgraphs Criterion Core Repair Fork""".split()

def main():
    if not __debug__ or sys.version_info < (3,10):
        sys.exit('Use Python 3.10+ with assertions enabled.')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out',type=Path,help='new directory for the regenerated logs')
    ap.add_argument('--sweep',action='store_true',help='also run both exhaustive C++ arc sweeps')
    one = ap.add_mutually_exclusive_group()
    one.add_argument('--finite-only',action='store_true')
    one.add_argument('--lean-only',action='store_true')
    args = ap.parse_args()
    if args.lean_only and args.sweep:
        ap.error('Select the finite checks to include the sweep.')
    if args.out:
        args.out.mkdir(parents=True,exist_ok=False)
    def save(f,s):
        if args.out:
            (args.out/f).write_text(s,encoding='utf-8')
    with tempfile.TemporaryDirectory() as temp:
        w=Path(temp)
        def run(*cmd):
            r=subprocess.run(cmd,cwd=w,env=dict(os.environ,LEAN_PATH='.',PYTHONUTF8='1'),
                             stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8')
            if r.returncode:
                print(r.stdout)
                r.check_returncode()
            return r.stdout
        if not args.finite_only:
            shutil.copy(ROOT/'lean-toolchain',w)
            version=run('lean','--version')
            print(version.strip(),flush=True)
            assert 'version 4.26.0,' in version,version
            log=[version]
            names={}
            inspect=['import '+m for m in MODULES]
            flags=['lean','-DwarningAsError=true']
            assert set(MODULES+['Examples'])=={f.stem for f in (ROOT/'lean').glob('*.lean')}
            for mod in MODULES+['Examples']:
                src=ROOT/'lean'/(mod+'.lean')
                shutil.copyfile(src,w/src.name)
                s=src.read_text(encoding='utf-8')
                assert not re.search(r'\b(sorry|admit|unsafe|axiom|native_decide|extern|opaque|run_cmd|implemented_by|ofReduceBool)\b',s)
                ns=[]
                for n,line in enumerate(s.splitlines(),1):
                    if line.startswith('namespace '):
                        ns.append(line.split()[1])
                    elif line.startswith('end ') and line.strip()!='end PaintLaw':
                        assert ns.pop()==line.split()[1]
                    elif line.startswith('theorem '):
                        key='.'.join(ns+[line.split()[1]])
                        assert key not in names
                        names[key]=(src.name,n)
                        inspect+=['#check '+key,'#print axioms '+key]
                assert not ns
                print('Checking',src.name,flush=True)
                res=run(*flags,'-o',mod+'.olean',src.name)
                log.append(src.name+' '+hashlib.sha256(src.read_bytes()).hexdigest()+'\n'+res)
                if mod=='Examples':
                    expected={sum(1<<(3*i+j) for i,j in product(range(3),repeat=2)
                                  if f[i]==f[j] or (d and f[i]<f[j]))
                              for d in (0,1) for f in product((0,1),repeat=3)}
                    assert ast.literal_eval(res.strip())==sorted(expected)
            code='\n'.join(inspect)+'\n'
            (w/'Inspect.lean').write_text(code,encoding='utf-8')
            out=run(*flags,'Inspect.lean')
            ax={k:set(x.strip() for x in z.split(',')) for k,z in
                re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",out)}
            ax.update({k:set() for k in re.findall(r"'([^']+)' does not depend on any axioms",out)})
            assert set(ax)==set(names) and len(ax)==171,(len(ax),set(ax)^set(names))
            deps=set().union(*ax.values())
            assert deps <= {'propext','Classical.choice','Quot.sound'},deps
            msg=f'{len(names)} distinct named theorems. Axioms: {sorted(deps)}. Also 2 anonymous examples.\n'
            print(msg,end='',flush=True)
            save('build.txt',''.join(log)+msg)
            save('declarations.txt',out)
            save('theorems.tsv','theorem\tmodule\tline\taxioms\n'+''.join(
                f"{k}\t{m}\t{n}\t{', '.join(sorted(ax[k]))}\n" for k,(m,n) in names.items()))
        if not args.lean_only:
            for f in (ROOT/'data').glob('*.csv'):
                shutil.copy(f,w)
            shutil.copy(w/'A.csv',w/'candidate.csv')
            for name in ('ordinary','dynamic','challenge','templates','fork'):
                print('Running',name,flush=True)
                out=run(sys.executable,str(ROOT/'checks'/(name+'.py')),*(['.'] if name=='challenge' else []))
                save(name+'.txt',out)
            for a,b in [('H3','B'),('H1','H1')]:
                assert (w/(a+'.csv')).read_text()==(ROOT/'data'/(b+'.csv')).read_text()
            if args.sweep:
                print('Enumerating arc subsets',flush=True)
                exe=w/('sweep.exe' if os.name=='nt' else 'sweep')
                run(os.getenv('CXX','g++'),'-O3','-std=c++17',str(ROOT/'checks'/'sweep.cpp'),'-o',str(exe))
                res=run(str(exe))
                assert 'A kernel-free mask 2097151\n' in res and 'B kernel-free mask 16777215\n' in res
                assert res.count('kernel-free 1\n')==2 and 'Identical full reachability' in res
                print(res,end='')
                save('sweep.txt',res)
    print('PASS')
if __name__=='__main__':
    main()

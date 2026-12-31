#!/usr/bin/env python3
"""Reproduce the file, proof-index, manuscript and arithmetic checks without network access.
The complete Lean proof check is a separate command in proof/README.md.
"""
from pathlib import Path
from hashlib import sha256
import argparse,json,sys,subprocess,re
ROOT=Path(__file__).resolve().parent
def read(f):return json.loads(f.read_text(encoding='utf-8'))
def hashfile(f):return sha256(f.read_bytes()).hexdigest()
def require(condition,key):
 if not condition:raise RuntimeError(str(key))

def inventory():
 rec={}
 for line in (ROOT/'SHA256SUMS').read_text().splitlines():
    h,n=line.split('  ',1)
    f=ROOT/n
    require(n not in rec and not f.is_symlink() and f.resolve().is_relative_to(ROOT) and hashfile(f)==h,n)
    rec[n]=h
 need={f.relative_to(ROOT).as_posix()for f in ROOT.rglob('*')if f.is_file() and f!=ROOT/'SHA256SUMS' and not {'.git','.lake','__pycache__'}&set(f.relative_to(ROOT).parts)}
 require(need==rec.keys(),('unexpected files',sorted(need-rec.keys())))
 subprocess.run([sys.executable,'-IB','fresh.py','--inventory'],cwd=ROOT/'proof',check=True)
 a=read(ROOT/'CLAIM_LEDGER.json')
 ix=read(ROOT/'proof/proof-index.json')
 plan=read(ROOT/'proof/plan.json')
 require(plan['roots']==[a['entry_module']],'proof entry')
 require(set(plan['required_theorems'])==set(a['main_checks'])<=set(ix['body_paths']),'main checks')
 require(hashfile(ROOT/'proof/proof-index.json')==a['verification']['source_index_sha256'],'statement index')
 doc=ROOT/'manuscript'
 require(hashfile(next(doc.glob('*.pdf')))==a['pdf_sha256'],'preprint PDF')
 for name,h in a['tex_sha256'].items():require(hashfile(doc/name)==h,name)
 names=set()
 for th in a['theorems']:
    s=(ROOT/th['article_source']).read_text(encoding='utf-8')
    tail=''.join(s.splitlines(True)[th['article_line']-1:])
    start='\\begin{'+th['kind']+'}'
    end='\\end{'+th['kind']+'}'
    require(tail.startswith(start) and end in tail,th['label'])
    statement=tail[:tail.index(end)+len(end)]
    require('\\label{'+th['label']+'}'in statement and sha256(statement.encode()).hexdigest()==th['statement_sha256'],th['number'])
    for item in th['proofs']:
        k=item['name'];e=ix['declarations'][k]
        require(item['source']=='proof/'+e['source'] and all(item[z]==v for z,v in e.items() if z!='source'),k)
        require(rec[item['source']]==item['sha256'],k)
        names.add(k)
 n=sum(len(re.findall(r'\\begin\{(?:theorem|lemma|proposition|corollary)\}',f.read_text(encoding='utf-8'))) for f in doc.glob('*.tex'))
 require(n==len({t['label']for t in a['theorems']})==a['mathematical_statements']==len(a['theorems']),'theorem inventory')
 require(set(plan['required_theorems'])<=names and len(names)==a['distinct_lean_references'],'declaration inventory')
 print(f"PASS {len(rec)} file hashes, {n} results and {len(names)} distinct Lean references.",flush=True)

def arithmetic():
 for f in sorted((ROOT/'checks').glob('*.py')):
    data=json.loads(subprocess.check_output([sys.executable,'-IB',str(f)],cwd=ROOT))
    require(data==read(f.with_suffix('.json')),f.name)
    require(data.get('unexpected_failures',data.get('failures'))==0, f.name)
    print('PASS '+f.name+' matches the supplied calculation.',flush=True)

if __name__=='__main__':
 opts=argparse.ArgumentParser(description=__doc__)
 opts.add_argument('--source-only',action='store_true')
 args=opts.parse_args()
 require(sys.version_info>=(3,10),'Python >=3.10 required')
 inventory()
 if not args.source_only:arithmetic()
 print('No Lean compilation or kernel replay requested. See proof/README.md for full verification.')

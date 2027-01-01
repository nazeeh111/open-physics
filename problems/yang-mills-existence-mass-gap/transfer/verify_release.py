"""Verify an unmodified edition using Python 3.11+ and its standard library.

The manifest checks local consistency, not signatures or mathematical truth.
For provenance compare the git revision against the published commit.
"""
from pathlib import Path, PurePosixPath
from hashlib import sha256
from io import BytesIO
from zipfile import ZipFile
import ast
import json
import re

root=Path(__file__).resolve().parent
def need(ok,subject):
    if not ok: raise ValueError(str(subject))
def local(name):
    path=PurePosixPath(name)
    need(not path.is_absolute() and '..' not in path.parts and '\\' not in name,name)
    f=root/name
    need(f.is_file() and not f.is_symlink() and f.resolve().is_relative_to(root),name)
    return f
def digest(name):
    return sha256(local(name).read_bytes()).hexdigest()
def record(name):
    return json.loads(local(name).read_text())
def report_sources(report,files):
    for name,h in report['sources'].items():
        need(h==digest('formal/'+name),name)
        need(name not in files,name)
        files.add(name)
    for name,used in report['theorems'].items():
        need(set(used)<={'propext','Classical.choice','Quot.sound'},name)
    return set(report['theorems'])

def main():
    records={}
    for row in local('evidence/MANIFEST.sha256').read_text().splitlines():
        h,name=row.split('  ',1)
        need(name not in records and digest(name)==h,name)
        records[name]=h
    # An internally consistent manifest could still omit an entry point.
    essential={'checks/run.py','sources/PINS','formal/verify.py','formal/lakefile.toml',
               'formal/lean-toolchain','formal/lake-manifest.json','paper/build.sh',
               'paper/package.py','paper/check.py','paper/collect.py','verify_release.py'}
    need(essential <= records.keys(),('missing replay inputs',sorted(essential-set(records))))
    print('Checked',len(records),'manifest entries.')
    builds=record('evidence/papers/render.json')
    need(set(builds)=={p.stem for p in (root/'paper').glob('*.tex')},'missing paper')
    total=0
    with ZipFile(local('output/yang-mills-preprints.zip')) as z:
        need(z.testzip() is None and len(z.namelist())==2*len(builds),'collection')
        for stem,render in builds.items():
            b=record('evidence/papers/'+stem+'.json')
            tex=stem+'.tex'
            source=local('paper/'+tex).read_bytes()
            need(b['source']==sha256(source).hexdigest(),tex)
            need(render['monochrome'] and render['matches_zip'] and not render['unresolved_markers'],tex)
            need(render['pdf']==b['pdf'] and not b['overfull_boxes'] and b['aux_and_pdf_stable'],tex)
            need(render['pages']==b['pages'],tex)
            total+=b['pages']
            for name,field in [('pdf/'+stem+'.pdf','pdf'),('arxiv/'+stem+'.zip','zip')]:
                data=z.read(name)
                need(b[field]==sha256(data).hexdigest()==digest('output/'+name),name)
                if field=='zip':
                    with ZipFile(BytesIO(data)) as u:
                        need(u.testzip() is None and u.namelist()==[tex] and u.read(tex)==source,name)
    print('Checked',len(builds),'PDFs and self-contained sources,',total,'pages.')
    tests=record('evidence/tests/results.json')
    need(tests['archive_checks'] and tests['prior_checks'],'incomplete extended run')
    need(set(tests['tests'])=={p.stem for p in (root/'checks').glob('*.py') if p.stem!='run'},'test list')
    for name,v in tests['tests'].items():
        need(v['source']==digest('checks/'+name+'.py'),name)
        need(v['output']==digest('evidence/tests/'+name+'.log'),name)
    print('Checked',len(tests['tests']),'test records.')
    a=record('evidence/lean.json')
    need(a['negative_control']=='rejected','sign mutation')
    verified=set()
    reports=report_sources(a,verified)
    need(set(a['modules'])=={Path(f).stem for f in verified},'Lean module list')
    declarations={}
    for node in ast.parse(local('formal/verify.py').read_text()).body:
        if isinstance(node,ast.Assign) and len(node.targets)==1:
            key=getattr(node.targets[0],'id',None)
            if key in {'modules','required'}:
                declarations[key]=ast.literal_eval(node.value)
    need(declarations['modules']==a['modules'],'checker differs from module record')
    need(declarations['required'] <= reports,'checker requires unreported declarations')
    need('Challenge.growing_windows' in reports,'finite windows')
    need({'Challenge.one_level','YangMills.Refinement.promote',
          'YangMills.Pinning.exchange','YangMills.Repair.event'} <= reports,
         'one-level comparison or local Wilson estimates')
    need({'YangMills.Boxes.Pair.optimal','YangMills.Planes.plane',
          'YangMills.Crossed.Step.pair','YangMills.Crossed.oriented',
          'YangMills.Crossed.angular','YangMills.Crossed.rays'} <= reports,
         'conditional update, plane lift, or signed Wilson calculation')
    need({'YangMills.Records.contract','YangMills.Records.Binary.detect',
          'YangMills.Exchange.half','YangMills.Exchange.affinity'} <= reports,
         'finite spectral comparison or switching argument')
    additional={}
    for line in local('evidence/observations.log').read_text().splitlines():
        match=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",line)
        need(match,line)
        name,axioms=match.groups()
        need(name not in additional,name)
        additional[name]=sorted(s.strip() for s in axioms.split(',') if s.strip())
    need(additional=={n:d for n,d in a['theorems'].items()
          if n.startswith(('YangMills.Exchange.','YangMills.Records.'))},'separate module reports')
    print('Combined Lean records cover',len(verified),'modules and',len(reports),'reports.')
    extra=record('evidence/ordered.json')
    for field in ('sources','theorems'):
        need(all(a[field].get(k)==v for k,v in extra[field].items()),field)
    need('Challenge.ordered_strips' in reports,'ordered strips')
    need(verified=={p.name for p in (root/'formal').glob('*.lean')},'Lean file coverage')
    review=record('review/packets.json')
    for label,packet in review.items():
        for item in packet['revised_files']:
            need(item['sha256']==digest(item['path']),(label,item['path']))
    print('Checked',len(review),'review revision records.')
    count=0
    for name in records:
        if not name.endswith('.md'):continue
        body=local(name).read_text()
        # Direct links only. Ignore display mathematics and code fences.
        body=re.sub(r'(?ms)^(\x60{3}|~{3})[^\n]*\n.*?^\1[ \t]*$','',body)
        body=re.sub(r'\$[^$\n]+\$','',body)
        for href in re.findall(r'\[[^\]\n]*\]\(([^\s)]+)\)',body):
            if href.startswith(('https://','http://','mailto:','#')):continue
            dest=(root/name).parent.joinpath(href.split('#')[0]).resolve()
            need(dest.is_relative_to(root) and dest.exists(),(name,href))
            count+=1
    print('Checked',count,'local Markdown destinations.')
    print('All recorded content agrees. This checks files, not the proposed mass gap.')
if __name__=='__main__':main()

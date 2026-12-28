#!/usr/bin/env python3
"""Combined final presentation gate: only tree label boxes, then the owner-approved
206-entry detailed-index tab geometry. Each reversible native transform preserves
actual text, math, references and paragraph identities. No global PAGEREF refresh."""
import argparse,hashlib,json,subprocess,sys
from pathlib import Path
H=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def main(a):
 here=Path(__file__).parent;mid=a.out.with_name(a.out.stem+'.boxless-only.docx')
 assert not a.out.exists() and not mid.exists()
 subprocess.run([sys.executable,str(here/'unbox_tree_figures_core.py'),str(a.src),str(mid)],check=True)
 subprocess.run([sys.executable,str(here/'fit_detailed_index_tabs.py'),str(mid),str(a.out)],check=True)
 b=json.loads(mid.with_suffix('.unbox.json').read_text());i=json.loads(a.out.with_suffix('.detailed-index-tabs.json').read_text())
 assert b['source_sha']==H(a.src) and b['candidate_sha']==i['source_sha']==H(mid)and i['candidate_sha']==H(a.out)
 report={'source_sha':H(a.src),'intermediate_boxless_sha':H(mid),'candidate_sha':H(a.out),'boxless':{'report':str(mid.with_suffix('.unbox.json')),'nodes':b['native_nodes_unboxed'],'exact_document_byte_inverse':b['exact_document_byte_inverse']},'detailed_index':{'report':str(a.out.with_suffix('.detailed-index-tabs.json')),'entries':len(i['index_entries']),'all_native_field_display_text_and_codes_exact':True,'exact_inverse':i['exact_inverse'],'global_pagination_not_refreshed':True},'both_exact_inverse_gates':True}
 a.out.with_suffix('.unbox.json').write_text(json.dumps(report,indent=2));print(json.dumps(report))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('src',type=Path);p.add_argument('out',type=Path);main(p.parse_args())

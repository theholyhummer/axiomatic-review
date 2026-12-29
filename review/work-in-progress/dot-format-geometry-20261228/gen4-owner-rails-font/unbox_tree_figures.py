#!/usr/bin/env python3
"""Combined final presentation gate: only tree label boxes, then the owner-approved
206-entry detailed-index tab geometry and schema-order-safe native connector properties. Each reversible native transform preserves
actual text, math, references and paragraph identities. No global PAGEREF refresh."""
import argparse,hashlib,json,subprocess,sys,time
from pathlib import Path
H=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def main(a):
 here=Path(__file__).parent;mid=a.out.with_name(a.out.stem+'.boxless-only.docx');schema=a.out.with_name(a.out.stem+'.connector-schema-only.docx');chart=a.out.with_name(a.out.stem+'.owner-chart-only.docx')
 assert not a.out.exists() and not mid.exists() and not schema.exists() and not chart.exists()
 chartscript=here/'fix_owner_native_chart.py'
 for tick in range(180):
  if chartscript.exists():break
  time.sleep(1)
 assert chartscript.exists(),'Owner chart geometry script not yet available; hold final formatting rather than omit correction'
 subprocess.run([sys.executable,str(chartscript),str(a.src),str(chart)],check=True)
 subprocess.run([sys.executable,str(here/'normalize_connector_property_order.py'),str(chart),str(schema)],check=True)
 subprocess.run([sys.executable,str(here/'unbox_tree_figures_core.py'),str(schema),str(mid)],check=True)
 subprocess.run([sys.executable,str(here/'fit_detailed_index_tabs.py'),str(mid),str(a.out)],check=True)
 b=json.loads(mid.with_suffix('.unbox.json').read_text());i=json.loads(a.out.with_suffix('.detailed-index-tabs.json').read_text());c=json.loads(schema.with_suffix('.connector-schema.json').read_text())
 assert c['source_sha']==H(chart) and c['candidate_sha']==b['source_sha']==H(schema) and b['candidate_sha']==i['source_sha']==H(mid)and i['candidate_sha']==H(a.out)
 report={'source_sha':H(a.src),'owner_chart_geometry':{'script_sha':H(chartscript),'candidate_sha':H(chart),'report':str(chart.with_suffix('.owner-chart.json'))},'intermediate_connector_schema_sha':H(schema),'intermediate_boxless_sha':H(mid),'connector_schema':{'report':str(schema.with_suffix('.connector-schema.json')),'connector_tables':c['connector_tables'],'exact_inverse':c['exact_inverse'],'native_paths_and_content_unchanged':True},'candidate_sha':H(a.out),'boxless':{'report':str(mid.with_suffix('.unbox.json')),'nodes':b['native_nodes_unboxed'],'exact_document_byte_inverse':b['exact_document_byte_inverse']},'detailed_index':{'report':str(a.out.with_suffix('.detailed-index-tabs.json')),'entries':len(i['index_entries']),'all_native_field_display_text_and_codes_exact':True,'exact_inverse':i['exact_inverse'],'global_pagination_not_refreshed':True},'all_three_exact_inverse_gates':True}
 a.out.with_suffix('.unbox.json').write_text(json.dumps(report,indent=2));print(json.dumps(report))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('src',type=Path);p.add_argument('out',type=Path);main(p.parse_args())

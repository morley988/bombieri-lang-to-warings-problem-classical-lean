import re,sys
from pathlib import Path
m = sys.argv[1]
log = Path(m+'.log').read_text()
for n in Path(m+'.names').read_text().splitlines():
    result = re.search(r"'" + re.escape(n) + r"'\s+depends on axioms:\s*\[([^]]*)\]", log)
    if not result: raise SystemExit('No axiom report for '+n)
    got = set(a.strip() for a in result[1].split(','))
    if got != {'propext','Classical.choice','Quot.sound'}: raise SystemExit((n,got))
print('PASS '+m+' standard three axioms')

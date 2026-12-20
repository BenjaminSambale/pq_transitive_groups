"""Independent Burnside count for every scalar-necklace trace."""
import math,re
from pathlib import Path
def phi(n):return sum(math.gcd(i,n)==1 for i in range(1,n+1))
pat=re.compile(r"^PQTRACE scalar-necklaces s (\d+) m (\d+) top (\d+) factors (\d+) orbits (\d+) supports (\d+) ms",re.M)
for path in sorted((Path(__file__).resolve().parent/"logs").glob("*improved.log")):
    matches=pat.findall(path.read_text())
    for s,m,top,n,r,observed in (map(int,x) for x in matches):
        necklaces=sum(phi(d)*2**(r//d) for d in range(1,r+1) if r%d==0)//r
        expected=2*necklaces-1
        if observed!=expected:raise RuntimeError((path,s,m,top,r,observed,expected))
    print(path.name,len(matches),"Burnside counts agree")

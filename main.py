import json,os,urllib.request as U
E=os.environ['MAKEFUN_ENV_URL'];NB=20000;CT=10
def post(p,b):
 with U.urlopen(U.Request(E+p,json.dumps(b).encode(),{'content-type':'application/json'}))as f:return json.load(f)
R=lambda q:q>>2
F=lambda q:(q&3)<<1|(q>>2)&1
SQ=lambda r,f:r*4+(f>>1) if 0<=r<8 and 0<=f<8 else -1
DR=((1,-1),(1,1),(-1,-1),(-1,1))
def tabs(ds):
 S=[[] for _ in DR*8];J=[[] for _ in DR*8]
 for q in range(32):
  for d in ds:
   a,b=DR[d];s=SQ(R(q)+a,F(q)+b);t=SQ(R(q)+2*a,F(q)+2*b)
   if s>=0:S[q].append((1<<s,s))
   if t>=0:J[q].append((1<<s,1<<t,t))
 return S,J
SK,JK=tabs((0,1,2,3));SM=[tabs((0,1)),tabs((2,3))]
CR=(0xF0000000,0xF)
def J(q,kg,u,t,tk,s,o,jt):
 f=0
 for mb,lb,l in jt[q]:
  if t&mb and not(u|t)&lb:
   f=1
   if not kg and lb&CR[s]:o.append((l,tk|mb,1))
   else:J(l,kg,u,t&~mb,tk|mb,s,o,jt)
 if not f and tk:o.append((q,tk,0))
def gen(P,O,K,s):
 c=[];x=P;sm,jm=SM[s]
 while x:
  b=x&-x;x^=b;q=b.bit_length()-1;kg=K&b;o=[]
  J(q,kg,P^b,O,0,s,o,JK if kg else jm)
  for l,tk,cr in o:
   lb=1<<l;c.append((O&~tk,P^b|lb,(K&~tk&~b)|(lb if kg or cr else 0),b|lb))
 if c:return c,1
 occ=P|O;x=P
 while x:
  b=x&-x;x^=b;q=b.bit_length()-1;kg=K&b
  for sb,l in (SK if kg else sm)[q]:
   if not occ&sb:c.append((O,P^b|sb,(K&~b|sb) if kg or sb&CR[s] else K,b|sb))
 return c,0
MN=[0]*32;KN=[0]*32
for q in range(32):
 r,f=R(q),F(q);m=[0,0,2,4,7,11,16,0][r]
 if 2<=r<=5 and 2<=f<=5:m+=3
 if f in(0,7):m-=1
 if r==0:m+=10 if f in(2,6) else 5 if f==4 else 0
 MN[q]=100+m;KN[q]=140+3*(min(f,7-f)+min(r,7-r))
def bt(v):return [[sum(v[8*k+i] for i in range(8) if n>>i&1) for n in range(256)] for k in range(4)]
TB=[bt(MN),bt(KN),bt([-MN[31-q] for q in range(32)]),bt([-KN[31-q] for q in range(32)])]
def sm(T,x):return T[0][x&255]+T[1][x>>8&255]+T[2][x>>16&255]+T[3][x>>24]
def ev(P,O,K,s):
 B,W=(P,O) if s==0 else (O,P)
 v=sm(TB[0],B&~K)+sm(TB[1],B&K)+sm(TB[2],W&~K)+sm(TB[3],W&K)
 nb=B.bit_count();nw=W.bit_count()
 if nb!=nw:
  d=nb-nw;v+=d*(24-nb-nw)*4
  if nb+nw<9:
   S,T=(B,W) if d>0 else (W,B);S&=K;ts=[q for q in range(32) if T>>q&1];p=0
   for q in range(32):
    if S>>q&1:p+=min(max(abs(R(q)-R(t)),abs(F(q)-F(t))) for t in ts)
   v-=p*2 if d>0 else -p*2
 return v if s==0 else -v
M=99999
TT={};H={}
def ab(P,O,K,s,h,d,a,be,ply):
 global nd
 nd+=1
 if nd>lim:raise OverflowError
 if h>=40:return CT if ply&1 else -CT
 key=(P,O,K,s,h if h>28 else 0)
 e=TT.get(key);bm=None
 if e:
  ed,v,fl,bm=e
  if ed>=d and(fl==0 or(fl==1 and v>=be)or(fl==2 and v<=a)):return v
 c,cap=gen(P,O,K,s)
 if not c:return ply-M
 if d<=0 and not cap:return ev(P,O,K,s)
 if len(c)>1:
  c.sort(key=lambda m:-H.get((s,m[3]),0))
  if bm:
   for i,m in enumerate(c):
    if m[3]==bm:c.insert(0,c.pop(i));break
 n2=d-1 if len(c)>1 else d
 a0=a;best=-M*2;bv=None
 for m in c:
  v=-ab(m[0],m[1],m[2],1-s,0 if cap else h+1,n2,-be,-a,ply+1)
  if v>best:
   best=v;bv=m[3]
   if v>a:
    a=v
    if a>=be:
     if not cap:H[(s,m[3])]=H.get((s,m[3]),0)+d*d
     break
 TT[key]=(d,best,1 if best>=be else 2 if best<=a0 else 0,bv)
 return best
def think(pos,legal):
 global nd,lim
 bd,sd,h=pos.split();s=sd=='w';h=int(h);B=W=K=0
 for i,ch in enumerate(bd):
  if ch in'bB':B|=1<<i
  if ch in'wW':W|=1<<i
  if ch in'BW':K|=1<<i
 if len(legal)==1:return legal[0]
 P,O=(W,B) if s else (B,W);ch=[]
 for mv in legal:
  sq=[int(mv[i+1])*4-4+(ord(mv[i])-97)//2 for i in range(0,len(mv),2)]
  a,z=sq[0],sq[-1];tk=0
  for u,w in zip(sq,sq[1:]):
   if abs(R(u)-R(w))==2:tk|=1<<SQ((R(u)+R(w))//2,(F(u)+F(w))//2)
  ab_=1<<a;zb=1<<z
  ch.append((mv,O&~tk,P^ab_|zb,(K&~tk&~ab_)|(zb if K&ab_ or zb&CR[s] else 0),tk))
 TT.clear();H.clear();nd=0;lim=NB*3;best=legal[0];d=1
 try:
  while 1:
   bv=a=-M*2
   for m in sorted(ch,key=lambda m:m[0]!=best):
    v=-ab(m[1],m[2],m[3],1-s,0 if m[4] else h+1,d-1,-M*2,-a,1)
    if v>bv:bv=a=v;bb=m[0]
   best=bb
   if nd*3>NB or abs(bv)>M-200:break
   d+=1
 except OverflowError:pass
 return best
while 1:
 g=post('/game',{})
 if g['status']=='done':break
 while g['status']=='your_move':g=post('/move',{'game':g['game'],'move':think(g['position'],g['legal_moves'])})

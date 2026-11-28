#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <array>
#include <algorithm>
#include <tuple>
#include <fstream>
#include <cmath>
#include <numeric>
#include <cassert>
#include <set>
#include <map>
using namespace std; using ll=long long;const int MX=30;int n,N,H,S,TARGET;ll SCALE;using V=array<int,MX>;using W=array<ll,MX>;struct Box{V l={},u={};};
int at(int i){return (i%N+N)%N;}int dist(int i,int j){return min(at(i-j),at(j-i));}
ll pw(int k){assert(k+2*n+2>=0 && k+2*n+2<59);return 1ll<<(k+2*n+2);}
struct Row{W w{};V ord{};ll constant=0;void init(){iota(ord.begin(),ord.begin()+N,0);sort(ord.begin(),ord.begin()+N,[&](int i,int j){return w[i]<w[j];});}
 ll lower(const Box&b,int remain)const{ll acc=-constant;for(int j=0;j<N;j++){int i=ord[j];int a=min(remain,b.u[i]-b.l[i]);acc+=w[i]*(b.l[i]+a);remain-=a;}return acc;}};
struct Bound{W a{};ll rhs;vector<ll> lam;
 void init(){vector<ll>x(a.begin(),a.begin()+N);sort(x.begin(),x.end());x.erase(unique(x.begin(),x.end()),x.end());lam=x;}
 bool prop(Box&b) const{for(ll t:lam){ll rem=rhs-t*S;for(int i=0;i<N;i++){ll w=a[i]-t;rem-=w*(w>0?b.l[i]:b.u[i]);}if(rem<0)return false;
 for(int i=0;i<N;i++){ll w=a[i]-t;if(w>0)b.u[i]=min<ll>(b.u[i],b.l[i]+rem/w);else if(w<0)b.l[i]=max<ll>(b.l[i],b.u[i]-rem/(-w));}}
 return true;}};
vector<Bound> con;
struct AtK{array<array<Row,2>,4>row;};struct Interval{int l,r,m;vector<AtK> kk; vector<V> orders; V pos{};
 void init(int L,int R){l=L;r=R;m=l+r+1;for(int j=0;j<m;j++)pos[j]=at(j-l);
 for(int u=-1;u<=2*m-2;u++){V ord{};iota(ord.begin(),ord.begin()+m,0);sort(ord.begin(),ord.begin()+m,[&](int j,int k){return abs(4*j-2*u-1)<abs(4*k-2*u-1);});orders.push_back(ord);}
 // choose all adjacent virtual brackets in interval.
 for(int k=0;k<m-1;k++){AtK a;
 for(int j=0;j<m;j++){int i=pos[j];ll C[4]={2*pw(k-j),2*pw(j-k-1),14*pw(k-j)+2*pw(j-k-1),2*pw(k-j)+14*pw(j-k-1)};
 for(int f=0;f<4;f++)for(int folded=0;folded<=1;folded++)a.row[f][folded].w[i]=C[f];}
 for(int f=0;f<4;f++){
  auto&z=a.row[f][1];
  for(int s=-1;s<=1;s+=2){int arm=(s<0?l:r),end=at(s*arm);if(arm<n){auto w=z.w[end];z.constant+=w;for(int d=1;d<=n-arm-(s<0);d++)z.w[at(s*(arm+d))]=w>>d;}}
  for(auto &u:a.row[f])u.init();
 }
 kk.push_back(a);}}
 bool check(const Box&box,int remain,const V&deposit)const{
  // when every true c>=b, funding is legal; b fractions create fixed baseline safely.
  int avail=remain;for(int d=l+1;d<n;d++)avail-=box.u[at(-d)]-box.l[at(-d)];for(int d=r+1;d<=n;d++)avail-=box.u[at(d)]-box.l[at(d)];avail=max(0,avail);
  ll amin=0,bmin=0,goal=ll(TARGET)*TARGET*(1ll<<(m-1));for(int j=0;j<m;j++){int i=pos[j],v=box.l[i]-deposit[i];amin+=ll(v)<<j;bmin+=ll(v)<<(m-1-j);}
  if((__int128)amin*bmin>=goal)return true;
  if(avail){bool proven=true;for(const auto&ord:orders){ll A=amin,B=bmin;int add=avail;for(int q=0;q<m&&add;q++){int j=ord[q],i=pos[j],v=min(add,box.u[i]-box.l[i]);A+=ll(v)<<j;B+=ll(v)<<(m-1-j);add-=v;}if((__int128)A*B<goal){proven=false;break;}}if(proven)return true;}
  for(const auto& k:kk){bool all=true;for(int f=0;f<4;f++){const auto&pure=k.row[f][0];ll needed=(f<2?1:9)*ll(TARGET)*SCALE;for(int j=0;j<m;j++){int i=pos[j];needed+=pure.w[i]*deposit[i];}
   if(pure.lower(box,remain)<needed && k.row[f][1].lower(box,remain)<needed){all=false;break;}}
  if(all)return true;}
  return false;}
 bool fund(const Box&b,V&deposit,bool all)const{
  deposit={}; V free=b.l;vector<int> tasks;
  for(int j=0;j<m;j++){int i=pos[j],req=(j==0||j==m-1)?1:2;int use=(all||i==0)?min(req,free[i]):0;free[i]-=use;deposit[i]+=use;for(int q=use;q<req;q++)tasks.push_back(j);}
  // far sites first; can only use supplies inside.
  sort(tasks.begin(),tasks.end(),[&](int a,int v){return abs(a-l)>abs(v-l);});
  for(int j:tasks){int best=-1,dd=100;
   for(int k=0;k<m;k++){int i=pos[k],d=abs(k-j);if((all||i==0)&&free[i]>=(1<<d)&&(d<dd||(d==dd&&best>=0&&free[i]>free[pos[best]]))){best=k;dd=d;}}
   if(best<0)return false;int i=pos[best];free[i]-=1<<dd;deposit[i]+=1<<dd;}
  if(free[0]<1)return false;deposit[0]++;return true;}
};vector<Interval> rr;
int safeF(int y){return y<=1?2*y-3:(y-2)/2;}
bool treebound(const Box&b){ // exact with fixed pairs where possible; otherwise lower monotone
 for(int a=0;a<N;a++){
  int llw[MX]={},ul[MX]={},rlw[MX]={},ur[MX]={};bool active=false,sure=false;
  auto path=[&](int st,int step,int *lower,int*upper){bool act=false,force=false;lower[0]=upper[0]=0;
   for(int j=1;j<N;j++){int i=at(st+(j-1)*step);act|=b.u[i]>0;force|=b.l[i]>0;
    if(!act){lower[j]=upper[j]=0;continue;}int lo=b.l[i]+lower[j-1],hi=b.u[i]+upper[j-1];
    int fl=(lo<=1?2*lo-3:((lo&1)?(lo-3)/2:lo/2));
    int fu=(hi<=1?2*hi-3:((hi&1)?(hi-3)/2:hi/2));
    if(lo<hi){fl=min(fl,safeF(lo));if(hi>=2)fu=max(fu,hi/2);}
    lower[j]=force?fl:min(0,fl);upper[j]=force?fu:max(0,fu);}};
  path(a,1,llw,ul);path(at(a-1),-1,rlw,ur);
  for(int h=0;h<N;h++)if(b.l[at(a+h)]+llw[h]+rlw[N-1-h]>0)return true;
 }return false;}
int G(int x){return 2*x-3*max(0,(x+1)/2);} // negative integer "/" rounds toward zero but max truncates.
bool exact(const V&c,int z,int bound){
 for(int r=0;r<N;r++)for(int k=1;k<=3;k++)for(int e=0;e<N;e++){
  V first=c;first[r]-=k;int req[2][2]={}; // z->side, side->z
  for(int i=0;i<N;i++)if(i!=r){int d=at(i-e-1),rt=at(r-e-1),j=at(i+(d<rt?1:-1));
   if(i==z)req[0][j==at(z+1)]++;
   else if(j==z)req[1][i==at(z+1)]++;
   else{first[i]-=2;first[j]++;}}
  for(int x=req[0][0];x<=bound;x++)for(int y=req[0][1];x+y<=bound;y++){
   int inc=2*(x+y)+(r==z?k:0)-c[z];for(int u=req[1][0];u+req[1][1]<=inc;u++){int v=inc-u,tot=0;
    for(int d=1;d<N;d++){int i=at(z+d);tot+=first[i]+(d==1?y-2*v:0)+(d==N-1?x-2*u:0);if(d<N-1)tot=G(tot);}
    if(tot>=0&&tot%3==0)return true;}}
 }return false;}
Row price;int zmax,maxcut;ll nodes=0,pr_geom=0,pr_tree=0,pr_price=0,pr_cap=0,leaves=0,Nlimit=0;V failure; int capFar[4];
struct Caps{int L,t;vector<V> vs;vector<vector<int>> rect;};vector<Caps> caps;
void loadcaps(const char* file){ifstream f(file);int L,t,num;while(f>>L>>t>>num){Caps C;C.L=L;C.t=t;V v{};for(int u=0;u<num;u++){for(int j=0;j<2*L+1;j++)f>>v[j];C.vs.push_back(v);}set<V> states(C.vs.begin(),C.vs.end());for(V x:C.vs){vector<int> y;for(int a=0;;a++){V g=x;g[0]+=a;int mx=y.empty()?500:y.back();int b=0;while(b<=mx&&states.count(g)){b++;g[2*L]++;}if(!b)break;y.push_back(b-1);}C.rect.push_back(y);}caps.push_back(C);}}
bool capcontract(Box&b){
 // Replenish from all sites nearer the pivot than the cap. Include all selectable outward pure donations in separate test for p>=t.
 for(const auto&C:caps){int L=C.L,d=n-L,cc=2*L+1;ll val[2]={},out[2]={};
  for(int j=1;j<d;j++)for(int side=0;side<2;side++){int i=at((side?-1:1)*j);val[side]+=b.l[i]*(1<<(n-j));out[side]+=b.l[i]*(1<<j);}
  if(b.l[0]+(val[0]>>n)+(val[1]>>n)<C.t)continue;
  V vl,vu;vl.fill(100000);vu.fill(-1);bool any=false;
  vector<pair<int,int>> required;
  for(int jl=1;jl<=d;jl++)for(int jr=1;jr<=d;jr++){int g=b.l[0]-C.t,ul=0,ur=0;for(int side=0;side<2;side++){int sp=side?jr:jl,vin=0,vout=0;for(int i=1;i<d;i++){int v=b.l[at((side?-1:1)*i)];if(i<sp)vin+=v<<(n-i);else vout+=v<<i;}g+=vin>>n;if(side)ur=vout;else ul=vout;}if(g<0)continue;
  int a=ul>>d,bb=ur>>d;for(int i=0;i<=(g+ul)>>d;i++){int cost=max(0,(i<<d)-ul);int j=(ur+g-cost)>>d;bool covered=false;for(auto [aa,cc]:required)if(aa>=i&&cc>=j){covered=true;break;}if(!covered)required.push_back({i,j});}}
  for(int ii=0;ii<C.vs.size();ii++){const auto&v=C.vs[ii];bool ok=true;for(auto [a,bb]:required)if(a>=C.rect[ii].size()||C.rect[ii][a]<bb){ok=false;break;}if(!ok)continue;for(int j=0;j<cc;j++){int i=at(d+j);if(v[j]<b.l[i]||v[j]>b.u[i]){ok=false;break;}}
   if(!ok)continue;any=true;for(int j=0;j<cc;j++){vl[j]=min(vl[j],v[j]);vu[j]=max(vu[j],v[j]);}}
  if(!any)return false;for(int j=0;j<cc;j++){int i=at(d+j);b.l[i]=max(b.l[i],vl[j]);b.u[i]=min(b.u[i],vu[j]);}
 }return true;}
ll thrW;vector<Row> priceList;vector<ll> priceLimit;vector<int> allids;
bool dfs(Box b,const vector<int>&ids){
 nodes++;if(Nlimit&&nodes>Nlimit)return false;
 int remain=0;
 for(int pass=0;pass<3;pass++){
  int sl=0,su=0;for(int i=0;i<N;i++){b.u[i]=min(b.u[i],b.u[0]);b.l[0]=max(b.l[0],b.l[i]);if(b.l[i]>b.u[i])return true;sl+=b.l[i];su+=b.u[i];}
  if(sl>S||su<S)return true;
  for(int i=0;i<N;i++){b.l[i]=max(b.l[i],S-su+b.u[i]);b.u[i]=min(b.u[i],S-sl+b.l[i]);if(b.l[i]>b.u[i])return true;}
  for(auto& row:con)if(!row.prop(b)){pr_price++;return true;}
  if(!capcontract(b)){pr_cap++;return true;}
 }
 int sl=accumulate(b.l.begin(),b.l.begin()+N,0),su=accumulate(b.u.begin(),b.u.begin()+N,0);if(sl>S||su<S)return true;remain=S-sl;
 vector<int> sub;sub.reserve(ids.size());for(int d:ids)if(priceList[d].lower(b,remain)<=priceLimit[d])sub.push_back(d);
 if(sub.empty()){pr_price++;return true;}
 if(sub.size()==1){auto&pr=priceList[sub[0]];ll slack=priceLimit[sub[0]]-S;for(int i=0;i<N;i++)slack-=(pr.w[i]-1)*b.l[i];if(slack<0){pr_price++;return true;}for(int i=0;i<N;i++)if(pr.w[i]>1)b.u[i]=min<ll>(b.u[i],b.l[i]+slack/(pr.w[i]-1));}

 if(treebound(b)){pr_tree++;return true;}
 for(const auto&r:rr){V dep;if(r.fund(b,dep,true)&&r.check(b,remain,dep)){pr_geom++;return true;}}
 int branch=-1;double score=-1;
 for(int i=0;i<N;i++)if(b.l[i]!=b.u[i]){
  // Resolve high-price caps and zero/positive ambiguities first. Favor larger uncertain interval near pivot if empty all along an arm.
  int w=b.u[i]-b.l[i];double v=(2.0+min(9,dist(i,0)))*((b.l[i]==0)?2.5:1.0)*log2(w+1);
  if(i==0)v*=1.6;if(v>score){score=v;branch=i;}}
 if(branch<0){leaves++;int d=sub[0],z=0;for(int i=1;i<N;i++)if(priceList[d].w[i]>priceList[d].w[z])z=i;if(exact(b.l,z,priceLimit[d]/priceList[d].w[z]))return true;failure=b.l;return false;}
 int i=branch,m=(b.l[i]+b.u[i])/2;
 if(b.l[i]==0&&b.u[i]>=2&&dist(i,0)>=3)m=1;
 Box c=b;c.u[i]=m;if(!dfs(c,sub))return false;b.l[i]=m+1;return dfs(b,sub);
}
int main(int ac,char**av){n=atoi(av[1]);N=2*n;H=1<<n;S=2*H-1;TARGET=S+6;SCALE=1ll<<(2*n+2);if(ac>4)Nlimit=atoll(av[4]);
 loadcaps(av[3]);for(int rad=1;rad<=n;rad++)for(int l=0;l<n;l++)for(int r=0;r<n;r++)if(max(l,r)==rad&&l+r>=1&&l+r<N-1&&l+r<=n+2){Interval q;q.init(l,r);rr.push_back(q);}
 ifstream f(av[2]);int id,lo,hi,nh;while(f>>id>>lo>>hi>>nh){Box b;con.clear();priceList.clear();priceLimit.clear();allids.clear();
 Bound envelope;envelope.a.fill(1ll<<28);ll D0=1<<22;
 for(int d=0;d<nh;d++){Row q;ll sf=0;for(int i=0;i<N;i++){int h;f>>h;q.w[i]=1ll<<h;sf+=q.w[i];}ll W=2*sf-1;q.init();priceList.push_back(q);priceLimit.push_back(W);allids.push_back(d);
 for(int i=0;i<N;i++)envelope.a[i]=min(envelope.a[i],(q.w[i]-1)*D0/max(1ll,W-S));}
 envelope.rhs=D0;envelope.init();con.push_back(envelope);
 for(auto&r:rr){int B=1;for(int j=0;j<r.m;j++)B+=(j==0||j==r.m-1?1:2)*(1<<abs(j-r.l));if(B+4>lo)continue;
 // omit all but shorter symmetric/near-symmetric intervals for speed (only loses pruning)
 if(abs(r.l-r.r)>2||r.m<3)continue;ll D=1ll<<max(r.l,r.r);
 Bound y;y.a.fill(-2ll*S*D);for(int j=0;j<r.m;j++){int d=abs(j-r.l);y.a[r.pos[j]]=ll(lo-B)*((D<<d)+(D>>d)-2*D);}
 y.rhs=D*(2ll*S*(B+5)+25);y.init();con.push_back(y);}
 for(int s:{-1,1}){Bound y;int near=at(s);for(int i=0;i<N;i++){int d=min(dist(i,0),dist(i,near));y.a[i]=-3ll*((1<<n)-(1<<(n-d)));}y.a[near]+=2ll<<n;y.rhs=0;y.init();con.push_back(y);}
 b.l[0]=lo;for(int i=0;i<N;i++)b.u[i]=hi;
 nodes=pr_geom=pr_tree=pr_price=pr_cap=leaves=0;bool ok=dfs(b,allids);printf("%d %s nodes %lld geom %lld tree %lld price %lld cap %lld exact %lld",id,ok?"OK":Nlimit&&nodes>Nlimit?"LIMIT":"FAIL",nodes,pr_geom,pr_tree,pr_price,pr_cap,leaves);if(!ok&&(!Nlimit||nodes<=Nlimit))for(int i=0;i<N;i++)printf(" %d",failure[i]);puts("");fflush(stdout);}
}

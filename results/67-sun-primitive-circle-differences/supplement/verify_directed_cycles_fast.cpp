// Same exact edge oracle as sum, with a bit-parallel search for insertion positions.
#define main original_cycle_program_main
#include "verify_undirected_cycles.cpp"
#undef main
struct Fast{
 Graph& G;unsigned p,n,nb;
 vector<U> plus,minus,base;
 vector<unsigned> s,v;
 Fast(Graph& g):G(g),p(g.p),n(g.n),nb((p+63)/64),
   plus((2*p+128)/64,0),minus((2*p+128)/64,0),base(nb,0),s(p){
  auto set=[](vector<U>&B,unsigned i){B[i>>6]|=1ULL<<(i&63);};
  for(unsigned i=0;i<p;++i)if(G.primitive[i]){
    set(plus,i);set(plus,i+p);
    unsigned j=i?p-i:0;set(minus,j);set(minus,j+p);
  }
  for(unsigned u:G.qr)set(base,u);
  v.reserve(n);
 }
 static U at(const vector<U>&B,unsigned i){
  unsigned o=i&63,j=i>>6;
  return (B[j]>>o)|(o?B[j+1]<<(64-o):0);
 }
 U certify()const{
  unsigned start=v[0],cur=start;
  U sig=0xcbf29ce484222325ULL;
  for(unsigned i=0;i<n;++i){
   if(cur>=p||!(base[cur>>6]>>(cur&63)&1)||(i&&cur==start)||s[cur]>=p||!G.edge(cur,s[cur],true))
     throw runtime_error("directed exact cycle check failed");
   sig=(sig^cur)*0x100000001b3ULL;cur=s[cur];
  }
  if(cur!=start)throw runtime_error("directed exact closure failed");
  return sig?sig:1;
 }
 U solve(){
  for(unsigned tr=0;tr<12;++tr){
   rng=U(p)*0x137d49aee2a4a03bULL+tr*0x9e3779b97f4a7c15ULL+739;
   v.clear();
   vector<U> unused=base;
   auto clear=[&](unsigned i){unused[i>>6]&=~(1ULL<<(i&63));};
   bool tri=false;
   for(unsigned it=0;it<40000&&!tri;++it){
    unsigned a=G.qr[rand_index(n)],b=G.qr[rand_index(n)],c=G.qr[rand_index(n)];
    if(a==b||b==c||a==c||!G.edge(a,b,true)||!G.edge(b,c,true)||!G.edge(c,a,true))continue;
    clear(a);clear(b);clear(c);
    v={a,b,c};s[a]=b;s[b]=c;s[c]=a;tri=true;
   }
   if(!tri)continue;
   unsigned cut=max(384U,n/12),stop=n>cut?n-cut:0;
   while(v.size()<stop){
    unsigned a=0,w=0,j=0;U hit=0;
    auto test=[&](unsigned u,unsigned b)->U{
     if(!unused[b])return 0ULL;
     unsigned z=s[u],x=b<<6;
     return unused[b]&at(minus,p+x-u)&at(plus,p+x-z);
    };
    for(unsigned it=0;it<1200;++it){
     a=v[rand_index(v.size())];j=rand_index(nb);
     if((hit=test(a,j)))break;
    }
    if(!hit)break; // fallback starts from the still-valid cycle
    unsigned b=(j<<6)+__builtin_ctzll(hit);
    w=s[a];s[a]=b;s[b]=w;clear(b);v.push_back(b);
   }
   vector<unsigned> pending;
   pending.reserve(n-v.size());
   for(unsigned j=0;j<nb;++j){
    U x=unused[j];
    while(x){pending.push_back((j<<6)+__builtin_ctzll(x));x&=x-1;}
   }
   while(!pending.empty()){
    size_t sz=pending.size(),left=0;const unsigned undef=p;
    for(unsigned b:pending){
     unsigned A=undef;
     auto ok=[&](unsigned a){return G.edge(a,b,true)&&G.edge(b,s[a],true);};
     for(unsigned it=0;it<1024;++it){
      unsigned a=v[rand_index(v.size())];
      if(ok(a)){A=a;break;}
     }
     if(A==undef)for(unsigned a:v)if(ok(a)){A=a;break;}
     if(A==undef){pending[left++]=b;continue;}
     s[b]=s[A];s[A]=b;v.push_back(b);
    }
    pending.resize(left);
    if(left==sz)break;
   }
   if(v.size()==n)return certify();
  }
  return G.solve(true); // independently verified original insertion fallback
 }
};
int main(int argc,char**argv){
 if(argc<4)return 2;
 string file=argv[1];unsigned index=stoul(argv[2]),total=stoul(argv[3]);
 unsigned minimum=argc>4?stoul(argv[4]):501;
 ifstream in(file);unsigned p,d,k,n,s,t,ii=0;unsigned failed=0,done=0;
 while(in>>p>>d>>k>>n>>s>>t){
  if(p<minimum)continue;
  if(ii++%total!=index)continue;
  bool prime=p>2 && p%4==3;
  for(unsigned z=2;z<=p/z&&prime;++z)if(p%z==0)prime=false;
  if(!prime)throw runtime_error("invalid prime input");
  Graph G(p);U h=Fast(G).solve();
  if(!h){++failed;cout<<"FAIL "<<p<<" diff3"<<endl;}
  else cout<<p<<" diff3 "<<h<<endl;
  ++done;
 }
 cout<<"DONE "<<index<<"/"<<total<<" processed "<<done<<" failed "<<failed<<endl;
 return failed?1:0;
}

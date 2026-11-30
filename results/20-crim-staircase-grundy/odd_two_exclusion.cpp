#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
struct W{
 array<uint8_t,16>a{};
 int k=0;
 U key=0;
};
static U P[17];
static vector<uint8_t> mem[7];
static inline int clip(int z){return z<=5?z:4+(z&1);}
static inline bool L(int a,int b){return a==1&&(b&1);}
static inline bool R(int a,int b){return b==1&&(a&1);}
static inline int parity(W const&w){
 int z=0;for(int i=0;i<2*w.k;++i)z^=w.a[i]&1;return z;
}
static inline int f(W const&w){
 int l=0,r=0,k=w.k;
 while(l<k&&L(w.a[2*l],w.a[2*l+1]))++l;
 while(r<k&&R(w.a[2*(k-r-1)],w.a[2*(k-r)-1]))++r;
 return min(k,l+r);
}
static inline U loss_key(W const&w,int i){
 if(i==0)return w.key/25;
 if(i==2*w.k-1)return w.key%P[i-1];
 int merged=clip(w.a[i-1]+w.a[i+1])-1;
 return w.key%P[i-1]+merged*P[i-1]+(w.key/P[i+2])*P[i];
}
static inline W from(U key,int k){
 W w;w.k=k;w.key=key;
 for(int i=0;i<2*k;++i){w.a[i]=key%5+1;key/=5;}
 return w;
}
static inline U child_key(W const&w,int i){return w.a[i]>1?w.key-P[i]:loss_key(w,i);}
static inline int ck(W const&w,int i){return w.k-(w.a[i]==1);}
static inline int low5(U z,int k);
static inline int mexflag(int mask){return __builtin_ctz(unsigned(~mask|8));}
static inline int low5(U z,int k){
 if(!k)return 0;
 auto &x=mem[k][z];
 if(x!=4)return x;
 W w=from(z,k);
 if(!parity(w)&&!(f(w)&1))return x=0;
 int mask=0;
 for(int i=0;i<2*k;++i){
  mask|=1<<low5(child_key(w,i),ck(w,i));
  if((mask&7)==7)return x=3;
 }
 return x=mexflag(mask);
}
static inline bool pat(W const&w){
 auto const &a=w.a;
 if(a[4]!=1||a[5]!=1||a[6]!=1||a[7]!=1)return false;
 if(a[0]!=1||a[2]!=1||a[3]<3||!(a[3]&1)||!(a[8]&1)||a[8]<3||
    a[9]!=1||a[11]!=1)return false;
 return ((a[1]&1)&&!(a[10]&1)) || (!(a[1]&1)&&(a[10]&1));
}
static inline bool even6(U z){
 auto &x=mem[6][z];
 if(x!=4)return x;
 W w=from(z,6);
 if(!(f(w)&1))return x=0;
 for(int i=0;i<12;i++){
  if(w.a[i]==1){
   if(low5(loss_key(w,i),5)==2)return x=0;
  }else{
   --w.a[i];bool p=pat(w);++w.a[i];
   if(p)return x=0;
  }
 }
 return x=1;
}
static uint64_t checked=0, h2=0;
static void show(W const&w){
 for(int i=0;i<2*w.k;i+=2)cout<<"("<<int(w.a[i])<<","<<int(w.a[i+1])<<") ";
 cout<<endl;
}
static void fail(W const&w,char const *msg){
 cout<<"FAIL: "<<msg<<" ";show(w);exit(1);
}
static void verify_odd6(W const&w){
 ++checked;
 bool target=pat(w);
 bool seen1=false,known2=false,possible2=false;
 for(int i=0;i<12;++i)if(w.a[i]==1){
  int g=low5(loss_key(w,i),5);
  if(g==1)seen1=true;
  if(g==2)known2=possible2=true;
 }
 if(target&&!seen1)fail(w,"template has g=1");
 if(!target&&!seen1)return;
 if(target&&possible2)fail(w,"template has block-loss child g=2");
 if(!target&&known2)return;
 for(int i=0;i<12;++i)if(w.a[i]>1){
  U y=w.key-P[i];
  bool g2=even6(y);
  bool g2b=(w.a[i]==4)?even6(w.key+P[i]):g2;
  if(target&&(g2||g2b))fail(w,"template can have decrement g=2");
  if(!target&&g2&&g2b)return;
 }
 if(!target)fail(w,"outside template no guaranteed g=2 child");
 ++h2;
}
static void enum_odd6(W&w,int i,int p){
 if(i==12){if(p)verify_odd6(w);return;}
 U k=w.key;
 for(int a=1;a<=5;++a){
  w.a[i]=a;w.key=k+(a-1)*P[i];
  enum_odd6(w,i+1,p^(a&1));
 }
 w.key=k;
}

static bool odd6_1(W const&w){
 for(int i=0;i<12;++i)if(w.a[i]==1 && low5(loss_key(w,i),5)==1)return false;
 return true;
}
static bool odd1(W const&w){
 if(w.k==6)return odd6_1(w);
 if(L(w.a[0],w.a[1]) && odd1(from(w.key/25,w.k-1)))return false;
 if(R(w.a[2*w.k-2],w.a[2*w.k-1]) && odd1(from(w.key%P[2*w.k-2],w.k-1)))return false;
 return true;
}
static bool h2child(U z,int k,int isodd){
 if(k<=5)return low5(z,k)==2;
 if(k==6)return isodd?pat(from(z,k)):even6(z);
 if(isodd)return false;
 W w=from(z,k);
 if(!(f(w)&1))return false;
 if(k==8)return true;
 assert(k==7);
 for(int i=0;i<14;++i)if(w.a[i]==1&&pat(from(loss_key(w,i),6)))return false;
 return true;
}
static uint64_t counts[9]{};
static void verify_large(W const&w){
 assert(parity(w));
 ++counts[w.k];
 if(odd1(w))return;
 for(int i=0;i<2*w.k;++i){
  int childk=ck(w,i);
  bool oddchild=false;
  if(w.a[i]==1){
   if(i==0)oddchild=L(w.a[0],w.a[1]);
   else if(i==2*w.k-1)oddchild=R(w.a[2*w.k-2],w.a[2*w.k-1]);
  }
  if(!h2child(child_key(w,i),childk,oddchild))continue;
  if(w.a[i]==4&&!h2child(w.key+P[i],childk,false))continue;
  return;
 }
 fail(w,"large odd no guaranteed g=2 option");
}
static void thin_or_Z(W&w,int i,int p,int Z){
 if(i==w.k){
  if(p&&(Z<0||(f(w)&1)))verify_large(w);
  return;
 }
 U old=w.key;
 if(i==Z){
  w.a[2*i]=w.a[2*i+1]=2;w.key=old+P[2*i]+P[2*i+1];
  thin_or_Z(w,i+1,p,Z);
 }else{
  w.a[2*i]=w.a[2*i+1]=1;
  thin_or_Z(w,i+1,p,Z);
  for(int e=2;e<=5;++e){
   w.a[2*i+1]=e;w.key=old+(e-1)*P[2*i+1];
   thin_or_Z(w,i+1,p^((e+1)&1),Z);
  }
  w.a[2*i+1]=1;
  for(int e=2;e<=5;++e){
   w.a[2*i]=e;w.key=old+(e-1)*P[2*i];
   thin_or_Z(w,i+1,p^((e+1)&1),Z);
  }
 }
 w.key=old;
}
static void handles(W&w,int l,int r,int i){
 if(i==l+r){verify_large(w);return;}
 bool left=i<l;
 int j=left?i:w.k-1-(i-l);
 int p=left?i+1:i-l+1;
 int end=left?l:r;
 U old=w.key;
 for(int e:{1,3,5}){
  if(e>1&&((p^end)&1)==0)continue;
  w.a[2*j]=left?1:e;w.a[2*j+1]=left?e:1;
  w.key=old+(e-1)*P[2*j+left];
  handles(w,l,r,i+1);
 }
 w.key=old;
}
static void core7(W&w,int l,int r,int i,int d,int p,bool thick){
 if(i==d){
  if(thick&&p)handles(w,l,r,0);
  return;
 }
 int j=l+i;
 U old=w.key;
 for(int a=1;a<=5;++a)for(int b=1;b<=5;++b){
  if((i==0&&L(a,b))||(i==d-1&&R(a,b)))continue;
  w.a[2*j]=a;w.a[2*j+1]=b;
  w.key=old+(a-1)*P[2*j]+(b-1)*P[2*j+1];
  core7(w,l,r,i+1,d,p^((a+b)&1),thick||(a>1&&b>1));
 }
 w.key=old;
}
int main(int argc,char**argv){
 P[0]=1;
 for(int i=1;i<=16;++i)P[i]=P[i-1]*5U;
 for(int k=1;k<=6;++k)mem[k].assign(P[2*k],4);
 W w;w.k=6;
 {
  enum_odd6(w,0,0);
  cout<<checked<<" odd six-block types, exact h2 template count "<<h2<<endl;
 }
 w=W();w.k=7;thin_or_Z(w,0,0,-1);
 cout<<"Thin k7 verifications "<<counts[7]<<endl;
 for(int z=0;z<7;++z){w=W();w.k=7;thin_or_Z(w,0,0,z);}
 cout<<"Thin/Z k7 verifications "<<counts[7]<<endl;
 w=W();w.k=7;
 for(int s=2;s<=6;s+=2)for(int l=(s+1)/2;l<=s;++l){
  int r=s-l;core7(w,l,r,0,7-s,0,false);
  cout<<"k7 with guards left="<<l<<" right="<<r<<" cumulative "<<counts[7]<<endl;
 }
 w=W();w.k=8;thin_or_Z(w,0,0,-1);
 cout<<"Thin k8 verifications "<<counts[8]<<endl;
 cout<<"ALL ODD VERIFIED"<<endl;
}

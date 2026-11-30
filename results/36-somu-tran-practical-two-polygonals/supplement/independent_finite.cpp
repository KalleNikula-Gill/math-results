#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
int main(){
 const int H=13530402;
 std::vector<int> spf(H+1);
 for(int d=2;d<=H/d;d++)if(spf[d]==0)
  for(int j=d*d;j<=H;j+=d)if(spf[j]==0)spf[j]=d;
 std::vector<uint8_t> practical(H+1);practical[1]=1;
 uint64_t pc=1;
 for(int n=2;n<=H;n+=2){
  uint64_t divisor_sum=1;int a=n;bool good=true;
  while(a>1){
    int p=spf[a]?spf[a]:a;
    if(uint64_t(p)>divisor_sum+1){good=false;break;}
    uint64_t z=1, pw=1;
    do{a/=p;pw*=p;z+=pw;}while(a%p==0);
    divisor_sum*=z;
  }
  practical[n]=good;pc+=good;
 }
 std::cout<<"practical through "<<H<<": "<<pc<<std::endl;
 for(int s:{4,5,6,7,8,10}){
   const int limit=s==4?12528150:s==8?13530402:13363360;
   auto P=[s](int x){return (s-2)*x*(x-1)/2+x;};
   std::vector<int>a;
   for(int t=0;P(t)<limit;t++)a.push_back(P(t));
   std::vector<int> v;
   for(int j=0;j<40;j++)for(int k=0;k<=j;k++)v.push_back(a[j]+a[k]);
   std::sort(v.begin(),v.end());v.erase(std::unique(v.begin(),v.end()),v.end());
   uint64_t fallback=0,trials=0;int used=0;
   for(int n=1;n<limit;n++){
    bool good=false;
    for(int p:v){
      if(p>=n)break;if(practical[n-p]){used=std::max(used,p);good=true;break;}
    }
    if(!good){
      ++fallback;
      for(size_t x=0;x<a.size()&&2*a[x]<n&&!good;x++)
        for(size_t y=x;y<a.size()&&a[x]+a[y]<n;y++){
          ++trials;if(practical[n-a[x]-a[y]]){good=true;break;}
        }
    }
    if(!good){std::cout<<"COUNTEREXAMPLE "<<s<<' '<<n<<std::endl;return 1;}
   }
   std::cout<<"s="<<s<<" verified n=1.."<<limit-1<<" fallback="<<fallback<<" fallback trials="<<trials<<" greatest early sum="<<used<<std::endl;
 }
}

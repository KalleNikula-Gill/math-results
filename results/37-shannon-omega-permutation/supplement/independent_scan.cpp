#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
// No choice is inferred when the largest available color-head is unknown.
int main(int argc,char** argv){
 const unsigned H=argc>1?strtoul(argv[1],nullptr,10):20000000;
 const unsigned N=argc>2?strtoul(argv[2],nullptr,10):H/2;
 std::vector<uint8_t> o(H+1);
 for(unsigned p=2;p<=H;p++)if(!o[p])for(unsigned v=p;v<=H;v+=p)o[v]++;
 std::array<unsigned,16> h;h.fill(H+1);unsigned maxc=0;
 for(unsigned j=3;j<=H;j++){h[o[j]]=std::min(h[o[j]],j);maxc=std::max(maxc,(unsigned)o[j]);}
 int pre2=0,pre1=1;
 for(unsigned i=3;i<=N;i++){
  unsigned key=H+1;int col=-1;
  for(unsigned j=1;j<=maxc;j++)if((int)j!=pre1&&(int)j!=pre2&&h[j]<key){key=h[j];col=j;}
  if(col<0){std::cout<<"sieve limit "<<i<<std::endl;return 0;}
  if(key==i)std::cout<<"fixed "<<i<<std::endl;
  if(i%10000000==0)std::cout<<"step "<<i<<" gives "<<key<<std::endl;
  pre2=pre1;pre1=col;
  unsigned j=key+1;while(j<=H&&o[j]!=col)++j;h[col]=j;
 }
 std::cout<<"exact range through "<<N<<std::endl;
}

// std C++17 exact reference, no implicit cyclic event ordering or a-symmetry.
// g++ -O3 -mpopcnt -std=c++17 reference.cpp -o /tmp/cy53ref
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <utility>
#include <vector>
using namespace std;
struct Q {int j,k;}; // j/(p*k) at a fixed p.
struct Less {bool operator()(Q a,Q b)const{return a.j*b.k<b.j*a.k;}};
struct V {int y[2][23]; unsigned low[2]; int a,v0;};
int red(int n,int d){int x=n%d;return x<0?x+d:x;}

int verify(int p,int r,int claim) {
    int h=1;for(;h*r%p!=1;++h){}
    set<Q,Less> yy;
    for(int d=1;d<p;++d)for(int j=0;j<=p*d;++j)yy.insert({j,d});
    vector<V> vv;
    for(int a=1;a<p;++a)for(int v0=0;v0<p;++v0){
        V v{};v.a=a;v.v0=v0;
        for(int e=0;e<2;++e)for(int m=0;m<p;++m){
            int z=red(v0-h*a*m-e*a,p);
            v.y[e][m]=z;
            if(z<h)v.low[e]|=1u<<m;
        }
        vv.push_back(v);
    }
    const unsigned pmask=(1u<<p)-1;
    uint64_t cells=0,tests=0,resolved=0;
    bool attained=false;
    auto prev=yy.begin(); auto next=prev; ++next;
    for(;next!=yy.end();++next,++prev){
        int D=2*p*prev->k*next->k, n=prev->j*next->k+next->j*prev->k;
        int delta=D/p, H=(p-h)*delta;
        vector<int> xx{0,D};
        int ym[23];
        for(int m=0;m<p;++m){
            ym[m]=m*n%D;
            xx.push_back(ym[m]);xx.push_back((ym[m]+H)%D);
        }
        sort(xx.begin(),xx.end());xx.erase(unique(xx.begin(),xx.end()),xx.end());
        for(unsigned xi=1;xi<xx.size();++xi){
            ++cells;
            int X=xx[xi-1]+xx[xi]; // x = X/(2D).
            int u[23]; unsigned low=0;
            for(int m=0;m<p;++m){
                u[m]=red(X-2*ym[m],2*D);
                if(u[m]<2*H)low|=1u<<m;
            }
            for(const auto& v:vv){
                ++tests;
                unsigned high=pmask^low;
                unsigned A=(low&v.low[0])|(high&~v.low[0]);
                unsigned B=(low&v.low[1])|(high&~v.low[1]);
                int pos=__builtin_popcount(low&v.low[0])+__builtin_popcount(high&~v.low[1]);
                int neg=__builtin_popcount(high&~v.low[0])+__builtin_popcount(low&v.low[1]);
                if(max(pos,neg)<claim || (attained && max(pos,neg)==claim))continue;
                ++resolved;
                pair<int,int> ev[46];
                int ne=0;
                for(int e=0;e<2;++e){
                    auto bits=e?B:A;
                    while(bits){
                        int m=__builtin_ctz(bits);bits&=bits-1;
                        bool plus=(low>>m)&1u;
                        int idx=u[m]+2*v.y[e][m]*delta-(plus?0:2*D);
                        assert(0<=idx && idx<2*D);
                        ev[ne++]={idx,plus^(e!=0)?1:-1};
                    }
                }
                sort(ev,ev+ne);
                int z=0;
                for(int j=0;j<ne;++j){
                    if(j) assert(ev[j-1].first<ev[j].first);
                    z+=ev[j].second;
                    if(abs(z)>claim){
                        cerr<<"UPWARD MISMATCH: "<<p<<" "<<r<<" "<<z<<" y "<<n<<"/"<<D<<" x "<<X<<"/"<<(2*D)<<" a "<<v.a<<" v0 "<<v.v0<<"\n";
                        return 1;
                    }
                    if(abs(z)==claim)attained=true;
                }
                assert(z==0);
            }
        }
    }
    cout<<p<<" "<<r<<" claimed "<<claim<<" verified "<<attained<<"; cells "<<cells<<"; tuples "<<tests<<"; sorted "<<resolved<<endl;
    return !attained;
}

int main(int argc,char**argv){
    int p=argc>1?atoi(argv[1]):0;
    int r=argc>2?atoi(argv[2]):0;
    const vector<pair<int,vector<int>>> table={
        {13,{7,7,7,8,8,7,7,8,8,7,7,7}},
        {17,{9,9,9,10,10,9,10,9,9,10,9,10,10,9,9,9}},
        {19,{10,10,10,12,11,9,11,11,10,10,11,11,9,11,12,10,10,10}},
        {23,{12,12,12,14,14,11,13,11,14,13,12,12,13,14,11,13,11,14,14,12,12,12}}};
    for(const auto& [pp,row]:table)if(!p||p==pp)
        for(int j=1;j<pp;++j)if(!r||r==j)
            if(verify(pp,j,row.at(j-1)))return 1;
    return 0;
}

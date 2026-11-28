// Verify two-vertex deletions for the order-23 determinant threshold.
// Build with c++ -std=c++17 -O3 verify_two_vertices.cpp -lgmpxx -lgmp -o verify_two_vertices
// The optional argument selects one pinned entry (-5, -1, 3 or 7).
#include "order23_common.hpp"

struct Signature { int cost, x, y; };
struct Profile {
    i64 cost, U, V, A, B, C;
    Vec word;
};
struct Bin { int block, x, y, size; };

struct Search {
    int edge, detK;
    cpp_int B22;
    std::vector<Signature> signatures;
    i64 total = 0, survivors = 0;
    explicit Search(int a) : edge(a), detK(529-a*a), B22(maximum_deletion()) {
        for (int x : {-5,-1,3,7}) for (int y : {-5,-1,3,7}) {
            int c = quadratic(x,y);
            if (c*B22 <= detK*(23*B22-threshold))
                signatures.push_back({c,x,y});
        }
        std::sort(signatures.begin(), signatures.end(),
                  [](auto& x, auto& y) { return x.cost < y.cost; });
    }

    i64 quadratic(i64 x, i64 y) const {
        return 23*(x*x+y*y)-2*edge*x*y;
    }

    std::vector<Profile> catalog(int s, i64 L, i64 slack) const {
        i64 w = L/(5+s), c0 = signatures.front().cost;
        std::vector<Profile> out;
        Vec word;
        auto visit = [&](auto&& self, int first, i64 extra, i64 x, i64 y,
                         i64 xx, i64 xy, i64 yy) -> void {
            if (int(word.size()) == s) {
                i64 A=L*xx-w*x*x, B=L*xy-w*x*y, C=L*yy-w*y*y;
                i64 e=23*(A+C)-2*edge*B-5*w*s*c0;
                if (e <= slack) out.push_back({e,w*x,w*y,A,B,C,word});
                return;
            }
            for (int j = first; j < int(signatures.size()); ++j) {
                auto v = signatures[j];
                i64 e = extra+v.cost-c0;
                if (5*w*e > slack) break;
                word.push_back(j);
                self(self, j, e, x+v.x, y+v.y, xx+v.x*v.x,
                     xy+v.x*v.y, yy+v.y*v.y);
                word.pop_back();
            }
        };
        visit(visit,0,0,0,0,0,0,0);
        std::sort(out.begin(),out.end(),[](const auto& x,const auto& y) {
            return x.cost < y.cost || (x.cost == y.cost && x.word < y.word);
        });
        return out;
    }

    void check_moments(const std::vector<const Profile*>& chosen, i128 value) {
        ++total;
        std::vector<Bin> bins{{-2,0,0,1},{-1,0,0,1}};
        for (int j=0; j<int(chosen.size()); ++j) {
            std::map<int,int> counts;
            for (int id : chosen[j]->word) ++counts[id];
            for (auto [id,s] : counts) {
                auto v=signatures[id]; bins.push_back({j,v.x,v.y,s});
            }
        }
        std::stable_sort(bins.begin()+2,bins.end(),
                         [](auto& x,auto& y){ return x.size<y.size; });
        int n=bins.size();
        Matrix H(n,Vec(n));
        for (int i=0;i<n;++i) for (int j=0;j<=i;++j) {
            int g;
            if (i==j) g=3;
            else if (i==1) g=edge;
            else if (j==0) g=bins[i].x;
            else if (j==1) g=bins[i].y;
            else g=bins[i].block==bins[j].block ? 3 : -1;
            H[i][j]=H[j][i]=g*bins[i].size*bins[j].size+(i==j ? 20*bins[i].size : 0);
        }
        Matrix Q=inverse_mod(H);
        for (int i=0;i<n;++i) for (int j=0;j<n;++j)
            Q[i][j]=mod(20LL*Q[i][j]-(i==j ? inverse(bins[i].size,P) : 0),P);
        Span span(n*(n+1)/2);
        Vec t(n,1);
        auto visit=[&](auto&& self, int i, i64 v)->void {
            if (i==n) {
                if (v%P) return;
                Vec f;
                for (int j=0;j<n;++j) for (int k=0;k<=j;++k) f.push_back(t[j]*t[k]);
                span.adjoin(std::move(f));
                return;
            }
            i64 mixed=0;
            for(int j=0;j<i;++j) mixed+=2LL*t[j]*Q[i][j];
            for(int s=-bins[i].size;s<=bins[i].size;s+=2) {
                t[i]=s;
                self(self,i+1,v+s*(mixed+i64(s)*Q[i][i]));
            }
        };
        visit(visit,1,3+Q[0][0]);
        Vec target;
        for (int i=0;i<n;++i) for (int j=0;j<=i;++j) target.push_back(H[i][j]);
        if (span.adjoin(std::move(target))) return;
        ++survivors;
        // One line of JSON for the independent first-column refinement in Python.
        std::cout << "{\"edge\":" << edge << ",\"value\":" << i64(value) << ",\"blocks\":[";
        for (int i=0;i<int(chosen.size());++i) {
            if(i) std::cout << ',';
            std::cout << '[';
            for (int j=0;j<int(chosen[i]->word.size());++j) {
                if(j) std::cout << ',';
                auto v=signatures[chosen[i]->word[j]];
                std::cout << '[' << v.x << ',' << v.y << ']';
            }
            std::cout << ']';
        }
        std::cout << "]}" << std::endl;
    }

    void process(const Vec& b) {
        const BlockData base(b);
        const i64 L=base.L, R=base.R;
        const cpp_int D0=base.det*detK;
        if (D0 < threshold) return;
        const i64 units=40*L*detK;
        i64 lo=0, hi=units+1;
        while(lo+1<hi) {
            i64 mid=(lo+hi)/2;
            if (D0*(units-mid)*(units-mid) >= threshold*units*units) lo=mid;
            else hi=mid;
        }
        const i64 Wmax=lo, Wmin=5*(4*L-R)*signatures.front().cost;
        const i64 slack=Wmax-Wmin;
        if (slack<0) return;
        std::map<int,std::vector<Profile>> catalogs;
        for (int s:b) if (!catalogs.count(s)) catalogs[s]=catalog(s,L,slack);
        std::vector<const std::vector<Profile>*> pools;
        for (int s:b) pools.push_back(&catalogs[s]);

        // det G = det(D)*F/(20 L R)^2. Factor det(D)=sf*root^2,
        // then F must be sf times a square. F fits well inside 128 bits.
        std::map<int,int> exponent;
        auto factor=[&](i64 v,int mul) {
            for(int p=2;i64(p)*p<=v;++p) while(v%p==0) {
                exponent[p]+=mul; v/=p;
            }
            if(v>1) exponent[int(v)]+=mul;
        };
        factor(4,20); factor(5,21-int(b.size()));
        for(int s:b) factor(5+s,1);
        factor(R,1); factor(L,-1);
        cpp_int sf0=1, root0=1;
        for(auto [p,e]:exponent) {
            assert(e>=0);
            if(e%2) sf0*=p;
            root0*=power(p,e/2);
        }
        assert(sf0*root0*root0==base.det);
        i128 sf=as128(sf0),root=as128(root0);
        i64 denom=20*L*R;
        i128 minF=as128((threshold*denom*denom+base.det-1)/base.det);
        std::array<bool,97> square_residue{};
        for (int j=0;j<97;++j) square_residue[j*j%97]=true;
        int small=int(mpz_fdiv_ui(base.det.get_mpz_t(),97));
        std::vector<const Profile*> chosen(b.size());

        auto visit=[&](auto&& self,int i,int minindex,i64 e,i64 U,i64 V,
                       i64 A,i64 B,i64 C)->void {
            if(i==int(b.size())) {
                if (R*(Wmin+e)+5*quadratic(U,V)>=(Wmax+1)*R) return;
                i64 aa=23*denom-R*A-5*U*U, bb=edge*denom-R*B-5*U*V,
                    cc=23*denom-R*C-5*V*V;
                if(aa<=0 || cc<=0) return;
                i128 F=i128(aa)*cc-i128(bb)*bb;
                if(F<minF || F%sf) return;
                if(small && !square_residue[mod(small*i64(F%97),97)]) return;
                i128 q=F/sf, t=integer_root(q);
                if(t*t!=q) return;
                i128 num=sf*root*t, divisor=i128(denom)*(1<<22);
                if(num%divisor || num/divisor<T) return;
                check_moments(chosen,num/divisor);
                return;
            }
            const auto& pool=*pools[i];
            for(int j=minindex;j<int(pool.size());++j) {
                const auto& p=pool[j];
                if(e+p.cost>slack) break;
                chosen[i]=&p;
                bool same=i+1<int(b.size()) && b[i+1]==b[i];
                self(self,i+1,same?j:0,e+p.cost,U+p.U,V+p.V,
                     A+p.A,B+p.B,C+p.C);
            }
        };
        visit(visit,0,0,0,0,0,0,0,0);
    }
};

int main(int argc,char** argv) {
    for (int a : {7,-5,3,-1}) {
        if(argc>1 && a!=std::stoi(argv[1])) continue;
        Search search(a);
        for(const Vec& b:partitions(21)) search.process(b);
        std::cout << "{\"summary\":" << a << ",\"square_cases\":" << search.total
                  << ",\"survivors\":" << search.survivors << "}" << std::endl;
    }
}

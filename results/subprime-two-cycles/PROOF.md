# Subprime recurrence 2-cycles: proof under stated section restriction, counterexample to literal extension

Source: Ponomarenko, Rhinehart, Schwarz, Tong, *On Subprime Recurrences*, American Mathematical Monthly 133 (March 2026), 275–280, Conjecture 10, DOI 10.1080/00029890.2025.2594388. The section restricts c1 and c2 to nonzero integers; Conjecture 10's displayed sentence uses integers. This note handles both readings.

Write B(z)=1 if |z| is not composite, and B(z)=lpf(|z|) otherwise, so C(z)=z/B(z). Assume c1≠0 and x,y form a 2-cycle of x_n=C(c1 x_(n-1)+c2 x_(n-2)). If one of x,y is zero, then the other must be zero: e.g. if x=0, then C(c1 y)=0 and therefore c1 y=0. The pair (0,0) does not have exact period two and anyway 0 divides 0 in the definition y=kx.

For nonzero x,y, put g=gcd(|x|,|y|)>0, a=x/g, b=y/g. Define p=B(c1 y+c2 x), q=B(c1 x+c2 y). The two cycle equations give
 p=c2+c1 b/a, q=c2+c1 a/b.
Since p,q,c2 are integers and a,b coprime, a and b each divide c1, so c1=t ab with integer t≠0, including signed a,b. Thus p−q=t(b²−a²).
Suppose neither x nor y divides the other. Then |a|,|b|>1 and distinct by coprimality. Moreover p≤|a|: if p=1 this is immediate; otherwise p is the least prime factor of |c1 y+c2 x|=|p x|, and any prime factor of |a| divides |x| and hence |p x|. Likewise q≤|b|. Positivity therefore gives |p−q|≤max(|a|,|b|)−1. But with M=max(|a|,|b|), |t|≥1 and |p−q|≥M²−(M−1)²=2M−1, contradiction. Thus at least one divides the other for every c1≠0, more than the surrounding nonzero-coefficient setting.

If the printed integer quantifiers are read literally to allow c1=0, let c2=1 and initial pair (2,3). The successive values are 2,3,2,3,... because C leaves primes unchanged. This is exact period two and neither 2 nor 3 divides the other. It does not contradict the intended restriction.

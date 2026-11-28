# Counterexample to Burghart's Conjecture 20

Burghart, *Polynomial invariants for rooted trees related to their random destruction*, The Electronic Journal of Combinatorics 31(4) (2024), #P4.37, Conjecture 20, DOI 10.37236/11975, asks whether the trivariate invariant M is complete for rooted trees. It is not. We give two nonisomorphic 39-vertex rooted trees with identical M.

Write R(T_1,...,T_r) for a fresh root with rooted child trees T_i. Let the one-vertex tree be L, U=R(L), V=R(L,L), X=R(L,R(V)), Y=R(R(L,U)). Define P=R(X,U) and Q=R(Y,V). They both have nine vertices and are not rooted-isomorphic: root branch sizes are (6,2) versus (5,3).

Use Burghart's Lemmas 6–8: A_L=y, M_L=1, A_T=y+x∏_i A_{T_i} for non-leaf T, p_T(z)=1-A_T(z,1−z), and M_T=p_T(z)/z+x∑_i M_{T_i}∏_{j≠i}A_{T_j}. Direct substitution gives
A_U=y(1+x), A_V=y(1+xy),
A_X=y(1+xy)(1+x²y), A_Y=y(1+x)(1+x²y).
Thus A_P=A_Q=:A=y+x y²(1+x)(1+xy)(1+x²y). This is Burghart's known A-collision (Remark 17).

Set S_0=R(P,P), S_1=R(P,Q), S_2=R(Q,Q). All three have the same A_* = y+xA² and hence the same p_* by specialization. They are pairwise nonisomorphic since P,Q are nonisomorphic and their multiplicities differ. Their M values form an arithmetic progression:
M_{S_0}=p_*/z+2xA M_P,
M_{S_1}=p_*/z+xA(M_P+M_Q),
M_{S_2}=p_*/z+2xA M_Q.
In particular M_{S_0}+M_{S_2}=2 M_{S_1}.

Now T=R(S_0,S_2) and T'=R(S_1,S_1) are nonisomorphic: their multiset of immediate rooted branches differs. Their A and p values are equal since both child factors are A_*. By the M formula their difference is x A_*(M_{S_0}+M_{S_2}−2M_{S_1})=0. Each has 39 vertices. This construction works for any A-collision, no need for the seed M values to coincide. A symbolic check of the specific pair independently confirms every coefficient.

Sources: https://doi.org/10.37236/11975 (Lemmas 6–8, Remark 17 and Conjecture 20); https://arxiv.org/abs/2302.08394 . The source checked the M conjecture through order 20; this proof does not claim minimality.

The same pair answers the follow-up question after Conjecture 20 in the negative: by the source's equation (7), the probability generating function for the number of vertices remaining at separation is `integral_0^1 M_T(x u, 1-u, u) du`. The exact M equality makes those generating functions, and hence the distributions, identical as well. This is an immediate consequence of the same disproof, not a separate progress alert.

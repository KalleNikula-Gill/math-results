# Shannon's A373350 is a permutation

The [original OEIS entry by Scott R. Shannon](https://oeis.org/A373350)
conjectures that the following sequence permutes the positive integers.
Take $a(1)=1$, $a(2)=2$; at each later position choose the least unused
positive integer whose number of distinct prime factors differs from
both of the previous two values' counts. We prove that permutation
conjecture. The separate claim about the list of fixed points is not
part of this proof.

Write $c(m)=\omega(m)$. The rule is defined forever: each of the classes
$c=1,2,3$ is infinite, as witnessed respectively by $2^j$,
$3\cdot2^j$, $15\cdot2^j$ for $j\ge1$. Two forbidden colors leave
at least one such class, of which only finitely many members have been
used. No value is repeated by construction.

Suppose for contradiction that $m$ is never used. Among the selected
values at most $m$ there are only finitely many, so after some index
every selected value is greater than $m$. None of those late values
can have color $c(m)$: at the step choosing a value of that color,
the smaller unused $m$ would have been equally eligible.
Now take a step with both preceding values late. Neither preceding color
is $c(m)$, so $m$ is eligible. The least eligible unused value is at
most $m$, a contradiction. Thus every positive integer is used
exactly once.

The same proof also gives a general fact. Fix a positive integer $w$,
and assign a color to each positive integer so that at least $w+1$
color classes are infinite. Start with any finite list of distinct
positive integers of length at least $w$. Repeatedly append the least
unused integer whose color differs from the last $w$ selected colors.
The resulting list is a permutation: a permissible infinite class
ensures existence at each step, and the eventual exclusion argument
above applies verbatim with $w$ in place of two.

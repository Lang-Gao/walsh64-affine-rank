# The maximum affine rank of a 64-point flat Walsh spectrum

**English** · [中文证明全文](PROOF-zh.md)

**Research manuscript · 27 November 2026**

**Abstract.** A Boolean sign function with 64 nonzero Walsh coefficients of equal magnitude has spectral support of affine dimension at most 14. Together with Tarannikov's constructions this proves the $`h=3`$ case of his conjecture and determines every attainable affine dimension at this support size. The proof bounds the affine dimension of the odd coefficients of a flat integer Walsh expansion by folding along a direction with few pairs. Two further folds of a putative rank-15 spectrum give the contradiction. No classification of binary codes is required for this proof.

## 1. Statement and normalizations

Write $`\chi_s(x)=(-1)^{s\cdot x}`$ on a binary vector space. Suppose $`S`$ consists of 64 distinct vectors and signs $`\epsilon_s\in\{-1,1\}`$ satisfy

```math
F(x)=\sum_{s\in S}\epsilon_s\chi_s(x)\in\{-8,8\}\qquad\text{for every }x.
```

**Theorem.** The possible values of $`\mathrm{affdim}\,S`$ are exactly $`6,7,\ldots,14`$.

The function $`F/8`$ is a Boolean sign function whose normalized Fourier coefficients are $`\pm1/8`$ on $`S`$ and zero elsewhere. Conversely, Parseval gives these normalized magnitudes for a plateaued Boolean sign function of support size 64. The affine dimension is at least 6 by cardinality. Tarannikov's Theorem 2 supplies every rank from $`2h`$ through $`2^{h+1}-2`$ for support size $`4^h`$. He conjectured that the latter endpoint is the maximum for every $`h`$. We prove the matching upper bound for $`h=3`$. We make no claim to priority for this upper bound. [Tarannikov, original paper, Theorem 2 and p. 137](https://www.mathnet.ru/eng/dm65)

For an explicit endpoint construction, start from the single signed term $`F_0=1`$. Given a signed expansion on $`m`$ variables taking the values $`\pm A`$, use disjoint variable blocks $`x,y`$, with two new bits $`u,t`$, and form
```math
 (1+(-1)^t)H(x)+(-1)^u(1-(-1)^t)H(y),
```
where $`H`$ denotes the expansion at the current stage. This selects one block and doubles its amplitude. The two disjoint frequency blocks are separated by the $`u`$ coordinate and both are duplicated in the $`t`$ direction. Thus a spanning input support of affine rank $`m`$ gives rank $`2m+2`$, four times as many terms, and amplitudes $`\pm2A`$. Three iterations give 64 terms, amplitudes $`\pm8`$, and rank 14. The included verifier checks the endpoint against the defining transform.

Choose $`s_0\in S`$ and translate $`S`$ by $`s_0`$. This multiplies $`F`$ by $`\chi_{s_0}`$, preserving its absolute value. Let $`V`$ be the linear span of the translated support. Every character of $`V`$ extends to the ambient space by extending a basis, so the same signed expansion takes values $`\pm8`$ on the dual of $`V`$. Identifying $`V`$ with a binary coordinate space gives a full-span spectrum of dimension $`\mathrm{affdim}\,S`$. If its dimension exceeds 15, project along a nonzero vector which is not a pair difference. Such a vector exists because $`S`$ realizes at most $`\binom{64}{2}=2016`$ nonzero differences. This reduces the dimension by one, stays injective on $`S`$, and restricts the Walsh sum to a dual hyperplane. Every used direction stays nonzero under this projection, and its distinct unordered pairs stay distinct, so its multiplicity can only increase. Thus both the upper bound and the six-pair cap reduce to full rank 15.

### Rank of the odd coefficients of a flat integer expansion

Let $`g`$ be an integer coefficient function on a finite binary vector space, and suppose its unnormalized Walsh transform takes only the values $`\pm8`$. Write $`D=\{p:g(p)\text{ is odd}\}`$ and $`w=|D|`$. We will use the following bound.
```math
 w\in\{24,28,32,36,40,44,48\}\quad\Longrightarrow\quad
 \mathrm{affdim}\,D\le w/4. \qquad (1)
```
Every nonconstant coefficient in the integer multilinear expansion of the Walsh transform is divisible by 16, since the transform is constant modulo 16. Expansion of the characters therefore shows that $`D`$ has even moments through degree three. The constant moment is even because the transform at zero is even. Appendix A excludes weight 20 and proves (1) at weights 24 and 28 for every set with even cubic moments.

There is a second restriction on $`D`$. The Walsh transform has constant square, so for every $`d\ne0`$ the signed sum $`\sum_{\{p,q\}:\ p+q=d}g(p)g(q)`$ vanishes. Reduction modulo 2 gives even multiplicity $`t_D(d)`$ for every nonzero difference of $`D`$.

**Finding a small multiplicity.** Fix $`w\in\{32,36,40,44,48\}`$ and suppose $`\mathrm{affdim}\,D\ge w/4+1`$. Choose an affinely independent $`B\subset D`$ of size $`b=w/4+2`$ and put $`N=w-b`$. The set $`P`$ of pair sums within $`B`$ has size $`\binom b2`$. For $`x\in D\setminus B`$ let $`H_x=(x+B)\setminus P`$. If $`x+a\in P`$ with $`a\in B`$, then $`x`$ is the sum of three distinct points of $`B`$, one of them $`a`$. An affinely independent set has no nonempty even subset summing to zero, so the triple is unique and $`|H_x|\ge b-3`$. For $`x\ne y`$, the intersection $`H_x\cap H_y`$ has at most two points. Indeed, each common point gives $`x+y=a+a'`$ with $`a,a'\in B`$, and the unordered pair in $`B`$ is unique.

Let $`H=\bigcup H_x`$, $`L=|H|`$, $`r(v)=|\{x:v\in H_x\}|`$, and $`I=\sum_{v\in H}r(v)`$. Counting incidences and ordered pairs gives
```math
 I\ge N(b-3),\qquad
 \sum_{v\in H}r(v)(r(v)-1)\le 2N(N-1).
```
Summing $`(r(v)-7)^2\ge0`$ yields $`13I\le49L+2N(N-1)`$. Since $`N-1=3(b-3)`$, we obtain $`7L\ge N(b-3)`$. The disjoint sets $`P,H`$ consist of nonzero differences of $`D`$. If every used difference had at least eight pairs, there would be at most $`\lfloor w(w-1)/16\rfloor`$ used differences. The two estimates are incompatible.

| $`w`$ | $`b`$ | $`N`$ | $`\binom b2+\lceil N(b-3)/7\rceil`$ | $`\lfloor w(w-1)/16\rfloor`$ |
|---:|---:|---:|---:|---:|
| 32 | 10 | 22 | 67 | 62 |
| 36 | 11 | 25 | 84 | 78 |
| 40 | 12 | 28 | 102 | 97 |
| 44 | 13 | 31 | 123 | 118 |
| 48 | 14 | 34 | 145 | 141 |

Thus $`D`$ has a difference with $`t\in\{2,4,6\}`$ pairs, by even multiplicity.

**Rank after folding.** Quotient by this difference and sum the two integer coefficients in each fiber. The transform of the folded row is the restriction of the original transform to a dual hyperplane, so it still takes only the values $`\pm8`$. Its odd support $`D'`$ consists of the fibers containing exactly one point of $`D`$, and $`|D'|=w-2t`$. The other occupied fibers of $`D`$ comprise $`t`$ positions containing two points each.

Translate the quotient so that $`U=\mathrm{aff}(D')`$ is linear. Evaluate all linear functionals vanishing on $`U`$ at the $`t`$ double-fiber positions. This gives a binary linear code of length $`t`$ and dimension $`k`$ equal to the rank of their images modulo $`U`$. A codeword of positive weight $`j`$ selects a hyperplane side containing exactly $`2j`$ original points of $`D`$. Those points have even moments through degree two, by multiplying test polynomials by the selector. Their number is at least eight, so $`j\ge4`$. An $`h`$-dimensional subcode therefore has total weight at least $`4(2^h-1)`$, while each coordinate is 1 at most $`2^{h-1}`$ times. For $`t=2,4,6`$, taking $`h=1,2,3`$, respectively, rules out $`k\ge h`$. Restoring the direction of the quotient costs at most one dimension, hence
```math
 \mathrm{affdim}\,D\le1+\mathrm{affdim}\,D'+k
 \le\mathrm{affdim}\,D'+t/2.
```
Induct on the five displayed weights. The child weight is either the impossible weight 20, one of the base weights 24 and 28, or a smaller weight in the induction. Applying (1) to the child gives $`\mathrm{affdim}\,D\le(w-2t)/4+t/2=w/4`$, a contradiction. This proves (1).

## 2. A direction represented by four pairs

Write $`t(d)`$ for the number of unordered pairs of distinct points of $`S`$ summing to $`d`$. The case analysis in Appendix B proves the following multiplicity bound. It is independent of the two quotients used to finish the theorem.

**Multiplicity bound.** If $`\mathrm{affdim}\,S\ge15`$, then $`t(d)\le6`$ for every nonzero $`d`$.

Every used direction has even multiplicity. Indeed, $`F^2=64`$ implies that the unordered pairs in each nonzero direction have signed products summing to zero. Fix a point $`s`$. For another point $`v`$ of the same sign, there are $`t(s+v)/2`$ affine planes through $`s,v`$ in $`S`$ whose four signs have product $`-1`$. Such a plane is obtained from the pair $`s,v`$ and any pair of opposite sign product in the same direction. Sum over all the other points of the same sign as $`s`$. Each negative-product plane enters zero or two times, so the sum is even. The two sign classes have sizes 28 and 36, since $`F(0)=\pm8`$. Thus the number of summands is odd and at least one summand must be even. For its direction $`4\mid t(s+v)`$. Under the multiplicity bound this gives $`t(s+v)=4`$.

## 3. Two one-dimensional quotients

Let $`a`$ be the four-pair direction obtained in Section 2. Quotienting by $`\langle a\rangle`$ gives two flat branches, each with the same 56 singleton frequencies $`D`$ and two frequencies of magnitude 2. A frequency-side hyperplane slice of either branch has Walsh values in $`\{0,\pm8\}`$: its transform is half the sum or difference of two original Walsh values. If the slice is nonempty, its transform is nonzero somewhere by inversion, so its absolute coefficient mass is at least 8. Any hyperplane containing $`D`$ has at most two doubles on its opposite side, of total mass at most 4. The opposite side of both branches is therefore empty. Since their union spans the 14-dimensional quotient, $`D`$ has full affine rank 14.

Choose one branch, with doubled positions $`p,q`$, and write $`e=p+q`$. Let $`k=t_D(e)`$. The restrictions to the two dual hyperplanes for $`e`$ have a common set $`X`$ of $`56-2k`$ odd frequencies. One restriction is active at the cofiber $`\{p,q\}`$, with a coefficient of magnitude 4, while the other is inactive there. Each of the $`k`$ two-point cofibers of $`D`$ contributes a coefficient of magnitude 2 on exactly one restriction. Parseval gives

```math
\begin{array}{c|ccc}
 & \text{magnitude 1} & \text{magnitude 2} & \text{magnitude 4}
\\ \text{active} &56-2k &k/2-2 &1
\\ \text{inactive} &56-2k &k/2+2 &0.
\end{array}
```

Consequently $`k`$ is even and $`k\ge4`$. For the two original directions $`b,b+a`$ that lift $`e`$, the singleton cofibers of $`D`$ that pair along $`e`$ supply $`k`$ original pairs in total. The two doubled cofibers $`p,q`$ supply another four pairs. Hence $`k+4\le t(b)+t(b+a)\le12`$, and $`k\in\{4,6,8\}`$.

Translate $`X`$ so that its affine span $`V`$ is linear. Its cubic moments are even by the modulo-16 argument. To show that the whole active support lies in $`V`$, take any hyperplane containing $`X`$ and restrict the spectrum to its opposite side. All coefficients there are even. After dividing by 2 the transform is divisible by 4, and its odd support consists of at most two former double positions. Such an odd support is empty: evaluating the transform at zero gives even cardinality, and subtracting the transform at any character from its value at zero gives an even number of odd positions on the negative side of that character. Two distinct positions can be separated by a character. Thus only the possible quadruple remains on the opposite side. Its mass is at most 4, below the nonempty-slice minimum 8. Intersecting all such hyperplanes proves the claim.

Every image point of $`D`$ belongs to the union of the active and inactive supports. This image spans affine rank 13, since $`D`$ spans rank 14. Write $`m=\dim V`$. If a hyperplane through $`X`$ has points of the inactive support on the opposite side, that slice contains only doubles. Its transform takes values in $`\{0,\pm8\}`$ and is nonzero somewhere. Hence at least four doubles lie on its side missing $`X`$. The active support lies in $`V`$, so every nonzero linear functional on the 13-dimensional ambient span that vanishes on $`V`$ must select at least four inactive doubles. If $`h`$ such functionals are independent and the inactive row has $`p`$ doubles, summing their $`2^h-1`$ nonzero combinations gives $`4(2^h-1)\le 2^{h-1}p`$.

| $`k`$ | $`\#X`$ | Inactive doubles $`p`$ | Upper bound on $`m`$ from (1) | Lower bound from the cuts |
|---:|---:|---:|---:|---:|
| 8 | 40 | 6 | 10 | 11 |
| 6 | 44 | 5 | 11 | 12 |
| 4 | 48 | 4 | 12 | 12 |

Only $`k=4`$, $`m=12`$ remains. Every inactive double then lies on the other side of the hyperplane $`V`$. They form one exterior bucket with four points. The four-point-bucket lemma in Appendix C gives $`m\le11`$ for a flat row with 48 singleton positions and exactly four doubles in one exterior bucket. This contradiction rules out rank 15. Together with the projection argument and Tarannikov's constructions, it proves the theorem.

## 4. Independent check using the finite classification

An earlier proof used the small-length classification of projective unital triorthogonal spaces. We give its external inputs and representative tests here so that this second route can be checked separately. The enumeration extends over decomposable and indecomposable spaces and imposes no protocol-distance restriction. Its row dimension is the affine dimension of the point set plus one, as shown below.

| Weight | Catalogue fact for arbitrary cubic-orthogonal sets | Role in the alternative proof |
|---:|---|---|
| 28 | Maximum affine dimension 7 | Also proved directly in Appendix A |
| 32 | Maximum affine dimension 9 | First quotient with 16 pairs |
| 36 | Maximum affine dimension 9 | First quotient with 14 pairs |
| 40 | Maximum affine dimension 11, one class at 11 | First quotient and second-quotient representative test |
| 44 | Maximum affine dimension 12, two classes at 12 | First quotient and second-quotient representative test |
| 48 | Maximum affine dimension 14, one class at 14 and six at 13 | Extremal cases of the first and second quotients |

The source for the table is the projective unital space index in the Wills–Jain–Singh 2026 preprint and data release. Nezami–Haah's earlier Table II gives the maxima through weight 36. The later enumeration adds two omitted length-36 spaces, both of row dimension 10, bringing the number of classes at affine dimension 9 to three. The ambient-change argument below and the explicit representatives certify the local obstructions. This project checked the pinned index and the relevant representatives. Exhaustiveness on this route comes from the authors' classification and release audit. We have not independently reconstructed their global enumeration. [Nezami–Haah, Table II](https://arxiv.org/pdf/2107.09684#page=18) · [Wills–Jain–Singh, supplementary classification](https://arxiv.org/abs/2609.30860) · [pinned space index](https://github.com/AWillsQuantum/generalised_triorthogonal_classification/blob/cff733756c7bdf4e60e542e85af4142384a05e60/data/spaces/index.json) · [release audit](https://github.com/AWillsQuantum/generalised_triorthogonal_classification/blob/cff733756c7bdf4e60e542e85af4142384a05e60/AUDIT_STATUS.json)

### Alternative exclusions at weights 40 and 44

There is a shorter route for these two weights. Let a nonzero normal be constant on the common odd support $`X`$. The active row lies in the affine hull of $`X`$, as shown above. The inactive row must therefore span the ambient space. Its slice on the side missing $`X`$ is nonempty and consists only of doubled coefficients. Its mass is at least 8: its Walsh transform is half a sum or difference of two values in $`\{\pm8\}`$ and is nonzero somewhere by inversion. Hence each such cut contains at least four doubles on the side missing $`X`$.

Two independent normals give three nonzero cuts, each containing at least four doubles. Each double lies on the side missing $`X`$ for at most two of these cuts, so there must be at least six doubles. Three independent normals give seven such cuts, and each double counts at most four times. This would require at least seven doubles, whereas the inactive row has at most six. Thus the affine rank of $`X`$ is at least 11 for weight 40 and at least 12 for weights 44 and 48. The pinned catalogue puts the rank at most 11 at weight 40 and at most 12 at weight 44. Its class counts at these maxima are one and two, respectively.

Here are representatives. At weight 40, join a 4-flat to the 24-point support of $`x_1x_2+x_3x_4`$ on six variables. For the first weight-44 example, join a 4-flat to the symmetric difference of two 4-flats meeting in a line. For the second, in twelve coordinates encoded as integers, take the symmetric difference of the sets $`\{j\}`$, $`\{16j\}`$ and $`\{16\mathbin{\mathrm{xor}}256j\}`$, with $`0\le j\lt16`$ in each set. They have respectively 384, 448 and 645 directions represented by exactly one unordered pair. These counts distinguish the two weight-44 representatives. Each representative has the asserted full affine rank and even moments through degree three. Under an injective affine embedding the pair multiplicity in the image of a direction is unchanged. By the even-pair restriction proved in Section 1, the three representatives are impossible as odd supports in the ambient cube. The finite checks and the obstruction under ambient coordinate changes have kernel certificates in [lean/Walsh64/Intermediate.lean](lean/Walsh64/Intermediate.lean). Passage from these representatives to all sets in the two sectors uses the external class counts.

Following this alternative, only weight 48 and rank 12 or 13 survive the dimension bounds. At rank 12 all four inactive doubles are outside the odd hyperplane. The four-point-bucket argument in Appendix C excludes rank 12. Lean proves the stronger direct statement `full_of_weight48` for every actual quotient pair at weight 48, without a catalogue hypothesis. The six representatives below address rank 13.


**Remark (the pair-parity test at rank 12).** The four-point-bucket argument already treats this sector in the paper proof. One rank-12 model passes the pair-parity test. Take the union of three affinely independent 3-flats and form its Cartesian product with a binary line. The resulting 48-point union of 4-flats has even cubic moments; its nonzero difference profile is $`(2:384,8:42,24:1)`$. Suppose $`w`$ is the single magnitude-4 coefficient of the active row. For each $`x\in X`$, the signed unordered correlation at $`w+x`$ contains a term of magnitude 4, so at least four pairs internal to $`X`$ are required in that direction. The verifier checks every one of the $`4096-48=4048`$ possible $`w`$ and finds an $`x`$ for which there is no such pair. Thus this particular candidate is excluded even though all its difference multiplicities are even. This last enumeration is a separate exact Python check.

### Exhaustion of the terminal 48-point sector on the catalogue route

An odd support $`X`$ of any flat *integer* Fourier expansion with constant square satisfies a second condition. For each $`d\ne0`$, the sum of $`c_p c_q`$ over all unordered pairs $`p+q=d`$ is zero. Reducing modulo 2 gives
```math
 t_X(d)=\#\{\{p,q\}\subset X:p+q=d\}\equiv0\pmod2.
```
This obstruction is independent of the signs and the locations of the even coefficients.

On the catalogue route the remaining odd support $`X`$ would have size 48, affine dimension 13, and even intersection with every monomial of degree at most three. The latter property is equivalent to a projective unital triorthogonal binary evaluation space of dimension 14. Take the constant row and the 13 affine coordinate rows on $`X`$. The columns are distinct, and triple products of rows, with repetitions allowed, sum evenly. A column permutation fixes the all-ones row. The constant and coordinate rows are linearly independent because the support has full affine rank. Consequently the first row of the generator change is forced to be $`(1,0,\ldots,0)`$, and the remaining block gives an invertible affine change of variables. Conversely every such affine change gives the required generator change. The pinned index has **six** classes in this sector. Its parameter $`m`$ is the affine dimension.

Here is a certificate using the count alone. For a finite set, its difference profile records $`n_j=\#\{d:t_X(d)=j\}`$ for $`j\gt0`$. It is an affine invariant. Write $`A*B`$ for the affine join, putting $`A,B`$ at tags 0 and 1 in independent coordinate blocks. Let $`L`$ be an affine 4-flat. Take a six-variable set $`B`$ with indicator $`x_1x_2+x_3x_4`$; it has 24 points. Take three eight-variable 32-point sets $`C_{12},C_{13},C_{14}`$ from rows 12–14 of [Nezami–Haah, Table II](https://arxiv.org/pdf/2107.09684#page=18). Their explicit monomials appear in the verifier. The table supplies convenient constructions; their membership, ranks and distinct difference profiles are checked directly.

Start the two remaining models with three 4-flats: their points in $`\mathbb F_2^{14}`$ are $`(x,0,0,00)`$, $`(0,y,0,01)`$, and $`(0,0,z,10)`$, with four bits per variable block. Take a quotient along $`(u,u,u,00)`$ in model A or $`(0,0,u,01)`$ in model B, where $`u=(1,0,0,0)`$. The following table gives every nonzero pair multiplicity. An entry $`j:n_j`$ counts directions, not pairs.

| Representative | Difference profile |
|---|---|
| $`B*B`$ | 1:576, 4:120, 12:6 |
| $`L*C_{12}`$ | 1:512, 4:112, 8:15, 16:3 |
| $`L*C_{13}`$ | 1:512, 2:128, 8:43, 16:1 |
| $`L*C_{14}`$ | 1:512, 2:128, 4:48, 8:19, 16:1 |
| Model A | 1:768, 8:45 |
| Model B | 1:735, 2:16, 8:44, 9:1 |

The calculation in [models48.py](models48.py) checks cardinality and affine rank by exact elimination, all coordinate moments of degrees zero through three, and the complete histogram by enumerating the $`\binom{48}{2}=1128`$ unordered pairs for each row. All six profiles differ. They exhaust the sector by the external count. **Every row contains a direction with a single pair**, in contradiction with the even-pair condition. This completes the catalogue check.

### Direction counts for the classification route

Use the notation of Appendix B. At $`t=16`$ the catalogue gives $`m\le9`$, sufficient when both exterior ranks are at most two, and the case of exterior rank three still gives $`m\le7`$. At $`t=12`$ the catalogue gives $`m\le11`$ and each exterior rank is at most one, giving $`r\le14`$. At $`t=10`$ with no exterior bucket, $`m\le12`$. If a bucket occurs, the finer calculation below gives $`m\le10`$. At $`t=8`$ with a bucket, Appendix C gives $`m\le11`$.

At $`t=8`$ the case with no exterior bucket closes using the unique weight-48 class at affine dimension 14. The affine join of three 4-flats gives such a class. Any cross-component pair realizes its direction exactly once, since the component homogeneous spans are independent. This is excluded by even pair multiplicity, so $`m\le13`$ on that route.

### Sharper four-point estimate at $`t=10`$

Use the three folded rows $`B_j`$, their singleton sets $`E_j`$ and the counts $`d_j=|B_j\setminus E_j|`$ of Appendix C. The following individual bounds also give the rank increases needed to combine the rows.

| $`d_j`$ | Odd support size | Maximum affine rank of $`B_j`$ | Maximum rank increase from adjoining $`B_j`$ to nonempty $`E_j`$ |
|---:|---:|---:|---:|
| 0 | 16 | 6 | 0 |
| 1 | 12 | 5 | 0 |
| 2 | 8 | 4 | 1 |
| 4 | 0 | 2 | — |

The first bound uses the 16-point lemma in Appendix B. For $`d_j=1`$, degree-2 orthogonality makes the affine linear evaluation code on 12 points self-orthogonal, so their affine rank is at most 5. A sole magnitude-2 point outside that affine span could be toggled alone after translating the span to be linear, impossible for a $`\pm4`$ sum. For $`d_j=2`$, the odd set is an affine 3-flat, and two extra points independent modulo it could likewise be toggled singly. For $`d_j=4`$, divide by 2 to get a four-point signed spectrum with values $`\pm2`$. If the four points were affinely independent, a character could align their signs up to a common sign, giving magnitude 4.

Suppose all $`E_j`$ are nonempty, and order the indices so $`d_1\le d_2\le d_3`$. The overlap of $`E_2`$ and $`E_3`$ is

```math
N=8-2(d_2+d_3-d_1).
```

If $`N\gt0`$, it has affine rank at least $`\lceil\log_2 N\rceil`$, so the union of $`B_2,B_3`$ has affine rank at most the sum of their ranks minus $`\lceil\log_2 N\rceil`$. If $`N=0`$, the union bound is the sum of ranks for $`t=10`$, when the $`B_j`$ share the exceptional point, and the sum plus one for $`t=8`$. Finally $`E_1\subseteq E_2\cup E_3`$, so adjoining $`B_1`$ increases rank by at most the amount in the last column above. The resulting bounds are

| $`(d_1,d_2,d_3)`$ | $`N`$ | $`t=10`$ | $`t=8`$ |
|---|---:|---:|---:|
| $`(0,0,0)`$ | 8 | impossible | 9 |
| $`(0,0,1)`$ | 6 | 8 | 8 |
| $`(0,0,2)`$ | 4 | 8 | 8 |
| $`(0,1,1)`$ | 4 | 8 | 8 |
| $`(0,1,2)`$ | 2 | 8 | 8 |
| $`(0,2,2)`$ | 0 | 8 | 9 |
| $`(1,1,1)`$ | 6 | 7 | 7 |
| $`(1,1,2)`$ | 4 | 7 | 7 |
| $`(1,2,2)`$ | 2 | 7 | 7 |
| $`(2,2,2)`$ | 4 | 7 | 7 |

For $`t=10`$ the exceptional coset contributes a magnitude-2 coefficient somewhere, ruling out $`(0,0,0)`$. If exactly one $`E_j`$ is empty, the other two coincide. The affine rank of the union of the latter two $`B_j`$ is at most 6, 5 or $`3+1+1=5`$ according as their common $`d_j`$ is 0, 1 or 2. The spectrum with no odd terms is an affine plane and increases those bounds by at most 2 for $`t=10`$, when a common point exists, and 3 for $`t=8`$. If all three $`E_j`$ are empty, three affine planes have union of affine rank at most 8. Two empty odd sets would force all three empty.

Consequently the image of $`D`$ in $`U/L`$ has affine rank at most 8 for $`t=10`$ and 9 for $`t=8`$. Undoing this quotient adds at most two dimensions. A branch with a nonzero bucket therefore forces $`m\le10`$ for $`t=10`$ and $`m\le11`$ for $`t=8`$.

## Appendix A. Small sets with even cubic moments

A degree-$`j`$ orthogonal set meets the support of every polynomial of degree at most $`j`$ in an even number of points. We first give the minimum size for such sets and then prove the two base cases of (1).

For a nonempty $`E\subseteq\mathbb F_2^m`$ orthogonal modulo 2 to all polynomials of degree $`\le j`$, one has $`|E|\ge2^{j+1}`$, with equality only for affine $`(j+1)`$-flats. Indeed, for $`j=0`$ the cardinality is positive and even. For $`j\ge1`$, the set has at least two points, so there is a hyperplane cut with both parts nonempty. Each part is orthogonal to degree $`\le j-1`$ by multiplying the polynomial by the linear indicator of its halfspace. This proves the minimum by induction. At equality every hyperplane nonconstant on $`E`$ splits it into equal halves. On its affine span the indicator then has vanishing Fourier transform at every nonzero character, so it is the indicator of the whole affine span.

Two consequences of degree-2 orthogonality will be useful. Affine linear evaluation on $`E`$ gives a self-orthogonal binary code, so $`\mathrm{affdim}\, E+1\le |E|/2`$. For $`|E|=10`$, this forces affine dimension 4. The complement in that 4-flat would be a degree-2 orthogonal set of size 6, contradicting the minimum 8.

A cubic-orthogonal set $`D`$ of size 20 cannot exist. Any nonconstant hyperplane cut on $`D`$ divides it into positive even parts of size at least 8, each degree-2 orthogonal. The exclusion of size 10 leaves the split 8 and 12. On the affine span of $`D`$ of dimension $`m`$, its unsigned Fourier sum therefore has absolute value 4 at each nonzero character and value 20 at zero. Parseval would give $`400+16(2^m-1)=20\cdot2^m`$, or $`2^m=96`$, a contradiction.

### A direct rank bound at weight 24

Every binary set $`D`$ of size 24 with even moments through degree 3 has affine rank at most 6. To see this, first rule out cubic-orthogonal sets of weights 18 and 22. Every nonconstant hyperplane cut has two positive, degree-2 orthogonal parts. Each part is even, has size at least 8 and cannot have size 10. This excludes weight 18. At weight 22 each nonconstant cut would split as $`8+14`$, so all nontrivial Walsh coefficients on the affine span have absolute value 6. Their mean square, including the constant coefficient $`22`$, exceeds $`22`$, contradicting Parseval. The exclusion of weight 20 was proved above.

For $`|D|=24`$, a nonconstant cut splits as $`8+16`$ or $`12+12`$. If all cuts on the affine span split equally, Fourier inversion makes the indicator constant on that span, impossible at size 24. Take an $`8+16`$ cut. The eight points form an affine 3-flat $`A`$ by the degree-2 minimum-weight equality. Write $`U`$ for its direction space and $`B`$ for the other 16 points. For a coset $`C`$ of $`U`$ in the hyperplane of $`B`$, project along a vector carrying $`A`$ onto $`C`$. The quotient map is an affine bijection on the hyperplane containing $`B`$. In those coordinates the projected odd support is $`B\triangle C`$. It is cubic-orthogonal because any degree-three test polynomial on the quotient pulls back to one of the same degree. Its weight is $`24-2|B\cap C|`$ and is at least 8. The minimum-weight bound 16 and the exclusions of 18, 20 and 22 give $`|B\cap C|\in\{0,4\}`$. Hence exactly four such cosets meet $`B`$.

In the quotient by $`U`$, the support of $`D`$ occupies five points, one for $`A`$ and four for $`B`$. If $`\mathrm{affdim}\,D\ge7`$, these five quotient points have affine rank at least 4 and are therefore affinely independent. An affine functional on the quotient can select exactly one of the four labels occupied by $`B`$. Its pullback cuts out a four-point subset of $`D`$. Multiplying this selector by any polynomial of degree at most two proves that the subset is degree-2 orthogonal, contradicting the minimum 8. Thus $`\mathrm{affdim}\,D\le6`$.

### A direct rank bound at weight 28

We first exclude a cubic-orthogonal set of weight 26. A nonconstant hyperplane cut would have parts of sizes $`8+18`$ or $`12+14`$, since both parts are even, degree-2 orthogonal, have size at least eight and cannot have size ten. On its affine span the unsigned Walsh coefficient at any nontrivial character would therefore have magnitude 10 or 2. Together with the trivial coefficient 26, all squares are 1 modulo 3. Parseval would give $`2^m\equiv26\cdot2^m\pmod3`$, impossible.

Let $`D`$ have weight 28 and even moments through degree three, and let $`m=\mathrm{affdim}\,D`$. If no hyperplane cuts off eight points, then every nontrivial hyperplane cut on its affine span has sizes $`12+16`$ or $`14+14`$. All nontrivial Walsh coefficients have absolute value at most 4. Parseval gives $`28\cdot2^m\le28^2+16(2^m-1)`$, so $`m\le6`$.

Otherwise choose a cut $`D=A\sqcup B`$ with $`|A|=8`$, $`|B|=20`$. The minimum-weight equality for degree two makes $`A`$ an affine 3-flat. Let $`U`$ be its direction space. Given a coset $`C`$ of $`U`$ on the side containing $`B`$, project along a translation carrying $`A`$ to $`C`$. Identifying the quotient with the side of $`B`$, its odd image is $`B\triangle C`$, a cubic-orthogonal set of size $`28-2|B\cap C|`$. Its size is at least 12. The minimum 16 and exclusions of 18, 20, 22 and 26 therefore give $`|B\cap C|\in\{0,2,6\}`$.

Pass to the quotient modulo $`U`$. Give each occupied label $`z`$ of $`B`$ mass $`\mu(z)=|B\cap(z+U)|/2`$, either 1 or 3, of total mass 10. Write $`\ell`$ for the affine dimension of these labels. The total mass requires at least four occupied labels, so $`\ell\ge2`$. Each nonconstant affine cut on the label span has masses 4 and 6. To see this, extend the selector of either side to an affine functional on the full quotient which is zero on the separate label of $`A`$. This is possible because the labels of $`B`$ and the label of $`A`$ are on opposite sides of the original hyperplane. Each selected physical subset is nonempty and degree-2 orthogonal, hence has size at least 8 and cannot have size 10. The two physical sizes sum to 20, so they are 8 and 12. This proves the assertion.

On the label span the unsigned Walsh transform of $`\mu`$ thus has value 10 at zero and magnitude 2 everywhere else. If $`b`$ labels have mass 3, Parseval gives
```math
 10+6b=\sum_z\mu(z)^2=4+96/2^\ell,\qquad (1+b)2^\ell=16.
```
Hence $`\ell\le4`$. If $`\ell=4`$, all ten labels have mass one, each with two original points. Choose a linear functional $`\lambda`$ on the physical space separating the two points at one such label. Let $`E`$ be the labels where the two values of $`\lambda`$ differ. For every quadratic test $`q`$ on the quotient, the polynomial $`\lambda(p)q([p])`$ has degree at most three. Its sum on $`A`$ is even since $`q`$ is constant there and the sum of an affine function on a 3-flat is even. Its parity on $`B`$ is the sum of $`q`$ on $`E`$. Thus the nonempty $`E`$ is degree-2 orthogonal and has at most ten points. It must have size eight, and the equality case makes it an affine 3-flat. In the four-dimensional label span this is a hyperplane carrying at least eight of the ten labels, contradicting the 4/6 cuts. We conclude $`\ell\le3`$. Adjoining the label of $`A`$ and restoring $`U`$ gives $`m\le3+1+\ell\le7`$. The Lean theorem is [WeightTwentyEight.cubic_rank](lean/Walsh64/WeightTwentyEightEndpoint.lean).

## Appendix B. Proof of the multiplicity bound

We apply (1) to the odd support of each quotient at weights 32 through 48. The small-weight bounds are in Appendix A. Appendix C supplies the four-point estimate used at the end of this argument and in Section 3.

### A 16-point signed flat spectrum has affine rank at most six

Let $`S`$ have 16 distinct frequencies with signs $`\epsilon_s`$, and suppose every Walsh sum is $`\pm4`$. Write $`b\in\mathbb F_2^{16}`$ for the indicators of negative signs and $`C`$ for the evaluations on $`S`$ of all affine linear forms. Then $`\dim C=\mathrm{affdim}(S)+1`$. Multiplying the signs by an affine character preserves the two possible Walsh values at zero, so every word in $`b+C`$ has weight 6 or 10. In particular its weight is constant modulo 4. For $`u,v\in C`$, the mixed weight difference
```math
 |b+u+v|-|b+u|-|b+v|+|b|\equiv 2\,u\cdot v\pmod4
```
vanishes modulo 4. Only coordinates where $`u=v=1`$ contribute, each by $`2`$ modulo 4. Thus $`C\subseteq C^\perp`$.

The inclusion is strict. Pick two distinct points of $`S`$. Flatness gives zero signed unordered autocorrelation in their difference direction, so another pair in that direction has opposite sign product. The pairs are disjoint and form a four-point affine plane $`P`$ with an odd number of negative signs. Its indicator belongs to $`C^\perp`$, because the sum of an affine linear form over $`P`$ is even. It cannot belong to $`C`$: flipping exactly these four positions changes the weight of $`b`$ by $`2`$ or $`-2`$. Hence $`2\dim C\lt16`$ and $`\mathrm{affdim}(S)\le6`$. This supplies the bound also obtained in [Tarannikov's classification](https://eprint.iacr.org/2005/399). The uses of Tarannikov for already known examples at the intermediate 64-point ranks remain as specified in Section 1.

### Quotient restrictions and the large-multiplicity cases

Fix $`a\ne0`$ and write $`G=\mathbb F_2^r/\langle a\rangle`$. The restrictions of $`F`$ to the two dual hyperplanes $`x\cdot a=0,1`$ each have an integer spectral expansion on $`G`$ and take values $`\pm8`$. The $`64-2t(a)`$ singleton fibers give a common support $`D\subset G`$ of odd coefficients, each of magnitude 1. Each double fiber contributes a coefficient of magnitude 2 to exactly one branch. The two branches have disjoint double-fiber supports $`P_0,P_1`$. Parseval in each branch gives
```math
64=|D|+4|P_b|,
\qquad |P_b|=t(a)/2 \quad (b=0,1).
```
In particular $`t(a)`$ is even.

The constant residue $`F(x)\equiv8\pmod{16}`$ also holds for each restriction. In a binary coordinate system, expand each character as $`(-1)^{s\cdot x}=\prod_j(1-2s_jx_j)`$. If $`f(x)\equiv c\pmod{16}`$ on the binary cube, each nonconstant coefficient of its integer multilinear expansion is divisible by 16 by inclusion–exclusion on coordinate subsets. In degrees 1, 2 and 3 this shows that the odd-coefficient support is orthogonal modulo 2 to all square-free monomials of those degrees. Its cardinality $`64-2t(a)`$ is even, so the orthogonality includes the constant monomial.

### Periods and counts larger than 20

If $`t=32`$, there are no singleton fibers. Each branch, after dividing its coefficients and Walsh values by 2, has a signed spectrum of size 16 with Walsh values $`\pm4`$. Each branch has affine rank at most 6 by the preceding 16-point lemma. Their union in $`G`$ has affine rank at most $`6+6+1=13`$, and lifting along $`a`$ increases affine rank by at most 1. Thus a period forces $`r\le14`$.

If $`t\lt32`$, the minimum for degree-3 orthogonality gives $`64-2t\ge16`$, so $`t\le24`$. Appendix A rules out $`t=22`$, which would give an odd support of size 20.

The case $`t=24`$ gives $`|D|=16`$, so $`D`$ is an affine 4-flat. Translate the entire projected support so that $`D`$ is a linear subspace $`U\subseteq G`$. Choose complementary coordinates and use $`y`$ for the four dual variables on $`U`$, and $`x`$ for the remaining dual variables. Either branch has the form
```math
u(y)+v(y,x),\qquad
u(y)=\sum_{p\in U}\epsilon_p\chi_p(y),\qquad
v(y,x)=2\sum_{(p,z)\in P}\eta_{p,z}\chi_p(y)\chi_z(x),
```
where $`P=P_b`$ has 12 points, and $`\chi`$ denotes a binary character. The function $`u`$ may differ between the two branches. In both it has sixteen nonzero Fourier coefficients. A *bucket* is the subset of $`P`$ with some fixed projected frequency $`z`$ in $`G/U`$. Here $`D=U`$ and $`P\cap D=\varnothing`$, so the zero bucket is empty. Every nonzero bucket has even size by the following observation.

**Parity of an exterior bucket.** Translate any nonempty singleton set $`D`$ so that $`U=\mathrm{aff}(D)`$ is linear. In a flat row with coefficients $`\pm1`$ on $`D`$ and $`\pm2`$ on $`P`$, fix $`z\ne0`$ in $`G/U`$ and choose an origin in $`z+U`$. Let $`P_z`$ be its subset of double positions, now indexed by $`U`$. For each direction whose image is $`z`$, the signed sum over unordered pairs is zero by flatness. No pair of singleton positions contributes. Double–double pairs contribute multiples of 4. Division by 2 and reduction modulo 2 show that $`1_D*1_{P_z}=0`$ in the group algebra $`\mathbb F_2[U]`$. Every vector is its own inverse, so $`1_{P_z}*1_{P_z}=(|P_z|\bmod2)\delta_0`$. Convolving once more and using $`D\ne\varnothing`$ gives $`|P_z|\equiv0\pmod2`$. This argument also shows that the internal difference of a two-point exterior bucket is a period of $`D`$.

Use the following toggle observation. If a linear functional on the projected frequencies takes value 1 on a chosen set of buckets and 0 on all other buckets, shifting $`x`$ by its dual vector changes the branch from $`A+B`$ to $`A-B`$, where $`B`$ collects the chosen buckets. Since both squares are 64, $`AB=0`$ and $`A^2+B^2=64`$ pointwise. In particular, a projected frequency outside the span of all the others can be toggled individually. A bucket with two distinct points has coefficient $`2(\eta_1\chi_{p_1}(y)+\eta_2\chi_{p_2}(y))`$, which equals $`\pm4`$ on one affine hyperplane in $`y`$ and is zero on its complement. Hence an individually toggleable two-point bucket is impossible.

At most six projected nonzero buckets can occur. If there are five and projected rank at least 5, the five are independent and at least one has two terms. If there are six, they each have two terms. Rank six, or a rank-five relation omitting some bucket, again gives an independently toggleable bucket. The remaining rank-five case has a sole relation using all six buckets. Its even size permits toggling all six at once, so $`u(y)v(y,x)=0`$. At any $`y`$ with $`u(y)=0`$, Parseval forces exactly four nonzero coefficients of magnitude 4 in $`v`$. Those four frequencies are independent because the only relation uses all six. Aligning their signs by choosing $`x`$ makes their sum 16, impossible. Hence $`u`$ never vanishes, which forces $`v`$ to vanish identically, contradicting its nonzero Fourier coefficients.

Each branch thus has projected linear rank at most 4. The full projected spectral support lies in the sum of $`U`$ and the spans of both sets of projected buckets. Lifting adds at most one dimension, so $`r\le1+4+4+4=13`$ when $`t=24`$.

### Outside the singleton span

Translate $`D`$ so that its affine span $`U`$ is linear of dimension $`m`$. The translation multiplies each branch by a character and preserves flatness. Every polynomial on $`U`$ of degree at most 3 extends without increasing degree, so the indicator of $`D`$ on $`U`$ is in $`\mathrm{RM}(m-4,m)`$. Equivalently, evaluate affine linear forms on $`D`$. The resulting unital triorthogonal space has dimension $`m+1`$ and distinct generator columns.

Choose a complement $`K`$ of $`U`$ in $`G`$, with dual coordinates $`y`$ for $`U`$ and $`x`$ for $`K`$. For either branch, write

```math
F_b(y,x)=u(y)+\sum_{z\in K}c_z(y)\chi_z(x),\qquad
u(y)=\sum_{p\in D}\epsilon_p\chi_p(y),\qquad
c_z(y)=2\sum_{(p,z)\in P_b}\eta_{p,z}\chi_p(y).
```

The exterior-bucket parity lemma gives $`|P_b\cap(z+U)|`$ even for each $`z\ne0`$. An odd total $`|P_b|`$ forces at least one double position in the zero bucket.

For fixed $`y`$, Parseval in $`x`$ gives

```math
64=(u(y)+c_0(y))^2+\sum_{z\ne0}c_z(y)^2.
```

A translation in $`x`$ can negate exactly the frequencies with $`\lambda(z)=1`$ for any linear functional $`\lambda`$ on $`K`$. Splitting the conditioned branch as $`A+B`$ according to this choice gives $`A+B,A-B\in\{\pm8\}`$, so $`AB=0`$ and $`A^2+B^2=64`$ pointwise. In particular, a single nonzero frequency can be toggled when it lies outside the span of the others. Such a bucket cannot contain only two points, because its coefficient is $`\pm4`$ on a nonempty affine hyperplane in $`y`$. The same contradiction applies to an active two-point bucket independently toggleable among the active frequencies at a particular $`y`$.

We also use a fact about the Walsh coefficients of a function with a single minority value. If an $`x`$-function equals $`8\sigma`$ except at $`x_0`$, where it equals $`-8\sigma`$, its nonzero-frequency coefficient has sign $`-\sigma\chi_z(x_0)`$. For nonzero distinct $`z_1,z_2`$, the product of the signs at $`z_1,z_2,z_1+z_2`$ is consequently $`-\sigma`$. When the three signs are signed characters in $`y`$, this identifies $`\sigma`$ with a signed character.

Let $`k_b`$ denote the linear rank of the nonzero bucket locations in branch $`b`$. The quotient support lies in $`U`$ plus their combined span, and undoing the quotient by $`a`$ adds at most one dimension. Hence

```math
r\le 1+m+k_0+k_1.
```

### The case $`t=20`$

Here $`m\le6`$ and $`|P_b|=10`$. If $`k_b\ge4`$, there are four or five nonzero buckets. Four are independent and at least one has size two. With five, all have size two. Unless their only linear relation uses all five buckets, one toggles independently. In the exceptional case, at fixed $`y`$ let $`j`$ be the number of active buckets. Then $`64=u(y)^2+16j`$. The positive possibilities for $`j`$ are 3 and 4, and such a $`y`$ exists because each two-point bucket is nonzero on half the dual points. At that $`y`$ the active locations form a proper independent subset. Any of them then toggles independently, which is impossible for a coefficient of magnitude 4.

Thus $`k_b\le3`$ in both branches, giving $`r\le13`$.

### The case $`t=18`$

Here the weight-28 bound gives $`m\le7`$ and $`|P_b|=9`$. At least one double lies in the zero bucket. Rank 4 would require four independent nonzero two-point buckets. Each would be individually toggleable and attains magnitude 4 on a nonempty set of inner characters, a contradiction.

Hence $`k_b\le3`$, and $`r\le14`$.

### The case $`t=16`$

Here (1) gives $`m\le8`$ and $`|P_b|=8`$. All exterior buckets have even size. Four independent nonzero buckets would be two-point buckets. Rank 3 with three nonzero buckets also gives an independently toggleable two-point bucket. The only remaining rank-3 possibility is exactly four two-point nonzero buckets, whose single relation uses all four. Here no terms are available for a zero bucket. All four can be toggled together because their only relation has even weight.

At each $`y`$ where at least one bucket is active, toggling gives $`u(y)=0`$. Parseval then makes all four buckets active, so the active sets coincide in one affine hyperplane. On its complement $`u(y)=\pm8`$. The character with frequency normal to these hyperplanes multiplies $`u`$ by a fixed sign, since $`u`$ is supported on the complementary hyperplane. Thus $`D`$ is paired along this nonzero frequency and the Fourier signs pair with that fixed relative sign. Restriction to the hyperplane **where $`u`$ is nonzero**, followed by division by 2, gives one coefficient $`\pm1`$ per pair, with 16 terms and values $`\pm4`$. Its affine support rank is at most 6 by the 16-point lemma, so $`m\le7`$.

If either branch has projected rank 3, $`r\le1+7+3+3=14`$. Otherwise $`r\le1+8+2+2=13`$.

### The case $`t=14`$

Here (1) gives $`m\le9`$ and $`|P_b|=7`$. At least one double lies in the zero bucket. Rank 3 requires three independent nonzero two-point buckets, again impossible by individual toggling.

Thus $`k_b\le2`$, yielding $`r\le1+9+2+2=14`$.

### The case $`t=12`$

Here (1) gives $`m\le10`$ and $`|P_b|=6`$. All exterior buckets have even size, and the zero bucket is even by the total size. Rank at least 2 requires two or three nonzero buckets. Two independent buckets include at least one of size two, which can be toggled independently. Three buckets necessarily have size two. If they are independent then each can be toggled. The remaining possibility is that the only nonzero locations are $`z_1,z_2,z_1+z_2`$, with no zero bucket.

For that possibility, let $`j`$ be the number of active buckets at a fixed $`y`$. Parseval gives $`64=u(y)^2+16j`$, and $`j\in\{0,3\}`$ because 32 and 48 are not integer squares. The simultaneous active set is one affine hyperplane in $`y`$, as each two-point bucket has an affine hyperplane as its active set. On it $`u(y)=\pm4`$, and the function in two $`x`$-bits has one minority point. The same product of signs shows that $`u/4`$ restricted to this hyperplane is a signed character. But restricting a sum with coefficients $`\pm1`$ at distinct frequencies to a codimension-one affine hyperplane can produce coefficients of magnitude at most 2. At most two of the original frequencies map to any one restricted frequency. This contradicts the coefficient of magnitude 4.

Thus $`k_b\le1`$, giving $`r\le1+10+1+1=13`$.

### The case $`t=10`$

By (1), the weight-44 odd support has $`m\le11`$. By the bucket count in Appendix C, each branch has at most one exterior dimension, so $`r\le1+11+1+1=14`$.

### The case $`t=8`$

If an outer bucket occurs, the four-point-bucket estimate in Appendix C gives $`r\le1+11+1+1=14`$. Otherwise (1) at weight 48 gives $`r\le1+12=13`$. This completes the multiplicity bound without a classification.

## Appendix C. A branch with one nonzero four-point bucket

This situation covers a branch with a nonzero bucket for either $`t=10`$ or $`t=8`$. For $`t=10`$ there are five double positions and only the zero bucket has odd size. For $`t=8`$ there are four double positions and every bucket has even size. If two nonzero buckets occur, both have size two and can be toggled independently. If a nonzero bucket occurs alone, it can be toggled and cannot have size two. It must have size four. There is one term at zero for $`t=10`$ and none for $`t=8`$. In particular $`k_b\le1`$ in either case.

For such a branch write the constant coefficient in $`x`$ as $`A(y)=u(y)+c_0(y)`$ and the nonzero bucket's coefficient as $`2W(y)`$, where $`W`$ has four distinct signed Fourier terms. Toggling gives $`W(y)\in\{0,\pm4\}`$, and $`A(y)=0`$ exactly where $`W(y)\ne0`$. For each $`y`$ the product of the four signed characters in $`W(y)`$ is $`+1`$: divisibility by 4 is equivalent to an even number of minus signs. At $`y=0`$ the product of the coefficient signs is therefore $`+1`$. Dividing out those signs gives the trivial character, so the XOR of the four frequencies is zero. Their distinctness already shows that they form an affine 2-plane. At an active $`y`$ all four terms in $`W(y)`$ have the same sign. Thus its active set is an affine space with direction orthogonal to the span $`L`$ of the differences of its four frequencies. Parseval for $`W`$ shows that the active set has relative size $`1/4`$, so $`\dim L=2`$. Translate the active set to the linear slice $`L^\perp`$ by translating $`y`$, which only changes Fourier signs.

On the other three slices of $`y`$ modulo $`L^\perp`$, $`A(y)=\pm8`$. On each of them divide by 2 and consider the resulting flat $`\pm4`$ Fourier sum on $`L^\perp`$, whose frequencies are indexed by $`U/L`$. Let $`B_j`$ denote its support and $`E_j`$ the support of odd coefficients, for $`j=1,2,3`$.

In each frequency coset modulo $`L`$, the signed coefficients of $`A`$ sum to zero, since $`A`$ vanishes on $`L^\perp`$. An ordinary coset contains zero, two or four singleton terms. Two opposite terms give coefficients of magnitude 1 on exactly two of the three slices after division by 2. Four terms with balanced signs give a coefficient of magnitude 2 on exactly one slice, since a balanced sign pattern on a four-point affine plane is a signed nonconstant character. If the zero bucket contributes a single magnitude-2 term, its coset contains exactly two singleton terms. Indeed, it contains at most three since the magnitude-2 term is at a distinct point, and their signed sum must cancel that term. The two singleton terms have the same sign, which is opposite to the sign of the magnitude-2 term. The three folded magnitudes on this coset are $`1,1,2`$, in some order, by evaluating the three nontrivial characters on a pair of distinct nonzero offsets from the magnitude-2 frequency.

It follows that every nonzero coefficient in a folded spectrum has magnitude 1 or 2, that $`E_1\triangle E_2\triangle E_3=\varnothing`$, and that each quotient coset occupied by $`D`$ occurs in at least one $`B_j`$. For $`t=10`$ the exceptional coset is also a common point of all three $`B_j`$.

Put $`d_j=|B_j\setminus E_j|`$. Parseval gives $`|E_j|=16-4d_j`$. The $`\pm4`$ Fourier sum is constant modulo 8, so $`E_j`$ is degree-2 orthogonal by the same coefficient expansion used above. Thus $`d_j\in\{0,1,2,4\}`$.

We now bound the affine rank of the folded union by 9, allowing empty odd sets. Lift each frequency $`p`$ to $`(1,p)`$ and write $`H(B)`$ for the linear rank of the lifted set. For nonempty $`B`$, $`H(B)=1+\mathrm{affdim}\,B`$. A flat row with singleton set $`E`$, doubled set $`P`$ and $`d=|P|`$ satisfies $`H(E\cup P)+d\le7`$. To see this, put $`e=|E|=16-4d`$ and write $`\sigma_p,\eta_q`$ for the signs. By the amplitude condition and $`(1+is)/\sqrt2=\exp(i\pi s/4)`$ for $`s=\pm1`$, one obtains the identity below on all lifted characters.
```math
i^d\prod_{p\in E}(1+i\sigma_p\chi_{(1,p)})
  =-2^{e/2}\prod_{q\in P}\eta_q\chi_{(1,q)} .
```
Taking the real part and comparing coefficients at $`v=\sum_{q\in P}(1,q)`$ shows that at least $`2^{e/2}`$ subsets of lifted singletons sum to $`v`$. Every nonempty fiber of the subset-sum map has size $`2^{e-H(E)}`$. Thus $`H(E)\le e/2`$. If $`d\gt0`$, the relation $`v\in\mathrm{span}\{(1,p):p\in E\}`$ saves a dimension when adjoining $`P`$, giving $`H(E\cup P)\le e/2+d-1=7-d`$. If $`d=0`$, the coefficient at zero is $`-256`$, while the empty subset contributes $`+1`$. At least 258 subsets must sum to zero. This forces $`H(E)\le7`$ and proves the signed 16-point bound simultaneously.

Order the rows so $`d_1\le d_2\le d_3`$, put $`s=d_2+d_3-d_1`$, and set $`I=E_2\cap E_3`$. Parity and the three energy identities give $`|I|=8-2s`$, so $`0\le s\le4`$. Adjoining the first row to the other two adds at most $`d_1`$ lifted dimensions, because $`E_1=E_2\triangle E_3`$. Submodularity gives $`H(B_1\cup B_2\cup B_3)\le14-s-H(I)`$. For $`s=0,1,2,3,4`$ the cardinality of $`I`$ gives respective lower bounds $`4,4,3,2,0`$ on $`H(I)`$. Hence the union has affine rank at most 9. Its support covers the image of the original inner support. Lifting back across the plane increases affine rank by at most 2. This proves the rank-12 exclusion independently of any catalogue.

Consequently a branch with a nonzero exterior bucket has $`m\le11`$ for $`t=8`$. The same argument in Section 3 excludes an inactive row with 48 singleton positions spanning a hyperplane of dimension 12 and four doubles in its exterior coset.

## References and verification

1. Yu. V. Tarannikov, *On values of the affine rank of the support of spectrum of a plateaued function*, Discrete Mathematics and Applications 16 (2006), 401–421. [Original Russian article and conjecture](https://doi.org/10.4213/dm65) · [English translation](https://doi.org/10.1515/156939206778609769) · [preprint](https://eprint.iacr.org/2005/399).

2. S. Nezami and J. Haah, *Classification of small triorthogonal codes*, Physical Review A 106 (2022), 012437. [DOI](https://doi.org/10.1103/PhysRevA.106.012437).
3. A. Wills, S. P. Jain and S. Singh, *Classification of Generalised Triorthogonal Codes through Length 54*, arXiv:2609.30860 (2026). [Paper](https://arxiv.org/abs/2609.30860) · [data](https://doi.org/10.6084/m9.figshare.33717319). Catalogue indices in this manuscript refer to Git commit `cff733756c7bdf4e60e542e85af4142384a05e60`.

4. Yu. V. Tarannikov, *О верхней оценке аффинного ранга носителя спектра платовидной функции*, Proceedings of the X International Seminar “Discrete Mathematics and Its Applications”, Moscow (2010), 529–531. The author's dissertation confirms this bibliographic entry. We could not verify which bounds the conference paper proves. [Dissertation bibliography, entry 180, p. 286](https://dissovet.msu.ru/file/dissovet-docs/414f7890-14d5-11ee-99c4-005056b96f20#page=286).
5. A. V. Khalyavin, M. S. Lobanov and Yu. V. Tarannikov, *On plateaued Boolean functions with the same spectrum support*, Siberian Electronic Mathematical Reports 13 (2016), 1346–1368. Page 1355 asks whether the recursively constructed $`f_k`$ attains the largest affine rank of the spectrum support among all plateaued functions with support size $`4^{k+1}`$. [Journal article](https://doi.org/10.17377/semi.2016.13.105).
6. Yu. V. Tarannikov, *Конструкции и свойства корреляционно-иммунных и платовидных булевых функций*, doctoral dissertation, Moscow State University (2023). Section 4.5, p. 175 states the conjectured maximum for general $`h`$. [Dissertation](https://dissovet.msu.ru/file/dissovet-docs/414f7890-14d5-11ee-99c4-005056b96f20#page=175).

The exact Python checks and Lean verification instructions are in the [repository guide](README.md). The catalogue route's local rank, membership, inequivalence and odd-pair tests have Lean certificates. Its class counts come from the cited enumeration. The elementary argument in Sections 1–3 and Appendices A–C gives a separate proof of the upper bound.

In Lean, the exterior-bucket parity argument uses `CapMiddle.outer_bucket_even`. Choose a quotient character separating the exterior label from zero and take the half-row on its exterior side.

The Lean statement for the sharp rank is `Walsh64.sharp14 : HasWitness 14 ∧ UpperBound`. [Main theorem](lean/Walsh64/RoundEight.lean) · [Verification instructions](lean/README.md)

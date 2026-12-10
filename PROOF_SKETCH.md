# A polynomial bound for sweeping sequences of planar point sets

**Theorem.** For every integer $n\ge 2$, there is a set $P_n$ of $n$ points in the plane, no three collinear, with at most $2n^5$ sweeping sequences. The sequences are counted as permutations of $P_n$, with a permutation and its reverse counted separately.

## Definitions

A **sweep** of a finite set $Q$ is a continuous motion of a line that starts and ends disjoint from the convex hull of $Q$ and crosses each point of $Q$ exactly once. A permutation of $Q$ is a **sweeping sequence** if some sweep crosses its points successively in that order. Call $A\subseteq Q$ **separated** if its convex hull and the convex hull of $Q\setminus A$ are disjoint. We include $\varnothing$ and $Q$ as separated sets. A **prefix set** of a permutation is the set of its first $k$ points, for $0\le k\le |Q|$.

A vector $w=(w_x,w_y)$ is **regular** for $Q$ if the numbers $w\cdot p$, $p\in Q$, are pairwise distinct. They order $Q$ by increasing value. Form two directed graphs $G_+(Q)$ and $G_-(Q)$ on the subsets of $Q$. Put an edge $A\to B$ in $G_+(Q)$ whenever $A,B$ are consecutive prefix sets of the order for some regular $w$ with $w_y>0$. Use $w_y<0$ for $G_-(Q)$. An edge occurs only once in each graph, regardless of how many vectors realize it. A full path runs from $\varnothing$ to $Q$.

## Construction

Fix $n$ and set $M=4n$. List the indices $1,\ldots,n$ by taking the smallest and largest remaining indices alternately, starting with the smallest. Write this list as $e_1,\ldots,e_n$. Thus $e_{2k-1}=k$ and $e_{2k}=n+1-k$ whenever the indicated position exists. Set

$$
H_r=M^{n-r},\qquad y_{e_r}=(-1)^{r+1}H_r,\qquad
q_i=(i,y_i),\qquad P_n=\{q_1,\ldots,q_n\}.
$$

For an interval of indices $I=\{a,\ldots,b\}$, write $P_I=\{q_i:i\in I\}$. Call the interval **central** if $a+b=n+1$. Deleting both endpoints of a central interval leaves another central interval whenever the remainder is nonempty. All these intervals use the heights of the same $P_n$.

## Lemma 1. Paths and sweeps

For any finite $Q$ with $|Q|\ge2$, the following three descriptions give the same permutations of $Q$.

1. The permutation is a sweeping sequence.
2. Every prefix set of the permutation is separated.
3. Its successive prefix sets form a full path in $G_+(Q)\cup G_-(Q)$.

**Proof.** A sweep gives separated prefix sets. Indeed, orient the moving line continuously so that all points start on its positive side. Between the $k$th and $(k+1)$st crossings, the first $k$ points are on its negative side and the others on its positive side.

Suppose now that every prefix set is separated. For each such set $D$, take an affine function $f_D$ strictly negative on $D$ and strictly positive on $Q\setminus D$. To obtain it when both sides are nonempty, let $x,y$ be closest points in their respective compact convex hulls and put $u=y-x$. Moving $x$ along a segment towards any $z$ in the first hull cannot decrease the squared distance to $y$ at its initial endpoint. The one-sided derivative gives $u\cdot(z-x)\le0$. Moving $y$ towards a point $z'$ in the second hull gives $u\cdot(z'-y)\ge0$. Since $u\cdot(y-x)>0$, the function $f_D(z)=u\cdot(z-(x+y)/2)$ has the required signs. For $D=\varnothing,Q$ take the constants $+1,-1$, respectively.

Consider one step $A\subset B=A\cup\{q\}$. The values $f_A(q)$ and $f_B(q)$ have opposite signs. Some convex combination $h$ of the two functions vanishes at $q$. At every other point their signs agree, so $h$ is strictly negative on $A$ and strictly positive on $Q\setminus B$. Write $h(z)=w\cdot(z-q)$. These strict inequalities on $w$ persist in an open disk. The line $w_y=0$ and the finitely many lines $w\cdot(p-p')=0$ for $p\ne p'$ cannot cover that disk. Choose a vector in the disk avoiding all of them. In its projection exactly the points of $A$ precede $q$. This realizes the edge $A\to B$ in one of the two graphs, including when $A=\varnothing$ or $B=Q$.

Finally, a full path specifies a permutation by the single point added at each edge. To realize it by a moving line, use the witnessing normal $w$ at each edge and translate the line $w\cdot z=c$ from just below to just above the projection of the new point. Regularity lets us cross that point alone. Between two such translations, the final affine function $w\cdot z-c$ of the first and the initial one of the next are both negative on the prefix already crossed and positive on its complement. Interpolate these two functions linearly. Throughout the interpolation both signs occur, so the linear part is nonzero, and the zero line moves continuously without meeting any point. The initial and final lines have all points strictly on one side. This constructs a sweep. A permutation and its path determine each other uniquely. $\square$

## Lemma 2. The order of the crossings

For $i<j$, put $t_{ij}=(y_j-y_i)/(j-i)$. All these numbers are distinct. In increasing order of $t_{ij}$, every pair involving $e_r$ and a later index occurs before every pair of indices from $e_{r+1},\ldots,e_n$. In particular, $P_n$ is in general position.

**Proof.** A pair whose first removed index is $e_r$ has either the left endpoint at height $H_r$ or the right endpoint at height $-H_r$. The other height has absolute value at most $H_{r+1}$. Its slope therefore satisfies

$$
t_{ij}\le-\frac{H_r-H_{r+1}}{n-1}
       =-\frac{M-1}{n-1}H_{r+1}<-2H_{r+1}.
$$

For two later indices, the height difference is at least $-2H_{r+1}$ and the horizontal distance is at least one, so their slope is at least $-2H_{r+1}$. This orders the groups of slopes according to their first removed index.

Within one group, two pairs share an index that is an endpoint of the remaining interval. For three indices $i<j<k$ the identity

$$
t_{ik}=\frac{(j-i)t_{ij}+(k-j)t_{jk}}{k-i}
$$

places $t_{ik}$ strictly between the other two slopes whenever they differ. If $i$ is removed first, the group inequality gives $t_{ij}<t_{jk}$, so $t_{ij}<t_{ik}$. If $k$ is removed first, it gives $t_{jk}<t_{ij}$, so $t_{jk}<t_{ik}$. This distinguishes every two pairs in a group. Three collinear points with distinct first coordinates would give equal slopes. $\square$

## Lemma 3. Prefix sets on a central interval

Let $I=\{a,\ldots,b\}$ be central, with $a<b$. Let $A$ be a proper prefix set of a regular projection of $P_I$ with $w_y>0$.

* If $q_a\in A$, then $A$ is an initial segment of $q_a,q_{a+1},\ldots,q_b$.
* If $q_a,q_b\notin A$, then $A$ is an initial segment of $q_{a+1},\ldots,q_{b-1}$.
* $A$ cannot contain both $q_a$ and $q_b$.

**Proof.** Scale the normal by a positive factor to write it as $(-t,1)$. The difference between the projection values of $q_j$ and $q_i$, for $i<j$, is $(j-i)(t_{ij}-t)$. Thus at very negative $t$ the indices occur in increasing order. Each pair reverses exactly once, at its own slope.

The first two removed indices of $I$ are $a,b$. For each $a<j<b$, Lemma 2 gives $t_{aj}<t_{jb}$, and the weighted-average identity gives $t_{aj}<t_{ab}<t_{jb}$. Hence the crossing with $q_b$ is the last crossing of $q_a$ in $I$.

For $t<t_{ab}$ the order after deleting $q_a$ is still $q_{a+1},\ldots,q_b$, and $q_b$ is last in the full order. A prefix containing $q_a$ consists of it and the earliest remaining indices. A prefix avoiding both endpoints is an initial segment of the interior.

For $t>t_{ab}$, the point $q_a$ is last. As long as no two interior points have crossed, their relative order is increasing. Once any two interior points have crossed, Lemma 2 ensures that $q_b$ has already passed every interior point and is first. At that stage only the empty prefix avoids both endpoints. This reasoning also covers intervals with zero or one interior point. Regularity excludes $t=t_{ab}$. In every case one endpoint is last. $\square$

## Lemma 4. Counting paths in the upper half of the direction circle

For a nonempty central interval $I$ of size $m$, the number $A(I)$ of full paths in $G_+(P_I)$ is $1+\binom m2$. In particular, $A(I)\le m^2$.

**Proof.** For $m=1,2$, the counts are $1,2$. Suppose $m\ge3$ and let $J=I\setminus\{a,b\}$. Deleting $q_a,q_b$ from a path permutation gives a full path in $G_+(P_J)$. Indeed, each step adding an interior point has a witnessing projection on $P_I$. Its restriction to $P_J$ is regular and realizes the corresponding step there.

By Lemma 3, the later of $q_a,q_b$ in any path permutation is last. Consider the following possibilities.

1. **$q_a$ precedes $q_b$.** Before $q_a$ appears, the prefix sets are initial segments of the interior. From the appearance of $q_a$ until the last step, they are initial segments of $q_a,\ldots,q_b$. Thus the interior points occur in increasing order, and the position of $q_a$ determines the permutation. There are at most $m-1$ choices.
2. **$q_b$ is first.** The last point is $q_a$. Deleting these two points leaves a path on $P_J$ which determines the original permutation. There are at most $A(J)$ choices.
3. **$q_b$ precedes $q_a$ and is not first.** The singleton prefix avoids both endpoints, so it is $\{q_{a+1}\}$. After restriction to $J$, every nonempty prefix contains this left endpoint of $J$. Lemma 3 on $J$ forces its entire order to be increasing. For $|J|=1$ the order is already fixed. Only the position of $q_b$, from $2$ to $m-1$, remains to be chosen. There are at most $m-2$ choices.

Consequently $A(I)\le A(J)+2m-3$. Since $\binom m2-\binom{m-2}2=2m-3$, induction gives $A(I)\le1+\binom m2$. For the reverse inequality, increase $t$ from $-\infty$ to $+\infty$. By Lemma 2 exactly one pair reverses at each crossing, adding one inversion to the index order. The $1+\binom m2$ intervening open intervals, including the two unbounded ones, give different projection permutations. Each supplies a full path in $G_+(P_I)$. $\square$

## Lemma 5. Splitting a path between the two graphs

Write $P=P_n$ and $A_n=A(\{1,\ldots,n\})$. The number of full paths in $G_+(P)\cup G_-(P)$ is at most $2nA_n^2$.

**Proof.** Negating a normal reverses its projection order. Thus $A\to B$ is an upper-graph edge exactly when $P\setminus B\to P\setminus A$ is a lower-graph edge. Reversing a path and taking complements at every vertex shows that the two graphs have the same number $A_n$ of full paths.

Consider the prefix chains of the increasing and decreasing index orders. Both chains occur in both graphs. The upper graph realizes the orders at sufficiently negative and sufficiently positive $t$, and negating those normals realizes them in the lower graph. Let $\mathcal D$ be the union of the vertices of these two chains. The chains share just $\varnothing$ and $P$, so $|\mathcal D|=2n$.

Every upper-graph edge endpoint containing $q_1$ lies on the increasing chain, by Lemma 3 and the inclusion of $P$ itself. By complementation, every lower-graph edge endpoint missing $q_1$ lies on the decreasing chain.

Take any full path in the union and locate the edge adding $q_1$. Before this edge, any lower-graph edge has both endpoints on the decreasing chain. Their sizes differ by one, so they form an actual edge of that common chain. The entire part before the addition can therefore be taken in the upper graph. After the addition, any upper-graph edge has both endpoints on the increasing chain and is likewise an edge of the lower graph. The entire part after the addition can therefore be taken in the lower graph.

If the edge adding $q_1$ is an upper-graph edge, cut the path at its target, which is on the increasing chain. Otherwise it is a lower-graph edge, and we cut at its source on the decreasing chain. In either case the cut is a vertex $D\in\mathcal D$. The path follows the upper graph to $D$ and the lower graph from $D$ to $P$.

For a fixed $D$, choose a common chain through $D$. Appending its fixed suffix embeds the possible upper-graph initial paths to $D$ into the $A_n$ full upper-graph paths. Prepending its fixed prefix embeds the possible lower-graph final paths from $D$ into the $A_n$ full lower-graph paths. Hence at most $A_n^2$ concatenations are available for each of the $2n$ cut vertices. $\square$

## Proof of the theorem

The distinct first coordinates give $|P_n|=n$, and Lemma 2 gives general position. By Lemmas 1, 5 and 4, the number $S_n$ of sweeping sequences of $P_n$ satisfies

$$
S_n\le 2n A_n^2
   =2n\left(1+\binom n2\right)^2
   \le 2n^5.
$$

Thus for any prescribed $N\ge1$ we may take $n=\max\{2,N\}$. The same constants $C=2$ and $d=5$ work for every $N$. $\square$

## Exact counts for small sets

To count full paths, sample each open interval of regular upper directions and also take the reverse of each sampled order. For consecutive slopes $u/v<r/s$ with positive denominators, the integer normal $(-(u+r),v+s)$ samples their intervening interval. Sort the integer dot products, take the union of the directed prefix edges, and sum the numbers of paths into each vertex from its immediate predecessors, starting with one path at $\varnothing$.

The table gives the counts for the constructed sets. For $2\le n\le14$, a separate computation built both convex hulls at every subset cut and recovered exactly the same edge set. For $2\le n\le9$, testing every permutation against these hull cuts also gave the displayed totals.

| $n$ | Upper-graph paths $A_n$ | Sweeping sequences $S_n$ |
|---:|---:|---:|
| 2 | 2 | 2 |
| 3 | 4 | 6 |
| 4 | 7 | 12 |
| 5 | 11 | 22 |
| 6 | 16 | 36 |
| 7 | 22 | 56 |
| 8 | 29 | 82 |
| 9 | 37 | 116 |
| 10 | 46 | 158 |
| 11 | 56 | 210 |
| 12 | 67 | 272 |
| 13 | 79 | 346 |
| 14 | 92 | 432 |
| 15 | 106 | 532 |
| 16 | 121 | 646 |
| 17 | 137 | 776 |
| 18 | 154 | 922 |
| 19 | 172 | 1086 |
| 20 | 191 | 1268 |

Throughout the measured range $4\le n\le20$, the second differences satisfy $S_n-2S_{n-1}+S_{n-2}=2\lfloor(n-1)/2\rfloor$.

## Relation to the source paper

Jan Kynčl and Jan Soukup, in *Sweeping and shelling sequences of point sets* (arXiv 2612.07909), identify sweeping sequences with permutations having separated prefixes. They construct $n$-point sets with at most $2^{O((\log n)^2)}$ shelling sequences and consequently at most that many sweeping sequences. They ask whether arbitrarily large general-position sets can have at most polynomially many sweeping sequences. The theorem above answers that question for every size $n\ge2$. Equivalent definitions · Upper bound · Open question

The paper also states the general lower bound $n^2-n$. For $P_n$, Lemma 2 makes all segment directions distinct, so rotating a regular projection normal exhibits $n^2-n$ different strict projection orders over a full turn. For general-position sets that have parallel segments, the following argument verifies the same lower bound for sweeping sequences. Lower bound in the source

Rotate a regular normal through a half-turn. Each of the $K=\binom n2$ pairs reverses order once. At a simultaneous event, each tied projection level contains just two points, since three at one level would be collinear. Swap the tied pairs one at a time in any chosen order. Each intermediate permutation has separated prefixes. A cut between levels is separated using the event normal. A cut within a pair is separated by tilting that normal slightly to put the chosen point first, keeping the strict order between levels, and putting the threshold between the two points.

Over the opposite half-turn use the same list of pair swaps, including their order at simultaneous events. Relative to the initial permutation, the sets of inverted pairs in the first half are exactly the successive prefixes of the list of $K$ pairs. In the second half they are the complements of those prefixes. Every nonempty prefix contains the first pair, and the complement of any nonempty prefix omits it. Thus the two collections share only the empty and full inversion sets. Together they give $2K=n^2-n$ distinct permutations, each a sweep by Lemma 1. $\square$

# Every negative difference occurs in Kimberling's greedy walk

**Theorem.** Every negative integer occurs exactly once in [A131389](https://oeis.org/A131389). Given a bound for the first appearances of $-1,\ldots,-(p-1)$, we obtain an explicit bound for the first appearance of $-p$.

This answers the negative part of [Clark Kimberling's Problem 13(2)](https://faculty.evansville.edu/ck6/integer/unsolved.html). The positive differences, coverage of the positive integers by the vertices, and the two sign conditions remain outside the theorem.

## The rule

Start at 1. From the current vertex $x$, move to the largest unvisited positive integer below $x$ reached by a previously unused signed difference. If there is none, take the least unvisited integer above $x$ reached by an unused signed difference.

The positive-target condition follows the example in Problem 13 and Rule 1 in [A131388](https://oeis.org/A131388). In particular the first move is to 2. In the notation below $a_0=1$ and $\Delta_i=a_{i+1}-a_i$. Kimberling's $d(1)=0$ is followed by $\Delta_0,\Delta_1,\ldots$

| First eleven terms | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Vertex | 1 | 2 | 4 | 3 | 6 | 10 | 8 | 5 | 11 | 7 | 12 |
| Difference | 0 | 1 | 2 | −1 | 3 | 4 | −2 | −3 | 6 | −4 | 5 |

Only finitely many vertices and differences have been used at any stage. The rule therefore defines a unique infinite walk, with distinct vertices and distinct differences.

## A short proof

Suppose $-p$ never occurs, where $p>0$. The absolute values of the moves tend to infinity because no signed difference repeats. After some time $N$, every move has length greater than $p$.

Take $B$ larger than all vertices through time $N$. If $y>B$ and the walk visits $y+p$, then it must have visited $y$ earlier. Otherwise $-p$ would be available, and the rule would choose a negative move of length at most $p$.

Consequently, if $a_i>B$ and $a_j=a_i+kp$, then $j\ge i+k$. Indeed, the $k$ predecessors in the progression must occur in order, and each vertex occurs at most once. In particular, a single move from above $B$ cannot be $+kp$ for any $k\ge2$.

Only finitely many moves start at or below $B$. Choose $k\ge2$ so that none of these moves is $+kp$. This move is now unused everywhere, and from any $a_i>B$ it leads to an unvisited vertex. Every rise from above $B$ must therefore have length at most $kp$. Since the differences are distinct, there can be only finitely many such rises. An infinite strictly descending tail in the positive integers is impossible. This proves the theorem.

## An explicit waiting time

Let $T$ count moves, and suppose all negative differences of magnitude less than $p$ occur in the first $T$ moves. Put

$$
H=2T+1,\quad Q=(H+2)p,\quad K=H+Q.
$$

Then **the first $10K+2$ moves include $-p$**. Starting with $T_0=0$, one may take

$$
T_p=20(p+1)T_{p-1}+30p+12.
$$

Thus $T_p+2\le 2\cdot20^p(p+1)!$ by induction. These estimates are deliberately conservative.

1. **Height.** After $n$ moves, $a_n\le2n+1$. Before a rise from $a_n$ to $a_{n+1}$, each positive integer smaller than the target is either a visited vertex or reached by a used difference. There are at most $n+1$ of the first kind and $n$ of the second. A drop preserves the bound.

2. **Order.** Write $L=10K+1$. Suppose the first $L+1$ moves miss $-p$. Up through vertex $a_L$ the predecessor argument works above $H$. A vertex $y+p$ with $y>H$ occurs after time $T$, so all shorter negative steps are already used. The extra move out of $a_L$ is included here.

3. **Counting rises.** From a source $x>H$ all $H+1$ candidates $x+2p,\ldots,x+(H+2)p$ are unvisited. No corresponding difference could have been used from a source above $H$. At most $H$ could have been used from lower sources. Thus a rise from above $H$ has length at most $Q$. Together with the $H$ possible low sources this gives at most $K$ rises in the first $L$ moves.

4. **Counting drops.** Add $4K$ to each of the $L$ signed differences. Each rise then contributes at most $2L+4K$ by the height bound. Only drops of magnitude less than $4K$ can contribute positively. There are at most $4K$ of them, each contributing at most $4K$. Since $a_L\ge1$,

$$
4KL\le a_L-1+4KL\le K(2L+4K)+16K^2.
$$

This implies $L\le10K$, a contradiction.

## A sufficient condition for visiting every vertex

Let $D_N$ count drops among the first $N$ moves. The excess of drops over rises is $2D_N-N$. If this excess stays below a fixed bound along any unbounded sequence of prefix lengths, **every positive vertex occurs exactly once**. The remaining question is whether the walk satisfies that hypothesis.

Here is a finite estimate. Suppose $L\le N$ and all negative differences of magnitudes 1 through $2L$ occur in the first $N$ moves. Then the visited vertices include every positive integer $h$ with

$$
h \le D_L - (2D_N-N).
$$

To prove it, suppose $h$ is still missing. Among the first $N$ sources, keep the sources of all rises and the sources of drops in the first $L$ moves. There are $N-D_N+D_L$ distinct retained vertices. At most $h-1$ are below $h$. Assign each retained vertex $x>h$ the drop of magnitude $x-h$.

* For a rise from $x$, that drop has already occurred. Otherwise the walk could have stepped down to $h$.
* A source in the first $L$ moves has $x\le 2L-1$ by the height bound. The hypothesis supplies its drop.

These charges are distinct, so $N-D_N+D_L\le h-1+D_N$. This contradicts the displayed bound. To see the infinite criterion, choose a prefix with $D_L$ larger than the desired vertex plus the fixed bound. Such a prefix exists because all negative differences occur. Keep $L$ fixed and take a sufficiently late $N$ in the given subsequence to cover the required differences.

There is also an estimate that uses just the last prefix. We have $D_{6k}\ge k$. Otherwise at least $5k+1$ distinct rises contribute more than $12k^2$ in total length, but the at most $k-1$ drops have length at most $12k$ apiece and the net gain is at most $12k$. Taking $L=6k$ shows that coverage of the first $12k$ negative differences guarantees all positive vertices through $k-(2D_N-N)$ whenever $6k\le N$.

For example, the last row of [the computation](checkpoints.txt) has $N=9{,}999{,}999{,}999$ and $2D_N-N=-3$. Taking $L=2{,}147{,}483{,}647$ from an earlier row gives $D_L=1{,}073{,}741{,}822$. The drop data alone therefore guarantee all positive vertices through $1{,}073{,}741{,}825$. The direct vertex count below goes further.

## Lean verification

Lean 4.36.0 with the standard library. [Greedy.lean](Greedy.lean) constructs the walk and proves uniqueness, the predecessor argument and the theorem. [Bounds.lean](Bounds.lean) proves the height bound, the finite argument and the recurrence. The displayed factorial estimate is an elementary consequence in the text. [Vertices.lean](Vertices.lean) proves both counting estimates and the sufficient condition in `Greedy.visits_all_of_balance`.

~~~sh
lake build
lake env lean Audit.lean
lake env leanchecker --fresh Vertices
~~~

The principal statements are `Greedy.negative_exactly_once` and `Greedy.finite_cover`. The axiom check uses only `propext`, `Classical.choice` and `Quot.sound`. The proofs are independent of the computation below.

## Finite computation

[cover.cpp](cover.cpp) searches the positive walk with four sets of bits. For each sign the bit for magnitude $u$ in a step set records whether that signed step has occurred. Aligning a vertex set with it makes bit $u$ of the union equal to zero exactly when both the step and the destination are new. Reversing the vertex set handles the test at $x-u$. For a negative move the last possible magnitude is $x-h$, where $h$ is the first unvisited positive vertex. For a positive move the height bound supplies the limit.

A full word of 64 bits stays full forever. Its forward link skips to a later word, and a search shortens links along the way. Whole pages preceding the smallest hole are released. The mirror drops the corresponding pages at the other end. A Python implementation [check.py](check.py) uses ordinary sets, scans down first, and checks all twelve output columns step by step through term 8,192.

~~~sh
g++ -std=c++20 -O3 -march=native cover.cpp -o cover
python3 check.py
./cover 10000000000 > local.txt
diff checkpoints.txt local.txt
~~~

The columns are the one-based index, vertex, incoming signed difference, negative move count, the first missing positive vertex, the first missing positive difference, the first missing negative magnitude, the largest vertex and the largest magnitudes of the two signs (positive first), then the longest positive and negative runs. The program prints power-of-two checkpoints, the last row and any first violation of a sign condition. A second argument prints the initial rows up to the given index.

The ten-billion-term run took 412 seconds and peaked at 2,440,300 kB on the test machine. For a smaller check, run only the Python comparison after compiling.

Through term 10,000,000,000 neither sign occurs three consecutive times. All positive vertices through 6,617,402,702 and every signed difference in $[-4469897870,4580984570]$ occur in this prefix, counting the initial zero. This finite evidence does not establish the remaining conjectures.

# Theorem map and proof guide

All names below are in namespace **Spike**. The [types printed by Lean](verification/statements.txt) specify the exact domains. The technical notation in each section is local to that section.

| Claim | Principal declarations | Source |
|---|---|---|
| Original graph, square, proper coloring, exact minimum | SquareAdj, SquareCan, SquareExact, square_adj_iff | [Graph](Spike/Graph.lean), inherited |
| Disjoint label sets across every edge | SquareMulti, fold_bridge | [SquareFold](Spike/SquareFold.lean), inherited |
| Cut offsets and unused positions | Gap.model | [Model](Joint/Model.lean) |
| Small excess cannot pay two eligible claims | Gap.Model.no_sharing | [Transfer](Joint/Transfer.lean) |
| Nonnegative local cost, strict gain, arbitrary multiplicities | Gap.balance, Gap.positive, Gap.periodic, Gap.square_lower | [Charge](Joint/Charge.lean) |
| Rounding and ordinary optima | strict_folds, strict_ordinary, cycle_band, critical_band, five_band, seven_band, seven_family, near_6_139 | [Bands](Joint/Bands.lean) |
| Exact boundary family and comparison | edge_family | [Joint](Joint.lean) |
| Prescribed-period lower and upper bounds | double_period_bound, double_interval_iff, double_band, double_endpoint, square_double_iff | [Double](Joint/Double.lean), [Upper](Joint/Upper.lean), [Joint](Joint.lean) |
| Matching failures on the exceptional branch | ideal_band_period, square_band_defect, defect_6_154 | [Ideal](Joint/Ideal.lean) |
| Integer recurrence and circular spacing at the endpoint | Orbit.lift, Orbit.Lift.spacing | [Orbit](Joint/Orbit.lean), [Spacing](Joint/Spacing.lean) |
| Joint obstruction via a complete palette | Orbit.Lift.collision, Orbit.endpoint | [Collision](Joint/Collision.lean) |
| Directional failures in every block | Orbit.forward, Orbit.backward, endpoint_local, local_6_154, endpoint_result | [Local](Joint/Local.lean), [Joint](Joint.lean) |
| Comparison with a dense independent set and the ordinary bracket | Rectangle.linked_witness, test_6_154 | [Witness](Joint/Witness.lean), [Joint](Joint.lean) |

Use $L=2m+1$, $K=L+2$, $n=a+m+1$, $B=n-L$, $A=2n-L$. The forbidden differences are $1,\ldots,L-1$, $B,\ldots,n-1$ and $A-1$. The exceptional congruence is $n=qK+L-2$. Here integers are used for signed quantities even when the original parameters are natural numbers.

## 1. Unused positions and the strict bound

Use [Row.cuts and Row.pack](Solution/Packing.lean) on an arbitrary increasing bi-infinite list of independent points $x_i$. The right cut $f_i$ is the first index at distance at least $n$ to the right, the left cut $g_i$ the last at distance at least $n$ to the left. Set

$$
y_i=f_i-i-q,\quad z_i=i-q-g_i,\quad r_i=y_i-z_i,\quad
p_i=x_i-iL-f_i-g_i,\quad t_i=x_{i+q}-x_i-n.
$$

The packing inequality says $p$ is nondecreasing. Thus $p_{i+q}-p_i$ records unused space. The identity is

$$t_i=p_{i+q}-p_i+r_{i+q}-r_i-L+2.$$

A short span has $t_i=-L-1-s$, $s\ge0$. Its cut offsets $y_i,z_{i+q}$ lie between $1$ and $1+s/L$. A nonnegative $t_i$ gives $-t_i/L\le y_i,z_{i+q}\le0$. For $q+3\le L$ all offsets are at most 2. The isolated forbidden difference gives an extra unit in the two neighbouring inequalities when $s=0$. See the fields of **Gap.Model** for the exact statements, including the one-step bounds used below.

### Why a small excess cannot be shared

Suppose $0\le t_i<L-4$, both $t_{i-q}$ and $t_{i+q}$ equal $-L-1$, and $t_{i-2q},t_{i+2q}<2L$. The offsets force $r_i=-1$, $r_{i+q}=1$. The two outside intervals $[i-q,i]$ and $[i+q,i+2q]$ are flat for $p$, and the middle uses at most $2L-9$ units.

In **Bridge.narrow** every long span with start in $[i-q,i+q]$ has both of its direct offsets zero. **Bridge.pair** says that if a start $j$ in $[i-q,i]$ is long then $j+q$ is short. On each flat part $r$ can fall by at most two in one step. Applying this at the ends and using the near sides of the two cuts bounds both $p_{i+q-1}-p_i$ and $p_{i+q}-p_{i+1}$ by $L-3$. It also forces $i-q+1$ to start a short span.

A change from short at $j$ to long at $j+1$ would make $j+1+q$ short. The two $L-3$ bounds, the cut identity and the two-unit limits on the fall of $r$ force this last short span to have $s=0$, with insufficient excess immediately before it. The isolated difference rules that out. **Bridge.transition** checks these inequalities without any periodicity assumption. Induction reaches $i$, contradicting its nonnegative excess.

### Directional transfers

Set $G(x,r,w)$ equal to **Gap.give**. Here $x$ is the donating excess, $r$ is the receiving excess and $w$ is the excess one additional step of length $q$ in that direction. A large donor starts with half its available budget $5x+L-3$ in each direction. When $x=L+1$ or $L+2$, the formula reallocates part of this budget to a tight neighbour with a small opposite neighbour. For $0\le x<L-4$ an eligible neighbour can receive the whole budget. The preceding nonsharing lemma prevents two such payments. For the special large donors the **strong** field of the model is decisive. If two tight neighbours both require the larger payment, both central cut offsets equal $-1$ and the one-gap packing inequality forces $x\ge L+3$.

Write $W_i=G(t_i,t_{i-q},t_{i-2q})$ and $E_i=G(t_i,t_{i+q},t_{i+2q})$. The net cost

$$C_i=10t_i+2(L-3)+E_{i-q}+W_{i+q}-W_i-E_i$$

is nonnegative. The **loose** and **tight_charge** lemmas check the receiving side. In the loose case put $u=y_i-1$, $v=z_{i+q}-1$, $a=-z_i$, $b=-y_{i+q}$. Then $s+1\le a+b+u+v$ and $Lu,Lv\le s$. The proof treats $s=1$ separately. **spend** checks both outgoing payments together.

The equality analysis is important. At zero cost a short span is tight with one neighbour at 1 and the other between $L+1$ and $L+3$. A long span of zero cost has both neighbours below $L-4$. If its own excess is below $L-4$, one of them must be short. In a zero-cost block one can therefore find an index $j$ with $t_j\ge L-4$ within $2q$ of its chosen center. The neighbouring equalities force $t_j=L+3$ and $y_{j+1}=-1$. This propagates $t_{j+1}\ge L-4$. After $q$ steps propagation collides with the short neighbour at $j+q$. The proof locates positive cost in every $7q+1$ consecutive indices.

For a row with $x_{i+N}=x_i+T$ define

$$F_i=\sum_{j=0}^{q-1}(10x_{i+j}+W_{i+j}-E_{i-q+j}).$$

Its increment is $2(5n+3-L)+C_i$. Summing the increments over sliding blocks of $7q+1$ indices retains at least one extra unit in each block. Summing over a period now yields **Gap.periodic**. The inherited [density_transfer](Solution/Density.lean) repeats finite columns with padding and sums over the palette, giving the bound for unrestricted multiple assignments. This part uses individual color classes. Sections 3–5 address simultaneous compatibility.

### Upper bounds

For **cycle_band**, the inherited [cycle_upper](Spike/Cycle.lean) uses residues $qx\bmod n$ in bins of size $q$. In **five_band** and **seven_band** the independent rectangles and the sufficient conditions are those of [Rectangle.stagger](Last/Stagger.lean). In its notation take $t=1$ in both cases. For five take the vertical shift $m-1-2q$ and $m+4$ bins on each side. For seven take zero shift and $m+5$ bins on each side. The new lower bound forces optimality.

## 2. The period A

Assume $qK-1\le n\le qK+L-2$. Read the cycle in the order $y=2x\bmod A$ using the explicit inverse **halfCycle**. An odd gap in a color must be at least $L+2$, and an even gap at least $2L$. If a color had exactly $2q$ occurrences then at least one gap would be even since $A$ is odd. This would require $A\ge 2qK+L-2$, contrary to the upper end of the range. More occurrences are excluded by the basic gap bound. Summing over colors gives $A\le k(2q-1)$. For sufficiency use the residues $(2q-1)x\bmod A$ in bins of size $2q-1$. **double_steps** checks the separation at all forbidden differences. The upper witness has the required period.

## 3. Joint matching on the band

In the window with positions $t-B$, $t,\ldots,t+L-1$, $t+n-1$ at most one palette entry can be missing. On shifting by one, denote the outgoing triple of colors by $(a,b,d)$ and the incoming triple by $(e,f,g)$ in position order. **IdealStep** requires $a$ among $f,g$, $g$ among $a,b$, $b$ among $e,f,g$, and $f$ among $a,b,d$. No extra condition on $d,e$ is imposed.

Assuming all these requirements, the indicator of $b=g$ has period $B$, and that of $b\ne e$ has period $n-1$. Call them a mark and a turn, respectively. A mark forces a turn. A turn changes the missing color unless $d=e$. In this exception both adjacent positions are marked. Two changes within $L-3$ positions force a new mark by uniqueness of the missing color. The proof of **no_adjacent** propagates adjacent turns and uses two-step repetitions along progressions of difference $B$ to obtain a contradiction. The $q=1$ case uses the inherited window bound.

Turns must then be at least $L-2$ apart. A mark forces turns on an entire class modulo $H=L-1$, leaving no other turns. Thus $B=wH$, with $3w=H+5$ or $3w=2H+8$. **orbit_periods** gives periods $3w+1$ and $2+(2-H)w$ on that class. Integer combinations give $H+4$, and each case contradicts a forbidden difference. With no mark, the first matching requirement gives period $A$, excluded by Section 2. This proves a matching failure throughout the band.

## 4. Two offsets suffice at the endpoint

Here $B=L^2-L-8$. Suppose every point has a same-color successor and predecessor at distances in $\{n,A\}$. Define $s(x)=1$ for a match at $n$, and 2 otherwise. Since $B$ is forbidden, the two directional requirements make $s$ periodic with period $B$. A constant choice gives period $n$ or $A$, already impossible. A function with periods $B,L$ here is constant by reducing first to period 8 and then halving three times. Translate so that $s(0)\ne s(L)$.

Define $J(0)=0$ and $J(j+1)-J(j)=s(jL)$. With $M=J(B)+L$ one gets $B+L<M<2B+L$ and

$$J(j+B)=J(j)+M-L,\qquad c(jL+(v+J(j))B)=c(vB).$$

The color sequence at multiples of $B$ has period $M$. Take two indices $0\le u,v<M$ of the same color. Write $(v-u)L=rM+i$ with $0\le i\le L+3$ when studying a short circular separation. Choose $h,d$ with $hL=rB+d$ and $0\le d<L$. For $d=0$, divisibility by $L$ and the forbidden difference $B$ leave only $u=v$, $i=0$.

If $d>0$, the equal-colored lift at indices $j,v$ and $j+h,u$ has signed difference $d+B G(j)$ with

$$G(j)=J(j+h)-J(j)+r-(v-u).$$

The two intervals of forbidden differences exclude 0 and 1 for $G$, whose successive values differ by at most one. Summing the recurrence excludes $G\ge2$ everywhere, hence $G\le-1$. This yields

$$d(M-L)+(L-i)B\le0.$$

For $d=1$, comparing at shift $h-1$ and using the isolated difference strengthens the left side by $L(2B+L-M)$. Consequently distinct equal-colored indices require $i\ge L+3$. At equality, if $M=N(L+3)$, the case $d=1$ would force $2B+L-M=5$ and $L$ dividing 3. Thus $d=2$ is necessary.

Now give every $u$ the $L+3$ consecutive residues starting at $Lu$ modulo $M$, in the layer of color $c(uB)$. The spacing lemma makes the assignment injective. The domain and target each have $M(L+3)$ entries, so every layer fills its cycle. **Lift.next** finds an equal-color successor at exact separation $L+3$. Starting at zero, take $N=\lfloor M/(L+3)\rfloor$ such steps. The remainder is too short to separate two distinct indices, so the walk returns to zero and $M=N(L+3)$. The sum of the carries $r$ is $-1$. Since every step gives $L\mid rB+2$, we have $L\mid 2N-B$, hence $L\mid N+4$. The strict range of $M$ gives $L<N+4<2L$, a contradiction.

## 5. From one direction on a finite stretch to a global contradiction

Suppose each starting point in a block of length $(B+1)D$, $D=B(A+3)$, matches forward at $n$ or $A$. The choice $s$ cannot decrease along steps of size $B$. In **plateau**, the sum on the first $B$ entries at each successive block boundary stays between $B$ and $2B$. Some adjacent boundary sums coincide. Monotonicity gives a $B$-periodic choice on the intervening length $D$.

Extend only the choice periodically. Following $B$ successive matches, the total displacement is independent of the start, since the sum of the choices along the progression of step $L$ has periods $L$ and $B$. This displacement $P$ is a multiple of $B$, with $A\le P$ and $P+A\le D$. The original colors agree $P$ apart for the first $A$ entries. Thus the first $P$ colors can be repeated to give a legal coloring on all integers. The periodic choice determines both forward and backward matches there, contradicting Section 4. Reflection gives the reverse-direction result on every block.

In [Witness](Joint/Witness.lean) the inherited rectangle has width $U=3q-2$ and period $P=(U-1)A+n$. Within a row one moves by $A$. At the last column a step of $n$ returns to the first column modulo $P$. This proves both matching properties on the dense independent set. The palette argument is essential to the obstruction.

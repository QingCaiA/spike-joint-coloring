# Joint coloring in the critical band

[中文成果说明](RESULTS.zh-CN.md) · [Proof and theorem map](PROOF.md) · [查新与局限](PRIORITY.md) · [Checked declarations](verification/statements.txt)

For integers $2\le m<a$, join integers at distances $1,\ldots,m,a$. Write $\chi(m,a)$ for the ordinary chromatic number of the square. The question concerns **all** colorings of the infinite integer line. See [Benmedjdoub, Sopena and Bouchemakh, 2016 preprint, §6](https://arxiv.org/pdf/1602.09111#page=12).

**We prove $\chi(6,139)=17$ and several infinite exact bands.** At $(6,154)$ the ordinary answer remains 16 or 17. We determine the optimum with period 309 and prove local restrictions on arbitrary hypothetical 16-colorings.

## Ordinary and multiple colorings

Put $L=2m+1$, $K=L+2$, $n=a+m+1$, $A=2n-L=2a+1$, $B=n-L$. On the exceptional branch $n=qK+L-2$, take $m\ge6$ and $1\le q\le L-3$. For a $b$-fold assignment of $k$ labels with $b>0$, the new bound is

$$
[2(7q+1)(5n+3-L)+1]b\le 10q(7q+1)k.
$$

In particular $(5n+3-L)b<5qk$. The strict inequality matters on the boundary. The following exact values include a construction and a lower bound against every smaller palette.

| Sufficient conditions | Ordinary $\chi$ | Lean |
|---|---|---|
| $L\le 2q+2,\quad 5q+7\le4L$ | $K+2$ | [critical_band](Joint/Bands.lean) |
| $d\ge0,\quad 5dq+7\le4L,\quad L\le(d+1)q+2$ | $K+d+1$ | [cycle_band](Joint/Bands.lean) |
| $q\ge2,\quad 20q+7\le4L,\quad L+3\le6q$ | $K+5$ | [five_band](Joint/Bands.lean) |
| $q\ge6,\quad 30q+7\le4L,\quad L\le8q+1$ | $K+7$ | [seven_band](Joint/Bands.lean) |

For every $s\ge1$, set $m=5s+1$, $q=8s+1$ and $a=qK+m-2$. Then $\chi=K+2$ even though the previous lower bound allows $K+1$. The specialization $s=1$ gives $(6,139)$. For every $q\ge6$, taking $m=4q$ and $a=qK+m-2$ gives $\chi=8q+10$, one below the earlier candidate. The upper constructions and the dense independent rectangles are inherited. See [provenance](NOTICE.md).

## Joint obstruction at the endpoint

At $n=L^2-8=(L-2)K-4$ and $m\ge6$, let $R=(B+1)B(A+3)$. In any proper coloring $c$ using at most $K+1$ colors, every block of $R$ consecutive integers contains positions $x,y$ such that

$$
c(x)\notin\{c(x+n),c(x+A)\},\qquad
c(y)\notin\{c(y-n),c(y-A)\}.
$$

The witnesses may differ. There is no assumed period or prescribed shape. [endpoint_result](Joint.lean) gives this condition together with the ordinary bracket $K+1\le\chi\le K+2$ and the exact minimum $K+2$ under period $A$, for every endpoint in this range. Yet [linked_witness](Joint/Witness.lean) shows that the earlier periodic independent rectangle has density above $1/(K+1)$ and has both matches everywhere on its support. The obstruction concerns simultaneous use of the palette. [square_band_defect](Joint/Ideal.lean) gives a different local matching obstruction throughout the critical range.

For $(6,154)$ the two offsets are 161 and 309, and $R=6\,880\,224$. [test_6_154](Joint.lean) separates ordinary bounds, the prescribed-period optimum of 17 and the 532-fold construction with 8504 labels.

**Prescribed period.** For $2\le m<a$ and any $q\ge1$ with $qK-1\le n\le qK+L-2$, [square_double_iff](Joint.lean) proves that a $k$-coloring with period $2a+1$ exists exactly when $2a+1\le k(2q-1)$. Shorter least periods dividing the given one are allowed.

## Reproduce

Use Lean 4.36.0, bundled Lake and Python 3.10 or newer. There are no external Lean packages. With the pinned toolchain on PATH, run

~~~sh
python verify.py
python examples.py
~~~

The first command rebuilds in an empty directory, checks the statement inventory and inherited hashes, audits transitive axioms and runs a fresh kernel replay. Add the flag **--record** to replace the logs. The second command checks sample words and rectangles independently and plays no part in the proof.

[Build](verification/build.txt) · [Axiom audit](verification/axioms.txt) · [Kernel replay](verification/replay.txt) · [SHA-256](verification/sha256.txt) · [Examples](verification/examples.txt)

Code is MIT. The research text is CC BY 4.0. [Credits and provenance](NOTICE.md) include Codex's contribution. This work has not been peer reviewed. No priority or first-formalization claim is made.

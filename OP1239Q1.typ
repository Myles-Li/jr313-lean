#set document(title: "Strict improvement of shallow network approximation without attainment")
#let ink = rgb("#162d40")
#let tone = rgb("#15695f")
#set page(paper: "a4", margin: (x: 24mm, top: 26mm, bottom: 25mm),
  header: context [
    #set text(font: "Libertinus Serif", size: 9pt, fill: tone)
    #smallcaps[Neural network approximation]#h(1fr)OP-1239 · Question 1
    #v(-4pt)
    #line(length: 100%, stroke: 0.45pt + rgb("#9ab7b5"))
  ], footer: context [
    #set text(size: 9pt, fill: ink)
    #line(length: 100%, stroke: 0.4pt + rgb("#c0cfce"))
    #v(-4pt)
    #emph[Strict improvement without attainment]#h(1fr)#counter(page).display("1 / 1", both: true)
  ])
#set text(font:"Libertinus Serif",size:12.3pt,lang:"en",fill:ink)
#set par(justify:true,leading:0.72em,spacing:1.07em)
#show link: set text(fill:tone)
#show heading: set text(fill:ink)
#show heading.where(level: 2): set text(size:15pt)
#show heading.where(level: 3): set text(size:12pt,fill:tone)
#show math.equation: set text(fill:rgb("#102631"))
#set block(above:1.04em, below:1.04em)
#text(size:23pt, weight:"bold")[Strict improvement of shallow network \ approximation without attainment]

#strong[Abstract.] Can a single extra hidden unit lower the best squared error when there is no best network? For a discriminatory activation, the answer is yes whenever the error is positive. The key is to choose one accurate, possibly wide network as a reference. Its individual units give a finite list of ways to extend any narrower network. Averaging their squared errors gives a strict improvement at the level of infima. This proves Conjecture 3.13 in the 2024 preprint of Jentzen and Riekert [1].

== 1. Why pointwise improvement is insufficient

Improving every candidate need not lower the infimum. For instance, $1+1 \/ (2n)$ is smaller than $1+1 \/ n$ for every positive integer $n$, yet both sequences have infimum 1. An improvement can vanish as the old candidates approach their best possible error.

For shallow networks, Proposition 3.11 of [1] improves each network with positive risk. Corollary 3.12 deduces strict improvement of the infimum when a minimizer exists. We remove that assumption by obtaining a bound whose parameters are fixed before taking the infimum.

=== The setting

Let $d$ be a positive integer, $a<=b$ real, and $X=[a,b]^d$ with a finite Borel measure $mu$. Let $f:X -> RR$ be bounded and measurable, and let $sigma: RR -> RR$ be locally bounded and measurable. We use the Borel structures. Write

$ phi_(w,s)(x)=sigma(w dot x+s), quad D={phi_(w,s): w in RR^d, s in RR}. $

The activation is #strong[discriminatory] for $mu$ if the only $u in L^1(mu)$ satisfying $integral_X phi u thin d mu = 0$ for every $phi in D$ is zero almost everywhere. For $h>=0$ an integer, put

$ A_h = lr({c + sum_(i=1)^h v_i phi_i : c,v_i in RR, phi_i in D}), quad I_h = inf_(g in A_h) integral_X (g-f)^2 thin d mu. $

In particular, $A_0$ consists of constants. The finiteness of $mu$ also follows in Setting 3.1 of [1] from the finite risks at the constants 0 and 1, since $1 <= 2 f^2 + 2 (1-f)^2$ pointwise.

#strong[Theorem 1.] If $sigma$ is discriminatory for $mu$, then $I_(h+1) < I_h$ whenever $I_h>0$. Equivalently, strict decrease holds for every $h < cal(K)$, where $cal(K)=inf ({h >= 0 : I_h = 0} union {infinity})$ over integer widths.

#pagebreak()
#set par(leading:0.74em, spacing:1.06em)
== 2. A uniform bound from one reference

Work in a real Hilbert space $H$. For $A != emptyset$ and $f in H$, write $E_A=inf_(g in A) norm(f-g)^2$. Suppose $D subset H$ is a collection of features. We will only use the ability to rescale an old output and add a multiple of one feature.

#strong[Lemma 2.] Suppose that $g in A$, $phi in D$, $0<t<1$ and $v in RR$ imply $(1-t)g+v phi in B$. Fix a finite sum $q=sum_(j=1)^m a_j phi_j$ with $m>=1$, $phi_j in D$, and define

$ y_j=m a_j phi_j, quad E = norm(f-q)^2, quad V = 1/m sum_(j=1)^m norm(y_j-q)^2. $

For every $0<t<1$ we have

#math.equation(block: true, numbering: "(1)")[$ E_B <= (1-t) E_A + t E + t^2 V. $]

In particular, $E<E_A$ implies $E_B<E_A$.

#strong[Proof.] Fix $g in A$. The mean of the $y_j$ is $q$. Each candidate $g_j=(1-t)g+t y_j$ belongs to $B$, even if their mean does not. Hence $E_B$ is at most the average of their squared errors.

Write $r=(1-t)(f-g)+t(f-q)$. Since $f-g_j=r-t(y_j-q)$, the cross terms cancel on averaging. This gives

#math.equation(block: true, numbering: "(1)")[$ E_B <= 1/m sum_(j=1)^m norm(f-g_j)^2 = norm(r)^2 +t^2 V. $]

For any $u,z in H$, expanding both squares gives

$ norm((1-t)u+t z)^2 = (1-t)norm(u)^2 +t norm(z)^2 -t(1-t)norm(u-z)^2. $

Apply this identity to $u=f-g$ and $z=f-q$. Dropping the last, nonpositive term bounds (2) by $(1-t) norm(f-g)^2+t E+t^2 V$. The same $q$, its decomposition and $t$ work for every $g$. Taking the infimum over $g in A$ proves (1).

Now let $Delta=E_A-E>0$. Choose $t=Delta \/ [2(V+Delta)]$, so $0<t<=1 \/ 2$ and $t V <= Delta \/ 2$. Thus

$ E_A-E_B >= t(Delta-t V) >= (Delta^2)/(4(V+Delta)) >0. $

This includes $V=0$. The gain depends on the reference but is independent of the old candidate.~$square.stroked$

#pagebreak()
#set par(leading:0.65em,spacing:0.96em)
== 3. Application to the network class

#strong[Proof of Theorem 1.] Take $H=L^2(X,mu; RR)$. Each affine map sends $X$ to a compact subset of the real line. Local boundedness of $sigma$ therefore bounds each feature, with a bound that may depend on its parameters. Measurability and finiteness of $mu$ put every feature, the constants and $f$ in $H$. We use their equivalence classes. In particular, $I_h=E_(A_h)$.

#strong[Finding the reference.] Suppose a class $u in H$ is orthogonal to all features. A measurable representative satisfies

$ norm(u)_1 <= mu(X)^(1\/2) norm(u)_2 < infinity. $

Its products with the features are integrable and have integral zero. Discrimination gives $u=0$ almost everywhere. Thus the closed linear span of $D$ has zero orthogonal complement and equals $H$. If $I_h>0$, choose a finite linear combination $q$ with $norm(f-q)^2 < I_h$. Since the zero output is feasible, $q$ is nonzero.

#strong[Checking the width.] For $g in A_h$, multiplying its output weights and its output bias by $1-t$ realizes $(1-t)g$. Appending one feature with any real coefficient $v$ realizes $(1-t)g+v phi$ in $A_(h+1)$. Lemma 2 applies with $A=A_h$ and $B=A_(h+1)$, proving strict decrease even at $h=0$.

Finally, an extra unit of weight zero preserves any output. The sequence is therefore nonnegative and nonincreasing, so $I_h>0$ exactly when $h < cal(K)$. This remains true if no width has zero infimum.~$square.stroked$

#set text(size:10.8pt)
#set par(leading:0.56em,spacing:0.95em)
#strong[Context and scope.] The averaging in Lemma 2 adapts the relaxed greedy argument of Barron et al. [2, proof of Theorem 2.4, (2.43)–(2.45)]. Here the starting output is arbitrary and the comparison is between two infima. Borodin and Kopecká [3, p. 2] discuss strict decrease when best approximants exist. No priority claim is made. The result concerns Question 1 of #link("https://openfrontiers.vercel.app/problems/icm-2022-opt-26")[OP-1239] only. It gives no convergence or speed guarantee for a training algorithm.

#strong[Verification and disclosure.] ChatGPT and Codex contributed to the proof, checks, writing and Lean source. The companion file OP1239Q1.lean uses induction on the linear span to obtain the quadratic estimate. Its main results, question\_one and conjecture\_3\_13, were checked locally with Lean 4.33.1 and Mathlib at commit #text(size:8pt)[0df444a360eaa60ab8c11dca51a86af692955474].

#set text(size:10.4pt)
=== References

[1] A. Jentzen and A. Riekert. #emph[Non-convergence to global minimizers for Adam and stochastic gradient descent optimization and constructions of local minimizers in the training of artificial neural networks]. #link("https://arxiv.org/pdf/2402.05155v1#page=15")[arXiv:2402.05155v1] (2024), pp. 10–15. #link("https://doi.org/10.1137/24M1639464")[Journal article], SIAM/ASA Journal on Uncertainty Quantification 13 (2025), 1294–1333. All numbering here follows arXiv v1. The #link("https://zenodo.org/records/15101184")[March 2025 manuscript] has a different Corollary 3.13 on p. 12.

[2] A. R. Barron, A. Cohen, W. Dahmen and R. A. DeVore. #link("https://arxiv.org/pdf/0803.1718#page=15")[Approximation and learning by greedy algorithms]. Annals of Statistics 36 (2008), 64–94.

[3] P. A. Borodin and E. Kopecká. #link("https://arxiv.org/pdf/2108.04612#page=2")[Sequences of m-term deviations in Hilbert space]. Journal of Approximation Theory 284 (2022), 105821. Page reference to arXiv v1.

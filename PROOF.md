# A Planar Self-Affine Set with Unequal Lower and Upper Box Dimensions

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/banaji-2612-11237-o2bbe42f2>
- **Source problem:** arXiv:2612.11237
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.25033795>
- **Palomar Registry (Lean-verified):** [PALOMAR-2026-12-18-000116](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000116&version=1)
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

We construct an explicit six-map dyadic iterated function system of invertible affine contractions in the plane whose attractor $F \subset [0,2] \times [0,1]$ satisfies $\underline{\dim}_{\mathrm{B}}(F) \le \frac{9}{8} < \frac{8}{7} \le \overline{\dim}_{\mathrm{B}}(F)$. In particular, the box dimension of $F$ does not exist, answering Open Question~1.4 of Amlan Banaji (`arXiv:2612.11237`) in the negative. Lifting the same six maps into $\mathbb{R}^3$ by a rapid Cantor contraction yields a six-map strongly separated self-affine set $\widetilde{F} \subset \mathbb{R}^3$ with $\underline{\dim}_{\mathrm{B}}(\widetilde{F}) \le \frac{227}{200} < \frac{8}{7} \le \overline{\dim}_{\mathrm{B}}(\widetilde{F})$, answering Banaji's Open Question~1.5 in the negative as well.

## Introduction and main results

The existence of the box (Minkowski) dimension for every self-affine set was a long-standing folklore problem in fractal geometry, formulated explicitly by Jurga~\cite[Question~1.3]{Jurga23} and by B\'ar\'any, K\"aenm\"aki, and Kolossv\'ary~\cite[Question~1.5]{BKK26} (Conjecture~1.1 of~\cite{Banaji26}). Affirmative results held across many classical families: all self-similar sets~\cite{Falconer89}, typical self-affine sets in the sense of Lebesgue-almost-every translation~\cite{Falconer88}, Bedford--McMullen carpets~\cite{Bedford84,McMullen84}, generic upper-triangular fractals~\cite{FalconerMiao07}, and overlapping triangular Gatzouras--Lalley carpets under separation or transversality hypotheses~\cite{KolossvarySimon19}. Meanwhile, non-existence of the box dimension had been established for broader non-affine or sub-self-affine systems by Jurga~\cite{Jurga23}, Banaji and Rutar~\cite{BanRu24}, and Baker, Banaji, Feng, Lai, and Xiong~\cite{BBFLX}.

Banaji~\cite[Theorem~1.2]{Banaji26} recently disproved the folklore conjecture in $\R^3$ using a $1{,}048{,}607$-map iterated function system (IFS) whose maps share a common invertible diagonal linear part $\operatorname{diag}(2^{-5}, 2^{-5}, 2^{-10})$, and lifted that example to strongly separated self-affine sets in $\R^d$ for all $d \ge 4$~\cite[Corollary~1.3]{Banaji26}. Because that construction relies on a two-dimensional slow eigenspace to separate two families of translations, Banaji asked in~\cite[Section~1.4]{Banaji26} whether the box dimension of every self-affine set in $\R^2$ must still exist (Open Question~1.4), and whether the box dimension of every strongly separated self-affine set in $\R^3$ must exist (Open Question~1.5). In this note we answer both questions in the negative with an explicit six-map planar system.

**Theorem.** 
Let $t = \sum_{j=1}^{\infty} 2^{-j!} \in (\frac{1}{2}, 1)$ be the binary Liouville constant, and define the six-map planar IFS $\Phi = \{F_{a,b} : a, b \in \{0,1\}\} \cup \{G_d : d \in \{0,1\}\}$ on $\R^2$ by
\begin{align*}
  F_{a,b}(x, y) &= \begin{pmatrix} 2^{-1} & 0 \\ 0 & 2^{-6} \end{pmatrix} \begin{pmatrix} x \\ y \end{pmatrix} + \begin{pmatrix} 2^{-1}(a + tb) \\ 0 \end{pmatrix} = \left(\frac{x + a + tb}{2}, \; \frac{y}{64}\right), \\
  G_d(x, y) &= \begin{pmatrix} 2^{-8} & 2^{-1} - 2^{-8} \\ 0 & 2^{-1} \end{pmatrix} \begin{pmatrix} x \\ y \end{pmatrix} + \begin{pmatrix} 2^{-1} d \\ 2^{-1} d \end{pmatrix} = \left(\frac{x + 127 y + 128 d}{256}, \; \frac{y + d}{2}\right),
\end{align*}
for $a, b, d \in \{0,1\}$. Then $\Phi$ consists of six pairwise distinct invertible affine contractions of $\R^2$, and its unique nonempty compact attractor $F \subset [0,2] \times [0,1]$ satisfies
\[
  \lbdim(F) \le \frac{9}{8} < \frac{8}{7} \le \ubdim(F).
\]
In particular, $\bdim(F)$ does not exist, answering Open Question~1.4 of~\cite{Banaji26} in the negative.

Following Hutchinson~\cite{Hutchinson81} and Banaji~\cite[Section~1.1]{Banaji26}, a *self-affine set* in $\R^d$ is the unique nonempty compact attractor $F = \bigcup_{i=1}^\ell \phi_i(F)$ of a finite collection of pairwise distinct invertible Euclidean affine contractions $\phi_i(z) = A_i z + \tau_i$ ($A_i \in \GL_d(\R)$, $\|A_i\|_2 < 1$), satisfying the *strong separation condition* (SSC) when $\phi_i(F) \cap \phi_j(F) = \emptyset$ for all $i \neq j$; its lower and upper box dimensions $\lbdim(F), \ubdim(F)$ are defined via minimal covers by open Euclidean balls of radius $r > 0$. Applying Banaji's one-dimensional Cantor lifting device~\cite[Corollary~1.3]{Banaji26} directly to the six maps of Theorem~(thm:main) settles Open Question~1.5 of~\cite{Banaji26} at the same time.

**Corollary.** 
Label the six maps of Theorem~(thm:main) as $\Phi = \{\phi_0, \dots, \phi_5\}$ and define $\widetilde{\Phi} = \{\widetilde{\phi}_i\}_{i=0}^5$ on $\R^3$ by
\[
  \widetilde{\phi}_i(x, y, z) = \left(\phi_i(x, y), \; 2^{-300} z + \frac{i}{8}\right) \qquad (0 \le i \le 5).
\]
Then $\widetilde{\Phi}$ is a six-map IFS of invertible affine contractions on $\R^3$ satisfying the strong separation condition, and its attractor $\widetilde{F} \subset [0,2] \times [0,1] \times [0,1]$ satisfies
\[
  \lbdim(\widetilde{F}) \le \frac{227}{200} < \frac{8}{7} \le \ubdim(\widetilde{F}),
\]
answering Open Question~1.5 of~\cite{Banaji26} in the negative.

### Proof overview and structural mechanism

To build a planar counterexample without a third coordinate, we replace Banaji's common diagonal matrix with two upper-triangular linear parts
\[
  A_F = \begin{pmatrix} 2^{-1} & 0 \\ 0 & 2^{-6} \end{pmatrix}, \qquad
  A_G = \begin{pmatrix} 2^{-8} & 2^{-1} - 2^{-8} \\ 0 & 2^{-1} \end{pmatrix}
\]
that share the horizontal invariant line $L = \R e_1$ ($e_1 = (1,0)^\top$) with *opposite diagonal dominance*. Along $L$, the matrix $A_F$ contracts slowly ($2^{-1} > 2^{-6}$), whereas $A_G$ contracts rapidly ($2^{-8} < 2^{-1}$) while shearing the diagonal $y = x$ onto itself. This creates a one-way phase asymmetry: outer $G$-maps applied *after* $F$-maps ($G \circ F$, i.e., $G$ preceding $F$ in the composition word) crush $F$'s horizontal shifts at rate $2^{-8}$, whereas $F$-maps applied *after* $G$-maps ($F \circ G$) leave $F$'s horizontal shifts uncrushed at scale $2^{-1}$.

The proof of Theorem~(thm:main) proceeds in four elementary lemmas with no external theorems beyond Hutchinson's existence and uniqueness theorem~\cite{Hutchinson81}. In Section~(sec:upper), Lemma~(lem:admissible) verifies admissibility and places a full dyadic grid $\{(2^{-M}D, 2^{-M}D)\}$ on the diagonal inside $F$. Lemma~(lem:upper) then exploits the $n$-th dyadic truncation $t_n = p_n / q_n$ ($q_n = 2^{n!}$) at the resonance scale $r_n = \frac{1}{4} q_n^{-7}$: applying $n!$ maps from $\{F_{a,b}\}$ to the diagonal grid of size $q_n^6$ yields $q_n^8$ points in $F$ whose pairwise separation is at least $\frac{3}{4} q_n^{-7}$ because $p_n$ is odd, forcing $N_{r_n}(F) \ge q_n^8$ and $\ubdim(F) \ge \frac{8}{7}$. In Section~(sec:lower), Lemma~(lem:cutset) introduces a finite vertical-weight stopping cutset $V_N$ and bounds the horizontal width of every matrix image $A_\sigma([0,2]\times[0,1])$ by its peak exponent $E(\sigma)$. Lemma~(lem:lower) evaluates the covering number at the off-resonance scale $\rho_n = 2^{-\frac{1}{2}(n+1)!}$: replacing $t$ by $t_n$ perturbs cylinder translations only along $e_1$ by less than $\rho_n$, collapses prefix $F$-translations onto a finite rational grid controlled by the prefix letter counts, and taking the geometric mean with the raw word count followed by two binomial bounds cancels the mixed letter counts identically, leaving $\lbdim(F) \le \frac{9}{8}$. Section~(sec:ssc) proves Corollary~(cor:ssc) and records remarks on a five-map refinement and the structural floor.

## Admissibility and the resonance lower bound

To fix notation, we equip $\R^d$ with the Euclidean norm $|z| = (z_1^2 + \cdots + z_d^2)^{1/2}$. For a nonempty bounded set $E \subset \R^d$ and $r > 0$, let $N_r(E)$ be the smallest number of open Euclidean balls $B(z, r) = \{w \in \R^d : |w - z| < r\}$ covering $E$, so that
\[
  \lbdim(E) = \liminf_{r \searrow 0} \frac{\log N_r(E)}{-\log r}, \qquad
  \ubdim(E) = \limsup_{r \searrow 0} \frac{\log N_r(E)}{-\log r},
\]
and $\bdim(E)$ exists precisely when $\lbdim(E) = \ubdim(E)$. Write $D_K = \{0, 1, \dots, K - 1\}$ for each positive integer $K$. Let $\Sigma = \{F_{0,0}, F_{0,1}, F_{1,0}, F_{1,1}, G_0, G_1\}$, and write each $\varphi_i \in \Phi$ ($i \in \Sigma$) as $\varphi_i(z) = A_i z + \tau_i$, where $A_i = A_F$ for $i = F_{a,b}$ and $A_i = A_G$ for $i = G_d$. For a finite word $\omega = (i_1, \dots, i_L) \in \Sigma^L$ ($L \ge 0$), we compose from left to right: $\varphi_\omega = \varphi_{i_1} \circ \cdots \circ \varphi_{i_L}$ and $A_\omega = A_{i_1} \cdots A_{i_L}$, with $\varphi_\emptyset = \mathrm{id}$ and $A_\emptyset = I$. For each integer $n \ge 1$, set
\[
  t_n = \sum_{j=1}^{n} 2^{-j!} = \frac{p_n}{q_n}, \qquad
  q_n = 2^{n!}, \qquad
  p_n = \sum_{j=1}^{n} 2^{n! - j!}.
\]

We first check that $\Phi$ defines an admissible self-affine IFS whose attractor lies inside $K_0 = [0,2] \times [0,1]$ and contains all dyadic points on the unit diagonal.

**Lemma.** 
The six maps in $\Phi$ are pairwise distinct invertible affine contractions of $\R^2$ with Euclidean Lipschitz constants at most $1/\sqrt{2}$. Every $\varphi_i \in \Phi$ maps $K_0 = [0,2] \times [0,1]$ into itself, so the attractor $F$ satisfies $F \subseteq K_0$ and $(0,0) \in F$. In addition, for every integer $M \ge 0$ and every $D \in D_{2^M}$, the diagonal point $(2^{-M} D, \, 2^{-M} D)$ belongs to $F$.

**Proof.** 
We have $\det A_F = 2^{-7} \neq 0$ and $\det A_G = 2^{-9} \neq 0$, so $A_F, A_G \in \GL_2(\R)$. For any vector $v = (x, y)^\top \in \R^2$, we obtain $|A_F v|^2 = \frac{1}{4} x^2 + \frac{1}{4096} y^2 \le \frac{1}{4} |v|^2$, while the Cauchy--Schwarz inequality gives $(x + 127 y)^2 \le (1 + 127^2)(x^2 + y^2) = 16130 |v|^2$, and hence
\[
  |A_G v|^2 = \frac{(x + 127 y)^2}{65536} + \frac{y^2}{4} \le \frac{16130 + 16384}{65536} |v|^2 = \frac{32514}{65536} |v|^2 < \frac{1}{2} |v|^2.
\]
Thus $\|A_F\|_2 \le 1/2$ and $\|A_G\|_2 < 1/\sqrt{2}$.

To see that the six maps are pairwise distinct, note first that the $(1,2)$-entry of $A_F$ is $0$ whereas that of $A_G$ is $127/256$, so no $F_{a,b}$ equals any $G_d$. Next, $G_0(0,0) = (0,0) \neq (\frac{1}{2}, \frac{1}{2}) = G_1(0,0)$, so $G_0 \neq G_1$. For the $F$-maps, since
\[
  \frac{3}{4} = \frac{1}{2} + \frac{1}{4} < t \le \frac{1}{2} + \frac{1}{4} + \sum_{m=6}^{\infty} 2^{-m} = \frac{25}{32} < 1,
\]
we have $0 < t < 1 < 1 + t$. The four $x$-coordinates $2 F_{a,b}(0,0)_x = a + tb \in \{0, t, 1, 1+t\}$ are therefore pairwise distinct, proving that all six maps are distinct.

For every $(x, y) \in K_0 = [0,2] \times [0,1]$ and $a, b, d \in \{0,1\}$, the bound $0 < t < 1$ yields
\begin{align*}
  F_{a,b}(x, y) &\in \Big[0, \frac{2+1+1}{2}\Big] \times \Big[0, \frac{1}{64}\Big] \subseteq K_0, \\
  G_d(x, y) &\in \Big[0, \frac{2+127+128}{256}\Big] \times [0, 1] = \Big[0, \frac{257}{256}\Big] \times [0,1] \subseteq K_0.
\end{align*}
Setting $K_{m+1} = \bigcup_{i \in \Sigma} \varphi_i(K_m)$ for $m \ge 0$, we see inductively that $K_0 \supseteq K_1 \supseteq \cdots$ is a nested sequence of compact sets converging in the Hausdorff metric to the unique attractor $F$ of $\Phi$~\cite{Hutchinson81}, so $F = \bigcap_{m=0}^{\infty} K_m \subseteq K_0$. Since $G_0(0,0) = (0,0) \in K_0$, we have $(0,0) \in K_m$ for every $m \ge 0$, and hence $(0,0) \in F$.

Finally, observe that $G_d(z, z) = \big(\frac{128 z + 128 d}{256}, \frac{z + d}{2}\big) = \big(\frac{z + d}{2}, \frac{z + d}{2}\big)$ for every $z \in \R$ and $d \in \{0,1\}$. Given $M \ge 0$ and $D \in D_{2^M}$, expand $D = \sum_{s=0}^{M-1} d_s 2^s$ with $d_s \in \{0,1\}$. Define $z^{(0)} = 0$ and $z^{(r+1)} = (z^{(r)} + d_r)/2$ for $0 \le r < M$. Since $(0,0) \in F$ and $G_{d_r}(F) \subseteq F$, induction on $r$ shows $(z^{(r)}, z^{(r)}) \in F$ and $z^{(r)} = 2^{-r} \sum_{s=0}^{r-1} d_s 2^s$ for all $0 \le r \le M$. At $r = M$, we obtain $(2^{-M} D, 2^{-M} D) = (z^{(M)}, z^{(M)}) \in F$.

We now construct a large separated point set in $F$ at the resonance scale $r_n = \frac{1}{4} q_n^{-7}$ by applying $n!$ maps from $\{F_{a,b}\}$ to a diagonal grid of size $q_n^6$. Because $p_n$ is odd, the $q_n^2$ binary digit pairs $(N_a, N_b) \in D_{q_n}^2$ produce distinct residues $N_a q_n + p_n N_b$, preventing horizontal collisions unless the diagonal coordinate shifts enough to separate points vertically.

**Lemma.** 
The attractor $F$ satisfies $\ubdim(F) \ge \frac{8}{7}$.

**Proof.** 
Fix an integer $n \ge 7$, and set $k = n!$, $Q = q_n = 2^k$, and $\delta_n = t - t_n = \sum_{j=n+1}^{\infty} 2^{-j!} > 0$. Since $n \ge 7$, we have $(n+1)! = (n+1)k \ge 8k$ and $k \ge 7! > 3$, which yields
\[
  0 < \delta_n \le \sum_{m=(n+1)!}^{\infty} 2^{-m} = 2 \cdot 2^{-(n+1)!} \le 2^{-(8k - 1)} < 2^{-(7k + 2)} = \frac{1}{4 Q^7}.
\]
In $p_n = \sum_{j=1}^{n} 2^{n! - j!}$, every summand with $1 \le j \le n - 1$ is even because $n! - j! \ge 1$, while the $j = n$ summand equals $1$. Thus $p_n$ is odd and $\gcd(p_n, Q) = 1$. It follows that the map $(N_a, N_b) \mapsto m(N_a, N_b) = N_a Q + p_n N_b$ is injective on $D_Q \times D_Q$: if $N_a Q + p_n N_b = N_a' Q + p_n N_b'$, then $Q$ divides $p_n(N_b - N_b')$, hence $Q$ divides $N_b - N_b'$; since $|N_b - N_b'| < Q$, we obtain $N_b = N_b'$ and then $N_a = N_a'$.

For each triple $(N_a, N_b, D) \in D_Q \times D_Q \times D_{Q^6}$, let $z_D = D / Q^6$, so that $(z_D, z_D) \in F$ by Lemma~(lem:admissible) with $M = 6k$. Expand $N_a = \sum_{j=0}^{k-1} a_j 2^j$ and $N_b = \sum_{j=0}^{k-1} b_j 2^j$ with $a_j, b_j \in \{0,1\}$. Set $(x^{(0)}, y^{(0)}) = (z_D, z_D) \in F$ and $(x^{(r+1)}, y^{(r+1)}) = F_{a_r, b_r}(x^{(r)}, y^{(r)}) \in F$ for $0 \le r < k$. Induction on $r$ gives
\[
  x^{(r)} = 2^{-r} z_D + 2^{-r} \sum_{j=0}^{r-1} (a_j + t b_j) 2^j, \qquad
  y^{(r)} = 2^{-6r} z_D.
\]
At $r = k$, writing $t = p_n / Q + \delta_n$ and $m = m(N_a, N_b) = N_a Q + p_n N_b$, we obtain a family of $Q^8$ points $P(N_a, N_b, D) = (x^{(k)}, y^{(k)}) \in F$ given explicitly by
\[
  P(N_a, N_b, D) = \left(\frac{m Q^5 + D}{Q^7} + \frac{\delta_n N_b}{Q}, \; \frac{D}{Q^{12}}\right).
\]

Let $(N_a, N_b, D)$ and $(N_a', N_b', D')$ be two distinct triples in $D_Q \times D_Q \times D_{Q^6}$, and write $m = m(N_a, N_b)$, $m' = m(N_a', N_b')$, $P = P(N_a, N_b, D)$, and $P' = P(N_a', N_b', D')$. Injectivity of $m$ implies $(m, D) \neq (m', D')$. If $m Q^5 + D \neq m' Q^5 + D'$, then these two integers differ by at least $1$; since $|N_b - N_b'| < Q$ and $0 < \delta_n < \frac{1}{4} Q^{-7}$, we have $|\delta_n (N_b - N_b') / Q| < \frac{1}{4} Q^{-7}$ and therefore
\[
  |P_x - P_x'| \ge \frac{1}{Q^7} - \frac{1}{4 Q^7} = \frac{3}{4} Q^{-7}.
\]
Otherwise, $m Q^5 + D = m' Q^5 + D'$, so $D - D' = -(m - m') Q^5$. Because $(m, D) \neq (m', D')$, we must have $m \neq m'$, hence $|m - m'| \ge 1$ and $|D - D'| \ge Q^5$. This yields
\[
  |P_y - P_y'| = \frac{|D - D'|}{Q^{12}} \ge \frac{Q^5}{Q^{12}} = Q^{-7}.
\]
In either event, $|P - P'| \ge \max(|P_x - P_x'|, |P_y - P_y'|) \ge \frac{3}{4} Q^{-7}$.

Set $r_n = \frac{1}{4} Q^{-7} = 2^{-(7k + 2)} > 0$. By the triangle inequality, any open Euclidean ball $B(z, r_n)$ has diameter at most $2 r_n = \frac{1}{2} Q^{-7} < \frac{3}{4} Q^{-7}$, so it contains at most one of the $Q^8$ pairwise distinct points $P(N_a, N_b, D) \in F$. By the pigeonhole principle, $N_{r_n}(F) \ge Q^8 = 2^{8k}$. Since $r_n \searrow 0$ as $n \to \infty$, we conclude that
\[
  \ubdim(F) \ge \limsup_{n \to \infty} \frac{\log N_{r_n}(F)}{-\log r_n} \ge \limsup_{n \to \infty} \frac{8(n!) \log 2}{(7(n!) + 2) \log 2} = \frac{8}{7}. \qedhere
\]

## Off-resonance rational collapse

To bound the lower box dimension from above, we pass to scales $\rho_n = 2^{-\frac{1}{2}(n+1)!}$ that sit deep inside the Liouville gap between $q_n^{-1} = 2^{-n!}$ and $t - t_n \approx 2^{-(n+1)!}$. We first package the linear geometry of word products and define a finite stopping cutset whose cylinders all have vertical height comparable to $2^{-N}$.

Assign each word $\omega = (i_1, \dots, i_L) \in \Sigma^L$ its *type word* $\mathrm{tp}(\omega) = (\sigma_1, \dots, \sigma_L) \in \{F, G\}^L$, where $\sigma_j = F$ if $i_j \in \{F_{a,b}\}$ and $\sigma_j = G$ if $i_j \in \{G_d\}$. For $\sigma = (\sigma_1, \dots, \sigma_L) \in \{F, G\}^L$ and $0 \le r \le L$, let $k_r(\sigma)$ and $m_r(\sigma)$ denote the numbers of letters $F$ and $G$, respectively, among $(\sigma_1, \dots, \sigma_r)$, and abbreviate $k(\sigma) = k_L(\sigma)$ and $m(\sigma) = m_L(\sigma)$. Define the *vertical weight* $W(\sigma) = 6 k(\sigma) + m(\sigma)$ and the *peak exponent*
\[
  E(\sigma) = \min_{0 \le r \le L} f_\sigma(r),
\]
where
\[
  f_\sigma(r) = k_r(\sigma) + 8 m_r(\sigma) + 6\bigl(k(\sigma) - k_r(\sigma)\bigr) + \bigl(m(\sigma) - m_r(\sigma)\bigr) = W(\sigma) - 5 k_r(\sigma) + 7 m_r(\sigma).
\]
Notice that $E(\sigma) \le f_\sigma(0) = W(\sigma)$, and that the matrix product $A_\sigma = A_{\sigma_1} \cdots A_{\sigma_L}$ depends only on the type word $\sigma$. We also write $\sigma_{< j} = (\sigma_1, \dots, \sigma_{j-1})$ and $\sigma_{> j} = (\sigma_{j+1}, \dots, \sigma_L)$.

**Lemma.** 
For every type word $\sigma \in \{F, G\}^L$, the matrix image of $K_0 = [0,2] \times [0,1]$ satisfies
\[
  A_\sigma(K_0) \subseteq \bigl[0, \, (L + 2) 2^{-E(\sigma)}\bigr] \times \bigl[0, \, 2^{-W(\sigma)}\bigr].
\]
Define $V_1 = \{F, G\}$ and inductively set
\[
  V_{N+1} = \{\sigma \in V_N : W(\sigma) > N\} \cup \{\sigma F, \, \sigma G : \sigma \in V_N, \, W(\sigma) = N\} \qquad (N \ge 1).
\]
Then for every $N \ge 1$, the set $V_N$ is finite and nonempty, every $\sigma \in V_N$ satisfies $1 \le |\sigma| \le N$ and $N \le W(\sigma) \le N + 5$, and
\[
  F = \bigcup_{\sigma \in V_N} \bigcup_{\substack{\omega \in \Sigma^{|\sigma|} \\ \mathrm{tp}(\omega) = \sigma}} \varphi_\omega(F).
\]

**Proof.** 
Write $A_\sigma = \begin{pmatrix} a_\sigma & c_\sigma \\ 0 & b_\sigma \end{pmatrix}$. By induction on $L$ for products of upper-triangular matrices with nonnegative entries, we obtain
\[
  a_\sigma = 2^{-(k(\sigma) + 8 m(\sigma))} = 2^{-f_\sigma(L)} \le 2^{-E(\sigma)}, \qquad
  b_\sigma = 2^{-(6 k(\sigma) + m(\sigma))} = 2^{-W(\sigma)},
\]
and $c_\sigma = \sum_{j=1}^L a_{\sigma_{< j}} c_{\sigma_j} b_{\sigma_{> j}}$, where $c_F = 0$ and $c_G = 2^{-1} - 2^{-8} \in (0, 2^{-1})$. Whenever $\sigma_j = G$, we have $k_j(\sigma) = k_{j-1}(\sigma)$ and $m_j(\sigma) = m_{j-1}(\sigma) + 1$, so the $j$-th summand satisfies
\begin{align*}
  0 \le a_{\sigma_{< j}} c_{\sigma_j} b_{\sigma_{> j}}
  &< 2^{-(k_{j-1}(\sigma) + 8 m_{j-1}(\sigma))} \cdot 2^{-1} \cdot 2^{-(6(k(\sigma) - k_j(\sigma)) + (m(\sigma) - m_j(\sigma)))} \\
  &= 2^{-f_\sigma(j - 1)} \le 2^{-E(\sigma)}.
\end{align*}
Summing over the $m(\sigma) \le L$ positions with $\sigma_j = G$ gives $0 \le c_\sigma \le L \cdot 2^{-E(\sigma)}$. Since $a_\sigma, b_\sigma, c_\sigma \ge 0$, every $(x, y) \in [0,2] \times [0,1]$ maps to
\[
  (a_\sigma x + c_\sigma y, \, b_\sigma y) \in [0, 2 a_\sigma + c_\sigma] \times [0, b_\sigma] \subseteq \bigl[0, (L + 2) 2^{-E(\sigma)}\bigr] \times \bigl[0, 2^{-W(\sigma)}\bigr].
\]

We verify the properties of $V_N$ by induction on $N \ge 1$. For $N = 1$, $V_1 = \{F, G\}$ has $|\sigma| = 1$, $W(G) = 1$, and $W(F) = 6 \in [1, 6]$, and the union over $V_1$ is $\bigcup_{i \in \Sigma} \varphi_i(F) = F$. Assuming the claim holds for $N$, every $\tau \in V_{N+1}$ is either some $\sigma \in V_N$ with $N + 1 \le W(\sigma) \le N + 5$ (for which $|\sigma| \le N < N + 1$) or an extension $\sigma X$ ($X \in \{F, G\}$) of some $\sigma \in V_N$ with $W(\sigma) = N$ (for which $|\sigma X| = |\sigma| + 1 \le N + 1$ and $W(\sigma X) \in \{N + 1, N + 6\}$). Thus $V_{N+1}$ is finite and nonempty with all bounds preserved. Finally, for every word $\omega$ of type $\sigma$ with $W(\sigma) = N$, applying $F = \bigcup_{i \in \Sigma} \varphi_i(F)$ gives $\varphi_\omega(F) = \bigcup_{i \in \Sigma} \varphi_{\omega i}(F)$, splitting into words of types $\sigma F$ and $\sigma G$; hence the union decomposition of $F$ transfers from $V_N$ to $V_{N+1}$.

We now bound $N_{\rho_n}(F)$ at scale $\rho_n = 2^{-\frac{1}{2}(n+1)!}$. The core mechanism is a two-bound trade-off on each type word $\sigma \in V_{N_n}$: when we split $\sigma$ at an index $r^*$ minimizing $f_\sigma$, replacing $t$ by $t_n = p_n / q_n$ collapses the prefix $F$-translations onto a rational grid of size $2 q_n 2^{k_1 + 8 m_1}$, while the raw word count gives a complementary bound whose dependence on $m_1$ has the opposite sign. Taking the unweighted geometric mean of the two bounds and pairing it with two elementary binomial estimates cancels both $m_1$ and $k_2$ identically.

**Lemma.** 
The attractor $F$ satisfies $\lbdim(F) \le \frac{9}{8}$.

**Proof.** 
For each integer $n \ge 2$, $(n + 1)!$ is even, so $N_n = \frac{1}{2}(n + 1)! \in \N$ satisfies $N_n \ge 3$. Put $\rho_n = 2^{-N_n}$. Since $2^{N_n} \ge 8 > 2$, the tail of $t$ satisfies
\[
  0 < t - t_n = \sum_{j=n+1}^{\infty} 2^{-j!} \le 2 \cdot 2^{-(n+1)!} = 2 \cdot 2^{-2 N_n} < 2^{-N_n} = \rho_n.
\]

Fix a type word $\sigma = (\sigma_1, \dots, \sigma_L) \in V_{N_n}$, so $1 \le L \le N_n$, $N_n \le W(\sigma) \le N_n + 5$, and $E(\sigma) \le W(\sigma)$ by Lemma~(lem:cutset). For each word $\omega = (i_1, \dots, i_L) \in \Sigma^L$ with $\mathrm{tp}(\omega) = \sigma$, define its rationalized translation vector $v_\omega \in \R^2$ by replacing $t$ with $t_n = p_n / q_n$:
\[
  v_\omega = \sum_{j=1}^{L} A_{\sigma_{< j}} \tau_{i_j}^{(n)}, \qquad
  \tau_{G_d}^{(n)} = \tau_{G_d} = \begin{pmatrix} 2^{-1} d \\ 2^{-1} d \end{pmatrix}, \quad
  \tau_{F_{a,b}}^{(n)} = \begin{pmatrix} 2^{-1}(a + t_n b) \\ 0 \end{pmatrix}.
\]
Because $e_1 = (1, 0)^\top$ is a common eigenvector of $A_F$ and $A_G$ with eigenvalues $2^{-1}$ and $2^{-8}$, we have $A_{\sigma_{< j}} e_1 = 2^{-(k_{j-1}(\sigma) + 8 m_{j-1}(\sigma))} e_1$ for every $1 \le j \le L$. Since $k_{j-1}(\sigma) + 8 m_{j-1}(\sigma) \ge k_{j-1}(\sigma) + m_{j-1}(\sigma) = j - 1$ and each $b_j \in \{0, 1\}$, comparing $\varphi_\omega(0,0) = \sum_{j=1}^{L} A_{\sigma_{< j}} \tau_{i_j}$ with $v_\omega$ yields $\varphi_\omega(0,0) - v_\omega = (\Delta_\omega, 0)^\top$, where
\[
  0 \le \Delta_\omega = (t - t_n) \sum_{\substack{1 \le j \le L \\ \sigma_j = F}} 2^{-(k_{j-1}(\sigma) + 8 m_{j-1}(\sigma) + 1)} b_j \le (t - t_n) \sum_{j=1}^{L} 2^{-j} < t - t_n < \rho_n.
\]
Combining $\varphi_\omega(z) = v_\omega + (\Delta_\omega, 0)^\top + A_\sigma z$ with $F \subseteq K_0$ (Lemma~(lem:admissible)) and Lemma~(lem:cutset) places $\varphi_\omega(F)$ inside the rectangle
\[
  v_\omega + \bigl[0, \, (L + 2) 2^{-E(\sigma)} + \rho_n\bigr] \times \bigl[0, \, 2^{-W(\sigma)}\bigr].
\]
Write $W = W(\sigma)$ and $E = E(\sigma)$. Since $L \le N_n \le W$ and $W - E \ge 0$, we have $2^{-W} \le 2^{-N_n} = \rho_n$, $2^{-E} = 2^{N_n - E} \rho_n \le 2^{W - E} \rho_n$, and $1 \le 2^{W - E}$, so
\[
  (L + 2) 2^{-E} + \rho_n \le (N_n + 2) 2^{W - E} \rho_n + 2^{W - E} \rho_n = M_\sigma \rho_n, \qquad M_\sigma = (N_n + 3) 2^{W - E} \in \Z_{\ge 1}.
\]
Thus $\varphi_\omega(F)$ is covered by the $M_\sigma$ closed squares $v_\omega + [(s - 1)\rho_n, s\rho_n] \times [0, \rho_n]$ ($1 \le s \le M_\sigma$) of side $\rho_n$. Every point of a closed square of side $\rho_n$ lies at Euclidean distance at most $\frac{\sqrt{2}}{2}\rho_n < \rho_n$ from its center, hence inside the open ball of radius $\rho_n$ around that center. Letting $D(\sigma) = \#\{v_\omega : \omega \in \Sigma^L, \, \mathrm{tp}(\omega) = \sigma\}$, we conclude that $\bigcup_{\mathrm{tp}(\omega) = \sigma} \varphi_\omega(F)$ is covered by $(N_n + 3) D(\sigma) 2^{W(\sigma) - E(\sigma)}$ open balls of radius $\rho_n$.

Next we estimate $D(\sigma) 2^{W - E}$ in two ways. Fix an index $r^* \in \{0, \dots, L\}$ attaining $f_\sigma(r^*) = E(\sigma)$, and set
\[
  k_1 = k_{r^*}(\sigma), \qquad m_1 = m_{r^*}(\sigma), \qquad k_2 = k(\sigma) - k_1, \qquad m_2 = m(\sigma) - m_1,
\]
so that $W = 6(k_1 + k_2) + (m_1 + m_2)$, $E = k_1 + 8 m_1 + 6 k_2 + m_2$, and $W - E = 5 k_1 - 7 m_1 \ge 0$. Partition $\{1, \dots, L\}$ into $J_G = \{j : \sigma_j = G\}$ (of size $m_1 + m_2$), $J_{F,2} = \{j > r^* : \sigma_j = F\}$ (of size $k_2$), and $J_{F,1} = \{j \le r^* : \sigma_j = F\}$ (of size $k_1$). Using $A_{\sigma_{< j}} e_1 = 2^{-(k_{j-1}(\sigma) + 8 m_{j-1}(\sigma))} e_1$ on $J_{F,1}$, we split
\[
  v_\omega = \sum_{j \in J_G} A_{\sigma_{< j}} \tau_{i_j}^{(n)} + \sum_{j \in J_{F,2}} A_{\sigma_{< j}} \tau_{i_j}^{(n)} + \begin{pmatrix} S_F(\omega) \\ 0 \end{pmatrix}, \qquad
  S_F(\omega) = \sum_{j \in J_{F,1}} 2^{-e_j}(a_j + t_n b_j),
\]
where $e_j = k_{j-1}(\sigma) + 8 m_{j-1}(\sigma) + 1$. As $j$ increases through $J_{F,1}$, the quantity $k_{j-1}(\sigma) + 1$ runs through $1, 2, \dots, k_1$ while $m_{j-1}(\sigma)$ is nondecreasing and at most $m_1$, so the integers $e_j$ are strictly increasing and satisfy $1 \le e_j \le k_1 + 8 m_1$. Since $0 \le a_j + t_n b_j \le 1 + t_n < 2$, we have $0 \le S_F(\omega) < 2 \sum_{j \in J_{F,1}} 2^{-e_j} \le 2 \sum_{e=1}^{\infty} 2^{-e} = 2$ (and $S_F(\omega) = 0 < 2$ when $J_{F,1} = \emptyset$). At the same time,
\[
  q_n 2^{k_1 + 8 m_1} S_F(\omega) = \sum_{j \in J_{F,1}} 2^{(k_1 + 8 m_1) - e_j} (q_n a_j + p_n b_j) \in \Z_{\ge 0}.
\]
Hence $q_n 2^{k_1 + 8 m_1} S_F(\omega) \in \{0, 1, \dots, 2 q_n 2^{k_1 + 8 m_1} - 1\}$, allowing at most $2 q_n 2^{k_1 + 8 m_1}$ distinct values for $S_F(\omega)$. Multiplying by the $2^{m_1 + m_2}$ choices on $J_G$ and $4^{k_2} = 2^{2 k_2}$ choices on $J_{F,2}$ gives
\[
  D(\sigma) \le 2 q_n \, 2^{k_1 + 8 m_1 + 2 k_2 + m_1 + m_2} = 2 q_n \, 2^{E + m_1 - 4 k_2},
\]
and therefore our first bound is $D(\sigma) 2^{W - E} \le 2 q_n \, 2^{W + m_1 - 4 k_2}$. For our second bound, we simply count all words $\omega$ of type $\sigma$: there are $4^{k_1 + k_2} 2^{m_1 + m_2} = 2^{2 k_1 + 2 k_2 + m_1 + m_2} = 2^{W - 4 k_1 - 4 k_2}$ such words, and multiplying by $2^{W - E} = 2^{5 k_1 - 7 m_1}$ yields $D(\sigma) 2^{W - E} \le 2^{W + k_1 - 7 m_1 - 4 k_2}$. Taking the geometric mean of these two bounds (and using $\sqrt{2 q_n} \le 2 q_n$) gives
\[
  D(\sigma) 2^{W - E} \le \sqrt{2 q_n \, 2^{W + m_1 - 4 k_2} \cdot 2^{W + k_1 - 7 m_1 - 4 k_2}} \le 2 q_n \, 2^{W + \frac{1}{2} k_1 - 3 m_1 - 4 k_2}.
\]

Finally, we sum over all $\sigma \in V_{N_n}$ by grouping them according to their split quadruple $\Psi(\sigma) = (k_1, m_1, k_2, m_2) \in \{0, 1, \dots, N_n\}^4$. There are at most $(N_n + 1)^4$ quadruples, since $k_1 + m_1 + k_2 + m_2 = |\sigma| \le N_n$. Any $\sigma$ with $\Psi(\sigma) = (k_1, m_1, k_2, m_2)$ is uniquely determined by its prefix of length $k_1 + m_1$ (containing $k_1$ letters $F$) and its suffix of length $k_2 + m_2$ (containing $k_2$ letters $F$), so at most $\binom{k_1 + m_1}{k_1} \binom{k_2 + m_2}{k_2}$ words in $V_{N_n}$ share that quadruple. By the single-term binomial bounds $\binom{k_1 + m_1}{k_1}(\frac{7}{8})^{k_1}(\frac{1}{8})^{m_1} \le (\frac{7}{8} + \frac{1}{8})^{k_1 + m_1} = 1$ and $\binom{k_2 + m_2}{k_2}(\frac{1}{16})^{k_2}(\frac{15}{16})^{m_2} \le (\frac{1}{16} + \frac{15}{16})^{k_2 + m_2} = 1$, we have
\[
  \binom{k_1 + m_1}{k_1} \binom{k_2 + m_2}{k_2} \le \left(\frac{8}{7}\right)^{k_1} 2^{3 m_1} \cdot 2^{4 k_2} \left(\frac{16}{15}\right)^{m_2}.
\]
Multiplying by our geometric-mean bound cancels both $2^{3 m_1} 2^{-3 m_1} = 1$ and $2^{4 k_2} 2^{-4 k_2} = 1$ identically:
\[
  \sum_{\substack{\sigma \in V_{N_n} \\ \Psi(\sigma) = (k_1, m_1, k_2, m_2)}} D(\sigma) 2^{W(\sigma) - E(\sigma)} \le 2 q_n \, 2^{W} \left(\frac{8}{7} \, 2^{1/2}\right)^{k_1} \left(\frac{16}{15}\right)^{m_2}.
\]
Observe that $8^4 = 4096 < 4802 = 2 \cdot 7^4$, so $\frac{8}{7} < 2^{1/4}$ and $\frac{8}{7} \, 2^{1/2} < 2^{3/4} = 2^{\frac{1}{8} \cdot 6}$. Meanwhile, Bernoulli's inequality gives $(\frac{15}{16})^8 = (1 - \frac{1}{16})^8 \ge 1 - \frac{8}{16} = \frac{1}{2}$, so $\frac{16}{15} \le 2^{1/8}$. Since $6 k_1 + m_2 \le 6(k_1 + k_2) + (m_1 + m_2) = W \le N_n + 5$, we obtain
\[
  2^W \left(\frac{8}{7} \, 2^{1/2}\right)^{k_1} \left(\frac{16}{15}\right)^{m_2} \le 2^{W + \frac{1}{8}(6 k_1 + m_2)} \le 2^{\frac{9}{8} W} \le 2^{\frac{9}{8}(N_n + 5)}.
\]
Summing over all at most $(N_n + 1)^4$ quadruples and combining Lemma~(lem:cutset) with our per-type covering bound gives
\[
  N_{\rho_n}(F) \le (N_n + 3)(N_n + 1)^4 \cdot 2 q_n \cdot 2^{\frac{9}{8}(N_n + 5)}.
\]
Because $\frac{\log_2 q_n}{N_n} = \frac{n!}{\frac{1}{2}(n + 1)!} = \frac{2}{n + 1} \to 0$ and $\rho_n = 2^{-N_n} \searrow 0$ as $n \to \infty$, we deduce
\[
  \lbdim(F) \le \liminf_{n \to \infty} \frac{\log N_{\rho_n}(F)}{-\log \rho_n} = \liminf_{n \to \infty} \frac{\log_2 N_{\rho_n}(F)}{N_n} \le \frac{9}{8}. \qedhere
\]

**Proof (Proof of Theorem~(thm:main)).** 
Combine Lemma~(lem:admissible), Lemma~(lem:upper), and Lemma~(lem:lower) to get $\lbdim(F) \le \frac{9}{8} < \frac{8}{7} \le \ubdim(F)$.

## Strongly separated lift in $\R^3$ and structural remarks

We now lift the six planar maps of Theorem~(thm:main) into $\R^3$ using a rapidly contracting third coordinate with disjoint target intervals, following the lifting device of~\cite[Corollary~1.3]{Banaji26}.

**Proof (Proof of Corollary~(cor:ssc)).** 
Set $\lambda = 2^{-300}$. Each map $\widetilde{\phi}_i(x, y, z) = (\phi_i(x, y), \lambda z + \frac{i}{8})$ ($0 \le i \le 5$) has invertible linear part $\operatorname{diag}(A_i, \lambda) \in \GL_3(\R)$ with Euclidean operator norm $\max(\|A_i\|_2, \lambda) \le 1/\sqrt{2} < 1$, and maps $[0,2] \times [0,1] \times [0,1]$ into $[0,2] \times [0,1] \times [\frac{i}{8}, \frac{i}{8} + 2^{-300}]$. Since $2^{-300} < \frac{1}{8}$, the six intervals $[\frac{i}{8}, \frac{i}{8} + 2^{-300}] \subset [0, 1]$ ($0 \le i \le 5$) are pairwise disjoint, so the maps $\widetilde{\phi}_i$ are pairwise distinct and $\widetilde{\phi}_i(\widetilde{F}) \cap \widetilde{\phi}_j(\widetilde{F}) = \emptyset$ for all $i \neq j$. Thus $\widetilde{\Phi}$ satisfies the strong separation condition.

Let $\pi_{xy} \colon \R^3 \to \R^2$ be the $1$-Lipschitz orthogonal projection $(x, y, z) \mapsto (x, y)$. Because $\pi_{xy} \circ \widetilde{\phi}_i = \phi_i \circ \pi_{xy}$, the nonempty compact set $\pi_{xy}(\widetilde{F})$ satisfies $\pi_{xy}(\widetilde{F}) = \bigcup_{i=0}^5 \phi_i(\pi_{xy}(\widetilde{F}))$, so $\pi_{xy}(\widetilde{F}) = F$ by Hutchinson's uniqueness theorem~\cite{Hutchinson81}. Any cover of $\widetilde{F}$ by open $3$-dimensional balls of radius $r$ projects under $\pi_{xy}$ to a cover of $F$ by open $2$-dimensional balls of radius $r$, so $N_r(\widetilde{F}) \ge N_r(F)$ and hence $\ubdim(\widetilde{F}) \ge \ubdim(F) \ge \frac{8}{7}$.

Conversely, let $C \subset [0, 1]$ be the attractor of $\{z \mapsto \lambda z + \frac{i}{8}\}_{i=0}^5$. Since $F \times C$ is compact and invariant under every $\widetilde{\phi}_i$, we have $\widetilde{F} \subseteq F \times C$. For any $r \in (0, 1)$, let $m \ge 1$ be the unique integer with $\lambda^m < r \le \lambda^{m-1}$. Iterating $[0, 1]$ $m$ times covers $C$ by $6^m$ closed intervals of length $\lambda^m < r$; every point in a closed interval of length $\lambda^m$ lies within $\frac{1}{2}\lambda^m < r$ of its midpoint, so each interval sits inside an open $1$-dimensional ball of radius $r$. Thus
\[
  N_r(C) \le 6^m < 8^m = 8 \cdot 2^{3(m-1)} = 8 \cdot (\lambda^{m-1})^{-3/300} \le 8 r^{-1/100}.
\]
Because the Cartesian product of an open $2$-dimensional ball of radius $r/2$ and an open $1$-dimensional interval of radius $r/2$ lies inside an open $3$-dimensional ball of radius $\sqrt{(r/2)^2 + (r/2)^2} = \frac{\sqrt{2}}{2} r < r$, we have $N_r(\widetilde{F}) \le N_{r/2}(F) \cdot N_{r/2}(C)$. Evaluating at $r = 2 \rho_n = 2^{-(N_n - 1)} \in (0, 1)$ ($n \ge 2$) via Lemma~(lem:lower) gives
\[
  \lbdim(\widetilde{F}) \le \liminf_{n \to \infty} \frac{\log N_{\rho_n}(F) + \log N_{\rho_n}(C)}{-\log(2 \rho_n)} \le \frac{9}{8} + \frac{1}{100} = \frac{227}{200} < \frac{8}{7} \le \ubdim(\widetilde{F}). \qedhere
\]

**Remark (Five-map refinement and structural floor).** 
Deleting $F_{1,1}$ and tightening $(A_G)_{1,1}$ to $2^{-13}$ (with $(A_G)_{1,2} = 2^{-1} - 2^{-13}$) reduces the planar counterexample to five maps $\{F_{0,0}, F_{1,0}, F_{0,1}, G_0, G_1\}$. At resonance $k = n!$ ($n \ge 7$, so $7 \mid k$), the $3^k$ digit sequences in $\{(0,0), (1,0), (0,1)\}^k$ still yield distinct pairs $(N_a, N_b) \in D_Q^2$, producing $3^k Q^6 > 2^{\frac{53}{7} k}$ separated points (using $3^7 = 2187 > 2048 = 2^{11}$) and $\ubdim \ge \frac{53}{49}$. Off resonance, the same two-bound argument with H\"older weights $(\frac{9}{13}, \frac{4}{13})$ and binomial weights $p_1 = \frac{7}{8}$, $p_2 = \frac{3}{64}$ cancels $m_1$ and $k_2$ identically and yields $\lbdim \le \frac{14}{13} < \frac{53}{49}$ via $8^{13} \cdot 3^4 < 7^{13} \cdot 2^{10}$ and $64^{13} < 2 \cdot 61^{13}$.

Within any rational resonance-and-diagonal architecture, five maps is the structural floor: beating the off-resonance prefix grid size $O(q_n q_F^k)$ at denominator $q_F \ge 2$ forces at least $M_F \ge q_F + 1 \ge 3$ resonance maps, while lifting the one-dimensional horizontal resonance into the plane requires a diagonal sub-attractor of positive upper box dimension, forcing at least $M_G \ge 2$ shearing maps. We present the six-map system in Theorem~(thm:main) because keeping $F_{1,1}$ aligns $4^{k_2} = 2^{2 k_2}$ with $p_2 = \frac{1}{16}$, collapsing Lemma~(lem:lower) to an unweighted square root and four-digit arithmetic.

**Remark (Role of mixed diagonal dominance).** 
In $\R^3$, the common diagonal matrix used in~\cite{Banaji26}, namely $\operatorname{diag}(2^{-5}, 2^{-5}, 2^{-10})$, already provides a two-dimensional slow eigenspace. In $\R^2$, by contrast, any non-conformal diagonal matrix in $\GL_2(\R)$ has only a one-dimensional slow eigenspace. Pairing two upper-triangular matrices with opposite diagonal dominance along a common invariant line is the minimal planar mechanism that creates a one-way phase ordering and breaks quasi-self-similar submultiplicativity across scales.

## Verification and Acknowledgments

The language model Gemini 4 Neon did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the main result is archived at <https://doi.org/10.5281/zenodo.25038194>. The formalization is independently verified and registered in the Palomar Registry (`PALOMAR-2026-12-18-000116`, <https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000116&version=1>).

## References

- **[BBFLX]** S.~Baker, A.~Banaji, D.-J.~Feng, C.-K.~Lai, and Y.~Xiong,
*Distinct dimensions for attractors of bi-Lipschitz iterated function systems*,
Anal.\ PDE (to appear), arXiv:2509.22084, 2025.

- **[Banaji26]** A.~Banaji,
*Self-affine sets with distinct lower and upper box dimensions*,
preprint, arXiv:2612.11237, 2026.

- **[BanRu24]** A.~Banaji and A.~Rutar,
*Lower box dimension of infinitely generated self-conformal sets*,
preprint, arXiv:2406.12821, 2024.

- **[BKK26]** B.~B\'ar\'any, A.~K\"aenm\"aki, and I.~Kolossv\'ary,
*Projections of self-affine sets onto lines*,
preprint, arXiv:2607.14740, 2026.

- **[Bedford84]** T.~Bedford,
*Crinkly curves, Markov partitions and box dimensions in self-similar sets*,
PhD thesis, University of Warwick, 1984.

- **[Falconer88]** K.~J.~Falconer,
*The Hausdorff dimension of self-affine fractals*,
Math.\ Proc.\ Cambridge Philos.\ Soc.\ **103** (1988), 339--350.

- **[Falconer89]** K.~J.~Falconer,
*Dimensions and measures of quasi self-similar sets*,
Proc.\ Amer.\ Math.\ Soc.\ **106** (1989), 543--554.

- **[FalconerMiao07]** K.~J.~Falconer and J.~Miao,
*Dimensions of self-affine fractals and multifractals generated by upper-triangular matrices*,
Fractals **15** (2007), 289--299, doi:10.1142/S0218348X07003587.

- **[Hutchinson81]** J.~E.~Hutchinson,
*Fractals and self-similarity*,
Indiana Univ.\ Math.\ J.\ **30** (1981), 713--747.

- **[Jurga23]** N.~Jurga,
*Nonexistence of the box dimension for dynamically invariant sets*,
Anal.\ PDE **16** (2023), 2385--2399.

- **[KolossvarySimon19]** I.~Kolossv\'ary and K.~Simon,
*Triangular Gatzouras--Lalley-type planar carpets with overlaps*,
Nonlinearity **32** (2019), 3294--3341, arXiv:1807.09717.

- **[McMullen84]** C.~McMullen,
*The Hausdorff dimension of general Sierpi\'nski carpets*,
Nagoya Math.\ J.\ **96** (1984), 1--9.

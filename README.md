# Erdős Problem 111, uniform variant: an elementary, Lean-verified proof that one graph of chromatic number ℵ₁ has h_G(n) ≤ n·log₂ n

**Signed:** Víctor Uceda Uceda (victoruceda2@gmail.com).
**AI disclosure:** the mathematics, the literature search, the Lean code and this text were produced by
Claude (Anthropic) working for the author, who has not verified the mathematics by hand. See "Who did
what" at the end.
**Status:** the Lean 4 file in `lean/` proves the literal Formal Conjectures statement
`Erdos111.erdos_111.variants.one_add_eps` (kernel-checked, axioms `propext`, `Classical.choice`,
`Quot.sound` only). The written proof was refereed adversarially by a separate AI run. Not peer reviewed
by humans.
**Priority:** none claimed for the theorem itself. The bound follows from a 2020 paper of Lambie-Hanson
by a short remark that was already published on GitHub on 27 November 2026 (see §2). What is new here is
an elementary construction and the formal proof.

*Resumen en español.* Para un grafo G, h_G(n) es el menor número tal que todo subgrafo de G con n vértices
se vuelve bipartito borrando a lo sumo h_G(n) aristas. Se construye **un solo** grafo G de número cromático
ℵ₁ con h_G(n) ≤ n·⌊log₂ n⌋ para todo n; en particular h_G(n) = O(n^(1+ε)) para todo ε > 0 a la vez, que es la
variante `erdos_111.variants.one_add_eps` de Formal Conjectures (marcada como abierta el 17-dic-2026).
**El teorema no es nuevo**: se deduce de un artículo de Lambie-Hanson (2020) con una observación breve que
el repositorio `1337isnot1337/solved-conjectures` ya publicó el 27-nov-2026. Lo que se aporta aquí es
(1) una construcción elemental, que solo usa ordinales numerables y un principio de casillas, sin *club
guessing* ni ω₂, y (2) la formalización completa en Lean 4 del enunciado literal.

## 1. Result

For a graph G let h_G(n) be the least number such that every subgraph of G on n vertices can be made
bipartite by deleting at most h_G(n) edges (Erdős–Hajnal–Szemerédi [EHS82]; this is
`SimpleGraph.maxSubgraphEdgeDistToBipartite` in Formal Conjectures).

**Theorem 1.** There is a graph G with χ(G) = ℵ₁ such that every subgraph of G on n ≥ 1 vertices can be
made bipartite by deleting at most n·⌊log₂ n⌋ edges. In particular, for this single graph,
h_G(n) = O(n^(1+ε)) for every ε > 0.

This is the statement `Erdos111.erdos_111.variants.one_add_eps` of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/111.lean`, tagged `research open` when it was added on 17 December 2026):

```lean
theorem erdos_111.variants.one_add_eps :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ ε : ℝ, 0 < ε →
        (fun n : ℕ => (G.maxSubgraphEdgeDistToBipartite n : ℝ)) =O[atTop]
          (fun n : ℕ => (n : ℝ) ^ (1 + ε))
```

**Theorem 2.** For every function ω : ℕ → ℕ with ω(n) → ∞ there is a graph G with χ(G) = ℵ₁ and
h_G(n) ≤ n·ω(n) for every n.

Plasma AI proved in October 2026 [Pl26] (Lean-verified; I have not checked it) that h_G(n)/n → ∞ for
every graph that is not countably colourable. So the upper bound of Theorem 2 cannot be improved to a
linear one: among graphs of chromatic number ℵ₁, h_G(n)/n always tends to infinity and it can do so
arbitrarily slowly.

Both theorems are proved in ZFC. Theorem 1 is the one formalized in Lean; Theorem 2 is proved in
writing only.

## 2. Prior work, and what is and is not claimed

* [EHS82] constructed G with χ(G) = ℵ₁ and h_G(n) ≪ n^(3/2). Erdős [Er81] recorded the conjecture that
  for every ε > 0 there is such a G with h_G(n) ≪ n^(1+ε). That version, in which **G may depend on
  ε**, was formalized in Lean in November 2026 by T. Clary [Cl26], with subgraphs of the shift graphs
  Sh_k and the bound (2k−1)·n^(1+1/k), and independently by C. J. Clingerman [Cg26], with the bound
  n·⌈n^(1/k)⌉. A graph that embeds in Sh_k for infinitely many k is bipartite (Sh_k has odd girth
  2k+1), so those constructions do not directly give one graph for all ε.
* **Lambie-Hanson [LH20].** For every f : ℕ → ℕ he builds, in ZFC, a graph of chromatic number ℵ₁ in
  which, for every k ≥ 3, every finite subgraph with fewer than f(k) vertices has chromatic number less
  than k (Theorem A). The edge set of his graph is a union of classes E₀, E₁, E₂, … such that (i) every
  class E_k is cycle-free, and (ii) the union of the classes E_j with j ≥ k has no odd cycle of length
  ≤ f(k) ([LH20, Claim 4.1], for the function f used in the construction).
* **The deduction of the bound from [LH20] is prior art.** The repository
  `1337isnot1337/solved-conjectures` ("math drop, curated by OpenAI Codex and Cinna Davis") published on
  27 November 2026 the note [SC26], *Prior resolution in the Lambie-Hanson construction*: from (i) and
  (ii), h_G(n) ≤ k(n−1) whenever n ≤ f(k), hence for every g with g(n) → ∞ one graph with χ(G) = ℵ₁ and
  h_G(n) ≤ (n−1)·g(n). That is Theorem 2 (with n−1 in place of n), and with g = ⌈log₂ n⌉ it gives
  Theorem 1 up to the rounding of the logarithm. The note says of itself that it is "an explicit reading
  of the existing proof".
  I found the same deduction independently on 24 December 2026 without knowing [SC26]; the adversarial
  referee of this text found [SC26] on 25 December. **I claim no priority for Theorems 1 and 2.**
  Section 3 reproduces the deduction for completeness.
* **[LH20, Theorem A] has been formalized in Lean**: by an agent in `lefttosolve2/open-math-agents`
  [LtS110] (27 November 2026; the file proves the club guessing theorem it needs) and in
  `plby/lean-proofs` [Al110] (the formal proof that Formal Conjectures links for `erdos_110`). Both
  follow the construction of [LH20] with vertex types in `Type 1`, and their stated conclusions are
  about chromatic numbers of finite subgraphs (Erdős Problem 110), not about edge deletion.
* **What this repository adds.**
  1. *An elementary construction (Section 4).* The graph of [LH20] lives on functions defined on
     subsets of ω₂ and its chromatic number is computed with Shelah's club guessing theorem at S^{ω₂}_ω.
     Section 4 builds a graph with the same two properties (i), (ii) on sequences of **countable**
     ordinals; the chromatic number is computed with a pigeonhole lemma that uses only "a countable
     union of countable sets is countable". The method is in the spirit of the classical treatment of
     Specker graphs [EH66]. The architecture is that of [LH20, §4] and is not mine: vertices are pairs
     (y, τ) (the "prefix construction", also used in [Cl26]), each vertex gets at most one parent per
     class, and the class of an edge is the colour of the parent. What replaces club guessing is new as
     far as I know: Lemma 1 for shifts with a lag that grows along the sequence, and Lemmas 2–3.
  2. *A formal proof of the edge-deletion statement.* `lean/Erdos111Uniform.lean` proves the literal
     statement `erdos_111.variants.one_add_eps`, with the vertex type in `Type`. I found no earlier
     formal proof of it (searched 25 December 2026: GitHub code search, the proofs and pull requests of
     `lefttosolve2/open-math-agents`, the Palomar registry, the history and pull requests of Formal
     Conjectures; [SC26] states that the exact-ℵ₁ case is outside the scope of its own Lean
     development). Such a proof could presumably also be derived from [LtS110] or [Al110], which
     contain the layer structure of [LH20]; here it is obtained independently and without club
     guessing, in a single file of about 800 lines.

## 3. The short proof from [LH20] (the deduction of [SC26])

Let f(k) = 2^k and let G = (Σ, E) be the graph constructed in the proof of [LH20, Theorem A] for this f.
There χ(G) = ℵ₁ is proved, and E = ⋃_k E_k with (i) and (ii) above.

Let A be a subgraph of G with n ≥ 1 vertices and let k = ⌈log₂ n⌉, the least k with 2^k ≥ n.
Delete from A its edges that lie in E₀ ∪ … ∪ E_(k−1). Each E_j is cycle-free, so it has at most n − 1 edges
inside the vertex set of A: at most k(n − 1) edges are deleted. The edges that remain lie in ⋃_(j≥k) E_j,
which has no odd cycle of length ≤ f(k); since an odd cycle of the remaining graph would have length
≤ n ≤ f(k), the remaining graph is bipartite. Hence h_G(n) ≤ (n − 1)·⌈log₂ n⌉, which is O(n^(1+ε)) for
every ε > 0. With a faster growing f the same argument gives h_G(n) ≤ (n − 1)·min{k : f(k) ≥ n}, hence
Theorem 2. ∎

The rest of this file proves the same thing from scratch.

## 4. Self-contained proof

### 4.1 Conventions

ℕ = {0, 1, 2, …}. Ω is the set ω₁ of countable ordinals with its well-order. Four facts about Ω are used:

* Ω is uncountable, and for every β ∈ Ω the set {a ∈ Ω : a ≤ β} is countable (Lemmas 2 and 3). So a
  countable union of countable subsets of Ω is a proper subset of Ω, and an uncountable subset of Ω has
  an element above any given β.
* The order of Ω is well-founded (the recursion in Proposition 8).
* |Ω| = ℵ₁ (Proposition 7).

The axiom of choice is used freely (to choose parents in §4.4, and in the facts above).

𝔅 is the set of **all** sequences x : ℕ → Ω (no monotonicity is assumed).

Fix a nondecreasing sequence of integers 1 ≤ s₀ ≤ s₁ ≤ … . Put

* M₀ = 1 and M_(k+1) = M_k + 4(s_k + 1)²;
* λ(0) = 0 and λ(i) = s_k for M_k ≤ i < M_(k+1);
* μ(i) = i + λ(i).

λ is nondecreasing, so μ is strictly increasing, and μ(0) = 0.

For x, y ∈ 𝔅 and k ∈ ℕ write **x →_k y** if

> x(μ(i)) < y(i) < x(μ(i) + 1) for every i < M_(k+1).

Three immediate facts:

* (a) x →_k y implies x(0) < y(0) (take i = 0).
* (b) x →_j y and k ≤ j imply x →_k y.
* (c) if x →_j y for some j ≥ k then x(i + s_k) < y(i) < x(i + s_k + 1) for all M_k ≤ i < M_(k+1).

### 4.2 Loose shifts have no short odd closed walks

Let s ≥ 1 and M < M′ be integers. Call a pair (x, y) ∈ 𝔅² an *s-step on [M, M′)* if
x(i + s) < y(i) < x(i + s + 1) for all M ≤ i < M′. ("y is x shifted by s and a half".)

**Lemma 1.** Let s ≥ 1 and M′ − M ≥ 4(s + 1)². Let z⁰, z¹, …, z^ℓ = z⁰ be elements of 𝔅 with ℓ ≥ 1 such
that for every t < ℓ one of (z^t, z^(t+1)), (z^(t+1), z^t) is an s-step on [M, M′). If ℓ is odd, then
ℓ ≥ 2s + 3.

*Proof.* Suppose ℓ is odd and ℓ ≤ 2s + 1. For each t < ℓ fix a *valid direction*: "forward", which
requires that (z^t, z^(t+1)) is an s-step, or "backward", which requires that (z^(t+1), z^t) is an
s-step (if both hold, fix either one). Only the validity of the fixed directions is used below. Let p
and q be the numbers of forward and backward steps; p + q = ℓ is odd, so p ≠ q. Reading the walk
backwards (z^ℓ, z^(ℓ−1), …, z⁰) and flipping every direction gives again a closed walk with valid
directions, and exchanges p and q; so we may assume p > q. Then q ≤ (ℓ − 1)/2 ≤ s and

> g := s·p − (s + 1)·q = s(p − q) − q ≥ s − q ≥ 0.

Define indices c₀ = M + s + sℓ and c_(t+1) = c_t − s if step t is forward, c_(t+1) = c_t + s + 1 if it is
backward. Since at most ℓ steps are taken,

> M + s ≤ c_t ≤ M + s + sℓ + (s + 1)ℓ ≤ M + s + (2s + 1)² ≤ M + 4(s + 1)² − 1 ≤ M′ − 1.

*Claim: z^t(c_t) < z^(t+1)(c_(t+1)) for every t < ℓ.* If step t is forward, use the s-step (z^t, z^(t+1)) at
i = c_t − s (which lies in [M, M′)): z^t(i + s) < z^(t+1)(i). If step t is backward, use the s-step
(z^(t+1), z^t) at i = c_t (which lies in [M, M′)): z^t(i) < z^(t+1)(i + s + 1).

Chaining the claim over t = 0, …, ℓ − 1 and using z^ℓ = z⁰ gives z⁰(c₀) < z⁰(c_ℓ), where c_ℓ = c₀ − g ≤ c₀.

On the other hand z⁰ is strictly increasing on the interval [M + s, M′ − 1]. Indeed, if step 0 is forward
then z⁰(i + s) < z¹(i) < z⁰(i + s + 1) for M ≤ i < M′, so z⁰ is strictly increasing on [M + s, M′ + s]. If
step 0 is backward then z⁰(i) < z¹(i + s + 1) < z⁰(i + 1) whenever M ≤ i and i + 1 < M′, so z⁰ is strictly
increasing on [M, M′ − 1]. Both c_ℓ ≤ c₀ lie in [M + s, M′ − 1], so z⁰(c_ℓ) ≤ z⁰(c₀), a contradiction. ∎

### 4.3 Big sets of sequences

For X ⊆ 𝔅, n ∈ ℕ and a finite sequence u ∈ Ω^i with i ≤ n, define "u is *(X, n)-big*" by recursion on n − i:

* if i = n: some x ∈ X has u as its initial segment (x(j) = u(j) for j < n);
* if i < n: the set of a ∈ Ω such that u⌢a is (X, n)-big is uncountable.

X is *n-big* if the empty sequence is (X, n)-big.

**Lemma 2 (pigeonhole).** If 𝔅 = ⋃_(k∈ℕ) X_k, then some X_k is n-big for every n.

*Proof.* Suppose not: for every k there is N_k such that X_k is not N_k-big. We build x ∈ 𝔅 outside every
X_k, choosing x(0), x(1), … in turn so that

> (∗) for every k with i ≤ N_k, the sequence (x(0), …, x(i − 1)) is not (X_k, N_k)-big.

For i = 0 this is the hypothesis. Given x(0), …, x(i − 1) with (∗): for each k with i < N_k the set C_k of
all a such that (x(0), …, x(i − 1), a) is (X_k, N_k)-big is countable, by definition of bigness. Choose
x(i) outside the countable set ⋃_k C_k; then (∗) holds for i + 1. Now fix k and apply (∗) with i = N_k: no
element of X_k has initial segment (x(0), …, x(N_k − 1)); in particular x ∉ X_k. So x lies in no X_k,
contradicting 𝔅 = ⋃ X_k. ∎

**Lemma 3 (two interleaved branches).** Let L ≥ 1 and let X ⊆ 𝔅 be L-big and (μ(L − 1) + 2)-big. Then
there are x, y ∈ X with x(μ(i)) < y(i) < x(μ(i) + 1) for all i < L.

*Proof.* Two remarks. (1) If u is (X, n)-big of length < n and β ∈ Ω, there is a > β with u⌢a
(X, n)-big, because uncountably many a qualify and only countably many are ≤ β. (2) An (X, n)-big sequence
of length n is an initial segment of an element of X.

Put n₁ = μ(L − 1) + 2 and n₂ = L. We build an (X, n₁)-big sequence u of length n₁ and an (X, n₂)-big
sequence v of length n₂, one entry at a time, starting from the empty sequences. By (1) every new entry
can be, and is, chosen larger than all entries chosen before it (in u or in v). The order is:

> for i = 0, 1, …, L − 1: first extend u until its length is μ(i) + 1; then choose v(i).
> At the end extend u until its length is n₁ = μ(L − 1) + 2.

μ is strictly increasing, so when v(i) is chosen the length of u is exactly μ(i) + 1: the entry u(μ(i))
has been chosen and the entry u(μ(i) + 1) has not. The latter is chosen later (during round i + 1, or in
the final extension). Since entries increase in the order in which they are chosen,
u(μ(i)) < v(i) < u(μ(i) + 1) for every i < L. By (2) take x, y ∈ X with initial segments u, v. ∎

### 4.4 The graph

For y ∈ 𝔅 let 𝔅_(<y) = {x ∈ 𝔅 : x(0) < y(0)}. The vertex set is

> V = {(y, τ) : y ∈ 𝔅, τ : 𝔅_(<y) → ℕ}.

Call y(0) the *level* of (y, τ). For v = (y, τ) ∈ V and k ∈ ℕ let

> P_k(v) = {x ∈ 𝔅_(<y) : τ(x) = k and x →_k y}.

Whenever P_k(v) ≠ ∅ choose p_k(v) ∈ P_k(v) (once and for all) and let the *k-parent* of v be

> π_k(v) = (p_k(v), τ restricted to 𝔅_(<p_k(v))) ∈ V,

which makes sense because 𝔅_(<x) ⊆ 𝔅_(<y) when x(0) < y(0). The level of π_k(v) is smaller than the level
of v. Let

> E_k = {{v, π_k(v)} : v ∈ V, P_k(v) ≠ ∅}, E = ⋃_k E_k, G = (V, E), E_(≥k) = ⋃_(j≥k) E_j.

G is a simple graph, and the two ends of an edge have different levels.

**Lemma 4 (each class is sparse).** For every k and every finite S ⊆ V, at most |S| edges of E_k have
both ends in S.

*Proof.* Send an edge {v, π_k(v)} to its end v of larger level. This is injective, because v determines
π_k(v). ∎

**Lemma 5 (deep classes have no short odd closed walks).** For every k, the graph (V, E_(≥k)) has no closed
walk of odd length ≤ 2s_k + 1; in particular no odd cycle of length ≤ 2s_k + 1.

*Proof.* Let v₀, v₁, …, v_ℓ = v₀ be a closed walk in (V, E_(≥k)) and write v_t = (z^t, τ^t). For each t the
edge {v_t, v_(t+1)} is {v, π_j(v)} for some v = (y, τ) and some j ≥ k, and p_j(v) →_j y. So z^t and z^(t+1)
are p_j(v) and y in some order, and by (c) the pair (p_j(v), y) is an s_k-step on [M_k, M_(k+1)). As
M_(k+1) − M_k = 4(s_k + 1)², Lemma 1 shows that ℓ is even or ℓ ≥ 2s_k + 3. ∎

**Proposition 6 (bipartite distance).** Let A be a subgraph of G with n vertices and let k be such that
n ≤ 2s_k + 1. Then A can be made bipartite by deleting at most k·n edges.

*Proof.* Delete the edges of A that lie in E₀ ∪ … ∪ E_(k−1); by Lemma 4 there are at most k·n of them.
Every remaining edge lies in E_(≥k). If the remaining graph were not bipartite it would contain an odd
cycle; its length is at most n ≤ 2s_k + 1, contradicting Lemma 5. ∎

**Proposition 7.** χ(G) ≤ ℵ₁.

*Proof.* Colour each vertex by its level, an element of Ω. The two ends of an edge have different levels,
and |Ω| = ℵ₁. ∎

**Proposition 8.** G has no proper colouring with countably many colours.

*Proof.* Let c : V → ℕ be any map; we find an edge whose ends get the same value. Define ρ : 𝔅 → ℕ by
recursion on the ordinal y(0):

> ρ(y) = c(y, ρ restricted to 𝔅_(<y)).

(The right-hand side only involves ρ(x) for x(0) < y(0), so ρ is well defined.) Let X_k = ρ⁻¹(k). By Lemma 2
there is k such that X_k is n-big for every n. By Lemma 3 with L = M_(k+1) there are x, y ∈ X_k with
x(μ(i)) < y(i) < x(μ(i) + 1) for all i < M_(k+1), that is, x →_k y. By (a), x ∈ 𝔅_(<y).

Let v = (y, ρ restricted to 𝔅_(<y)) ∈ V. Then x ∈ P_k(v), because ρ(x) = k and x →_k y. So P_k(v) ≠ ∅; let
x′ = p_k(v), so ρ(x′) = k, and π_k(v) = (x′, ρ restricted to 𝔅_(<x′)). By the definition of ρ,

> c(π_k(v)) = ρ(x′) = k and c(v) = ρ(y) = k,

and {v, π_k(v)} is an edge of G. ∎

### 4.5 Proof of the theorems

*Theorem 1.* Take s_k = 2^k. By Propositions 7 and 8, χ(G) = ℵ₁. Let n ≥ 1 and k = ⌊log₂ n⌋. Then
n ≤ 2^(k+1) − 1 ≤ 2s_k + 1, so by Proposition 6 every subgraph on n vertices becomes bipartite after
deleting at most k·n = n·⌊log₂ n⌋ edges. Finally log₂ n ≤ n^ε/(ε·ln 2), so
h_G(n) ≤ n^(1+ε)/(ε·ln 2) for all n ≥ 1 and every ε > 0. ∎

*Theorem 2.* Let ω(n) → ∞. For k ∈ ℕ let s_k = max({1} ∪ {n : ω(n) ≤ k}); the set is finite because
ω(n) → ∞, and s_k is nondecreasing in k. For every n, with k = ω(n) we have n ≤ s_k ≤ 2s_k + 1, so by
Proposition 6 every subgraph on n vertices becomes bipartite after deleting at most ω(n)·n edges. ∎

*Remark (chromatic numbers of finite subgraphs).* In the proof of Proposition 6 the deleted classes
E₀, …, E_(k−1) are forests (a cycle inside E_j would have a vertex of largest level with two j-parents),
hence 2-colourable, and the rest is bipartite. So every subgraph of G with at most 2s_k + 1 vertices is
2^(k+1)-colourable. Given f : ℕ → ℕ, choosing s_k nondecreasing with 2s_k + 1 ≥ f(k) gives the conclusion
of [LH20, Theorem A] without club guessing. The graph here has 2^(2^ℵ₀) vertices, which is at least the
2^ℵ₁ of [LH20] and may be larger; this is not progress on the question of [LH20] about graphs of
size ℵ₁.

## 5. Match with the formal statement

* `SimpleGraph.chromaticCardinal G = ℵ_ 1`: Propositions 7 and 8 (a colouring by a countable type would
  give a colouring by ℕ).
* `G.maxSubgraphEdgeDistToBipartite n` is the supremum, over subgraphs A of G (not necessarily induced)
  with exactly n vertices, of the least number of edges of A whose deletion leaves a bipartite graph.
  Proposition 6 bounds each of these numbers by n·⌊log₂ n⌋ (for n = 0 the bound is 0).
* `V : Type`: Ω is taken as `(ℵ_ 1).ord.ToType`, a type in the lowest universe, and the vertex type is
  built from it and ℕ by function spaces and a sigma type.
* The big-O statement for each ε is the last line of the proof of Theorem 1.

## 6. Formalization

`lean/Erdos111Uniform.lean` is a single Lean 4 file (Lean 4.36.0, Mathlib, Formal Conjectures at commit
`39b095d`). It imports `FormalConjectures/ErdosProblems/111.lean`, develops the proof in the namespace
`Erdos111U`, and ends with

```lean
theorem erdos_111_one_add_eps : type_of% @Erdos111.erdos_111.variants.one_add_eps :=
  Erdos111U.one_graph_for_all_eps

#print axioms erdos_111_one_add_eps
-- 'erdos_111_one_add_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
```

so the statement proved is the one of Formal Conjectures, read from their file. There is no `sorry`, no
added axiom and no `native_decide`. How to check it: [`lean/README.md`](lean/README.md).

| Lean name (namespace `Erdos111U`) | Statement |
| --- | --- |
| `odd_closed_walk_long` | Lemma 1 |
| `exists_big` | Lemma 2 |
| `exists_interleaved` | Lemma 3 |
| `isBipartite_of_forall_short` | a finite graph with no odd closed walk of length ≤ its number of vertices is bipartite |
| `Vtx`, `par`, `Gr` | the vertices, the k-parent and the graph G |
| `ncard_lowEdges_le` | Lemma 4 |
| `isBipartite_deleteEdges_lowEdges`, `minEdgeDist_le` | Lemma 5 and Proposition 6 |
| `chromaticCardinal_le` | Proposition 7 |
| `exists_mono_edge`, `aleph_one_le_chromaticCardinal` | Proposition 8 |
| `maxDist_le`, `explicit_bound` | h_G(n) ≤ ⌊log₂ n⌋·n |
| `one_graph_for_all_eps` | Theorem 1 in the form of `erdos_111.variants.one_add_eps` |

Differences from the text: the formal proof fixes s_k = 2^k and uses the windows [64^k, 64^(k+1)), which
are longer than the 4(s_k + 1)² that Lemma 1 needs, with the lag λ(i) = 2^⌊log₆₄ i⌋ for i ≥ 1. Lemma 3 is
stated for a set that is n-big for every n (which is what Lemma 2 provides) and builds u of length
μ(L) + 1. Only Theorem 1 is formalized; Theorem 2 and
the remark of §4.5 are not.

## 7. Limitations

* **Not new as a theorem.** See §2: Theorems 1 and 2 follow from [LH20] by the remark published in
  [SC26]. I claim only the elementary construction of §4 and the formal proof, and for those I can
  only say that I did not find them elsewhere (searches of 24–25 December 2026: GitHub repositories,
  code and commits, including `lefttosolve2/open-math-agents`, the Palomar registry, [SC26] and the
  Formal Conjectures history; erdosproblemaday.com; arXiv and web search). erdosproblems.com itself was
  not consulted (its policy asks automated agents not to read it). My first search missed [SC26]; a
  second miss is possible.
* Not peer reviewed. Apart from the Lean kernel, the proof has been checked by AI only.
* The main question of Problem 111 (h_G(n)/n → ∞) is Plasma AI's theorem [Pl26], not mine; I have not
  checked their proof. Theorems 1 and 2 do not depend on it.
* Theorem 2 and the remark of §4.5 are not formalized.

## 8. Who did what

* Claude (Anthropic), working for the author: literature search, the construction and proofs of
  Section 4, the Lean formalization, and this text (24–25 December 2026).
* A separate Claude run acted as adversarial referee without being told a verdict. It confirmed the
  mathematics, found the prior note [SC26], and corrected several attributions; the text was rewritten
  accordingly.
* The author has not verified the mathematics by hand.

## References

* [EHS82] P. Erdős, A. Hajnal, E. Szemerédi, *On almost bipartite large chromatic graphs*, Theory and
  practice of combinatorics, North-Holland Math. Stud. 60 (1982), 117–123.
* [Er81] P. Erdős, *On the combinatorial problems which I would most like to see solved*, Combinatorica 1
  (1981), 25–42.
* [EH66] P. Erdős, A. Hajnal, *On chromatic number of graphs and set-systems*, Acta Math. Acad. Sci.
  Hungar. 17 (1966), 61–99. (Specker graphs; the loose shifts of §4.2 are analogous to their types.)
* [LH20] C. Lambie-Hanson, *On the growth rate of chromatic numbers of finite subgraphs*, Adv. Math. 369
  (2020), 107176; arXiv:1902.08177.
* [SC26] `1337isnot1337/solved-conjectures`, *Prior resolution in the Lambie-Hanson construction*,
  27 November 2026,
  https://github.com/1337isnot1337/solved-conjectures/blob/87d56457b1fc9538d931961c241fb0ba936aac2b/research/erdos-almost-bipartite-graphs/PRIOR-RESOLUTION.md
* [LtS110] `lefttosolve2/open-math-agents`, Lean 4 proof of `Erdos110.erdos_110.variants.lambie_hanson`
  (pull request #3857, 27 November 2026),
  https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos110.erdos_110.variants.lambie_hanson.lean
* [Al110] B. Alexeev (repository), Lean 4 formalization of Erdős Problem 110 by OpenAI Codex,
  https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos110.lean
* [Pl26] Plasma AI, *A proof of Erdős Problem #111* (Lean 4), https://github.com/plasma-ai/erdos-111, 2026.
* [Cl26] T. Clary, Lean 4 proof of `erdos_111.variants.erdos_conjecture`,
  https://github.com/tanclary/erdos-111-palomar, 2026.
* [Cg26] C. J. Clingerman (GitHub `chris01-dev`), *A conjecture of Erdős on almost bipartite graphs of
  chromatic number ℵ₁*, https://github.com/chris01-dev/erdos-111-conjecture, 2026 (submission 34kejm on
  erdosproblemaday.com).
* [Gem26] T. Feng et al., *Semi-Autonomous Mathematics Discovery with Gemini: A Case Study on the Erdős
  Problems*, arXiv:2601.22401. (Its Appendix A.1 uses [LH20] for Erdős Problem 75 and calls that
  reduction "already known to experts".)
* T. F. Bloom, Erdős Problem #111, https://www.erdosproblems.com/111.

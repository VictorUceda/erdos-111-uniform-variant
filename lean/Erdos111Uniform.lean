/-
Erdős Problem 111, uniform variant: a formal proof of
`Erdos111.erdos_111.variants.one_add_eps` (google-deepmind/formal-conjectures).

Author: Víctor Uceda Uceda (victoruceda2@gmail.com).
Written with Claude (Anthropic); see the README of the repository for the AI disclosure,
the written proof and the credits (Lambie-Hanson 2020 and prior work).
Code released under the MIT License (see LICENSE in the repository).
-/
import FormalConjectures.ErdosProblems.«111»

/-!
# One graph of chromatic number `ℵ₁` with `h_G(n) ≤ ⌊log₂ n⌋ · n`

We construct a graph `Gr Om` on a type in the lowest universe such that

* its chromatic cardinal is exactly `ℵ₁`
  (`chromaticCardinal_le`, `aleph_one_le_chromaticCardinal`), and
* every subgraph on `n` vertices becomes bipartite after deleting at most `⌊log₂ n⌋ · n`
  edges (`maxDist_le`).

Hence `maxSubgraphEdgeDistToBipartite n = O(n ^ (1 + ε))` for every `ε > 0`, for this single
graph (`one_graph_for_all_eps`). The last declaration of the file checks that this is literally
the statement `Erdos111.erdos_111.variants.one_add_eps` of Formal Conjectures.

Outline (see the README for the written proof):

* `Step`, `odd_closed_walk_long`: an `s`-step is the relation
  `x (i + s) < y i < x (i + s + 1)` on a window of indices; a closed walk of odd length made of
  `s`-steps on a window of length `≥ 4 (s + 1) ^ 2` has length `> 2 s + 1`.
* `Big`, `exists_big`, `exists_interleaved`: a pigeonhole principle for countable partitions of
  the sequences of countable ordinals.
* `isBipartite_of_forall_short`: a finite graph without odd closed walks of length at most its
  number of vertices is bipartite.
* `Vtx`, `par`, `Gr`: the graph. A vertex is a pair `(y, τ)` with `y : ℕ → Ω` and `τ` a labelling
  by naturals of the sequences of lower level; it is joined to at most one parent of each class `k`.
* `ncard_lowEdges_le`, `isBipartite_deleteEdges_lowEdges`, `minEdgeDist_le`, `maxDist_le`: the
  bipartite distance.
-/

open Function Set

namespace Erdos111U

section Shift

variable {Ω : Type*} [LinearOrder Ω]

/-- `(x, y)` is an `s`-step on `[M, M')`: `y` is `x` shifted by `s` and a half. -/
def Step (M M' s : ℕ) (x y : ℕ → Ω) : Prop :=
  ∀ i, M ≤ i → i < M' → x (i + s) < y i ∧ y i < x (i + s + 1)

lemma le_of_succ_lt {f : ℕ → Ω} {a b : ℕ} (h : ∀ j, a ≤ j → j < b → f j < f (j + 1))
    {u v : ℕ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) : f u ≤ f v := by
  induction v, huv using Nat.le_induction with
  | base => exact le_rfl
  | succ w huw ih =>
    exact (ih (by omega)).trans (h w (by omega) (by omega)).le

/-- Number of `i < t` with `d i = b`. -/
def cnt (d : ℕ → Bool) (b : Bool) (t : ℕ) : ℕ :=
  ((Finset.range t).filter (fun i => d i = b)).card

lemma cnt_zero (d : ℕ → Bool) (b : Bool) : cnt d b 0 = 0 := by simp [cnt]

lemma cnt_succ (d : ℕ → Bool) (b : Bool) (t : ℕ) :
    cnt d b (t + 1) = cnt d b t + if d t = b then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma cnt_add (d : ℕ → Bool) (t : ℕ) : cnt d true t + cnt d false t = t := by
  induction t with
  | zero => simp [cnt_zero]
  | succ t ih =>
    rw [cnt_succ, cnt_succ]
    cases h : d t <;> simp <;> omega

lemma cnt_reflect (d : ℕ → Bool) (b : Bool) (ℓ : ℕ) :
    cnt (fun t => !d (ℓ - 1 - t)) b ℓ = cnt d (!b) ℓ := by
  unfold cnt
  rw [Finset.card_filter, Finset.card_filter,
    ← Finset.sum_range_reflect (fun j => if d j = !b then 1 else 0) ℓ]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  cases h : d (ℓ - 1 - t) <;> cases b <;> simp [h]

/-- The chain argument: a closed walk of at most `2s+1` steps, with a valid choice of directions
having at least as much forward as backward displacement, is impossible. -/
theorem chain_contra {M M' s ℓ : ℕ} (hM : M + 4 * (s + 1) ^ 2 ≤ M') (hℓ1 : 1 ≤ ℓ)
    (hℓ : ℓ ≤ 2 * s + 1) (z : ℕ → ℕ → Ω) (d : ℕ → Bool) (hclosed : z ℓ = z 0)
    (hf : ∀ t < ℓ, d t = true → Step M M' s (z t) (z (t + 1)))
    (hb : ∀ t < ℓ, d t = false → Step M M' s (z (t + 1)) (z t))
    (hcount : (s + 1) * cnt d false ℓ ≤ s * cnt d true ℓ) : False := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = M + s + s * ℓ := ⟨_, rfl⟩
  have h3 : s * ℓ + (s + 1) * ℓ + s + 1 ≤ 4 * (s + 1) ^ 2 := by nlinarith
  have key : ∀ t, t ≤ ℓ → ∃ c : ℕ, c + s * cnt d true t = c₀ + (s + 1) * cnt d false t ∧
      z 0 c₀ ≤ z t c ∧ (1 ≤ t → z 0 c₀ < z t c) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨c₀, by simp [cnt_zero], le_rfl, by omega⟩
    | succ t ih =>
      intro ht
      obtain ⟨c, hc, hle, -⟩ := ih (by omega)
      have hadd := cnt_add d t
      have h1 : s * cnt d true t + s ≤ s * ℓ := by
        have : cnt d true t + 1 ≤ ℓ := by omega
        calc s * cnt d true t + s = s * (cnt d true t + 1) := by ring
          _ ≤ s * ℓ := Nat.mul_le_mul_left s this
      have h2 : (s + 1) * cnt d false t + (s + 1) ≤ (s + 1) * ℓ := by
        have : cnt d false t + 1 ≤ ℓ := by omega
        calc (s + 1) * cnt d false t + (s + 1) = (s + 1) * (cnt d false t + 1) := by ring
          _ ≤ (s + 1) * ℓ := Nat.mul_le_mul_left _ this
      have e1 : s * (cnt d true t + 1) = s * cnt d true t + s := by ring
      have e2 : (s + 1) * (cnt d false t + 1) = (s + 1) * cnt d false t + (s + 1) := by ring
      cases hd : d t with
      | true =>
        have hstep := (hf t (by omega) hd (c - s) (by omega) (by omega)).1
        rw [Nat.sub_add_cancel (by omega)] at hstep
        refine ⟨c - s, ?_, (hle.trans_lt hstep).le, fun _ => hle.trans_lt hstep⟩
        rw [cnt_succ, cnt_succ, hd]
        simp only [ite_true, Bool.true_eq_false, ite_false, add_zero]
        rw [e1]
        omega
      | false =>
        have hstep := (hb t (by omega) hd c (by omega) (by omega)).2
        refine ⟨c + s + 1, ?_, (hle.trans_lt hstep).le, fun _ => hle.trans_lt hstep⟩
        rw [cnt_succ, cnt_succ, hd]
        simp only [ite_true, Bool.false_eq_true, ite_false, add_zero]
        rw [e2]
        omega
  obtain ⟨c, hc, -, hlt⟩ := key ℓ le_rfl
  have hlt' : z 0 c₀ < z 0 c := by
    have := hlt hℓ1
    rwa [hclosed] at this
  have hadd := cnt_add d ℓ
  have hp : s * cnt d true ℓ ≤ s * ℓ := Nat.mul_le_mul_left s (by omega)
  -- `z 0` is strictly increasing on `[M + s, M' - 1]`
  have hmono : ∀ j, M + s ≤ j → j < M' - 1 → z 0 j < z 0 (j + 1) := by
    intro j hj1 hj2
    cases hd : d 0 with
    | true =>
      have h := hf 0 (by omega) hd (j - s) (by omega) (by omega)
      have e : j - s + s = j := Nat.sub_add_cancel (by omega)
      rw [e] at h
      exact h.1.trans h.2
    | false =>
      have ha := (hb 0 (by omega) hd j (by omega) (by omega)).2
      have hb' := (hb 0 (by omega) hd (j + 1) (by omega) (by omega)).1
      have e : j + 1 + s = j + s + 1 := by omega
      rw [e] at hb'
      exact ha.trans hb'
  have := le_of_succ_lt hmono (u := c) (v := c₀) (by omega) (by omega) (by omega)
  exact absurd hlt' (not_lt.2 this)

/-- **Lemma 1.** A closed walk of odd length in the graph of `s`-steps on a window of length at
least `4 (s+1)^2` has length at least `2s + 3`. -/
theorem odd_closed_walk_long {M M' s ℓ : ℕ} (hM : M + 4 * (s + 1) ^ 2 ≤ M')
    (z : ℕ → ℕ → Ω) (hclosed : z ℓ = z 0)
    (hstep : ∀ t < ℓ, Step M M' s (z t) (z (t + 1)) ∨ Step M M' s (z (t + 1)) (z t))
    (hodd : Odd ℓ) : 2 * s + 1 < ℓ := by
  by_contra hcon
  push Not at hcon
  classical
  have hℓ1 : 1 ≤ ℓ := hodd.pos
  let d : ℕ → Bool := fun t => decide (Step M M' s (z t) (z (t + 1)))
  have hf : ∀ t < ℓ, d t = true → Step M M' s (z t) (z (t + 1)) := fun t _ h => by
    simpa [d] using h
  have hb : ∀ t < ℓ, d t = false → Step M M' s (z (t + 1)) (z t) := fun t ht h => by
    have h' : ¬ Step M M' s (z t) (z (t + 1)) := by simpa [d] using h
    exact (hstep t ht).resolve_left h'
  have hadd := cnt_add d ℓ
  have hne : cnt d true ℓ ≠ cnt d false ℓ := by
    intro h
    rw [h] at hadd
    exact (Nat.not_even_iff_odd.2 hodd) ⟨_, hadd.symm⟩
  rcases lt_or_gt_of_ne hne with h | h
  · -- more backward than forward steps: read the walk backwards
    refine chain_contra hM hℓ1 hcon (fun t => z (ℓ - t)) (fun t => !d (ℓ - 1 - t)) ?_ ?_ ?_ ?_
    · simp [hclosed]
    · intro t ht h'
      have hd : d (ℓ - 1 - t) = false := by simpa using h'
      have h'' := hb (ℓ - 1 - t) (by omega) hd
      have e1 : ℓ - 1 - t + 1 = ℓ - t := by omega
      have e2 : ℓ - (t + 1) = ℓ - 1 - t := by omega
      rw [e1] at h''
      simp only [e2]
      exact h''
    · intro t ht h'
      have hd : d (ℓ - 1 - t) = true := by simpa using h'
      have h'' := hf (ℓ - 1 - t) (by omega) hd
      have e1 : ℓ - 1 - t + 1 = ℓ - t := by omega
      have e2 : ℓ - (t + 1) = ℓ - 1 - t := by omega
      rw [e1] at h''
      simp only [e2]
      exact h''
    · rw [cnt_reflect, cnt_reflect]
      simp only [Bool.not_false, Bool.not_true]
      have h5 : cnt d true ℓ ≤ s := by omega
      calc (s + 1) * cnt d true ℓ = s * cnt d true ℓ + cnt d true ℓ := by ring
        _ ≤ s * cnt d true ℓ + s := by omega
        _ = s * (cnt d true ℓ + 1) := by ring
        _ ≤ s * cnt d false ℓ := Nat.mul_le_mul_left s (by omega)
  · refine chain_contra hM hℓ1 hcon z d hclosed hf hb ?_
    have h5 : cnt d false ℓ ≤ s := by omega
    calc (s + 1) * cnt d false ℓ = s * cnt d false ℓ + cnt d false ℓ := by ring
      _ ≤ s * cnt d false ℓ + s := by omega
      _ = s * (cnt d false ℓ + 1) := by ring
      _ ≤ s * cnt d true ℓ := Nat.mul_le_mul_left s (by omega)

end Shift

section BigSets

variable {Ω : Type*}

/-- `Big X d i f`: the finite sequence `f 0, …, f (i-1)` is `(X, i + d)`-big: it can be extended
in uncountably many ways, `d` times in a row, and then to an element of `X`. -/
def Big (X : Set (ℕ → Ω)) : ℕ → ℕ → (ℕ → Ω) → Prop
  | 0, i, f => ∃ x ∈ X, ∀ j < i, x j = f j
  | d + 1, i, f => ¬ {a : Ω | Big X d (i + 1) (Function.update f i a)}.Countable

/-- **Lemma 2 (pigeonhole).** If countably many sets cover all sequences, one of them is `n`-big
for every `n`. -/
theorem exists_big [Uncountable Ω] (X : ℕ → Set (ℕ → Ω)) (hX : ∀ x, ∃ k, x ∈ X k)
    (f₀ : ℕ → Ω) : ∃ k, ∀ n, Big (X k) n 0 f₀ := by
  by_contra hcon
  push Not at hcon
  choose N hN using hcon
  have step : ∀ (i : ℕ) (f : ℕ → Ω), ∃ a : Ω, ∀ k, i < N k → ¬ Big (X k) (N k - i) i f →
      ¬ Big (X k) (N k - (i + 1)) (i + 1) (Function.update f i a) := by
    intro i f
    have hc : (⋃ k, {a : Ω | i < N k ∧ ¬ Big (X k) (N k - i) i f ∧
        Big (X k) (N k - (i + 1)) (i + 1) (Function.update f i a)}).Countable := by
      refine Set.countable_iUnion (fun k => ?_)
      by_cases hk : i < N k ∧ ¬ Big (X k) (N k - i) i f
      · obtain ⟨hk1, hk2⟩ := hk
        have e : N k - i = (N k - (i + 1)) + 1 := by omega
        rw [e, Big, not_not] at hk2
        exact hk2.mono (fun a ha => ha.2.2)
      · exact Set.Countable.mono (fun a ha => hk ⟨ha.1, ha.2.1⟩) Set.countable_empty
    obtain ⟨a, ha⟩ : ∃ a : Ω, a ∉ (⋃ k, {a : Ω | i < N k ∧ ¬ Big (X k) (N k - i) i f ∧
        Big (X k) (N k - (i + 1)) (i + 1) (Function.update f i a)}) := by
      by_contra hall
      push Not at hall
      exact Set.not_countable_univ (hc.mono (fun a _ => hall a))
    exact ⟨a, fun k hk1 hk2 hbig => ha (Set.mem_iUnion.2 ⟨k, hk1, hk2, hbig⟩)⟩
  choose g hg using step
  let F : ℕ → (ℕ → Ω) := fun i => Nat.rec f₀ (fun i f => Function.update f i (g i f)) i
  have hFs : ∀ i, F (i + 1) = Function.update (F i) i (g i (F i)) := fun i => rfl
  have hinv : ∀ i k, i ≤ N k → ¬ Big (X k) (N k - i) i (F i) := by
    intro i
    induction i with
    | zero => intro k _; exact hN k
    | succ i ih =>
      intro k hk
      rw [hFs]
      exact hg i (F i) k (by omega) (ih k (by omega))
  have hagree : ∀ i j, j < i → F i j = F (j + 1) j := by
    intro i
    induction i with
    | zero => intro j hj; omega
    | succ i ih =>
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
      · rw [hFs, Function.update_of_ne (by omega), ih j h]
      · subst h; rfl
  obtain ⟨k, hk⟩ := hX (fun j => F (j + 1) j)
  have h := hinv (N k) k le_rfl
  rw [Nat.sub_self, Big] at h
  exact h ⟨_, hk, fun j hj => (hagree (N k) j hj).symm⟩

variable [LinearOrder Ω]

lemma exists_gt_of_big (hIic : ∀ β : Ω, (Set.Iic β).Countable) {X : Set (ℕ → Ω)} {d i : ℕ}
    {f : ℕ → Ω} (h : Big X (d + 1) i f) (β : Ω) :
    ∃ a, β < a ∧ Big X d (i + 1) (Function.update f i a) := by
  rw [Big] at h
  by_contra hcon
  push Not at hcon
  exact h ((hIic β).mono (fun a ha => not_lt.1 (fun hlt => hcon a hlt ha)))

/-- State of the construction of two interleaved branches `fu`, `fv` (of lengths `lu`, `lv`);
`β` bounds every entry chosen so far. -/
structure St (X : Set (ℕ → Ω)) (μ : ℕ → ℕ) (nu nv lu lv : ℕ) (fu fv : ℕ → Ω) (β : Ω) : Prop where
  bu : Big X (nu - lu) lu fu
  bv : Big X (nv - lv) lv fv
  hu : ∀ j < lu, fu j ≤ β
  hv : ∀ j < lv, fv j ≤ β
  i1 : ∀ i < lv, μ i < lu ∧ fu (μ i) < fv i
  i2 : ∀ i < lv, μ i + 1 < lu → fv i < fu (μ i + 1)

lemma St.extU (hIic : ∀ β : Ω, (Set.Iic β).Countable) {X : Set (ℕ → Ω)} {μ : ℕ → ℕ}
    {nu nv lu lv : ℕ} {fu fv : ℕ → Ω} {β : Ω}
    (h : St X μ nu nv lu lv fu fv β) (hlt : lu < nu) :
    ∃ a, St X μ nu nv (lu + 1) lv (Function.update fu lu a) fv a := by
  have e : nu - lu = (nu - (lu + 1)) + 1 := by omega
  have hb := h.bu
  rw [e] at hb
  obtain ⟨a, haβ, ha⟩ := exists_gt_of_big hIic hb β
  refine ⟨a, ⟨ha, h.bv, ?_, ?_, ?_, ?_⟩⟩
  · intro j hj
    by_cases hjl : j = lu
    · subst hjl; simp
    · rw [Function.update_of_ne hjl]; exact (h.hu j (by omega)).trans haβ.le
  · intro j hj; exact (h.hv j hj).trans haβ.le
  · intro i hi
    obtain ⟨h1, h2⟩ := h.i1 i hi
    refine ⟨by omega, ?_⟩
    rw [Function.update_of_ne (by omega)]; exact h2
  · intro i hi hlt'
    by_cases hil : μ i + 1 = lu
    · rw [hil, Function.update_self]; exact (h.hv i hi).trans_lt haβ
    · rw [Function.update_of_ne hil]; exact h.i2 i hi (by omega)

lemma St.extV (hIic : ∀ β : Ω, (Set.Iic β).Countable) {X : Set (ℕ → Ω)} {μ : ℕ → ℕ}
    {nu nv lu lv : ℕ} {fu fv : ℕ → Ω} {β : Ω}
    (h : St X μ nu nv lu lv fu fv β) (hlt : lv < nv) (hlu : lu = μ lv + 1) :
    ∃ b, St X μ nu nv lu (lv + 1) fu (Function.update fv lv b) b := by
  have e : nv - lv = (nv - (lv + 1)) + 1 := by omega
  have hb := h.bv
  rw [e] at hb
  obtain ⟨b, hbβ, hb'⟩ := exists_gt_of_big hIic hb β
  refine ⟨b, ⟨h.bu, hb', ?_, ?_, ?_, ?_⟩⟩
  · intro j hj; exact (h.hu j hj).trans hbβ.le
  · intro j hj
    by_cases hjl : j = lv
    · subst hjl; simp
    · rw [Function.update_of_ne hjl]; exact (h.hv j (by omega)).trans hbβ.le
  · intro i hi
    by_cases hil : i = lv
    · subst hil
      refine ⟨by omega, ?_⟩
      rw [Function.update_self]; exact (h.hu _ (by omega)).trans_lt hbβ
    · obtain ⟨h1, h2⟩ := h.i1 i (by omega)
      refine ⟨h1, ?_⟩
      rw [Function.update_of_ne hil]; exact h2
  · intro i hi hlt'
    by_cases hil : i = lv
    · subst hil; omega
    · rw [Function.update_of_ne hil]; exact h.i2 i (by omega) hlt'

lemma St.extU_many (hIic : ∀ β : Ω, (Set.Iic β).Countable) {X : Set (ℕ → Ω)} {μ : ℕ → ℕ}
    {nu nv lv : ℕ} {fv : ℕ → Ω} :
    ∀ (m lu : ℕ) (fu : ℕ → Ω) (β : Ω), St X μ nu nv lu lv fu fv β → lu + m ≤ nu →
      ∃ fu' β', St X μ nu nv (lu + m) lv fu' fv β'
  | 0, lu, fu, β, h, _ => ⟨fu, β, h⟩
  | m + 1, lu, fu, β, h, hle => by
    obtain ⟨a, ha⟩ := h.extU hIic (by omega)
    obtain ⟨fu', β', h'⟩ := St.extU_many hIic m (lu + 1) _ a ha (by omega)
    refine ⟨fu', β', ?_⟩
    have e : lu + (m + 1) = lu + 1 + m := by omega
    rw [e]; exact h'

/-- **Lemma 3 (two interleaved branches).** -/
theorem exists_interleaved (hIic : ∀ β : Ω, (Set.Iic β).Countable) (X : Set (ℕ → Ω))
    (μ : ℕ → ℕ) (hμ : StrictMono μ) (L : ℕ) (f₀ : ℕ → Ω) (hbig : ∀ n, Big X n 0 f₀) :
    ∃ x ∈ X, ∃ y ∈ X, ∀ i < L, x (μ i) < y i ∧ y i < x (μ i + 1) := by
  have main : ∀ i, i ≤ L → ∃ fu fv β, St X μ (μ L + 1) L (μ i + 1) i fu fv β := by
    intro i
    induction i with
    | zero =>
      intro _
      have h0 : St X μ (μ L + 1) L 0 0 f₀ f₀ (f₀ 0) :=
        ⟨hbig _, hbig _, fun j hj => by omega, fun j hj => by omega, fun i hi => by omega,
          fun i hi => by omega⟩
      obtain ⟨fu, β, h⟩ := St.extU_many hIic (μ 0 + 1) 0 f₀ (f₀ 0) h0
        (by have := hμ.monotone (Nat.zero_le L); omega)
      exact ⟨fu, f₀, β, by simpa using h⟩
    | succ i ih =>
      intro hi
      obtain ⟨fu, fv, β, h⟩ := ih (by omega)
      obtain ⟨b, hb⟩ := h.extV hIic (by omega) rfl
      have hlt : μ i < μ (i + 1) := hμ (Nat.lt_succ_self i)
      have hle : μ (i + 1) ≤ μ L := hμ.monotone hi
      obtain ⟨fu', β', h'⟩ := St.extU_many hIic (μ (i + 1) - μ i) (μ i + 1) fu b hb (by omega)
      have e : μ i + 1 + (μ (i + 1) - μ i) = μ (i + 1) + 1 := by omega
      rw [e] at h'
      exact ⟨fu', _, β', h'⟩
  obtain ⟨fu, fv, β, h⟩ := main L le_rfl
  have hbu := h.bu
  have hbv := h.bv
  rw [Nat.sub_self, Big] at hbu hbv
  obtain ⟨x, hx, hxu⟩ := hbu
  obtain ⟨y, hy, hyv⟩ := hbv
  refine ⟨x, hx, y, hy, fun i hi => ?_⟩
  have hlt : μ i < μ L := hμ hi
  obtain ⟨-, h1⟩ := h.i1 i hi
  have h2 := h.i2 i hi (by omega)
  rw [hxu (μ i) (by omega), hxu (μ i + 1) (by omega), hyv i hi]
  exact ⟨h1, h2⟩

end BigSets

section Walks

open SimpleGraph

/-- A walk that is not a path contains a nonempty closed subwalk. -/
theorem exists_closed_subwalk {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (hp : ¬ p.IsPath) :
    ∃ (u : V) (p₁ : G.Walk a u) (c : G.Walk u u) (p₂ : G.Walk u b),
      p = (p₁.append c).append p₂ ∧ 0 < c.length := by
  classical
  induction p with
  | nil => exact absurd Walk.IsPath.nil hp
  | @cons x y z hadj q ih =>
    by_cases hq : q.IsPath
    · have ha : x ∈ q.support := by
        by_contra ha
        exact hp ((Walk.cons_isPath_iff hadj q).2 ⟨hq, ha⟩)
      refine ⟨x, Walk.nil, Walk.cons hadj (q.takeUntil x ha), q.dropUntil x ha, ?_, ?_⟩
      · rw [Walk.nil_append, Walk.cons_append, Walk.take_spec]
      · rw [Walk.length_cons]; omega
    · obtain ⟨u, p₁, c, p₂, hq', hc⟩ := ih hq
      refine ⟨u, Walk.cons hadj p₁, c, p₂, ?_, hc⟩
      rw [hq', Walk.cons_append, Walk.cons_append]

/-- In a finite graph, if every closed walk of length at most the number of vertices is even,
then every closed walk is even. -/
theorem even_length_of_forall_short {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : ∀ (v : V) (p : G.Walk v v), p.length ≤ Nat.card V → Even p.length) :
    ∀ (n : ℕ) (v : V) (p : G.Walk v v), p.length = n → Even p.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v p hp
    by_cases hle : p.length ≤ Nat.card V
    · exact h v p hle
    · rw [not_le] at hle
      cases p with
      | nil => simp at hle
      | cons hadj q =>
        have hq : ¬ q.IsPath := fun hpath => by
          have h1 := hpath.length_lt_natCard
          rw [Walk.length_cons] at hle
          omega
        obtain ⟨u, p₁, c, p₂, rfl, hc⟩ := exists_closed_subwalk q hq
        simp only [Walk.length_cons, Walk.length_append] at hp
        have h1 : Even c.length := ih c.length (by omega) u c rfl
        have h2 : Even (Walk.cons hadj (p₁.append p₂)).length :=
          ih _ (by simp only [Walk.length_cons, Walk.length_append]; omega) v _ rfl
        simp only [Walk.length_cons, Walk.length_append] at h2 ⊢
        have e : p₁.length + c.length + p₂.length + 1 = (p₁.length + p₂.length + 1) + c.length := by
          omega
        rw [e]
        exact h2.add h1

/-- A finite graph without odd closed walks of length at most its number of vertices is
bipartite. -/
theorem isBipartite_of_forall_short {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : ∀ (v : V) (p : G.Walk v v), p.length ≤ Nat.card V → Even p.length) : G.IsBipartite :=
  isBipartite_iff_forall_walk_even_length.2 fun v p =>
    even_length_of_forall_short h p.length v p rfl

end Walks

section Graph

/-- The lag: `0` at `0`, and `2 ^ k` on the window `[64 ^ k, 64 ^ (k + 1))`. -/
def lam (i : ℕ) : ℕ := if i = 0 then 0 else 2 ^ Nat.log 64 i

/-- `mu i = i + lam i`. -/
def mu (i : ℕ) : ℕ := i + lam i

lemma mu_zero : mu 0 = 0 := by simp [mu, lam]

lemma lam_mono : Monotone lam := by
  intro i j hij
  unfold lam
  by_cases hi : i = 0
  · rw [ite_eq_left hi]; exact Nat.zero_le _
  · have hj : j ≠ 0 := by omega
    rw [ite_eq_right hi, ite_eq_right hj]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.log_mono_right hij)

lemma mu_strictMono : StrictMono mu := by
  intro i j hij
  have h := lam_mono hij.le
  unfold mu
  omega

lemma mu_window {K i : ℕ} (h1 : 64 ^ K ≤ i) (h2 : i < 64 ^ (K + 1)) : mu i = i + 2 ^ K := by
  have hpos : 0 < 64 ^ K := by positivity
  have hi : i ≠ 0 := by omega
  unfold mu lam
  rw [ite_eq_right hi, Nat.log_eq_of_pow_le_of_lt_pow h1 h2]

/-- The window `[64 ^ K, 64 ^ (K + 1))` is long enough for Lemma 1 with `s = 2 ^ K`. -/
lemma window_len (K : ℕ) : 64 ^ K + 4 * (2 ^ K + 1) ^ 2 ≤ 64 ^ (K + 1) := by
  have h64 : (64 : ℕ) ^ (K + 1) = 64 ^ K * 64 := pow_succ 64 K
  have h1 : (64 : ℕ) ^ K = (2 ^ K) ^ 6 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have ha : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  rw [h64, h1]
  generalize 2 ^ K = a at ha ⊢
  have h2 : a ^ 2 ≤ a ^ 6 := Nat.pow_le_pow_right ha (by norm_num)
  have h3 : a ≤ a ^ 2 := by nlinarith
  have h4 : (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 := by ring
  rw [h4]
  nlinarith

variable {Ω : Type*} [LinearOrder Ω]

/-- The class-`k` relation `x →ₖ y`. -/
def R (k : ℕ) (x y : ℕ → Ω) : Prop :=
  ∀ i < 64 ^ (k + 1), x (mu i) < y i ∧ y i < x (mu i + 1)

lemma R.lt_zero {k : ℕ} {x y : ℕ → Ω} (h : R k x y) : x 0 < y 0 := by
  have h0 := (h 0 (by positivity)).1
  rwa [mu_zero] at h0

lemma R.step {k K : ℕ} {x y : ℕ → Ω} (h : R k x y) (hK : K ≤ k) :
    Step (64 ^ K) (64 ^ (K + 1)) (2 ^ K) x y := by
  intro i h1 h2
  have h3 : i < 64 ^ (k + 1) :=
    lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h4 := h i h3
  rwa [mu_window h1 h2] at h4

/-- Vertices: a sequence `y` together with a labelling of the sequences of lower level. -/
abbrev Vtx (Ω : Type*) [LinearOrder Ω] : Type _ :=
  Σ y : ℕ → Ω, ({x : ℕ → Ω // x 0 < y 0} → ℕ)

open Classical in
/-- The `k`-parent of a vertex, if it has one. -/
noncomputable def par (k : ℕ) (v : Vtx Ω) : Option (Vtx Ω) :=
  if h : ∃ x : {x : ℕ → Ω // x 0 < v.1 0}, v.2 x = k ∧ R k x.1 v.1 then
    some ⟨(Classical.choose h).1, fun z => v.2 ⟨z.1, z.2.trans (Classical.choose h).2⟩⟩
  else none

lemma par_spec {k : ℕ} {v w : Vtx Ω} (h : par k v = some w) :
    ∃ hlt : w.1 0 < v.1 0, v.2 ⟨w.1, hlt⟩ = k ∧ R k w.1 v.1 ∧
      w = ⟨w.1, fun z => v.2 ⟨z.1, z.2.trans hlt⟩⟩ := by
  unfold par at h
  by_cases hx : ∃ x : {x : ℕ → Ω // x 0 < v.1 0}, v.2 x = k ∧ R k x.1 v.1
  · rw [dite_eq_left hx] at h
    obtain rfl := Option.some.inj h
    exact ⟨(Classical.choose hx).2, (Classical.choose_spec hx).1,
      (Classical.choose_spec hx).2, rfl⟩
  · rw [dite_eq_right hx] at h
    exact absurd h (by simp)

lemma par_exists {k : ℕ} {v : Vtx Ω} (x : ℕ → Ω) (hlt : x 0 < v.1 0)
    (hx : v.2 ⟨x, hlt⟩ = k) (hR : R k x v.1) : ∃ w, par k v = some w := by
  have h : ∃ x : {x : ℕ → Ω // x 0 < v.1 0}, v.2 x = k ∧ R k x.1 v.1 := ⟨⟨x, hlt⟩, hx, hR⟩
  unfold par
  exact ⟨_, dite_eq_left h⟩

/-- The graph: every vertex is joined to its `k`-parents, for all `k`. -/
noncomputable def Gr (Ω : Type*) [LinearOrder Ω] : SimpleGraph (Vtx Ω) where
  Adj v w := ∃ k, par k v = some w ∨ par k w = some v
  symm := ⟨by
    rintro v w ⟨k, h⟩
    exact ⟨k, h.symm⟩⟩
  loopless := ⟨by
    rintro v ⟨k, h⟩
    obtain ⟨hlt, -⟩ := par_spec (h.elim id id)
    exact lt_irrefl _ hlt⟩

lemma adj_iff {v w : Vtx Ω} :
    (Gr Ω).Adj v w ↔ ∃ k, par k v = some w ∨ par k w = some v := Iff.rfl

lemma level_ne_of_adj {v w : Vtx Ω} (h : (Gr Ω).Adj v w) : v.1 0 ≠ w.1 0 := by
  obtain ⟨k, h | h⟩ := adj_iff.1 h
  · obtain ⟨hlt, -⟩ := par_spec h
    exact hlt.ne'
  · obtain ⟨hlt, -⟩ := par_spec h
    exact hlt.ne

/-- **Proposition 7.** Colouring by levels. -/
theorem chromaticCardinal_le (Ω : Type) [LinearOrder Ω] :
    (Gr Ω).chromaticCardinal ≤ Cardinal.mk Ω :=
  csInf_le (OrderBot.bddBelow _)
    ⟨Ω, rfl, ⟨SimpleGraph.Coloring.mk (fun v => v.1 0) (fun h => level_ne_of_adj h)⟩⟩

/-- The colouring of sequences induced by a map on the vertices. -/
noncomputable def rho [WellFoundedLT Ω] (c : Vtx Ω → ℕ) : (ℕ → Ω) → ℕ :=
  (InvImage.wf (fun y : ℕ → Ω => y 0) wellFounded_lt).fix
    (fun y ih => c ⟨y, fun x => ih x.1 x.2⟩)

/-- The vertex attached to a sequence. -/
noncomputable def vtxOf [WellFoundedLT Ω] (c : Vtx Ω → ℕ) (y : ℕ → Ω) : Vtx Ω :=
  ⟨y, fun x => rho c x.1⟩

lemma rho_eq [WellFoundedLT Ω] (c : Vtx Ω → ℕ) (y : ℕ → Ω) : rho c y = c (vtxOf c y) := by
  unfold vtxOf rho
  exact WellFounded.fix_eq _ _ y

/-- **Proposition 8.** Every map from the vertices to `ℕ` is constant on some edge. -/
theorem exists_mono_edge [WellFoundedLT Ω] [Uncountable Ω]
    (hIic : ∀ β : Ω, (Set.Iic β).Countable) (c : Vtx Ω → ℕ) :
    ∃ v w, (Gr Ω).Adj v w ∧ c v = c w := by
  obtain ⟨a₀⟩ : Nonempty Ω := inferInstance
  obtain ⟨k, hk⟩ := exists_big (fun k => {x : ℕ → Ω | rho c x = k}) (fun x => ⟨rho c x, rfl⟩)
    (fun _ => a₀)
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_interleaved hIic _ mu mu_strictMono (64 ^ (k + 1))
    (fun _ => a₀) hk
  have hR : R k x y := hxy
  have h0 : x 0 < y 0 := hR.lt_zero
  have hx' : rho c x = k := hx
  have hy' : rho c y = k := hy
  obtain ⟨w, hw⟩ := par_exists (v := vtxOf c y) x h0 hx' hR
  obtain ⟨hlt, hτ, -, hw2⟩ := par_spec hw
  have hw3 : w = vtxOf c w.1 := hw2
  have hτ' : rho c w.1 = k := hτ
  refine ⟨vtxOf c y, w, adj_iff.2 ⟨k, Or.inl hw⟩, ?_⟩
  calc c (vtxOf c y) = rho c y := (rho_eq c y).symm
    _ = k := hy'
    _ = rho c w.1 := hτ'.symm
    _ = c (vtxOf c w.1) := rho_eq c w.1
    _ = c w := (congrArg c hw3).symm

/-- `G` is not countably colourable. -/
theorem aleph_one_le_chromaticCardinal (Ω : Type) [LinearOrder Ω] [WellFoundedLT Ω]
    [Uncountable Ω] (hIic : ∀ β : Ω, (Set.Iic β).Countable) :
    Cardinal.aleph 1 ≤ (Gr Ω).chromaticCardinal := by
  by_contra hlt
  rw [not_le, Cardinal.lt_aleph_one_iff] at hlt
  have hne : {κ : Cardinal | ∃ (C : Type) (_ : Cardinal.mk C = κ),
      Nonempty ((Gr Ω).Coloring C)}.Nonempty :=
    ⟨Cardinal.mk (Vtx Ω), Vtx Ω, rfl, ⟨SimpleGraph.Coloring.mk id fun h => (Gr Ω).ne_of_adj h⟩⟩
  obtain ⟨α, hα, ⟨col⟩⟩ := csInf_mem hne
  have hcount : Countable α := by
    rw [← Cardinal.mk_le_aleph0_iff, hα]
    exact hlt
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat α
  obtain ⟨v, w, hadj, hvw⟩ := exists_mono_edge hIic (fun v => f (col v))
  exact col.valid hadj (hf hvw)

/-- The edges of classes `< K` inside a subgraph. -/
noncomputable def lowEdges (A : (Gr Ω).Subgraph) (K : ℕ) : Set (Sym2 (Vtx Ω)) :=
  {e | e ∈ A.edgeSet ∧ ∃ k < K, ∃ v w, e = s(v, w) ∧ par k v = some w}

lemma mem_lowEdges {A : (Gr Ω).Subgraph} {K : ℕ} {e : Sym2 (Vtx Ω)} :
    e ∈ lowEdges A K ↔
      e ∈ A.edgeSet ∧ ∃ k < K, ∃ v w, e = s(v, w) ∧ par k v = some w := Iff.rfl

/-- The edge from a vertex to its `k`-parent (a loop if there is none). -/
noncomputable def edgeOf (p : ℕ × Vtx Ω) : Sym2 (Vtx Ω) := s(p.2, (par p.1 p.2).getD p.2)

/-- **Lemma 4.** At most `K * n` edges of classes `< K` lie inside `n` vertices. -/
lemma ncard_lowEdges_le (A : (Gr Ω).Subgraph) (hfin : A.verts.Finite) (K : ℕ) :
    (lowEdges A K).ncard ≤ K * A.verts.ncard := by
  classical
  have hsub : lowEdges A K ⊆ ↑((Finset.range K ×ˢ hfin.toFinset).image edgeOf) := by
    intro e he
    obtain ⟨he, k, hk, v, w, rfl, hpar⟩ := mem_lowEdges.1 he
    rw [Finset.coe_image]
    refine ⟨(k, v), ?_, ?_⟩
    · exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_range.2 hk,
        hfin.mem_toFinset.2 (A.edge_vert (SimpleGraph.Subgraph.mem_edgeSet.1 he))⟩)
    · show s(v, (par k v).getD v) = s(v, w)
      exact congrArg (fun o : Option (Vtx Ω) => s(v, o.getD v)) hpar
  calc (lowEdges A K).ncard
      ≤ (↑((Finset.range K ×ˢ hfin.toFinset).image edgeOf) : Set (Sym2 (Vtx Ω))).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((Finset.range K ×ˢ hfin.toFinset).image edgeOf).card := Set.ncard_coe_finset _
    _ ≤ (Finset.range K ×ˢ hfin.toFinset).card := Finset.card_image_le
    _ = K * A.verts.ncard := by
        rw [Finset.card_product, Finset.card_range, Set.ncard_eq_toFinset_card _ hfin]

/-- **Lemma 5 + Proposition 6 (bipartite part).** After deleting the classes `< K`, a subgraph
with at most `2 * 2 ^ K + 1` vertices is bipartite. -/
lemma isBipartite_deleteEdges_lowEdges (A : (Gr Ω).Subgraph) (hfin : A.verts.Finite) (K : ℕ)
    (hn : A.verts.ncard ≤ 2 * 2 ^ K + 1) :
    (A.deleteEdges (lowEdges A K)).coe.IsBipartite := by
  have : Finite (A.deleteEdges (lowEdges A K)).verts := hfin.to_subtype
  apply isBipartite_of_forall_short
  intro v p hlen
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have hcardV : Nat.card (A.deleteEdges (lowEdges A K)).verts = A.verts.ncard :=
    Nat.card_coe_set_eq A.verts
  have key : 2 * 2 ^ K + 1 < p.length := by
    refine odd_closed_walk_long (window_len K) (fun t => (p.getVert t).1.1) ?_ ?_ hodd
    · show (p.getVert p.length).1.1 = (p.getVert 0).1.1
      rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    · intro t ht
      have hadj := p.adj_getVert_succ ht
      have hadj' : (A.deleteEdges (lowEdges A K)).Adj (p.getVert t).1 (p.getVert (t + 1)).1 :=
        hadj
      rw [SimpleGraph.Subgraph.deleteEdges_adj] at hadj'
      obtain ⟨hA, hnD⟩ := hadj'
      obtain ⟨k, hk⟩ := adj_iff.1 (A.adj_sub hA)
      have hKk : K ≤ k := by
        by_contra hlt
        rw [not_le] at hlt
        apply hnD
        refine mem_lowEdges.2 ⟨SimpleGraph.Subgraph.mem_edgeSet.2 hA, k, hlt, ?_⟩
        rcases hk with hk | hk
        · exact ⟨_, _, rfl, hk⟩
        · exact ⟨_, _, Sym2.eq_swap, hk⟩
      rcases hk with hk | hk
      · obtain ⟨-, -, hR, -⟩ := par_spec hk
        exact Or.inr (hR.step hKk)
      · obtain ⟨-, -, hR, -⟩ := par_spec hk
        exact Or.inl (hR.step hKk)
  rw [hcardV] at hlen
  omega

/-- **Proposition 6.** -/
theorem minEdgeDist_le (A : (Gr Ω).Subgraph) (hfin : A.verts.Finite) (K : ℕ)
    (hn : A.verts.ncard ≤ 2 * 2 ^ K + 1) :
    SimpleGraph.minEdgeDistToBipartite A ≤ K * A.verts.ncard := by
  have hmem : (lowEdges A K).ncard ∈ SimpleGraph.edgeDistancesToBipartite A := by
    unfold SimpleGraph.edgeDistancesToBipartite
    exact ⟨lowEdges A K, fun e he => (mem_lowEdges.1 he).1,
      isBipartite_deleteEdges_lowEdges A hfin K hn, rfl⟩
  calc SimpleGraph.minEdgeDistToBipartite A ≤ (lowEdges A K).ncard := Nat.sInf_le hmem
    _ ≤ K * A.verts.ncard := ncard_lowEdges_le A hfin K

/-- **Theorem 1 (finite part).** `h_G(n) ≤ ⌊log₂ n⌋ · n`. -/
theorem maxDist_le (n : ℕ) :
    (Gr Ω).maxSubgraphEdgeDistToBipartite n ≤ Nat.log 2 n * n := by
  show sSup (SimpleGraph.subgraphEdgeDistsToBipartite (Gr Ω) n) ≤ Nat.log 2 n * n
  apply csSup_le'
  rw [mem_upperBounds]
  intro m hm
  obtain ⟨A, hA, hfin, rfl⟩ := hm
  have hlog : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hpow : 2 ^ (Nat.log 2 n + 1) = 2 ^ Nat.log 2 n * 2 := pow_succ 2 _
  have h := minEdgeDist_le A hfin (Nat.log 2 n) (by rw [hA]; omega)
  rwa [hA] at h

end Graph

section Asymptotics

open Filter Asymptotics

/-- A function bounded by `⌊log₂ n⌋ · n` is `O(n ^ (1 + ε))` for every `ε > 0`. -/
theorem isBigO_of_le_log_mul (h : ℕ → ℕ) (hh : ∀ n, h n ≤ Nat.log 2 n * n) (ε : ℝ) (hε : 0 < ε) :
    (fun n : ℕ => (h n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 + ε)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine IsBigO.of_bound (1 / (ε * Real.log 2)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)]
  have h1 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have h2n : ((2 : ℝ)) ^ Nat.log 2 n ≤ n := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have h3 : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log n :=
      Real.log_le_log (by positivity) h2n
    rwa [Real.log_pow] at h3
  have h2 : Real.log n ≤ (n : ℝ) ^ ε / ε := Real.log_le_rpow_div hn0.le hε
  have h3 : (Nat.log 2 n : ℝ) ≤ (n : ℝ) ^ ε / (ε * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc (Nat.log 2 n : ℝ) * (ε * Real.log 2) = ε * ((Nat.log 2 n : ℝ) * Real.log 2) := by ring
      _ ≤ ε * ((n : ℝ) ^ ε / ε) := by
          apply mul_le_mul_of_nonneg_left (h1.trans h2) hε.le
      _ = (n : ℝ) ^ ε := by field_simp
  calc (h n : ℝ) ≤ ((Nat.log 2 n * n : ℕ) : ℝ) := by exact_mod_cast hh n
    _ = (Nat.log 2 n : ℝ) * n := by push_cast; ring
    _ ≤ (n : ℝ) ^ ε / (ε * Real.log 2) * n := by
        apply mul_le_mul_of_nonneg_right h3 hn0.le
    _ = 1 / (ε * Real.log 2) * (n : ℝ) ^ (1 + ε) := by
        rw [Real.rpow_add hn0, Real.rpow_one]; ring

end Asymptotics

section Omega1

open Cardinal

/-- The countable ordinals, as a type in the lowest universe. -/
abbrev Om : Type := (Cardinal.aleph 1).ord.ToType

theorem mk_Om : Cardinal.mk Om = Cardinal.aleph 1 := Cardinal.mk_ord_toType _

instance uncountable_Om : Uncountable Om := by
  rw [← Cardinal.aleph0_lt_mk_iff, mk_Om]
  exact Cardinal.aleph0_lt_aleph_one

theorem countable_Iic_Om (β : Om) : (Set.Iic β).Countable := by
  have h1 : (Ordinal.typein (α := Om) (· < ·) β).card < Cardinal.aleph 1 :=
    Cardinal.lt_ord.1 (Ordinal.typein_lt_self β)
  have h1' : Cardinal.mk {y : Om // y < β} < Cardinal.aleph 1 := h1
  have h2 : (Set.Iio β).Countable := by
    rw [← Set.countable_coe_iff, ← Cardinal.mk_le_aleph0_iff]
    exact Cardinal.lt_aleph_one_iff.1 h1'
  rw [← Set.insert_Iio]
  exact h2.insert β

end Omega1

section Main

open Filter Asymptotics
open scoped Cardinal

/-- **Erdős Problem 111, uniform variant** (`Erdos111.erdos_111.variants.one_add_eps` in
Formal Conjectures): one graph of chromatic number `ℵ₁` whose `n`-vertex subgraphs are within
`O(n ^ (1 + ε))` edges of bipartite, for every `ε > 0` at once. -/
theorem one_graph_for_all_eps :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ ε : ℝ, 0 < ε →
        (fun n : ℕ => (G.maxSubgraphEdgeDistToBipartite n : ℝ)) =O[atTop]
          (fun n : ℕ => (n : ℝ) ^ (1 + ε)) := by
  refine ⟨Vtx Om, Gr Om, le_antisymm ?_ ?_, fun ε hε => ?_⟩
  · exact (chromaticCardinal_le Om).trans_eq mk_Om
  · exact aleph_one_le_chromaticCardinal Om countable_Iic_Om
  · exact isBigO_of_le_log_mul (fun n => (Gr Om).maxSubgraphEdgeDistToBipartite n)
      (fun n => maxDist_le n) ε hε

/-- The explicit bound: every subgraph on `n` vertices is within `⌊log₂ n⌋ · n` edges of
bipartite. -/
theorem explicit_bound (n : ℕ) :
    (Gr Om).maxSubgraphEdgeDistToBipartite n ≤ Nat.log 2 n * n := maxDist_le n

end Main

end Erdos111U

/-- The statement of `Erdos111.erdos_111.variants.one_add_eps` in Formal Conjectures, verbatim
(`type_of%` reads the type of that declaration). -/
theorem erdos_111_one_add_eps : type_of% @Erdos111.erdos_111.variants.one_add_eps :=
  Erdos111U.one_graph_for_all_eps

#print axioms erdos_111_one_add_eps

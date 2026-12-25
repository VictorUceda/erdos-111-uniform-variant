# Checking the formal proof

`Erdos111Uniform.lean` is a single Lean 4 file. It imports the Formal Conjectures file
`FormalConjectures/ErdosProblems/111.lean`, develops the proof in the namespace `Erdos111U`, and ends with

```lean
theorem erdos_111_one_add_eps : type_of% @Erdos111.erdos_111.variants.one_add_eps :=
  Erdos111U.one_graph_for_all_eps

#print axioms erdos_111_one_add_eps
```

`type_of%` reads the type of the declaration `Erdos111.erdos_111.variants.one_add_eps` from the Formal
Conjectures file (where it is stated with `sorry`), so the statement proved here is theirs, not a copy.
Only the *type* of that declaration is used; if its `sorry` were used, `sorryAx` would show up in the list
of axioms.

## Steps

```bash
git clone https://github.com/google-deepmind/formal-conjectures
cd formal-conjectures
git checkout 39b095d957d78a0c37d5259900d3855e7f352563     # commit used here; toolchain leanprover/lean4:v4.36.0
lake exe cache get                                         # prebuilt Mathlib
lake build "FormalConjectures.ErdosProblems.«111»"
lake env lean /path/to/Erdos111Uniform.lean
```

Expected output of the last command, and nothing else (no errors, no warnings):

```
'erdos_111_one_add_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
```

It takes about two minutes, most of it loading Mathlib.

## What was run

On 25 December 2026 the file with SHA-256
`4b8d84f737d846b81ac6044eb2bffbcc915c49666252888def0fa466651803b0` was checked as above (macOS, Lean
4.36.0, Formal Conjectures at `39b095d`), with exactly that output. The file contains no `sorry`, no
`axiom`, no `native_decide` and no `unsafe` code.

The statement at that commit of Formal Conjectures:

```lean
@[category research open, question, AMS 5]
theorem erdos_111.variants.one_add_eps :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ ε : ℝ, 0 < ε →
        (fun n : ℕ => (G.maxSubgraphEdgeDistToBipartite n : ℝ)) =O[atTop]
          (fun n : ℕ => (n : ℝ) ^ (1 + ε)) := by
  sorry
```

## Map of the file

| Declarations | Content |
| --- | --- |
| `Step` … `odd_closed_walk_long` | Lemma 1: closed walks of odd length made of `s`-steps are long |
| `Big` … `exists_interleaved` | Lemmas 2 and 3: the pigeonhole principle for sequences of countable ordinals |
| `exists_closed_subwalk` … `isBipartite_of_forall_short` | a finite graph with no short odd closed walk is bipartite |
| `lam`, `mu`, `R`, `Vtx`, `par`, `Gr` | the lag, the class relations and the graph |
| `chromaticCardinal_le`, `exists_mono_edge`, `aleph_one_le_chromaticCardinal` | χ(G) = ℵ₁ |
| `ncard_lowEdges_le`, `isBipartite_deleteEdges_lowEdges`, `minEdgeDist_le`, `maxDist_le` | h_G(n) ≤ ⌊log₂ n⌋·n |
| `isBigO_of_le_log_mul`, `Om`, `countable_Iic_Om` | the asymptotic step and the type of countable ordinals |
| `one_graph_for_all_eps`, `erdos_111_one_add_eps` | the theorem |

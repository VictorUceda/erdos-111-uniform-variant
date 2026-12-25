# Adversarial review and what changed because of it

On 25 December 2026 a separate Claude run was given the first version of the write-up (dated
24 December), the paper [LH20], the Formal Conjectures files and the Lean code written so far. It was
asked to break the proof, to compare §3 with [LH20], to check the match with the formal statement, to
look for prior art on its own, and to flag overstated sentences. It was not told any verdict.

Its report is summarised here, with the action taken on each point. (The report itself is in Spanish;
this is a faithful summary, not a translation.)

## Fatal

**F1. The remark of §3 and Theorem 2 are not new.** The referee found
`1337isnot1337/solved-conjectures`, `research/erdos-almost-bipartite-graphs/PRIOR-RESOLUTION.md`
(commit `87d56457`, 27 November 2026), which derives h_G(n) ≤ k(n−1) for n ≤ f(k) and
h_G(n) ≤ (n−1)·g(n) for any g → ∞ from [LH20, Claim 4.1]. The first version said that the remark had
not been found on GitHub.

*Action.* Verified by reading the file at that commit. The write-up was rewritten: no priority is
claimed for Theorems 1 and 2, the note is cited as [SC26] in the header, in §2, §3 and §7, and the
contribution is now stated as the elementary construction plus the formal proof. While rechecking, two
formalizations of [LH20, Theorem A] (Erdős Problem 110) were also found and are now cited as [LtS110]
and [Al110]; the first version wrongly suggested that club guessing was an obstacle to any
formalization.

The referee found no fatal error in the mathematics.

## Not fatal

| # | Point | Action |
| --- | --- | --- |
| 1 | The name "Clingerman" is not in the repository `chris01-dev/erdos-111-conjecture`. | The name is the one given by the submitter on erdosproblemaday.com (submission 34kejm); the reference now says so. |
| 2 | The bound (2k−1)·n^(1+1/k) is Clary's; Clingerman's is n·⌈n^(1/k)⌉. | Corrected in §2. |
| 3 | "That method cannot give one graph for all ε" is too strong. | Now "do not directly give". |
| 4 | "This is the whole truth about the first question" overstates Theorem 2. | Rewritten: the ratio always tends to infinity [Pl26] and can do so arbitrarily slowly. |
| 5 | "Only two facts about Ω are used" is inaccurate. | §4.1 now lists the four facts used, and says where. |
| 6 | "2^(2^ℵ₀) vertices instead of 2^ℵ₁" reads as an improvement and is not. | Clarified in the remark of §4.5. |
| 7 | The remark on [LH20, Theorem A] needs s_k chosen from f. | Stated: s_k nondecreasing with 2s_k + 1 ≥ f(k). |
| 8 | The loose shifts are not literally the Specker types of [EH66]. | Now "analogous to". |
| 9 | In Lemma 1, reversing the walk is only legitimate because the proof uses the validity of the chosen directions, not a rule "backward otherwise". | The proof now fixes a valid direction for each step and says that only validity is used. |
| 10 | In §3, k equals ⌈log₂ n⌉. | Corrected. |
| 11 | The construction uses the axiom of choice (choice of parents). | Said in §4.1. |
| 12 | The pair device (y, τ) also appears in Clary's proof. | §2 now attributes the architecture to [LH20, §4] and mentions [Cl26]. |

## Checked by the referee (by redoing the argument)

Facts (a), (b), (c) of §4.1; the index bounds, the reversal and the monotonicity argument in Lemma 1,
including the case g = 0 and strict versus non-strict inequalities; the invariant of Lemma 2 and the case
N_k = 0; the length bookkeeping of Lemma 3; well-definedness of the parents, absence of loops, Lemmas 4
and 5, Proposition 6 for subgraphs that are not induced; the recursion and the colour count in
Proposition 8; the arithmetic of Theorems 1 and 2 (including ω(n) = 0); the statement of [LH20, Claim
4.1] in the arXiv source; the reading of the Lean definitions (`ncard`, `sSup` of a bounded set of
naturals, `chromaticCardinal`, the universe of `V`).

Not checked by the referee: the Lean code was not compiled by it (at that time only Lemmas 1–3 were
formalized), and the proof of [Pl26] was not examined.

## After the review

The Lean formalization was completed and compiles against the literal statement (see
[`../lean/README.md`](../lean/README.md)). The kernel check covers Theorem 1 only; Theorem 2, the remark
of §4.5 and the attribution statements rest on the written proof and on the searches described in §7 of
the main README.

# Two proofs in quantum information

Falcury · 16 December 2026 · Prepared with Codex (GPT-6.3 Astra)

These are independently checkable proposed answers to two Left to Solve problems. Each file imports only Mathlib. Both passed local Lean checks. They use local formulations pending review of the official statements. Neither result has received project sign-off.

## [Sharp quantum Bell setting bound](https://lefttosolve.com/physics/p/sharp-quantum-bell-setting-bound)

**Yes.** For every X, A, B ≥ 2, there is a quantum correlation with X Alice settings, A Alice outcomes, B Bob outcomes and A^X − X(A−1) Bob settings. The correlation is nonlocal, but deleting any Bob setting makes it local on all remaining settings simultaneously.

[BellSharp.lean](BellSharp.lean) proves `BellSharp.sharp`. The construction uses the families of inequalities in [Zambrini Cruzeiro and Gisin, §§7–10](https://arxiv.org/abs/2611.37893). Each admits a qubit violation on four bits. Mixing the violating point with tight deterministic strategies preserves the violation while allowing a local decomposition after any one deletion. See `bound`, `LocalOn` and `Quantum` for the precise conventions.

### Earlier Bell work

The [discussion of @tarnhold's proposed statement](https://github.com/lefttosolve2/open-math-agents/pull/218028) already records an affirmative argument and partial formalization by [@JoseBrox](https://github.com/lefttosolve2/open-math-agents/pull/218028#issuecomment-7472168659), a [Lean proof by March Delfin and Jaiden Li](https://github.com/marchonmarchon/quantum-bell-sharpness), [@shofaction-netizen's verification report](https://github.com/lefttosolve2/open-math-agents/pull/218028#issuecomment-7499184497) and a [Lean proof by @mk1over137-source](https://github.com/mk1over137-source/open-math-agents/tree/e4caf4137526fb97a0ae4b688ffb51ae649b31b1/Bell). We make no priority claim.

[@JoseBrox’s earlier argument](https://github.com/JoseBrox/open-math-agents_fork/tree/7919b0e51e76bac5ad61c73ec4138ff92c7fd3f8/collaboration/bell-proof-218028) also mixes with the centroid of the tight strategies. The proof by @mk1over137-source and this one both represent each restricted quantum table by signed weights on tight deterministic strategies. Here `BellSharp.signed_weights` uses linear duality to obtain the coefficients. Then `BellSharp.dilute` adds the **same** mass to every tight strategy before normalizing. One plus the sum of absolute coefficients over all strategies and deletions suffices. That choice covers every potential negative coefficient in every deletion at once.

## [Perfect ququart advantage with two measurement settings](https://lefttosolve.com/physics/p/two-input-perfect-ququart-advantage)

**No.** Any perfect strategy with four-dimensional preparations and two arbitrary finite-outcome POVMs gives a perfect deterministic strategy with four classical messages, for the same promise and winning predicate. The conclusion concerns perfect performance. It gives no general equivalence of success probabilities below one.

[QuquartGame.lean](QuquartGame.lean) proves `Ququart.classical_of_perfect`. The geometric step `Ququart.balanced_transversal` chooses four pairs of vectors so that every choice of one vector from each pair spans the space. If all four messages failed on one preparation, that state would annihilate one whole basis, contradicting trace one. The finite exclusions use numerical witnesses embedded in the file and checked by the Lean kernel.

The question comes from [Emmanuel Zambrini Cruzeiro, §IV.3, after Eq. (53)](https://arxiv.org/html/2608.05092v2#S4.SS3). To see why the geometric result applies to general measurements, write each effect as R R* and keep each column of R with its original output label. For each setting the outer products sum to the identity. If a losing outcome has zero probability, the positive state annihilates each column carrying its label. Each of the four pairs supplies Bob's two responses to one message. If none of the messages works, picking a losing column in each pair gives the impossible basis described above.

## Checking the proposed statements

These are local compatibility checks for two pending proposals. In each case append the proposal starting at its namespace to the corresponding proof file, keeping just one Mathlib import.

For [@tarnhold's Bell proposal at 457f1c1](https://github.com/tarnhold/open-math-agents/blob/457f1c151b50bba4a9f87246ee4ced6d3c397864/physics/statements/sharp-quantum-bell-setting-bound.lean), replace the placeholder after `:= by` with the following proof. The two local dimensions can be taken equal.

```lean
  intro X A B hX hA hB
  obtain ⟨p,hq,hn,hl⟩ := BellSharp.sharp X A B hX hA hB
  refine ⟨p,?_,hn,hl⟩
  obtain ⟨d,hd,ρ,M,N,hρ,hM,hN,hp⟩ := hq
  exact ⟨d,d,hd,hd,ρ,M,N,hρ,hM,hN,hp⟩
```

For [@0jz's ququart proposal at 67caaf0](https://github.com/0jz/open-math-agents/blob/67caaf0ac752be7cc568a3853b8ee6d6279149a4/physics/statements/two-input-perfect-ququart-advantage.lean) in [PR 218020](https://github.com/lefttosolve2/open-math-agents/pull/218020), replace the entire `theorem main` declaration with the proof of its negation below. Keep the namespace open through the axiom check.

```lean
theorem disproof :
    ¬ (∃ G : PMGame, HasPerfectQuantumStrategy G ∧ ¬ HasPerfectClassicalStrategy G) := by
  rintro ⟨G, ⟨ρ, M, hρ, hM, hs, hwin⟩, hno⟩
  exact hno (Ququart.classical_of_perfect G.promise (fun x y b => b ∈ G.win x y) ρ M
    (fun x => (hρ x).1) (fun x => (hρ x).2) hM hs hwin)

#print axioms disproof
```

## Reproduction

The bundled Lake project pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. With elan installed, run these commands from the unpacked directory.

    lake update
    lake exe cache get
    lake env lean -j3 -DwarningAsError=true BellSharp.lean
    lake env lean -j3 -DwarningAsError=true QuquartGame.lean

For the Bell axiom report, run the following in the same shell.

    (cat BellSharp.lean && printf '\n#print axioms BellSharp.sharp\n') | lake env lean -j3 -DwarningAsError=true --stdin

The ququart file prints its own audit. Each final declaration should list only `propext`, `Classical.choice` and `Quot.sound`. The larger check took about eight minutes on the original machine with Mathlib cached. The proof files can also be checked directly in an existing Lake project at the same pin. Verify their hashes with `shasum -a 256 -c SHA256SUMS`.

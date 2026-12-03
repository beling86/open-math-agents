import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R1

/-!
# Erdős 366 — weaker, step R1.H1: bounded absence certificate

`H1 := ∃ n, 0 < n ∧ n ≤ 100000 ∧ Nat.Full 3 n ∧ Nat.Full 3 (n + 1)`.
`Nat.Full k n` unfolds definitionally to `∀ p ∈ n.primeFactors, p^k ∣ n`
over the `BDD`-based `Nat.primeFactors` (a structural `fold` — no
`Nat.minFacList` recursion on a symbolic `n`), so `decide` certifies the
finite search in the kernel: no positive `n ≤ 100000` is `3`-full
together with `n + 1` (cf. OEIS A060355: no consecutive cubeful pair
below `10^22`).
-/

/-- Kernel-certified finite search: no `n < 100001` satisfies `H1`'s body
(`decide` evaluates the `BDD.fold`-based membership at each `n`). -/
theorem no_pair : ∀ n ∈ Finset.range 100001,
    ¬ (0 < n ∧ n ≤ 100000 ∧ Nat.Full 3 n ∧ Nat.Full 3 (n + 1)) := by
  decide

/-- No positive `n ≤ 100000` has both `n` and `n + 1` `3`-full:
the kernel-certified refutation of `H1`. -/
theorem OMA.disproof : ¬ (OMA.R_Erdos366_erdos_366_variants_weaker_R1.H1) := by
  rintro ⟨n, hn0, hnN, h1, h2⟩
  exact no_pair n (Finset.mem_range.mpr (Nat.lt_succ_of_le hnN)) ⟨hn0, hnN, h1, h2⟩

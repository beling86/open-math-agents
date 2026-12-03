# Kernel-verified disproof of step R1.H1

Step `Erdos366.erdos_366.variants.weaker.R1.H1` claims

```
∃ n, 0 < n ∧ n ≤ 100000 ∧ Nat.Full 3 n ∧ Nat.Full 3 (n + 1)
```

This directory contains a kernel-checked disproof. No `native_decide`,
no `sorryAx`, and no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.

## Structure

- `OMAChunks/chunk0.lean` … `chunk99.lean`: 100 theorems, each covering
  1000 consecutive values of `n` (`chunk{c} : ∀ n, c*1000+1 ≤ n → n ≤ (c+1)*1000 →
  ¬(Nat.Full 3 n ∧ Nat.Full 3 (n+1))`). Each case uses an explicit prime
  witness `p` with `p ∣ m` and `¬ p^3 ∣ m`, and `Nat.Prime.mem_primeFactors`
  to refute `Nat.Full 3 m`.
- `final_disproof.lean`: combines the 100 chunk theorems into `OMA.disproof`.

## Reproducing

The chunk files must be placed in `.oma/formal-conjectures/OMAChunks/` (so
their module names `OMAChunks.chunkN` resolve), then:

```bash
cd .oma/formal-conjectures
# compile all 100 chunks (6 parallel jobs):
seq 0 99 | xargs -P 6 -I{} sh -c 'lake env lean -o OMAChunks/chunk{}.olean OMAChunks/chunk{}.lean'
# compile the final disproof:
LEAN_PATH=$PWD lake env lean final_disproof.lean
# axiom report:
#print axioms OMA.disproof
#   → 'OMA.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Note: a single-file version with all 100000 cases is kernel-valid but exceeds
the available RAM (~60 GB); splitting into 100 modules keeps each compile under
~8 GB and allows parallel compilation.

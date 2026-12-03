import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R1

/-! Kernel certificate for step R1.H1, chunk 29: no `n` in [29001, 30000]
has both `n` and `n + 1` 3-full. Each case uses an explicit prime witness. -/

lemma not_full29 (m p : Nat) (hp : Nat.Prime p) (hpd : p ∣ m)
    (hm0 : m ≠ 0) (hnot : ¬ p ^ 3 ∣ m) : ¬ Nat.Full 3 m := by
  intro hf
  exact hnot (hf p (Nat.Prime.mem_primeFactors hp hpd hm0))


theorem chunk29 : ∀ n, 29001 ≤ n → n ≤ 30000 → ¬ (Nat.Full 3 n ∧ Nat.Full 3 (n+1)) := by
  intro n hnlo hnhi
  interval_cases n
  · rintro ⟨h1, h2⟩
    exact not_full29 29001 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29002 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29003 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29004 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29005 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29006 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29007 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29008 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29009 29009 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29010 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29011 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29012 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29013 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29014 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29015 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29016 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29017 29017 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29018 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29019 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29020 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29021 29021 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29022 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29023 29023 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29024 907 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29025 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29026 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29027 29027 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29028 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29029 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29030 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29031 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29032 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29033 29033 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29034 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29035 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29036 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29037 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29038 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29039 71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29040 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29041 113 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29042 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29043 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29044 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29045 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29046 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29047 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29048 3631 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29049 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29050 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29051 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29052 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29053 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29054 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29055 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29056 227 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29057 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29058 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29059 29059 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29060 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29061 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29062 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29063 29063 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29064 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29065 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29066 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29067 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29068 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29069 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29070 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29071 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29072 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29073 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29074 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29075 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29076 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29077 29077 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29078 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29079 359 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29080 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29081 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29082 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29083 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29084 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29085 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29086 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29087 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29088 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29089 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29090 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29091 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29092 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29093 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29094 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29095 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29096 3637 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29097 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29098 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29099 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29100 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29101 29101 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29102 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29103 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29104 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29105 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29106 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29107 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29108 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29109 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29110 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29111 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29112 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29113 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29114 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29115 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29116 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29117 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29118 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29119 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29120 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29121 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29122 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29123 29123 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29124 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29125 233 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29126 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29127 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29128 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29129 29129 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29130 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29131 29131 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29132 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29133 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29134 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29135 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29136 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29137 29137 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29138 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29139 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29140 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29141 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29142 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29143 151 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29144 3643 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29145 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29146 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29147 29147 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29148 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29149 103 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29150 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29151 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29152 911 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29153 29153 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29154 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29155 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29156 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29157 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29158 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29159 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29160 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29161 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29162 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29163 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29164 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29165 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29166 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29167 29167 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29168 1823 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29169 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29170 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29171 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29172 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29173 29173 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29174 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29175 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29176 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29177 163 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29178 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29179 29179 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29180 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29181 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29182 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29183 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29184 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29185 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29186 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29187 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29188 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29189 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29190 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29191 29191 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29192 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29193 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29194 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29195 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29196 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29197 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29198 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29199 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29200 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29201 29201 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29202 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29203 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29204 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29205 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29206 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29207 29207 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29208 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29209 29209 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29210 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29211 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29212 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29213 131 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29214 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29215 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29216 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29217 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29218 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29219 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29220 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29221 29221 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29222 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29223 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29224 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29225 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29226 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29227 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29228 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29229 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29230 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29231 29231 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29232 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29233 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29234 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29235 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29236 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29237 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29238 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29239 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29240 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29241 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29242 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29243 29243 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29244 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29245 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29246 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29247 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29248 457 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29249 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29250 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29251 29251 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29252 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29253 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29254 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29255 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29256 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29257 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29258 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29259 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29260 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29261 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29262 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29263 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29264 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29265 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29266 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29267 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29268 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29269 29269 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29270 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29271 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29272 3659 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29273 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29274 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29275 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29276 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29277 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29278 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29279 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29280 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29281 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29282 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29283 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29284 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29285 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29286 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29287 29287 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29288 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29289 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29290 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29291 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29292 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29293 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29294 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29295 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29296 1831 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29297 29297 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29298 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29299 83 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29300 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29301 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29302 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29303 29303 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29304 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29305 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29306 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29307 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29308 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29309 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29310 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29311 29311 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29312 229 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29313 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29314 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29315 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29316 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29317 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29318 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29319 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29320 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29321 109 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29322 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29323 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29324 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29325 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29326 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29327 29327 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29328 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29329 139 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29330 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29331 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29332 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29333 29333 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29334 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29335 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29336 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29337 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29338 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29339 29339 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29340 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29341 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29342 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29343 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29344 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29345 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29346 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29347 29347 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29348 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29349 1087 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29350 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29351 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29352 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29353 149 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29354 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29355 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29356 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29357 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29358 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29359 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29360 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29361 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29362 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29363 29363 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29364 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29365 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29366 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29367 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29368 3671 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29369 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29370 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29371 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29372 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29373 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29374 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29375 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29376 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29377 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29378 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29379 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29380 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29381 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29382 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29383 29383 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29384 3673 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29385 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29386 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29387 29387 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29388 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29389 29389 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29390 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29391 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29392 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29393 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29394 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29395 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29396 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29397 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29398 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29399 29399 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29400 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29401 29401 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29402 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29403 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29404 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29405 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29406 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29407 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29408 919 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29409 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29410 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29411 29411 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29412 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29413 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29414 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29415 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29416 3677 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29417 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29418 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29419 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29420 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29421 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29422 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29423 29423 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29424 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29425 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29426 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29427 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29428 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29429 29429 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29430 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29431 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29432 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29433 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29434 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29435 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29436 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29437 29437 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29438 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29439 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29440 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29441 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29442 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29443 29443 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29444 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29445 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29446 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29447 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29448 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29449 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29450 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29451 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29452 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29453 29453 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29454 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29455 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29456 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29457 1091 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29458 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29459 89 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29460 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29461 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29462 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29463 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29464 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29465 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29466 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29467 79 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29468 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29469 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29470 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29471 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29472 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29473 29473 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29474 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29475 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29476 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29477 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29478 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29479 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29480 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29481 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29482 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29483 29483 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29484 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29485 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29486 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29487 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29488 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29489 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29490 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29491 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29492 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29493 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29494 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29495 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29496 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29497 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29498 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29499 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29500 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29501 29501 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29502 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29503 163 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29504 461 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29505 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29506 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29507 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29508 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29509 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29510 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29511 1093 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29512 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29513 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29514 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29515 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29516 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29517 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29518 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29519 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29520 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29521 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29522 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29523 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29524 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29525 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29526 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29527 29527 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29528 3691 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29529 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29530 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29531 29531 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29532 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29533 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29534 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29535 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29536 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29537 29537 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29538 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29539 109 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29540 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29541 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29542 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29543 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29544 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29545 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29546 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29547 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29548 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29549 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29550 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29551 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29552 1847 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29553 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29554 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29555 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29556 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29557 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29558 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29559 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29560 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29561 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29562 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29563 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29564 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29565 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29566 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29567 29567 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29568 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29569 29569 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29570 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29571 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29572 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29573 29573 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29574 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29575 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29576 3697 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29577 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29578 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29579 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29580 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29581 29581 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29582 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29583 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29584 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29585 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29586 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29587 29587 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29588 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29589 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29590 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29591 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29592 137 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29593 101 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29594 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29595 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29596 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29597 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29598 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29599 29599 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29600 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29601 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29602 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29603 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29604 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29605 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29606 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29607 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29608 3701 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29609 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29610 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29611 29611 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29612 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29613 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29614 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29615 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29616 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29617 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29618 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29619 1097 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29620 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29621 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29622 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29623 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29624 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29625 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29626 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29627 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29628 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29629 29629 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29630 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29631 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29632 463 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29633 29633 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29634 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29635 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29636 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29637 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29638 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29639 107 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29640 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29641 29641 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29642 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29643 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29644 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29645 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29646 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29647 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29648 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29649 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29650 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29651 149 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29652 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29653 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29654 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29655 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29656 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29657 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29658 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29659 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29660 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29661 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29662 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29663 29663 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29664 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29665 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29666 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29667 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29668 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29669 29669 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29670 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29671 29671 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29672 3709 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29673 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29674 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29675 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29676 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29677 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29678 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29679 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29680 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29681 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29682 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29683 29683 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29684 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29685 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29686 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29687 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29688 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29689 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29690 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29691 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29692 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29693 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29694 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29695 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29696 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29697 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29698 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29699 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29700 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29701 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29702 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29703 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29704 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29705 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29706 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29707 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29708 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29709 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29710 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29711 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29712 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29713 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29714 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29715 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29716 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29717 29717 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29718 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29719 113 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29720 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29721 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29722 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29723 29723 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29724 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29725 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29726 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29727 367 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29728 929 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29729 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29730 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29731 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29732 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29733 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29734 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29735 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29736 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29737 131 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29738 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29739 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29740 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29741 29741 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29742 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29743 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29744 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29745 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29746 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29747 151 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29748 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29749 71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29750 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29751 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29752 3719 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29753 29753 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29754 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29755 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29756 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29757 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29758 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29759 29759 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29760 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29761 29761 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29762 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29763 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29764 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29765 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29766 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29767 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29768 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29769 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29770 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29771 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29772 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29773 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29774 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29775 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29776 1861 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29777 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29778 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29779 97 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29780 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29781 1103 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29782 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29783 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29784 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29785 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29786 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29787 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29788 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29789 29789 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29790 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29792 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2
  · rintro ⟨h1, h2⟩
    exact not_full29 29792 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29793 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29794 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29795 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29796 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29797 83 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29798 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29799 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29800 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29801 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29802 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29803 29803 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29804 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29805 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29806 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29807 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29808 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29809 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29810 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29811 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29812 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29813 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29814 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29815 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29816 3727 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29817 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29818 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29819 29819 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29820 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29821 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29822 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29823 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29824 233 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29825 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29826 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29827 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29828 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29829 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29830 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29831 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29832 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29833 29833 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29834 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29835 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29836 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29837 29837 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29838 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29839 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29840 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29841 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29842 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29843 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29844 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29845 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29846 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29847 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29848 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29849 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29850 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29851 29851 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29852 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29853 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29854 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29855 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29856 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29857 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29858 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29859 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29860 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29861 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29862 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29863 29863 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29864 3733 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29865 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29866 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29867 29867 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29868 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29869 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29870 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29871 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29872 1867 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29873 29873 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29874 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29875 239 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29876 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29877 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29878 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29879 29879 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29880 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29881 29881 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29882 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29883 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29884 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29885 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29886 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29887 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29888 467 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29889 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29890 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29891 71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29892 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29893 167 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29894 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29895 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29896 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29897 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29898 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29899 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29900 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29901 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29902 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29903 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29904 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29905 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29906 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29907 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29908 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29909 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29910 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29911 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29912 3739 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29913 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29914 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29915 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29916 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29917 29917 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29918 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29919 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29920 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29921 29921 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29922 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29923 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29924 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29925 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29926 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29927 29927 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29928 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29929 173 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29930 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29931 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29932 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29933 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29934 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29935 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29936 1871 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29937 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29938 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29939 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29940 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29941 79 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29942 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29943 1109 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29944 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29945 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29946 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29947 29947 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29948 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29949 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29950 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29951 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29952 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29953 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29954 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29955 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29956 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29957 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29958 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29959 29959 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29960 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29961 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29962 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29963 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29964 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29965 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29966 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29967 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29968 1873 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29969 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29970 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29971 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29972 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29973 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29974 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29975 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29976 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29977 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29978 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29979 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29980 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29981 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29982 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29983 29983 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29984 937 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29985 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29986 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29987 157 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29988 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29989 29989 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29990 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29991 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29992 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29993 89 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29994 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29995 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29996 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29997 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29998 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 29999 131 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full29 30000 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1

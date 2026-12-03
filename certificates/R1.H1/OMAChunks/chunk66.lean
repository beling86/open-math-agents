import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R1

/-! Kernel certificate for step R1.H1, chunk 66: no `n` in [66001, 67000]
has both `n` and `n + 1` 3-full. Each case uses an explicit prime witness. -/

lemma not_full66 (m p : Nat) (hp : Nat.Prime p) (hpd : p ∣ m)
    (hm0 : m ≠ 0) (hnot : ¬ p ^ 3 ∣ m) : ¬ Nat.Full 3 m := by
  intro hf
  exact hnot (hf p (Nat.Prime.mem_primeFactors hp hpd hm0))


theorem chunk66 : ∀ n, 66001 ≤ n → n ≤ 67000 → ¬ (Nat.Full 3 n ∧ Nat.Full 3 (n+1)) := by
  intro n hnlo hnhi
  interval_cases n
  · rintro ⟨h1, h2⟩
    exact not_full66 66001 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66002 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66003 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66004 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66005 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66006 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66007 149 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66008 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66009 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66010 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66011 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66012 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66013 251 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66014 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66015 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66016 2063 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66017 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66018 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66019 107 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66020 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66021 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66022 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66023 103 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66024 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66025 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66026 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66027 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66028 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66029 66029 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66030 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66031 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66032 4127 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66033 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66034 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66035 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66036 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66037 66037 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66038 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66039 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66040 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66041 66041 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66042 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66043 211 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66044 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66045 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66046 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66047 66047 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66048 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66049 257 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66050 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66051 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66052 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66053 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66054 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66055 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66056 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66057 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66058 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66059 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66060 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66061 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66062 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66063 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66064 4129 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66065 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66066 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66067 66067 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66068 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66069 2447 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66070 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66071 66071 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66072 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66073 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66074 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66075 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66076 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66077 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66078 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66079 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66080 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66081 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66082 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66083 66083 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66084 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66085 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66086 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66087 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66088 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66089 66089 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66090 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66091 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66092 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66093 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66094 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66095 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66096 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66097 157 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66098 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66099 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66100 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66101 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66102 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66103 66103 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66104 8263 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66105 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66106 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66107 66107 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66108 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66109 66109 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66110 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66111 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66112 1033 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66113 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66114 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66115 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66116 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66117 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66118 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66119 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66120 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66121 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66122 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66123 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66124 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66125 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66126 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66127 89 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66128 4133 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66129 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66130 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66131 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66132 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66133 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66134 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66135 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66136 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66137 66137 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66138 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66139 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66140 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66141 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66142 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66143 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66144 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66145 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66146 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66147 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66148 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66149 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66150 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66151 83 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66152 8269 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66153 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66154 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66155 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66156 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66157 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66158 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66159 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66160 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66161 66161 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66162 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66163 109 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66164 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66165 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66166 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66167 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66168 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66169 66169 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66170 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66171 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66172 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66173 66173 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66174 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66175 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66176 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66177 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66178 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66179 66179 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66180 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66181 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66182 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66183 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66184 8273 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66185 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66186 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66187 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66188 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66189 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66190 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66191 66191 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66192 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66193 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66194 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66195 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66196 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66197 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66198 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66199 193 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66200 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66201 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66202 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66203 239 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66204 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66205 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66206 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66207 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66208 2069 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66209 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66210 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66211 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66212 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66213 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66214 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66215 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66216 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66217 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66218 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66219 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66220 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66221 66221 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66222 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66223 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66224 4139 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66225 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66226 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66227 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66228 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66229 103 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66230 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66231 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66232 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66233 107 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66234 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66235 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66236 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66237 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66238 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66239 66239 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66240 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66241 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66242 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66243 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66244 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66245 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66246 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66247 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66248 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66249 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66250 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66251 97 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66252 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66253 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66254 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66255 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66256 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66257 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66258 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66259 173 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66260 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66261 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66262 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66263 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66264 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66265 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66266 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66267 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66268 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66269 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66270 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66271 66271 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66272 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66273 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66274 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66275 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66276 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66277 191 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66278 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66279 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66280 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66281 79 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66282 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66283 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66284 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66285 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66286 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66287 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66288 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66289 151 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66290 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66291 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66292 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66293 66293 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66294 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66295 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66296 8287 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66297 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66298 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66299 167 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66300 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66301 66301 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66302 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66303 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66304 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66305 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66306 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66307 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66308 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66309 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66310 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66311 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66312 307 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66313 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66314 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66315 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66316 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66317 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66318 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66319 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66320 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66321 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66322 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66323 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66324 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66325 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66326 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66327 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66328 8291 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66329 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66330 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66331 113 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66332 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66333 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66334 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66335 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66336 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66337 66337 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66338 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66339 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66340 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66341 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66342 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66343 66343 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66344 8293 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66345 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66346 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66347 66347 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66348 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66349 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66350 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66351 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66352 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66353 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66354 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66355 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66356 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66357 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66358 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66359 66359 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66360 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66361 66361 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66362 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66363 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66364 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66365 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66366 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66367 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66368 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66369 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66370 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66371 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66372 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66373 66373 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66374 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66375 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66376 8297 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66377 66377 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66378 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66379 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66380 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66381 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66382 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66383 66383 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66384 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66385 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66386 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66387 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66388 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66389 197 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66390 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66391 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66392 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66393 2459 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66394 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66395 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66396 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66397 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66398 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66399 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66400 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66401 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66402 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66403 66403 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66404 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66405 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66406 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66407 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66408 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66409 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66410 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66411 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66412 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66413 66413 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66414 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66415 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66416 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66417 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66418 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66419 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66420 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66421 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66422 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66423 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66424 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66425 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66426 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66427 181 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66428 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66429 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66430 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66431 66431 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66432 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66433 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66434 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66435 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66436 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66437 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66438 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66439 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66440 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66441 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66442 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66443 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66444 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66445 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66446 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66447 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66448 4153 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66449 66449 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66450 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66451 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66452 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66453 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66454 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66455 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66456 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66457 66457 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66458 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66459 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66460 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66461 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66462 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66463 66463 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66464 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66465 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66466 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66467 66467 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66468 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66469 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66470 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66471 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66472 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66473 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66474 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66475 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66476 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66477 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66478 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66479 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66480 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66481 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66482 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66483 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66484 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66485 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66486 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66487 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66488 8311 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66489 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66490 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66491 66491 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66492 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66493 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66494 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66495 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66496 1039 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66497 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66498 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66499 66499 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66500 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66501 821 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66502 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66503 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66504 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66505 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66506 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66507 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66508 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66509 66509 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66510 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66511 227 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66512 4157 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66513 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66514 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66515 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66516 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66517 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66518 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66519 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66520 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66521 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66522 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66523 66523 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66524 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66525 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66526 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66527 71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66528 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66529 66529 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66530 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66531 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66532 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66533 66533 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66534 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66535 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66536 8317 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66537 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66538 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66539 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66540 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66541 66541 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66542 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66543 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66544 4159 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66545 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66546 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66547 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66548 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66549 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66550 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66551 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66552 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66553 66553 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66554 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66555 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66556 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66557 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66558 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66559 101 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66560 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66561 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66562 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66563 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66564 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66565 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66566 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66567 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66568 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66569 66569 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66570 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66571 66571 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66572 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66573 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66574 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66575 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66576 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66577 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66578 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66579 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66580 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66581 139 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66582 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66583 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66584 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66585 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66586 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66587 66587 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66588 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66589 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66590 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66591 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66592 2081 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66593 66593 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66594 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66595 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66596 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66597 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66598 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66599 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66600 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66601 66601 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66602 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66603 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66604 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66605 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66606 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66607 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66608 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66609 2467 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66610 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66611 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66612 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66613 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66614 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66615 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66616 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66617 66617 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66618 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66619 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66620 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66621 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66622 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66623 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66624 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66625 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66626 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66627 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66628 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66629 66629 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66630 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66631 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66632 8329 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66633 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66634 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66635 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66636 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66637 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66638 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66639 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66640 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66641 103 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66642 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66643 66643 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66644 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66645 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66646 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66647 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66648 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66649 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66650 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66651 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66652 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66653 66653 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66654 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66655 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66656 2083 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66657 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66658 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66659 191 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66660 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66661 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66662 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66663 823 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66664 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66665 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66666 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66667 163 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66668 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66669 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66670 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66671 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66672 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66673 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66674 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66675 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66676 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66677 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66678 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66679 131 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66680 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66681 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66682 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66683 66683 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66684 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66685 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66686 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66687 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66688 521 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66689 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66690 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66691 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66692 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66693 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66694 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66695 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66696 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66697 66697 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66698 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66699 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66700 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66701 66701 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66702 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66703 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66704 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66705 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66706 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66707 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66708 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66709 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66710 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66711 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66712 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66713 66713 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66714 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66715 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66716 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66717 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66718 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66719 137 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66720 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66721 66721 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66722 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66723 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66724 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66725 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66726 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66727 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66728 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66729 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66730 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66731 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66732 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66733 66733 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66734 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66735 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66736 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66737 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66738 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66739 66739 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66740 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66741 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66742 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66743 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66744 103 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66745 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66746 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66747 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66748 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66749 66749 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66750 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66751 66751 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66752 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66753 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66754 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66755 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66756 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66757 241 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66758 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66759 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66760 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66761 101 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66762 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66763 66763 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66764 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66765 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66766 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66767 179 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66768 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66769 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66770 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66771 2473 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66772 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66773 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66774 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66775 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66776 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66777 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66778 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66779 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66780 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66781 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66782 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66783 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66784 2087 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66785 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66786 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66787 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66788 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66789 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66790 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66791 66791 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66792 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66793 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66794 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66795 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66796 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66797 66797 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66798 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66799 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66800 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66801 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66802 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66803 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66804 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66805 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66806 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66807 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66808 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66809 66809 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66810 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66811 71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66812 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66813 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66814 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66815 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66816 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66817 109 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66818 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66819 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66820 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66821 66821 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66822 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66823 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66824 8353 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66825 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66826 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66827 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66828 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66829 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66830 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66831 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66832 4177 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66833 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66834 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66835 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66836 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66837 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66838 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66839 89 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66840 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66841 66841 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66842 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66843 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66844 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66845 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66846 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66847 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66848 2089 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66849 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66850 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66851 66851 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66852 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66853 66853 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66854 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66855 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66856 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66857 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66858 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66859 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66860 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66861 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66862 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66863 66863 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66864 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66865 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66866 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66867 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66868 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66869 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66870 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66871 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66872 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66873 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66874 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66875 107 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66876 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66877 66877 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66878 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66879 2477 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66880 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66881 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66882 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66883 66883 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66884 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66885 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66886 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66887 211 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66888 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66889 66889 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66890 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66891 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66892 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66893 151 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66894 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66895 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66896 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66897 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66898 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66899 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66900 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66901 149 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66902 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66903 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66904 8363 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66905 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66906 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66907 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66908 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66909 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66910 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66911 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66912 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66913 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66914 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66915 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66916 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66917 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66918 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66919 66919 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66920 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66921 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66922 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66923 66923 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66924 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66925 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66926 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66927 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66928 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66929 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66930 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66931 66931 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66932 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66933 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66934 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66935 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66936 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66937 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66938 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66939 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66940 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66941 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66942 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66943 66943 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66944 523 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66945 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66946 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66947 66947 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66948 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66949 66949 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66950 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66951 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66952 8369 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66953 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66954 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66955 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66956 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66957 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66958 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66959 66959 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66960 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66961 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66962 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66963 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66964 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66965 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66966 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66967 167 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66968 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66969 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66970 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66971 193 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66972 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66973 66973 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66974 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66975 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66976 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66977 66977 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66978 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66979 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66980 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66981 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66982 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66983 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66984 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66985 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66986 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66987 827 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66988 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66989 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66990 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66991 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66992 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66993 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66994 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66995 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66996 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66997 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66998 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 66999 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full66 67000 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1

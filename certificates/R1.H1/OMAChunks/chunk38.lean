import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R1

/-! Kernel certificate for step R1.H1, chunk 38: no `n` in [38001, 39000]
has both `n` and `n + 1` 3-full. Each case uses an explicit prime witness. -/

lemma not_full38 (m p : Nat) (hp : Nat.Prime p) (hpd : p ∣ m)
    (hm0 : m ≠ 0) (hnot : ¬ p ^ 3 ∣ m) : ¬ Nat.Full 3 m := by
  intro hf
  exact hnot (hf p (Nat.Prime.mem_primeFactors hp hpd hm0))


theorem chunk38 : ∀ n, 38001 ≤ n → n ≤ 39000 → ¬ (Nat.Full 3 n ∧ Nat.Full 3 (n+1)) := by
  intro n hnlo hnhi
  interval_cases n
  · rintro ⟨h1, h2⟩
    exact not_full38 38001 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38002 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38003 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38004 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38005 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38006 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38007 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38008 4751 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38009 191 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38010 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38011 38011 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38012 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38013 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38014 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38015 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38016 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38017 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38018 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38019 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38020 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38021 193 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38022 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38023 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38024 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38025 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38026 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38027 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38028 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38029 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38030 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38031 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38032 2377 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38033 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38034 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38035 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38036 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38037 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38038 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38039 38039 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38040 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38041 109 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38042 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38043 1409 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38044 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38045 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38046 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38047 38047 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38048 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38049 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38050 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38051 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38052 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38053 38053 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38054 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38055 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38056 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38057 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38058 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38059 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38060 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38061 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38062 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38063 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38064 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38065 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38066 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38067 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38068 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38069 38069 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38070 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38071 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38072 4759 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38073 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38074 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38075 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38076 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38077 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38078 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38079 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38080 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38081 113 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38082 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38083 38083 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38084 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38085 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38086 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38087 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38088 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38089 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38090 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38091 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38092 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38093 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38094 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38095 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38096 2381 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38097 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38098 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38099 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38100 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38101 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38102 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38103 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38104 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38105 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38106 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38107 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38108 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38109 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38110 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38111 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38112 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38113 38113 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38114 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38115 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38116 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38117 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38118 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38119 38119 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38120 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38121 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38122 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38123 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38124 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38125 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38126 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38127 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38128 2383 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38129 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38130 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38131 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38132 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38133 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38134 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38135 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38136 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38137 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38138 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38139 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38140 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38141 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38142 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38143 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38144 149 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38145 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38146 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38147 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38148 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38149 38149 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38150 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38151 157 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38152 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38153 38153 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38154 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38155 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38156 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38157 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38158 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38159 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38160 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38161 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38162 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38163 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38164 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38165 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38166 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38167 38167 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38168 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38169 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38170 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38171 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38172 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38173 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38174 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38175 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38176 1193 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38177 38177 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38178 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38179 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38180 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38181 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38182 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38183 38183 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38184 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38185 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38186 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38187 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38188 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38189 38189 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38190 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38191 181 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38192 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38193 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38194 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38195 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38196 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38197 38197 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38198 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38199 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38200 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38201 38201 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38202 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38203 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38204 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38205 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38206 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38207 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38208 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38209 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38210 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38211 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38212 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38213 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38214 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38215 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38216 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38217 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38218 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38219 38219 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38220 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38221 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38222 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38223 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38224 2389 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38225 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38226 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38227 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38228 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38229 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38230 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38231 38231 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38232 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38233 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38234 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38235 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38236 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38237 38237 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38238 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38239 38239 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38240 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38241 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38242 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38243 167 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38244 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38245 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38246 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38247 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38248 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38249 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38250 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38251 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38252 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38253 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38254 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38255 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38256 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38257 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38258 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38259 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38260 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38261 38261 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38262 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38263 83 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38264 4783 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38265 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38266 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38267 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38268 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38269 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38270 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38271 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38272 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38273 38273 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38274 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38275 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38276 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38277 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38278 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38279 101 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38280 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38281 38281 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38282 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38283 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38284 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38285 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38286 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38287 38287 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38288 2393 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38289 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38290 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38291 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38292 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38293 149 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38294 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38295 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38296 4787 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38297 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38298 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38299 38299 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38300 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38301 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38302 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38303 38303 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38304 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38305 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38306 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38307 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38308 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38309 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38310 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38311 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38312 4789 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38313 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38314 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38315 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38316 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38317 38317 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38318 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38319 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38320 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38321 38321 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38322 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38323 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38324 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38325 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38326 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38327 38327 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38328 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38329 38329 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38330 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38331 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38332 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38333 38333 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38334 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38335 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38336 599 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38337 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38338 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38339 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38340 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38341 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38342 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38343 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38344 4793 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38345 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38346 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38347 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38348 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38349 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38350 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38351 38351 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38352 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38353 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38354 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38355 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38356 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38357 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38358 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38359 89 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38360 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38361 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38362 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38363 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38364 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38365 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38366 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38367 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38368 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38369 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38370 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38371 38371 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38372 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38373 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38374 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38375 307 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38376 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38377 38377 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38378 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38379 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38380 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38381 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38382 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38383 131 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38384 2399 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38385 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38386 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38387 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38388 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38389 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38390 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38391 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38392 4799 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38393 38393 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38394 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38395 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38396 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38397 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38398 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38399 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38400 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38401 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38402 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38403 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38404 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38405 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38406 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38407 193 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38408 4801 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38409 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38410 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38411 71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38412 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38413 107 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38414 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38415 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38417 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2
  · rintro ⟨h1, h2⟩
    exact not_full38 38417 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38418 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38419 103 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38420 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38421 1423 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38422 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38423 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38424 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38425 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38426 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38427 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38428 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38429 83 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38430 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38431 38431 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38432 1201 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38433 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38434 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38435 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38436 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38437 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38438 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38439 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38440 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38441 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38442 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38443 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38444 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38445 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38446 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38447 38447 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38448 89 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38449 38449 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38450 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38451 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38452 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38453 38453 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38454 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38455 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38456 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38457 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38458 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38459 38459 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38460 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38461 38461 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38462 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38463 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38464 601 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38465 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38466 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38467 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38468 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38469 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38470 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38471 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38472 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38473 79 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38474 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38475 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38476 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38477 109 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38478 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38479 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38480 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38481 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38482 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38483 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38484 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38485 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38486 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38487 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38488 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38489 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38490 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38491 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38492 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38493 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38494 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38495 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38496 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38497 137 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38498 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38499 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38500 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38501 38501 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38502 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38503 139 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38504 4813 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38505 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38506 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38507 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38508 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38509 97 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38510 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38511 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38512 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38513 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38514 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38515 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38516 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38517 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38518 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38519 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38520 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38521 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38522 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38523 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38524 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38525 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38526 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38527 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38528 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38529 1427 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38530 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38531 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38532 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38533 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38534 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38535 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38536 4817 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38537 89 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38538 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38539 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38540 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38541 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38542 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38543 38543 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38544 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38545 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38546 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38547 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38548 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38549 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38550 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38551 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38552 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38553 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38554 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38555 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38556 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38557 38557 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38558 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38559 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38560 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38561 38561 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38562 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38563 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38564 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38565 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38566 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38567 38567 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38568 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38569 38569 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38570 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38571 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38572 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38573 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38574 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38575 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38576 2411 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38577 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38578 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38579 173 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38580 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38581 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38582 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38583 1429 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38584 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38585 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38586 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38587 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38588 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38589 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38590 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38591 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38592 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38593 38593 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38594 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38595 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38596 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38597 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38598 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38599 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38600 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38601 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38602 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38603 38603 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38604 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38605 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38606 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38607 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38608 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38609 38609 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38610 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38611 38611 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38612 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38613 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38614 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38615 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38616 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38617 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38618 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38619 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38620 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38621 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38622 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38623 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38624 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38625 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38626 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38627 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38628 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38629 38629 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38630 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38631 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38632 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38633 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38634 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38635 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38636 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38637 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38638 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38639 38639 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38640 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38641 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38642 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38643 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38644 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38645 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38646 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38647 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38648 4831 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38649 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38650 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38651 38651 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38652 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38653 38653 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38654 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38655 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38656 151 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38657 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38658 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38659 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38660 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38661 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38662 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38663 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38664 179 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38665 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38666 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38667 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38668 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38669 38669 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38670 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38671 38671 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38672 2417 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38673 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38674 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38675 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38676 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38677 38677 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38678 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38679 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38680 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38681 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38682 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38683 101 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38684 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38685 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38686 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38687 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38688 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38689 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38690 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38691 1433 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38692 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38693 38693 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38694 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38695 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38696 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38697 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38698 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38699 38699 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38700 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38701 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38702 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38703 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38704 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38705 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38706 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38707 38707 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38708 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38709 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38710 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38711 38711 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38712 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38713 38713 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38714 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38715 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38716 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38717 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38718 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38719 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38720 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38721 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38722 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38723 38723 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38724 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38725 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38726 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38727 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38728 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38729 38729 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38730 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38731 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38732 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38733 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38734 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38735 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38736 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38737 38737 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38738 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38739 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38740 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38741 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38742 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38743 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38744 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38745 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38746 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38747 38747 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38748 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38749 38749 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38750 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38751 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38752 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38753 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38754 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38755 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38756 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38757 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38758 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38759 113 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38760 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38761 83 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38762 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38763 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38764 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38765 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38766 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38767 38767 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38768 2423 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38769 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38770 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38771 137 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38772 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38773 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38774 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38775 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38776 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38777 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38778 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38779 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38780 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38781 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38782 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38783 38783 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38784 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38785 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38786 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38787 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38788 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38789 79 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38790 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38791 38791 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38792 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38793 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38794 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38795 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38796 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38797 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38798 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38799 479 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38800 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38801 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38802 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38803 38803 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38804 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38805 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38806 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38807 151 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38808 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38809 197 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38810 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38811 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38812 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38813 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38814 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38815 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38816 1213 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38817 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38818 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38819 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38820 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38821 38821 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38822 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38823 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38824 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38825 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38826 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38827 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38828 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38829 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38830 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38831 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38832 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38833 38833 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38834 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38835 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38836 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38837 71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38838 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38839 38839 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38840 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38841 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38842 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38843 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38844 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38845 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38846 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38847 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38848 607 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38849 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38850 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38851 38851 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38852 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38853 1439 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38854 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38855 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38856 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38857 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38858 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38859 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38860 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38861 38861 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38862 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38863 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38864 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38865 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38866 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38867 38867 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38868 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38869 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38870 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38871 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38872 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38873 38873 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38874 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38875 311 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38876 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38877 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38878 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38879 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38880 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38881 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38882 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38883 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38884 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38885 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38886 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38887 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38888 4861 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38889 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38890 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38891 38891 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38892 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38893 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38894 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38895 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38896 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38897 97 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38898 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38899 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38900 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38901 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38902 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38903 38903 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38904 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38905 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38906 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38907 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38908 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38909 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38910 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38911 167 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38912 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38913 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38914 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38915 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38916 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38917 38917 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38918 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38919 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38920 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38921 38921 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38922 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38923 38923 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38924 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38925 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38926 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38927 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38928 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38929 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38930 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38931 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38932 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38933 38933 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38934 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38935 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38936 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38937 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38938 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38939 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38940 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38941 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38942 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38943 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38944 1217 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38945 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38946 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38947 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38948 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38949 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38950 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38951 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38952 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38953 38953 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38954 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38955 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38956 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38957 163 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38958 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38959 38959 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38960 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38961 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38962 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38963 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38964 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38965 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38966 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38967 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38968 4871 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38969 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38970 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38971 38971 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38972 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38973 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38974 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38975 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38976 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38977 38977 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38978 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38979 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38980 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38981 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38982 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38983 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38984 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38985 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38986 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38987 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38988 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38989 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38990 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38991 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38992 2437 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38993 38993 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38994 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38995 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38996 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38997 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38998 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 38999 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full38 39000 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1

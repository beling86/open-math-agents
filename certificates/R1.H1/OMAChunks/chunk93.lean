import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R1

/-! Kernel certificate for step R1.H1, chunk 93: no `n` in [93001, 94000]
has both `n` and `n + 1` 3-full. Each case uses an explicit prime witness. -/

lemma not_full93 (m p : Nat) (hp : Nat.Prime p) (hpd : p ∣ m)
    (hm0 : m ≠ 0) (hnot : ¬ p ^ 3 ∣ m) : ¬ Nat.Full 3 m := by
  intro hf
  exact hnot (hf p (Nat.Prime.mem_primeFactors hp hpd hm0))


theorem chunk93 : ∀ n, 93001 ≤ n → n ≤ 94000 → ¬ (Nat.Full 3 n ∧ Nat.Full 3 (n+1)) := by
  intro n hnlo hnhi
  interval_cases n
  · rintro ⟨h1, h2⟩
    exact not_full93 93001 93001 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93002 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93003 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93004 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93005 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93006 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93007 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93008 5813 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93009 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93010 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93011 281 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93012 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93013 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93014 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93015 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93016 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93017 191 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93018 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93019 167 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93020 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93021 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93022 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93023 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93024 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93025 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93026 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93027 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93028 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93029 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93030 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93031 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93032 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93033 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93034 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93035 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93036 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93037 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93038 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93039 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93040 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93041 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93042 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93043 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93044 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93045 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93046 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93047 93047 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93048 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93049 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93050 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93051 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93052 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93053 93053 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93054 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93055 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93056 727 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93057 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93058 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93059 93059 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93060 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93061 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93062 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93063 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93064 11633 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93065 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93066 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93067 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93068 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93069 383 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93070 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93071 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93072 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93073 163 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93074 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93075 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93076 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93077 93077 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93078 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93079 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93080 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93081 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93082 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93083 93083 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93084 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93085 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93086 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93087 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93088 2909 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93089 93089 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93090 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93091 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93092 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93093 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93094 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93095 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93096 431 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93097 93097 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93098 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93099 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93100 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93101 157 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93102 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93103 93103 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93104 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93105 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93106 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93107 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93108 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93109 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93110 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93111 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93112 103 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93113 93113 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93114 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93115 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93116 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93117 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93118 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93119 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93120 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93121 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93122 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93123 3449 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93124 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93125 149 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93126 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93127 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93128 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93129 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93130 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93131 93131 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93132 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93133 93133 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93134 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93135 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93136 5821 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93137 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93138 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93139 93139 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93140 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93141 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93142 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93143 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93144 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93145 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93146 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93147 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93148 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93149 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93150 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93151 93151 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93152 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93153 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93154 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93155 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93156 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93157 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93158 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93159 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93160 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93161 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93162 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93163 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93164 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93165 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93166 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93167 151 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93168 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93169 93169 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93170 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93171 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93172 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93173 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93174 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93175 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93176 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93177 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93178 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93179 93179 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93180 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93181 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93182 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93183 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93184 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93185 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93186 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93187 93187 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93188 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93189 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93190 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93191 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93192 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93193 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93194 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93195 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93196 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93197 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93198 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93199 93199 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93200 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93201 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93202 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93203 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93204 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93205 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93206 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93207 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93208 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93209 83 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93210 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93211 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93212 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93213 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93214 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93215 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93216 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93217 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93218 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93219 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93220 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93221 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93222 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93223 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93224 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93225 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93226 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93227 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93228 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93229 93229 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93230 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93231 1151 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93232 5827 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93233 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93234 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93235 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93236 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93237 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93238 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93239 93239 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93240 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93241 93241 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93242 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93243 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93244 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93245 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93246 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93247 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93248 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93249 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93250 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93251 93251 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93252 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93253 93253 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93254 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93255 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93256 11657 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93257 93257 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93258 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93259 179 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93260 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93261 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93262 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93263 93263 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93264 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93265 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93266 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93267 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93268 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93269 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93270 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93271 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93272 89 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93273 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93274 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93275 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93276 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93277 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93278 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93279 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93280 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93281 93281 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93282 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93283 93283 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93284 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93285 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93286 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93287 93287 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93288 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93289 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93290 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93291 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93292 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93293 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93294 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93295 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93296 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93297 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93298 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93299 79 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93300 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93301 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93302 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93303 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93304 107 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93305 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93306 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93307 93307 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93308 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93309 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93310 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93311 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93313 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2
  · rintro ⟨h1, h2⟩
    exact not_full93 93313 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93314 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93315 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93316 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93317 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93318 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93319 93319 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93320 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93321 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93322 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93323 93323 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93324 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93325 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93326 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93327 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93328 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93329 93329 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93330 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93331 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93332 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93333 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93334 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93335 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93336 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93337 93337 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93338 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93339 3457 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93340 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93341 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93342 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93343 269 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93344 2917 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93345 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93346 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93347 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93348 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93349 277 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93350 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93351 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93352 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93353 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93354 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93355 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93356 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93357 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93358 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93359 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93360 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93361 89 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93362 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93363 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93364 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93365 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93366 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93367 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93368 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93369 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93370 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93371 93371 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93372 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93373 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93374 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93375 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93376 1459 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93377 93377 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93378 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93379 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93380 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93381 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93382 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93383 93383 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93384 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93385 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93386 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93387 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93388 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93389 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93390 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93391 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93392 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93393 1153 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93394 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93395 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93396 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93397 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93398 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93399 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93400 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93401 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93402 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93403 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93404 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93405 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93406 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93407 93407 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93408 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93409 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93410 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93411 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93412 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93413 109 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93414 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93415 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93416 11677 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93417 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93418 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93419 93419 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93420 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93421 103 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93422 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93423 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93424 5839 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93425 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93426 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93427 93427 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93428 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93429 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93430 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93431 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93432 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93433 233 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93434 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93435 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93436 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93437 223 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93438 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93439 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93440 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93441 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93442 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93443 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93444 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93445 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93446 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93447 3461 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93448 11681 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93449 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93450 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93451 113 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93452 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93453 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93454 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93455 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93456 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93457 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93458 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93459 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93460 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93461 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93462 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93463 93463 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93464 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93465 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93466 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93467 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93468 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93469 151 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93470 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93471 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93472 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93473 211 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93474 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93475 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93476 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93477 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93478 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93479 93479 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93480 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93481 93481 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93482 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93483 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93484 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93485 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93486 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93487 93487 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93488 5843 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93489 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93490 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93491 93491 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93492 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93493 93493 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93494 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93495 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93496 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93497 93497 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93498 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93499 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93500 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93501 3463 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93502 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93503 93503 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93504 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93505 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93506 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93507 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93508 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93509 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93510 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93511 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93512 11689 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93513 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93514 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93515 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93516 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93517 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93518 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93519 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93520 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93521 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93522 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93523 93523 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93524 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93525 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93526 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93527 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93528 433 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93529 93529 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93530 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93531 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93532 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93533 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93534 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93535 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93536 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93537 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93538 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93539 89 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93540 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93541 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93542 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93543 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93544 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93545 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93546 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93547 139 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93548 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93549 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93550 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93551 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93552 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93553 93553 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93554 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93555 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93556 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93557 93557 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93558 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93559 93559 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93560 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93561 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93562 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93563 93563 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93564 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93565 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93566 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93567 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93568 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93569 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93570 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93571 137 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93572 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93573 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93574 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93575 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93576 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93577 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93578 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93579 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93580 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93581 93581 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93582 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93583 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93584 5849 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93585 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93586 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93587 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93588 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93589 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93590 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93591 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93592 11699 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93593 173 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93594 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93595 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93596 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93597 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93598 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93599 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93600 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93601 93601 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93602 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93603 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93604 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93605 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93606 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93607 93607 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93608 11701 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93609 3467 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93610 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93611 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93612 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93613 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93614 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93615 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93616 5851 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93617 179 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93618 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93619 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93620 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93621 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93622 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93623 251 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93624 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93625 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93626 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93627 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93628 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93629 93629 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93630 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93631 109 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93632 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93633 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93634 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93635 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93636 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93637 93637 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93638 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93639 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93640 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93641 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93642 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93643 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93644 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93645 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93646 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93647 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93648 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93649 71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93650 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93651 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93652 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93653 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93654 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93655 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93656 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93657 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93658 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93659 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93660 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93661 229 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93662 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93663 3469 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93664 2927 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93665 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93666 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93667 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93668 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93669 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93670 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93671 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93672 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93673 283 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93674 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93675 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93676 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93677 113 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93678 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93679 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93680 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93681 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93682 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93683 93683 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93684 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93685 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93686 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93687 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93688 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93689 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93690 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93691 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93692 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93693 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93694 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93695 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93696 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93697 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93698 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93699 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93700 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93701 93701 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93702 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93703 93703 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93704 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93705 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93706 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93707 83 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93708 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93709 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93710 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93711 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93712 5857 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93713 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93714 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93715 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93716 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93717 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93718 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93719 93719 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93720 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93721 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93722 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93723 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93724 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93725 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93726 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93727 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93728 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93729 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93730 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93731 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93732 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93733 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93734 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93735 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93736 11717 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93737 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93738 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93739 93739 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93740 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93741 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93742 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93743 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93744 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93745 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93746 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93747 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93748 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93749 241 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93750 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93751 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93752 11719 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93753 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93754 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93755 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93756 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93757 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93758 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93759 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93760 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93761 93761 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93762 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93763 93763 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93764 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93765 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93766 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93767 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93768 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93769 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93770 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93771 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93772 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93773 79 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93774 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93775 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93776 5861 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93777 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93778 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93779 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93780 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93781 191 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93782 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93783 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93784 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93785 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93786 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93787 93787 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93788 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93789 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93790 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93791 71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93792 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93793 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93794 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93795 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93796 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93797 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93798 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93799 97 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93800 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93801 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93802 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93803 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93804 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93805 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93806 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93807 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93808 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93809 93809 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93810 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93811 93811 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93812 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93813 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93814 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93815 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93816 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93817 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93818 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93819 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93820 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93821 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93822 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93823 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93824 733 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93825 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93826 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93827 93827 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93828 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93829 101 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93830 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93831 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93832 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93833 103 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93834 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93835 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93836 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93837 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93838 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93839 107 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93840 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93841 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93842 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93843 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93844 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93845 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93846 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93847 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93848 11731 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93849 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93850 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93851 93851 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93852 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93853 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93854 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93855 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93856 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93857 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93858 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93859 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93860 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93861 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93862 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93863 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93864 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93865 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93866 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93867 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93868 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93869 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93870 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93871 93871 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93872 5867 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93873 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93874 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93875 751 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93876 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93877 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93878 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93879 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93880 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93881 269 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93882 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93883 223 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93884 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93885 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93886 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93887 93887 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93888 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93889 93889 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93890 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93891 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93892 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93893 93893 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93894 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93895 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93896 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93897 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93898 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93899 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93900 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93901 93901 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93902 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93903 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93904 5869 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93905 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93906 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93907 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93908 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93909 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93910 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93911 93911 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93912 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93913 93913 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93914 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93915 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93916 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93917 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93918 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93919 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93920 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93921 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93922 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93923 93923 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93924 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93925 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93926 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93927 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93928 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93929 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93930 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93931 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93932 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93933 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93934 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93935 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93936 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93937 93937 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93938 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93939 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93940 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93941 93941 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93942 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93943 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93944 11743 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93945 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93946 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93947 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93948 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93949 93949 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93950 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93951 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93952 367 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93953 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93954 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93955 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93956 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93957 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93958 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93959 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93960 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93961 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93962 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93963 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93964 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93965 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93966 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93967 93967 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93968 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93969 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93970 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93971 93971 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93972 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93973 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93974 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93975 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93976 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93977 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93978 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93979 93979 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93980 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93981 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93982 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93983 93983 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93984 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93985 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93986 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93987 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93988 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93989 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93990 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93991 193 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93992 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93993 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93994 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93995 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93996 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93997 93997 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93998 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 93999 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · rintro ⟨h1, h2⟩
    exact not_full93 94000 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1

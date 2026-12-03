import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R1
import OMAChunks.chunk0
import OMAChunks.chunk1
import OMAChunks.chunk2
import OMAChunks.chunk3
import OMAChunks.chunk4
import OMAChunks.chunk5
import OMAChunks.chunk6
import OMAChunks.chunk7
import OMAChunks.chunk8
import OMAChunks.chunk9
import OMAChunks.chunk10
import OMAChunks.chunk11
import OMAChunks.chunk12
import OMAChunks.chunk13
import OMAChunks.chunk14
import OMAChunks.chunk15
import OMAChunks.chunk16
import OMAChunks.chunk17
import OMAChunks.chunk18
import OMAChunks.chunk19
import OMAChunks.chunk20
import OMAChunks.chunk21
import OMAChunks.chunk22
import OMAChunks.chunk23
import OMAChunks.chunk24
import OMAChunks.chunk25
import OMAChunks.chunk26
import OMAChunks.chunk27
import OMAChunks.chunk28
import OMAChunks.chunk29
import OMAChunks.chunk30
import OMAChunks.chunk31
import OMAChunks.chunk32
import OMAChunks.chunk33
import OMAChunks.chunk34
import OMAChunks.chunk35
import OMAChunks.chunk36
import OMAChunks.chunk37
import OMAChunks.chunk38
import OMAChunks.chunk39
import OMAChunks.chunk40
import OMAChunks.chunk41
import OMAChunks.chunk42
import OMAChunks.chunk43
import OMAChunks.chunk44
import OMAChunks.chunk45
import OMAChunks.chunk46
import OMAChunks.chunk47
import OMAChunks.chunk48
import OMAChunks.chunk49
import OMAChunks.chunk50
import OMAChunks.chunk51
import OMAChunks.chunk52
import OMAChunks.chunk53
import OMAChunks.chunk54
import OMAChunks.chunk55
import OMAChunks.chunk56
import OMAChunks.chunk57
import OMAChunks.chunk58
import OMAChunks.chunk59
import OMAChunks.chunk60
import OMAChunks.chunk61
import OMAChunks.chunk62
import OMAChunks.chunk63
import OMAChunks.chunk64
import OMAChunks.chunk65
import OMAChunks.chunk66
import OMAChunks.chunk67
import OMAChunks.chunk68
import OMAChunks.chunk69
import OMAChunks.chunk70
import OMAChunks.chunk71
import OMAChunks.chunk72
import OMAChunks.chunk73
import OMAChunks.chunk74
import OMAChunks.chunk75
import OMAChunks.chunk76
import OMAChunks.chunk77
import OMAChunks.chunk78
import OMAChunks.chunk79
import OMAChunks.chunk80
import OMAChunks.chunk81
import OMAChunks.chunk82
import OMAChunks.chunk83
import OMAChunks.chunk84
import OMAChunks.chunk85
import OMAChunks.chunk86
import OMAChunks.chunk87
import OMAChunks.chunk88
import OMAChunks.chunk89
import OMAChunks.chunk90
import OMAChunks.chunk91
import OMAChunks.chunk92
import OMAChunks.chunk93
import OMAChunks.chunk94
import OMAChunks.chunk95
import OMAChunks.chunk96
import OMAChunks.chunk97
import OMAChunks.chunk98
import OMAChunks.chunk99

set_option maxRecDepth 1000000

/-! The combined kernel certificate: no positive `n ≤ 100000` has both
`n` and `n + 1` 3-full, proved by 100 chunk theorems of 1000 cases each. -/

theorem no_pair : ∀ n, 1 ≤ n → n ≤ 100000 → ¬ (Nat.Full 3 n ∧ Nat.Full 3 (n + 1)) := by
  intro n hn0 hnN hpair
  exact if h0 : n ≤ 1000 then chunk0 n (by omega) h0 hpair
    else if h1 : n ≤ 2000 then chunk1 n (by omega) h1 hpair
    else if h2 : n ≤ 3000 then chunk2 n (by omega) h2 hpair
    else if h3 : n ≤ 4000 then chunk3 n (by omega) h3 hpair
    else if h4 : n ≤ 5000 then chunk4 n (by omega) h4 hpair
    else if h5 : n ≤ 6000 then chunk5 n (by omega) h5 hpair
    else if h6 : n ≤ 7000 then chunk6 n (by omega) h6 hpair
    else if h7 : n ≤ 8000 then chunk7 n (by omega) h7 hpair
    else if h8 : n ≤ 9000 then chunk8 n (by omega) h8 hpair
    else if h9 : n ≤ 10000 then chunk9 n (by omega) h9 hpair
    else if h10 : n ≤ 11000 then chunk10 n (by omega) h10 hpair
    else if h11 : n ≤ 12000 then chunk11 n (by omega) h11 hpair
    else if h12 : n ≤ 13000 then chunk12 n (by omega) h12 hpair
    else if h13 : n ≤ 14000 then chunk13 n (by omega) h13 hpair
    else if h14 : n ≤ 15000 then chunk14 n (by omega) h14 hpair
    else if h15 : n ≤ 16000 then chunk15 n (by omega) h15 hpair
    else if h16 : n ≤ 17000 then chunk16 n (by omega) h16 hpair
    else if h17 : n ≤ 18000 then chunk17 n (by omega) h17 hpair
    else if h18 : n ≤ 19000 then chunk18 n (by omega) h18 hpair
    else if h19 : n ≤ 20000 then chunk19 n (by omega) h19 hpair
    else if h20 : n ≤ 21000 then chunk20 n (by omega) h20 hpair
    else if h21 : n ≤ 22000 then chunk21 n (by omega) h21 hpair
    else if h22 : n ≤ 23000 then chunk22 n (by omega) h22 hpair
    else if h23 : n ≤ 24000 then chunk23 n (by omega) h23 hpair
    else if h24 : n ≤ 25000 then chunk24 n (by omega) h24 hpair
    else if h25 : n ≤ 26000 then chunk25 n (by omega) h25 hpair
    else if h26 : n ≤ 27000 then chunk26 n (by omega) h26 hpair
    else if h27 : n ≤ 28000 then chunk27 n (by omega) h27 hpair
    else if h28 : n ≤ 29000 then chunk28 n (by omega) h28 hpair
    else if h29 : n ≤ 30000 then chunk29 n (by omega) h29 hpair
    else if h30 : n ≤ 31000 then chunk30 n (by omega) h30 hpair
    else if h31 : n ≤ 32000 then chunk31 n (by omega) h31 hpair
    else if h32 : n ≤ 33000 then chunk32 n (by omega) h32 hpair
    else if h33 : n ≤ 34000 then chunk33 n (by omega) h33 hpair
    else if h34 : n ≤ 35000 then chunk34 n (by omega) h34 hpair
    else if h35 : n ≤ 36000 then chunk35 n (by omega) h35 hpair
    else if h36 : n ≤ 37000 then chunk36 n (by omega) h36 hpair
    else if h37 : n ≤ 38000 then chunk37 n (by omega) h37 hpair
    else if h38 : n ≤ 39000 then chunk38 n (by omega) h38 hpair
    else if h39 : n ≤ 40000 then chunk39 n (by omega) h39 hpair
    else if h40 : n ≤ 41000 then chunk40 n (by omega) h40 hpair
    else if h41 : n ≤ 42000 then chunk41 n (by omega) h41 hpair
    else if h42 : n ≤ 43000 then chunk42 n (by omega) h42 hpair
    else if h43 : n ≤ 44000 then chunk43 n (by omega) h43 hpair
    else if h44 : n ≤ 45000 then chunk44 n (by omega) h44 hpair
    else if h45 : n ≤ 46000 then chunk45 n (by omega) h45 hpair
    else if h46 : n ≤ 47000 then chunk46 n (by omega) h46 hpair
    else if h47 : n ≤ 48000 then chunk47 n (by omega) h47 hpair
    else if h48 : n ≤ 49000 then chunk48 n (by omega) h48 hpair
    else if h49 : n ≤ 50000 then chunk49 n (by omega) h49 hpair
    else if h50 : n ≤ 51000 then chunk50 n (by omega) h50 hpair
    else if h51 : n ≤ 52000 then chunk51 n (by omega) h51 hpair
    else if h52 : n ≤ 53000 then chunk52 n (by omega) h52 hpair
    else if h53 : n ≤ 54000 then chunk53 n (by omega) h53 hpair
    else if h54 : n ≤ 55000 then chunk54 n (by omega) h54 hpair
    else if h55 : n ≤ 56000 then chunk55 n (by omega) h55 hpair
    else if h56 : n ≤ 57000 then chunk56 n (by omega) h56 hpair
    else if h57 : n ≤ 58000 then chunk57 n (by omega) h57 hpair
    else if h58 : n ≤ 59000 then chunk58 n (by omega) h58 hpair
    else if h59 : n ≤ 60000 then chunk59 n (by omega) h59 hpair
    else if h60 : n ≤ 61000 then chunk60 n (by omega) h60 hpair
    else if h61 : n ≤ 62000 then chunk61 n (by omega) h61 hpair
    else if h62 : n ≤ 63000 then chunk62 n (by omega) h62 hpair
    else if h63 : n ≤ 64000 then chunk63 n (by omega) h63 hpair
    else if h64 : n ≤ 65000 then chunk64 n (by omega) h64 hpair
    else if h65 : n ≤ 66000 then chunk65 n (by omega) h65 hpair
    else if h66 : n ≤ 67000 then chunk66 n (by omega) h66 hpair
    else if h67 : n ≤ 68000 then chunk67 n (by omega) h67 hpair
    else if h68 : n ≤ 69000 then chunk68 n (by omega) h68 hpair
    else if h69 : n ≤ 70000 then chunk69 n (by omega) h69 hpair
    else if h70 : n ≤ 71000 then chunk70 n (by omega) h70 hpair
    else if h71 : n ≤ 72000 then chunk71 n (by omega) h71 hpair
    else if h72 : n ≤ 73000 then chunk72 n (by omega) h72 hpair
    else if h73 : n ≤ 74000 then chunk73 n (by omega) h73 hpair
    else if h74 : n ≤ 75000 then chunk74 n (by omega) h74 hpair
    else if h75 : n ≤ 76000 then chunk75 n (by omega) h75 hpair
    else if h76 : n ≤ 77000 then chunk76 n (by omega) h76 hpair
    else if h77 : n ≤ 78000 then chunk77 n (by omega) h77 hpair
    else if h78 : n ≤ 79000 then chunk78 n (by omega) h78 hpair
    else if h79 : n ≤ 80000 then chunk79 n (by omega) h79 hpair
    else if h80 : n ≤ 81000 then chunk80 n (by omega) h80 hpair
    else if h81 : n ≤ 82000 then chunk81 n (by omega) h81 hpair
    else if h82 : n ≤ 83000 then chunk82 n (by omega) h82 hpair
    else if h83 : n ≤ 84000 then chunk83 n (by omega) h83 hpair
    else if h84 : n ≤ 85000 then chunk84 n (by omega) h84 hpair
    else if h85 : n ≤ 86000 then chunk85 n (by omega) h85 hpair
    else if h86 : n ≤ 87000 then chunk86 n (by omega) h86 hpair
    else if h87 : n ≤ 88000 then chunk87 n (by omega) h87 hpair
    else if h88 : n ≤ 89000 then chunk88 n (by omega) h88 hpair
    else if h89 : n ≤ 90000 then chunk89 n (by omega) h89 hpair
    else if h90 : n ≤ 91000 then chunk90 n (by omega) h90 hpair
    else if h91 : n ≤ 92000 then chunk91 n (by omega) h91 hpair
    else if h92 : n ≤ 93000 then chunk92 n (by omega) h92 hpair
    else if h93 : n ≤ 94000 then chunk93 n (by omega) h93 hpair
    else if h94 : n ≤ 95000 then chunk94 n (by omega) h94 hpair
    else if h95 : n ≤ 96000 then chunk95 n (by omega) h95 hpair
    else if h96 : n ≤ 97000 then chunk96 n (by omega) h96 hpair
    else if h97 : n ≤ 98000 then chunk97 n (by omega) h97 hpair
    else if h98 : n ≤ 99000 then chunk98 n (by omega) h98 hpair
    else if h99 : n ≤ 100000 then chunk99 n (by omega) h99 hpair
    else chunk99 n (by omega) hnN hpair
theorem OMA.disproof : ¬ (OMA.R_Erdos366_erdos_366_variants_weaker_R1.H1) := by
  rintro ⟨n, hn0, hnN, h1, h2⟩
  exact no_pair n hn0 hnN ⟨h1, h2⟩


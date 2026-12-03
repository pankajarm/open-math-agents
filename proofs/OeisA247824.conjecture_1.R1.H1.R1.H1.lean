import OMAReductions.R_OeisA247824_conjecture_1_R1_H1_R1

-- Credit: @pankajarm

-- The largest prime queried is below 80000. Above 282, any composite in this
-- range shares a factor with 282!, so a single Euclidean gcd tests primality.
private def factorialTable : ℕ := 1329068837384190068811150283189534157917248156984147973342429842044408817655739386347513129353362435849569694522424163497637753176795095401983716205184963777702786397656418169231229017315072038237563761242039022268879475091778340489571294395827541820719781068066789360900574790260546178182785084148575662177166918890536883308516366440681125228122921464309137998824059298263006744606693799345715148254400816380503667266738285815849549335166436915152644393492871088208158525432747246896051475099982757888000000000000000000000000000000000000000000000000000000000000000000000

private theorem factorialTable_eq : factorialTable = Nat.factorial 282 := by decide +kernel

private def flag (n : ℕ) : Bool :=
  if n ≤ 282 then decide (2 ≤ n ∧ n.minFac = n)
  else if n ≤ 80000 then Nat.gcd n factorialTable == 1
  else decide n.Prime

private theorem flag_iff (n : ℕ) : flag n = true ↔ n.Prime := by
  unfold flag
  split_ifs with h h'
  · simpa only [decide_eq_true_eq] using (Nat.prime_def_minFac (p := n)).symm
  · rw [beq_iff_eq, factorialTable_eq]
    change n.Coprime (Nat.factorial 282) ↔ n.Prime
    rw [Nat.coprime_factorial_iff (by omega : n ≠ 1)]
    constructor
    · intro hm
      by_contra hn
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hn
      nlinarith [Nat.pow_le_pow_left (show 283 ≤ n.minFac by omega) 2]
    · intro hp
      simpa [hp.minFac_eq] using (show 282 < n by omega)
  · simp

private theorem tally {a width old inc : ℕ} (base : Nat.count Nat.Prime a = old)
    (delta : Nat.count (fun j => flag (a+j) = true) width = inc) :
    Nat.count Nat.Prime (a+width) = old+inc := by
  rw [Nat.count_add, base]
  congr 1
  rw [← delta, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro j _
  exact (flag_iff (a+j)).symm

private def Good (n : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m+n ∣ Nat.nth Nat.Prime (m-1) + Nat.nth Nat.Prime (n-1)

private theorem witness (n m p q : ℕ) (hn : Nat.count Nat.Prime p = n-1)
    (hm : Nat.count Nat.Prime q = m-1) (hp : flag p = true) (hq : flag q = true)
    (hpos : 0 < m) (hdvd : m+n ∣ q+p) : Good n := by
  refine ⟨m, hpos, ?_⟩
  rw [← hm, ← hn, Nat.nth_count ((flag_iff q).mp hq), Nat.nth_count ((flag_iff p).mp hp)]
  exact hdvd

private theorem tally0 : Nat.count Nat.Prime 0 = 0 := rfl
private theorem tally2 : Nat.count Nat.Prime 2 = 0 :=
  tally (a := 0) (width := 2) (inc := 0) tally0 (by decide +kernel)
private theorem tally3 : Nat.count Nat.Prime 3 = 1 :=
  tally (a := 2) (width := 1) (inc := 1) tally2 (by decide +kernel)
private theorem tally5 : Nat.count Nat.Prime 5 = 2 :=
  tally (a := 3) (width := 2) (inc := 1) tally3 (by decide +kernel)
private theorem tally7 : Nat.count Nat.Prime 7 = 3 :=
  tally (a := 5) (width := 2) (inc := 1) tally5 (by decide +kernel)
private theorem tally11 : Nat.count Nat.Prime 11 = 4 :=
  tally (a := 7) (width := 4) (inc := 1) tally7 (by decide +kernel)
private theorem tally13 : Nat.count Nat.Prime 13 = 5 :=
  tally (a := 11) (width := 2) (inc := 1) tally11 (by decide +kernel)
private theorem tally17 : Nat.count Nat.Prime 17 = 6 :=
  tally (a := 13) (width := 4) (inc := 1) tally13 (by decide +kernel)
private theorem tally19 : Nat.count Nat.Prime 19 = 7 :=
  tally (a := 17) (width := 2) (inc := 1) tally17 (by decide +kernel)
private theorem tally23 : Nat.count Nat.Prime 23 = 8 :=
  tally (a := 19) (width := 4) (inc := 1) tally19 (by decide +kernel)
private theorem tally29 : Nat.count Nat.Prime 29 = 9 :=
  tally (a := 23) (width := 6) (inc := 1) tally23 (by decide +kernel)
private theorem tally31 : Nat.count Nat.Prime 31 = 10 :=
  tally (a := 29) (width := 2) (inc := 1) tally29 (by decide +kernel)
private theorem tally37 : Nat.count Nat.Prime 37 = 11 :=
  tally (a := 31) (width := 6) (inc := 1) tally31 (by decide +kernel)
private theorem tally41 : Nat.count Nat.Prime 41 = 12 :=
  tally (a := 37) (width := 4) (inc := 1) tally37 (by decide +kernel)
private theorem tally43 : Nat.count Nat.Prime 43 = 13 :=
  tally (a := 41) (width := 2) (inc := 1) tally41 (by decide +kernel)
private theorem tally47 : Nat.count Nat.Prime 47 = 14 :=
  tally (a := 43) (width := 4) (inc := 1) tally43 (by decide +kernel)
private theorem tally53 : Nat.count Nat.Prime 53 = 15 :=
  tally (a := 47) (width := 6) (inc := 1) tally47 (by decide +kernel)
private theorem tally59 : Nat.count Nat.Prime 59 = 16 :=
  tally (a := 53) (width := 6) (inc := 1) tally53 (by decide +kernel)
private theorem tally61 : Nat.count Nat.Prime 61 = 17 :=
  tally (a := 59) (width := 2) (inc := 1) tally59 (by decide +kernel)
private theorem tally67 : Nat.count Nat.Prime 67 = 18 :=
  tally (a := 61) (width := 6) (inc := 1) tally61 (by decide +kernel)
private theorem tally71 : Nat.count Nat.Prime 71 = 19 :=
  tally (a := 67) (width := 4) (inc := 1) tally67 (by decide +kernel)
private theorem tally73 : Nat.count Nat.Prime 73 = 20 :=
  tally (a := 71) (width := 2) (inc := 1) tally71 (by decide +kernel)
private theorem tally79 : Nat.count Nat.Prime 79 = 21 :=
  tally (a := 73) (width := 6) (inc := 1) tally73 (by decide +kernel)
private theorem tally83 : Nat.count Nat.Prime 83 = 22 :=
  tally (a := 79) (width := 4) (inc := 1) tally79 (by decide +kernel)
private theorem tally89 : Nat.count Nat.Prime 89 = 23 :=
  tally (a := 83) (width := 6) (inc := 1) tally83 (by decide +kernel)
private theorem tally97 : Nat.count Nat.Prime 97 = 24 :=
  tally (a := 89) (width := 8) (inc := 1) tally89 (by decide +kernel)
private theorem tally101 : Nat.count Nat.Prime 101 = 25 :=
  tally (a := 97) (width := 4) (inc := 1) tally97 (by decide +kernel)
private theorem tally103 : Nat.count Nat.Prime 103 = 26 :=
  tally (a := 101) (width := 2) (inc := 1) tally101 (by decide +kernel)
private theorem tally107 : Nat.count Nat.Prime 107 = 27 :=
  tally (a := 103) (width := 4) (inc := 1) tally103 (by decide +kernel)
private theorem tally109 : Nat.count Nat.Prime 109 = 28 :=
  tally (a := 107) (width := 2) (inc := 1) tally107 (by decide +kernel)
private theorem tally113 : Nat.count Nat.Prime 113 = 29 :=
  tally (a := 109) (width := 4) (inc := 1) tally109 (by decide +kernel)
private theorem tally127 : Nat.count Nat.Prime 127 = 30 :=
  tally (a := 113) (width := 14) (inc := 1) tally113 (by decide +kernel)
private theorem tally131 : Nat.count Nat.Prime 131 = 31 :=
  tally (a := 127) (width := 4) (inc := 1) tally127 (by decide +kernel)
private theorem tally137 : Nat.count Nat.Prime 137 = 32 :=
  tally (a := 131) (width := 6) (inc := 1) tally131 (by decide +kernel)
private theorem tally139 : Nat.count Nat.Prime 139 = 33 :=
  tally (a := 137) (width := 2) (inc := 1) tally137 (by decide +kernel)
private theorem tally149 : Nat.count Nat.Prime 149 = 34 :=
  tally (a := 139) (width := 10) (inc := 1) tally139 (by decide +kernel)
private theorem tally151 : Nat.count Nat.Prime 151 = 35 :=
  tally (a := 149) (width := 2) (inc := 1) tally149 (by decide +kernel)
private theorem tally157 : Nat.count Nat.Prime 157 = 36 :=
  tally (a := 151) (width := 6) (inc := 1) tally151 (by decide +kernel)
private theorem tally163 : Nat.count Nat.Prime 163 = 37 :=
  tally (a := 157) (width := 6) (inc := 1) tally157 (by decide +kernel)
private theorem tally167 : Nat.count Nat.Prime 167 = 38 :=
  tally (a := 163) (width := 4) (inc := 1) tally163 (by decide +kernel)
private theorem tally173 : Nat.count Nat.Prime 173 = 39 :=
  tally (a := 167) (width := 6) (inc := 1) tally167 (by decide +kernel)
private theorem tally179 : Nat.count Nat.Prime 179 = 40 :=
  tally (a := 173) (width := 6) (inc := 1) tally173 (by decide +kernel)
private theorem tally181 : Nat.count Nat.Prime 181 = 41 :=
  tally (a := 179) (width := 2) (inc := 1) tally179 (by decide +kernel)
private theorem tally191 : Nat.count Nat.Prime 191 = 42 :=
  tally (a := 181) (width := 10) (inc := 1) tally181 (by decide +kernel)
private theorem tally193 : Nat.count Nat.Prime 193 = 43 :=
  tally (a := 191) (width := 2) (inc := 1) tally191 (by decide +kernel)
private theorem tally197 : Nat.count Nat.Prime 197 = 44 :=
  tally (a := 193) (width := 4) (inc := 1) tally193 (by decide +kernel)
private theorem tally199 : Nat.count Nat.Prime 199 = 45 :=
  tally (a := 197) (width := 2) (inc := 1) tally197 (by decide +kernel)
private theorem tally211 : Nat.count Nat.Prime 211 = 46 :=
  tally (a := 199) (width := 12) (inc := 1) tally199 (by decide +kernel)
private theorem tally223 : Nat.count Nat.Prime 223 = 47 :=
  tally (a := 211) (width := 12) (inc := 1) tally211 (by decide +kernel)
private theorem tally227 : Nat.count Nat.Prime 227 = 48 :=
  tally (a := 223) (width := 4) (inc := 1) tally223 (by decide +kernel)
private theorem tally229 : Nat.count Nat.Prime 229 = 49 :=
  tally (a := 227) (width := 2) (inc := 1) tally227 (by decide +kernel)
private theorem tally233 : Nat.count Nat.Prime 233 = 50 :=
  tally (a := 229) (width := 4) (inc := 1) tally229 (by decide +kernel)
private theorem tally239 : Nat.count Nat.Prime 239 = 51 :=
  tally (a := 233) (width := 6) (inc := 1) tally233 (by decide +kernel)
private theorem tally241 : Nat.count Nat.Prime 241 = 52 :=
  tally (a := 239) (width := 2) (inc := 1) tally239 (by decide +kernel)
private theorem tally251 : Nat.count Nat.Prime 251 = 53 :=
  tally (a := 241) (width := 10) (inc := 1) tally241 (by decide +kernel)
private theorem tally256 : Nat.count Nat.Prime 256 = 54 :=
  tally (a := 251) (width := 5) (inc := 1) tally251 (by decide +kernel)
private theorem tally257 : Nat.count Nat.Prime 257 = 54 :=
  tally (a := 256) (width := 1) (inc := 0) tally256 (by decide +kernel)
private theorem tally263 : Nat.count Nat.Prime 263 = 55 :=
  tally (a := 257) (width := 6) (inc := 1) tally257 (by decide +kernel)
private theorem tally269 : Nat.count Nat.Prime 269 = 56 :=
  tally (a := 263) (width := 6) (inc := 1) tally263 (by decide +kernel)
private theorem tally271 : Nat.count Nat.Prime 271 = 57 :=
  tally (a := 269) (width := 2) (inc := 1) tally269 (by decide +kernel)
private theorem tally277 : Nat.count Nat.Prime 277 = 58 :=
  tally (a := 271) (width := 6) (inc := 1) tally271 (by decide +kernel)
private theorem tally281 : Nat.count Nat.Prime 281 = 59 :=
  tally (a := 277) (width := 4) (inc := 1) tally277 (by decide +kernel)
private theorem tally283 : Nat.count Nat.Prime 283 = 60 :=
  tally (a := 281) (width := 2) (inc := 1) tally281 (by decide +kernel)
private theorem tally293 : Nat.count Nat.Prime 293 = 61 :=
  tally (a := 283) (width := 10) (inc := 1) tally283 (by decide +kernel)
private theorem tally307 : Nat.count Nat.Prime 307 = 62 :=
  tally (a := 293) (width := 14) (inc := 1) tally293 (by decide +kernel)
private theorem tally311 : Nat.count Nat.Prime 311 = 63 :=
  tally (a := 307) (width := 4) (inc := 1) tally307 (by decide +kernel)
private theorem tally313 : Nat.count Nat.Prime 313 = 64 :=
  tally (a := 311) (width := 2) (inc := 1) tally311 (by decide +kernel)
private theorem tally317 : Nat.count Nat.Prime 317 = 65 :=
  tally (a := 313) (width := 4) (inc := 1) tally313 (by decide +kernel)
private theorem tally331 : Nat.count Nat.Prime 331 = 66 :=
  tally (a := 317) (width := 14) (inc := 1) tally317 (by decide +kernel)
private theorem tally337 : Nat.count Nat.Prime 337 = 67 :=
  tally (a := 331) (width := 6) (inc := 1) tally331 (by decide +kernel)
private theorem tally347 : Nat.count Nat.Prime 347 = 68 :=
  tally (a := 337) (width := 10) (inc := 1) tally337 (by decide +kernel)
private theorem tally349 : Nat.count Nat.Prime 349 = 69 :=
  tally (a := 347) (width := 2) (inc := 1) tally347 (by decide +kernel)
private theorem tally353 : Nat.count Nat.Prime 353 = 70 :=
  tally (a := 349) (width := 4) (inc := 1) tally349 (by decide +kernel)
private theorem tally359 : Nat.count Nat.Prime 359 = 71 :=
  tally (a := 353) (width := 6) (inc := 1) tally353 (by decide +kernel)
private theorem tally367 : Nat.count Nat.Prime 367 = 72 :=
  tally (a := 359) (width := 8) (inc := 1) tally359 (by decide +kernel)
private theorem tally373 : Nat.count Nat.Prime 373 = 73 :=
  tally (a := 367) (width := 6) (inc := 1) tally367 (by decide +kernel)
private theorem tally379 : Nat.count Nat.Prime 379 = 74 :=
  tally (a := 373) (width := 6) (inc := 1) tally373 (by decide +kernel)
private theorem tally383 : Nat.count Nat.Prime 383 = 75 :=
  tally (a := 379) (width := 4) (inc := 1) tally379 (by decide +kernel)
private theorem tally389 : Nat.count Nat.Prime 389 = 76 :=
  tally (a := 383) (width := 6) (inc := 1) tally383 (by decide +kernel)
private theorem tally397 : Nat.count Nat.Prime 397 = 77 :=
  tally (a := 389) (width := 8) (inc := 1) tally389 (by decide +kernel)
private theorem tally401 : Nat.count Nat.Prime 401 = 78 :=
  tally (a := 397) (width := 4) (inc := 1) tally397 (by decide +kernel)
private theorem tally409 : Nat.count Nat.Prime 409 = 79 :=
  tally (a := 401) (width := 8) (inc := 1) tally401 (by decide +kernel)
private theorem tally419 : Nat.count Nat.Prime 419 = 80 :=
  tally (a := 409) (width := 10) (inc := 1) tally409 (by decide +kernel)
private theorem tally421 : Nat.count Nat.Prime 421 = 81 :=
  tally (a := 419) (width := 2) (inc := 1) tally419 (by decide +kernel)
private theorem tally431 : Nat.count Nat.Prime 431 = 82 :=
  tally (a := 421) (width := 10) (inc := 1) tally421 (by decide +kernel)
private theorem tally433 : Nat.count Nat.Prime 433 = 83 :=
  tally (a := 431) (width := 2) (inc := 1) tally431 (by decide +kernel)
private theorem tally439 : Nat.count Nat.Prime 439 = 84 :=
  tally (a := 433) (width := 6) (inc := 1) tally433 (by decide +kernel)
private theorem tally443 : Nat.count Nat.Prime 443 = 85 :=
  tally (a := 439) (width := 4) (inc := 1) tally439 (by decide +kernel)
private theorem tally449 : Nat.count Nat.Prime 449 = 86 :=
  tally (a := 443) (width := 6) (inc := 1) tally443 (by decide +kernel)
private theorem tally457 : Nat.count Nat.Prime 457 = 87 :=
  tally (a := 449) (width := 8) (inc := 1) tally449 (by decide +kernel)
private theorem tally461 : Nat.count Nat.Prime 461 = 88 :=
  tally (a := 457) (width := 4) (inc := 1) tally457 (by decide +kernel)
private theorem tally463 : Nat.count Nat.Prime 463 = 89 :=
  tally (a := 461) (width := 2) (inc := 1) tally461 (by decide +kernel)
private theorem tally467 : Nat.count Nat.Prime 467 = 90 :=
  tally (a := 463) (width := 4) (inc := 1) tally463 (by decide +kernel)
private theorem tally479 : Nat.count Nat.Prime 479 = 91 :=
  tally (a := 467) (width := 12) (inc := 1) tally467 (by decide +kernel)
private theorem tally487 : Nat.count Nat.Prime 487 = 92 :=
  tally (a := 479) (width := 8) (inc := 1) tally479 (by decide +kernel)
private theorem tally491 : Nat.count Nat.Prime 491 = 93 :=
  tally (a := 487) (width := 4) (inc := 1) tally487 (by decide +kernel)
private theorem tally499 : Nat.count Nat.Prime 499 = 94 :=
  tally (a := 491) (width := 8) (inc := 1) tally491 (by decide +kernel)
private theorem tally503 : Nat.count Nat.Prime 503 = 95 :=
  tally (a := 499) (width := 4) (inc := 1) tally499 (by decide +kernel)
private theorem tally509 : Nat.count Nat.Prime 509 = 96 :=
  tally (a := 503) (width := 6) (inc := 1) tally503 (by decide +kernel)
private theorem tally512 : Nat.count Nat.Prime 512 = 97 :=
  tally (a := 509) (width := 3) (inc := 1) tally509 (by decide +kernel)
private theorem tally521 : Nat.count Nat.Prime 521 = 97 :=
  tally (a := 512) (width := 9) (inc := 0) tally512 (by decide +kernel)
private theorem tally523 : Nat.count Nat.Prime 523 = 98 :=
  tally (a := 521) (width := 2) (inc := 1) tally521 (by decide +kernel)
private theorem tally541 : Nat.count Nat.Prime 541 = 99 :=
  tally (a := 523) (width := 18) (inc := 1) tally523 (by decide +kernel)
private theorem tally547 : Nat.count Nat.Prime 547 = 100 :=
  tally (a := 541) (width := 6) (inc := 1) tally541 (by decide +kernel)
private theorem tally557 : Nat.count Nat.Prime 557 = 101 :=
  tally (a := 547) (width := 10) (inc := 1) tally547 (by decide +kernel)
private theorem tally563 : Nat.count Nat.Prime 563 = 102 :=
  tally (a := 557) (width := 6) (inc := 1) tally557 (by decide +kernel)
private theorem tally569 : Nat.count Nat.Prime 569 = 103 :=
  tally (a := 563) (width := 6) (inc := 1) tally563 (by decide +kernel)
private theorem tally571 : Nat.count Nat.Prime 571 = 104 :=
  tally (a := 569) (width := 2) (inc := 1) tally569 (by decide +kernel)
private theorem tally577 : Nat.count Nat.Prime 577 = 105 :=
  tally (a := 571) (width := 6) (inc := 1) tally571 (by decide +kernel)
private theorem tally587 : Nat.count Nat.Prime 587 = 106 :=
  tally (a := 577) (width := 10) (inc := 1) tally577 (by decide +kernel)
private theorem tally593 : Nat.count Nat.Prime 593 = 107 :=
  tally (a := 587) (width := 6) (inc := 1) tally587 (by decide +kernel)
private theorem tally599 : Nat.count Nat.Prime 599 = 108 :=
  tally (a := 593) (width := 6) (inc := 1) tally593 (by decide +kernel)
private theorem tally601 : Nat.count Nat.Prime 601 = 109 :=
  tally (a := 599) (width := 2) (inc := 1) tally599 (by decide +kernel)
private theorem tally607 : Nat.count Nat.Prime 607 = 110 :=
  tally (a := 601) (width := 6) (inc := 1) tally601 (by decide +kernel)
private theorem tally613 : Nat.count Nat.Prime 613 = 111 :=
  tally (a := 607) (width := 6) (inc := 1) tally607 (by decide +kernel)
private theorem tally617 : Nat.count Nat.Prime 617 = 112 :=
  tally (a := 613) (width := 4) (inc := 1) tally613 (by decide +kernel)
private theorem tally619 : Nat.count Nat.Prime 619 = 113 :=
  tally (a := 617) (width := 2) (inc := 1) tally617 (by decide +kernel)
private theorem tally631 : Nat.count Nat.Prime 631 = 114 :=
  tally (a := 619) (width := 12) (inc := 1) tally619 (by decide +kernel)
private theorem tally641 : Nat.count Nat.Prime 641 = 115 :=
  tally (a := 631) (width := 10) (inc := 1) tally631 (by decide +kernel)
private theorem tally643 : Nat.count Nat.Prime 643 = 116 :=
  tally (a := 641) (width := 2) (inc := 1) tally641 (by decide +kernel)
private theorem tally647 : Nat.count Nat.Prime 647 = 117 :=
  tally (a := 643) (width := 4) (inc := 1) tally643 (by decide +kernel)
private theorem tally653 : Nat.count Nat.Prime 653 = 118 :=
  tally (a := 647) (width := 6) (inc := 1) tally647 (by decide +kernel)
private theorem tally659 : Nat.count Nat.Prime 659 = 119 :=
  tally (a := 653) (width := 6) (inc := 1) tally653 (by decide +kernel)
private theorem tally661 : Nat.count Nat.Prime 661 = 120 :=
  tally (a := 659) (width := 2) (inc := 1) tally659 (by decide +kernel)
private theorem tally673 : Nat.count Nat.Prime 673 = 121 :=
  tally (a := 661) (width := 12) (inc := 1) tally661 (by decide +kernel)
private theorem tally677 : Nat.count Nat.Prime 677 = 122 :=
  tally (a := 673) (width := 4) (inc := 1) tally673 (by decide +kernel)
private theorem tally683 : Nat.count Nat.Prime 683 = 123 :=
  tally (a := 677) (width := 6) (inc := 1) tally677 (by decide +kernel)
private theorem tally691 : Nat.count Nat.Prime 691 = 124 :=
  tally (a := 683) (width := 8) (inc := 1) tally683 (by decide +kernel)
private theorem tally701 : Nat.count Nat.Prime 701 = 125 :=
  tally (a := 691) (width := 10) (inc := 1) tally691 (by decide +kernel)
private theorem tally709 : Nat.count Nat.Prime 709 = 126 :=
  tally (a := 701) (width := 8) (inc := 1) tally701 (by decide +kernel)
private theorem tally719 : Nat.count Nat.Prime 719 = 127 :=
  tally (a := 709) (width := 10) (inc := 1) tally709 (by decide +kernel)
private theorem tally727 : Nat.count Nat.Prime 727 = 128 :=
  tally (a := 719) (width := 8) (inc := 1) tally719 (by decide +kernel)
private theorem tally733 : Nat.count Nat.Prime 733 = 129 :=
  tally (a := 727) (width := 6) (inc := 1) tally727 (by decide +kernel)
private theorem tally739 : Nat.count Nat.Prime 739 = 130 :=
  tally (a := 733) (width := 6) (inc := 1) tally733 (by decide +kernel)
private theorem tally743 : Nat.count Nat.Prime 743 = 131 :=
  tally (a := 739) (width := 4) (inc := 1) tally739 (by decide +kernel)
private theorem tally751 : Nat.count Nat.Prime 751 = 132 :=
  tally (a := 743) (width := 8) (inc := 1) tally743 (by decide +kernel)
private theorem tally757 : Nat.count Nat.Prime 757 = 133 :=
  tally (a := 751) (width := 6) (inc := 1) tally751 (by decide +kernel)
private theorem tally761 : Nat.count Nat.Prime 761 = 134 :=
  tally (a := 757) (width := 4) (inc := 1) tally757 (by decide +kernel)
private theorem tally768 : Nat.count Nat.Prime 768 = 135 :=
  tally (a := 761) (width := 7) (inc := 1) tally761 (by decide +kernel)
private theorem tally769 : Nat.count Nat.Prime 769 = 135 :=
  tally (a := 768) (width := 1) (inc := 0) tally768 (by decide +kernel)
private theorem tally773 : Nat.count Nat.Prime 773 = 136 :=
  tally (a := 769) (width := 4) (inc := 1) tally769 (by decide +kernel)
private theorem tally787 : Nat.count Nat.Prime 787 = 137 :=
  tally (a := 773) (width := 14) (inc := 1) tally773 (by decide +kernel)
private theorem tally797 : Nat.count Nat.Prime 797 = 138 :=
  tally (a := 787) (width := 10) (inc := 1) tally787 (by decide +kernel)
private theorem tally809 : Nat.count Nat.Prime 809 = 139 :=
  tally (a := 797) (width := 12) (inc := 1) tally797 (by decide +kernel)
private theorem tally811 : Nat.count Nat.Prime 811 = 140 :=
  tally (a := 809) (width := 2) (inc := 1) tally809 (by decide +kernel)
private theorem tally821 : Nat.count Nat.Prime 821 = 141 :=
  tally (a := 811) (width := 10) (inc := 1) tally811 (by decide +kernel)
private theorem tally823 : Nat.count Nat.Prime 823 = 142 :=
  tally (a := 821) (width := 2) (inc := 1) tally821 (by decide +kernel)
private theorem tally827 : Nat.count Nat.Prime 827 = 143 :=
  tally (a := 823) (width := 4) (inc := 1) tally823 (by decide +kernel)
private theorem tally829 : Nat.count Nat.Prime 829 = 144 :=
  tally (a := 827) (width := 2) (inc := 1) tally827 (by decide +kernel)
private theorem tally839 : Nat.count Nat.Prime 839 = 145 :=
  tally (a := 829) (width := 10) (inc := 1) tally829 (by decide +kernel)
private theorem tally853 : Nat.count Nat.Prime 853 = 146 :=
  tally (a := 839) (width := 14) (inc := 1) tally839 (by decide +kernel)
private theorem tally857 : Nat.count Nat.Prime 857 = 147 :=
  tally (a := 853) (width := 4) (inc := 1) tally853 (by decide +kernel)
private theorem tally859 : Nat.count Nat.Prime 859 = 148 :=
  tally (a := 857) (width := 2) (inc := 1) tally857 (by decide +kernel)
private theorem tally863 : Nat.count Nat.Prime 863 = 149 :=
  tally (a := 859) (width := 4) (inc := 1) tally859 (by decide +kernel)
private theorem tally877 : Nat.count Nat.Prime 877 = 150 :=
  tally (a := 863) (width := 14) (inc := 1) tally863 (by decide +kernel)
private theorem tally881 : Nat.count Nat.Prime 881 = 151 :=
  tally (a := 877) (width := 4) (inc := 1) tally877 (by decide +kernel)
private theorem tally883 : Nat.count Nat.Prime 883 = 152 :=
  tally (a := 881) (width := 2) (inc := 1) tally881 (by decide +kernel)
private theorem tally887 : Nat.count Nat.Prime 887 = 153 :=
  tally (a := 883) (width := 4) (inc := 1) tally883 (by decide +kernel)
private theorem tally907 : Nat.count Nat.Prime 907 = 154 :=
  tally (a := 887) (width := 20) (inc := 1) tally887 (by decide +kernel)
private theorem tally911 : Nat.count Nat.Prime 911 = 155 :=
  tally (a := 907) (width := 4) (inc := 1) tally907 (by decide +kernel)
private theorem tally919 : Nat.count Nat.Prime 919 = 156 :=
  tally (a := 911) (width := 8) (inc := 1) tally911 (by decide +kernel)
private theorem tally929 : Nat.count Nat.Prime 929 = 157 :=
  tally (a := 919) (width := 10) (inc := 1) tally919 (by decide +kernel)
private theorem tally937 : Nat.count Nat.Prime 937 = 158 :=
  tally (a := 929) (width := 8) (inc := 1) tally929 (by decide +kernel)
private theorem tally941 : Nat.count Nat.Prime 941 = 159 :=
  tally (a := 937) (width := 4) (inc := 1) tally937 (by decide +kernel)
private theorem tally947 : Nat.count Nat.Prime 947 = 160 :=
  tally (a := 941) (width := 6) (inc := 1) tally941 (by decide +kernel)
private theorem tally953 : Nat.count Nat.Prime 953 = 161 :=
  tally (a := 947) (width := 6) (inc := 1) tally947 (by decide +kernel)
private theorem tally967 : Nat.count Nat.Prime 967 = 162 :=
  tally (a := 953) (width := 14) (inc := 1) tally953 (by decide +kernel)
private theorem tally971 : Nat.count Nat.Prime 971 = 163 :=
  tally (a := 967) (width := 4) (inc := 1) tally967 (by decide +kernel)
private theorem tally977 : Nat.count Nat.Prime 977 = 164 :=
  tally (a := 971) (width := 6) (inc := 1) tally971 (by decide +kernel)
private theorem tally983 : Nat.count Nat.Prime 983 = 165 :=
  tally (a := 977) (width := 6) (inc := 1) tally977 (by decide +kernel)
private theorem tally991 : Nat.count Nat.Prime 991 = 166 :=
  tally (a := 983) (width := 8) (inc := 1) tally983 (by decide +kernel)
private theorem tally997 : Nat.count Nat.Prime 997 = 167 :=
  tally (a := 991) (width := 6) (inc := 1) tally991 (by decide +kernel)
private theorem tally1009 : Nat.count Nat.Prime 1009 = 168 :=
  tally (a := 997) (width := 12) (inc := 1) tally997 (by decide +kernel)
private theorem tally1013 : Nat.count Nat.Prime 1013 = 169 :=
  tally (a := 1009) (width := 4) (inc := 1) tally1009 (by decide +kernel)
private theorem tally1019 : Nat.count Nat.Prime 1019 = 170 :=
  tally (a := 1013) (width := 6) (inc := 1) tally1013 (by decide +kernel)
private theorem tally1021 : Nat.count Nat.Prime 1021 = 171 :=
  tally (a := 1019) (width := 2) (inc := 1) tally1019 (by decide +kernel)
private theorem tally1024 : Nat.count Nat.Prime 1024 = 172 :=
  tally (a := 1021) (width := 3) (inc := 1) tally1021 (by decide +kernel)
private theorem tally1031 : Nat.count Nat.Prime 1031 = 172 :=
  tally (a := 1024) (width := 7) (inc := 0) tally1024 (by decide +kernel)
private theorem tally1033 : Nat.count Nat.Prime 1033 = 173 :=
  tally (a := 1031) (width := 2) (inc := 1) tally1031 (by decide +kernel)
private theorem tally1039 : Nat.count Nat.Prime 1039 = 174 :=
  tally (a := 1033) (width := 6) (inc := 1) tally1033 (by decide +kernel)
private theorem tally1049 : Nat.count Nat.Prime 1049 = 175 :=
  tally (a := 1039) (width := 10) (inc := 1) tally1039 (by decide +kernel)
private theorem tally1051 : Nat.count Nat.Prime 1051 = 176 :=
  tally (a := 1049) (width := 2) (inc := 1) tally1049 (by decide +kernel)
private theorem tally1061 : Nat.count Nat.Prime 1061 = 177 :=
  tally (a := 1051) (width := 10) (inc := 1) tally1051 (by decide +kernel)
private theorem tally1063 : Nat.count Nat.Prime 1063 = 178 :=
  tally (a := 1061) (width := 2) (inc := 1) tally1061 (by decide +kernel)
private theorem tally1069 : Nat.count Nat.Prime 1069 = 179 :=
  tally (a := 1063) (width := 6) (inc := 1) tally1063 (by decide +kernel)
private theorem tally1087 : Nat.count Nat.Prime 1087 = 180 :=
  tally (a := 1069) (width := 18) (inc := 1) tally1069 (by decide +kernel)
private theorem tally1091 : Nat.count Nat.Prime 1091 = 181 :=
  tally (a := 1087) (width := 4) (inc := 1) tally1087 (by decide +kernel)
private theorem tally1093 : Nat.count Nat.Prime 1093 = 182 :=
  tally (a := 1091) (width := 2) (inc := 1) tally1091 (by decide +kernel)
private theorem tally1097 : Nat.count Nat.Prime 1097 = 183 :=
  tally (a := 1093) (width := 4) (inc := 1) tally1093 (by decide +kernel)
private theorem tally1103 : Nat.count Nat.Prime 1103 = 184 :=
  tally (a := 1097) (width := 6) (inc := 1) tally1097 (by decide +kernel)
private theorem tally1109 : Nat.count Nat.Prime 1109 = 185 :=
  tally (a := 1103) (width := 6) (inc := 1) tally1103 (by decide +kernel)
private theorem tally1117 : Nat.count Nat.Prime 1117 = 186 :=
  tally (a := 1109) (width := 8) (inc := 1) tally1109 (by decide +kernel)
private theorem tally1123 : Nat.count Nat.Prime 1123 = 187 :=
  tally (a := 1117) (width := 6) (inc := 1) tally1117 (by decide +kernel)
private theorem tally1129 : Nat.count Nat.Prime 1129 = 188 :=
  tally (a := 1123) (width := 6) (inc := 1) tally1123 (by decide +kernel)
private theorem tally1151 : Nat.count Nat.Prime 1151 = 189 :=
  tally (a := 1129) (width := 22) (inc := 1) tally1129 (by decide +kernel)
private theorem tally1153 : Nat.count Nat.Prime 1153 = 190 :=
  tally (a := 1151) (width := 2) (inc := 1) tally1151 (by decide +kernel)
private theorem tally1163 : Nat.count Nat.Prime 1163 = 191 :=
  tally (a := 1153) (width := 10) (inc := 1) tally1153 (by decide +kernel)
private theorem tally1171 : Nat.count Nat.Prime 1171 = 192 :=
  tally (a := 1163) (width := 8) (inc := 1) tally1163 (by decide +kernel)
private theorem tally1181 : Nat.count Nat.Prime 1181 = 193 :=
  tally (a := 1171) (width := 10) (inc := 1) tally1171 (by decide +kernel)
private theorem tally1187 : Nat.count Nat.Prime 1187 = 194 :=
  tally (a := 1181) (width := 6) (inc := 1) tally1181 (by decide +kernel)
private theorem tally1193 : Nat.count Nat.Prime 1193 = 195 :=
  tally (a := 1187) (width := 6) (inc := 1) tally1187 (by decide +kernel)
private theorem tally1201 : Nat.count Nat.Prime 1201 = 196 :=
  tally (a := 1193) (width := 8) (inc := 1) tally1193 (by decide +kernel)
private theorem tally1213 : Nat.count Nat.Prime 1213 = 197 :=
  tally (a := 1201) (width := 12) (inc := 1) tally1201 (by decide +kernel)
private theorem tally1217 : Nat.count Nat.Prime 1217 = 198 :=
  tally (a := 1213) (width := 4) (inc := 1) tally1213 (by decide +kernel)
private theorem tally1223 : Nat.count Nat.Prime 1223 = 199 :=
  tally (a := 1217) (width := 6) (inc := 1) tally1217 (by decide +kernel)
private theorem tally1229 : Nat.count Nat.Prime 1229 = 200 :=
  tally (a := 1223) (width := 6) (inc := 1) tally1223 (by decide +kernel)
private theorem tally1231 : Nat.count Nat.Prime 1231 = 201 :=
  tally (a := 1229) (width := 2) (inc := 1) tally1229 (by decide +kernel)
private theorem tally1237 : Nat.count Nat.Prime 1237 = 202 :=
  tally (a := 1231) (width := 6) (inc := 1) tally1231 (by decide +kernel)
private theorem tally1249 : Nat.count Nat.Prime 1249 = 203 :=
  tally (a := 1237) (width := 12) (inc := 1) tally1237 (by decide +kernel)
private theorem tally1259 : Nat.count Nat.Prime 1259 = 204 :=
  tally (a := 1249) (width := 10) (inc := 1) tally1249 (by decide +kernel)
private theorem tally1277 : Nat.count Nat.Prime 1277 = 205 :=
  tally (a := 1259) (width := 18) (inc := 1) tally1259 (by decide +kernel)
private theorem tally1279 : Nat.count Nat.Prime 1279 = 206 :=
  tally (a := 1277) (width := 2) (inc := 1) tally1277 (by decide +kernel)
private theorem tally1280 : Nat.count Nat.Prime 1280 = 207 :=
  tally (a := 1279) (width := 1) (inc := 1) tally1279 (by decide +kernel)
private theorem tally1283 : Nat.count Nat.Prime 1283 = 207 :=
  tally (a := 1280) (width := 3) (inc := 0) tally1280 (by decide +kernel)
private theorem tally1289 : Nat.count Nat.Prime 1289 = 208 :=
  tally (a := 1283) (width := 6) (inc := 1) tally1283 (by decide +kernel)
private theorem tally1291 : Nat.count Nat.Prime 1291 = 209 :=
  tally (a := 1289) (width := 2) (inc := 1) tally1289 (by decide +kernel)
private theorem tally1297 : Nat.count Nat.Prime 1297 = 210 :=
  tally (a := 1291) (width := 6) (inc := 1) tally1291 (by decide +kernel)
private theorem tally1301 : Nat.count Nat.Prime 1301 = 211 :=
  tally (a := 1297) (width := 4) (inc := 1) tally1297 (by decide +kernel)
private theorem tally1303 : Nat.count Nat.Prime 1303 = 212 :=
  tally (a := 1301) (width := 2) (inc := 1) tally1301 (by decide +kernel)
private theorem tally1307 : Nat.count Nat.Prime 1307 = 213 :=
  tally (a := 1303) (width := 4) (inc := 1) tally1303 (by decide +kernel)
private theorem tally1319 : Nat.count Nat.Prime 1319 = 214 :=
  tally (a := 1307) (width := 12) (inc := 1) tally1307 (by decide +kernel)
private theorem tally1321 : Nat.count Nat.Prime 1321 = 215 :=
  tally (a := 1319) (width := 2) (inc := 1) tally1319 (by decide +kernel)
private theorem tally1327 : Nat.count Nat.Prime 1327 = 216 :=
  tally (a := 1321) (width := 6) (inc := 1) tally1321 (by decide +kernel)
private theorem tally1361 : Nat.count Nat.Prime 1361 = 217 :=
  tally (a := 1327) (width := 34) (inc := 1) tally1327 (by decide +kernel)
private theorem tally1367 : Nat.count Nat.Prime 1367 = 218 :=
  tally (a := 1361) (width := 6) (inc := 1) tally1361 (by decide +kernel)
private theorem tally1373 : Nat.count Nat.Prime 1373 = 219 :=
  tally (a := 1367) (width := 6) (inc := 1) tally1367 (by decide +kernel)
private theorem tally1381 : Nat.count Nat.Prime 1381 = 220 :=
  tally (a := 1373) (width := 8) (inc := 1) tally1373 (by decide +kernel)
private theorem tally1399 : Nat.count Nat.Prime 1399 = 221 :=
  tally (a := 1381) (width := 18) (inc := 1) tally1381 (by decide +kernel)
private theorem tally1409 : Nat.count Nat.Prime 1409 = 222 :=
  tally (a := 1399) (width := 10) (inc := 1) tally1399 (by decide +kernel)
private theorem tally1423 : Nat.count Nat.Prime 1423 = 223 :=
  tally (a := 1409) (width := 14) (inc := 1) tally1409 (by decide +kernel)
private theorem tally1427 : Nat.count Nat.Prime 1427 = 224 :=
  tally (a := 1423) (width := 4) (inc := 1) tally1423 (by decide +kernel)
private theorem tally1429 : Nat.count Nat.Prime 1429 = 225 :=
  tally (a := 1427) (width := 2) (inc := 1) tally1427 (by decide +kernel)
private theorem tally1433 : Nat.count Nat.Prime 1433 = 226 :=
  tally (a := 1429) (width := 4) (inc := 1) tally1429 (by decide +kernel)
private theorem tally1439 : Nat.count Nat.Prime 1439 = 227 :=
  tally (a := 1433) (width := 6) (inc := 1) tally1433 (by decide +kernel)
private theorem tally1447 : Nat.count Nat.Prime 1447 = 228 :=
  tally (a := 1439) (width := 8) (inc := 1) tally1439 (by decide +kernel)
private theorem tally1451 : Nat.count Nat.Prime 1451 = 229 :=
  tally (a := 1447) (width := 4) (inc := 1) tally1447 (by decide +kernel)
private theorem tally1453 : Nat.count Nat.Prime 1453 = 230 :=
  tally (a := 1451) (width := 2) (inc := 1) tally1451 (by decide +kernel)
private theorem tally1459 : Nat.count Nat.Prime 1459 = 231 :=
  tally (a := 1453) (width := 6) (inc := 1) tally1453 (by decide +kernel)
private theorem tally1471 : Nat.count Nat.Prime 1471 = 232 :=
  tally (a := 1459) (width := 12) (inc := 1) tally1459 (by decide +kernel)
private theorem tally1481 : Nat.count Nat.Prime 1481 = 233 :=
  tally (a := 1471) (width := 10) (inc := 1) tally1471 (by decide +kernel)
private theorem tally1483 : Nat.count Nat.Prime 1483 = 234 :=
  tally (a := 1481) (width := 2) (inc := 1) tally1481 (by decide +kernel)
private theorem tally1487 : Nat.count Nat.Prime 1487 = 235 :=
  tally (a := 1483) (width := 4) (inc := 1) tally1483 (by decide +kernel)
private theorem tally1489 : Nat.count Nat.Prime 1489 = 236 :=
  tally (a := 1487) (width := 2) (inc := 1) tally1487 (by decide +kernel)
private theorem tally1493 : Nat.count Nat.Prime 1493 = 237 :=
  tally (a := 1489) (width := 4) (inc := 1) tally1489 (by decide +kernel)
private theorem tally1499 : Nat.count Nat.Prime 1499 = 238 :=
  tally (a := 1493) (width := 6) (inc := 1) tally1493 (by decide +kernel)
private theorem tally1511 : Nat.count Nat.Prime 1511 = 239 :=
  tally (a := 1499) (width := 12) (inc := 1) tally1499 (by decide +kernel)
private theorem tally1523 : Nat.count Nat.Prime 1523 = 240 :=
  tally (a := 1511) (width := 12) (inc := 1) tally1511 (by decide +kernel)
private theorem tally1531 : Nat.count Nat.Prime 1531 = 241 :=
  tally (a := 1523) (width := 8) (inc := 1) tally1523 (by decide +kernel)
private theorem tally1536 : Nat.count Nat.Prime 1536 = 242 :=
  tally (a := 1531) (width := 5) (inc := 1) tally1531 (by decide +kernel)
private theorem tally1543 : Nat.count Nat.Prime 1543 = 242 :=
  tally (a := 1536) (width := 7) (inc := 0) tally1536 (by decide +kernel)
private theorem tally1549 : Nat.count Nat.Prime 1549 = 243 :=
  tally (a := 1543) (width := 6) (inc := 1) tally1543 (by decide +kernel)
private theorem tally1553 : Nat.count Nat.Prime 1553 = 244 :=
  tally (a := 1549) (width := 4) (inc := 1) tally1549 (by decide +kernel)
private theorem tally1559 : Nat.count Nat.Prime 1559 = 245 :=
  tally (a := 1553) (width := 6) (inc := 1) tally1553 (by decide +kernel)
private theorem tally1567 : Nat.count Nat.Prime 1567 = 246 :=
  tally (a := 1559) (width := 8) (inc := 1) tally1559 (by decide +kernel)
private theorem tally1571 : Nat.count Nat.Prime 1571 = 247 :=
  tally (a := 1567) (width := 4) (inc := 1) tally1567 (by decide +kernel)
private theorem tally1579 : Nat.count Nat.Prime 1579 = 248 :=
  tally (a := 1571) (width := 8) (inc := 1) tally1571 (by decide +kernel)
private theorem tally1583 : Nat.count Nat.Prime 1583 = 249 :=
  tally (a := 1579) (width := 4) (inc := 1) tally1579 (by decide +kernel)
private theorem tally1597 : Nat.count Nat.Prime 1597 = 250 :=
  tally (a := 1583) (width := 14) (inc := 1) tally1583 (by decide +kernel)
private theorem tally1601 : Nat.count Nat.Prime 1601 = 251 :=
  tally (a := 1597) (width := 4) (inc := 1) tally1597 (by decide +kernel)
private theorem tally1607 : Nat.count Nat.Prime 1607 = 252 :=
  tally (a := 1601) (width := 6) (inc := 1) tally1601 (by decide +kernel)
private theorem tally1609 : Nat.count Nat.Prime 1609 = 253 :=
  tally (a := 1607) (width := 2) (inc := 1) tally1607 (by decide +kernel)
private theorem tally1613 : Nat.count Nat.Prime 1613 = 254 :=
  tally (a := 1609) (width := 4) (inc := 1) tally1609 (by decide +kernel)
private theorem tally1619 : Nat.count Nat.Prime 1619 = 255 :=
  tally (a := 1613) (width := 6) (inc := 1) tally1613 (by decide +kernel)
private theorem tally1621 : Nat.count Nat.Prime 1621 = 256 :=
  tally (a := 1619) (width := 2) (inc := 1) tally1619 (by decide +kernel)
private theorem tally1627 : Nat.count Nat.Prime 1627 = 257 :=
  tally (a := 1621) (width := 6) (inc := 1) tally1621 (by decide +kernel)
private theorem tally1637 : Nat.count Nat.Prime 1637 = 258 :=
  tally (a := 1627) (width := 10) (inc := 1) tally1627 (by decide +kernel)
private theorem tally1657 : Nat.count Nat.Prime 1657 = 259 :=
  tally (a := 1637) (width := 20) (inc := 1) tally1637 (by decide +kernel)
private theorem tally1663 : Nat.count Nat.Prime 1663 = 260 :=
  tally (a := 1657) (width := 6) (inc := 1) tally1657 (by decide +kernel)
private theorem tally1667 : Nat.count Nat.Prime 1667 = 261 :=
  tally (a := 1663) (width := 4) (inc := 1) tally1663 (by decide +kernel)
private theorem tally1669 : Nat.count Nat.Prime 1669 = 262 :=
  tally (a := 1667) (width := 2) (inc := 1) tally1667 (by decide +kernel)
private theorem tally1693 : Nat.count Nat.Prime 1693 = 263 :=
  tally (a := 1669) (width := 24) (inc := 1) tally1669 (by decide +kernel)
private theorem tally1697 : Nat.count Nat.Prime 1697 = 264 :=
  tally (a := 1693) (width := 4) (inc := 1) tally1693 (by decide +kernel)
private theorem tally1699 : Nat.count Nat.Prime 1699 = 265 :=
  tally (a := 1697) (width := 2) (inc := 1) tally1697 (by decide +kernel)
private theorem tally1709 : Nat.count Nat.Prime 1709 = 266 :=
  tally (a := 1699) (width := 10) (inc := 1) tally1699 (by decide +kernel)
private theorem tally1721 : Nat.count Nat.Prime 1721 = 267 :=
  tally (a := 1709) (width := 12) (inc := 1) tally1709 (by decide +kernel)
private theorem tally1723 : Nat.count Nat.Prime 1723 = 268 :=
  tally (a := 1721) (width := 2) (inc := 1) tally1721 (by decide +kernel)
private theorem tally1733 : Nat.count Nat.Prime 1733 = 269 :=
  tally (a := 1723) (width := 10) (inc := 1) tally1723 (by decide +kernel)
private theorem tally1741 : Nat.count Nat.Prime 1741 = 270 :=
  tally (a := 1733) (width := 8) (inc := 1) tally1733 (by decide +kernel)
private theorem tally1747 : Nat.count Nat.Prime 1747 = 271 :=
  tally (a := 1741) (width := 6) (inc := 1) tally1741 (by decide +kernel)
private theorem tally1753 : Nat.count Nat.Prime 1753 = 272 :=
  tally (a := 1747) (width := 6) (inc := 1) tally1747 (by decide +kernel)
private theorem tally1759 : Nat.count Nat.Prime 1759 = 273 :=
  tally (a := 1753) (width := 6) (inc := 1) tally1753 (by decide +kernel)
private theorem tally1777 : Nat.count Nat.Prime 1777 = 274 :=
  tally (a := 1759) (width := 18) (inc := 1) tally1759 (by decide +kernel)
private theorem tally1783 : Nat.count Nat.Prime 1783 = 275 :=
  tally (a := 1777) (width := 6) (inc := 1) tally1777 (by decide +kernel)
private theorem tally1787 : Nat.count Nat.Prime 1787 = 276 :=
  tally (a := 1783) (width := 4) (inc := 1) tally1783 (by decide +kernel)
private theorem tally1789 : Nat.count Nat.Prime 1789 = 277 :=
  tally (a := 1787) (width := 2) (inc := 1) tally1787 (by decide +kernel)
private theorem tally1792 : Nat.count Nat.Prime 1792 = 278 :=
  tally (a := 1789) (width := 3) (inc := 1) tally1789 (by decide +kernel)
private theorem tally1801 : Nat.count Nat.Prime 1801 = 278 :=
  tally (a := 1792) (width := 9) (inc := 0) tally1792 (by decide +kernel)
private theorem tally1811 : Nat.count Nat.Prime 1811 = 279 :=
  tally (a := 1801) (width := 10) (inc := 1) tally1801 (by decide +kernel)
private theorem tally1823 : Nat.count Nat.Prime 1823 = 280 :=
  tally (a := 1811) (width := 12) (inc := 1) tally1811 (by decide +kernel)
private theorem tally1831 : Nat.count Nat.Prime 1831 = 281 :=
  tally (a := 1823) (width := 8) (inc := 1) tally1823 (by decide +kernel)
private theorem tally1847 : Nat.count Nat.Prime 1847 = 282 :=
  tally (a := 1831) (width := 16) (inc := 1) tally1831 (by decide +kernel)
private theorem tally1861 : Nat.count Nat.Prime 1861 = 283 :=
  tally (a := 1847) (width := 14) (inc := 1) tally1847 (by decide +kernel)
private theorem tally1867 : Nat.count Nat.Prime 1867 = 284 :=
  tally (a := 1861) (width := 6) (inc := 1) tally1861 (by decide +kernel)
private theorem tally1871 : Nat.count Nat.Prime 1871 = 285 :=
  tally (a := 1867) (width := 4) (inc := 1) tally1867 (by decide +kernel)
private theorem tally1873 : Nat.count Nat.Prime 1873 = 286 :=
  tally (a := 1871) (width := 2) (inc := 1) tally1871 (by decide +kernel)
private theorem tally1877 : Nat.count Nat.Prime 1877 = 287 :=
  tally (a := 1873) (width := 4) (inc := 1) tally1873 (by decide +kernel)
private theorem tally1879 : Nat.count Nat.Prime 1879 = 288 :=
  tally (a := 1877) (width := 2) (inc := 1) tally1877 (by decide +kernel)
private theorem tally1889 : Nat.count Nat.Prime 1889 = 289 :=
  tally (a := 1879) (width := 10) (inc := 1) tally1879 (by decide +kernel)
private theorem tally1901 : Nat.count Nat.Prime 1901 = 290 :=
  tally (a := 1889) (width := 12) (inc := 1) tally1889 (by decide +kernel)
private theorem tally1907 : Nat.count Nat.Prime 1907 = 291 :=
  tally (a := 1901) (width := 6) (inc := 1) tally1901 (by decide +kernel)
private theorem tally1913 : Nat.count Nat.Prime 1913 = 292 :=
  tally (a := 1907) (width := 6) (inc := 1) tally1907 (by decide +kernel)
private theorem tally1931 : Nat.count Nat.Prime 1931 = 293 :=
  tally (a := 1913) (width := 18) (inc := 1) tally1913 (by decide +kernel)
private theorem tally1933 : Nat.count Nat.Prime 1933 = 294 :=
  tally (a := 1931) (width := 2) (inc := 1) tally1931 (by decide +kernel)
private theorem tally1949 : Nat.count Nat.Prime 1949 = 295 :=
  tally (a := 1933) (width := 16) (inc := 1) tally1933 (by decide +kernel)
private theorem tally1951 : Nat.count Nat.Prime 1951 = 296 :=
  tally (a := 1949) (width := 2) (inc := 1) tally1949 (by decide +kernel)
private theorem tally1973 : Nat.count Nat.Prime 1973 = 297 :=
  tally (a := 1951) (width := 22) (inc := 1) tally1951 (by decide +kernel)
private theorem tally1979 : Nat.count Nat.Prime 1979 = 298 :=
  tally (a := 1973) (width := 6) (inc := 1) tally1973 (by decide +kernel)
private theorem tally1987 : Nat.count Nat.Prime 1987 = 299 :=
  tally (a := 1979) (width := 8) (inc := 1) tally1979 (by decide +kernel)
private theorem tally2048 : Nat.count Nat.Prime 2048 = 309 :=
  tally (a := 1987) (width := 61) (inc := 10) tally1987 (by decide +kernel)
private theorem tally2304 : Nat.count Nat.Prime 2304 = 342 :=
  tally (a := 2048) (width := 256) (inc := 33) tally2048 (by decide +kernel)
private theorem tally2560 : Nat.count Nat.Prime 2560 = 375 :=
  tally (a := 2304) (width := 256) (inc := 33) tally2304 (by decide +kernel)
private theorem tally2816 : Nat.count Nat.Prime 2816 = 409 :=
  tally (a := 2560) (width := 256) (inc := 34) tally2560 (by decide +kernel)
private theorem tally3072 : Nat.count Nat.Prime 3072 = 439 :=
  tally (a := 2816) (width := 256) (inc := 30) tally2816 (by decide +kernel)
private theorem tally3328 : Nat.count Nat.Prime 3328 = 468 :=
  tally (a := 3072) (width := 256) (inc := 29) tally3072 (by decide +kernel)
private theorem tally3584 : Nat.count Nat.Prime 3584 = 502 :=
  tally (a := 3328) (width := 256) (inc := 34) tally3328 (by decide +kernel)
private theorem tally3840 : Nat.count Nat.Prime 3840 = 532 :=
  tally (a := 3584) (width := 256) (inc := 30) tally3584 (by decide +kernel)
private theorem tally3851 : Nat.count Nat.Prime 3851 = 533 :=
  tally (a := 3840) (width := 11) (inc := 1) tally3840 (by decide +kernel)
private theorem tally3907 : Nat.count Nat.Prime 3907 = 539 :=
  tally (a := 3851) (width := 56) (inc := 6) tally3851 (by decide +kernel)
private theorem tally3917 : Nat.count Nat.Prime 3917 = 541 :=
  tally (a := 3907) (width := 10) (inc := 2) tally3907 (by decide +kernel)
private theorem tally3929 : Nat.count Nat.Prime 3929 = 544 :=
  tally (a := 3917) (width := 12) (inc := 3) tally3917 (by decide +kernel)
private theorem tally3989 : Nat.count Nat.Prime 3989 = 549 :=
  tally (a := 3929) (width := 60) (inc := 5) tally3929 (by decide +kernel)
private theorem tally4001 : Nat.count Nat.Prime 4001 = 550 :=
  tally (a := 3989) (width := 12) (inc := 1) tally3989 (by decide +kernel)
private theorem tally4007 : Nat.count Nat.Prime 4007 = 552 :=
  tally (a := 4001) (width := 6) (inc := 2) tally4001 (by decide +kernel)
private theorem tally4019 : Nat.count Nat.Prime 4019 = 554 :=
  tally (a := 4007) (width := 12) (inc := 2) tally4007 (by decide +kernel)
private theorem tally4027 : Nat.count Nat.Prime 4027 = 556 :=
  tally (a := 4019) (width := 8) (inc := 2) tally4019 (by decide +kernel)
private theorem tally4049 : Nat.count Nat.Prime 4049 = 557 :=
  tally (a := 4027) (width := 22) (inc := 1) tally4027 (by decide +kernel)
private theorem tally4051 : Nat.count Nat.Prime 4051 = 558 :=
  tally (a := 4049) (width := 2) (inc := 1) tally4049 (by decide +kernel)
private theorem tally4057 : Nat.count Nat.Prime 4057 = 559 :=
  tally (a := 4051) (width := 6) (inc := 1) tally4051 (by decide +kernel)
private theorem tally4096 : Nat.count Nat.Prime 4096 = 564 :=
  tally (a := 4057) (width := 39) (inc := 5) tally4057 (by decide +kernel)
private theorem tally4111 : Nat.count Nat.Prime 4111 = 565 :=
  tally (a := 4096) (width := 15) (inc := 1) tally4096 (by decide +kernel)
private theorem tally4127 : Nat.count Nat.Prime 4127 = 566 :=
  tally (a := 4111) (width := 16) (inc := 1) tally4111 (by decide +kernel)
private theorem tally4153 : Nat.count Nat.Prime 4153 = 570 :=
  tally (a := 4127) (width := 26) (inc := 4) tally4127 (by decide +kernel)
private theorem tally4159 : Nat.count Nat.Prime 4159 = 572 :=
  tally (a := 4153) (width := 6) (inc := 2) tally4153 (by decide +kernel)
private theorem tally4177 : Nat.count Nat.Prime 4177 = 573 :=
  tally (a := 4159) (width := 18) (inc := 1) tally4159 (by decide +kernel)
private theorem tally4201 : Nat.count Nat.Prime 4201 = 574 :=
  tally (a := 4177) (width := 24) (inc := 1) tally4177 (by decide +kernel)
private theorem tally4211 : Nat.count Nat.Prime 4211 = 575 :=
  tally (a := 4201) (width := 10) (inc := 1) tally4201 (by decide +kernel)
private theorem tally4217 : Nat.count Nat.Prime 4217 = 576 :=
  tally (a := 4211) (width := 6) (inc := 1) tally4211 (by decide +kernel)
private theorem tally4231 : Nat.count Nat.Prime 4231 = 579 :=
  tally (a := 4217) (width := 14) (inc := 3) tally4217 (by decide +kernel)
private theorem tally4241 : Nat.count Nat.Prime 4241 = 580 :=
  tally (a := 4231) (width := 10) (inc := 1) tally4231 (by decide +kernel)
private theorem tally4243 : Nat.count Nat.Prime 4243 = 581 :=
  tally (a := 4241) (width := 2) (inc := 1) tally4241 (by decide +kernel)
private theorem tally4253 : Nat.count Nat.Prime 4253 = 582 :=
  tally (a := 4243) (width := 10) (inc := 1) tally4243 (by decide +kernel)
private theorem tally4273 : Nat.count Nat.Prime 4273 = 586 :=
  tally (a := 4253) (width := 20) (inc := 4) tally4253 (by decide +kernel)
private theorem tally4283 : Nat.count Nat.Prime 4283 = 587 :=
  tally (a := 4273) (width := 10) (inc := 1) tally4273 (by decide +kernel)
private theorem tally4337 : Nat.count Nat.Prime 4337 = 591 :=
  tally (a := 4283) (width := 54) (inc := 4) tally4283 (by decide +kernel)
private theorem tally4339 : Nat.count Nat.Prime 4339 = 592 :=
  tally (a := 4337) (width := 2) (inc := 1) tally4337 (by decide +kernel)
private theorem tally4352 : Nat.count Nat.Prime 4352 = 594 :=
  tally (a := 4339) (width := 13) (inc := 2) tally4339 (by decide +kernel)
private theorem tally4357 : Nat.count Nat.Prime 4357 = 594 :=
  tally (a := 4352) (width := 5) (inc := 0) tally4352 (by decide +kernel)
private theorem tally4373 : Nat.count Nat.Prime 4373 = 596 :=
  tally (a := 4357) (width := 16) (inc := 2) tally4357 (by decide +kernel)
private theorem tally4608 : Nat.count Nat.Prime 4608 = 623 :=
  tally (a := 4373) (width := 235) (inc := 27) tally4373 (by decide +kernel)
private theorem tally4864 : Nat.count Nat.Prime 4864 = 651 :=
  tally (a := 4608) (width := 256) (inc := 28) tally4608 (by decide +kernel)
private theorem tally5120 : Nat.count Nat.Prime 5120 = 685 :=
  tally (a := 4864) (width := 256) (inc := 34) tally4864 (by decide +kernel)
private theorem tally5376 : Nat.count Nat.Prime 5376 = 708 :=
  tally (a := 5120) (width := 256) (inc := 23) tally5120 (by decide +kernel)
private theorem tally5632 : Nat.count Nat.Prime 5632 = 739 :=
  tally (a := 5376) (width := 256) (inc := 31) tally5376 (by decide +kernel)
private theorem tally5888 : Nat.count Nat.Prime 5888 = 775 :=
  tally (a := 5632) (width := 256) (inc := 36) tally5632 (by decide +kernel)
private theorem tally6144 : Nat.count Nat.Prime 6144 = 801 :=
  tally (a := 5888) (width := 256) (inc := 26) tally5888 (by decide +kernel)
private theorem tally6400 : Nat.count Nat.Prime 6400 = 834 :=
  tally (a := 6144) (width := 256) (inc := 33) tally6144 (by decide +kernel)
private theorem tally6656 : Nat.count Nat.Prime 6656 = 857 :=
  tally (a := 6400) (width := 256) (inc := 23) tally6400 (by decide +kernel)
private theorem tally6912 : Nat.count Nat.Prime 6912 = 889 :=
  tally (a := 6656) (width := 256) (inc := 32) tally6656 (by decide +kernel)
private theorem tally7168 : Nat.count Nat.Prime 7168 = 916 :=
  tally (a := 6912) (width := 256) (inc := 27) tally6912 (by decide +kernel)
private theorem tally7424 : Nat.count Nat.Prime 7424 = 941 :=
  tally (a := 7168) (width := 256) (inc := 25) tally7168 (by decide +kernel)
private theorem tally7680 : Nat.count Nat.Prime 7680 = 973 :=
  tally (a := 7424) (width := 256) (inc := 32) tally7424 (by decide +kernel)
private theorem tally7936 : Nat.count Nat.Prime 7936 = 1002 :=
  tally (a := 7680) (width := 256) (inc := 29) tally7680 (by decide +kernel)
private theorem tally8192 : Nat.count Nat.Prime 8192 = 1028 :=
  tally (a := 7936) (width := 256) (inc := 26) tally7936 (by decide +kernel)
private theorem tally8448 : Nat.count Nat.Prime 8448 = 1057 :=
  tally (a := 8192) (width := 256) (inc := 29) tally8192 (by decide +kernel)
private theorem tally8704 : Nat.count Nat.Prime 8704 = 1084 :=
  tally (a := 8448) (width := 256) (inc := 27) tally8448 (by decide +kernel)
private theorem tally8960 : Nat.count Nat.Prime 8960 = 1113 :=
  tally (a := 8704) (width := 256) (inc := 29) tally8704 (by decide +kernel)
private theorem tally9216 : Nat.count Nat.Prime 9216 = 1142 :=
  tally (a := 8960) (width := 256) (inc := 29) tally8960 (by decide +kernel)
private theorem tally9472 : Nat.count Nat.Prime 9472 = 1173 :=
  tally (a := 9216) (width := 256) (inc := 31) tally9216 (by decide +kernel)
private theorem tally9728 : Nat.count Nat.Prime 9728 = 1199 :=
  tally (a := 9472) (width := 256) (inc := 26) tally9472 (by decide +kernel)
private theorem tally9984 : Nat.count Nat.Prime 9984 = 1229 :=
  tally (a := 9728) (width := 256) (inc := 30) tally9728 (by decide +kernel)
private theorem tally10240 : Nat.count Nat.Prime 10240 = 1254 :=
  tally (a := 9984) (width := 256) (inc := 25) tally9984 (by decide +kernel)
private theorem tally10496 : Nat.count Nat.Prime 10496 = 1283 :=
  tally (a := 10240) (width := 256) (inc := 29) tally10240 (by decide +kernel)
private theorem tally10589 : Nat.count Nat.Prime 10589 = 1290 :=
  tally (a := 10496) (width := 93) (inc := 7) tally10496 (by decide +kernel)
private theorem tally10752 : Nat.count Nat.Prime 10752 = 1310 :=
  tally (a := 10589) (width := 163) (inc := 20) tally10589 (by decide +kernel)
private theorem tally10831 : Nat.count Nat.Prime 10831 = 1315 :=
  tally (a := 10752) (width := 79) (inc := 5) tally10752 (by decide +kernel)
private theorem tally10837 : Nat.count Nat.Prime 10837 = 1316 :=
  tally (a := 10831) (width := 6) (inc := 1) tally10831 (by decide +kernel)
private theorem tally10859 : Nat.count Nat.Prime 10859 = 1319 :=
  tally (a := 10837) (width := 22) (inc := 3) tally10837 (by decide +kernel)
private theorem tally10937 : Nat.count Nat.Prime 10937 = 1327 :=
  tally (a := 10859) (width := 78) (inc := 8) tally10859 (by decide +kernel)
private theorem tally10939 : Nat.count Nat.Prime 10939 = 1328 :=
  tally (a := 10937) (width := 2) (inc := 1) tally10937 (by decide +kernel)
private theorem tally10949 : Nat.count Nat.Prime 10949 = 1329 :=
  tally (a := 10939) (width := 10) (inc := 1) tally10939 (by decide +kernel)
private theorem tally10979 : Nat.count Nat.Prime 10979 = 1332 :=
  tally (a := 10949) (width := 30) (inc := 3) tally10949 (by decide +kernel)
private theorem tally11008 : Nat.count Nat.Prime 11008 = 1336 :=
  tally (a := 10979) (width := 29) (inc := 4) tally10979 (by decide +kernel)
private theorem tally11264 : Nat.count Nat.Prime 11264 = 1362 :=
  tally (a := 11008) (width := 256) (inc := 26) tally11008 (by decide +kernel)
private theorem tally11467 : Nat.count Nat.Prime 11467 = 1381 :=
  tally (a := 11264) (width := 203) (inc := 19) tally11264 (by decide +kernel)
private theorem tally11489 : Nat.count Nat.Prime 11489 = 1384 :=
  tally (a := 11467) (width := 22) (inc := 3) tally11467 (by decide +kernel)
private theorem tally11520 : Nat.count Nat.Prime 11520 = 1389 :=
  tally (a := 11489) (width := 31) (inc := 5) tally11489 (by decide +kernel)
private theorem tally11551 : Nat.count Nat.Prime 11551 = 1391 :=
  tally (a := 11520) (width := 31) (inc := 2) tally11520 (by decide +kernel)
private theorem tally11579 : Nat.count Nat.Prime 11579 = 1392 :=
  tally (a := 11551) (width := 28) (inc := 1) tally11551 (by decide +kernel)
private theorem tally11597 : Nat.count Nat.Prime 11597 = 1395 :=
  tally (a := 11579) (width := 18) (inc := 3) tally11579 (by decide +kernel)
private theorem tally11776 : Nat.count Nat.Prime 11776 = 1409 :=
  tally (a := 11597) (width := 179) (inc := 14) tally11597 (by decide +kernel)
private theorem tally12032 : Nat.count Nat.Prime 12032 = 1440 :=
  tally (a := 11776) (width := 256) (inc := 31) tally11776 (by decide +kernel)
private theorem tally12288 : Nat.count Nat.Prime 12288 = 1469 :=
  tally (a := 12032) (width := 256) (inc := 29) tally12032 (by decide +kernel)
private theorem tally12544 : Nat.count Nat.Prime 12544 = 1498 :=
  tally (a := 12288) (width := 256) (inc := 29) tally12288 (by decide +kernel)
private theorem tally12800 : Nat.count Nat.Prime 12800 = 1526 :=
  tally (a := 12544) (width := 256) (inc := 28) tally12544 (by decide +kernel)
private theorem tally13056 : Nat.count Nat.Prime 13056 = 1555 :=
  tally (a := 12800) (width := 256) (inc := 29) tally12800 (by decide +kernel)
private theorem tally13312 : Nat.count Nat.Prime 13312 = 1580 :=
  tally (a := 13056) (width := 256) (inc := 25) tally13056 (by decide +kernel)
private theorem tally13568 : Nat.count Nat.Prime 13568 = 1605 :=
  tally (a := 13312) (width := 256) (inc := 25) tally13312 (by decide +kernel)
private theorem tally13824 : Nat.count Nat.Prime 13824 = 1633 :=
  tally (a := 13568) (width := 256) (inc := 28) tally13568 (by decide +kernel)
private theorem tally14080 : Nat.count Nat.Prime 14080 = 1659 :=
  tally (a := 13824) (width := 256) (inc := 26) tally13824 (by decide +kernel)
private theorem tally14336 : Nat.count Nat.Prime 14336 = 1681 :=
  tally (a := 14080) (width := 256) (inc := 22) tally14080 (by decide +kernel)
private theorem tally14592 : Nat.count Nat.Prime 14592 = 1709 :=
  tally (a := 14336) (width := 256) (inc := 28) tally14336 (by decide +kernel)
private theorem tally14848 : Nat.count Nat.Prime 14848 = 1739 :=
  tally (a := 14592) (width := 256) (inc := 30) tally14592 (by decide +kernel)
private theorem tally15104 : Nat.count Nat.Prime 15104 = 1764 :=
  tally (a := 14848) (width := 256) (inc := 25) tally14848 (by decide +kernel)
private theorem tally15360 : Nat.count Nat.Prime 15360 = 1794 :=
  tally (a := 15104) (width := 256) (inc := 30) tally15104 (by decide +kernel)
private theorem tally15616 : Nat.count Nat.Prime 15616 = 1820 :=
  tally (a := 15360) (width := 256) (inc := 26) tally15360 (by decide +kernel)
private theorem tally15872 : Nat.count Nat.Prime 15872 = 1848 :=
  tally (a := 15616) (width := 256) (inc := 28) tally15616 (by decide +kernel)
private theorem tally16128 : Nat.count Nat.Prime 16128 = 1877 :=
  tally (a := 15872) (width := 256) (inc := 29) tally15872 (by decide +kernel)
private theorem tally16384 : Nat.count Nat.Prime 16384 = 1900 :=
  tally (a := 16128) (width := 256) (inc := 23) tally16128 (by decide +kernel)
private theorem tally16640 : Nat.count Nat.Prime 16640 = 1924 :=
  tally (a := 16384) (width := 256) (inc := 24) tally16384 (by decide +kernel)
private theorem tally16896 : Nat.count Nat.Prime 16896 = 1948 :=
  tally (a := 16640) (width := 256) (inc := 24) tally16640 (by decide +kernel)
private theorem tally17152 : Nat.count Nat.Prime 17152 = 1975 :=
  tally (a := 16896) (width := 256) (inc := 27) tally16896 (by decide +kernel)
private theorem tally17408 : Nat.count Nat.Prime 17408 = 2002 :=
  tally (a := 17152) (width := 256) (inc := 27) tally17152 (by decide +kernel)
private theorem tally17664 : Nat.count Nat.Prime 17664 = 2029 :=
  tally (a := 17408) (width := 256) (inc := 27) tally17408 (by decide +kernel)
private theorem tally17920 : Nat.count Nat.Prime 17920 = 2053 :=
  tally (a := 17664) (width := 256) (inc := 24) tally17664 (by decide +kernel)
private theorem tally18176 : Nat.count Nat.Prime 18176 = 2082 :=
  tally (a := 17920) (width := 256) (inc := 29) tally17920 (by decide +kernel)
private theorem tally18432 : Nat.count Nat.Prime 18432 = 2110 :=
  tally (a := 18176) (width := 256) (inc := 28) tally18176 (by decide +kernel)
private theorem tally18688 : Nat.count Nat.Prime 18688 = 2133 :=
  tally (a := 18432) (width := 256) (inc := 23) tally18432 (by decide +kernel)
private theorem tally18944 : Nat.count Nat.Prime 18944 = 2154 :=
  tally (a := 18688) (width := 256) (inc := 21) tally18688 (by decide +kernel)
private theorem tally19200 : Nat.count Nat.Prime 19200 = 2176 :=
  tally (a := 18944) (width := 256) (inc := 22) tally18944 (by decide +kernel)
private theorem tally19456 : Nat.count Nat.Prime 19456 = 2205 :=
  tally (a := 19200) (width := 256) (inc := 29) tally19200 (by decide +kernel)
private theorem tally19712 : Nat.count Nat.Prime 19712 = 2231 :=
  tally (a := 19456) (width := 256) (inc := 26) tally19456 (by decide +kernel)
private theorem tally19968 : Nat.count Nat.Prime 19968 = 2257 :=
  tally (a := 19712) (width := 256) (inc := 26) tally19712 (by decide +kernel)
private theorem tally20224 : Nat.count Nat.Prime 20224 = 2286 :=
  tally (a := 19968) (width := 256) (inc := 29) tally19968 (by decide +kernel)
private theorem tally20480 : Nat.count Nat.Prime 20480 = 2312 :=
  tally (a := 20224) (width := 256) (inc := 26) tally20224 (by decide +kernel)
private theorem tally20736 : Nat.count Nat.Prime 20736 = 2334 :=
  tally (a := 20480) (width := 256) (inc := 22) tally20480 (by decide +kernel)
private theorem tally20992 : Nat.count Nat.Prime 20992 = 2360 :=
  tally (a := 20736) (width := 256) (inc := 26) tally20736 (by decide +kernel)
private theorem tally21248 : Nat.count Nat.Prime 21248 = 2388 :=
  tally (a := 20992) (width := 256) (inc := 28) tally20992 (by decide +kernel)
private theorem tally21504 : Nat.count Nat.Prime 21504 = 2413 :=
  tally (a := 21248) (width := 256) (inc := 25) tally21248 (by decide +kernel)
private theorem tally21760 : Nat.count Nat.Prime 21760 = 2441 :=
  tally (a := 21504) (width := 256) (inc := 28) tally21504 (by decide +kernel)
private theorem tally22016 : Nat.count Nat.Prime 22016 = 2466 :=
  tally (a := 21760) (width := 256) (inc := 25) tally21760 (by decide +kernel)
private theorem tally22272 : Nat.count Nat.Prime 22272 = 2493 :=
  tally (a := 22016) (width := 256) (inc := 27) tally22016 (by decide +kernel)
private theorem tally22528 : Nat.count Nat.Prime 22528 = 2517 :=
  tally (a := 22272) (width := 256) (inc := 24) tally22272 (by decide +kernel)
private theorem tally22784 : Nat.count Nat.Prime 22784 = 2546 :=
  tally (a := 22528) (width := 256) (inc := 29) tally22528 (by decide +kernel)
private theorem tally23040 : Nat.count Nat.Prime 23040 = 2571 :=
  tally (a := 22784) (width := 256) (inc := 25) tally22784 (by decide +kernel)
private theorem tally23296 : Nat.count Nat.Prime 23296 = 2597 :=
  tally (a := 23040) (width := 256) (inc := 26) tally23040 (by decide +kernel)
private theorem tally23552 : Nat.count Nat.Prime 23552 = 2618 :=
  tally (a := 23296) (width := 256) (inc := 21) tally23296 (by decide +kernel)
private theorem tally23808 : Nat.count Nat.Prime 23808 = 2647 :=
  tally (a := 23552) (width := 256) (inc := 29) tally23552 (by decide +kernel)
private theorem tally24064 : Nat.count Nat.Prime 24064 = 2676 :=
  tally (a := 23808) (width := 256) (inc := 29) tally23808 (by decide +kernel)
private theorem tally24320 : Nat.count Nat.Prime 24320 = 2701 :=
  tally (a := 24064) (width := 256) (inc := 25) tally24064 (by decide +kernel)
private theorem tally24576 : Nat.count Nat.Prime 24576 = 2725 :=
  tally (a := 24320) (width := 256) (inc := 24) tally24320 (by decide +kernel)
private theorem tally24832 : Nat.count Nat.Prime 24832 = 2745 :=
  tally (a := 24576) (width := 256) (inc := 20) tally24576 (by decide +kernel)
private theorem tally25088 : Nat.count Nat.Prime 25088 = 2769 :=
  tally (a := 24832) (width := 256) (inc := 24) tally24832 (by decide +kernel)
private theorem tally25344 : Nat.count Nat.Prime 25344 = 2795 :=
  tally (a := 25088) (width := 256) (inc := 26) tally25088 (by decide +kernel)
private theorem tally25600 : Nat.count Nat.Prime 25600 = 2818 :=
  tally (a := 25344) (width := 256) (inc := 23) tally25344 (by decide +kernel)
private theorem tally25856 : Nat.count Nat.Prime 25856 = 2845 :=
  tally (a := 25600) (width := 256) (inc := 27) tally25600 (by decide +kernel)
private theorem tally26112 : Nat.count Nat.Prime 26112 = 2870 :=
  tally (a := 25856) (width := 256) (inc := 25) tally25856 (by decide +kernel)
private theorem tally26368 : Nat.count Nat.Prime 26368 = 2896 :=
  tally (a := 26112) (width := 256) (inc := 26) tally26112 (by decide +kernel)
private theorem tally26624 : Nat.count Nat.Prime 26624 = 2918 :=
  tally (a := 26368) (width := 256) (inc := 22) tally26368 (by decide +kernel)
private theorem tally26880 : Nat.count Nat.Prime 26880 = 2948 :=
  tally (a := 26624) (width := 256) (inc := 30) tally26624 (by decide +kernel)
private theorem tally27136 : Nat.count Nat.Prime 27136 = 2975 :=
  tally (a := 26880) (width := 256) (inc := 27) tally26880 (by decide +kernel)
private theorem tally27361 : Nat.count Nat.Prime 27361 = 2991 :=
  tally (a := 27136) (width := 225) (inc := 16) tally27136 (by decide +kernel)
private theorem tally27392 : Nat.count Nat.Prime 27392 = 2993 :=
  tally (a := 27361) (width := 31) (inc := 2) tally27361 (by decide +kernel)
private theorem tally27427 : Nat.count Nat.Prime 27427 = 2996 :=
  tally (a := 27392) (width := 35) (inc := 3) tally27392 (by decide +kernel)
private theorem tally27541 : Nat.count Nat.Prime 27541 = 3008 :=
  tally (a := 27427) (width := 114) (inc := 12) tally27427 (by decide +kernel)
private theorem tally27648 : Nat.count Nat.Prime 27648 = 3016 :=
  tally (a := 27541) (width := 107) (inc := 8) tally27541 (by decide +kernel)
private theorem tally27904 : Nat.count Nat.Prime 27904 = 3045 :=
  tally (a := 27648) (width := 256) (inc := 29) tally27648 (by decide +kernel)
private theorem tally28160 : Nat.count Nat.Prime 28160 = 3070 :=
  tally (a := 27904) (width := 256) (inc := 25) tally27904 (by decide +kernel)
private theorem tally28416 : Nat.count Nat.Prime 28416 = 3092 :=
  tally (a := 28160) (width := 256) (inc := 22) tally28160 (by decide +kernel)
private theorem tally28672 : Nat.count Nat.Prime 28672 = 3124 :=
  tally (a := 28416) (width := 256) (inc := 32) tally28416 (by decide +kernel)
private theorem tally28928 : Nat.count Nat.Prime 28928 = 3149 :=
  tally (a := 28672) (width := 256) (inc := 25) tally28672 (by decide +kernel)
private theorem tally29184 : Nat.count Nat.Prime 29184 = 3172 :=
  tally (a := 28928) (width := 256) (inc := 23) tally28928 (by decide +kernel)
private theorem tally29440 : Nat.count Nat.Prime 29440 = 3199 :=
  tally (a := 29184) (width := 256) (inc := 27) tally29184 (by decide +kernel)
private theorem tally29573 : Nat.count Nat.Prime 29573 = 3209 :=
  tally (a := 29440) (width := 133) (inc := 10) tally29440 (by decide +kernel)
private theorem tally29629 : Nat.count Nat.Prime 29629 = 3214 :=
  tally (a := 29573) (width := 56) (inc := 5) tally29573 (by decide +kernel)
private theorem tally29671 : Nat.count Nat.Prime 29671 = 3219 :=
  tally (a := 29629) (width := 42) (inc := 5) tally29629 (by decide +kernel)
private theorem tally29696 : Nat.count Nat.Prime 29696 = 3221 :=
  tally (a := 29671) (width := 25) (inc := 2) tally29671 (by decide +kernel)
private theorem tally29952 : Nat.count Nat.Prime 29952 = 3242 :=
  tally (a := 29696) (width := 256) (inc := 21) tally29696 (by decide +kernel)
private theorem tally30208 : Nat.count Nat.Prime 30208 = 3267 :=
  tally (a := 29952) (width := 256) (inc := 25) tally29952 (by decide +kernel)
private theorem tally30464 : Nat.count Nat.Prime 30464 = 3288 :=
  tally (a := 30208) (width := 256) (inc := 21) tally30208 (by decide +kernel)
private theorem tally30720 : Nat.count Nat.Prime 30720 = 3314 :=
  tally (a := 30464) (width := 256) (inc := 26) tally30464 (by decide +kernel)
private theorem tally30976 : Nat.count Nat.Prime 30976 = 3338 :=
  tally (a := 30720) (width := 256) (inc := 24) tally30720 (by decide +kernel)
private theorem tally31232 : Nat.count Nat.Prime 31232 = 3365 :=
  tally (a := 30976) (width := 256) (inc := 27) tally30976 (by decide +kernel)
private theorem tally31488 : Nat.count Nat.Prime 31488 = 3388 :=
  tally (a := 31232) (width := 256) (inc := 23) tally31232 (by decide +kernel)
private theorem tally31744 : Nat.count Nat.Prime 31744 = 3414 :=
  tally (a := 31488) (width := 256) (inc := 26) tally31488 (by decide +kernel)
private theorem tally32000 : Nat.count Nat.Prime 32000 = 3432 :=
  tally (a := 31744) (width := 256) (inc := 18) tally31744 (by decide +kernel)
private theorem tally32256 : Nat.count Nat.Prime 32256 = 3459 :=
  tally (a := 32000) (width := 256) (inc := 27) tally32000 (by decide +kernel)
private theorem tally32512 : Nat.count Nat.Prime 32512 = 3489 :=
  tally (a := 32256) (width := 256) (inc := 30) tally32256 (by decide +kernel)
private theorem tally32768 : Nat.count Nat.Prime 32768 = 3512 :=
  tally (a := 32512) (width := 256) (inc := 23) tally32512 (by decide +kernel)
private theorem tally33024 : Nat.count Nat.Prime 33024 = 3540 :=
  tally (a := 32768) (width := 256) (inc := 28) tally32768 (by decide +kernel)
private theorem tally33280 : Nat.count Nat.Prime 33280 = 3562 :=
  tally (a := 33024) (width := 256) (inc := 22) tally33024 (by decide +kernel)
private theorem tally33536 : Nat.count Nat.Prime 33536 = 3590 :=
  tally (a := 33280) (width := 256) (inc := 28) tally33280 (by decide +kernel)
private theorem tally33792 : Nat.count Nat.Prime 33792 = 3619 :=
  tally (a := 33536) (width := 256) (inc := 29) tally33536 (by decide +kernel)
private theorem tally34048 : Nat.count Nat.Prime 34048 = 3642 :=
  tally (a := 33792) (width := 256) (inc := 23) tally33792 (by decide +kernel)
private theorem tally34304 : Nat.count Nat.Prime 34304 = 3666 :=
  tally (a := 34048) (width := 256) (inc := 24) tally34048 (by decide +kernel)
private theorem tally34560 : Nat.count Nat.Prime 34560 = 3692 :=
  tally (a := 34304) (width := 256) (inc := 26) tally34304 (by decide +kernel)
private theorem tally34816 : Nat.count Nat.Prime 34816 = 3716 :=
  tally (a := 34560) (width := 256) (inc := 24) tally34560 (by decide +kernel)
private theorem tally35072 : Nat.count Nat.Prime 35072 = 3738 :=
  tally (a := 34816) (width := 256) (inc := 22) tally34816 (by decide +kernel)
private theorem tally35328 : Nat.count Nat.Prime 35328 = 3764 :=
  tally (a := 35072) (width := 256) (inc := 26) tally35072 (by decide +kernel)
private theorem tally35584 : Nat.count Nat.Prime 35584 = 3788 :=
  tally (a := 35328) (width := 256) (inc := 24) tally35328 (by decide +kernel)
private theorem tally35840 : Nat.count Nat.Prime 35840 = 3808 :=
  tally (a := 35584) (width := 256) (inc := 20) tally35584 (by decide +kernel)
private theorem tally36096 : Nat.count Nat.Prime 36096 = 3833 :=
  tally (a := 35840) (width := 256) (inc := 25) tally35840 (by decide +kernel)
private theorem tally36352 : Nat.count Nat.Prime 36352 = 3857 :=
  tally (a := 36096) (width := 256) (inc := 24) tally36096 (by decide +kernel)
private theorem tally36608 : Nat.count Nat.Prime 36608 = 3882 :=
  tally (a := 36352) (width := 256) (inc := 25) tally36352 (by decide +kernel)
private theorem tally36864 : Nat.count Nat.Prime 36864 = 3908 :=
  tally (a := 36608) (width := 256) (inc := 26) tally36608 (by decide +kernel)
private theorem tally37120 : Nat.count Nat.Prime 37120 = 3934 :=
  tally (a := 36864) (width := 256) (inc := 26) tally36864 (by decide +kernel)
private theorem tally37376 : Nat.count Nat.Prime 37376 = 3958 :=
  tally (a := 37120) (width := 256) (inc := 24) tally37120 (by decide +kernel)
private theorem tally37632 : Nat.count Nat.Prime 37632 = 3985 :=
  tally (a := 37376) (width := 256) (inc := 27) tally37376 (by decide +kernel)
private theorem tally37888 : Nat.count Nat.Prime 37888 = 4006 :=
  tally (a := 37632) (width := 256) (inc := 21) tally37632 (by decide +kernel)
private theorem tally38144 : Nat.count Nat.Prime 38144 = 4025 :=
  tally (a := 37888) (width := 256) (inc := 19) tally37888 (by decide +kernel)
private theorem tally38400 : Nat.count Nat.Prime 38400 = 4052 :=
  tally (a := 38144) (width := 256) (inc := 27) tally38144 (by decide +kernel)
private theorem tally38656 : Nat.count Nat.Prime 38656 = 4072 :=
  tally (a := 38400) (width := 256) (inc := 20) tally38400 (by decide +kernel)
private theorem tally38912 : Nat.count Nat.Prime 38912 = 4098 :=
  tally (a := 38656) (width := 256) (inc := 26) tally38656 (by decide +kernel)
private theorem tally39168 : Nat.count Nat.Prime 39168 = 4124 :=
  tally (a := 38912) (width := 256) (inc := 26) tally38912 (by decide +kernel)
private theorem tally39424 : Nat.count Nat.Prime 39424 = 4150 :=
  tally (a := 39168) (width := 256) (inc := 26) tally39168 (by decide +kernel)
private theorem tally39680 : Nat.count Nat.Prime 39680 = 4172 :=
  tally (a := 39424) (width := 256) (inc := 22) tally39424 (by decide +kernel)
private theorem tally39936 : Nat.count Nat.Prime 39936 = 4197 :=
  tally (a := 39680) (width := 256) (inc := 25) tally39680 (by decide +kernel)
private theorem tally40192 : Nat.count Nat.Prime 40192 = 4222 :=
  tally (a := 39936) (width := 256) (inc := 25) tally39936 (by decide +kernel)
private theorem tally40448 : Nat.count Nat.Prime 40448 = 4240 :=
  tally (a := 40192) (width := 256) (inc := 18) tally40192 (by decide +kernel)
private theorem tally40704 : Nat.count Nat.Prime 40704 = 4263 :=
  tally (a := 40448) (width := 256) (inc := 23) tally40448 (by decide +kernel)
private theorem tally40960 : Nat.count Nat.Prime 40960 = 4288 :=
  tally (a := 40704) (width := 256) (inc := 25) tally40704 (by decide +kernel)
private theorem tally41216 : Nat.count Nat.Prime 41216 = 4314 :=
  tally (a := 40960) (width := 256) (inc := 26) tally40960 (by decide +kernel)
private theorem tally41472 : Nat.count Nat.Prime 41472 = 4337 :=
  tally (a := 41216) (width := 256) (inc := 23) tally41216 (by decide +kernel)
private theorem tally41728 : Nat.count Nat.Prime 41728 = 4363 :=
  tally (a := 41472) (width := 256) (inc := 26) tally41472 (by decide +kernel)
private theorem tally41984 : Nat.count Nat.Prime 41984 = 4391 :=
  tally (a := 41728) (width := 256) (inc := 28) tally41728 (by decide +kernel)
private theorem tally42240 : Nat.count Nat.Prime 42240 = 4417 :=
  tally (a := 41984) (width := 256) (inc := 26) tally41984 (by decide +kernel)
private theorem tally42496 : Nat.count Nat.Prime 42496 = 4446 :=
  tally (a := 42240) (width := 256) (inc := 29) tally42240 (by decide +kernel)
private theorem tally42752 : Nat.count Nat.Prime 42752 = 4471 :=
  tally (a := 42496) (width := 256) (inc := 25) tally42496 (by decide +kernel)
private theorem tally43008 : Nat.count Nat.Prime 43008 = 4495 :=
  tally (a := 42752) (width := 256) (inc := 24) tally42752 (by decide +kernel)
private theorem tally43264 : Nat.count Nat.Prime 43264 = 4515 :=
  tally (a := 43008) (width := 256) (inc := 20) tally43008 (by decide +kernel)
private theorem tally43520 : Nat.count Nat.Prime 43520 = 4535 :=
  tally (a := 43264) (width := 256) (inc := 20) tally43264 (by decide +kernel)
private theorem tally43776 : Nat.count Nat.Prime 43776 = 4557 :=
  tally (a := 43520) (width := 256) (inc := 22) tally43520 (by decide +kernel)
private theorem tally44032 : Nat.count Nat.Prime 44032 = 4583 :=
  tally (a := 43776) (width := 256) (inc := 26) tally43776 (by decide +kernel)
private theorem tally44288 : Nat.count Nat.Prime 44288 = 4611 :=
  tally (a := 44032) (width := 256) (inc := 28) tally44032 (by decide +kernel)
private theorem tally44544 : Nat.count Nat.Prime 44544 = 4631 :=
  tally (a := 44288) (width := 256) (inc := 20) tally44288 (by decide +kernel)
private theorem tally44800 : Nat.count Nat.Prime 44800 = 4656 :=
  tally (a := 44544) (width := 256) (inc := 25) tally44544 (by decide +kernel)
private theorem tally45056 : Nat.count Nat.Prime 45056 = 4678 :=
  tally (a := 44800) (width := 256) (inc := 22) tally44800 (by decide +kernel)
private theorem tally45312 : Nat.count Nat.Prime 45312 = 4700 :=
  tally (a := 45056) (width := 256) (inc := 22) tally45056 (by decide +kernel)
private theorem tally45568 : Nat.count Nat.Prime 45568 = 4723 :=
  tally (a := 45312) (width := 256) (inc := 23) tally45312 (by decide +kernel)
private theorem tally45824 : Nat.count Nat.Prime 45824 = 4746 :=
  tally (a := 45568) (width := 256) (inc := 23) tally45568 (by decide +kernel)
private theorem tally46080 : Nat.count Nat.Prime 46080 = 4767 :=
  tally (a := 45824) (width := 256) (inc := 21) tally45824 (by decide +kernel)
private theorem tally46336 : Nat.count Nat.Prime 46336 = 4791 :=
  tally (a := 46080) (width := 256) (inc := 24) tally46080 (by decide +kernel)
private theorem tally46592 : Nat.count Nat.Prime 46592 = 4815 :=
  tally (a := 46336) (width := 256) (inc := 24) tally46336 (by decide +kernel)
private theorem tally46848 : Nat.count Nat.Prime 46848 = 4840 :=
  tally (a := 46592) (width := 256) (inc := 25) tally46592 (by decide +kernel)
private theorem tally47104 : Nat.count Nat.Prime 47104 = 4858 :=
  tally (a := 46848) (width := 256) (inc := 18) tally46848 (by decide +kernel)
private theorem tally47360 : Nat.count Nat.Prime 47360 = 4883 :=
  tally (a := 47104) (width := 256) (inc := 25) tally47104 (by decide +kernel)
private theorem tally47616 : Nat.count Nat.Prime 47616 = 4908 :=
  tally (a := 47360) (width := 256) (inc := 25) tally47360 (by decide +kernel)
private theorem tally47872 : Nat.count Nat.Prime 47872 = 4934 :=
  tally (a := 47616) (width := 256) (inc := 26) tally47616 (by decide +kernel)
private theorem tally48128 : Nat.count Nat.Prime 48128 = 4956 :=
  tally (a := 47872) (width := 256) (inc := 22) tally47872 (by decide +kernel)
private theorem tally48384 : Nat.count Nat.Prime 48384 = 4977 :=
  tally (a := 48128) (width := 256) (inc := 21) tally48128 (by decide +kernel)
private theorem tally48640 : Nat.count Nat.Prime 48640 = 5002 :=
  tally (a := 48384) (width := 256) (inc := 25) tally48384 (by decide +kernel)
private theorem tally48896 : Nat.count Nat.Prime 48896 = 5029 :=
  tally (a := 48640) (width := 256) (inc := 27) tally48640 (by decide +kernel)
private theorem tally49152 : Nat.count Nat.Prime 49152 = 5051 :=
  tally (a := 48896) (width := 256) (inc := 22) tally48896 (by decide +kernel)
private theorem tally49408 : Nat.count Nat.Prime 49408 = 5075 :=
  tally (a := 49152) (width := 256) (inc := 24) tally49152 (by decide +kernel)
private theorem tally49664 : Nat.count Nat.Prime 49664 = 5100 :=
  tally (a := 49408) (width := 256) (inc := 25) tally49408 (by decide +kernel)
private theorem tally49920 : Nat.count Nat.Prime 49920 = 5124 :=
  tally (a := 49664) (width := 256) (inc := 24) tally49664 (by decide +kernel)
private theorem tally50176 : Nat.count Nat.Prime 50176 = 5152 :=
  tally (a := 49920) (width := 256) (inc := 28) tally49920 (by decide +kernel)
private theorem tally50432 : Nat.count Nat.Prime 50432 = 5175 :=
  tally (a := 50176) (width := 256) (inc := 23) tally50176 (by decide +kernel)
private theorem tally50688 : Nat.count Nat.Prime 50688 = 5196 :=
  tally (a := 50432) (width := 256) (inc := 21) tally50432 (by decide +kernel)
private theorem tally50944 : Nat.count Nat.Prime 50944 = 5216 :=
  tally (a := 50688) (width := 256) (inc := 20) tally50688 (by decide +kernel)
private theorem tally51200 : Nat.count Nat.Prime 51200 = 5239 :=
  tally (a := 50944) (width := 256) (inc := 23) tally50944 (by decide +kernel)
private theorem tally51456 : Nat.count Nat.Prime 51456 = 5265 :=
  tally (a := 51200) (width := 256) (inc := 26) tally51200 (by decide +kernel)
private theorem tally51712 : Nat.count Nat.Prime 51712 = 5291 :=
  tally (a := 51456) (width := 256) (inc := 26) tally51456 (by decide +kernel)
private theorem tally51968 : Nat.count Nat.Prime 51968 = 5315 :=
  tally (a := 51712) (width := 256) (inc := 24) tally51712 (by decide +kernel)
private theorem tally52224 : Nat.count Nat.Prime 52224 = 5339 :=
  tally (a := 51968) (width := 256) (inc := 24) tally51968 (by decide +kernel)
private theorem tally52480 : Nat.count Nat.Prime 52480 = 5358 :=
  tally (a := 52224) (width := 256) (inc := 19) tally52224 (by decide +kernel)
private theorem tally52736 : Nat.count Nat.Prime 52736 = 5384 :=
  tally (a := 52480) (width := 256) (inc := 26) tally52480 (by decide +kernel)
private theorem tally52992 : Nat.count Nat.Prime 52992 = 5407 :=
  tally (a := 52736) (width := 256) (inc := 23) tally52736 (by decide +kernel)
private theorem tally53248 : Nat.count Nat.Prime 53248 = 5432 :=
  tally (a := 52992) (width := 256) (inc := 25) tally52992 (by decide +kernel)
private theorem tally53504 : Nat.count Nat.Prime 53504 = 5453 :=
  tally (a := 53248) (width := 256) (inc := 21) tally53248 (by decide +kernel)
private theorem tally53760 : Nat.count Nat.Prime 53760 = 5477 :=
  tally (a := 53504) (width := 256) (inc := 24) tally53504 (by decide +kernel)
private theorem tally54016 : Nat.count Nat.Prime 54016 = 5503 :=
  tally (a := 53760) (width := 256) (inc := 26) tally53760 (by decide +kernel)
private theorem tally54272 : Nat.count Nat.Prime 54272 = 5520 :=
  tally (a := 54016) (width := 256) (inc := 17) tally54016 (by decide +kernel)
private theorem tally54528 : Nat.count Nat.Prime 54528 = 5548 :=
  tally (a := 54272) (width := 256) (inc := 28) tally54272 (by decide +kernel)
private theorem tally54784 : Nat.count Nat.Prime 54784 = 5573 :=
  tally (a := 54528) (width := 256) (inc := 25) tally54528 (by decide +kernel)
private theorem tally55040 : Nat.count Nat.Prime 55040 = 5593 :=
  tally (a := 54784) (width := 256) (inc := 20) tally54784 (by decide +kernel)
private theorem tally55296 : Nat.count Nat.Prime 55296 = 5616 :=
  tally (a := 55040) (width := 256) (inc := 23) tally55040 (by decide +kernel)
private theorem tally55552 : Nat.count Nat.Prime 55552 = 5637 :=
  tally (a := 55296) (width := 256) (inc := 21) tally55296 (by decide +kernel)
private theorem tally55808 : Nat.count Nat.Prime 55808 = 5662 :=
  tally (a := 55552) (width := 256) (inc := 25) tally55552 (by decide +kernel)
private theorem tally56064 : Nat.count Nat.Prime 56064 = 5688 :=
  tally (a := 55808) (width := 256) (inc := 26) tally55808 (by decide +kernel)
private theorem tally56320 : Nat.count Nat.Prime 56320 = 5711 :=
  tally (a := 56064) (width := 256) (inc := 23) tally56064 (by decide +kernel)
private theorem tally56576 : Nat.count Nat.Prime 56576 = 5737 :=
  tally (a := 56320) (width := 256) (inc := 26) tally56320 (by decide +kernel)
private theorem tally56832 : Nat.count Nat.Prime 56832 = 5763 :=
  tally (a := 56576) (width := 256) (inc := 26) tally56576 (by decide +kernel)
private theorem tally57088 : Nat.count Nat.Prime 57088 = 5788 :=
  tally (a := 56832) (width := 256) (inc := 25) tally56832 (by decide +kernel)
private theorem tally57344 : Nat.count Nat.Prime 57344 = 5814 :=
  tally (a := 57088) (width := 256) (inc := 26) tally57088 (by decide +kernel)
private theorem tally57600 : Nat.count Nat.Prime 57600 = 5835 :=
  tally (a := 57344) (width := 256) (inc := 21) tally57344 (by decide +kernel)
private theorem tally57856 : Nat.count Nat.Prime 57856 = 5862 :=
  tally (a := 57600) (width := 256) (inc := 27) tally57600 (by decide +kernel)
private theorem tally58112 : Nat.count Nat.Prime 58112 = 5885 :=
  tally (a := 57856) (width := 256) (inc := 23) tally57856 (by decide +kernel)
private theorem tally58368 : Nat.count Nat.Prime 58368 = 5908 :=
  tally (a := 58112) (width := 256) (inc := 23) tally58112 (by decide +kernel)
private theorem tally58624 : Nat.count Nat.Prime 58624 = 5932 :=
  tally (a := 58368) (width := 256) (inc := 24) tally58368 (by decide +kernel)
private theorem tally58880 : Nat.count Nat.Prime 58880 = 5949 :=
  tally (a := 58624) (width := 256) (inc := 17) tally58624 (by decide +kernel)
private theorem tally59136 : Nat.count Nat.Prime 59136 = 5979 :=
  tally (a := 58880) (width := 256) (inc := 30) tally58880 (by decide +kernel)
private theorem tally59392 : Nat.count Nat.Prime 59392 = 6003 :=
  tally (a := 59136) (width := 256) (inc := 24) tally59136 (by decide +kernel)
private theorem tally59648 : Nat.count Nat.Prime 59648 = 6028 :=
  tally (a := 59392) (width := 256) (inc := 25) tally59392 (by decide +kernel)
private theorem tally59904 : Nat.count Nat.Prime 59904 = 6050 :=
  tally (a := 59648) (width := 256) (inc := 22) tally59648 (by decide +kernel)
private theorem tally60160 : Nat.count Nat.Prime 60160 = 6073 :=
  tally (a := 59904) (width := 256) (inc := 23) tally59904 (by decide +kernel)
private theorem tally60416 : Nat.count Nat.Prime 60416 = 6094 :=
  tally (a := 60160) (width := 256) (inc := 21) tally60160 (by decide +kernel)
private theorem tally60672 : Nat.count Nat.Prime 60672 = 6116 :=
  tally (a := 60416) (width := 256) (inc := 22) tally60416 (by decide +kernel)
private theorem tally60928 : Nat.count Nat.Prime 60928 = 6141 :=
  tally (a := 60672) (width := 256) (inc := 25) tally60672 (by decide +kernel)
private theorem tally61184 : Nat.count Nat.Prime 61184 = 6160 :=
  tally (a := 60928) (width := 256) (inc := 19) tally60928 (by decide +kernel)
private theorem tally61440 : Nat.count Nat.Prime 61440 = 6179 :=
  tally (a := 61184) (width := 256) (inc := 19) tally61184 (by decide +kernel)
private theorem tally61696 : Nat.count Nat.Prime 61696 = 6208 :=
  tally (a := 61440) (width := 256) (inc := 29) tally61440 (by decide +kernel)
private theorem tally61952 : Nat.count Nat.Prime 61952 = 6226 :=
  tally (a := 61696) (width := 256) (inc := 18) tally61696 (by decide +kernel)
private theorem tally62208 : Nat.count Nat.Prime 62208 = 6253 :=
  tally (a := 61952) (width := 256) (inc := 27) tally61952 (by decide +kernel)
private theorem tally62464 : Nat.count Nat.Prime 62464 = 6270 :=
  tally (a := 62208) (width := 256) (inc := 17) tally62208 (by decide +kernel)
private theorem tally62720 : Nat.count Nat.Prime 62720 = 6294 :=
  tally (a := 62464) (width := 256) (inc := 24) tally62464 (by decide +kernel)
private theorem tally62976 : Nat.count Nat.Prime 62976 = 6316 :=
  tally (a := 62720) (width := 256) (inc := 22) tally62720 (by decide +kernel)
private theorem tally63232 : Nat.count Nat.Prime 63232 = 6336 :=
  tally (a := 62976) (width := 256) (inc := 20) tally62976 (by decide +kernel)
private theorem tally63488 : Nat.count Nat.Prime 63488 = 6363 :=
  tally (a := 63232) (width := 256) (inc := 27) tally63232 (by decide +kernel)
private theorem tally63744 : Nat.count Nat.Prime 63744 = 6393 :=
  tally (a := 63488) (width := 256) (inc := 30) tally63488 (by decide +kernel)
private theorem tally64000 : Nat.count Nat.Prime 64000 = 6413 :=
  tally (a := 63744) (width := 256) (inc := 20) tally63744 (by decide +kernel)
private theorem tally64256 : Nat.count Nat.Prime 64256 = 6434 :=
  tally (a := 64000) (width := 256) (inc := 21) tally64000 (by decide +kernel)
private theorem tally64512 : Nat.count Nat.Prime 64512 = 6453 :=
  tally (a := 64256) (width := 256) (inc := 19) tally64256 (by decide +kernel)
private theorem tally64768 : Nat.count Nat.Prime 64768 = 6474 :=
  tally (a := 64512) (width := 256) (inc := 21) tally64512 (by decide +kernel)
private theorem tally65024 : Nat.count Nat.Prime 65024 = 6495 :=
  tally (a := 64768) (width := 256) (inc := 21) tally64768 (by decide +kernel)
private theorem tally65280 : Nat.count Nat.Prime 65280 = 6521 :=
  tally (a := 65024) (width := 256) (inc := 26) tally65024 (by decide +kernel)
private theorem tally65536 : Nat.count Nat.Prime 65536 = 6542 :=
  tally (a := 65280) (width := 256) (inc := 21) tally65280 (by decide +kernel)
private theorem tally65792 : Nat.count Nat.Prime 65792 = 6572 :=
  tally (a := 65536) (width := 256) (inc := 30) tally65536 (by decide +kernel)
private theorem tally66048 : Nat.count Nat.Prime 66048 = 6595 :=
  tally (a := 65792) (width := 256) (inc := 23) tally65792 (by decide +kernel)
private theorem tally66304 : Nat.count Nat.Prime 66304 = 6613 :=
  tally (a := 66048) (width := 256) (inc := 18) tally66048 (by decide +kernel)
private theorem tally66560 : Nat.count Nat.Prime 66560 = 6636 :=
  tally (a := 66304) (width := 256) (inc := 23) tally66304 (by decide +kernel)
private theorem tally66816 : Nat.count Nat.Prime 66816 = 6658 :=
  tally (a := 66560) (width := 256) (inc := 22) tally66560 (by decide +kernel)
private theorem tally67072 : Nat.count Nat.Prime 67072 = 6682 :=
  tally (a := 66816) (width := 256) (inc := 24) tally66816 (by decide +kernel)
private theorem tally67328 : Nat.count Nat.Prime 67328 = 6706 :=
  tally (a := 67072) (width := 256) (inc := 24) tally67072 (by decide +kernel)
private theorem tally67584 : Nat.count Nat.Prime 67584 = 6734 :=
  tally (a := 67328) (width := 256) (inc := 28) tally67328 (by decide +kernel)
private theorem tally67840 : Nat.count Nat.Prime 67840 = 6757 :=
  tally (a := 67584) (width := 256) (inc := 23) tally67584 (by decide +kernel)
private theorem tally68096 : Nat.count Nat.Prime 68096 = 6780 :=
  tally (a := 67840) (width := 256) (inc := 23) tally67840 (by decide +kernel)
private theorem tally68352 : Nat.count Nat.Prime 68352 = 6799 :=
  tally (a := 68096) (width := 256) (inc := 19) tally68096 (by decide +kernel)
private theorem tally68608 : Nat.count Nat.Prime 68608 = 6820 :=
  tally (a := 68352) (width := 256) (inc := 21) tally68352 (by decide +kernel)
private theorem tally68864 : Nat.count Nat.Prime 68864 = 6842 :=
  tally (a := 68608) (width := 256) (inc := 22) tally68608 (by decide +kernel)
private theorem tally69120 : Nat.count Nat.Prime 69120 = 6864 :=
  tally (a := 68864) (width := 256) (inc := 22) tally68864 (by decide +kernel)
private theorem tally69143 : Nat.count Nat.Prime 69143 = 6865 :=
  tally (a := 69120) (width := 23) (inc := 1) tally69120 (by decide +kernel)
private theorem tally69313 : Nat.count Nat.Prime 69313 = 6880 :=
  tally (a := 69143) (width := 170) (inc := 15) tally69143 (by decide +kernel)
private theorem tally69376 : Nat.count Nat.Prime 69376 = 6885 :=
  tally (a := 69313) (width := 63) (inc := 5) tally69313 (by decide +kernel)
private theorem tally69632 : Nat.count Nat.Prime 69632 = 6906 :=
  tally (a := 69376) (width := 256) (inc := 21) tally69376 (by decide +kernel)
private theorem tally69691 : Nat.count Nat.Prime 69691 = 6909 :=
  tally (a := 69632) (width := 59) (inc := 3) tally69632 (by decide +kernel)
private theorem tally69888 : Nat.count Nat.Prime 69888 = 6927 :=
  tally (a := 69691) (width := 197) (inc := 18) tally69691 (by decide +kernel)
private theorem tally70144 : Nat.count Nat.Prime 70144 = 6951 :=
  tally (a := 69888) (width := 256) (inc := 24) tally69888 (by decide +kernel)
private theorem tally70400 : Nat.count Nat.Prime 70400 = 6976 :=
  tally (a := 70144) (width := 256) (inc := 25) tally70144 (by decide +kernel)
private theorem tally70656 : Nat.count Nat.Prime 70656 = 6999 :=
  tally (a := 70400) (width := 256) (inc := 23) tally70400 (by decide +kernel)
private theorem tally70912 : Nat.count Nat.Prime 70912 = 7020 :=
  tally (a := 70656) (width := 256) (inc := 21) tally70656 (by decide +kernel)
private theorem tally71168 : Nat.count Nat.Prime 71168 = 7047 :=
  tally (a := 70912) (width := 256) (inc := 27) tally70912 (by decide +kernel)
private theorem tally71424 : Nat.count Nat.Prime 71424 = 7074 :=
  tally (a := 71168) (width := 256) (inc := 27) tally71168 (by decide +kernel)
private theorem tally71680 : Nat.count Nat.Prime 71680 = 7095 :=
  tally (a := 71424) (width := 256) (inc := 21) tally71424 (by decide +kernel)
private theorem tally71936 : Nat.count Nat.Prime 71936 = 7120 :=
  tally (a := 71680) (width := 256) (inc := 25) tally71680 (by decide +kernel)
private theorem tally72192 : Nat.count Nat.Prime 72192 = 7145 :=
  tally (a := 71936) (width := 256) (inc := 25) tally71936 (by decide +kernel)
private theorem tally72448 : Nat.count Nat.Prime 72448 = 7166 :=
  tally (a := 72192) (width := 256) (inc := 21) tally72192 (by decide +kernel)
private theorem tally72704 : Nat.count Nat.Prime 72704 = 7190 :=
  tally (a := 72448) (width := 256) (inc := 24) tally72448 (by decide +kernel)
private theorem tally72960 : Nat.count Nat.Prime 72960 = 7215 :=
  tally (a := 72704) (width := 256) (inc := 25) tally72704 (by decide +kernel)
private theorem tally73216 : Nat.count Nat.Prime 73216 = 7234 :=
  tally (a := 72960) (width := 256) (inc := 19) tally72960 (by decide +kernel)
private theorem tally73472 : Nat.count Nat.Prime 73472 = 7255 :=
  tally (a := 73216) (width := 256) (inc := 21) tally73216 (by decide +kernel)
private theorem tally73728 : Nat.count Nat.Prime 73728 = 7281 :=
  tally (a := 73472) (width := 256) (inc := 26) tally73472 (by decide +kernel)
private theorem tally73847 : Nat.count Nat.Prime 73847 = 7287 :=
  tally (a := 73728) (width := 119) (inc := 6) tally73728 (by decide +kernel)
private theorem tally73984 : Nat.count Nat.Prime 73984 = 7300 :=
  tally (a := 73847) (width := 137) (inc := 13) tally73847 (by decide +kernel)
private theorem tally73999 : Nat.count Nat.Prime 73999 = 7300 :=
  tally (a := 73984) (width := 15) (inc := 0) tally73984 (by decide +kernel)
private theorem tally74131 : Nat.count Nat.Prime 74131 = 7311 :=
  tally (a := 73999) (width := 132) (inc := 11) tally73999 (by decide +kernel)
private theorem tally74240 : Nat.count Nat.Prime 74240 = 7325 :=
  tally (a := 74131) (width := 109) (inc := 14) tally74131 (by decide +kernel)
private theorem tally74496 : Nat.count Nat.Prime 74496 = 7347 :=
  tally (a := 74240) (width := 256) (inc := 22) tally74240 (by decide +kernel)
private theorem tally74527 : Nat.count Nat.Prime 74527 = 7350 :=
  tally (a := 74496) (width := 31) (inc := 3) tally74496 (by decide +kernel)

private theorem cases1 (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 20) : Good n := by
  interval_cases n
  · exact witness 1 1 2 2 tally2 tally2 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 2 5 3 11 tally3 tally11 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 3 5 5 11 tally5 tally11 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 4 5 7 11 tally7 tally11 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 5 2 11 3 tally11 tally3 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 6 2 13 3 tally13 tally3 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 7 38 17 163 tally17 tally163 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 8 16 19 53 tally19 tally53 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 9 40 23 173 tally23 tally173 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 10 12 29 37 tally29 tally37 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 11 13 31 41 tally31 tally41 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 12 1 37 2 tally37 tally2 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 13 11 41 31 tally41 tally31 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 14 1 43 2 tally43 tally2 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 15 11 47 31 tally47 tally31 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 16 4 53 7 tally53 tally7 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 17 35 59 149 tally59 tally149 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 18 38 61 163 tally61 tally163 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 19 35 67 149 tally67 tally149 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 20 35 71 149 tally71 tally149 (by decide +kernel) (by decide +kernel) (by decide) (by decide)

private theorem cases21 (n : ℕ) (lo : 21 ≤ n) (hi : n ≤ 40) : Good n := by
  interval_cases n
  · exact witness 21 38 73 163 tally73 tally163 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 22 35 79 149 tally79 tally149 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 23 35 83 149 tally83 tally149 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 24 36 89 151 tally89 tally151 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 25 31 97 127 tally97 tally127 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 26 31 101 127 tally101 tally127 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 27 33 103 137 tally103 tally137 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 28 33 107 137 tally107 tally137 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 29 36 109 151 tally109 tally151 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 30 36 113 151 tally113 tally151 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 31 25 127 97 tally127 tally97 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 32 25 131 97 tally131 tally97 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 33 2 137 3 tally137 tally3 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 34 25 139 97 tally139 tally97 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 35 4 149 7 tally149 tally7 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 36 3 151 5 tally151 tally5 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 37 4 157 7 tally157 tally7 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 38 6 163 13 tally163 tally13 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 39 6 167 13 tally167 tally13 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 40 8 173 19 tally173 tally19 (by decide +kernel) (by decide +kernel) (by decide) (by decide)

private theorem cases41 (n : ℕ) (lo : 41 ≤ n) (hi : n ≤ 60) : Good n := by
  interval_cases n
  · exact witness 41 222 179 1399 tally179 tally1399 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 42 8 181 19 tally181 tally19 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 43 95 191 499 tally191 tally499 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 44 223 193 1409 tally193 tally1409 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 45 99 197 523 tally197 tally523 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 46 98 199 521 tally199 tally521 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 47 95 211 499 tally211 tally499 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 48 88 223 457 tally223 tally457 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 49 222 227 1399 tally227 tally1399 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 50 94 229 491 tally229 tally491 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 51 93 233 487 tally233 tally487 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 52 94 239 491 tally239 tally491 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 53 95 241 499 tally241 tally499 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 54 92 251 479 tally251 tally479 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 55 226 257 1429 tally257 tally1429 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 56 88 263 457 tally263 tally457 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 57 83 269 431 tally269 tally431 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 58 92 271 479 tally271 tally479 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 59 225 277 1427 tally277 tally1427 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 60 92 281 479 tally281 tally479 (by decide +kernel) (by decide +kernel) (by decide) (by decide)

private theorem cases61 (n : ℕ) (lo : 61 ≤ n) (hi : n ≤ 80) : Good n := by
  interval_cases n
  · exact witness 61 93 283 487 tally283 tally487 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 62 88 293 457 tally293 tally457 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 63 223 307 1409 tally307 tally1409 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 64 80 311 409 tally311 tally409 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 65 91 313 467 tally313 tally467 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 66 84 317 433 tally317 tally433 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 67 75 331 379 tally331 tally379 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 68 74 337 373 tally337 tally373 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 69 71 347 353 tally347 tally353 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 70 223 349 1409 tally349 tally1409 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 71 69 353 347 tally353 tally347 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 72 226 359 1429 tally359 tally1429 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 73 71 367 353 tally367 tally353 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 74 1 373 2 tally373 tally2 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 75 67 379 331 tally379 tally331 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 76 1 383 2 tally383 tally2 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 77 67 389 331 tally389 tally331 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 78 2 397 3 tally397 tally3 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 79 226 401 1429 tally401 tally1429 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 80 64 409 311 tally409 tally311 (by decide +kernel) (by decide +kernel) (by decide) (by decide)

private theorem cases81 (n : ℕ) (lo : 81 ≤ n) (hi : n ≤ 100) : Good n := by
  interval_cases n
  · exact witness 81 5 419 11 tally419 tally11 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 82 223 421 1409 tally421 tally1409 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 83 57 431 269 tally431 tally269 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 84 4 433 7 tally433 tally7 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 85 5 439 11 tally439 tally11 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 86 4 443 7 tally443 tally7 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 87 5 449 11 tally449 tally11 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 88 6 457 13 tally457 tally13 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 89 57 461 269 tally461 tally269 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 90 4 463 7 tally463 tally7 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 91 65 467 313 tally467 tally313 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 92 54 479 251 tally479 tally251 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 93 9 487 23 tally487 tally23 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 94 8 491 19 tally491 tally19 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 95 11 499 31 tally499 tally31 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 96 12 503 37 tally503 tally37 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 97 11 509 31 tally509 tally31 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 98 22 521 79 tally521 tally79 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 99 15 523 47 tally523 tally47 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 100 574 541 4177 tally541 tally4177 (by decide +kernel) (by decide +kernel) (by decide) (by decide)

private theorem cases101 (n : ℕ) (lo : 101 ≤ n) (hi : n ≤ 120) : Good n := by
  interval_cases n
  · exact witness 101 1291 547 10589 tally547 tally10589 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 102 221 557 1381 tally557 tally1381 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 103 221 563 1381 tally563 tally1381 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 104 221 569 1381 tally569 tally1381 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 105 587 571 4273 tally571 tally4273 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 106 6866 577 69143 tally577 tally69143 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 107 221 587 1381 tally587 tally1381 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 108 221 593 1381 tally593 tally1381 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 109 221 599 1381 tally599 tally1381 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 110 582 601 4243 tally601 tally4243 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 111 6881 607 69313 tally607 tally69313 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 112 580 613 4231 tally613 tally4231 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 113 581 617 4241 tally617 tally4241 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 114 238 619 1493 tally619 tally1493 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 115 581 631 4241 tally631 tally4241 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 116 221 641 1381 tally641 tally1381 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 117 575 643 4201 tally643 tally4201 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 118 576 647 4211 tally647 tally4211 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 119 1320 653 10859 tally653 tally10859 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 120 1317 659 10837 tally659 tally10837 (by decide +kernel) (by decide +kernel) (by decide) (by decide)

private theorem cases121 (n : ℕ) (lo : 121 ≤ n) (hi : n ≤ 140) : Good n := by
  interval_cases n
  · exact witness 121 238 661 1493 tally661 tally1493 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 122 1316 673 10831 tally673 tally10831 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 123 1329 677 10939 tally677 tally10939 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 124 1330 683 10949 tally683 tally10949 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 125 1330 691 10949 tally691 tally10949 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 126 221 701 1381 tally701 tally1381 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 127 218 709 1361 tally709 tally1361 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 128 2992 719 27361 tally719 tally27361 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 129 575 727 4201 tally727 tally4201 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 130 1329 733 10939 tally733 tally10939 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 131 577 739 4217 tally739 tally4217 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 132 1328 743 10937 tally743 tally10937 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 133 1328 751 10937 tally751 tally10937 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 134 1333 757 10979 tally757 tally10979 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 135 2997 761 27427 tally761 tally27427 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 136 6910 769 69691 tally769 tally69691 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 137 3009 773 27541 tally773 tally27541 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 138 206 787 1277 tally787 tally1277 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 139 207 797 1279 tally797 tally1279 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 140 210 809 1291 tally809 tally1291 (by decide +kernel) (by decide +kernel) (by decide) (by decide)

private theorem cases141 (n : ℕ) (lo : 141 ≤ n) (hi : n ≤ 160) : Good n := by
  interval_cases n
  · exact witness 141 208 811 1283 tally811 tally1283 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 142 210 821 1291 tally821 tally1291 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 143 208 823 1283 tally823 tally1283 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 144 207 827 1279 tally827 tally1279 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 145 206 829 1277 tally829 tally1277 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 146 207 839 1279 tally839 tally1279 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 147 205 853 1259 tally853 tally1259 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 148 210 857 1291 tally857 tally1291 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 149 208 859 1283 tally859 tally1283 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 150 207 863 1279 tally863 tally1279 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 151 205 877 1259 tally877 tally1259 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 152 210 881 1291 tally881 tally1291 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 153 208 883 1283 tally883 tally1283 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 154 207 887 1279 tally887 tally1279 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 155 199 907 1217 tally907 tally1217 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 156 198 911 1213 tally911 tally1213 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 157 199 919 1217 tally919 tally1217 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 158 197 929 1201 tally929 tally1201 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 159 194 937 1181 tally937 tally1181 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 160 197 941 1201 tally941 tally1201 (by decide +kernel) (by decide +kernel) (by decide) (by decide)

private theorem cases161 (n : ℕ) (lo : 161 ≤ n) (hi : n ≤ 180) : Good n := by
  interval_cases n
  · exact witness 161 197 947 1201 tally947 tally1201 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 162 197 953 1201 tally953 tally1201 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 163 190 967 1151 tally967 tally1151 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 164 193 971 1171 tally971 tally1171 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 165 193 977 1171 tally977 tally1171 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 166 193 983 1171 tally983 tally1171 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 167 190 991 1151 tally991 tally1151 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 168 190 997 1151 tally997 tally1151 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 169 581 1009 4241 tally1009 tally4241 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 170 191 1013 1153 tally1013 tally1153 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 171 191 1019 1153 tally1019 tally1153 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 172 190 1021 1151 tally1021 tally1151 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 173 191 1031 1153 tally1031 tally1153 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 174 190 1033 1151 tally1033 tally1151 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 175 190 1039 1151 tally1039 tally1151 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 176 191 1049 1153 tally1049 tally1153 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 177 190 1051 1151 tally1051 tally1151 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 178 191 1061 1153 tally1061 tally1153 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 179 190 1063 1151 tally1063 tally1151 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 180 190 1069 1151 tally1069 tally1151 (by decide +kernel) (by decide +kernel) (by decide) (by decide)

private theorem cases181 (n : ℕ) (lo : 181 ≤ n) (hi : n ≤ 200) : Good n := by
  interval_cases n
  · exact witness 181 182 1087 1091 tally1087 tally1091 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 182 181 1091 1087 tally1091 tally1087 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 183 593 1093 4339 tally1093 tally4339 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 184 191 1097 1153 tally1097 tally1153 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 185 191 1103 1153 tally1103 tally1153 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 186 191 1109 1153 tally1109 tally1153 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 187 595 1117 4357 tally1117 tally4357 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 188 592 1123 4337 tally1123 tally4337 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 189 597 1129 4373 tally1129 tally4373 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 190 163 1151 967 tally1151 tally967 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 191 170 1153 1013 tally1153 tally1013 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 192 163 1163 967 tally1163 tally967 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 193 3 1171 5 tally1171 tally5 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 194 4 1181 7 tally1181 tally7 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 195 4 1187 7 tally1187 tally7 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 196 4 1193 7 tally1193 tally7 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 197 5 1201 11 tally1201 tally11 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 198 7 1213 17 tally1213 tally17 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 199 6 1217 13 tally1217 tally13 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 200 6 1223 13 tally1223 tally13 (by decide +kernel) (by decide +kernel) (by decide) (by decide)

private theorem cases201 (n : ℕ) (lo : 201 ≤ n) (hi : n ≤ 220) : Good n := by
  interval_cases n
  · exact witness 201 6 1229 13 tally1229 tally13 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 202 5 1231 11 tally1231 tally11 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 203 5 1237 11 tally1237 tally11 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 204 7 1249 17 tally1249 tally17 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 205 8 1259 19 tally1259 tally19 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 206 14 1277 43 tally1277 tally43 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 207 13 1279 41 tally1279 tally41 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 208 11 1283 31 tally1283 tally31 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 209 11 1289 31 tally1289 tally31 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 210 9 1291 23 tally1291 tally23 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 211 9 1297 23 tally1297 tally23 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 212 8 1301 19 tally1301 tally19 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 213 7 1303 17 tally1303 tally17 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 214 6 1307 13 tally1307 tally13 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 215 8 1319 19 tally1319 tally19 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 216 7 1321 17 tally1321 tally17 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 217 7 1327 17 tally1327 tally17 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 218 21 1361 73 tally1361 tally73 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 219 21 1367 73 tally1367 tally73 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 220 21 1373 73 tally1373 tally73 (by decide +kernel) (by decide +kernel) (by decide) (by decide)

private theorem cases221 (n : ℕ) (lo : 221 ≤ n) (hi : n ≤ 240) : Good n := by
  interval_cases n
  · exact witness 221 23 1381 83 tally1381 tally83 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 222 30 1399 113 tally1399 tally113 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 223 42 1409 181 tally1409 tally181 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 224 60 1423 281 tally1423 tally281 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 225 46 1427 199 tally1427 tally199 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 226 45 1429 197 tally1429 tally197 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 227 42 1433 181 tally1433 tally181 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 228 42 1439 181 tally1439 tally181 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 229 45 1447 197 tally1447 tally197 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 230 42 1451 181 tally1451 tally181 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 231 30 1453 113 tally1453 tally113 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 232 30 1459 113 tally1459 tally113 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 233 45 1471 197 tally1471 tally197 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 234 46 1481 199 tally1481 tally199 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 235 45 1483 197 tally1483 tally197 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 236 42 1487 181 tally1487 tally181 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 237 30 1489 113 tally1489 tally113 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 238 29 1493 109 tally1493 tally109 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 239 29 1499 109 tally1499 tally109 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 240 42 1511 181 tally1511 tally181 (by decide +kernel) (by decide +kernel) (by decide) (by decide)

private theorem cases241 (n : ℕ) (lo : 241 ≤ n) (hi : n ≤ 260) : Good n := by
  interval_cases n
  · exact witness 241 46 1523 199 tally1523 tally199 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 242 60 1531 281 tally1531 tally281 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 243 567 1543 4127 tally1543 tally4127 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 244 574 1549 4177 tally1549 tally4177 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 245 61 1553 283 tally1553 tally283 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 246 61 1559 283 tally1559 tally283 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 247 1385 1567 11489 tally1567 tally11489 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 248 61 1571 283 tally1571 tally283 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 249 587 1579 4273 tally1579 tally4273 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 250 61 1583 283 tally1583 tally283 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 251 1382 1597 11467 tally1597 tally11467 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 252 1392 1601 11551 tally1601 tally11551 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 253 587 1607 4273 tally1607 tally4273 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 254 582 1609 4243 tally1609 tally4243 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 255 61 1613 283 tally1613 tally283 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 256 61 1619 283 tally1619 tally283 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 257 60 1621 281 tally1621 tally281 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 258 60 1627 281 tally1627 tally281 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 259 61 1637 283 tally1637 tally283 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 260 3210 1657 29573 tally1657 tally29573 (by decide +kernel) (by decide +kernel) (by decide) (by decide)

private theorem cases261 (n : ℕ) (lo : 261 ≤ n) (hi : n ≤ 280) : Good n := by
  interval_cases n
  · exact witness 261 587 1663 4273 tally1663 tally4273 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 262 588 1667 4283 tally1667 tally4283 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 263 583 1669 4253 tally1669 tally4253 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 264 3210 1693 29573 tally1693 tally29573 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 265 567 1697 4127 tally1697 tally4127 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 266 1396 1699 11597 tally1699 tally11597 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 267 3215 1709 29629 tally1709 tally29629 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 268 3220 1721 29671 tally1721 tally29671 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 269 1396 1723 11597 tally1723 tally11597 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 270 7288 1733 73847 tally1733 tally73847 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 271 571 1741 4153 tally1741 tally4153 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 272 1396 1747 11597 tally1747 tally11597 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 273 567 1753 4127 tally1753 tally4127 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 274 574 1759 4177 tally1759 tally4177 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 275 573 1777 4159 tally1777 tally4159 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 276 566 1783 4111 tally1783 tally4111 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 277 1396 1787 11597 tally1787 tally11597 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 278 1393 1789 11579 tally1789 tally11579 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 279 7301 1801 73999 tally1801 tally73999 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 280 566 1811 4111 tally1811 tally4111 (by decide +kernel) (by decide +kernel) (by decide) (by decide)

private theorem cases281 (n : ℕ) (lo : 281 ≤ n) (hi : n ≤ 300) : Good n := by
  interval_cases n
  · exact witness 281 551 1823 4001 tally1823 tally4001 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 282 558 1831 4049 tally1831 tally4049 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 283 555 1847 4019 tally1847 tally4019 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 284 540 1861 3907 tally1861 tally3907 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 285 557 1867 4027 tally1867 tally4027 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 286 7301 1871 73999 tally1871 tally73999 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 287 553 1873 4007 tally1873 tally4007 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 288 550 1877 3989 tally1877 tally3989 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 289 551 1879 4001 tally1879 tally4001 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 290 7312 1889 74131 tally1889 tally74131 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 291 553 1901 4007 tally1901 tally4007 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 292 560 1907 4057 tally1907 tally4057 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 293 559 1913 4051 tally1913 tally4051 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 294 540 1931 3907 tally1931 tally3907 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 295 7351 1933 74527 tally1933 tally74527 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 296 542 1949 3917 tally1949 tally3917 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 297 557 1951 4027 tally1951 tally4027 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 298 534 1973 3851 tally1973 tally3851 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 299 545 1979 3929 tally1979 tally3929 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · exact witness 300 534 1987 3851 tally1987 tally3851 (by decide +kernel) (by decide +kernel) (by decide) (by decide)

theorem OMA.solution : OMA.R_OeisA247824_conjecture_1_R1_H1_R1.H1 := by
  intro n hn hmax
  change Good n
  by_cases h20 : n ≤ 20
  · exact cases1 n (by omega) h20
  by_cases h40 : n ≤ 40
  · exact cases21 n (by omega) h40
  by_cases h60 : n ≤ 60
  · exact cases41 n (by omega) h60
  by_cases h80 : n ≤ 80
  · exact cases61 n (by omega) h80
  by_cases h100 : n ≤ 100
  · exact cases81 n (by omega) h100
  by_cases h120 : n ≤ 120
  · exact cases101 n (by omega) h120
  by_cases h140 : n ≤ 140
  · exact cases121 n (by omega) h140
  by_cases h160 : n ≤ 160
  · exact cases141 n (by omega) h160
  by_cases h180 : n ≤ 180
  · exact cases161 n (by omega) h180
  by_cases h200 : n ≤ 200
  · exact cases181 n (by omega) h200
  by_cases h220 : n ≤ 220
  · exact cases201 n (by omega) h220
  by_cases h240 : n ≤ 240
  · exact cases221 n (by omega) h240
  by_cases h260 : n ≤ 260
  · exact cases241 n (by omega) h260
  by_cases h280 : n ≤ 280
  · exact cases261 n (by omega) h280
  exact cases281 n (by omega) hmax

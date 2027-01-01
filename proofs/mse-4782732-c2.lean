import OMAStatements.S_mse_4782732_c2
import Mathlib

namespace WG
open OMA.S_mse_4782732_c2

lemma ladder (H N k : ℕ) (p : ℕ → ℕ)
    (h2 : ∀ m, Even m → 4 ≤ m → m ≤ H → SumTwoPrimes m)
    (hp : IsPrimeLadder H p k) (hN : N ≤ p k + H) (n : ℕ) (ho : Odd n) (h7 : 7 ≤ n) (hn : n ≤ N) :
    SumThreePrimes n := by
  let Q : ℕ → Prop := fun i => i ≤ k ∧ p i + 4 ≤ n
  classical
  have hQ0 : Q 0 := ⟨Nat.zero_le _, by rw [hp.start]; omega⟩
  let i := Nat.findGreatest Q k
  have hi : Q i := Nat.findGreatest_spec (P := Q) (Nat.zero_le k) hQ0
  obtain ⟨hik, hin⟩ := hi
  have hoi := hp.odd i hik
  have hle : n ≤ p i + H := by
    rcases hik.eq_or_lt with h | h
    · rw [h]; omega
    · have hs := hp.step i h
      have hno : ¬ Q (i + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self _) h
      have h4 : ¬ p (i + 1) + 4 ≤ n := fun h' => hno ⟨h, h'⟩
      obtain ⟨a, ha⟩ := hp.odd (i + 1) h
      obtain ⟨b, hb⟩ := ho
      omega
  have hev : Even (n - p i) := Nat.Odd.sub_odd ho hoi
  obtain ⟨q, r, hq, hr, e⟩ := h2 (n - p i) hev (by omega) (by omega)
  exact ⟨p i, q, r, hp.prime i hik, hq, hr, by omega⟩

/-- trial division with fuel -/
def loop (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => bif Nat.blt n (d * d) then true else bif Nat.beq (n % d) 0 then false else loop n f (d + 1)

lemma loop_sound (n : ℕ) (hn : 2 ≤ n) : ∀ f d, (∀ e, 2 ≤ e → e < d → ¬ e ∣ n) → loop n f d = true → n.Prime := by
  intro f
  induction f with
  | zero => intro d _ h; simp [loop] at h
  | succ f ih =>
    intro d hd h
    unfold loop at h
    by_cases h1 : n < d * d
    · rw [Nat.prime_def_le_sqrt]
      refine ⟨hn, fun m hm hs => hd m hm ?_⟩
      have := Nat.sqrt_lt.2 h1
      omega
    · have h1' : Nat.blt n (d * d) = false := by
        rw [← Bool.not_eq_true, Nat.blt_eq]; exact h1
      rw [h1', cond_false] at h
      by_cases h2 : n % d = 0
      · have : Nat.beq (n % d) 0 = true := by rw [Nat.beq_eq]; exact h2
        rw [this, cond_true] at h; exact absurd h (by simp)
      · have : Nat.beq (n % d) 0 = false := by
          rw [← Bool.not_eq_true, Nat.beq_eq]; exact h2
        rw [this, cond_false] at h
        refine ih (d + 1) (fun e he hlt hdiv => ?_) h
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h' | h'
        · exact hd e he h' hdiv
        · subst h'; exact h2 (Nat.mod_eq_zero_of_dvd hdiv)

def isP (n : ℕ) : Bool := Nat.ble 2 n && loop n 1000 2

lemma isP_sound {n : ℕ} (h : isP n = true) : n.Prime := by
  unfold isP at h
  rw [Bool.and_eq_true, Nat.ble_eq] at h
  exact loop_sound n h.1 1000 2 (by intro e h1 h2; omega) h.2

def gb (m : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103].any
    fun q => isP q && isP (m - q) && Nat.ble q m

/-- `gb` for the even numbers `6, 8, ..., 2 j + 4`. -/
def gbs : ℕ → Bool
  | 0 => true
  | j + 1 => gb (2 * j + 6) && gbs j

lemma gbs_sound : ∀ j, gbs j = true → ∀ i < j, gb (2 * i + 6) = true := by
  intro j
  induction j with
  | zero => intro _ i hi; omega
  | succ j ih =>
    intro h i hi
    unfold gbs at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | h'
    · exact ih h.2 i h'
    · subst h'; exact h.1

lemma gb_ok : gbs 998 = true := by decide +kernel

lemma gold (m : ℕ) (he : Even m) (h4 : 4 ≤ m) (hH : m ≤ 2000) : SumTwoPrimes m := by
  rcases h4.eq_or_lt with h | h
  · exact ⟨2, 2, Nat.prime_two, Nat.prime_two, by omega⟩
  · obtain ⟨a, ha⟩ := he
    have := gbs_sound 998 gb_ok (a - 3) (by omega)
    rw [show 2 * (a - 3) + 6 = m by omega] at this
    unfold gb at this
    rw [List.any_eq_true] at this
    obtain ⟨q, -, hq⟩ := this
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at hq
    exact ⟨q, m - q, isP_sound hq.1.1, isP_sound hq.1.2, by omega⟩

def rungs : List ℕ :=
  [3, 1999, 3989, 5987, 7963, 9949, 11941, 13933, 15923, 17921, 19919, 21911, 23909, 25903, 27901,
    29881, 31873, 33871, 35869, 37861, 39857, 41851, 43801, 45779, 47777, 49757, 51749, 53731, 55721,
    57719, 59707, 61703, 63697, 65687, 67679, 69677, 71671, 73651, 75641, 77621, 79613, 81611, 83609,
    85607, 87589, 89567, 91541, 93529, 95527, 97523, 99497, 101489, 103483, 105467, 107453, 109451,
    111443, 113437, 115429, 117427, 119419, 121403, 123401, 125399, 127373, 129361, 131357, 133351,
    135349, 137341, 139339, 141319, 143291, 145289, 147283, 149269, 151253, 153247, 155231, 157229,
    159227, 161221, 163211, 165203, 167197, 169181, 171179, 173177, 175141, 177131, 179119, 181087,
    183067, 185063, 187049, 189043, 191039, 193031, 195029, 197023, 199021, 201011, 202999, 204983,
    206953, 208933, 210929, 212923, 214913, 216911, 218887, 220879, 222877, 224869, 226843, 228841,
    230833, 232823, 234811, 236807, 238801, 240797, 242789, 244787, 246781, 248779, 250777, 252767,
    254753, 256723, 258721, 260717, 262709, 264697, 266689, 268661, 270659, 272651, 274627, 276623,
    278617, 280613, 282599, 284593, 286591, 288583, 290557, 292549, 294529, 296519, 298513, 300511,
    302507, 304501, 306491, 308489, 310481, 312469, 314467, 316453, 318443, 320431, 322429, 324427,
    326369, 328357, 330347, 332317, 334297, 336263, 338251, 340237, 342233, 344231, 346223, 348221,
    350219, 352217, 354209, 356197, 358181, 360169, 362161, 364141, 366139, 368129, 370121, 372107,
    374093, 376081, 378071, 380059, 382037, 384029, 386017, 388009, 390001, 391999, 393997, 395971,
    397963, 399953, 401939, 403933, 405917, 407899, 409897, 411883, 413879, 415873, 417869, 419831,
    421807, 423803, 425801, 427789, 429773, 431759, 433747, 435739, 437729, 439723, 441713, 443711,
    445703, 447701, 449699, 451691, 453683, 455681, 457679, 459677, 461653, 463649, 465643, 467641,
    469631, 471619, 473617, 475613, 477593, 479581, 481577, 483563, 485543, 487507, 489493, 491489,
    493481, 495461, 497449, 499439, 501427, 503423, 505411, 507401, 509393, 511391, 513371, 515369,
    517367, 519359, 521357, 523351, 525313, 527291, 529273, 531263, 533261, 535243, 537241, 539237,
    541231, 543227, 545213, 547171, 549169, 551143, 553141, 555119, 557093, 559081, 561079, 563077,
    565069, 567067, 569057, 571049, 573047, 575033, 577009, 578999, 580997, 582983, 584981, 586979,
    588977, 590963, 592939, 594931, 596929, 598903, 600893, 602891, 604883, 606863, 608857, 610849,
    612847, 614843, 616841, 618833, 620831, 622813, 624809, 626797, 628787, 630737, 632717, 634709,
    636697, 638689, 640687, 642683, 644671, 646669, 648653, 650627, 652621, 654613, 656609, 658607,
    660601, 662591, 664589, 666559, 668543, 670541, 672521, 674501, 676493, 678481, 680453, 682447,
    684443, 686437, 688433, 690427, 692423, 694409, 696403, 698393, 700391, 702379, 704357, 706337,
    708329, 710327, 712321, 714283, 716279, 718271, 720257, 722243, 724219, 726191, 728173, 730157,
    732133, 734131, 736121, 738109, 740099, 742073, 744071, 746069, 748057, 750037, 752033, 754027,
    756023, 758003, 759973, 761963, 763957, 765953, 767951, 769943, 771941, 773939, 775937, 777919,
    779899, 781897, 783877, 785861, 787837, 789829, 791827, 793813, 795803, 797773, 799759, 801733,
    803731, 805729, 807707, 809701, 811697, 813677, 815671, 817669, 819659, 821651, 823643, 825637,
    827633, 829627, 831619, 833617, 835609, 837601, 839599, 841597, 843589, 845567, 847549, 849539,
    851537, 853529, 855527, 857513, 859493, 861491, 863479, 865477, 867467, 869461, 871459, 873437,
    875429, 877423, 879413, 881411, 883409, 885403, 887401, 889391, 891389, 893383, 895361, 897359,
    899321, 901309, 903269, 905249, 907237, 909217, 911201, 913183, 915181, 917179, 919169, 921157,
    923147, 925121, 927097, 929087, 931067, 933061, 935059, 937049, 939019, 941011, 943009, 944987,
    946969, 948947, 950933, 952927, 954923, 956909, 958901, 960889, 962869, 964861, 966817, 968809,
    970799, 972793, 974773, 976727, 978713, 980711, 982703, 984701, 986693, 988681, 990673, 992659,
    994657, 996649, 998633]

def good : List ℕ → Bool
  | [] => true
  | [a] => isP a && Nat.beq (a % 2) 1
  | a :: b :: l => isP a && Nat.beq (a % 2) 1 && Nat.ble (b + 2) (a + 2000) && good (b :: l)

lemma good_sound : ∀ l : List ℕ, good l = true → ∀ i < l.length,
    (l.getD i 0).Prime ∧ Odd (l.getD i 0) ∧ (i + 1 < l.length → l.getD (i + 1) 0 + 2 ≤ l.getD i 0 + 2000) := by
  intro l
  induction l with
  | nil => intro _ i hi; simp at hi
  | cons a l ih =>
    cases l with
    | nil =>
      intro h i hi
      have : i = 0 := by simpa using hi
      subst this
      unfold good at h
      rw [Bool.and_eq_true, Nat.beq_eq] at h
      exact ⟨isP_sound h.1, Nat.odd_iff.2 h.2, by simp⟩
    | cons b l =>
      intro h i hi
      unfold good at h
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
      cases i with
      | zero => exact ⟨isP_sound h.1.1.1, Nat.odd_iff.2 h.1.1.2, fun _ => h.1.2⟩
      | succ i =>
        have := ih h.2 i (by simpa using hi)
        refine ⟨this.1, this.2.1, fun h' => this.2.2 (by simpa using h')⟩

lemma rungs_ok : good rungs = true := by decide +kernel
lemma rungs_len : rungs.length = 503 := by decide +kernel

lemma rungs_ladder : IsPrimeLadder 2000 (fun i => rungs.getD i 0) 502 where
  start := rfl
  prime i hi := (good_sound _ rungs_ok i (by rw [rungs_len]; omega)).1
  odd i hi := (good_sound _ rungs_ok i (by rw [rungs_len]; omega)).2.1
  step i hi := (good_sound _ rungs_ok i (by rw [rungs_len]; omega)).2.2 (by rw [rungs_len]; omega)

end WG

open OMA.S_mse_4782732_c2 in
theorem OMA.solution : type_of% @OMA.S_mse_4782732_c2.main := by
  refine ⟨fun H N k p h2 hp hN hbig n ho h7 => ?_, fun n ho h7 hn => ?_⟩
  · rcases le_or_gt n N with h | h
    · exact WG.ladder H N k p h2 hp hN n ho h7 h
    · exact hbig n ho h
  · exact WG.ladder 2000 (10 ^ 6) _ _ WG.gold WG.rungs_ladder (by decide +kernel) n ho h7 hn

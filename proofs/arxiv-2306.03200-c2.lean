import OMAStatements.S_arxiv_2306_03200_c2
import Mathlib

namespace W27Sev
open OMA.S_arxiv_2306_03200_c2

abbrev V := Fin 8 → ℤ

private lemma even8 (v : V) : ∃ k, e8 v v = 2 * k := by
  refine ⟨v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 + v 4 * v 4 + v 5 * v 5 + v 6 * v 6 + v 7 * v 7
    - v 0 * v 2 - v 2 * v 3 - v 1 * v 3 - v 3 * v 4 - v 4 * v 5 - v 5 * v 6 - v 6 * v 7, ?_⟩
  unfold e8; ring

private lemma pos8 (v : V) : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2
    ≤ 100 * e8 v v := by
  have h : ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2 : ℤ) : ℚ)
      ≤ ((100 * e8 v v : ℤ) : ℚ) := by
    have e : ((100 * e8 v v : ℤ) : ℚ) - ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2 : ℤ) : ℚ)
      = 199 * ((v 0 : ℚ) + (-100/199) * v 2)^2 + 199 * ((v 1 : ℚ) + (-100/199) * v 3)^2
        + 29601/199 * ((v 2 : ℚ) + (-19900/29601) * v 3)^2
        + 480209201/5890599 * ((v 3 : ℚ) + (-589059900/480209201) * v 4)^2
        + 36655640999/480209201 * ((v 4 : ℚ) + (-48020920100/36655640999) * v 5)^2
        + 2492380548801/36655640999 * ((v 5 : ℚ) + (-3665564099900/2492380548801) * v 6)^2
        + 129427319221399/2492380548801 * ((v 6 : ℚ) + (-249238054880100/129427319221399) * v 7)^2
        + 832231037048401/129427319221399 * (v 7 : ℚ)^2 := by
      unfold e8; push_cast; ring
    have : (0 : ℚ) ≤ ((100 * e8 v v : ℤ) : ℚ)
      - ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2 : ℤ) : ℚ) := by
      rw [e]; positivity
    linarith
  exact_mod_cast h

private lemma coord (v : V) (i : Fin 8) : v i ^ 2 ≤ 100 * e8 v v := by
  have h := pos8 v
  have h0 := fun j => sq_nonneg (v j)
  have a0 := h0 0; have a1 := h0 1; have a2 := h0 2; have a3 := h0 3
  have a4 := h0 4; have a5 := h0 5; have a6 := h0 6; have a7 := h0 7
  fin_cases i <;> simp <;> linarith

private lemma nonneg8 (v : V) : 0 ≤ e8 v v := by have := coord v 0; nlinarith [sq_nonneg (v 0)]

private lemma zero8 {v : V} (h : e8 v v = 0) : v = 0 := by
  funext i
  have := coord v i
  rw [h] at this
  exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm (by linarith) (sq_nonneg _))

private lemma fin8 (N : ℤ) : {v : V | e8 v v = N}.Finite := by
  refine (Set.finite_Icc (fun _ => -(100 * |N|) : V) (fun _ => 100 * |N|)).subset fun v hv => ?_
  have h : ∀ i, |v i| ≤ 100 * |N| := fun i => by
    have h1 := coord v i
    rw [show e8 v v = N from hv] at h1
    have h2 := le_abs_self N
    have h3 : |v i| ≤ v i ^ 2 := by
      rw [← sq_abs]
      rcases (abs_nonneg (v i)).eq_or_lt with h | h
      · rw [← h]; simp
      · nlinarith [Int.add_one_le_iff.2 h]
    linarith
  exact ⟨fun i => (abs_le.1 (h i)).1, fun i => (abs_le.1 (h i)).2⟩

private lemma sec_iff (s : NS) : IsSection s ↔ s.1 = 1 ∧ 2 * s.2.1 = e8 s.2.2 s.2.2 := by
  obtain ⟨a, b, v⟩ := s
  have h0 : e8 v 0 = 0 := by simp [e8]
  simp only [IsSection, dot, F, h0]
  constructor
  · rintro ⟨h1, h2⟩
    have : a = 1 := by linarith
    subst this; exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, h2⟩; constructor <;> linarith

private lemma par (v w : V) : 2 * (e8 v v + e8 w w) = e8 (v + w) (v + w) + e8 (v - w) (v - w) := by
  simp only [e8, Pi.add_apply, Pi.sub_apply]; ring

private lemma dbl (u : V) : e8 (2 • u) (2 • u) = 4 * e8 u u := by
  simp only [e8, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]; push_cast; ring

section
variable {L : NS} {g : ℕ} (h1 : dot L F = 2) (h2 : dot L L = 2 * g)
include h1 h2

private lemma Ldata : L.1 = 2 ∧ e8 L.2.2 L.2.2 = 4 * L.2.1 - 4 - 2 * g := by
  obtain ⟨a, b, w⟩ := L
  have h0 : e8 w 0 = 0 := by simp [e8]
  simp only [dot, F, h0] at h1 h2 ⊢
  have : a = 2 := by linarith
  subst this; exact ⟨rfl, by linarith⟩

private lemma pair_data {m : ℕ} {p : NS × NS} (hp : p ∈ pairs L m) :
    p.1.1 = 1 ∧ p.2.1 = 1 ∧ 2 * p.1.2.1 = e8 p.1.2.2 p.1.2.2 ∧ 2 * p.2.2.1 = e8 p.2.2.2 p.2.2.2 ∧
    p.1.2.1 + p.2.2.1 + m = L.2.1 ∧ p.1.2.2 + p.2.2.2 = L.2.2 ∧
    e8 (p.1.2.2 - p.2.2.2) (p.1.2.2 - p.2.2.2) = 2 * ((g : ℤ) + 2 - 2 * m) := by
  obtain ⟨hs, ht, hst⟩ := hp
  obtain ⟨-, hL⟩ := Ldata h1 h2
  rw [sec_iff] at hs ht
  have e1 := congrArg (fun x : NS => x.2.1) hst
  have e2 := congrArg (fun x : NS => x.2.2) hst
  simp [F] at e1 e2
  refine ⟨hs.1, ht.1, hs.2, ht.2, e1, e2, ?_⟩
  have := par p.1.2.2 p.2.2.2
  rw [e2] at this
  linarith [hs.2, ht.2]

private lemma pfin (m : ℕ) : (pairs L m).Finite ∧ ((pairs L m).Nonempty → 2 * m ≤ g + 2) := by
  constructor
  · refine Set.Finite.of_injOn (f := fun p : NS × NS => p.1.2.2 - p.2.2.2)
      (t := {d | e8 d d = 2 * ((g : ℤ) + 2 - 2 * m)}) ?_ ?_ (fin8 _)
    · intro p hp; exact (pair_data h1 h2 hp).2.2.2.2.2.2
    · intro p hp q hq h
      obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := pair_data h1 h2 hp
      obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := pair_data h1 h2 hq
      have c1 : p.1.2.2 = q.1.2.2 := by
        funext i
        have := congrFun h i; have := congrFun a6 i; have := congrFun b6 i
        simp only [Pi.sub_apply, Pi.add_apply] at *; omega
      have c2 : p.2.2.2 = q.2.2.2 := by
        funext i
        have := congrFun h i; have := congrFun a6 i; have := congrFun b6 i
        simp only [Pi.sub_apply, Pi.add_apply] at *; omega
      rw [c1] at a3; rw [c2] at a4
      exact Prod.ext (Prod.ext (by omega) (Prod.ext (by omega) c1)) (Prod.ext (by omega) (Prod.ext (by omega) c2))
  · rintro ⟨p, hp⟩
    have := (pair_data h1 h2 hp).2.2.2.2.2.2
    have h3 := nonneg8 (p.1.2.2 - p.2.2.2)
    omega

private lemma pcard (m : ℕ) (hm : 2 * m ≤ g + 2) : (pairs L m).ncard = cosetCount L.2.2 (g + 2 - 2 * m) := by
  have hc : ((g + 2 - 2 * m : ℕ) : ℤ) = (g : ℤ) + 2 - 2 * m := by push_cast [Nat.cast_sub hm]; ring
  unfold cosetCount
  refine Set.ncard_congr (fun p _ => p.1.2.2 - p.2.2.2) ?_ ?_ ?_
  · intro p hp
    obtain ⟨-, -, -, -, -, a6, a7⟩ := pair_data h1 h2 hp
    refine ⟨by rw [a7, hc], -p.2.2.2, ?_⟩
    rw [← a6]; funext i; simp; ring
  · intro p q hp hq h
    obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := pair_data h1 h2 hp
    obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := pair_data h1 h2 hq
    have c1 : p.1.2.2 = q.1.2.2 := by
      funext i
      have := congrFun h i; have := congrFun a6 i; have := congrFun b6 i
      simp only [Pi.sub_apply, Pi.add_apply] at *; omega
    have c2 : p.2.2.2 = q.2.2.2 := by
      funext i
      have := congrFun h i; have := congrFun a6 i; have := congrFun b6 i
      simp only [Pi.sub_apply, Pi.add_apply] at *; omega
    rw [c1] at a3; rw [c2] at a4
    exact Prod.ext (Prod.ext (by omega) (Prod.ext (by omega) c1)) (Prod.ext (by omega) (Prod.ext (by omega) c2))
  · rintro d ⟨hd, u, rfl⟩
    obtain ⟨hL1, hL⟩ := Ldata h1 h2
    obtain ⟨k, hk⟩ := even8 (L.2.2 + u)
    obtain ⟨l, hl⟩ := even8 (-u)
    have e1 : L.2.2 + u + -u = L.2.2 := by abel
    have e2 : L.2.2 + u - -u = L.2.2 + 2 • u := by rw [two_smul]; abel
    have hp := par (L.2.2 + u) (-u)
    rw [e1, e2, hd, hk, hl, hL, hc] at hp
    refine ⟨((1, k, L.2.2 + u), (1, l, -u)), ⟨(sec_iff _).2 ⟨rfl, hk.symm⟩, (sec_iff _).2 ⟨rfl, hl.symm⟩, ?_⟩, e2⟩
    refine Prod.ext (by simp [F, hL1]) (Prod.ext (by simp [F]; linarith) (by simp [F]))

private lemma simple {p : NS × NS} (hp : p ∈ pairs L 0) : p.1 ≠ p.2 ∧ dot p.1 p.2 = g + 1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := pair_data h1 h2 hp
  constructor
  · intro h
    rw [h, sub_self] at a7
    have : e8 0 0 = 0 := by simp [e8]
    rw [this] at a7; push_cast at a7; omega
  · have h3 : e8 (p.1.2.2 - p.2.2.2) (p.1.2.2 - p.2.2.2) =
        e8 p.1.2.2 p.1.2.2 + e8 p.2.2.2 p.2.2.2 - 2 * e8 p.1.2.2 p.2.2.2 := by
      simp only [e8, Pi.sub_apply]; ring
    rw [a7] at h3
    simp only [dot, a1, a2]
    push_cast at h3; linarith

private lemma eq_iff {m : ℕ} {p : NS × NS} (hp : p ∈ pairs L m) : p.1 = p.2 ↔ 2 * m = g + 2 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := pair_data h1 h2 hp
  constructor
  · intro h
    rw [h, sub_self] at a7
    have : e8 0 0 = 0 := by simp [e8]
    rw [this] at a7; omega
  · intro h
    have : p.1.2.2 = p.2.2.2 := sub_eq_zero.1 (zero8 (by rw [a7]; omega))
    rw [this] at a3
    exact Prod.ext (by omega) (Prod.ext (by omega) this)

private lemma constsum {S : Set (NS × NS)} (hS : S.Finite) {f : NS × NS → ℤ} {c : ℤ} (h : ∀ p ∈ S, f p = c) :
    ∑ᶠ p ∈ S, f p = c * S.ncard := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hS, Finset.sum_congr rfl fun p hp => h p (hS.mem_toFinset.1 hp),
    Finset.sum_const, Set.ncard_eq_toFinset_card S hS, nsmul_eq_mul, mul_comm]

open Classical in
private lemma inner_sum (m : ℕ) (hm : 2 * m ≤ g + 2) :
    ∑ᶠ p ∈ pairs L m, (if p.1 = p.2 then 2 else 1) * mult p.1 p.2 m =
      (2 * ArithmeticFunction.sigma 1 m - if 2 * m = g + 2 ∧ IsSquare m then 2 else 0) *
        cosetCount L.2.2 (g + 2 - 2 * m) := by
  rw [← pcard h1 h2 m hm]
  refine constsum h1 h2 (pfin h1 h2 m).1 fun p hp => ?_
  have := eq_iff h1 h2 hp
  by_cases h : 2 * m = g + 2
  · have h' := this.2 h
    by_cases hs : IsSquare m
    · simp [mult, h', h, hs]; ring
    · simp [mult, h', h, hs]
  · have h' : ¬ p.1 = p.2 := fun e => h (this.1 e)
    simp [mult, h', h]

open Classical in
private lemma total : twicePredicted L g = (g + 1) * cosetCount L.2.2 (g + 2) + 24 * ∑ m ∈ Finset.Icc 1 ((g + 2) / 2),
    (ArithmeticFunction.sigma 1 m : ℤ) * cosetCount L.2.2 (g + 2 - 2 * m)
    - if 2 ∣ g ∧ IsSquare ((g + 2) / 2) then 24 * (cosetCount L.2.2 0 : ℤ) else 0 := by
  have e0 : {p ∈ pairs L 0 | p.1 ≠ p.2} = pairs L 0 := by
    ext p; exact ⟨fun h => h.1, fun h => ⟨h, (simple h1 h2 h).1⟩⟩
  have hs : ∑ m ∈ Finset.Icc 1 ((g + 2) / 2), (if 2 * m = g + 2 ∧ IsSquare m then 2 else 0) *
      (cosetCount L.2.2 (g + 2 - 2 * m) : ℤ) =
      if 2 ∣ g ∧ IsSquare ((g + 2) / 2) then 2 * (cosetCount L.2.2 0 : ℤ) else 0 := by
    rw [Finset.sum_eq_single ((g + 2) / 2)]
    · by_cases hg : 2 ∣ g
      · have h3 : 2 * ((g + 2) / 2) = g + 2 := by omega
        rw [h3]; simp [hg]
      · have h3 : ¬ 2 * ((g + 2) / 2) = g + 2 := by omega
        rw [if_neg (fun h => h3 h.1), if_neg (fun h => hg h.1), zero_mul]
    · intro m hm hne
      have : ¬ 2 * m = g + 2 := by omega
      simp [this]
    · intro h; exact (h (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)).elim
  unfold twicePredicted
  rw [e0, constsum h1 h2 (pfin h1 h2 0).1 fun p hp => (simple h1 h2 hp).2, pcard h1 h2 0 (by omega),
    Finset.sum_congr rfl fun m hm => inner_sum h1 h2 m (by have := Finset.mem_Icc.1 hm; omega)]
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [hs]
  simp only [mul_assoc, ← Finset.mul_sum, mul_zero, Nat.sub_zero]
  split_ifs <;> ring
end

private lemma cz (w : V) : ((∃ u, w = 2 • u) → cosetCount w 0 = 1) ∧ ((¬ ∃ u, w = 2 • u) → cosetCount w 0 = 0) := by
  constructor
  · rintro ⟨u, rfl⟩
    unfold cosetCount
    rw [Set.ncard_eq_one]
    refine ⟨0, Set.eq_singleton_iff_unique_mem.2 ⟨⟨by simp [e8], -u, by simp⟩, fun d hd => zero8 (by simpa using hd.1)⟩⟩
  · intro h
    unfold cosetCount
    rw [show {d : V | e8 d d = 2 * ((0 : ℕ) : ℤ) ∧ ∃ u, d = w + 2 • u} = ∅ from ?_, Set.ncard_empty]
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro d ⟨hd, u, hu⟩
    have : d = 0 := zero8 (by simpa using hd)
    refine h ⟨-u, ?_⟩
    rw [smul_neg]; exact eq_neg_of_add_eq_zero_left (hu.symm.trans this)

private lemma cW (u : V) (n : ℕ) : cosetCount (2 • u) n = {v : V | 2 * e8 v v = n}.ncard := by
  unfold cosetCount
  symm
  refine Set.ncard_congr (fun v _ => 2 • v) ?_ ?_ ?_
  · intro v hv
    have : 2 * e8 v v = n := hv
    exact ⟨by rw [dbl]; linarith, v - u, by rw [smul_sub]; abel⟩
  · intro v w _ _ h
    funext i; have := congrFun h i; simp at this; exact this
  · rintro d ⟨hd, v, rfl⟩
    refine ⟨u + v, ?_, by rw [smul_add]⟩
    rw [← smul_add, dbl] at hd
    change 2 * e8 (u + v) (u + v) = n
    linarith

end W27Sev

open W27Sev OMA.S_arxiv_2306_03200_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_03200_c2.main := by
  intro L g h1 h2
  refine ⟨pfin h1 h2, pcard h1 h2, fun p hp => simple h1 h2 hp, ?_, ?_⟩
  · rintro ⟨u, hu⟩
    refine ⟨fun n => by rw [hu]; exact cW u n, ?_⟩
    have hg : 2 ∣ g := by
      obtain ⟨-, h3⟩ := Ldata h1 h2
      rw [hu, dbl] at h3
      omega
    rw [total h1 h2, (cz _).1 ⟨u, hu⟩]
    simp [hg]
  · intro hu
    rw [total h1 h2, (cz _).2 hu]
    simp

import OMAStatements.S_mo_264017_c2
import Mathlib

namespace OMA.P_mo_264017_c2


open OMA.S_mo_264017_c2

lemma exsq (c : ℂ) : ∃ s : ℂ, s ^ 2 = c := IsAlgClosed.exists_pow_nat_eq c (by norm_num)

noncomputable def rt (c : ℂ) : ℂ := (exsq c).choose
lemma rt_sq (c : ℂ) : rt c ^ 2 = c := (exsq c).choose_spec

lemma wd {a b a' b' : Vec} {s t l m : ℂ} (h1 : a'.1 = l • a.1) (h2 : b'.1 = m • b.1)
    (h3 : s ^ 2 = l ^ 2 * m ^ 2 * t ^ 2) :
    ConeModSign.mk (rankOne s a b) = ConeModSign.mk (rankOne t a' b') := by
  apply Quotient.sound
  have : (l * m * t - s) * (l * m * t + s) = 0 := by linear_combination -h3
  rcases mul_eq_zero.1 this with h | h
  · left
    funext i j
    change t * a'.1 i * b'.1 j = s * a.1 i * b.1 j
    rw [h1, h2]; simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination (a.1 i * b.1 j) * h
  · right
    funext i j
    change t * a'.1 i * b'.1 j = -(s * a.1 i * b.1 j)
    rw [h1, h2]; simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination (a.1 i * b.1 j) * h

noncomputable def rho : Tot → ConeModSign :=
  Quotient.lift (fun p : Vec × Vec × ℂ => ConeModSign.mk (rankOne (rt p.2.2) p.1 p.2.1)) (by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ⟨l, m, _, _, h1, h2, h3⟩
    exact wd h1 h2 (by rw [rt_sq, rt_sq]; exact h3))

lemma rho_mk (a b : Vec) (s : ℂ) : rho (Tot.mk a b (s ^ 2)) = ConeModSign.mk (rankOne s a b) :=
  wd (l := 1) (m := 1) (by simp) (by simp) (by rw [rt_sq]; simp)

lemma ne_ix (a : Vec) : ∃ i, a.1 i ≠ 0 := Function.ne_iff.1 a.2

lemma inj {a b a' b' : Vec} {s t : ℂ} (hs : s ≠ 0)
    (h : ∀ i j, t * a'.1 i * b'.1 j = s * a.1 i * b.1 j) :
    Tot.mk a b (s ^ 2) = Tot.mk a' b' (t ^ 2) := by
  obtain ⟨i, hi⟩ := ne_ix a
  obtain ⟨j, hj⟩ := ne_ix b
  have h0 : t * a'.1 i * b'.1 j ≠ 0 := by rw [h]; exact mul_ne_zero (mul_ne_zero hs hi) hj
  have hb : b'.1 j ≠ 0 := right_ne_zero_of_mul h0
  have ha : a'.1 i ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have ht : t ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
  apply Quotient.sound
  refine ⟨s * b.1 j / (t * b'.1 j), s * a.1 i / (t * a'.1 i), by positivity, by positivity, ?_, ?_, ?_⟩
  · funext k
    change a'.1 k = s * b.1 j / (t * b'.1 j) * a.1 k
    field_simp
    linear_combination h k j
  · funext k
    change b'.1 k = s * a.1 i / (t * a'.1 i) * b.1 k
    field_simp
    linear_combination h i k
  · change s ^ 2 = (s * b.1 j / (t * b'.1 j)) ^ 2 * (s * a.1 i / (t * a'.1 i)) ^ 2 * t ^ 2
    have e : s * b.1 j / (t * b'.1 j) * (s * a.1 i / (t * a'.1 i)) * t = s := by
      field_simp
      linear_combination -h i j
    calc s ^ 2 = (s * b.1 j / (t * b'.1 j) * (s * a.1 i / (t * a'.1 i)) * t) ^ 2 := by rw [e]
      _ = _ := by ring

lemma factor (M : Cone) (hM : M.1 ≠ 0) : ∃ a b : Vec, M = rankOne 1 a b := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hM
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
  have hj : M.1 i j ≠ 0 := hj
  refine ⟨⟨fun k => M.1 k j, fun h => hj (congrFun h i)⟩,
    ⟨fun k => M.1 i k / M.1 i j, fun h => ?_⟩, ?_⟩
  · have := congrFun h j
    simp [hj] at this
  · apply Subtype.ext
    funext k l
    change M.1 k l = 1 * M.1 k j * (M.1 i l / M.1 i j)
    have hd := M.2
    field_simp
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at * <;>
      first | ring1 | linear_combination hd | linear_combination -hd

lemma vert_iff (M : Cone) : ConeModSign.mk M = ConeModSign.mk vertex ↔ M.1 = 0 := by
  constructor
  · intro h
    rcases Quotient.exact h with h | h
    · exact h.symm
    · have h : (0 : Fin 2 → Fin 2 → ℂ) = -M.1 := h
      exact neg_eq_zero.1 h.symm
  · intro h
    exact congrArg _ (Subtype.ext h)

lemma tot_ind (p : Tot) : ∃ a b s, p = Tot.mk a b (s ^ 2) := by
  induction p using Quotient.inductionOn with
  | h p => exact ⟨p.1, p.2.1, rt p.2.2, by rw [rt_sq]; rfl⟩

lemma r1_zero (a b : Vec) (s : ℂ) : (rankOne s a b).1 = 0 ↔ s = 0 := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := ne_ix a
    obtain ⟨j, hj⟩ := ne_ix b
    have : s * a.1 i * b.1 j = 0 := congrFun (congrFun h i) j
    simpa [hi, hj] using this
  · rintro rfl
    funext i j
    change 0 * a.1 i * b.1 j = 0
    ring

theorem result :
    ∃ ρ : Tot → ConeModSign,
      (∀ (a b : Vec) (s : ℂ), ρ (Tot.mk a b (s ^ 2)) = ConeModSign.mk (rankOne s a b)) ∧
      (∀ (a b : Vec) (c : ℂ) (M : Cone), ρ (Tot.mk a b c) = ConeModSign.mk M →
        ∀ i j k l, M.1 i j * M.1 k l = c * a.1 i * b.1 j * a.1 k * b.1 l) ∧
      Function.Surjective ρ ∧
      (∀ y : ConeModSign, y ≠ ConeModSign.mk vertex → ∃! p : Tot, ρ p = y) ∧
      (∀ (a b : Vec) (c : ℂ), ρ (Tot.mk a b c) = ConeModSign.mk vertex ↔ c = 0) ∧
      (∀ a b a' b' : Vec, Tot.mk a b 0 = Tot.mk a' b' 0 ↔
        (∃ l : ℂ, l ≠ 0 ∧ a'.1 = l • a.1) ∧ ∃ m : ℂ, m ≠ 0 ∧ b'.1 = m • b.1) := by
  have hs : ∀ y : ConeModSign, y ≠ ConeModSign.mk vertex → ∃ p, rho p = y := by
    intro y hy
    induction y using Quotient.inductionOn with
    | h M =>
      have hM : M.1 ≠ 0 := fun h => hy ((vert_iff M).2 h)
      obtain ⟨a, b, h⟩ := factor M hM
      exact ⟨Tot.mk a b (1 ^ 2), by rw [rho_mk, ← h]; rfl⟩
  have hz : ∀ (a b : Vec) (c : ℂ), rho (Tot.mk a b c) = ConeModSign.mk vertex ↔ c = 0 := by
    intro a b c
    obtain ⟨s, rfl⟩ := exsq c
    rw [rho_mk, vert_iff, r1_zero]
    simp
  refine ⟨rho, rho_mk, ?_, ?_, ?_, hz, ?_⟩
  · intro a b c M h i j k l
    obtain ⟨s, rfl⟩ := exsq c
    rw [rho_mk] at h
    rcases Quotient.exact h with h | h <;> rw [h]
    · change s * a.1 i * b.1 j * (s * a.1 k * b.1 l) = _
      ring
    · change -(s * a.1 i * b.1 j) * -(s * a.1 k * b.1 l) = _
      ring
  · intro y
    by_cases hy : y = ConeModSign.mk vertex
    · have h1 : (fun _ => 1 : Fin 2 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
      exact ⟨Tot.mk ⟨_, h1⟩ ⟨_, h1⟩ 0, by rw [hy, hz]⟩
    · exact hs y hy
  · intro y hy
    obtain ⟨p, hp⟩ := hs y hy
    refine ⟨p, hp, fun q hq => ?_⟩
    have hq : rho q = y := hq
    subst hp
    obtain ⟨a, b, s, rfl⟩ := tot_ind p
    obtain ⟨a', b', t, rfl⟩ := tot_ind q
    have hs0 : s ≠ 0 := fun h => hy ((hz _ _ _).2 (by simp [h]))
    rw [rho_mk, rho_mk] at hq
    rcases Quotient.exact hq with h | h
    · have ht0 : t ≠ 0 := by
        rintro rfl
        have := (r1_zero a b s).1 (h.trans ((r1_zero a' b' 0).2 rfl))
        exact hs0 this
      exact inj ht0 fun i j => congrFun (congrFun h i) j
    · have ht0 : t ≠ 0 := by
        rintro rfl
        have := (r1_zero a b s).1 (by rw [h, (r1_zero a' b' 0).2 rfl, neg_zero])
        exact hs0 this
      have := inj (a := a') (b := b') (a' := a) (b' := b) (t := s) (neg_ne_zero.2 ht0)
        fun i j => by
          have : s * a.1 i * b.1 j = -(t * a'.1 i * b'.1 j) := congrFun (congrFun h i) j
          rw [this]; ring
      rwa [neg_sq] at this
  · intro a b a' b'
    constructor
    · intro h
      obtain ⟨l, m, hl, hm, h1, h2, _⟩ := Quotient.exact h
      exact ⟨⟨l, hl, h1⟩, m, hm, h2⟩
    · rintro ⟨⟨l, hl, h1⟩, m, hm, h2⟩
      exact Quotient.sound ⟨l, m, hl, hm, h1, h2, by simp⟩

end OMA.P_mo_264017_c2

theorem OMA.solution : type_of% @OMA.S_mo_264017_c2.main := @OMA.P_mo_264017_c2.result

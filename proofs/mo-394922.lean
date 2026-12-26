import OMAStatements.S_mo_394922
import Mathlib

namespace OMA_H_O
open OMA.S_mo_394922 Finset

section geo
variable {D : Type} [Fintype D]

lemma form_comm (x y : Space D) : form x y = form y x := by
  simp only [form, mul_comm]

lemma form_smul (a : ℝ) (x y : Space D) : form (a • x) y = a * form x y := by
  simp only [form, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_sub, mul_sum,
    mul_assoc]

lemma form_smul_r (a : ℝ) (x y : Space D) : form x (a • y) = a * form x y := by
  rw [form_comm, form_smul, form_comm]

lemma form_add (x y z : Space D) : form (x + y) z = form x z + form y z := by
  simp only [form, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib]
  ring

lemma form_sub (x y z : Space D) : form (x - y) z = form x z - form y z := by
  simp only [form, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_mul, sum_sub_distrib]
  ring

lemma form_sub_r (x y z : Space D) : form z (x - y) = form z x - form z y := by
  rw [form_comm, form_sub, form_comm x, form_comm y]

lemma key (x y : Space D) (hx : Upper x) (hy : Upper y) :
    ∑ i, (y.1 * x.2 i - x.1 * y.2 i) ^ 2 = 2 * (x.1 * y.1) * form x y - x.1 ^ 2 - y.1 ^ 2 := by
  have h1 := hx.1
  have h2 := hy.1
  simp only [form] at h1 h2 ⊢
  have : ∑ i, (y.1 * x.2 i - x.1 * y.2 i) ^ 2 = y.1 ^ 2 * ∑ i, x.2 i * x.2 i
      + x.1 ^ 2 * ∑ i, y.2 i * y.2 i - 2 * (x.1 * y.1) * ∑ i, x.2 i * y.2 i := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [this]
  linear_combination (-y.1 ^ 2) * h1 - x.1 ^ 2 * h2

lemma form_ge {x y : Space D} (hx : Upper x) (hy : Upper y) : 1 ≤ form x y := by
  have h := key x y hx hy
  have h0 : 0 ≤ ∑ i, (y.1 * x.2 i - x.1 * y.2 i) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hp : 0 < x.1 * y.1 := mul_pos hx.2 hy.2
  by_contra hc
  push Not at hc
  nlinarith [sq_nonneg (x.1 - y.1), mul_pos hp (sub_pos.mpr hc)]

lemma form_one {x y : Space D} (hx : Upper x) (hy : Upper y) (h1 : form x y = 1) : x = y := by
  have h := key x y hx hy
  have h0 : 0 ≤ ∑ i, (y.1 * x.2 i - x.1 * y.2 i) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  rw [h1] at h
  have h3 : (x.1 - y.1) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  have h4 : x.1 = y.1 := by
    have := pow_eq_zero_iff (two_ne_zero) |>.mp h3
    linarith
  have h5 : ∑ i, (y.1 * x.2 i - x.1 * y.2 i) ^ 2 = 0 := by rw [h, h4]; ring
  rw [sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _] at h5
  refine Prod.ext h4 (funext fun i => ?_)
  have h6 := pow_eq_zero_iff (two_ne_zero) |>.mp (h5 i (mem_univ i))
  rw [h4, ← mul_sub] at h6
  rcases mul_eq_zero.mp h6 with h7 | h7
  · exact absurd h7 hy.2.ne'
  · linarith

lemma upper_of {w y : Space D} (hy : Upper y) (hw : form w w = 1) (h : 0 < form w y) :
    Upper w := by
  refine ⟨hw, ?_⟩
  by_contra hc
  have hne : w.1 ≠ 0 := by
    intro h0
    have h1 : 0 ≤ ∑ i, w.2 i * w.2 i := sum_nonneg fun i _ => mul_self_nonneg _
    simp only [form, h0] at hw
    linarith
  have hlt : w.1 < 0 := lt_of_le_of_ne (not_lt.mp hc) hne
  have hu : Upper ((-1 : ℝ) • w) := by
    refine ⟨by rw [form_smul, form_smul_r, hw]; norm_num, ?_⟩
    simp only [Prod.smul_fst, smul_eq_mul]
    linarith
  have := form_ge hu hy
  rw [form_smul] at this
  linarith

noncomputable def reflL (u : Space D) : Space D →ₗ[ℝ] Space D where
  toFun z := z - (2 * form z u / form u u) • u
  map_add' x y := by
    rw [form_add]
    module
  map_smul' a x := by
    rw [form_smul, RingHom.id_apply]
    module

lemma reflL_apply (u z : Space D) : reflL u z = z - (2 * form z u / form u u) • u := rfl

lemma refl_form {u : Space D} (hu : form u u ≠ 0) (x y : Space D) :
    form (reflL u x) (reflL u y) = form x y := by
  simp only [reflL_apply, form_sub, form_sub_r, form_smul, form_smul_r, form_comm u y]
  field_simp
  ring

lemma refl_inv {u : Space D} (hu : form u u ≠ 0) : Function.Involutive (reflL u) := by
  intro x
  have : form (reflL u x) u = - form x u := by
    rw [reflL_apply, form_sub, form_smul]
    field_simp
    ring
  rw [reflL_apply, this, reflL_apply]
  module

/-- a motion swapping x and y, fixing everything equidistant. -/
lemma swap {x y : Space D} (hx : Upper x) (hy : Upper y) :
    ∃ T : Space D ≃ₗ[ℝ] Space D, Motion T ∧ T x = y ∧
      ∀ z, form x z = form y z → T z = z := by
  by_cases hxy : x = y
  · subst hxy
    exact ⟨LinearEquiv.refl ℝ _, ⟨fun _ _ => rfl, fun _ => Iff.rfl⟩, rfl, fun _ _ => rfl⟩
  have hne : 1 - form x y ≠ 0 := fun h => hxy (form_one hx hy (by linarith))
  have huu : form (x - y) (x - y) = 2 * (1 - form x y) := by
    rw [form_sub, form_sub_r, form_sub_r, hx.1, hy.1, form_comm y x]; ring
  have hu : form (x - y) (x - y) ≠ 0 := by rw [huu]; exact mul_ne_zero two_ne_zero hne
  have hRx : reflL (x - y) x = y := by
    rw [reflL_apply, huu, form_sub_r, hx.1, div_self (mul_ne_zero two_ne_zero hne)]
    module
  have hup : ∀ z, Upper z → Upper (reflL (x - y) z) := by
    intro z hz
    refine upper_of hy (by rw [refl_form hu]; exact hz.1) ?_
    nth_rewrite 2 [← hRx]
    rw [refl_form hu]
    linarith [form_ge hz hx]
  refine ⟨LinearEquiv.ofInvolutive (reflL (x - y)) (refl_inv hu),
    ⟨fun a b => refl_form hu a b, fun a => ⟨fun h => ?_, fun h => hup a h⟩⟩, hRx, ?_⟩
  · have := hup _ h
    simpa only [LinearEquiv.coe_ofInvolutive, refl_inv hu a] using this
  · intro z hz
    change reflL (x - y) z = z
    rw [reflL_apply, form_sub_r, form_comm z x, form_comm z y, hz]
    simp

lemma motion_mul {S T : Space D ≃ₗ[ℝ] Space D} (hS : Motion S) (hT : Motion T) :
    Motion (S * T) :=
  ⟨fun x y => (hS.1 _ _).trans (hT.1 _ _), fun x => (hS.2 _).trans (hT.2 _)⟩

noncomputable def HH (D : Type) [Fintype D] : Subgroup (Space D ≃ₗ[ℝ] Space D) where
  carrier := {T | Motion T}
  mul_mem' := motion_mul
  one_mem' := ⟨fun _ _ => rfl, fun _ => Iff.rfl⟩
  inv_mem' := by
    intro T hT
    have h : ∀ x, T (T⁻¹ x) = x := fun x => T.apply_symm_apply x
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · rw [← hT.1, h, h]
    · rw [← hT.2, h]

lemma witt {I : Type} [Fintype I] (p q : I → Space D) (hp : ∀ i, Upper (p i))
    (hq : ∀ i, Upper (q i)) (h : ∀ i j, form (p i) (p j) = form (q i) (q j)) :
    ∃ T : Space D ≃ₗ[ℝ] Space D, Motion T ∧ ∀ i, T (p i) = q i := by
  classical
  suffices H : ∀ s : Finset I, ∃ T : Space D ≃ₗ[ℝ] Space D, Motion T ∧ ∀ i ∈ s, T (p i) = q i by
    obtain ⟨T, h1, h2⟩ := H univ
    exact ⟨T, h1, fun i => h2 i (mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, (HH D).one_mem, by simp⟩
  | insert j s hj ih =>
    obtain ⟨T, h1, h2⟩ := ih
    obtain ⟨S, h3, h4, h5⟩ := swap ((h1.2 (p j)).mpr (hp j)) (hq j)
    refine ⟨S * T, motion_mul h3 h1, fun i hi => ?_⟩
    change S (T (p i)) = q i
    rcases mem_insert.mp hi with rfl | hi
    · exact h4
    · rw [h2 i hi]
      apply h5
      rw [← h, ← h2 i hi, h1.1]

lemma inv_upper {x y : Space D} (hx : Upper x) (hy : Upper y) :
    invariant x y = form x y ^ 2 := by
  rw [invariant, hx.1, hy.1]; simp

lemma lik_iff {I : Type} [Fintype I] (p q : I → Space D) (hp : ∀ i, Upper (p i))
    (hq : ∀ i, Upper (q i)) (b : ℝ) (hb : 0 < b) :
    (∀ l, likelihood b p l = likelihood b q l) ↔
      ∃ T : Space D ≃ₗ[ℝ] Space D, Motion T ∧ ∀ i, T (p i) = q i := by
  constructor
  · intro h
    apply witt p q hp hq
    intro i j
    by_cases hij : i = j
    · subst hij; rw [(hp i).1, (hq i).1]
    have h1 := h [(⟨(i, j), hij⟩, true)]
    simp only [likelihood, if_true, mul_one, chance, inv_upper (hp i) (hp j),
      inv_upper (hq i) (hq j)] at h1
    have a1 := form_ge (hp i) (hp j)
    have a2 := form_ge (hq i) (hq j)
    rw [div_eq_div_iff (by positivity) (by positivity)] at h1
    have h2 := mul_left_cancel₀ hb.ne' h1
    have h3 : form (p i) (p j) ^ 2 = form (q i) (q j) ^ 2 := by linarith
    exact (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).mp h3
  · rintro ⟨T, hT, h⟩ l
    induction l with
    | nil => rfl
    | cons t l ih =>
      obtain ⟨e, bit⟩ := t
      simp only [likelihood, ih, chance, invariant, ← h, hT.1]

lemma part_proj (x : Space D) (hx : 0 < form x x) :
    ∃! y : Space D, Upper y ∧ ∃ a : ℝ, a ≠ 0 ∧ y = a • x := by
  have hs : 0 < Real.sqrt (form x x) := Real.sqrt_pos.mpr hx
  have hs2 := Real.mul_self_sqrt hx.le
  set s := Real.sqrt (form x x) with hsdef
  have hn : ∀ a : ℝ, a * a * (s * s) = 1 → form (a • x) (a • x) = 1 := by
    intro a ha
    rw [form_smul, form_smul_r, ← hs2, ← ha]; ring
  have hex : ∃ y : Space D, Upper y ∧ ∃ a : ℝ, a ≠ 0 ∧ y = a • x := by
    have hx1 : x.1 ≠ 0 := by
      intro h0
      have h1 : 0 ≤ ∑ i, x.2 i * x.2 i := sum_nonneg fun i _ => mul_self_nonneg _
      simp only [form, h0] at hx
      linarith
    rcases lt_or_gt_of_ne hx1 with h | h
    · refine ⟨(-s⁻¹) • x, ⟨hn _ (by field_simp), ?_⟩, -s⁻¹, by simp [hs.ne'], rfl⟩
      simp only [Prod.smul_fst, smul_eq_mul]
      have := inv_pos.mpr hs
      nlinarith
    · refine ⟨s⁻¹ • x, ⟨hn _ (by field_simp), ?_⟩, s⁻¹, by simp [hs.ne'], rfl⟩
      simp only [Prod.smul_fst, smul_eq_mul]
      positivity
  obtain ⟨y, hy, a, ha, rfl⟩ := hex
  refine ⟨a • x, ⟨hy, a, ha, rfl⟩, ?_⟩
  rintro z ⟨hz, c, hc, rfl⟩
  have h1 := hy.1
  have h2 := hz.1
  rw [form_smul, form_smul_r] at h1 h2
  have h3 := form_ge hz hy
  apply form_one hz hy
  rw [form_smul, form_smul_r] at h3 ⊢
  have h4 : (c * (a * form x x)) ^ 2 = 1 := by
    linear_combination (a * (a * form x x)) * h2 + h1
  nlinarith

end geo

section graph
variable {I : Type} [Fintype I]
open Classical in
noncomputable def sg (G : SimpleGraph I) (a b : I) : ℝ := if G.Adj a b then 1 else -1

lemma sg_symm (G : SimpleGraph I) (a b : I) : sg G a b = sg G b a := by
  unfold sg
  by_cases h : G.Adj a b
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg fun h' => h h'.symm]

lemma sg_sq (G : SimpleGraph I) (a b : I) : sg G a b * sg G a b = 1 := by
  unfold sg; split_ifs <;> norm_num

lemma sg_self (G : SimpleGraph I) (a : I) : sg G a a = -1 := by
  simp [sg]

open Classical in
noncomputable def dl (a i : I) : ℝ := if a = i then 1 else 0

noncomputable def pt (G : SimpleGraph I) (i : I) : Space (I × I × Bool) :=
  (Real.sqrt (2 * (Fintype.card I : ℝ)), fun t =>
    if t.2.2 then dl t.1 i * dl t.2.1 i else dl t.1 i + sg G t.1 t.2.1 * dl t.2.1 i)

lemma sum_dl (f : I → ℝ) (i : I) : ∑ a, dl a i * f a = f i := by
  classical
  simp [dl]

lemma dl_self (i : I) : dl i i = 1 := by simp [dl]

lemma dl_ne {i j : I} (h : i ≠ j) : dl i j = 0 := by simp [dl, h]

lemma dl_sum (i : I) : ∑ a, dl a i = 1 := by simpa using sum_dl (fun _ => 1) i

lemma pt_form (G : SimpleGraph I) (i j : I) : form (pt G i) (pt G j) =
    2 * (Fintype.card I : ℝ) - (2 * sg G i j + dl i j * (2 * Fintype.card I) + dl i j) := by
  have h0 : ∑ t : I × I × Bool, (pt G i).2 t * (pt G j).2 t =
      2 * sg G i j + dl i j * (2 * Fintype.card I) + dl i j := by
    have e1 : ∀ a b : I, (dl a i * dl b i) * (dl a j * dl b j) +
        (dl a i + sg G a b * dl b i) * (dl a j + sg G a b * dl b j) =
        dl a i * (dl b i * (dl a j * dl b j)) + dl a i * dl a j + dl b i * dl b j
        + dl a i * (dl b j * sg G a b) + dl b i * (dl a j * sg G a b) := by
      intro a b
      linear_combination (dl b i * dl b j) * sg_sq G a b
    have c1 : ∑ a : I, ∑ b : I, dl b i * (dl a j * sg G a b) = sg G i j := by
      rw [sum_comm]
      simp only [← mul_sum, sum_dl]
      exact sg_symm G j i
    have c2 : dl i j * dl i j = dl i j := by
      unfold dl; split_ifs <;> norm_num
    simp only [pt, Fintype.sum_prod_type, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false,
      e1]
    simp only [sum_add_distrib, c1]
    simp only [← mul_sum, sum_dl, sum_const, card_univ, nsmul_eq_mul, c2]
    ring
  rw [form, h0]
  simp only [pt]
  rw [Real.mul_self_sqrt (by positivity)]

lemma card_ge (i : I) : (1 : ℝ) ≤ Fintype.card I := by
  exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩

lemma pt_upper (G : SimpleGraph I) (i : I) : Upper (pt G i) := by
  have := card_ge i
  refine ⟨by rw [pt_form, sg_self, dl_self]; ring, Real.sqrt_pos.mpr (by linarith)⟩

lemma pt_inj (G : SimpleGraph I) : Function.Injective (pt G) := by
  intro i j h
  by_contra hne
  have := congrFun (congrArg Prod.snd h) (i, i, true)
  simp [pt, dl_self, dl_ne hne] at this

lemma cut_pos : 0 < cutoff I := by unfold cutoff; positivity

lemma pt_adj (G : SimpleGraph I) {i j : I} (h : i ≠ j) :
    G.Adj i j ↔ 1/2 < chance (cutoff I) (pt G i) (pt G j) := by
  have h1 := form_ge (pt_upper G i) (pt_upper G j)
  have hc := cut_pos (I := I)
  rw [chance, inv_upper (pt_upper G i) (pt_upper G j), lt_div_iff₀ (by positivity)]
  have e : 1 / 2 * (cutoff I + form (pt G i) (pt G j) ^ 2) < cutoff I ↔
      form (pt G i) (pt G j) ^ 2 < cutoff I := by constructor <;> intro <;> linarith
  rw [e, cutoff, pow_lt_pow_iff_left₀ (by linarith) (by positivity) two_ne_zero, pt_form,
    dl_ne h, sg]
  split_ifs with ha
  · simp only [ha, true_iff]; linarith
  · simp only [ha, false_iff]; linarith

lemma aut_iff (G : SimpleGraph I) (σ : Equiv.Perm I) :
    (∀ i j, G.Adj (σ i) (σ j) ↔ G.Adj i j) ↔
      ∃ T : Space (I × I × Bool) ≃ₗ[ℝ] Space (I × I × Bool),
        Motion T ∧ ∀ i, T (pt G i) = pt G (σ i) := by
  constructor
  · intro h
    refine witt (pt G) (fun i => pt G (σ i)) (pt_upper G) (fun i => pt_upper G _) fun i j => ?_
    have e1 : sg G (σ i) (σ j) = sg G i j := by
      unfold sg
      by_cases ha : G.Adj i j
      · rw [if_pos ha, if_pos ((h i j).mpr ha)]
      · rw [if_neg ha, if_neg fun h' => ha ((h i j).mp h')]
    have e2 : dl (σ i) (σ j) = dl i j := by
      by_cases ha : i = j
      · rw [ha, dl_self, dl_self]
      · rw [dl_ne ha, dl_ne fun h' => ha (σ.injective h')]
    rw [pt_form, pt_form, e1, e2]
  · rintro ⟨T, hT, h⟩ i j
    by_cases hij : i = j
    · subst hij; simp
    rw [pt_adj G hij, pt_adj G (fun h => hij (σ.injective h))]
    simp only [chance, invariant, ← h, hT.1]

end graph

theorem fin : type_of% @OMA.S_mo_394922.main := by
  refine ⟨fun D _ => ⟨part_proj, ?_, ?_, HH D, fun T => Iff.rfl, ?_, ?_, ?_⟩, fun I _ G =>
    ⟨pt G, pt_inj G, pt_upper G, cut_pos, fun i j h => pt_adj G h, fun σ => ⟨aut_iff G σ, ?_⟩⟩⟩
  · intro x y hx hy a b ha hb
    simp only [invariant, form_smul, form_smul_r]
    field_simp
  · intro x y hx hy
    refine ⟨fun b hb => ?_, fun b => ?_⟩
    · have h1 := form_ge hx hy
      rw [chance, inv_upper hx hy]
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one (by positivity)]
      have : 0 < form x y ^ 2 := by positivity
      linarith
    · simp only [chance, invariant, form_comm y x, mul_comm]
  · intro x y hx hy
    obtain ⟨T, h1, h2, _⟩ := swap hx hy
    exact ⟨T, h1, h2⟩
  · intro T hT x y
    simp only [invariant, hT.1]
  · intro I _ p q hp hq b hb
    exact lik_iff p q hp hq b hb
  · rw [aut_iff, lik_iff (pt G) (fun i => pt G (σ i)) (pt_upper G) (fun i => pt_upper G _) _ cut_pos]

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_394922.main := OMA_H_O.fin

import OMAStatements.S_mo_506497_c2
import Mathlib

namespace OMA.P_mo_506497_c2

open OMA.S_mo_506497_c2
open Matrix

def fam (F : Type) [Field F] (m : ℕ) (t : F) : Submodule F (Fin (m + 4) → Fin 2 → F) where
  carrier := {x | x 2 0 = t * x 0 0 + (t - 1) * x 1 0 ∧ x 3 0 = x 0 0 + x 1 0 ∧ x 2 1 = - x 0 1 + x 1 1 ∧
    x 3 1 = (t - 1) * x 0 1 - t * x 1 1 ∧ ∀ i : Fin m, x i.succ.succ.succ.succ 1 = 0}
  add_mem' := by
    rintro x y ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩
    simp only [Set.mem_ofPred_eq, Pi.add_apply]
    refine ⟨by rw [a, a']; ring, by rw [b, b']; ring, by rw [c, c']; ring, by rw [d, d']; ring, fun i => by rw [e, e']; simp⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro r x ⟨a, b, c, d, e⟩
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
    refine ⟨by rw [a]; ring, by rw [b]; ring, by rw [c]; ring, by rw [d]; ring, fun i => by rw [e]; simp⟩

lemma mem_fam {F : Type} [Field F] {m : ℕ} {t : F} {x : Fin (m + 4) → Fin 2 → F} : x ∈ fam F m t ↔
    x 2 0 = t * x 0 0 + (t - 1) * x 1 0 ∧ x 3 0 = x 0 0 + x 1 0 ∧ x 2 1 = - x 0 1 + x 1 1 ∧
    x 3 1 = (t - 1) * x 0 1 - t * x 1 1 ∧ ∀ i : Fin m, x i.succ.succ.succ.succ 1 = 0 := Iff.rfl

lemma form4 {F : Type} [Field F] {m : ℕ} (x y : Fin (m + 4) → Fin 2 → F) : form x y =
    (x 0 0 * y 0 1 - x 0 1 * y 0 0) + ((x 1 0 * y 1 1 - x 1 1 * y 1 0) + ((x 2 0 * y 2 1 - x 2 1 * y 2 0) +
      ((x 3 0 * y 3 1 - x 3 1 * y 3 0) +
      ∑ i : Fin m, (x i.succ.succ.succ.succ 0 * y i.succ.succ.succ.succ 1 - x i.succ.succ.succ.succ 1 * y i.succ.succ.succ.succ 0)))) := by
  unfold form
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  rfl

/-- test vectors -/
def tv {F : Type} [Field F] (m : ℕ) (t p q r s : F) (z : Fin m → F) : Fin (m + 4) → Fin 2 → F :=
  Fin.cons ![p, q] (Fin.cons ![r, s] (Fin.cons ![t * p + (t - 1) * r, -q + s] (Fin.cons ![p + r, (t - 1) * q - t * s]
    (fun i => ![z i, 0]))))

lemma tv_mem {F : Type} [Field F] (m : ℕ) (t p q r s : F) (z : Fin m → F) : tv m t p q r s z ∈ fam F m t :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

lemma famL (F : Type) [Field F] (m : ℕ) (t : F) : IsLagrangian (fam F m t) := by
  intro x
  constructor
  · rintro ⟨a, b, c, d, e⟩ y ⟨a', b', c', d', e'⟩
    rw [form4, Finset.sum_eq_zero fun i _ => by rw [e, e']; ring, a, b, c, d, a', b', c', d']
    ring
  · intro h
    have k : ∀ p q r s : F, ∀ z : Fin m → F, (x 0 0 * q - x 0 1 * p) + ((x 1 0 * s - x 1 1 * r) +
        ((x 2 0 * (-q + s) - x 2 1 * (t * p + (t - 1) * r)) + ((x 3 0 * ((t - 1) * q - t * s) - x 3 1 * (p + r)) +
      ∑ i : Fin m, (x i.succ.succ.succ.succ 0 * 0 - x i.succ.succ.succ.succ 1 * z i)))) = 0 := by
      intro p q r s z
      have := h _ (tv_mem m t p q r s z)
      rw [form4] at this
      exact this
    have k1 := k 1 0 0 0 0
    have k2 := k 0 1 0 0 0
    have k3 := k 0 0 1 0 0
    have k4 := k 0 0 0 1 0
    simp at k1 k2 k3 k4
    refine ⟨?_, ?_, ?_, ?_, fun i => ?_⟩
    · linear_combination (-t) * k2 - (t - 1) * k4
    · linear_combination (-1) * k2 - k4
    · linear_combination k3 - k1
    · linear_combination (t - 1) * k1 - t * k3
    · have := k 0 0 0 0 (Pi.single i 1)
      simpa [Pi.single_apply] using this

lemma famG (F : Type) [Field F] (t : F) : General (fam F 0 t) := by
  rintro i x ⟨a, b, c, d, -⟩ h
  have e : ∀ j, j ≠ i → ∀ k, x j k = 0 := fun j hj k => by rw [h j hj]; rfl
  have key : x 0 0 = 0 ∧ x 0 1 = 0 ∧ x 1 0 = 0 ∧ x 1 1 = 0 := by
    by_cases h0 : i = 0
    · subst h0
      have e1 := e 1 (by decide); have e2 := e 2 (by decide); have e3 := e 3 (by decide)
      rw [e1, e3] at b; rw [e1, e2] at c
      exact ⟨by linear_combination -b, by linear_combination c, e1 0, e1 1⟩
    · have e0 := e 0 (Ne.symm h0)
      by_cases h1 : i = 1
      · subst h1
        have e2 := e 2 (by decide); have e3 := e 3 (by decide)
        rw [e0, e3] at b; rw [e0, e2] at c
        exact ⟨e0 0, e0 1, by linear_combination -b, by linear_combination -c⟩
      · have e1 := e 1 (Ne.symm h1)
        exact ⟨e0 0, e0 1, e1 0, e1 1⟩
  obtain ⟨h1, h2, h3, h4⟩ := key
  rw [h1, h3] at a b
  rw [h2, h4] at c d
  funext j k
  fin_cases j <;> fin_cases k
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · simpa using a
  · simpa using c
  · simpa using b
  · simpa using d

lemma famO (F : Type) [Field F] (m : ℕ) (s t : F) (h : SameOrbit (fam F m s) (fam F m t)) : s = t := by
  obtain ⟨g, hd, hg⟩ := h
  have hd2 := hd 0 2
  have hne : (g 0).1.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 (g 0).isUnit).ne_zero
  have u := (hg _).1 (tv_mem m s 1 0 0 0 0)
  have v := (hg _).1 (tv_mem m s 0 1 0 0 0)
  obtain ⟨u1, -, u2, -⟩ := u
  obtain ⟨v1, -, v2, -⟩ := v
  have t0 : ∀ p q : F, tv m s p q 0 0 0 0 = ![p, q] := fun _ _ => rfl
  have t1 : ∀ p q : F, tv m s p q 0 0 0 1 = ![0, 0] := fun _ _ => rfl
  have t2 : ∀ p q : F, tv m s p q 0 0 0 2 = ![s * p + (s - 1) * 0, -q + 0] := fun _ _ => rfl
  simp only [t0, t1, t2] at u1 u2 v1 v2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at u1 u2 v1 v2
  rw [Matrix.det_fin_two] at hne hd2
  rw [Matrix.det_fin_two] at hd2
  apply mul_right_cancel₀ hne
  generalize (g 0).1 = A at *
  generalize (g 2).1 = B at *
  linear_combination s * hd2 + B 1 1 * u1 + t * A 0 0 * v2 - B 0 1 * u2 - A 1 0 * v1

/-- the plane form -/
def w {F : Type} [Field F] (a b : Fin 2 → F) : F := a 0 * b 1 - a 1 * b 0

lemma form3 {F : Type} [Field F] (x y : Fin 3 → Fin 2 → F) : form x y = w (x 0) (y 0) + w (x 1) (y 1) + w (x 2) (y 2) := by
  simp only [form, Fin.sum_univ_three, w]

lemma par {F : Type} [Field F] {a b : Fin 2 → F} (h : w a b = 0) (ha : a ≠ 0) : ∃ r : F, b = r • a := by
  unfold w at h
  by_cases h0 : a 0 = 0
  · have h1 : a 1 ≠ 0 := fun h1 => ha (by ext i; fin_cases i <;> simp [h0, h1])
    refine ⟨b 1 / a 1, ?_⟩
    have : b 0 = 0 := by
      rw [h0] at h
      have : a 1 * b 0 = 0 := by linear_combination -h
      exact (mul_eq_zero.1 this).resolve_left h1
    ext i; fin_cases i
    · simp [h0, this]
    · simp; field_simp
  · refine ⟨b 0 / a 0, ?_⟩
    ext i; fin_cases i
    · simp; field_simp
    · simp; field_simp; linear_combination h

/-- the form as a bilinear form -/
def B (F : Type) [Field F] : LinearMap.BilinForm F (Fin 3 → Fin 2 → F) :=
  LinearMap.mk₂ F (fun x y => form x y)
    (fun x y z => by simp only [form, ← Finset.sum_add_distrib, Pi.add_apply]; exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun c x y => by simp only [form, smul_eq_mul, Finset.mul_sum, Pi.smul_apply]; exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun x y z => by simp only [form, ← Finset.sum_add_distrib, Pi.add_apply]; exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun c x y => by simp only [form, smul_eq_mul, Finset.mul_sum, Pi.smul_apply]; exact Finset.sum_congr rfl fun _ _ => by ring)

lemma form_symm {F : Type} [Field F] {n : ℕ} (x y : Fin n → Fin 2 → F) : form x y = - form y x := by
  unfold form; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

lemma dim {F : Type} [Field F] (L : Submodule F (Fin 3 → Fin 2 → F)) (hL : IsLagrangian L) : Module.finrank F L = 3 := by
  have hr : (B F).IsRefl := fun x y h => by
    show form y x = 0
    have h' : form x y = 0 := h
    rw [form_symm, h', neg_zero]
  have hk : ∀ x, (∀ y, form x y = 0) → x = (0 : Fin 3 → Fin 2 → F) := by
    intro x h
    funext i k
    fin_cases k
    · have := h (Pi.single i ![0, 1])
      unfold form at this
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)] at this
      simpa using this
    · have := h (Pi.single i ![1, 0])
      unfold form at this
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)] at this
      simpa using this
  have hn : (B F).Nondegenerate := by
    constructor
    · intro x h; exact hk x h
    · intro x h; exact hk x fun y => by rw [form_symm, show form y x = 0 from h y, neg_zero]
  have h := LinearMap.BilinForm.finrank_orthogonal hn L
  have he : (B F).orthogonal L = L := by
    ext x
    rw [LinearMap.BilinForm.mem_orthogonal_iff, hL x]
    refine forall₂_congr fun y _ => ?_
    show form y x = 0 ↔ _
    rw [form_symm, neg_eq_zero]
  rw [he] at h
  have h6 : Module.finrank F (Fin 3 → Fin 2 → F) = 6 := by rw [Module.finrank_pi_fintype]; simp
  have := Submodule.finrank_le L
  omega

lemma ker {F : Type} [Field F] (L : Submodule F (Fin 3 → Fin 2 → F)) (hL : IsLagrangian L) (i : Fin 3) : ∃ x ∈ L, x ≠ 0 ∧ x i = 0 := by
  let f : L →ₗ[F] (Fin 2 → F) := (LinearMap.proj i).comp L.subtype
  have h := LinearMap.ker_ne_bot_of_finrank_lt (f := f) (by have h3 := dim L hL; have h2 : Module.finrank F (Fin 2 → F) = 2 := by simp
                                                            omega)
  obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨x.1, x.2, fun h => h0 (Subtype.ext h), hx⟩

def L0 (F : Type) [Field F] : Submodule F (Fin 3 → Fin 2 → F) where
  carrier := {x | x 0 0 + x 1 0 + x 2 0 = 0 ∧ x 0 1 = x 2 1 ∧ x 1 1 = x 2 1}
  add_mem' := by
    rintro x y ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [Set.mem_ofPred_eq, Pi.add_apply]
    exact ⟨by linear_combination a + a', by rw [b, b'], by rw [c, c']⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro r x ⟨a, b, c⟩
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
    exact ⟨by linear_combination r * a, by rw [b], by rw [c]⟩

lemma L0L (F : Type) [Field F] : IsLagrangian (L0 F) := by
  intro x
  constructor
  · rintro ⟨a, b, c⟩ y ⟨a', b', c'⟩
    rw [form3]; unfold w; rw [b, c, b', c']
    linear_combination y 2 1 * a - x 2 1 * a'
  · intro h
    have h1 := h ![![1, 0], ![0, 0], ![-1, 0]] ⟨by simp, by simp, by simp⟩
    have h2 := h ![![0, 0], ![1, 0], ![-1, 0]] ⟨by simp, by simp, by simp⟩
    have h3 := h ![![0, 1], ![0, 1], ![0, 1]] ⟨by simp, by simp, by simp⟩
    rw [form3] at h1 h2 h3
    simp [w] at h1 h2 h3
    exact ⟨h3, by linear_combination -h1, by linear_combination -h2⟩

lemma L0G (F : Type) [Field F] : General (L0 F) := by
  rintro i x ⟨a, b, c⟩ h
  have e : ∀ j, j ≠ i → ∀ k, x j k = 0 := fun j hj k => by rw [h j hj]; rfl
  funext j k
  fin_cases i
  · have e1 := e 1 (by decide); have e2 := e 2 (by decide)
    rw [e1, e2] at a; rw [e2] at b
    fin_cases j <;> fin_cases k <;> first | exact e1 _ | exact e2 _ | simpa using a | simpa using b
  · have e1 := e 0 (by decide); have e2 := e 2 (by decide)
    rw [e1, e2] at a; rw [e2] at c
    fin_cases j <;> fin_cases k <;> first | exact e1 _ | exact e2 _ | simpa using a | simpa using c
  · have e1 := e 0 (by decide); have e2 := e 1 (by decide)
    rw [e1, e2] at a; rw [e1] at b
    fin_cases j <;> fin_cases k <;> first | exact e1 _ | exact e2 _ | simpa using a | simpa using b.symm

lemma three (F : Type) [Field F] : ∃ L₀ : Submodule F (Fin 3 → Fin 2 → F), IsLagrangian L₀ ∧ General L₀ ∧
        ∀ L : Submodule F (Fin 3 → Fin 2 → F), IsLagrangian L → General L → SameOrbit L₀ L := by
  refine ⟨L0 F, L0L F, L0G F, fun L hL hG => ?_⟩
  obtain ⟨p, hp, hp0, hp1⟩ := ker L hL 1
  obtain ⟨q, hq, hq0, hq1⟩ := ker L hL 0
  have hp2 : p 2 ≠ 0 := fun h => hp0 (hG 0 p hp fun j hj => by fin_cases j; exacts [absurd rfl hj, hp1, h])
  have hp3 : p 0 ≠ 0 := fun h => hp0 (hG 2 p hp fun j hj => by fin_cases j; exacts [h, hp1, absurd rfl hj])
  have hq2 : q 2 ≠ 0 := fun h => hq0 (hG 1 q hq fun j hj => by fin_cases j; exacts [hq1, absurd rfl hj, h])
  have hpq := (hL p).1 hp q hq
  rw [form3, hp1, hq1] at hpq
  have hpq' : w (p 2) (q 2) = 0 := by simpa [w] using hpq
  obtain ⟨r, hr⟩ := par hpq' hp2
  have hr0 : r ≠ 0 := by rintro rfl; exact hq2 (by simpa using hr)
  obtain ⟨f, hf, hf1⟩ : ∃ f ∈ L, w (p 2) (f 2) = -1 := by
    by_contra hcon
    have hz : ∀ f ∈ L, w (p 2) (f 2) = 0 := by
      intro f hf
      by_contra hne
      refine hcon ⟨(-(w (p 2) (f 2))⁻¹) • f, L.smul_mem _ hf, ?_⟩
      have : w (p 2) ((-(w (p 2) (f 2))⁻¹) • f 2) = -(w (p 2) (f 2))⁻¹ * w (p 2) (f 2) := by simp [w]; ring
      rw [Pi.smul_apply, this]; field_simp
    have : (Pi.single 2 (p 2) : Fin 3 → Fin 2 → F) ∈ L := by
      rw [hL]; intro y hy
      rw [form3]
      simpa [w] using hz y hy
    have h0 := hG 2 _ this fun j hj => by simp [Pi.single_eq_of_ne hj]
    exact hp2 (by simpa using congrFun h0 2)
  have i1 := (hL p).1 hp f hf
  have i2 := (hL q).1 hq f hf
  rw [form3, hf1, hp1] at i1
  rw [form3, hq1, hr] at i2
  have j1 : w (p 0) (f 0) = 1 := by
    have : w (0 : Fin 2 → F) (f 1) = 0 := by simp [w]
    rw [this] at i1; linear_combination i1
  have j2 : w (q 1) (f 1) = r := by
    have h1 : w (0 : Fin 2 → F) (f 0) = 0 := by simp [w]
    have h2 : w (r • p 2) (f 2) = r * w (p 2) (f 2) := by simp [w]; ring
    rw [h1, h2, hf1] at i2; linear_combination i2
  let M : Fin 3 → Matrix (Fin 2) (Fin 2) F := ![!![p 0 0, f 0 0; p 0 1, f 0 1], !![r⁻¹ * q 1 0, f 1 0; r⁻¹ * q 1 1, f 1 1],
    !![-p 2 0, f 2 0; -p 2 1, f 2 1]]
  have hM : ∀ i, (M i).det = 1 := by
    intro i
    fin_cases i
    · simp [M, Matrix.det_fin_two]; unfold w at j1; linear_combination j1
    · simp [M, Matrix.det_fin_two]; unfold w at j2; field_simp; linear_combination j2
    · simp [M, Matrix.det_fin_two]; unfold w at hf1; linear_combination -hf1
  have sub : ∀ x ∈ L0 F, (fun i => M i *ᵥ x i) ∈ L := by
    rintro x ⟨a, b, c⟩
    have : (fun i => M i *ᵥ x i) = x 0 0 • p + (x 1 0 * r⁻¹) • q + x 2 1 • f := by
      have p1 := congrFun hp1; have q1 := congrFun hq1; have r1 := congrFun hr
      have a' : x 2 0 = - x 0 0 - x 1 0 := by linear_combination a
      funext i k
      fin_cases i <;> fin_cases k <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, b, c, p1, q1, r1, a'] <;> field_simp <;> ring
    rw [this]
    exact add_mem (add_mem (L.smul_mem _ hp) (L.smul_mem _ hq)) (L.smul_mem _ hf)
  have pres : ∀ x y, form (fun i => M i *ᵥ x i) (fun i => M i *ᵥ y i) = form x y := by
    intro x y
    unfold form
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hM i
    rw [Matrix.det_fin_two] at this
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (x i 0 * y i 1 - x i 1 * y i 0) * this
  refine ⟨fun i => Matrix.GeneralLinearGroup.mk'' (M i) (by rw [hM]; exact isUnit_one), fun i j => ?_, fun x => ⟨fun h => sub x h, fun h => ?_⟩⟩
  · show (M i).det = (M j).det
    rw [hM, hM]
  · rw [L0L F]
    intro y hy
    rw [← pres]
    exact (hL _).1 h _ (sub y hy)

end OMA.P_mo_506497_c2

theorem OMA.solution : type_of% @OMA.S_mo_506497_c2.main := by
  intro F _
  refine ⟨OMA.P_mo_506497_c2.three F, ⟨fun t => OMA.P_mo_506497_c2.fam F 0 t, fun t => ⟨OMA.P_mo_506497_c2.famL F 0 t, OMA.P_mo_506497_c2.famG F t⟩,
    OMA.P_mo_506497_c2.famO F 0⟩, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨fun t => OMA.P_mo_506497_c2.fam F m t, OMA.P_mo_506497_c2.famL F m, OMA.P_mo_506497_c2.famO F m⟩

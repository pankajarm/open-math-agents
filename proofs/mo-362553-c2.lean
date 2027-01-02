import OMAStatements.S_mo_362553_c2
open scoped unitInterval
open OMA.S_mo_362553_c2

namespace RelCylinder
noncomputable section

def p : ℝ → AddCircle (1 : ℝ) := (↑)
lemma cov : IsCoveringMap p := AddCircle.isCoveringMap_coe (1 : ℝ)
lemma integer (n : ℤ) : p n = 0 :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by simp [zsmul_eq_mul]⟩
lemma padd (x y : ℝ) : p (x + y) = p x + p y := AddCircle.coe_add 1 x y

def has (f : C(X, X)) (k : V) : Prop :=
  ∀ i, ∃ L : C(X, ℝ), (∀ x, p (L x) = (f x).1 i - x.1 i) ∧
    (∀ z, L (z, 0) = 0) ∧ ∀ z, L (z, 1) = k i

lemma classify (f : C(X, X)) (hf : fixes f) : ∃ k, has f k := by
  have h (i : Fin 2) : ∃ n : ℤ, ∃ L : C(X, ℝ),
      (∀ x, p (L x) = (f x).1 i - x.1 i) ∧ (∀ z, L (z, 0) = 0) ∧
      ∀ z, L (z, 1) = (n : ℝ) := by
    let A : C(I × T, AddCircle (1 : ℝ)) :=
      ⟨fun u => (f (u.2, u.1)).1 i - u.2 i, by fun_prop⟩
    let Z : C(T, ℝ) := .const _ 0
    have h0 : ∀ z, A (0,z) = p (Z z) := by
      intro z
      change (f (z, 0)).1 i - z i = p 0
      rw [hf _ (Or.inl rfl), sub_self]
      exact (AddCircle.coe_zero 1).symm
    let B := cov.liftHomotopy A Z h0
    let L : C(X, ℝ) := ⟨fun x => B (x.2,x.1), by fun_prop⟩
    have hL (x : X) : p (L x) = (f x).1 i - x.1 i :=
      congr_fun (cov.liftHomotopy_lifts A Z h0) (x.2,x.1)
    have htop (z : T) : p (L (z, 1)) = 0 := by
      rw [hL, hf _ (Or.inr rfl), sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (htop 0)
    refine ⟨n, L, hL, cov.liftHomotopy_zero A Z h0, fun z => ?_⟩
    have hc : Continuous fun z : T => L (z, 1) := by fun_prop
    refine (cov.const_of_comp hc (fun z y => (htop z).trans (htop y).symm) z 0).trans ?_
    simpa [zsmul_eq_mul] using hn.symm
  choose k hk using h
  exact ⟨k, hk⟩

variable {f g : C(X, X)} {j k : V}

lemma sum_code (u : has f j) (v : has g k) (hg : fixes g) :
    has (f.comp g) (j+k) := by
  intro i
  obtain ⟨L, hL, l0, l1⟩ := u i
  obtain ⟨M, hM, m0, m1⟩ := v i
  refine ⟨⟨fun x => L (g x) + M x, by fun_prop⟩, ?_, ?_, ?_⟩
  · intro x
    change p (L (g x) + M x) = (f (g x)).1 i - x.1 i
    rw [padd, hL, hM]
    abel
  · intro z
    change L (g (z,0)) + M (z,0) = 0
    rw [hg _ (Or.inl rfl), l0, m0, add_zero]
  · intro z
    change L (g (z,1)) + M (z,1) = ↑(j i + k i)
    rw [hg _ (Or.inr rfl), l1, m1, Int.cast_add]

lemma invariant (u : has f j) (v : has g k) (h : f.HomotopicRel g ends) : j = k := by
  obtain ⟨H⟩ := h
  funext i
  obtain ⟨L, hL, l0, l1⟩ := u i
  obtain ⟨M, hM, m0, m1⟩ := v i
  let a : C(X, AddCircle (1 : ℝ)) := ⟨fun x => (f x).1 i - x.1 i, by fun_prop⟩
  let b : C(X, AddCircle (1 : ℝ)) := ⟨fun x => (g x).1 i - x.1 i, by fun_prop⟩
  let R : a.HomotopyRel b ends := {
    toFun := fun q => (H q).1 i - q.2.1 i
    continuous_toFun := by fun_prop
    map_zero_left := by intro x; rw [H.apply_zero]; rfl
    map_one_left := by intro x; rw [H.apply_one]; rfl
    prop' := by
      intro s x hx
      change (H (s,x)).1 i - x.1 i = (f x).1 i - x.1 i
      rw [H.eq_fst s hx] }
  let J := cov.liftHomotopyRel (f₀' := L) (f₁' := M) R
    ⟨(0,0), Or.inl rfl, (l0 0).trans (m0 0).symm⟩ (funext hL) (funext hM)
  have ht : L (0,1) = M (0,1) := J.fst_eq_snd (Or.inr rfl)
  rw [l1, m1] at ht
  exact_mod_cast ht

def line (s : I) (x y : ℝ) := (1 - (s:ℝ)) * x + (s:ℝ) * y
lemma line0 (x y : ℝ) : line 0 x y = x := by
  change (1 - (0:ℝ)) * x + (0:ℝ) * y = x
  ring
lemma line1 (x y : ℝ) : line 1 x y = y := by
  change (1 - (1:ℝ)) * x + (1:ℝ) * y = y
  ring
lemma line_same (s : I) (x : ℝ) : line s x x = x := by unfold line; ring

def ht (s x y : I) : I :=
  ⟨line s x y, by
    unfold line
    have hs := sub_nonneg.mpr s.2.2
    constructor
    · exact add_nonneg (mul_nonneg hs x.2.1) (mul_nonneg s.2.1 y.2.1)
    · exact (add_le_add (mul_le_mul_of_nonneg_left x.2.2 hs)
        (mul_le_mul_of_nonneg_left y.2.2 s.2.1)).trans (by linarith)⟩

lemma complete (u : has f k) (v : has g k) (hf : fixes f) (hg : fixes g) :
    f.HomotopicRel g ends := by
  choose L hL l0 l1 using u
  choose M hM m0 m1 using v
  let D (s : I) (x : X) : X :=
    (fun i => p (line s (L i x) (M i x)) + x.1 i, ht s (f x).2 (g x).2)
  have cont : Continuous (fun q : I × X => D q.1 q.2) := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      have h : Continuous fun a : I × X => line a.1 (L i a.2) (M i a.2) := by
        unfold line
        fun_prop
      have e : Continuous fun a : I × X => a.2.1 i := by fun_prop
      exact (cov.continuous.comp h).add e
    · unfold ht line
      fun_prop
  have e0 (x : X) : D 0 x = f x := by
    apply Prod.ext
    · funext i
      exact (congrArg (fun r => p r + x.1 i) (line0 _ _)).trans
        (eq_sub_iff_add_eq.mp (hL i x))
    · exact Subtype.ext (line0 _ _)
  have e1 (x : X) : D 1 x = g x := by
    apply Prod.ext
    · funext i
      exact (congrArg (fun r => p r + x.1 i) (line1 _ _)).trans
        (eq_sub_iff_add_eq.mp (hM i x))
    · exact Subtype.ext (line1 _ _)
  refine ⟨⟨⟨⟨fun q => D q.1 q.2, cont⟩, e0, e1⟩, ?_⟩⟩
  intro s x hx
  change D s x = f x
  apply Prod.ext
  · funext i
    have h : M i x = L i x := by
      rcases x with ⟨z,t⟩
      change t = 0 ∨ t = 1 at hx
      rcases hx with rfl | rfl
      · rw [m0, l0]
      · rw [m1, l1]
    change p (line s (L i x) (M i x)) + x.1 i = (f x).1 i
    rw [h, line_same]
    exact eq_sub_iff_add_eq.mp (hL i x)
  · apply Subtype.ext
    change line s (f x).2 (g x).2 = ((f x).2 : ℝ)
    rw [hf _ hx, hg _ hx, line_same]

def shear (A : C(I, T)) : X ≃ₜ X where
  toFun x := (A x.2 + x.1, x.2)
  invFun x := (-A x.2 + x.1, x.2)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma iso_rel {a b : X ≃ₜ X} (h : isotopic a b) :
    (underlying a).HomotopicRel (underlying b) ends := by
  obtain ⟨H, h0, h1, hcont, hfix⟩ := h
  refine ⟨⟨⟨⟨fun q => H q.1 q.2, hcont⟩, ?_, ?_⟩, ?_⟩⟩
  · intro x
    exact congrArg (fun c : X ≃ₜ X => c x) h0
  · intro x
    exact congrArg (fun c : X ≃ₜ X => c x) h1
  · intro s x hx
    subst a
    exact (hfix s x hx).trans (hfix 0 x hx).symm

lemma to_iso {a b : X ≃ₜ X} (ha : fixes (underlying a))
    (ua : translates a) (ub : translates b)
    (h : (underlying a).HomotopicRel (underlying b) ends) : isotopic a b := by
  obtain ⟨H⟩ := h
  let P (s : I) : C(I, T) := ⟨fun t => (H (s,(0,t))).1, by fun_prop⟩
  refine ⟨fun s => shear (P s), ?_, ?_, ?_, ?_⟩
  · apply Homeomorph.ext
    intro x
    change ((H (0,(0,x.2))).1 + x.1, x.2) = a x
    rw [H.apply_zero]
    exact (ua x).symm
  · apply Homeomorph.ext
    intro x
    change ((H (1,(0,x.2))).1 + x.1, x.2) = b x
    rw [H.apply_one]
    exact (ub x).symm
  · change Continuous fun q : I × X => ((H (q.1,(0,q.2.2))).1 + q.2.1, q.2.2)
    fun_prop
  · intro s x hx
    change ((H (s,(0,x.2))).1 + x.1, x.2) = x
    have hy : ((0,x.2) : X) ∈ ends := hx
    rw [H.eq_fst s hy, ha _ hy, zero_add]

def twist (k : V) : X ≃ₜ X :=
  shear ⟨fun t i => p ((t:ℝ) * k i), by
    apply continuous_pi
    intro i
    exact cov.continuous.comp (continuous_subtype_val.mul continuous_const)⟩

lemma twist_fix (k : V) : fixes (underlying (twist k)) := by
  rintro ⟨z,t⟩ ht
  refine Prod.ext ?_ rfl
  funext i
  change p ((t:ℝ) * k i) + z i = z i
  change t = 0 ∨ t = 1 at ht
  rcases ht with rfl | rfl
  · change p (0 * k i) + z i = z i
    rw [zero_mul, show p 0 = 0 from AddCircle.coe_zero 1, zero_add]
  · change p (1 * k i) + z i = z i
    rw [one_mul, integer, zero_add]

lemma twist_code (k : V) : has (underlying (twist k)) k := by
  intro i
  refine ⟨⟨fun x => (x.2:ℝ) * k i, by fun_prop⟩, fun x => ?_, fun _ => ?_, fun _ => ?_⟩
  · apply eq_sub_iff_add_eq.mpr
    rfl
  · exact zero_mul _
  · exact one_mul _

lemma twist_tr (k : V) : translates (twist k) := by
  intro x
  change ((fun i => p ((x.2:ℝ) * k i)) + x.1, x.2) =
    (((fun i => p ((x.2:ℝ) * k i)) + (0:T)) + x.1, x.2)
  rw [add_zero]

lemma twist_sum (j k : V) : twist (j + k) = (twist k).trans (twist j) := by
  apply Homeomorph.ext
  intro x
  refine Prod.ext ?_ rfl
  funext i
  change p ((x.2:ℝ) * ↑(j i + k i)) + x.1 i =
    p ((x.2:ℝ) * j i) + (p ((x.2:ℝ) * k i) + x.1 i)
  rw [Int.cast_add, mul_add, padd, add_assoc]

end
end RelCylinder

open RelCylinder

theorem OMA.solution : type_of% @OMA.S_mo_362553_c2.main := by
  classical
  let w (f : C(X,X)) : V := if hf : fixes f then (classify f hf).choose else 0
  have code (f : C(X,X)) (hf : fixes f) : has f (w f) := by
    dsimp only [w]
    rw [dif_pos hf]
    exact (classify f hf).choose_spec
  have iso (a b : X ≃ₜ X) (h : isotopic a b) :
      w (underlying a) = w (underlying b) := by
    have hab := iso_rel h
    obtain ⟨H, rfl, rfl, _, hf⟩ := h
    exact invariant (code _ (hf 0)) (code _ (hf 1)) hab
  refine ⟨w, twist, fun _ _ => rfl, ?_, twist_sum, ?_, ?_, iso, ?_⟩
  · intro k
    exact ⟨twist_fix k, twist_tr k,
      invariant (code _ (twist_fix k)) (twist_code k) (.refl _)⟩
  · intro f g hf hg
    have hfg : fixes (f.comp g) := by
      intro x hx
      exact (congrArg f (hg x hx)).trans (hf x hx)
    exact invariant (code _ hfg) (sum_code (code f hf) (code g hg) hg) (.refl _)
  · intro f g hf hg
    refine ⟨invariant (code _ hf) (code _ hg), fun e => ?_⟩
    exact complete (e ▸ code _ hf : has f (w g)) (code _ hg) hf hg
  · intro a b ha hb ua ub
    refine ⟨iso _ _, fun e => to_iso ha ua ub ?_⟩
    exact complete (e ▸ code _ ha : has (underlying a) (w (underlying b))) (code _ hb) ha hb

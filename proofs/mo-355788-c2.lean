import OMAStatements.S_mo_355788_c2
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Group

open OMA.S_mo_355788_c2 Topology
noncomputable section
variable {S P : Type} [Group P] (φ : FreeGroup S →* P)

private def move (P : Type) [Group P] : P →* MulAut (P → Circle) :=
  MonoidHom.mk' (fun x =>
    { toFun := fun a t => a (t*x)
      invFun := fun a t => a (t*x⁻¹)
      left_inv := by intro a; funext t; simp
      right_inv := by intro a; funext t; simp
      map_mul' := by intros; rfl }) (by
    intro x y
    ext a t : 2
    change a (t * (x*y)) = a (t * x * y)
    rw [mul_assoc])

private def liftWord (a : Labels S P) :
    FreeGroup S →* SemidirectProduct (P → Circle) P (move P) :=
  FreeGroup.lift (fun i => ⟨fun t => a t i, φ (FreeGroup.of i)⟩)

private def W (a : Labels S P) (x : FreeGroup S) : P → Circle := (liftWord φ a x).left

private lemma Wof (a : Labels S P) (i : S) (t : P) : W φ a (FreeGroup.of i) t = a t i := by
  simp [W,liftWord]

private lemma Wmul (a : Labels S P) (x y : FreeGroup S) (t : P) :
    W φ a (x*y) t = W φ a x t * W φ a y (t * φ x) := by
  have r : SemidirectProduct.rightHom.comp (liftWord φ a) = φ := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, liftWord, FreeGroup.lift_apply_of]
    rfl
  have p : (liftWord φ a x).right = φ x := DFunLike.congr_fun r x
  unfold W
  rw [map_mul, SemidirectProduct.mul_left, p]
  rfl

private lemma onlyWalk (a : Labels S P) (w : FreeGroup S → P → Circle)
    (e : ∀ i t, w (FreeGroup.of i) t = a t i)
    (m : ∀ x y t, w (x*y) t = w x t * w y (t*φ x)) : W φ a = w := by
  let f : FreeGroup S →* SemidirectProduct (P → Circle) P (move P) :=
    MonoidHom.mk' (fun x => ⟨w x, φ x⟩) (by
      intro x y
      exact SemidirectProduct.ext (funext (m x y)) (map_mul φ x y))
  have eq : liftWord φ a = f := by
    apply FreeGroup.ext_hom
    intro i
    rw [liftWord, FreeGroup.lift_apply_of]
    exact SemidirectProduct.ext (funext (fun t => (e i t).symm)) rfl
  funext x
  rw [W, eq]
  rfl

private lemma Winv (a : Labels S P) (x : FreeGroup S) (t : P) :
    W φ a x⁻¹ t = (W φ a x (t * (φ x)⁻¹))⁻¹ := by
  have h := Wmul φ a x⁻¹ x t
  rw [inv_mul_cancel, map_inv] at h
  have h1 : W φ a 1 t = 1 := by simp [W]
  rw [h1] at h
  exact eq_inv_of_mul_eq_one_left h.symm

private def H (a : Labels S P) : Characters φ.ker :=
  ⟨fun k => W φ a k.val 1, by
    intro x y
    change W φ a (x.val*y.val) 1 = _
    rw [Wmul, show φ x.val = 1 from x.property, one_mul]⟩

private lemma hc : Continuous (H φ) := by
  have hw (x : FreeGroup S) (t : P) : Continuous (fun a => W φ a x t) := by
    induction x using FreeGroup.induction_on generalizing t with
    | C1 => simp [W,continuous_const]
    | of i => simp_rw [Wof]; fun_prop
    | inv_of i ih => simp_rw [Winv]; exact (ih _).inv
    | mul x y ih jh => simp_rw [Wmul]; exact (ih _).mul (jh _)
  exact (continuous_pi (fun k : φ.ker => hw k.val 1)).subtype_mk _

private lemma surjH (hp : Function.Surjective φ) : Function.Surjective (H φ) := by
  classical
  intro y
  let s : P → FreeGroup S := fun t => if t = 1 then 1 else Function.surjInv hp t
  have hs (t : P) : φ (s t) = t := by
    unfold s
    split_ifs with h
    · simp [h]
    · exact Function.surjInv_eq hp t
  let loopAt (t : P) (x : FreeGroup S) : φ.ker :=
    ⟨s t * x * (s (t * φ x))⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hs, hs, mul_inv_cancel]⟩
  have glue (t : P) (x z : FreeGroup S) :
      loopAt t (x*z) = loopAt t x * loopAt (t * φ x) z := by
    apply Subtype.ext
    change s t * (x*z) * (s (t * φ (x*z)))⁻¹ =
      s t * x * (s (t * φ x))⁻¹ * (s (t*φ x) * z * (s (t * φ x * φ z))⁻¹)
    rw [map_mul, ← mul_assoc t]
    group
  let a : Labels S P := fun t i => y.val (loopAt t (FreeGroup.of i))
  have w := onlyWalk φ a (fun x t => y.val (loopAt t x)) (fun _ _ => rfl)
    (fun x z t => by rw [glue, y.property])
  refine ⟨a, Subtype.ext (funext fun k => ?_)⟩
  change W φ a k.val 1 = y.val k
  rw [w]
  have idloop : loopAt 1 k.val = k := by
    apply Subtype.ext
    change s 1 * k.val * (s (1 * φ k.val))⁻¹ = k.val
    rw [show φ k.val = 1 from k.property]
    simp [s]
  exact congrArg y.val idloop

private lemma productH (a b : Labels S P) (k : φ.ker) :
    (H φ (a*b)).val k = (H φ a).val k * (H φ b).val k := by
  have w := onlyWalk φ (a*b) (fun x t => W φ a x t * W φ b x t)
    (by intro i t; simp [Wof])
    (by intro x y t; rw [Wmul, Wmul]; ac_rfl)
  exact congrFun (congrFun w k.val) 1

private lemma sameH (hp : Function.Surjective φ) (a b : Labels S P) :
    H φ a = H φ b ↔ gauge φ a b := by
  constructor
  · intro hy
    let s := Function.surjInv hp
    have hs (t : P) : φ (s t) = t := Function.surjInv_eq hp t
    refine ⟨fun t => (W φ a (s t) 1)⁻¹ * W φ b (s t) 1, ?_⟩
    intro t i
    let x := FreeGroup.of i
    let u := t * φ x
    let k : φ.ker := ⟨s t * x * (s u)⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hs, hs]
      exact mul_inv_cancel _⟩
    have expr (c : Labels S P) :
        W φ c k.val 1 * W φ c (s u) 1 = W φ c (s t) 1 * c t i := by
      have hk : k.val * s u = s t * FreeGroup.of i := by
        exact inv_mul_cancel_right (s t * x) (s u)
      have eq := Wmul φ c k.val (s u) 1
      rw [hk, show φ k.val = 1 from k.property, one_mul, Wmul, hs, one_mul, Wof] at eq
      exact eq.symm
    have he : W φ a k.val 1 = W φ b k.val 1 := congrArg (fun v => v.val k) hy
    have ea := expr a
    rw [he] at ea
    have step : a t i = (W φ a (s t) 1)⁻¹ * (W φ b k.val 1 * W φ a (s u) 1) := by
      rw [ea, inv_mul_cancel_left]
    change b t i = _ * _ * ((W φ a (s u) 1)⁻¹ * W φ b (s u) 1)
    rw [step]
    calc
      _ = (W φ b (s t) 1)⁻¹ * (W φ b k.val 1 * W φ b (s u) 1) := by
        rw [expr b, inv_mul_cancel_left]
      _ = _ := by
        rw [mul_inv_rev, inv_inv]
        simp only [mul_assoc]
        simp
  · rintro ⟨d,hd⟩
    have w := onlyWalk φ b (fun x t => (d t)⁻¹ * W φ a x t * d (t * φ x))
      (by intro i t; rw [Wof, hd])
      (by intro x y t; rw [Wmul, map_mul, ← mul_assoc t]; group)
    apply Subtype.ext
    funext k
    change W φ a k.val 1 = W φ b k.val 1
    simp only [w, show φ k.val = 1 from k.property, one_mul]
    simp [mul_comm, mul_left_comm, mul_assoc]

private lemma translatedH (a : Labels S P) (x : FreeGroup S) (k : φ.ker) :
    (H φ (fun t => a (φ x * t))).val k = (H φ a).val (conjugated φ x k) := by
  have w := onlyWalk φ (fun t => a (φ x * t)) (fun y t => W φ a y (φ x * t))
    (fun i t => Wof φ a i _) (by intro u v t; rw [Wmul, mul_assoc])
  change W φ (fun t => a (φ x * t)) k.val 1 = W φ a (x*k.val*x⁻¹) 1
  simp only [w, mul_one, Wmul, Winv, map_mul, show φ k.val = 1 from k.property,
    one_mul, mul_inv_cancel]
  rw [mul_comm (W φ a x 1), mul_assoc, mul_inv_cancel, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_355788_c2.main := by
  intro I G _ q h
  refine ⟨W q, H q, Wof q, Wmul q, fun _ _ => rfl, ?_, productH q, sameH q h,
    translatedH q⟩
  exact (hc q).isClosedMap.isQuotientMap (hc q) (surjH q h)

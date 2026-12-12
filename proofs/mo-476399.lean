import OMAStatements.S_mo_476399
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_476399

theorem x8_idxCast_rfl (K : Type) [Ring K] (F : ℕ → Type)
    [∀ q, AddCommGroup (F q)] [∀ q, Module K (F q)] (a : ℕ) :
    idxCastEquiv K F (rfl : a = a) = LinearEquiv.refl K (F a) := rfl

theorem x8_exact_transport {K A B C A' B' C' : Type} [CommRing K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
    [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B']
    [AddCommGroup C'] [Module K C']
    (f : A →ₗ[K] B) (g : B →ₗ[K] C) (f' : A' →ₗ[K] B') (g' : B' →ₗ[K] C')
    (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B') (eC : C ≃ₗ[K] C')
    (hf : eB.toLinearMap.comp f = f'.comp eA.toLinearMap)
    (hg : eC.toLinearMap.comp g = g'.comp eB.toLinearMap) :
    ExactAt f g ↔ ExactAt f' g' := by
  have hr : ∀ y : B', y ∈ LinearMap.range f' ↔ eB.symm y ∈ LinearMap.range f := by
    intro y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨eA.symm x, ?_⟩
      have := congrArg (fun φ => φ (eA.symm x)) hf
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearEquiv.apply_symm_apply] at this
      rw [← this]; simp
    · rintro ⟨x, hx⟩
      refine ⟨eA x, ?_⟩
      have := congrArg (fun φ => φ x) hf
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at this
      rw [← this, hx]; simp
  have hk : ∀ y : B', y ∈ LinearMap.ker g' ↔ eB.symm y ∈ LinearMap.ker g := by
    intro y
    have := congrArg (fun φ => φ (eB.symm y)) hg
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.apply_symm_apply] at this
    simp only [LinearMap.mem_ker]
    rw [← this]
    simp
  unfold ExactAt
  constructor
  · intro h
    ext y
    rw [hr, hk, h]
  · intro h
    ext x
    have h1 := hr (eB x)
    have h2 := hk (eB x)
    simp only [LinearEquiv.symm_apply_apply] at h1 h2
    rw [← h1, ← h2, h]

theorem x8_inj_comp {K A B A' B' : Type} [CommRing K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B']
    (f : A →ₗ[K] B) (f' : A' →ₗ[K] B') (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B')
    (hf : eB.toLinearMap.comp f = f'.comp eA.toLinearMap) :
    Function.Injective f ↔ Function.Injective f' := by
  have h1 : Function.Injective (eB.toLinearMap.comp f) ↔ Function.Injective f := by
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe]
    exact eB.injective.of_comp_iff f
  have h2 : Function.Injective (f'.comp eA.toLinearMap) ↔ Function.Injective f' := by
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe]
    exact Function.Injective.of_comp_iff' f' eA.bijective
  rw [← h1, ← h2, hf]

theorem x8_exact_cast {K : Type} [CommRing K]
    (Kcx : ℕ → Type) [∀ q, AddCommGroup (Kcx q)] [∀ q, Module K (Kcx q)]
    (del : ∀ q, Kcx (q + 1) →ₗ[K] Kcx q) (a n q : ℕ) (h1 : a = n + 1) (h2 : n = q + 1) :
    ExactAt ((del n).comp (idxCastEquiv K Kcx h1).toLinearMap)
        ((del q).comp (idxCastEquiv K Kcx h2).toLinearMap) ↔
      ExactAt (del (q + 1)) (del q) := by
  subst h2
  subst h1
  rfl

theorem x8_inj_cast {K : Type} [CommRing K]
    (Kcx : ℕ → Type) [∀ q, AddCommGroup (Kcx q)] [∀ q, Module K (Kcx q)]
    (del : ∀ q, Kcx (q + 1) →ₗ[K] Kcx q) (a n m : ℕ) (h1 : a = n + 1) (h2 : n = m) :
    Function.Injective ((del n).comp (idxCastEquiv K Kcx h1).toLinearMap) ↔
      Function.Injective (del m) := by
  subst h2
  subst h1
  rfl

theorem x8_quot_cast {K : Type} [CommRing K]
    (Kcx : ℕ → Type) [∀ q, AddCommGroup (Kcx q)] [∀ q, Module K (Kcx q)]
    (del : ∀ q, Kcx (q + 1) →ₗ[K] Kcx q) (a n : ℕ) (h1 : a = n + 1) (h2 : n = 0) :
    Nonempty ((Kcx n ⧸ LinearMap.range ((del n).comp (idxCastEquiv K Kcx h1).toLinearMap))
        ≃ₗ[K] K) ↔
      Nonempty ((Kcx 0 ⧸ LinearMap.range (del 0)) ≃ₗ[K] K) := by
  subst h2
  subst h1
  rfl

theorem x8_quot_transport {K A B A' B' : Type} [CommRing K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B']
    (f : A →ₗ[K] B) (f' : A' →ₗ[K] B') (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B')
    (hf : eB.toLinearMap.comp f = f'.comp eA.toLinearMap) :
    Nonempty ((B ⧸ LinearMap.range f) ≃ₗ[K] K) ↔
      Nonempty ((B' ⧸ LinearMap.range f') ≃ₗ[K] K) := by
  have hm : (LinearMap.range f).map eB.toLinearMap = LinearMap.range f' := by
    rw [← LinearMap.range_comp, hf, LinearMap.range_comp_of_range_eq_top]
    exact LinearEquiv.range eA
  let E := Submodule.Quotient.equiv (LinearMap.range f) (LinearMap.range f') eB hm
  constructor
  · rintro ⟨φ⟩
    exact ⟨E.symm.trans φ⟩
  · rintro ⟨φ⟩
    exact ⟨E.trans φ⟩

theorem x8_part1 : ∀ {K : Type} [CommRing K] (m : ℕ)
       (A : ℕ → Type) [∀ p, AddCommGroup (A p)] [∀ p, Module K (A p)]
       (pair : ∀ p, p ≤ m + 1 → A p →ₗ[K] (A (m + 1 - p) →ₗ[K] K))
       (C : ℕ → Type) [∀ p, AddCommGroup (C p)] [∀ p, Module K (C p)]
       (δ : ∀ p, C p →ₗ[K] C (p + 1))
       (Kcx : ℕ → Type) [∀ q, AddCommGroup (Kcx q)] [∀ q, Module K (Kcx q)]
       (del : ∀ q, Kcx (q + 1) →ₗ[K] Kcx q)
       (e : ∀ p, p ≤ m + 1 → C p ≃ₗ[K] Kcx (m + 1 - p)),
       (∀ p (hp : p ≤ m + 1), Function.Bijective (pair p hp)) →
       (∀ p (hp : p < m + 1),
          (e (p + 1) hp).toLinearMap.comp (δ p) =
            ((del (m + 1 - (p + 1))).comp
              (idxCastEquiv K Kcx (by omega : m + 1 - p = m + 1 - (p + 1) + 1)).toLinearMap).comp
              (e p (by omega)).toLinearMap) →
       (∀ p (hp : p ≤ m + 1), Nonempty (A p ≃ₗ[K] (A (m + 1 - p) →ₗ[K] K))) ∧
       ((Function.Injective (del m) ∧
         (∀ q, q + 1 < m + 1 → ExactAt (del (q + 1)) (del q)) ∧
         Nonempty ((Kcx 0 ⧸ LinearMap.range (del 0)) ≃ₗ[K] K)) ↔
        (Function.Injective (δ 0) ∧
         (∀ p, p + 1 < m + 1 → ExactAt (δ p) (δ (p + 1))) ∧
         Nonempty ((C (m + 1) ⧸ LinearMap.range (δ m)) ≃ₗ[K] K))) := by
  intro K _ m A _ _ pair C _ _ δ Kcx _ _ del e hpair he
  refine ⟨fun p hp => ⟨LinearEquiv.ofBijective _ (hpair p hp)⟩, ?_⟩
  -- injectivity
  have hinj : Function.Injective (δ 0) ↔ Function.Injective (del m) := by
    rw [x8_inj_comp (δ 0) _ (e 0 (by omega)) (e 1 (by omega)) (he 0 (by omega))]
    exact x8_inj_cast Kcx del _ _ m _ (by omega)
  -- exactness
  have hex : ∀ p, p + 1 < m + 1 → (ExactAt (δ p) (δ (p + 1)) ↔
      ExactAt (del (m + 1 - (p + 1 + 1) + 1)) (del (m + 1 - (p + 1 + 1)))) := by
    intro p hp
    rw [x8_exact_transport (δ p) (δ (p + 1)) _ _ (e p (by omega)) (e (p + 1) (by omega))
      (e (p + 1 + 1) (by omega)) (he p (by omega)) (he (p + 1) (by omega))]
    exact x8_exact_cast Kcx del _ _ _ _ (by omega)
  -- quotient
  have hq : Nonempty ((C (m + 1) ⧸ LinearMap.range (δ m)) ≃ₗ[K] K) ↔
      Nonempty ((Kcx 0 ⧸ LinearMap.range (del 0)) ≃ₗ[K] K) := by
    rw [x8_quot_transport (δ m) _ (e m (by omega)) (e (m + 1) (by omega)) (he m (by omega))]
    exact x8_quot_cast Kcx del _ _ _ (by omega)
  rw [hinj, hq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun p hp => (hex p hp).2 (h2 _ (by omega)), h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun q hq => ?_, h3⟩
    have := (hex (m - 1 - q) (by omega)).1 (h2 _ (by omega))
    rw [show m + 1 - (m - 1 - q + 1 + 1) = q by omega] at this
    exact this


theorem x8_le_dd (R : Submodule ℚ (Fin 2 → Fin 2 → ℚ)) : R ≤ quadDual (quadDual R) := by
  intro r hr w hw
  have := hw r hr
  unfold quadPair at this ⊢
  linarith [mul_comm (r 0 0) (w 0 0), mul_comm (r 0 1) (w 0 1), mul_comm (r 1 0) (w 1 0),
    mul_comm (r 1 1) (w 1 1)]

theorem x8_dd_QExt : quadDual (quadDual relQExt) = relQExt := by
  refine le_antisymm ?_ (x8_le_dd _)
  intro r hr
  have hw : (fun i j : Fin 2 => if i = 0 ∧ j = 1 then (1 : ℚ) else if i = 1 ∧ j = 0 then -2 else 0)
      ∈ quadDual relQExt := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> simp [quadPair]
    | zero => simp [quadPair]
    | add x y _ _ hx hy =>
      simp only [quadPair, Pi.add_apply] at hx hy ⊢; linarith
    | smul c x _ hx =>
      simp only [quadPair, Pi.smul_apply, smul_eq_mul] at hx ⊢
      linear_combination c * hx
  have h0 := hr _ hw
  simp [quadPair] at h0
  have hr' : r = r 0 0 • (fun i j : Fin 2 => if i = 0 ∧ j = 0 then (1 : ℚ) else 0) +
      r 1 1 • (fun i j : Fin 2 => if i = 1 ∧ j = 1 then (1 : ℚ) else 0) +
      r 1 0 • (fun i j : Fin 2 => if i = 0 ∧ j = 1 then (2 : ℚ) else if i = 1 ∧ j = 0 then 1 else 0) := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  rw [hr']
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_) <;> simp

theorem x8_dd_NonGor : quadDual (quadDual relNonGor) = relNonGor := by
  refine le_antisymm ?_ (x8_le_dd _)
  intro r hr
  have hw : (fun i j : Fin 2 => if i = 1 ∧ j = 0 then (1 : ℚ) else 0)
      ∈ quadDual relNonGor := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> simp [quadPair]
    | zero => simp [quadPair]
    | add x y _ _ hx hy =>
      simp only [quadPair, Pi.add_apply] at hx hy ⊢; linarith
    | smul c x _ hx =>
      simp only [quadPair, Pi.smul_apply, smul_eq_mul] at hx ⊢
      linear_combination c * hx
  have h0 := hr _ hw
  simp [quadPair] at h0
  have hr' : r = r 0 0 • (fun i j : Fin 2 => if i = 0 ∧ j = 0 then (1 : ℚ) else 0) +
      r 1 1 • (fun i j : Fin 2 => if i = 1 ∧ j = 1 then (1 : ℚ) else 0) +
      r 0 1 • (fun i j : Fin 2 => if i = 0 ∧ j = 1 then (1 : ℚ) else 0) := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  rw [hr']
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_) <;> simp

theorem x8_part2 : ((∀ a b c : Fin 4 → ℚ, mulQExt (mulQExt a b) c = mulQExt a (mulQExt b c)) ∧
     (∀ a : Fin 4 → ℚ,
        mulQExt (fun | 0 => 1 | _ => 0) a = a ∧ mulQExt a (fun | 0 => 1 | _ => 0) = a) ∧
     (∀ v : Fin 4 → ℚ,
        (mulQExt (fun | 1 => 1 | _ => 0) v = 0 ∧ mulQExt (fun | 2 => 1 | _ => 0) v = 0) ↔
          (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0)) ∧
     (∀ u : Fin 2 → ℚ, (∀ v : Fin 2 → ℚ,
        mulQExt (fun | 1 => u 0 | 2 => u 1 | _ => 0)
                (fun | 1 => v 0 | 2 => v 1 | _ => 0) 3 = 0) → u = 0) ∧
     quadDual (quadDual relQExt) = relQExt ∧
     (∀ f : Fin 2 → ℚ,
        (fun g : Fin 2 → ℚ => mulQExtDual11 f g) = 0 → f = 0) ∧
     (∀ g₁ g₂ : Fin 2 → ℚ,
        (fun i : Fin 3 => mulQExtDual11 g₁ (fun | 0 => 0 | 1 => -2) i +
          mulQExtDual11 g₂ (fun | 0 => 1 | 1 => 0) i) = 0 →
        ∃ f : ℚ, g₁ = (fun i => f * (if i = 0 then 1 else 0)) ∧
                   g₂ = (fun i => f * (if i = 1 then 1 else 0)))) := by
  refine ⟨?_, ?_, ?_, ?_, x8_dd_QExt, ?_, ?_⟩
  · intro a b c
    funext i
    fin_cases i <;> simp [mulQExt] <;> ring
  · intro a
    constructor <;> funext i <;> fin_cases i <;> simp [mulQExt]
  · intro v
    constructor
    · rintro ⟨h1, h2⟩
      have a1 := congrFun h1 1
      have a3 := congrFun h1 3
      have b2 := congrFun h2 2
      have b3 := congrFun h2 3
      simp [mulQExt] at a1 a3 b2 b3
      exact ⟨a1, b3, a3⟩
    · rintro ⟨h0, h1, h2⟩
      constructor <;> funext i <;> fin_cases i <;> simp [mulQExt, h0, h1, h2]
  · intro u hu
    have h1 := hu ![1, 0]
    have h2 := hu ![0, 1]
    simp [mulQExt] at h1 h2
    funext i
    fin_cases i <;> simp [h1, h2]
  · intro f hf
    have h := congrFun (congrFun hf ![1, 0])
    have h0 := h 0
    have h1 := h 1
    simp [mulQExtDual11] at h0 h1
    funext i
    fin_cases i <;> simp [h0, h1]
  · intro g₁ g₂ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [mulQExtDual11] at h0 h1 h2
    refine ⟨g₁ 0, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp [h0, h2] <;> linarith

theorem x8_part3 : ((∀ a b c : Fin 4 → ℚ, mulNonGor (mulNonGor a b) c = mulNonGor a (mulNonGor b c)) ∧
     (∀ a : Fin 4 → ℚ,
        mulNonGor (fun | 0 => 1 | _ => 0) a = a ∧ mulNonGor a (fun | 0 => 1 | _ => 0) = a) ∧
     quadDual (quadDual relNonGor) = relNonGor ∧
     (∀ v : Fin 4 → ℚ,
        (mulNonGor (fun | 1 => 1 | _ => 0) v = 0 ∧ mulNonGor (fun | 2 => 1 | _ => 0) v = 0) ↔
          (v 0 = 0 ∧ v 1 = 0)) ∧
     (∃ y : Fin 2 → ℚ, y ≠ 0 ∧ ∀ x : Fin 2 → ℚ,
        mulNonGor (fun | 1 => x 0 | 2 => x 1 | _ => 0)
                  (fun | 1 => y 0 | 2 => y 1 | _ => 0) 3 = 0) ∧
     (∃ g₁ g₂ : Fin 2 → ℚ,
        (∀ i : Fin 3, mulNonGorDual11 g₂ (fun | 0 => 1 | 1 => 0) i = 0) ∧
        ¬ ∃ f : ℚ, g₁ = (fun i => f * (if i = 0 then 1 else 0)) ∧
                   g₂ = (fun i => f * (if i = 1 then 1 else 0)))) := by
  refine ⟨?_, ?_, x8_dd_NonGor, ?_, ?_, ?_⟩
  · intro a b c
    funext i
    fin_cases i <;> simp [mulNonGor] <;> ring
  · intro a
    constructor <;> funext i <;> fin_cases i <;> simp [mulNonGor]
  · intro v
    constructor
    · rintro ⟨h1, h2⟩
      have a1 := congrFun h1 1
      have b3 := congrFun h2 3
      simp [mulNonGor] at a1 b3
      exact ⟨a1, b3⟩
    · rintro ⟨h0, h1⟩
      constructor <;> funext i <;> fin_cases i <;> simp [mulNonGor, h0, h1]
  · refine ⟨![0, 1], ?_, ?_⟩
    · intro h
      have := congrFun h 1
      simp at this
    · intro x
      simp [mulNonGor]
  · refine ⟨![0, 1], 0, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [mulNonGorDual11]
    · rintro ⟨f, hf, _⟩
      have := congrFun hf 1
      simp at this

theorem x8_all : type_of% @OMA.S_mo_476399.main :=
  ⟨x8_part1, x8_part2, x8_part3⟩

end OMA.S_mo_476399

theorem OMA.solution : type_of% @OMA.S_mo_476399.main := OMA.S_mo_476399.x8_all

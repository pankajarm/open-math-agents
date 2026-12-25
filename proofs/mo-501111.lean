import OMAStatements.S_mo_501111
import Mathlib

namespace OMA_H_S
open OMA.S_mo_501111

lemma pair_sub {r : ℕ} (x α y : Fin r → ℤ) (c : ℤ) :
    latticePair (fun i => x i - c * α i) y = latticePair x y - c * latticePair α y := by
  simp only [latticePair, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma pair_sub' {r : ℕ} (x α y : Fin r → ℤ) (c : ℤ) :
    latticePair x (fun i => y i - c * α i) = latticePair x y - c * latticePair x α := by
  simp only [latticePair, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma part1 : ∀ (r : ℕ) (D : RootDatum r),
      dualDatum (dualDatum D) = D ∧
      (∀ α ∈ D.roots, ∀ x y : Fin r → ℤ,
        rootReflect α (D.corootOf α) (rootReflect α (D.corootOf α) x) = x ∧
        corootReflect α (D.corootOf α) (corootReflect α (D.corootOf α) y) = y ∧
        latticePair (rootReflect α (D.corootOf α) x) (corootReflect α (D.corootOf α) y) =
          latticePair x y) ∧
      (∀ S : Finset (Fin r → ℤ), IsSubRootSet D S →
        ∃ D' : RootDatum r, D'.roots = S ∧ D'.coroots = S.image D.corootOf) := by
  intro r D
  refine ⟨by cases D; rfl, ?_, ?_⟩
  · intro α hα x y
    have h2 := D.pairing_two α hα
    generalize D.corootOf α = β at h2 ⊢
    refine ⟨?_, ?_, ?_⟩
    · funext i
      unfold rootReflect
      rw [pair_sub, h2]; ring
    · funext i
      unfold corootReflect
      rw [pair_sub', h2]; ring
    · unfold rootReflect corootReflect
      rw [pair_sub, pair_sub', pair_sub', h2]; ring
  · intro S ⟨h1, h2, h3⟩
    refine ⟨{ roots := S, coroots := S.image D.corootOf, corootOf := D.corootOf, rootOf := D.rootOf,
              corootOf_mem := fun α h => Finset.mem_image_of_mem _ h,
              rootOf_mem := ?_, left_inv := fun α h => D.left_inv α (h1 h),
              right_inv := ?_, pairing_two := fun α h => D.pairing_two α (h1 h),
              reflect_closed := h2, corootReflect_closed := ?_ }, rfl, rfl⟩
    · intro β hβ
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hβ
      rw [D.left_inv α (h1 hα)]; exact hα
    · intro β hβ
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hβ
      rw [D.left_inv α (h1 hα)]
    · intro α hα δ hδ
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hδ
      exact h3 α hα γ hγ

lemma rep (n m : ℕ) : leviQuotientDim n (List.replicate m 1) = n * n - m := by
  simp [leviQuotientDim]

lemma two_borel (n : ℕ) (h : 1 ≤ n) : 2 * borelEffDim n + 2 = n * (n+1) := by
  unfold borelEffDim
  have he := Nat.even_mul_succ_self n
  have : 2 ≤ n * (n+1) := by nlinarith
  obtain ⟨t, ht⟩ := he
  omega

lemma strict (n : ℕ) (h : 3 ≤ n) : borelEffDim n < n * n - n := by
  have := two_borel n (by omega)
  have h1 : n ≤ n * n := Nat.le_mul_self n
  have h2 : 3 * n ≤ n * n := Nat.mul_le_mul_right n h
  have : n * (n+1) = n*n + n := by ring
  omega

lemma part2 : (∀ p q : ℕ, 1 ≤ p → 1 ≤ q →
        leviQuotientDim (p + q) [p, q] ≤ borelEffDim (p + q)) ∧
      (∀ n : ℕ, 1 ≤ n →
        (leviQuotientDim n (List.replicate n 1) ≤ borelEffDim n ↔ n ≤ 2)) ∧
      (∀ n : ℕ, 3 ≤ n →
        2 * (leviQuotientDim n (List.replicate n 1) - borelEffDim n) = (n - 1) * (n - 2)) ∧
      (∀ k m : ℕ, 3 ≤ k → 1 ≤ m →
        borelEffDim (k * m) < leviQuotientDim (k * m) (List.replicate k m)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q hp hq
    have h := two_borel (p+q) (by omega)
    have e : leviQuotientDim (p + q) [p, q] = 2*p*q := by
      unfold leviQuotientDim
      simp
      have : (p+q)*(p+q) = 2*p*q + (p*p+q*q) := by ring
      omega
    rw [e]
    have : 4*p*q + 2 ≤ (p+q)*(p+q+1) := by
      zify at hp hq ⊢
      nlinarith [sq_nonneg ((p:ℤ)-q)]
    nlinarith
  · intro n hn
    rw [rep]
    constructor
    · intro h
      by_contra hc
      have := strict n (by omega)
      omega
    · intro h
      interval_cases n <;> decide
  · intro n hn
    rw [rep]
    have h1 := two_borel n (by omega)
    have h2 := strict n hn
    have h3 : n ≤ n * n := Nat.le_mul_self n
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n-3, by omega⟩
    have a : j + 3 - 1 = j + 2 := by omega
    have b : j + 3 - 2 = j + 1 := by omega
    rw [a, b]
    have : (j+3)*(j+3+1) = j*j+7*j+12 := by ring
    have : (j+3)*(j+3) = j*j+6*j+9 := by ring
    have : (j+2)*(j+1) = j*j+3*j+2 := by ring
    omega
  · intro k m hk hm
    have e : leviQuotientDim (k*m) (List.replicate k m) = k*m*(k*m) - k*(m*m) := by
      simp [leviQuotientDim]
    rw [e]
    have hkm : 1 ≤ k*m := Nat.mul_pos (by omega) hm
    have h := two_borel (k*m) hkm
    have key : k*m*(k*m+1) + 2*(k*(m*m)) ≤ 2 * (k*m*(k*m)) := by
      have h1 : 2*m+1 ≤ k*m := by
        have := Nat.mul_le_mul_right m hk
        omega
      have := Nat.mul_le_mul_left (k*m) h1
      nlinarith
    omega

section
variable {G : Type} [Group G] [Fintype G]

lemma assoc (f₁ f₂ f₃ : G → ℂ) : convMul (convMul f₁ f₂) f₃ = convMul f₁ (convMul f₂ f₃) := by
  funext g
  simp only [convMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  refine (Fintype.sum_equiv (Equiv.mulLeft y) _ _ (fun z => ?_)).symm
  simp [mul_assoc]

variable {H : Subgroup G}

lemma conv_inv (f₁ f₂ : HeckeSpace G H) (g : G) (h₁ h₂ : H) :
    convMul f₁.1 f₂.1 (h₁.1 * g * h₂.1) = convMul f₁.1 f₂.1 g := by
  unfold convMul
  refine (Fintype.sum_equiv (Equiv.mulLeft h₁.1) _ _ (fun y => ?_)).symm
  have a := f₁.2 y h₁ 1
  have b := f₂.2 (y⁻¹ * g) 1 h₂
  simp only [OneMemClass.coe_one, mul_one, one_mul] at a b
  simp only [Equiv.coe_mulLeft]
  rw [a, ← b]
  congr 2
  group

variable [DecidablePred (· ∈ H)]

lemma sumH (c : ℂ) : (∑ y : G, if y ∈ H then c else 0) = (Fintype.card H : ℂ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  exact (Fintype.card_of_subtype _ (fun x => by simp)).symm

lemma cardne : (Fintype.card H : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

lemma one_mul' (f : HeckeSpace G H) : convMul (heckeOneFn G H) f.1 = f.1 := by
  funext g
  have : ∀ y, heckeOneFn G H y * f.1 (y⁻¹ * g) = if y ∈ H then (Fintype.card H : ℂ)⁻¹ * f.1 g else 0 := by
    intro y
    unfold heckeOneFn
    split_ifs with h
    · have := f.2 g ⟨y⁻¹, H.inv_mem h⟩ 1
      simp at this
      rw [this]
    · simp
  unfold convMul
  rw [Finset.sum_congr rfl (fun y _ => this y), sumH, ← mul_assoc, mul_inv_cancel₀ cardne, one_mul]

lemma mul_one' (f : HeckeSpace G H) : convMul f.1 (heckeOneFn G H) = f.1 := by
  funext g
  unfold convMul
  have e : (∑ y : G, f.1 y * heckeOneFn G H (y⁻¹ * g)) = ∑ z : G, f.1 (g * z⁻¹) * heckeOneFn G H z := by
    refine (Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft g)) _ _ (fun z => ?_)).symm
    simp [mul_assoc]
  have : ∀ z, f.1 (g * z⁻¹) * heckeOneFn G H z = if z ∈ H then f.1 g * (Fintype.card H : ℂ)⁻¹ else 0 := by
    intro z
    unfold heckeOneFn
    split_ifs with h
    · have := f.2 g 1 ⟨z⁻¹, H.inv_mem h⟩
      simp at this
      rw [this]
    · simp
  rw [e, Finset.sum_congr rfl (fun y _ => this y), sumH, mul_left_comm, mul_inv_cancel₀ cardne, mul_one]

lemma act_mem (f : HeckeSpace G H) (φ : L2Space G H) (g : G) (h : H) :
    heckeAction f.1 φ.1 (g * h.1) = heckeAction f.1 φ.1 g := by
  unfold heckeAction
  refine Fintype.sum_equiv (Equiv.mulLeft h.1) _ _ (fun y => ?_)
  have a := f.2 y h 1
  simp only [OneMemClass.coe_one, mul_one] at a
  simp only [Equiv.coe_mulLeft, a, mul_assoc]

noncomputable def op (f : HeckeSpace G H) : EquivEnd G H where
  toFun φ := ⟨heckeAction f.1 φ.1, act_mem f φ⟩
  map_add' φ ψ g := by
    simp only [heckeAction, add_mul, Finset.sum_add_distrib]
  map_smul' c φ g := by
    simp only [heckeAction, Finset.mul_sum, mul_assoc]
  equivariant' x φ g := by
    simp only [heckeAction, leftTrans, mul_assoc]

noncomputable def e : L2Space G H := ⟨heckeOneFn G H, fun g h => by
  unfold heckeOneFn
  simp only [H.mul_mem_cancel_right h.2]⟩

lemma op_e (f : HeckeSpace G H) (g : G) : heckeAction f.1 (e (H := H)).1 g = f.1 g⁻¹ := by
  have : ∀ y, heckeOneFn G H (g * y) * f.1 y = heckeOneFn G H (g*y) * f.1 g⁻¹ := by
    intro y
    unfold heckeOneFn
    split_ifs with h
    · have := f.2 g⁻¹ 1 ⟨g*y, h⟩
      simp at this
      rw [this]
    · simp
  show (∑ y : G, heckeOneFn G H (g * y) * f.1 y) = _
  rw [Finset.sum_congr rfl (fun y _ => this y), ← Finset.sum_mul]
  have : (∑ y : G, heckeOneFn G H (g*y)) = ∑ z : G, heckeOneFn G H z :=
    Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  rw [this]
  unfold heckeOneFn
  rw [sumH, mul_inv_cancel₀ cardne, one_mul]

lemma comb (c : G → ℂ) (s : Finset G) (g h : G) (k : H) :
    (∑ x ∈ s, c x * (e (H := H)).1 (x⁻¹ * (g * k.1))) = ∑ x ∈ s, c x * (e (H := H)).1 (x⁻¹ * g) := by
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← mul_assoc, (e (H := H)).2]

lemma lin (E : EquivEnd G H) (c : G → ℂ) (s : Finset G) :
    ∀ (φ : L2Space G H), (∀ g, φ.1 g = ∑ x ∈ s, c x * (e (H := H)).1 (x⁻¹ * g)) →
    ∀ g, (E.toFun φ).1 g = ∑ x ∈ s, c x * (E.toFun e).1 (x⁻¹ * g) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro φ hφ g
    have h := E.map_smul' 0 φ g
    rw [zero_mul] at h
    rw [Finset.sum_empty, ← h]
    refine congrArg (fun ψ => (E.toFun ψ).1 g) (Subtype.ext ?_)
    funext x
    simp [hφ x]
  | insert a s ha ih =>
    intro φ hφ g
    let t : L2Space G H := ⟨leftTrans a (e (H := H)).1, fun y h => by
      dsimp only [leftTrans]; rw [← mul_assoc, (e (H := H)).2 (a⁻¹ * y) h]⟩
    let u : L2Space G H := ⟨fun x => c a * t.1 x, fun x h => by
      dsimp only; rw [t.2 x h]⟩
    let v : L2Space G H := ⟨fun y => ∑ x ∈ s, c x * (e (H := H)).1 (x⁻¹ * y), fun y k => comb c s y y k⟩
    have h1 := E.map_add' u v g
    have h2 := E.map_smul' (c a) t g
    have h3 : (E.toFun t).1 g = (E.toFun e).1 (a⁻¹ * g) := E.equivariant' a e g
    have h4 := ih v (fun _ => rfl) g
    rw [Finset.sum_insert ha, ← h3, ← h2, ← h4, ← h1]
    refine congrArg (fun ψ => (E.toFun ψ).1 g) (Subtype.ext ?_)
    funext x
    rw [hφ x, Finset.sum_insert ha]
    rfl

lemma decomp (φ : L2Space G H) (g : G) : φ.1 g = ∑ x : G, φ.1 x * (e (H := H)).1 (x⁻¹ * g) := by
  have : (∑ x : G, φ.1 x * (e (H := H)).1 (x⁻¹ * g)) = ∑ z : G, φ.1 (g * z⁻¹) * heckeOneFn G H z := by
    refine (Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft g)) _ _ (fun z => ?_)).symm
    show _ = φ.1 (g * z⁻¹) * heckeOneFn G H ((g * z⁻¹)⁻¹ * g)
    simp [mul_assoc]
  have k : ∀ z, φ.1 (g * z⁻¹) * heckeOneFn G H z = if z ∈ H then φ.1 g * (Fintype.card H : ℂ)⁻¹ else 0 := by
    intro z
    unfold heckeOneFn
    split_ifs with h
    · rw [φ.2 g ⟨z⁻¹, H.inv_mem h⟩]
    · simp
  rw [this, Finset.sum_congr rfl (fun y _ => k y), sumH, mul_left_comm, mul_inv_cancel₀ cardne, mul_one]

lemma bij : Function.Bijective (op (G := G) (H := H)) := by
  constructor
  · intro a b hab
    apply Subtype.ext
    funext g
    have h1 := op_e a g⁻¹
    have h2 := op_e b g⁻¹
    rw [inv_inv] at h1 h2
    rw [← h1, ← h2]
    exact congrArg (fun E : EquivEnd G H => (E.toFun e).1 g⁻¹) hab
  · intro E
    let F : L2Space G H := E.toFun e
    have left : ∀ (h : H) (y : G), F.1 (h.1 * y) = F.1 y := by
      intro h y
      have q := E.equivariant' h.1⁻¹ e y
      have r : (E.toFun e).1 (h.1⁻¹⁻¹ * y) = F.1 (h.1 * y) := by
        show (E.toFun e).1 (h.1⁻¹⁻¹ * y) = (E.toFun e).1 (h.1 * y)
        rw [inv_inv]
      refine r.symm.trans (q.symm.trans (congrArg (fun ψ => (E.toFun ψ).1 y) (Subtype.ext ?_)))
      funext z
      show heckeOneFn G H (h.1⁻¹⁻¹ * z) = heckeOneFn G H z
      unfold heckeOneFn
      simp only [inv_inv, H.mul_mem_cancel_left h.2]
    let f : HeckeSpace G H := ⟨fun y => F.1 y⁻¹, fun g h₁ h₂ => by
      show F.1 (h₁.1 * g * h₂.1)⁻¹ = F.1 g⁻¹
      rw [mul_inv_rev, mul_inv_rev]
      have a := left h₂⁻¹ (g⁻¹ * h₁.1⁻¹)
      have b := F.2 g⁻¹ h₁⁻¹
      simp only [InvMemClass.coe_inv] at a b
      rw [a, b]⟩
    refine ⟨f, ?_⟩
    have key : ∀ φ, (op f).toFun φ = E.toFun φ := by
      intro φ
      apply Subtype.ext
      funext g
      rw [lin E φ.1 Finset.univ φ (decomp φ) g]
      show (∑ y : G, φ.1 (g * y) * F.1 y⁻¹) = ∑ x : G, φ.1 x * F.1 (x⁻¹ * g)
      refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun y => ?_)
      simp [mul_assoc]
    have ext' : ∀ A B : EquivEnd G H, A.toFun = B.toFun → A = B := by
      intro A B h; cases A; cases B; cases h; rfl
    exact ext' _ _ (funext key)

lemma opmul (f₁ f₂ : HeckeSpace G H) (φ : L2Space G H) (g : G) :
    heckeAction (convMul f₁.1 f₂.1) φ.1 g = ((op f₁).toFun ((op f₂).toFun φ)).1 g := by
  show _ = ∑ y : G, (∑ z : G, φ.1 (g * y * z) * f₂.1 z) * f₁.1 y
  simp only [heckeAction, convMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  refine (Fintype.sum_equiv (Equiv.mulLeft y) _ _ (fun z => ?_)).symm
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, mul_assoc]
  ring

omit [DecidablePred (· ∈ H)] in
lemma gelfand (hg : ∀ g : G, ∃ h₁ h₂ : H, g⁻¹ = h₁.1 * g * h₂.1) : IsSphericalPair G H := by
  intro f₁ f₂
  have inv : ∀ (f : HeckeSpace G H) g, f.1 g⁻¹ = f.1 g := by
    intro f g
    obtain ⟨a, b, h⟩ := hg g
    rw [h, f.2]
  funext g
  have : convMul f₁.1 f₂.1 g = convMul f₂.1 f₁.1 g⁻¹ := by
    unfold convMul
    refine (Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun y => ?_)).symm
    simp only [Equiv.coe_mulLeft]
    have a : f₂.1 y = f₂.1 ((g*y)⁻¹ * g) := by
      rw [← inv f₂ y]; congr 1; group
    have b : f₁.1 (y⁻¹ * g⁻¹) = f₁.1 (g*y) := by
      rw [← inv f₁ (g*y), mul_inv_rev]
    rw [a, b, mul_comm]
  rw [this]
  obtain ⟨a, b, h⟩ := hg g
  rw [h, conv_inv]

end

lemma botiff (G : Type) [Group G] [Fintype G] :
    IsSphericalPair G ⊥ ↔ ∀ a b : G, a * b = b * a := by
  classical
  constructor
  · intro h a b
    have inv : ∀ (f : G → ℂ) (g : G) (h₁ h₂ : (⊥ : Subgroup G)), f (h₁.1 * g * h₂.1) = f g := by
      intro f g h₁ h₂
      rw [Subgroup.mem_bot.1 h₁.2, Subgroup.mem_bot.1 h₂.2, one_mul, mul_one]
    have d : ∀ a b g : G, convMul (Pi.single a 1) (Pi.single b 1) g = if a⁻¹ * g = b then (1:ℂ) else 0 := by
      intro a b g
      unfold convMul
      rw [Finset.sum_eq_single a]
      · simp [Pi.single_apply]
      · intro y _ hy; simp [hy]
      · simp
    have := congrFun (h ⟨Pi.single a 1, inv _⟩ ⟨Pi.single b 1, inv _⟩) (a*b)
    simp only [d, inv_mul_cancel_left, if_true] at this
    split_ifs at this with hc
    · rw [inv_mul_eq_iff_eq_mul] at hc; exact hc
    · exact absurd this one_ne_zero
  · intro h f₁ f₂
    funext g
    unfold convMul
    refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft g)) _ _ (fun y => ?_)
    show _ = f₂.1 (g * y⁻¹) * f₁.1 ((g * y⁻¹)⁻¹ * g)
    have a : (g * y⁻¹)⁻¹ * g = y := by group
    rw [a, h g y⁻¹, mul_comm]

end OMA_H_S

open OMA.S_mo_501111 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_501111.main := by
  refine ⟨part1, part2, ?_, ?_, ?_⟩
  · intro G _ _ H _
    refine ⟨fun f₁ f₂ g h₁ h₂ => conv_inv f₁ f₂ g h₁ h₂, assoc,
      fun f => ⟨one_mul' f, mul_one' f⟩,
      ⟨Equiv.ofBijective op bij, fun f φ g => rfl, fun f₁ f₂ φ g => opmul f₁ f₂ φ g⟩,
      gelfand, botiff G⟩
  · rw [botiff]
    decide
  · apply gelfand
    intro g
    have : ∀ g : Equiv.Perm (Fin 3), ∃ a b : Equiv.Perm (Fin 3), a 0 = 0 ∧ b 0 = 0 ∧ g⁻¹ = a*g*b := by
      decide
    obtain ⟨a, b, ha, hb, h⟩ := this g
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩

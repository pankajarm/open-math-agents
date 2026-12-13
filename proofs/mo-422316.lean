import OMAStatements.S_mo_422316
import Mathlib.Tactic

namespace W17P422316
open OMA.S_mo_422316

section
variable {V : Type} [AddCommGroup V] {U : Type} [CommGroup U] {B : V → V → U}

lemma b0l (hB : IsBimult B) (w : V) : B 0 w = 1 := by
  have h := hB.1 0 0 w
  rw [add_zero] at h
  have : B 0 w * B 0 w = B 0 w * 1 := by rw [mul_one]; exact h.symm
  exact mul_left_cancel this

lemma bl0 (hB : IsBimult B) (v : V) : B v 0 = 1 := by
  have h := hB.2 v 0 0
  rw [add_zero] at h
  have : B v 0 * B v 0 = B v 0 * 1 := by rw [mul_one]; exact h.symm
  exact mul_left_cancel this

lemma bnegl (hB : IsBimult B) (v w : V) : B (-v) w = (B v w)⁻¹ := by
  have h := hB.1 v (-v) w
  rw [add_neg_cancel, b0l hB] at h
  exact eq_inv_of_mul_eq_one_right h.symm

lemma bnegr (hB : IsBimult B) (v w : V) : B v (-w) = (B v w)⁻¹ := by
  have h := hB.2 v w (-w)
  rw [add_neg_cancel, bl0 hB] at h
  exact eq_inv_of_mul_eq_one_right h.symm

lemma alt_add_left (hB : IsBimult B) (x₁ x₂ y : V) :
    altForm B (x₁ + x₂) y = altForm B x₁ y * altForm B x₂ y := by
  simp only [altForm, hB.1, hB.2]
  apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv, ofMul_one]; abel

lemma alt_add_right (hB : IsBimult B) (x y₁ y₂ : V) :
    altForm B x (y₁ + y₂) = altForm B x y₁ * altForm B x y₂ := by
  simp only [altForm, hB.1, hB.2]
  apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv, ofMul_one]; abel

lemma alt_neg_left (hB : IsBimult B) (x y : V) :
    altForm B (-x) y = (altForm B x y)⁻¹ := by
  simp only [altForm, bnegl hB, bnegr hB]
  apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv, ofMul_one]; abel

lemma alt_swap (x y : V) : altForm B y x = (altForm B x y)⁻¹ := by
  simp only [altForm]
  apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv, ofMul_one]; abel

lemma alt_self (x : V) : altForm B x x = 1 := by
  simp only [altForm, mul_inv_cancel]

lemma sym_of_alt {x y : V} (h : altForm B x y = 1) : B y x = B x y := by
  simp only [altForm] at h
  exact (mul_inv_eq_one.mp h).symm

lemma comm_eq (hB : IsBimult B) (c₁ c₂ : U) (x y : V) :
    thetaComm B (c₁, x) (c₂, y) = (altForm B x y, 0) := by
  simp only [thetaComm, thetaMul, thetaInv]
  refine Prod.ext ?_ ?_
  · simp only [altForm, hB.1, hB.2, bnegl hB, bnegr hB]
    apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv, ofMul_one]; abel
  · simp only
    abel

lemma cd_eq (hB : IsBimult B) (c : U) (x y v : V) :
    cartierDescent B (fun w => c * B w y) x y v = altForm B x y := by
  simp only [cartierDescent, altForm, hB.1]
  apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv, ofMul_one]; abel

lemma cd_eq' (hB : IsBimult B) (x y : V) :
    cartierDescent B (fun v => B v y) x y 0 = altForm B x y := by
  simp only [cartierDescent, altForm, zero_add, b0l hB, mul_one]

end

lemma part1 (V : Type) [AddCommGroup V] (U : Type) [CommGroup U]
    (Λ : V → Prop) (B : V → V → U) (q : V → U) (hB : IsBimult B)
    (hq : ∀ l₁ l₂, Λ l₁ → Λ l₂ → q (l₁ + l₂) = q l₁ * q l₂ * B l₂ l₁) :
    IsFactorOfAutomorphy Λ (ahFactor B q) ∧
      (∀ l₁ l₂, Λ l₁ → Λ l₂ → altForm B l₁ l₂ = 1) ∧
      IsLattice (inKernelLattice Λ B) ∧
      (∀ x : V,
        IsBundleIso Λ (ahFactor B q) (translateFactor x (ahFactor B q)) (fun v => B v x) ↔
          inKernelLattice Λ B x) := by
  have hsym : ∀ l₁ l₂, Λ l₁ → Λ l₂ → altForm B l₁ l₂ = 1 := by
    intro l₁ l₂ h₁ h₂
    have e1 := hq l₁ l₂ h₁ h₂
    have e2 := hq l₂ l₁ h₂ h₁
    rw [add_comm] at e2
    rw [e2, mul_comm (q l₂) (q l₁)] at e1
    have : B l₁ l₂ = B l₂ l₁ := mul_left_cancel e1
    simp only [altForm, this, mul_inv_cancel]
  refine ⟨?_, hsym, ?_, ?_⟩
  · intro l₁ l₂ v h₁ h₂
    simp only [ahFactor]
    rw [hq l₁ l₂ h₁ h₂, hB.2, hB.1]
    apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv, ofMul_one]; abel
  · refine ⟨?_, ?_, ?_⟩
    · intro l _
      simp only [altForm, b0l hB, bl0 hB, inv_one, one_mul]
    · intro x y hx hy l hl
      rw [alt_add_left hB, hx l hl, hy l hl, one_mul]
    · intro x hx l hl
      rw [alt_neg_left hB, hx l hl, inv_one]
  · intro x
    constructor
    · intro h l hl
      have e := h l 0 hl
      simp only [ahFactor, translateFactor, zero_add, b0l hB, mul_one] at e
      have e2 : altForm B x l = (q l * B x l) * (B l x * q l)⁻¹ := by
        simp only [altForm]
        apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv, ofMul_one]; abel
      rw [e2, e, mul_inv_cancel]
    · intro hx l v hl
      have e2 : B (v + l) x * ahFactor B q l v =
          translateFactor x (ahFactor B q) l v * B v x * (altForm B x l)⁻¹ := by
        simp only [ahFactor, translateFactor, altForm, hB.1, hB.2]
        apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv, ofMul_one]; abel
      rw [e2, hx l hl, inv_one, mul_one]


lemma part2 (V : Type) [AddCommGroup V] (U : Type) [CommGroup U]
    (Λ : V → Prop) (B : V → V → U) (q : V → U) (hB : IsBimult B)
    (hq : ∀ l₁ l₂, Λ l₁ → Λ l₂ → q (l₁ + l₂) = q l₁ * q l₂ * B l₂ l₁) :
      (∀ c₁ c₂ x₁ x₂ v,
        (c₂ * B (v + x₁) x₂) * (c₁ * B v x₁) =
          (thetaMul B (c₁, x₁) (c₂, x₂)).1 * B v (thetaMul B (c₁, x₁) (c₂, x₂)).2) ∧
      (∀ g₁ g₂ g₃, thetaMul B (thetaMul B g₁ g₂) g₃ = thetaMul B g₁ (thetaMul B g₂ g₃)) ∧
      (∀ g, thetaMul B (1, 0) g = g ∧ thetaMul B g (1, 0) = g) ∧
      (∀ g, thetaMul B g (thetaInv B g) = (1, 0) ∧ thetaMul B (thetaInv B g) g = (1, 0)) ∧
      (∀ l₁ l₂, Λ l₁ → Λ l₂ →
        thetaMul B (q l₁, l₁) (q l₂, l₂) = (q (l₁ + l₂), l₁ + l₂)) ∧
      (∀ l c x, Λ l → inKernelLattice Λ B x →
        thetaMul B (q l, l) (c, x) = thetaMul B (c, x) (q l, l)) ∧
      (∀ c₁ c₂ x y, thetaComm B (c₁, x) (c₂, y) = (altForm B x y, 0)) ∧
      (∀ x y l₁ l₂, inKernelLattice Λ B x → inKernelLattice Λ B y → Λ l₁ → Λ l₂ →
        altForm B (x + l₁) (y + l₂) = altForm B x y) ∧
      (∀ x y, altForm B x x = 1 ∧ altForm B y x = (altForm B x y)⁻¹) ∧
      (∀ x₁ x₂ y, altForm B (x₁ + x₂) y = altForm B x₁ y * altForm B x₂ y) ∧
      (∀ x y₁ y₂, altForm B x (y₁ + y₂) = altForm B x y₁ * altForm B x y₂) := by
  have hsym := (part1 V U Λ B q hB hq).2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c₁ c₂ x₁ x₂ v
    simp only [thetaMul, hB.1, hB.2]
    apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv]; abel
  · rintro ⟨c₁, x₁⟩ ⟨c₂, x₂⟩ ⟨c₃, x₃⟩
    simp only [thetaMul]
    refine Prod.ext ?_ ?_
    · simp only [hB.1, hB.2]
      apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv]; abel
    · simp only [add_assoc]
  · rintro ⟨c, x⟩
    simp only [thetaMul, b0l hB, bl0 hB, one_mul, mul_one, zero_add, add_zero, and_self]
  · rintro ⟨c, x⟩
    simp only [thetaMul, thetaInv]
    constructor
    · refine Prod.ext ?_ ?_
      · simp only [bnegr hB]
        apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv, ofMul_one]; abel
      · simp only [add_neg_cancel]
    · refine Prod.ext ?_ ?_
      · simp only [bnegl hB]
        apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv, ofMul_one]; abel
      · simp only [neg_add_cancel]
  · intro l₁ l₂ h₁ h₂
    simp only [thetaMul, hq l₁ l₂ h₁ h₂, sym_of_alt (hsym l₁ l₂ h₁ h₂)]
  · intro l c x hl hx
    simp only [thetaMul, sym_of_alt (hx l hl), add_comm l x]
    refine Prod.ext ?_ rfl
    simp only
    apply Additive.ofMul.injective; simp only [ofMul_mul]; abel
  · intro c₁ c₂ x y
    exact comm_eq hB c₁ c₂ x y
  · intro x y l₁ l₂ hx hy h₁ h₂
    rw [alt_add_left hB, alt_add_right hB, alt_add_right hB, hx l₂ h₂, alt_swap y l₁,
      hy l₁ h₁, hsym l₁ l₂ h₁ h₂]
    simp
  · intro x y
    exact ⟨alt_self x, alt_swap x y⟩
  · intro x₁ x₂ y
    exact alt_add_left hB x₁ x₂ y
  · intro x y₁ y₂
    exact alt_add_right hB x y₁ y₂


lemma part3 (V : Type) [AddCommGroup V] (U : Type) [CommGroup U]
    (Λ : V → Prop) (B : V → V → U) (hB : IsBimult B) :
      (∀ y, inKernelLattice Λ B y →
        IsBundleIso Λ (fun _ _ => 1) (fun l _ => B y l) (fun v => B v y) ∧
        ∀ c x v,
          cartierDescent B (fun w => c * B w y) x y v = (thetaComm B (1, x) (1, y)).1 ∧
          cartierDescent B (fun w => c * B w y) x y v = altForm B x y) ∧
      (∀ x₁ x₂,
        (∀ y, inKernelLattice Λ B y →
          cartierDescent B (fun v => B v y) x₁ y 0 = cartierDescent B (fun v => B v y) x₂ y 0) ↔
        (∀ y, inKernelLattice Λ B y →
          (thetaComm B (1, x₁) (1, y)).1 = (thetaComm B (1, x₂) (1, y)).1)) ∧
      (∀ x,
        (∀ y, inKernelLattice Λ B y → cartierDescent B (fun v => B v y) x y 0 = 1) ↔
        (∀ g₂ : U × V, inKernelLattice Λ B g₂.2 → thetaComm B (1, x) g₂ = (1, 0))) ∧
      (∀ (n : ℕ),
        IsBimult (fun v w => (B v w) ^ n) ∧
        ∀ x y, altForm (fun v w => (B v w) ^ n) x y = (altForm B x y) ^ n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    refine ⟨?_, ?_⟩
    · intro l v hl
      simp only [hB.1, mul_one, sym_of_alt (hy l hl)]
      exact mul_comm _ _
    · intro c x v
      rw [cd_eq hB, comm_eq hB]
      exact ⟨rfl, rfl⟩
  · intro x₁ x₂
    simp only [cd_eq' hB, comm_eq hB]
  · intro x
    constructor
    · rintro h ⟨c, y⟩ hy
      rw [comm_eq hB, ← cd_eq' hB, h y hy]
    · intro h y hy
      have := h (1, y) hy
      rw [comm_eq hB] at this
      rw [cd_eq' hB]
      exact congrArg Prod.fst this
  · intro n
    refine ⟨⟨fun v₁ v₂ w => by simp only [hB.1, mul_pow],
      fun v w₁ w₂ => by simp only [hB.2, mul_pow]⟩, ?_⟩
    intro x y
    simp only [altForm, mul_pow, inv_pow]

lemma part4 (d : ℕ) :
      let Λd : ℤ × ℤ → Prop := fun v => (d : ℤ) ∣ v.1 ∧ (d : ℤ) ∣ v.2
      IsLattice Λd ∧
      IsBimult (stdB d) ∧
      (∀ l₁ l₂, Λd l₁ → Λd l₂ →
        (1 : Multiplicative (ZMod d)) = 1 * 1 * stdB d l₂ l₁) ∧
      (∀ x, inKernelLattice Λd (stdB d) x) ∧
      (∀ x, (∀ y, cartierDescent (stdB d) (fun v => stdB d v y) x y (0, 0) = 1) ↔ Λd x) ∧
      (∀ x, (∀ y, (thetaComm (stdB d) (1, x) (1, y)).1 = 1) ↔ Λd x) ∧
      (∀ χ : ℤ × ℤ → Multiplicative (ZMod d),
        (∀ v w, χ (v + w) = χ v * χ w) →
        ∃ x : ℤ × ℤ, ∀ y : ℤ × ℤ,
          cartierDescent (stdB d) (fun v => stdB d v y) x y (0, 0) = χ y ∧
          (thetaComm (stdB d) (1, x) (1, y)).1 = χ y) := by
  intro Λd
  have hB : IsBimult (stdB d) := by
    refine ⟨fun v₁ v₂ w => ?_, fun v w₁ w₂ => ?_⟩
    · simp only [stdB, Prod.fst_add, add_mul, Int.cast_add, ofAdd_add]
    · simp only [stdB, Prod.snd_add, mul_add, Int.cast_add, ofAdd_add]
  have halt : ∀ x y : ℤ × ℤ, altForm (stdB d) x y =
      Multiplicative.ofAdd (((x.1 * y.2 : ℤ) : ZMod d) - ((y.1 * x.2 : ℤ) : ZMod d)) := by
    intro x y
    simp only [altForm, stdB, ofAdd_sub, div_eq_mul_inv]
  have hz : ∀ m : ℤ, (d : ℤ) ∣ m → ((m : ℤ) : ZMod d) = 0 :=
    fun m hm => (ZMod.intCast_zmod_eq_zero_iff_dvd m d).2 hm
  have hcd : ∀ x y : ℤ × ℤ, cartierDescent (stdB d) (fun v => stdB d v y) x y (0, 0) =
      altForm (stdB d) x y := fun x y => cd_eq' hB x y
  have htc : ∀ x y : ℤ × ℤ, (thetaComm (stdB d) (1, x) (1, y)).1 = altForm (stdB d) x y :=
    fun x y => by rw [comm_eq hB]
  have hker : ∀ x, (∀ y, altForm (stdB d) x y = 1) ↔ Λd x := by
    intro x
    constructor
    · intro h
      have h1 := h (0, 1)
      have h2 := h (1, 0)
      rw [halt] at h1 h2
      simp only [mul_one, mul_zero, zero_mul, one_mul, Int.cast_zero, sub_zero, zero_sub,
        ofAdd_eq_one, neg_eq_zero] at h1 h2
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h2⟩
    · rintro ⟨h1, h2⟩ y
      rw [halt, hz _ (dvd_mul_of_dvd_left h1 _), hz _ (dvd_mul_of_dvd_right h2 _), sub_zero,
        ofAdd_zero]
  refine ⟨?_, hB, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨dvd_zero _, dvd_zero _⟩, fun x y hx hy => ⟨dvd_add hx.1 hy.1, dvd_add hx.2 hy.2⟩,
      fun x hx => ⟨(dvd_neg).2 hx.1, (dvd_neg).2 hx.2⟩⟩
  · intro l₁ l₂ h₁ h₂
    simp only [stdB, hz _ (dvd_mul_of_dvd_left h₂.1 _), ofAdd_zero, one_mul]
  · intro x l hl
    rw [halt, hz _ (dvd_mul_of_dvd_right hl.2 _), hz _ (dvd_mul_of_dvd_left hl.1 _), sub_zero,
      ofAdd_zero]
  · intro x
    simp only [hcd]
    exact hker x
  · intro x
    simp only [htc]
    exact hker x
  · intro χ hχ
    let ψ : ℤ × ℤ →+ ZMod d := AddMonoidHom.mk' (fun v => Multiplicative.toAdd (χ v))
      (fun v w => by simp only [hχ, toAdd_mul])
    obtain ⟨m₁, hm₁⟩ := ZMod.intCast_surjective (ψ (0, 1))
    obtain ⟨m₂, hm₂⟩ := ZMod.intCast_surjective (-ψ (1, 0))
    refine ⟨(m₁, m₂), fun y => ?_⟩
    have key : altForm (stdB d) (m₁, m₂) y = χ y := by
      rw [halt]
      have hy : y = y.1 • ((1 : ℤ), (0 : ℤ)) + y.2 • ((0 : ℤ), (1 : ℤ)) := by
        ext <;> simp
      have hψ : ψ y = (y.1 : ZMod d) * ψ (1, 0) + (y.2 : ZMod d) * ψ (0, 1) := by
        conv_lhs => rw [hy]
        rw [map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
      have hχy : χ y = Multiplicative.ofAdd (ψ y) := rfl
      rw [hχy, hψ]
      congr 1
      simp only [Int.cast_mul, hm₁, hm₂]
      ring
    exact ⟨(hcd _ _).trans key, (htc _ _).trans key⟩

end W17P422316

open W17P422316 OMA.S_mo_422316 in
theorem OMA.solution : type_of% @OMA.S_mo_422316.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ U _ Λ B q hB hq
    exact part1 V U Λ B q hB hq
  · intro V _ U _ Λ B q hB hq
    exact part2 V U Λ B q hB hq
  · intro V _ U _ Λ B hB
    exact part3 V U Λ B hB
  · intro d
    exact part4 d

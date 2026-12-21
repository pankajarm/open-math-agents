import OMAStatements.S_mo_59017
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_59017

namespace OMA.X59017

section

variable {Γ : Type*} [Group Γ]
variable {V : Type*} [AddCommGroup V] [DistribMulAction Γ V]
variable {W : Type*} [AddCommGroup W] [DistribMulAction Γ W]
variable {U : Type*} [AddCommGroup U] [DistribMulAction Γ U]

def bh (B : EquivPairing Γ V W U) : V →+ W →+ U :=
  AddMonoidHom.mk' (fun v => AddMonoidHom.mk' (B.toFun v) (B.map_add_right v))
    (fun a b => by ext w; simp [B.map_add_left])

theorem bh_eq (B : EquivPairing Γ V W U) (v : V) (w : W) : B.toFun v w = bh B v w := rfl

theorem bh_smul (B : EquivPairing Γ V W U) (g : Γ) (v : V) (w : W) :
    bh B (g • v) (g • w) = g • bh B v w := B.map_smul g v w

theorem eqc {M : Type*} [AddCommGroup M] {A B E : M} (n : ℤ) (h : E = 0)
    (k : A - B = n • E) : A = B := by
  rw [← sub_eq_zero, k, h, smul_zero]

theorem q1 (v : V) (g h : Γ) : d1 (d0 v) g h = 0 := by
  simp only [d1, d0, smul_sub, mul_smul]; abel

theorem q2 (u : Γ → V) (g h k : Γ) : d2 (d1 u) g h k = 0 := by
  simp only [d2, d1, smul_sub, smul_add, mul_smul, mul_assoc]; abel

theorem cupZ (B : EquivPairing Γ V W U) (x : Γ → V) (u : Γ → W)
    (hx : IsZ1 x) (hu : IsZ1 u) : IsZ2 (cup1 B x u) := by
  intro g h k
  have e1 : x (g * h) = g • x h + x g := by
    have := hx g h; simp only [d1] at this
    exact eqc (-1) this (by abel)
  have e2 : u (h * k) = h • u k + u h := by
    have := hu h k; simp only [d1] at this
    exact eqc (-1) this (by abel)
  simp only [d2, cup1, bh_eq, e1, e2, ← bh_smul, smul_add, mul_smul, map_add,
    AddMonoidHom.add_apply]
  abel

theorem z1c_d0c (J : Type*) (P : J → Subgroup Γ) (v : V) : IsZ1c P (d0c J v) := by
  refine ⟨fun g h => q1 v g h, fun j p => ?_⟩
  simp [d1c, d0c, d0]

theorem z2c_d1c {J : Type*} (P : J → Subgroup Γ) (x : (Γ → V) × (J → V)) :
    IsZ2c P (d1c P x) := by
  refine ⟨fun g h k => q2 x.1 g h k, fun j p q => ?_⟩
  simp only [d2c, d1c, d1, smul_sub, smul_add, mul_smul, Subgroup.coe_mul]
  abel

theorem part2 {J : Type*} (P : J → Subgroup Γ) (c : J → V)
    (hc : ∀ (j : J) (p : P j), p.1 • c j = c j) :
    IsZ1c P ((fun _ : Γ => (0 : V)), c) ∧
      (IsB1c ((fun _ : Γ => (0 : V)), c) ↔ ∃ v : V, (∀ g : Γ, g • v = v) ∧ ∀ j : J, c j = v) := by
  refine ⟨⟨fun g h => ?_, fun j p => ?_⟩, ?_⟩
  · simp [d1c, d1]
  · simp [d1c, hc]
  · constructor
    · rintro ⟨v, h1, h2⟩
      refine ⟨v, fun g => ?_, h2⟩
      have := h1 g
      simp only [d0c, d0] at this
      exact (sub_eq_zero.mp this.symm)
    · rintro ⟨v, h1, h2⟩
      refine ⟨v, fun g => ?_, h2⟩
      simp [d0c, d0, h1]

theorem part3 {J : Type*} (P : J → Subgroup Γ) (x : (Γ → V) × (J → V)) (hx : IsZ1c P x) :
    (IsB1 x.1 ↔ ∃ c : J → V, (∀ (j : J) (p : P j), p.1 • c j = c j) ∧
        IsB1c (x.1, fun j => x.2 j - c j)) := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨fun j => x.2 j - v, fun j p => ?_, v, fun g => ?_, fun j => ?_⟩
    · have h := hx.2 j p
      simp only [d1c, hv, d0] at h
      show p.1 • (x.2 j - v) = x.2 j - v
      rw [smul_sub]
      exact eqc (-1) h (by abel)
    · simp [d0c, hv]
    · simp [d0c]
  · rintro ⟨c, -, v, hv, -⟩
    exact ⟨v, fun g => by simpa [d0c] using hv g⟩

theorem part4 {J : Type*} (P : J → Subgroup Γ) (u : Γ → V) (hu : IsZ1 u) :
    ((∃ v : J → V, IsZ1c P (u, v)) ↔ IsZ1p P u) := by
  constructor
  · rintro ⟨v, -, h2⟩
    refine ⟨hu, fun j => ⟨v j, fun p => ?_⟩⟩
    have := h2 j p
    simp only [d1c] at this
    exact sub_eq_zero.mp this
  · rintro ⟨-, h2⟩
    choose v hv using h2
    refine ⟨v, fun g h => hu g h, fun j p => ?_⟩
    simp [d1c, hv]

theorem part5a {J : Type*} (P : J → Subgroup Γ) (α : (j : J) → P j → V)
    (hα : ∀ (j : J) (p q : P j), p.1 • α j q - α j (p * q) + α j p = 0) :
    IsZ2c P ((fun (_ _ : Γ) => (0 : V)), α) ∧
        (IsB2c P ((fun (_ _ : Γ) => (0 : V)), α) ↔
          ∃ u : Γ → V, IsZ1 u ∧ ∀ j : J, ∃ v : V, ∀ p : P j, u p.1 - α j p = p.1 • v - v) := by
  refine ⟨⟨fun g h k => ?_, fun j p q => ?_⟩, ?_⟩
  · simp [d2c, d2]
  · simp [d2c, hα]
  · constructor
    · rintro ⟨x, h1, h2⟩
      refine ⟨x.1, fun g h => (h1 g h).symm, fun j => ⟨x.2 j, fun p => ?_⟩⟩
      have := h2 j p
      dsimp only [d1c] at this
      rw [this]; abel
    · rintro ⟨u, hu, h2⟩
      choose v hv using h2
      refine ⟨(u, v), fun g h => (hu g h).symm, fun j p => ?_⟩
      simp only [d1c]
      rw [← hv j p]; abel

theorem part5b {J : Type*} (P : J → Subgroup Γ) (y : (Γ → Γ → V) × ((j : J) → P j → V))
    (hy : IsZ2c P y) :
    (IsB2 y.1 ↔
          ∃ α : (j : J) → P j → V,
            (∀ (j : J) (p q : P j), p.1 • α j q - α j (p * q) + α j p = 0) ∧
            IsB2c P (y.1, fun j p => y.2 j p - α j p)) := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨fun j p => y.2 j p - u p.1, fun j p q => ?_, (u, fun _ => 0), fun g h => ?_,
      fun j p => ?_⟩
    · have h := hy.2 j p q
      simp only [d2c, hu, d1, Subgroup.coe_mul] at h
      simp only [smul_sub, Subgroup.coe_mul]
      exact eqc (-1) h (by abel)
    · simp [d1c, hu]
    · simp [d1c]
  · rintro ⟨α, -, x, h1, -⟩
    exact ⟨x.1, fun g h => by simpa [d1c] using h1 g h⟩

theorem part6 (J : Type) [DecidableEq J] (j₁ j₂ : J) (hj : j₁ ≠ j₂)
    (P : J → Subgroup Γ) (v₀ : V) (hv : v₀ ≠ 0) (htriv : ∀ (g : Γ) (v : V), g • v = v) :
    ∃ x : (Γ → V) × (J → V), IsZ1c P x ∧ ¬ IsB1c x ∧ IsB1 x.1 := by
  refine ⟨((fun _ => 0), Pi.single j₁ v₀), ⟨fun g h => ?_, fun j p => ?_⟩, ?_, ⟨0, fun g => ?_⟩⟩
  · simp [d1c, d1]
  · simp [d1c, htriv]
  · rintro ⟨v, -, h2⟩
    have a := h2 j₁
    have b := h2 j₂
    simp only [d0c, Pi.single_eq_same] at a
    simp only [d0c, Pi.single_eq_of_ne hj.symm] at b
    exact hv (a.trans b.symm)
  · simp [d0]

theorem part7c {J : Type*} (P : J → Subgroup Γ) (B : EquivPairing Γ V W U)
    (x : (Γ → V) × (J → V)) (u₂ : Γ → W) (hx : IsB1c x) (hu : IsZ1 u₂) :
    IsB2c P (cup1c P B x u₂) := by
  obtain ⟨v, h1, h2⟩ := hx
  refine ⟨(fun g => B.toFun v (u₂ g), fun _ => 0), fun g h => ?_, fun j p => ?_⟩
  · have e2 : u₂ (g * h) = g • u₂ h + u₂ g := by
      have := hu g h; simp only [d1] at this
      exact eqc (-1) this (by abel)
    simp only [cup1c, cup1, d1c, d1, h1, d0c, d0, bh_eq, e2, ← bh_smul, map_add, map_sub,
      AddMonoidHom.add_apply, AddMonoidHom.sub_apply]
    abel
  · simp only [cup1c, d1c, h2, d0c, smul_zero, sub_zero]

theorem part7d {J : Type*} (P : J → Subgroup Γ) (B : EquivPairing Γ V W U)
    (x : (Γ → V) × (J → V)) (u₂ : Γ → W) (hx : IsZ1c P x) (hu : IsB1 u₂) :
    IsB2c P (cup1c P B x u₂) := by
  obtain ⟨w, hw⟩ := hu
  refine ⟨(fun g => -B.toFun (x.1 g) (g • w), fun j => -B.toFun (x.2 j) w),
    fun g h => ?_, fun j p => ?_⟩
  · have e1 : x.1 (g * h) = g • x.1 h + x.1 g := by
      have := hx.1 g h; simp only [d1c, d1] at this
      exact eqc (-1) this (by abel)
    simp only [cup1c, cup1, d1c, d1, hw, d0, bh_eq, e1, ← bh_smul, map_add, map_sub, map_neg,
      AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.neg_apply, smul_sub,
      smul_neg, mul_smul]
    abel
  · have e1 : x.1 p.1 = p.1 • x.2 j - x.2 j := by
      have := hx.2 j p; simp only [d1c] at this
      exact sub_eq_zero.mp this
    simp only [cup1c, d1c, hw, d0, bh_eq, e1, ← bh_smul, map_add, map_sub, map_neg,
      AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.neg_apply, smul_sub,
      smul_neg]
    abel

theorem part7b {J : Type*} (P : J → Subgroup Γ) (B : EquivPairing Γ V W U)
    (x : (Γ → V) × (J → V)) (u₂ : Γ → W) (hx : IsZ1c P x) (hu : IsZ1 u₂) :
    IsZ2c P (cup1c P B x u₂) := by
  refine ⟨fun g h k => cupZ B x.1 u₂ (fun g h => hx.1 g h) hu g h k, fun j p q => ?_⟩
  have e1 : x.1 p.1 = p.1 • x.2 j - x.2 j := by
    have := hx.2 j p; simp only [d1c] at this
    exact sub_eq_zero.mp this
  have e2 : u₂ (p.1 * q.1) = p.1 • u₂ q.1 + u₂ p.1 := by
    have := hu p.1 q.1; simp only [d1] at this
    exact eqc (-1) this (by abel)
  simp only [d2c, cup1c, cup1, bh_eq, e1, e2, Subgroup.coe_mul, ← bh_smul, map_add, map_sub,
    AddMonoidHom.add_apply, AddMonoidHom.sub_apply]
  abel

end

end OMA.X59017

open OMA.S_mo_59017 OMA.X59017 in
theorem OMA.solution : type_of% @OMA.S_mo_59017.main := by
  refine ⟨fun Γ _ J P V _ _ => ⟨q1, q2, z1c_d0c J P, z2c_d1c P⟩,
    fun Γ _ J P V _ _ c hc => part2 P c hc,
    fun Γ _ J P V _ _ x hx => part3 P x hx,
    fun Γ _ J P V _ _ u hu => part4 P u hu,
    fun Γ _ J P V _ _ => ⟨part5a P, part5b P⟩,
    fun Γ _ J _ j₁ j₂ hj P V _ _ v₀ hv ht => part6 J j₁ j₂ hj P v₀ hv ht,
    fun Γ _ J P V _ _ W _ _ U _ _ B x u₂ => ⟨fun h1 h2 => cupZ B x.1 u₂ h1 h2,
      part7b P B x u₂, part7c P B x u₂, part7d P B x u₂⟩⟩

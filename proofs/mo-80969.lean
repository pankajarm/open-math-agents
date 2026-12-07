import OMAStatements.S_mo_80969
import Mathlib

namespace OMA.P80969

open DihedralGroup QuaternionGroup

noncomputable def c1 : ℂ := (1 + Complex.I) / 2
noncomputable def c2 : ℂ := (1 - Complex.I) / 2

variable {V : Type} [AddCommGroup V] [Module ℂ V]

noncomputable def UD (ρ : Representation ℂ (DihedralGroup 4) V) : Module.End ℂ V :=
  c1 • 1 + c2 • ρ (r 2)

noncomputable def UQ (σ : Representation ℂ (QuaternionGroup 2) V) : Module.End ℂ V :=
  c2 • 1 + c1 • σ (a 2)

lemma sq_aux (R : Module.End ℂ V) (hR : R * R = 1) (x y : ℂ) (hxy : x * x + y * y = 0)
    (hxy2 : 2 * x * y = 1) : (x • 1 + y • R) * (x • 1 + y • R) = R := by
  ext v
  have hv : R (R v) = v := by
    have := congrArg (fun f : Module.End ℂ V => f v) hR
    simpa using this
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, map_add, map_smul, hv]
  match_scalars <;> first | linear_combination hxy | linear_combination -hxy | linear_combination hxy2

lemma inv_aux (R : Module.End ℂ V) (hR : R * R = 1) (x y : ℂ) (hxy : x * x + y * y = 0)
    (hxy2 : 2 * x * y = 1) : (x • 1 + y • R) * (y • 1 + x • R) = 1 := by
  ext v
  have hv : R (R v) = v := by
    have := congrArg (fun f : Module.End ℂ V => f v) hR
    simpa using this
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, map_add, map_smul, hv]
  match_scalars <;> first | linear_combination hxy | linear_combination -hxy | linear_combination hxy2

lemma c_sq : c1 * c1 + c2 * c2 = 0 := by
  unfold c1 c2; linear_combination (1/2 : ℂ) * Complex.I_sq
lemma c_sq' : c2 * c2 + c1 * c1 = 0 := by
  linear_combination c_sq
lemma c_m : 2 * c1 * c2 = 1 := by
  unfold c1 c2; linear_combination (-1/2 : ℂ) * Complex.I_sq
lemma c_m' : 2 * c2 * c1 = 1 := by
  linear_combination c_m

lemma RD (ρ : Representation ℂ (DihedralGroup 4) V) : ρ (r 2) * ρ (r 2) = 1 := by
  rw [← map_mul, r_mul_r]; exact (map_one ρ)

lemma RQ (σ : Representation ℂ (QuaternionGroup 2) V) : σ (a 2) * σ (a 2) = 1 := by
  rw [← map_mul, a_mul_a]; exact (map_one σ)

lemma UD_sq (ρ : Representation ℂ (DihedralGroup 4) V) : UD ρ * UD ρ = ρ (r 2) :=
  sq_aux _ (RD ρ) _ _ c_sq c_m

lemma UQ_sq (σ : Representation ℂ (QuaternionGroup 2) V) : UQ σ * UQ σ = σ (a 2) :=
  sq_aux _ (RQ σ) _ _ c_sq' c_m'

lemma D_central : ∀ g : DihedralGroup 4, g * r 2 = r 2 * g := by decide
lemma Q_central : ∀ g : QuaternionGroup 2, g * a 2 = a 2 * g := by decide

lemma UD_comm (ρ : Representation ℂ (DihedralGroup 4) V) (g : DihedralGroup 4) :
    ρ g * UD ρ = UD ρ * ρ g := by
  unfold UD
  rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    ← map_mul, ← map_mul, D_central, mul_one, one_mul]

lemma UQ_comm (σ : Representation ℂ (QuaternionGroup 2) V) (g : QuaternionGroup 2) :
    σ g * UQ σ = UQ σ * σ g := by
  unfold UQ
  rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    ← map_mul, ← map_mul, Q_central, mul_one, one_mul]

noncomputable def qfun (ρ : Representation ℂ (DihedralGroup 4) V) :
    QuaternionGroup 2 → Module.End ℂ V
  | .a i => ρ (r i)
  | .xa i => ρ (sr i) * UD ρ

noncomputable def dfun (σ : Representation ℂ (QuaternionGroup 2) V) :
    DihedralGroup 4 → Module.End ℂ V
  | .r i => σ (a i)
  | .sr i => σ (xa i) * UQ σ

lemma D_rel : ∀ i j : ZMod 4, sr i * sr j * r 2 = (r ((2 : ZMod 4) + j - i) : DihedralGroup 4) := by
  decide
lemma Q_rel : ∀ i j : ZMod 4, xa i * xa j * a 2 = (a (j - i) : QuaternionGroup 2) := by
  decide

noncomputable def toQ (ρ : Representation ℂ (DihedralGroup 4) V) :
    Representation ℂ (QuaternionGroup 2) V where
  toFun := qfun ρ
  map_one' := by
    show ρ (r 0) = 1
    exact map_one ρ
  map_mul' := by
    rintro (i | i) (j | j)
    · show ρ (r (i + j)) = ρ (r i) * ρ (r j)
      rw [← map_mul, r_mul_r]
    · show ρ (sr (j - i)) * UD ρ = ρ (r i) * (ρ (sr j) * UD ρ)
      rw [← mul_assoc, ← map_mul, r_mul_sr]
    · show ρ (sr (i + j)) * UD ρ = ρ (sr i) * UD ρ * ρ (r j)
      rw [mul_assoc, ← UD_comm, ← mul_assoc, ← map_mul, sr_mul_r]
    · show ρ (r ((2 : ZMod 4) + j - i)) = ρ (sr i) * UD ρ * (ρ (sr j) * UD ρ)
      rw [mul_assoc, ← mul_assoc (UD ρ), ← UD_comm, mul_assoc, UD_sq, ← mul_assoc,
        ← map_mul, ← map_mul, D_rel]

noncomputable def toD (σ : Representation ℂ (QuaternionGroup 2) V) :
    Representation ℂ (DihedralGroup 4) V where
  toFun := dfun σ
  map_one' := by
    show σ (a 0) = 1
    exact map_one σ
  map_mul' := by
    rintro (i | i) (j | j)
    · show σ (a (i + j)) = σ (a i) * σ (a j)
      rw [← map_mul, a_mul_a]
    · show σ (xa (j - i)) * UQ σ = σ (a i) * (σ (xa j) * UQ σ)
      rw [← mul_assoc, ← map_mul, a_mul_xa]
    · show σ (xa (i + j)) * UQ σ = σ (xa i) * UQ σ * σ (a j)
      rw [mul_assoc, ← UQ_comm, ← mul_assoc, ← map_mul, xa_mul_a]
    · show σ (a (j - i)) = σ (xa i) * UQ σ * (σ (xa j) * UQ σ)
      rw [mul_assoc, ← mul_assoc (UQ σ), ← UQ_comm, mul_assoc, UQ_sq, ← mul_assoc,
        ← map_mul, ← map_mul, Q_rel]

lemma UD_UQ (ρ : Representation ℂ (DihedralGroup 4) V) : UD ρ * UQ (toQ ρ) = 1 := by
  show (c1 • 1 + c2 • ρ (r 2)) * (c2 • 1 + c1 • ρ (r 2)) = 1
  exact inv_aux _ (RD ρ) _ _ c_sq c_m

lemma UQ_UD (σ : Representation ℂ (QuaternionGroup 2) V) : UQ σ * UD (toD σ) = 1 := by
  show (c2 • 1 + c1 • σ (a 2)) * (c1 • 1 + c2 • σ (a 2)) = 1
  exact inv_aux _ (RQ σ) _ _ c_sq' c_m'

noncomputable def eqv : Representation ℂ (DihedralGroup 4) V ≃
    Representation ℂ (QuaternionGroup 2) V where
  toFun := toQ
  invFun := toD
  left_inv ρ := by
    ext1 g
    rcases g with i | i
    · rfl
    · show ρ (sr i) * UD ρ * UQ (toQ ρ) = ρ (sr i)
      rw [mul_assoc, UD_UQ, mul_one]
  right_inv σ := by
    ext1 g
    rcases g with i | i
    · rfl
    · show σ (xa i) * UQ σ * UD (toD σ) = σ (xa i)
      rw [mul_assoc, UQ_UD, mul_one]

def Inv {G : Type} [Monoid G] (ρ : Representation ℂ G V) (S : Submodule ℂ V) : Prop :=
  ∀ g, ∀ v ∈ S, ρ g v ∈ S

lemma inv_toQ (ρ : Representation ℂ (DihedralGroup 4) V) (S : Submodule ℂ V) (h : Inv ρ S) :
    Inv (toQ ρ) S := by
  rintro (i | i) v hv
  · exact h _ v hv
  · show (ρ (sr i) * UD ρ) v ∈ S
    apply h
    show (c1 • 1 + c2 • ρ (r 2)) v ∈ S
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply]
    exact S.add_mem (S.smul_mem _ hv) (S.smul_mem _ (h _ v hv))

lemma inv_toD (σ : Representation ℂ (QuaternionGroup 2) V) (S : Submodule ℂ V) (h : Inv σ S) :
    Inv (toD σ) S := by
  rintro (i | i) v hv
  · exact h _ v hv
  · show (σ (xa i) * UQ σ) v ∈ S
    apply h
    show (c2 • 1 + c1 • σ (a 2)) v ∈ S
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply]
    exact S.add_mem (S.smul_mem _ hv) (S.smul_mem _ (h _ v hv))

def subIso {G H : Type} [Monoid G] [Monoid H] (ρ : Representation ℂ G V)
    (σ : Representation ℂ H V) (h1 : ∀ S, Inv ρ S → Inv σ S) (h2 : ∀ S, Inv σ S → Inv ρ S) :
    Subrepresentation ρ ≃o Subrepresentation σ where
  toFun W := ⟨W.toSubmodule, fun g v hv =>
    h1 W.toSubmodule (fun g v hv => W.apply_mem_toSubmodule g hv) g v hv⟩
  invFun W := ⟨W.toSubmodule, fun g v hv =>
    h2 W.toSubmodule (fun g v hv => W.apply_mem_toSubmodule g hv) g v hv⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

lemma irr_iff (ρ : Representation ℂ (DihedralGroup 4) V) :
    Representation.IsIrreducible (toQ ρ) ↔ Representation.IsIrreducible ρ := by
  have h2 : ∀ S, Inv (toQ ρ) S → Inv ρ S := by
    intro S h
    have := inv_toD (toQ ρ) S h
    have e : toD (toQ ρ) = ρ := eqv.left_inv ρ
    rwa [e] at this
  exact ((subIso ρ (toQ ρ) (inv_toQ ρ) h2).isSimpleOrder_iff).symm

lemma D_conj : ∀ i : ZMod 4, (sr i * r 2 : DihedralGroup 4) = r 1 * sr i * (r 1)⁻¹ := by
  decide

lemma char_eq (d : ℕ) (ρ : Representation ℂ (DihedralGroup 4) (Fin d → ℂ))
    (g : DihedralGroup 4) :
    (toQ ρ).character (OMA.S_mo_80969.elementEquiv g) = ρ.character g := by
  rcases g with i | i
  · rfl
  · show LinearMap.trace ℂ _ (ρ (sr i) * (c1 • 1 + c2 • ρ (r 2))) = ρ.character (sr i)
    rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, ← map_mul, map_add, map_smul,
      map_smul]
    change c1 • ρ.character (sr i) + c2 • ρ.character (sr i * r 2) = _
    rw [D_conj, Representation.char_conj, smul_eq_mul, smul_eq_mul, ← add_mul]
    unfold c1 c2
    ring

def vtx : DihedralGroup 4 → Equiv.Perm (Fin 4)
  | .r i => Equiv.subRight (i : ZMod 4)
  | .sr i => Equiv.subLeft (i : ZMod 4)

def vtxHom : DihedralGroup 4 →* Equiv.Perm (Fin 4) where
  toFun := vtx
  map_one' := by decide
  map_mul' := by decide

end OMA.P80969

open OMA.P80969 in
theorem OMA.solution : type_of% @OMA.S_mo_80969.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    exact ⟨eqv, fun ρ g => char_eq d ρ g, fun ρ => irr_iff ρ⟩
  · decide
  · refine ⟨4, vtxHom, ?_⟩
    decide
  · rintro ⟨d, ρ, h⟩
    have h1 := h (QuaternionGroup.xa 0)
    have h2 := h (QuaternionGroup.a 2)
    have e1 : OMA.S_mo_80969.quaternionChar (QuaternionGroup.xa 0) = 2 := rfl
    have e2 : OMA.S_mo_80969.quaternionChar (QuaternionGroup.a 2) = 0 := rfl
    rw [e1] at h1
    rw [e2] at h2
    have hsq : (QuaternionGroup.xa 0 : QuaternionGroup 2) * QuaternionGroup.xa 0 =
        QuaternionGroup.a 2 := by decide
    unfold OMA.S_mo_80969.fixedCount at h1 h2
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
      fun i => ρ (QuaternionGroup.xa 0) i = i).card)
    rw [Finset.mem_filter] at hi
    have : i ∈ Finset.univ.filter fun i => ρ (QuaternionGroup.a 2) i = i := by
      rw [Finset.mem_filter, ← hsq, map_mul, Equiv.Perm.mul_apply, hi.2, hi.2]
      exact ⟨Finset.mem_univ _, rfl⟩
    rw [Finset.card_eq_zero] at h2
    rw [h2] at this
    exact absurd this (Finset.notMem_empty _)

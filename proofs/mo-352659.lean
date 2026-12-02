import OMAStatements.S_mo_352659
import Mathlib

namespace OMA.W217

inductive F4 : Type
  | o | i | a | b
  deriving DecidableEq

instance : Fintype F4 := ⟨{F4.o, F4.i, F4.a, F4.b}, by intro x; cases x <;> decide⟩

namespace F4

def add : F4 → F4 → F4
  | o, x => x
  | x, o => x
  | i, i => o
  | i, a => b
  | i, b => a
  | a, i => b
  | a, a => o
  | a, b => i
  | b, i => a
  | b, a => i
  | b, b => o

def mul : F4 → F4 → F4
  | o, _ => o
  | _, o => o
  | i, x => x
  | x, i => x
  | a, a => b
  | a, b => i
  | b, a => i
  | b, b => a

def inv : F4 → F4
  | o => o
  | i => i
  | a => b
  | b => a

instance : Zero F4 := ⟨o⟩
instance : One F4 := ⟨i⟩
instance : Add F4 := ⟨add⟩
instance : Mul F4 := ⟨mul⟩
instance : Neg F4 := ⟨id⟩
instance : Sub F4 := ⟨add⟩

instance : CommRing F4 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  neg_add_cancel := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide
  sub_eq_add_neg := by decide
  nsmul := nsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := zsmulRec
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

instance : Field F4 where
  inv := inv
  exists_pair_ne := ⟨o, i, by decide⟩
  mul_inv_cancel := by decide
  inv_zero := rfl
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

def sig : F4 ≃+* F4 where
  toFun x := x * x
  invFun x := x * x
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide
  map_add' := by decide

end F4

open F4

def gM : Matrix (Fin 3) (Fin 3) F4 := !![0, 0, a; 1, 0, 0; 0, 1, 0]
def gI : Matrix (Fin 3) (Fin 3) F4 := !![0, 1, 0; 0, 0, 1; b, 0, 0]
def AM : Matrix (Fin 3) (Fin 3) F4 := !![1, 1, b; 1, 1, 1; a, 1, 1]

def g : Matrix.GeneralLinearGroup (Fin 3) F4 := ⟨gM, gI, by decide, by decide⟩

def Vs (j : Fin 3) : Submodule F4 (Fin 3 → F4) := Submodule.span F4 {Pi.single j 1}

def HS : Subgroup (Matrix.GeneralLinearGroup (Fin 3) F4) where
  carrier := {h | (h.val.transpose * AM) * sig.toRingHom.mapMatrix h.val = AM ∧
    ∃ π : Equiv.Perm (Fin 3), ∀ j, (Vs j).map (Matrix.mulVecLin h.val) = Vs (π j)}
  mul_mem' := by
    rintro h k ⟨h1, π, hπ⟩ ⟨k1, ρ, hρ⟩
    refine ⟨?_, π * ρ, ?_⟩
    · rw [Units.val_mul, Matrix.transpose_mul, map_mul]
      calc k.val.transpose * h.val.transpose * AM *
            (sig.toRingHom.mapMatrix h.val * sig.toRingHom.mapMatrix k.val)
          = k.val.transpose * ((h.val.transpose * AM) * sig.toRingHom.mapMatrix h.val) *
            sig.toRingHom.mapMatrix k.val := by simp only [Matrix.mul_assoc]
        _ = AM := by rw [h1, k1]
    · intro j
      rw [Units.val_mul, Matrix.mulVecLin_mul, Submodule.map_comp, hρ, hπ]
      rfl
  one_mem' := by
    refine ⟨by simp, 1, ?_⟩
    intro j
    simp
  inv_mem' := by
    rintro h ⟨h1, π, hπ⟩
    refine ⟨?_, π⁻¹, ?_⟩
    · have e1 : (h⁻¹).val.transpose * h.val.transpose = 1 := by
        rw [← Matrix.transpose_mul, ← Units.val_mul]; simp
      have e2 : sig.toRingHom.mapMatrix h.val * sig.toRingHom.mapMatrix (h⁻¹).val = 1 := by
        rw [← map_mul, ← Units.val_mul]; simp
      calc (h⁻¹).val.transpose * AM * sig.toRingHom.mapMatrix (h⁻¹).val
          = (h⁻¹).val.transpose * ((h.val.transpose * AM) * sig.toRingHom.mapMatrix h.val) *
            sig.toRingHom.mapMatrix (h⁻¹).val := by rw [h1]
        _ = ((h⁻¹).val.transpose * h.val.transpose) * AM *
            (sig.toRingHom.mapMatrix h.val * sig.toRingHom.mapMatrix (h⁻¹).val) := by
              simp only [Matrix.mul_assoc]
        _ = AM := by rw [e1, e2]; simp
    · intro j
      have hj : Vs j = (Vs (π⁻¹ j)).map (Matrix.mulVecLin h.val) := by
        rw [hπ]; simp
      rw [hj, ← Submodule.map_comp, ← Matrix.mulVecLin_mul, ← Units.val_mul]
      simp

theorem g_mem : g ∈ HS := by
  refine ⟨by decide, finRotate 3, ?_⟩
  intro j
  rw [Vs, Submodule.map_span, Set.image_singleton]
  fin_cases j
  · have : (Matrix.mulVecLin g.val) (Pi.single (0 : Fin 3) (1 : F4)) = Pi.single 1 1 := by decide
    simp only [Fin.zero_eta, this]
    rfl
  · have : (Matrix.mulVecLin g.val) (Pi.single (1 : Fin 3) (1 : F4)) = Pi.single 2 1 := by decide
    simp only [Fin.mk_one, this]
    rfl
  · have : (Matrix.mulVecLin g.val) (Pi.single (2 : Fin 3) (1 : F4)) =
        (a : F4) • Pi.single 0 1 := by decide
    simp only [Fin.reduceFinMk, this]
    have ha : IsUnit (a : F4) := by decide
    rw [Submodule.span_singleton_smul_eq ha]
    rfl

theorem det_ne : ∀ w : Fin 3 → F4, w ≠ 0 →
    (Matrix.of ![w, gM.mulVec w, gM.mulVec (gM.mulVec w)]).det ≠ 0 := by
  intro w
  rw [Matrix.det_fin_three]
  revert w
  decide

theorem irred (W : Submodule F4 (Fin 3 → F4))
    (hW : ∀ h ∈ HS, ∀ w ∈ W, Matrix.mulVec (h : Matrix (Fin 3) (Fin 3) F4) w ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).1 hb
  have h1 : gM.mulVec w ∈ W := hW g g_mem w hw
  have h2 : gM.mulVec (gM.mulVec w) ∈ W := hW g g_mem _ h1
  set N : Matrix (Fin 3) (Fin 3) F4 := Matrix.of ![w, gM.mulVec w, gM.mulVec (gM.mulVec w)] with hN
  have hd : IsUnit N.transpose.det := by
    rw [Matrix.det_transpose]
    exact (det_ne w hw0).isUnit
  rw [eq_top_iff]
  intro v _
  have hv : v = N.transpose.mulVec (N.transpose⁻¹.mulVec v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]
  rw [hv, Matrix.mulVec_transpose, Matrix.vecMul_eq_sum]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  fin_cases j
  · exact hw
  · exact h1
  · exact h2

theorem internal : DirectSum.IsInternal Vs := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  have hli : LinearIndependent F4 (fun j : Fin 3 => (Pi.single j (1 : F4) : Fin 3 → F4)) := by
    have := (Pi.basisFun F4 (Fin 3)).linearIndependent
    convert this using 1
    ext j
    simp
  refine ⟨hli.iSupIndep_span_singleton, ?_⟩
  have hs := (Pi.basisFun F4 (Fin 3)).span_eq
  rw [Submodule.span_range_eq_iSup] at hs
  simpa [Vs, Pi.basisFun_apply] using hs

theorem nondeg : ∀ (j : Fin 3) (t : F4),
    OMA.S_mo_352659.form sig AM (t • Pi.single j 1) (Pi.single j 1) = 0 → t = 0 := by
  unfold OMA.S_mo_352659.form
  decide

theorem cross : OMA.S_mo_352659.form sig AM (Pi.single (0 : Fin 3) 1) (Pi.single (1 : Fin 3) 1) ≠ 0 := by
  unfold OMA.S_mo_352659.form
  decide

end OMA.W217

open OMA.W217 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352659.main) := by
  intro hmain
  have key := hmain F4 F4.sig (by decide) (by decide) 3 AM (by decide)
    (by rw [Matrix.det_fin_three]; decide) HS (fun h hh => hh.1) irred 3 Vs (by norm_num)
    (by
      intro j
      rw [Vs, Ne, Submodule.span_singleton_eq_bot]
      revert j; decide)
    internal
    (fun h hh j => let ⟨π, hπ⟩ := hh.2; ⟨π j, hπ j⟩)
    (by
      intro j v hv hall
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hv
      have := nondeg j t (hall _ (Submodule.mem_span_singleton_self _))
      rw [this, zero_smul])
    0 1 (by decide) (Pi.single 0 1) (Submodule.mem_span_singleton_self _)
    (Pi.single 1 1) (Submodule.mem_span_singleton_self _)
  exact cross key

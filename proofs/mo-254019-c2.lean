import OMAStatements.S_mo_254019_c2
import Mathlib

namespace OMA.W5a
open OMA.S_mo_254019_c2

def G (q : SolidTorus) : SolidTorus := (q.1, -q.2.2, q.2.1)
def Gi (q : SolidTorus) : SolidTorus := (q.1, q.2.2, -q.2.1)
def psi (a : T3) : T3 := ![a 0, -a 2, a 1]
def psii (a : T3) : T3 := ![a 0, a 2, -a 1]

lemma G_bdry (a : T3) : G (bdry a) = bdry (psi a) := by
  simp [G, bdry, psi]

lemma Gi_bdry (a : T3) : Gi (bdry a) = bdry (psii a) := by
  simp [Gi, bdry, psii]

lemma phi_psi (a : T3) : phiXY (psi a) = phiXYZ a := by
  funext i
  fin_cases i <;> simp [phiXY, phiXYZ, act, psi, Fin.sum_univ_three]

lemma phi_psii (a : T3) : phiXYZ (psii a) = phiXY a := by
  funext i
  fin_cases i <;> simp [phiXY, phiXYZ, act, psii, Fin.sum_univ_three]

lemma G_cont : Continuous G :=
  continuous_fst.prodMk ((continuous_snd.comp continuous_snd).neg.prodMk
    (continuous_fst.comp continuous_snd))

lemma Gi_cont : Continuous Gi :=
  continuous_fst.prodMk ((continuous_snd.comp continuous_snd).prodMk
    (continuous_fst.comp continuous_snd).neg)

lemma Gi_G (q : SolidTorus) : Gi (G q) = q := by
  simp [G, Gi]

lemma G_Gi (q : SolidTorus) : G (Gi q) = q := by
  simp [G, Gi]

variable {P : Type} (β : T3 → P)

def fwd : P ⊕ SolidTorus → Glued β phiXY :=
  Sum.elim (fun p => Quot.mk _ (Sum.inl p)) (fun q => Quot.mk _ (Sum.inr (G q)))

def bwd : P ⊕ SolidTorus → Glued β phiXYZ :=
  Sum.elim (fun p => Quot.mk _ (Sum.inl p)) (fun q => Quot.mk _ (Sum.inr (Gi q)))

lemma fwd_rel : ∀ u v, glueRel β phiXYZ u v → fwd β u = fwd β v := by
  rintro u v ⟨a, rfl, rfl⟩
  simp only [fwd, Sum.elim_inl, Sum.elim_inr, G_bdry]
  rw [← phi_psi]
  exact Quot.sound ⟨psi a, rfl, rfl⟩

lemma bwd_rel : ∀ u v, glueRel β phiXY u v → bwd β u = bwd β v := by
  rintro u v ⟨a, rfl, rfl⟩
  simp only [bwd, Sum.elim_inl, Sum.elim_inr, Gi_bdry]
  rw [← phi_psii]
  exact Quot.sound ⟨psii a, rfl, rfl⟩

lemma fwd_cont [TopologicalSpace P] : Continuous (fwd β) :=
  Continuous.sumElim (continuous_quot_mk.comp continuous_inl)
    (continuous_quot_mk.comp (continuous_inr.comp G_cont))

lemma bwd_cont [TopologicalSpace P] : Continuous (bwd β) :=
  Continuous.sumElim (continuous_quot_mk.comp continuous_inl)
    (continuous_quot_mk.comp (continuous_inr.comp Gi_cont))

def homeo [TopologicalSpace P] : Glued β phiXYZ ≃ₜ Glued β phiXY where
  toFun := Quot.lift (fwd β) (fwd_rel β)
  invFun := Quot.lift (bwd β) (bwd_rel β)
  left_inv := by
    intro x
    induction x using Quot.ind with
    | mk u =>
      cases u with
      | inl p => rfl
      | inr q => simp [fwd, bwd, Gi_G]
  right_inv := by
    intro x
    induction x using Quot.ind with
    | mk u =>
      cases u with
      | inl p => rfl
      | inr q => simp [fwd, bwd, G_Gi]
  continuous_toFun := continuous_quot_lift _ (fwd_cont β)
  continuous_invFun := continuous_quot_lift _ (bwd_cont β)

end OMA.W5a

theorem OMA.solution : type_of% @OMA.S_mo_254019_c2.main := by
  intro P _ β
  refine ⟨OMA.W5a.homeo β, fun p => rfl, fun d => ?_⟩
  ext x
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨(-w.2, w.1), rfl⟩
  · rintro ⟨w, rfl⟩
    refine ⟨_, ⟨(w.2, -w.1), rfl⟩, ?_⟩
    show Quot.mk _ (Sum.inr (OMA.W5a.G (d, (w.2, -w.1)))) = _
    simp [OMA.W5a.G]

import OMAStatements.S_mo_279388
import Mathlib

namespace OMA.W264

open SimpleGraph

variable {V : Type} {T : SimpleGraph V}

lemma pathFix (hT : T.IsTree) (σ : T →g T) (hσ : Function.Injective σ) {u w : V}
    (hu : σ u = u) (hw : σ w = w) (p : T.Walk u w) (hp : p.IsPath) (i : ℕ) :
    σ (p.getVert i) = p.getVert i := by
  have hq : ((p.map σ).copy hu hw).IsPath := by
    rw [Walk.isPath_copy]; exact hp.map hσ
  have := (hT.existsUnique_path u w).unique hq hp
  rw [← Walk.getVert_map, ← Walk.getVert_copy (p.map σ) i hu hw, this]

lemma invFix (hT : T.IsTree) (σ : T →g T) (hσ : Function.Injective σ)
    (hσσ : ∀ v, σ (σ v) = v)
    (hinv : ∀ v w, T.Adj v w → ¬ (σ v = w ∧ σ w = v)) (v : V)
    (p : T.Walk v (σ v)) (hp : p.IsPath) : ∃ i, σ (p.getVert i) = p.getVert i := by
  have hq : ((p.map σ).copy rfl (hσσ v)).IsPath := by
    rw [Walk.isPath_copy]; exact hp.map hσ
  have := (hT.existsUnique_path (σ v) v).unique hq hp.reverse
  have key : ∀ i, σ (p.getVert i) = p.getVert (p.length - i) := by
    intro i
    rw [← Walk.getVert_map, ← Walk.getVert_copy (p.map σ) i rfl (hσσ v), this,
      Walk.getVert_reverse]
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' p.length
  · exact ⟨k, by rw [key, hk]; congr 1; omega⟩
  · exfalso
    apply hinv (p.getVert k) (p.getVert (k+1)) (p.adj_getVert_succ (by omega))
    constructor
    · rw [key, hk]; congr 1; omega
    · rw [key, hk]; congr 1; omega

abbrev K4 := Multiplicative (ZMod 2 × ZMod 2)

def gx : K4 := Multiplicative.ofAdd (1, 0)
def gy : K4 := Multiplicative.ofAdd (0, 1)

lemma k4_cases : ∀ h : K4, h = 1 ∨ h = gx ∨ h = gy ∨ h = gx * gy := by decide

lemma k4_sq : ∀ h : K4, h * h = 1 := by decide

lemma k4_comm : gx * gy = gy * gx := by decide

lemma fa_K4 : OMA.S_mo_279388.HasFA K4 := by
  intro V T inst hT hadj hinv
  let σ : K4 → T →g T := fun g => ⟨fun v => g • v, fun h => hadj g _ _ h⟩
  have hσ : ∀ g, Function.Injective (σ g) := fun g => MulAction.injective g
  have hσσ : ∀ g v, σ g (σ g v) = v := by
    intro g v
    change g • g • v = v
    rw [← mul_smul, k4_sq, one_smul]
  have hinv' : ∀ g v w, T.Adj v w → ¬ (σ g v = w ∧ σ g w = v) := fun g => hinv g
  obtain ⟨v0⟩ := hT.connected.nonempty
  obtain ⟨p, hp, -⟩ := hT.existsUnique_path v0 (σ gx v0)
  obtain ⟨i, hi⟩ := invFix hT (σ gx) (hσ gx) (hσσ gx) (hinv' gx) v0 p hp
  set u := p.getVert i
  obtain ⟨q, hq, -⟩ := hT.existsUnique_path u (σ gy u)
  obtain ⟨j, hj⟩ := invFix hT (σ gy) (hσ gy) (hσσ gy) (hinv' gy) u q hq
  have hxu : σ gx (σ gy u) = σ gy u := by
    change gx • gy • u = gy • u
    rw [← mul_smul, k4_comm, mul_smul]
    change gy • (σ gx u) = gy • u
    rw [hi]
  have hxw := pathFix hT (σ gx) (hσ gx) hi hxu q hq j
  refine ⟨q.getVert j, fun h => ?_⟩
  change σ gx (q.getVert j) = q.getVert j at hxw
  have hx : gx • q.getVert j = q.getVert j := hxw
  have hy : gy • q.getVert j = q.getVert j := hj
  rcases k4_cases h with rfl | rfl | rfl | rfl
  · exact one_smul _ _
  · exact hx
  · exact hy
  · rw [mul_smul, hy, hx]

def psiA : (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2) where
  toFun p := (p.2, p.1 + p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv := by intro p; revert p; decide
  right_inv := by intro p; revert p; decide
  map_add' := by intro p q; revert p q; decide

def psi : K4 ≃* K4 := AddEquiv.toMultiplicative psiA

def Phi (e : K4 ≃* K4) : (⊤ : Subgroup K4) ≃* (⊤ : Subgroup K4) :=
  Subgroup.topEquiv.trans (e.trans Subgroup.topEquiv.symm)

lemma Phi_apply (e : K4 ≃* K4) (a : (⊤ : Subgroup K4)) : ((Phi e a : (⊤ : Subgroup K4)) : K4) = e a := rfl

lemma Phi_symm_apply (e : K4 ≃* K4) (a : (⊤ : Subgroup K4)) :
    (((Phi e).symm a : (⊤ : Subgroup K4)) : K4) = e.symm a := rfl

abbrev G1 := HNNExtension K4 ⊤ ⊤ (Phi psi)
abbrev G2 := HNNExtension K4 ⊤ ⊤ (Phi psi.symm)

def f12 : G1 →* G2 := HNNExtension.lift HNNExtension.of HNNExtension.t⁻¹ (fun a => by
  have := HNNExtension.inv_t_mul_of (φ := Phi psi.symm) a
  rw [this, Phi_symm_apply]
  rfl)

def f21 : G2 →* G1 := HNNExtension.lift HNNExtension.of HNNExtension.t⁻¹ (fun a => by
  have := HNNExtension.inv_t_mul_of (φ := Phi psi) a
  rw [this, Phi_symm_apply]
  rfl)

def alpha : G1 ≃* G2 := MonoidHom.toMulEquiv f12 f21
  (HNNExtension.hom_ext (by ext g; simp [f12, f21]) (by simp [f12, f21]))
  (HNNExtension.hom_ext (by ext g; simp [f12, f21]) (by simp [f12, f21]))

theorem aux : ¬ (type_of% @OMA.S_mo_279388.main) := by
  intro hmain
  obtain ⟨β, hs, ht⟩ := hmain K4 fa_K4 Set.univ Subgroup.closure_univ ⊤ ⊤ ⊤ ⊤ (Phi psi) (Phi psi.symm) alpha
  have ht' : β HNNExtension.t = (HNNExtension.t : G2)⁻¹ := by
    rw [ht]; simp [alpha, f12]
  have hs' : ∀ g : K4, β (HNNExtension.of g) = (HNNExtension.of g : G2) := by
    intro g; rw [hs g (Set.mem_univ _)]; simp [alpha, f12]
  have e1 := HNNExtension.equiv_eq_conj (φ := Phi psi.symm) ⟨gx, Subgroup.mem_top _⟩
  have e2 := HNNExtension.equiv_symm_eq_conj (φ := Phi psi.symm) ⟨gx, Subgroup.mem_top _⟩
  have e3 := congrArg β e1
  rw [map_mul, map_mul, map_inv, hs', hs', ht', inv_inv, ← e2] at e3
  have e4 := HNNExtension.of_injective (Phi psi.symm) e3
  rw [Phi_apply, Phi_symm_apply] at e4
  revert e4
  decide

end OMA.W264

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279388.main) := OMA.W264.aux

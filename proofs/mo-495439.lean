import OMAStatements.S_mo_495439
import Mathlib

namespace OMA.W3008

open OMA.S_mo_495439

def lam : Fin 3 → ℝ := ![1, 2, 0]

def Amat : Endomorphism 3 where
  toFun u := fun k => lam k * u k
  map_add' u v := by
    funext k
    simp [mul_add]
  map_smul' r u := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def rho : Coord 1 →ₗ[ℝ] Endomorphism 3 where
  toFun a := a 0 • Amat
  map_add' a b := by simp [add_smul]
  map_smul' r a := by simp [smul_smul]

lemma rho_apply (a : Coord 1) (u : Coord 3) (k : Fin 3) :
    rho a u k = a 0 * (lam k * u k) := by
  simp [rho, Amat]

def e (i : Fin 3) : Coord 3 := Pi.single i 1

lemma spencer_apply (b : Coord 3 →ₗ[ℝ] Coord 1) (u v : Coord 3) (k : Fin 3) :
    spencer rho b u v k = b u 0 * (lam k * v k) - b v 0 * (lam k * u k) := by
  simp [spencer, rho_apply]

lemma lin_coord (b : Coord 3 →ₗ[ℝ] Coord 1) (u : Coord 3) :
    b u 0 = u 0 * b (e 0) 0 + u 1 * b (e 1) 0 + u 2 * b (e 2) 0 := by
  have hu : u = u 0 • e 0 + u 1 • e 1 + u 2 • e 2 := by
    funext k
    fin_cases k <;> simp [e]
  conv_lhs => rw [hu]
  simp

lemma lin_ext (b b' : Coord 3 →ₗ[ℝ] Coord 1) (h : ∀ i, b (e i) 0 = b' (e i) 0) : b = b' := by
  refine LinearMap.ext (fun u => funext (fun j => ?_))
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  rw [lin_coord b, lin_coord b', h 0, h 1, h 2]

def Csub : Submodule ℝ (TorsionSpace 3) where
  carrier := {t | (∀ u, t u u = 0) ∧ t (e 0) (e 1) 0 = 0 ∧ t (e 0) (e 1) 1 = 0 ∧
    t (e 0) (e 2) 0 = t (e 1) (e 2) 0}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha1, ha2, ha3, ha4⟩ ⟨hb1, hb2, hb3, hb4⟩
    refine ⟨fun u => ?_, ?_, ?_, ?_⟩
    · simp [ha1 u, hb1 u]
    · simp [ha2, hb2]
    · simp [ha3, hb3]
    · simp [ha4, hb4]
  smul_mem' := by
    rintro r a ⟨ha1, ha2, ha3, ha4⟩
    refine ⟨fun u => ?_, ?_, ?_, ?_⟩
    · simp [ha1 u]
    · simp [ha2]
    · simp [ha3]
    · simp [ha4]

lemma rho_inj : Function.Injective rho := by
  intro a b hab
  have h := congrArg (fun f : Endomorphism 3 => f (e 0) 0) hab
  simp only [rho_apply] at h
  simp [lam, e] at h
  funext j
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  exact h

lemma rho_closed : ClosedUnderBracket rho := by
  intro a b
  refine ⟨0, ?_⟩
  refine LinearMap.ext (fun u => funext (fun k => ?_))
  simp only [map_zero, LinearMap.zero_apply, Pi.zero_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, Pi.sub_apply, rho_apply]
  ring

lemma spencer_inj : Function.Injective (spencer rho) := by
  intro b b' hbb
  have h1 := congrArg (fun t : TorsionSpace 3 => t (e 0) (e 1) 0) hbb
  have h2 := congrArg (fun t : TorsionSpace 3 => t (e 0) (e 1) 1) hbb
  have h3 := congrArg (fun t : TorsionSpace 3 => t (e 0) (e 2) 0) hbb
  simp only [spencer_apply] at h1 h2 h3
  simp [lam, e] at h1 h2 h3
  apply lin_ext
  intro i
  fin_cases i
  · simpa [e] using h2
  · simpa [e] using h1
  · simpa [e] using h3

noncomputable def bOf (t : TorsionSpace 3) : Coord 3 →ₗ[ℝ] Coord 1 where
  toFun u := fun _ => (t (e 0) (e 1) 1 / 2) * u 0 - t (e 0) (e 1) 0 * u 1 +
    (t (e 1) (e 2) 0 - t (e 0) (e 2) 0) * u 2
  map_add' u v := by
    funext j
    simp only [Pi.add_apply]
    ring
  map_smul' r u := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma normC : IsNormalization rho Csub := by
  refine ⟨fun t ht => ht.1, fun t ht => ?_⟩
  have ht' : ∀ u, t u u = 0 := ht
  refine ⟨bOf t, ⟨fun u => ?_, ?_, ?_, ?_⟩, ?_⟩
  · funext k
    simp only [LinearMap.sub_apply, Pi.sub_apply, spencer_apply, ht' u, Pi.zero_apply]
    ring
  · simp only [LinearMap.sub_apply, Pi.sub_apply, spencer_apply]
    simp [bOf, lam, e]
  · simp only [LinearMap.sub_apply, Pi.sub_apply, spencer_apply]
    simp [bOf, lam, e]
  · simp only [LinearMap.sub_apply, Pi.sub_apply, spencer_apply]
    simp [bOf, lam, e]
  · rintro b' ⟨-, h2, h3, h4⟩
    simp only [LinearMap.sub_apply, Pi.sub_apply, spencer_apply] at h2 h3 h4
    simp [lam, e] at h2 h3 h4
    apply lin_ext
    intro i
    fin_cases i
    · simp [bOf, e]
      linarith
    · simp [bOf, e]
      linarith
    · simp [bOf, e]
      linarith

noncomputable def cvec : TorsionSpace 3 :=
  LinearMap.mk₂ ℝ (fun u v => (u 0 * v 2 - u 2 * v 0 + u 1 * v 2 - u 2 * v 1) • e 0)
    (by intro u u' v; rw [← add_smul]; congr 1; simp; ring)
    (by intro r u v; rw [smul_smul]; congr 1; simp; ring)
    (by intro u v v'; rw [← add_smul]; congr 1; simp; ring)
    (by intro r u v; rw [smul_smul]; congr 1; simp; ring)

lemma cvec_apply (u v : Coord 3) (k : Fin 3) :
    cvec u v k = (u 0 * v 2 - u 2 * v 0 + u 1 * v 2 - u 2 * v 1) * e 0 k := by
  simp [cvec]

lemma cvec_mem : cvec ∈ Csub := by
  refine ⟨fun u => ?_, ?_, ?_, ?_⟩
  · funext k
    simp only [cvec_apply, Pi.zero_apply]
    ring
  · simp [cvec_apply, e]
  · simp [cvec_apply, e]
  · simp [cvec_apply, e]

noncomputable def bvec : Coord 3 →ₗ[ℝ] Coord 1 where
  toFun u := fun _ => -u 2
  map_add' u v := by
    funext j
    simp only [Pi.add_apply]
    ring
  map_smul' r u := by
    funext j
    simp

lemma torsionAction_apply (A : Endomorphism 3) (c : TorsionSpace 3) (u v : Coord 3) :
    torsionAction A c u v = A (c u v) - c (A u) v - c u (A v) := by
  simp [torsionAction]

lemma hmem : torsionAction (rho (fun _ => 1)) cvec - spencer rho bvec ∈ Csub := by
  refine ⟨fun u => ?_, ?_, ?_, ?_⟩
  · funext k
    simp only [LinearMap.sub_apply, Pi.sub_apply, torsionAction_apply, spencer_apply,
      rho_apply, cvec_apply, Pi.zero_apply]
    simp only [bvec, LinearMap.coe_mk, AddHom.coe_mk]
    fin_cases k
    all_goals simp [lam, e]
    ring
  · simp only [LinearMap.sub_apply, Pi.sub_apply, torsionAction_apply, spencer_apply,
      rho_apply, cvec_apply]
    simp [bvec, lam, e]
  · simp only [LinearMap.sub_apply, Pi.sub_apply, torsionAction_apply, spencer_apply,
      rho_apply, cvec_apply]
    simp [bvec, lam, e]
  · simp only [LinearMap.sub_apply, Pi.sub_apply, torsionAction_apply, spencer_apply,
      rho_apply, cvec_apply]
    simp [bvec, lam, e]
    norm_num

end OMA.W3008

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495439.main) := by
  intro h
  have h0 := h 1 3 OMA.W3008.rho OMA.W3008.rho_inj OMA.W3008.rho_closed OMA.W3008.spencer_inj
    OMA.W3008.Csub OMA.W3008.normC OMA.W3008.cvec OMA.W3008.cvec_mem (fun _ => 1)
    OMA.W3008.bvec OMA.W3008.hmem
  have h1 := congrArg (fun f : OMA.S_mo_495439.Coord 3 →ₗ[ℝ] OMA.S_mo_495439.Coord 1 =>
    f (OMA.W3008.e 2) 0) h0
  simp [OMA.W3008.bvec, OMA.W3008.e] at h1

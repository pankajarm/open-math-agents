import OMAStatements.S_mo_272171
import Mathlib

namespace OMA.W3009

open OMA.S_mo_272171

lemma intCastEqOfDistLt {a b : ℤ} (h : dist (a : ℝ) (b : ℝ) < 1 / 2) : a = b := by
  rw [Real.dist_eq, abs_lt] at h
  obtain ⟨h1, h2⟩ := h
  have h3 : ((a - b : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
  have h4 : ((-1 : ℤ) : ℝ) < ((a - b : ℤ) : ℝ) := by push_cast; linarith
  have h5 := Int.cast_lt.mp h3
  have h6 := Int.cast_lt.mp h4
  omega

lemma memZ {x : ℝ} : x ∈ AddSubgroup.zmultiples (1 : ℝ) ↔ ∃ k : ℤ, (k : ℝ) = x := by
  rw [AddSubgroup.mem_zmultiples_iff]
  simp

lemma memSq {v : Plane} : v ∈ squareLattice ↔
    (∃ k : ℤ, (k : ℝ) = v.1) ∧ ∃ k : ℤ, (k : ℝ) = v.2 := by
  unfold squareLattice
  rw [AddSubgroup.mem_prod, memZ, memZ]

lemma dual_eq : dualLattice squareLattice = squareLattice := by
  ext v
  constructor
  · intro hv
    have h1 := hv (1, 0) (memSq.mpr ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩)
    have h2 := hv (0, 1) (memSq.mpr ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩)
    obtain ⟨k1, hk1⟩ := h1
    obtain ⟨k2, hk2⟩ := h2
    refine memSq.mpr ⟨⟨k1, ?_⟩, ⟨k2, ?_⟩⟩
    · rw [← hk1]; simp [dot]
    · rw [← hk2]; simp [dot]
  · intro hv u hu
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := memSq.mp hv
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := memSq.mp hu
    refine ⟨c * a + d * b, ?_⟩
    simp only [dot, ← ha, ← hb, ← hc, ← hd]
    push_cast
    ring

lemma disc : IsDiscrete (squareLattice : Set Plane) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro y hy
  refine ⟨Metric.ball y (1 / 2), Metric.isOpen_ball, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Metric.mem_ball, SetLike.mem_coe, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hd, hz⟩
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := memSq.mp hy
    obtain ⟨⟨c, hc⟩, ⟨d, hd'⟩⟩ := memSq.mp hz
    rw [Prod.dist_eq, max_lt_iff] at hd
    obtain ⟨d1, d2⟩ := hd
    rw [← ha, ← hc] at d1
    rw [← hb, ← hd'] at d2
    have e1 := intCastEqOfDistLt d1
    have e2 := intCastEqOfDistLt d2
    apply Prod.ext
    · rw [← ha, ← hc, e1]
    · rw [← hb, ← hd', e2]
  · rintro rfl
    exact ⟨Metric.mem_ball_self (by norm_num), hy⟩

lemma prodLH {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] {f : X → Y} {g : Z → W} (hf : IsLocalHomeomorph f)
    (hg : IsLocalHomeomorph g) : IsLocalHomeomorph (Prod.map f g) := by
  intro x
  obtain ⟨e₁, h₁, rfl⟩ := hf x.1
  obtain ⟨e₂, h₂, rfl⟩ := hg x.2
  exact ⟨e₁.prod e₂, ⟨h₁, h₂⟩, rfl⟩

lemma qLH : IsLocalHomeomorph (q squareLattice) :=
  (AddSubgroup.isAddQuotientCoveringMap_of_comm squareLattice disc).isCoveringMap.isLocalHomeomorph

def opI : Cover →ₗ[ℝ] Cover where
  toFun v := (-v.2, v.1)
  map_add' u v := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp

def opJ : Cover →ₗ[ℝ] Cover where
  toFun v := ((-v.1.2, v.1.1), (v.2.2, -v.2.1))
  map_add' u v := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp

def opK : Cover →ₗ[ℝ] Cover where
  toFun v := ((-v.2.2, v.2.1), (-v.1.2, v.1.1))
  map_add' u v := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp

lemma hk : FlatHyperkahler opI opJ opK := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := v
    simp only [metric, dot]
    by_contra h
    apply hv
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    subst ha hb hc hd
    rfl
  · intro v
    refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [opI, opJ, opK]
  · intro v
    refine ⟨?_, ?_⟩ <;> ext <;> simp [opI, opJ, opK]
  · intro u v
    refine ⟨?_, ?_, ?_⟩ <;> simp [opI, opJ, opK, metric, dot] <;> ring
  · intro u v
    simp [opI, metric, omega, dot]
    ring

lemma special : SpecialFibers := by
  intro u v
  refine ⟨?_, ?_, ?_⟩
  · simp [omega, dot]
  · simp [volume, Complex.mul_re, Complex.mul_im]
  · simp [volume, Complex.mul_re, Complex.mul_im]
    ring

def sMap : Cover ≃ₗ[ℝ] Cover :=
  (LinearEquiv.prodComm ℝ Plane Plane).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl ℝ Plane) (LinearEquiv.neg ℝ))

def eMap : FibredSpace squareLattice ≃ₜ CotangentTotal squareLattice where
  toFun p := (p.2, -p.1)
  invFun p := (-p.2, p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem aux : type_of% @OMA.S_mo_272171.main := by
  intro L Ldual
  have hdual : Ldual = L := dual_eq
  clear_value Ldual
  subst hdual
  refine ⟨rfl, qLH, ?_, ?_, ?_, ?_, ⟨opI, opJ, opK, hk⟩, special, ?_⟩
  · exact prodLH (Homeomorph.refl Plane).isLocalHomeomorph qLH
  · exact prodLH (Homeomorph.refl Plane).isLocalHomeomorph qLH
  · exact prodLH qLH (Homeomorph.refl Plane).isLocalHomeomorph
  · intro ℓ a
    exact (hasFDerivAt_id a).add_const ℓ
  · refine ⟨eMap, sMap, ?_, ?_⟩
    · intro v
      simp [eMap, sMap, fibredChart, cotangentChart]
    · intro u v
      simp [sMap, omega, dot]
      ring

end OMA.W3009

theorem OMA.solution : type_of% @OMA.S_mo_272171.main := OMA.W3009.aux

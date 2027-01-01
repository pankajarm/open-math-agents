import OMAStatements.S_mo_359756_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.ExistsUnique
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_mo_359756_c2

private theorem interpolate {A E : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup E] [Module ℝ E] (T : Submodule ℝ A)
    (P : A →ₗ[ℝ] E →ₗ[ℝ] ℝ) (b : A)
    (hb : ∀ x, (∀ u ∈ T, P u x = 0) → P b x = 0)
    (L : List E) : ∃ v ∈ T, ∀ x ∈ L, P b x = P v x := by
  classical
  suffices aux : ∀ n : ℕ, ∀ M : List E, M.length = n →
      ∃ v ∈ T, ∀ x ∈ M, P b x = P v x from aux L.length L rfl
  intro n
  induction n with
  | zero =>
    intro M h
    have hm : M = [] := by simpa using h
    subst M
    exact ⟨0,T.zero_mem,by simp⟩
  | succ n ih =>
    rintro (_|⟨x,L⟩) h
    · simp at h
    · have hl : L.length = n := by simpa using h
      by_cases hx : ∃ u ∈ T, P u x ≠ 0
      · obtain ⟨u,hu,hn⟩ := hx
        let a := (P u x)⁻¹ • u
        have ha : a ∈ T := T.smul_mem _ hu
        have one : P a x = 1 := by simp [a,hn]
        let w : E → E := fun y => y - P a y • x
        obtain ⟨v,hv,he⟩ := ih (L.map w) (by simpa using hl)
        refine ⟨v + (P b x - P v x) • a, T.add_mem hv (T.smul_mem _ ha),?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · simp [one]
        · have h := he (w y) (List.mem_map.mpr ⟨y,hy,rfl⟩)
          simp [w] at h
          simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
          linear_combination h
      · obtain ⟨v,hv,he⟩ := ih L hl
        have hzero : ∀ u ∈ T, P u x = 0 := by
          intro u hu
          exact Classical.byContradiction fun hn => hx ⟨u,hu,hn⟩
        refine ⟨v,hv,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact (hb _ hzero).trans (hzero v hv).symm
        · exact he y hy

private theorem desc {A D : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup D] [Module ℝ D] (R : A →ₗ[ℝ] D)
    (aNorm : A → ℝ) (dNorm : D → ℝ)
    (hc : ∀ b, dNorm (R b) ≤ aNorm b)
    (hs : ∀ d, ∃ b, R b = d ∧ aNorm b = dNorm d)
    (C : ℝ) (hC : 0 ≤ C) (z : A →ₗ[ℝ] ℝ) :
    ((∀ b, |z b| ≤ C * aNorm b) ∧ (∀ b, R b = 0 → z b = 0)) ↔
      ∃! y : D →ₗ[ℝ] ℝ, (∀ d, |y d| ≤ C * dNorm d) ∧ y.comp R = z := by
  classical
  let pick := fun d => Classical.choose (hs d)
  have peq (d) : R (pick d) = d := (Classical.choose_spec (hs d)).1
  have pn (d) : aNorm (pick d) = dNorm d := (Classical.choose_spec (hs d)).2
  constructor
  · rintro ⟨hb,hz⟩
    have eq (a b) (h : R a = R b) : z a = z b :=
      sub_eq_zero.mp (by rw [← map_sub]; exact hz _ (by rw [map_sub,h,sub_self]))
    let y : D →ₗ[ℝ] ℝ := {
      toFun := fun d => z (pick d)
      map_add' := by
        intro a b
        rw [← map_add]
        exact eq _ _ (by rw [peq,map_add,peq,peq])
      map_smul' := by
        intro r d
        change z (pick (r • d)) = r • z (pick d)
        rw [← map_smul]
        exact eq _ _ (by rw [peq,map_smul,peq]) }
    refine ⟨y,⟨fun d => (hb _).trans_eq (congrArg (C * ·) (pn d)),?_⟩,?_⟩
    · exact LinearMap.ext fun b => eq (pick (R b)) b (peq _)
    · rintro y' ⟨_,hy'⟩
      apply LinearMap.ext
      intro d
      change y' d = z (pick d)
      rw [← hy',LinearMap.comp_apply,peq]
  · rintro ⟨y,⟨hy,rfl⟩,_⟩
    exact ⟨fun b => (hy (R b)).trans (mul_le_mul_of_nonneg_left (hc b) hC),
      fun b h => by simp [h]⟩

theorem OMA.solution : type_of% @OMA.S_mo_359756_c2.main := by
  intro n hn V B T I P hp ht D inst modD R bNorm dNorm hR hc hs
  have criterion (b : B) : R b = 0 ↔ interpolable V I b.val := by
    rw [hR]
    constructor
    · intro hb L
      have kill : ∀ f : V, (∀ g ∈ T, P g f = 0) → P b f = 0 := by
        intro f hg
        rw [hp]
        apply hb
        intro φ u hφ
        obtain ⟨g,hu,rfl⟩ := (ht u).mp ⟨φ,hφ⟩
        rw [← hp]
        exact hg g hu
      obtain ⟨g,hg,he⟩ := interpolate T P b kill L
      obtain ⟨φ,hφ⟩ := (ht g.val).mpr ⟨g,hg,rfl⟩
      exact ⟨φ,g.val,hφ,fun f hf => by rw [← hp,← hp]; exact he f hf⟩
    · intro hint f hf
      obtain ⟨φ,g,hφ,he⟩ := hint [f]
      exact (he f (by simp)).trans (hf φ g hφ)
  refine ⟨criterion,?_⟩
  intro C hC z
  simp only [← criterion]
  exact desc R bNorm dNorm hc hs C hC z

import OMAStatements.S_mo_331372_c2
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Prod

open OMA.S_mo_331372_c2
namespace QuotientInertia

private lemma fixed {K : Type} [Field K] {a : Kˣ} (ha : a ≠ 1) {u : K}
    (h : (a : K) * u = u) : u = 0 := by
  have e : ((a : K)-1)*u = 0 := by rw [sub_mul,h,one_mul,sub_self]
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr fun h => ha (Units.ext h))

private lemma nil {K : Type} [Field K] (a : Kˣ) (ha : a ≠ 1)
    (M : Module.End K (K × K)) (h : ∀ z, M (M z) = 0)
    (hc : ∀ z, M (block a z) = block a (M z)) : M = 0 := by
  have e₁ : (M (1,0)).2 = 0 := by
    apply fixed ha
    simpa [block] using (congrArg Prod.snd (hc (1,0))).symm
  have e₂ : (M (0,1)).1 = 0 := by
    apply fixed ha
    have h' := hc (0,1)
    rw [show block a (0,1) = (a : K) • ((0,1) : K × K) by simp [block],map_smul] at h'
    exact congrArg Prod.fst h'
  have formula (z) :
      M z = (z.1 * (M (1,0)).1,z.2 * (M (0,1)).2) := by
    have ez : z = z.1 • ((1,0) : K × K) + z.2 • ((0,1) : K × K) := by simp
    calc
      M z = M (z.1 • ((1,0) : K × K) + z.2 • ((0,1) : K × K)) := congrArg M ez
      _ = _ := by rw [map_add,map_smul,map_smul]; apply Prod.ext <;> simp [e₁,e₂]
  have e₃ : (M (1,0)).1 = 0 :=
    mul_self_eq_zero.mp (congrArg Prod.fst ((formula (M (1,0))).symm.trans (h (1,0))))
  have e₄ : (M (0,1)).2 = 0 :=
    mul_self_eq_zero.mp (congrArg Prod.snd ((formula (M (0,1))).symm.trans (h (0,1))))
  apply LinearMap.ext
  intro z
  rw [formula,e₃,e₄,mul_zero,mul_zero]
  rfl

end QuotientInertia
open QuotientInertia

theorem OMA.solution : type_of% @OMA.S_mo_331372_c2.main := by
  intro K D I J V W _ _ _ _ _ _ _ δ ρ τ q L χ ω c t N hq he hk hL hs hd hw hc hWD
  have sep (i) (hi : χ i ≠ 1) : ∃ d, χ i d ≠ 1 := by
    by_contra! hh
    exact hi (MonoidHom.ext hh)
  have zero (i) (hi : χ i ≠ 1) : N i = 0 := by
    obtain ⟨d,hd'⟩ := sep i hi
    obtain ⟨σ,rfl⟩ := hw d
    exact QuotientInertia.nil _ hd' _ (hWD i hi).1 ((hWD i hi).2.1 σ)
  have inertia (i) (hi : χ i ≠ 1) (σ v) :
      L i (ρ σ v) = block (χ i (ω σ)) (L i v) := by
    rw [(hWD i hi).2.2 σ v,zero i hi]
    simp
  have kernel (σ) : τ σ = 1 ↔ ∀ i, χ i (ω σ) = 1 := by
    constructor
    · intro hσ i
      by_cases hi : χ i = 1
      · rw [hi]; rfl
      obtain ⟨d,hn⟩ := sep i hi
      obtain ⟨v,hv⟩ := hs i (0,1)
      have hv' : q (ρ σ v - v) = 0 := by
        rw [map_sub,he,hσ,Module.End.one_apply,sub_self]
      have e := congrArg (L i) ((hk _).mp hv' d)
      rw [hd] at e
      have z : (L i (ρ σ v - v)).2 = 0 := fixed hn (congrArg Prod.snd e)
      rw [map_sub,inertia i hi,hv] at z
      exact Units.ext (by simpa [block,sub_eq_zero] using z)
    · intro hσ
      apply LinearMap.ext
      intro w
      obtain ⟨v,rfl⟩ := hq w
      rw [Module.End.one_apply,← he,← sub_eq_zero,← map_sub,hk]
      intro d
      apply hL
      intro i
      rw [hd]
      by_cases hi : χ i = 1
      · simp [hi]
      · rw [map_sub,inertia i hi,hσ]
        simp [block]
  refine ⟨zero,kernel,?_⟩
  intro σ hσ
  apply (kernel σ).2
  intro i
  rcases hσ with h|h
  · rw [h,map_one]
  · rw [h,hc]

import OMAStatements.S_mo_273860_c2
import Mathlib

namespace P273860
open OMA.S_mo_273860_c2 Filter Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

lemma list_eig (T : ℕ → V →L[ℂ] V) (k : ℕ) (s : ℂ) (f : V) (a : ℕ → ℂ) (L : List ℕ)
    (h : ∀ p ∈ L, T p f = a p • f) :
    ((L.map fun p : ℕ => 1 - (p : ℂ) ^ (-s) • T p + (p : ℂ) ^ ((k : ℂ) - 1 - 2 * s) • (1 : V →L[ℂ] V)).prod) f
      = ((L.map fun p : ℕ => (1 - a p * (p : ℂ) ^ (-s) + (p : ℂ) ^ ((k : ℂ) - 1 - 2 * s))).prod) • f := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have h1 := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have h2 := h p List.mem_cons_self
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, h1, map_smul]
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply,
      one_apply_eq_self, h2]
    module

lemma op_eig (T : ℕ → V →L[ℂ] V) (k : ℕ) (s : ℂ) (f : V) (a : ℕ → ℂ)
    (h : ∀ p : ℕ, p.Prime → T p f = a p • f) (x : ℕ) : opProd T k s x f = eigProd a k s x • f := by
  unfold opProd eigProd
  rw [list_eig T k s f a _ (fun p hp => h p (by simpa using (List.mem_filter.1 hp).2))]
  congr 1

lemma scalar_of_vec {c : ℕ → ℂ} {f g : V} (hf : f ≠ 0) (h : Tendsto (fun x => c x • f) atTop (𝓝 g)) :
    ∃ l, Tendsto c atTop (𝓝 l) ∧ g = l • f := by
  have hi : inner ℂ f f ≠ (0 : ℂ) := inner_self_ne_zero.2 hf
  have h1 : Tendsto (fun x => inner ℂ f (c x • f) / inner ℂ f f) atTop (𝓝 (inner ℂ f g / inner ℂ f f)) :=
    (Tendsto.inner tendsto_const_nhds h).div_const _
  have h2 : (fun x => inner ℂ f (c x • f) / inner ℂ f f) = c := by
    funext x; rw [inner_smul_right, mul_div_assoc, div_self hi, mul_one]
  rw [h2] at h1
  exact ⟨_, h1, tendsto_nhds_unique h (h1.smul_const f)⟩

lemma op_of_pointwise [FiniteDimensional ℂ V] (S : ℕ → V →L[ℂ] V)
    (h : ∀ f : V, ∃ g : V, Tendsto (fun x => S x f) atTop (𝓝 g)) :
    ∃ A, Tendsto S atTop (𝓝 A) := by
  choose g hg using h
  let b := Module.finBasis ℂ V
  let c : Fin (Module.finrank ℂ V) → StrongDual ℂ V := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  have e : ∀ x, S x = ∑ i, ContinuousLinearMap.smulRightL ℂ V V (c i) (S x (b i)) := by
    intro x
    ext v
    rw [_root_.sum_apply]
    conv_lhs => rw [← b.sum_repr v, map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [c]
  refine ⟨∑ i, ContinuousLinearMap.smulRightL ℂ V V (c i) (g (b i)), ?_⟩
  rw [show S = fun x => ∑ i, ContinuousLinearMap.smulRightL ℂ V V (c i) (S x (b i)) from funext e]
  exact tendsto_finsetSum _ fun i _ =>
    ((ContinuousLinearMap.smulRightL ℂ V V (c i)).continuous.tendsto _).comp (hg (b i))

lemma pointwise_of_eig [FiniteDimensional ℂ V] (T : ℕ → V →L[ℂ] V) (k : ℕ) (s : ℂ)
    (hT : ∀ p : ℕ, p.Prime → (T p : V →ₗ[ℂ] V).IsSymmetric)
    (hC : ∀ p q : ℕ, p.Prime → q.Prime → T p * T q = T q * T p)
    (h : ∀ (f : V) (a : ℕ → ℂ), IsEigenform T f a → ∃ l : ℂ, Tendsto (eigProd a k s) atTop (𝓝 l)) (f : V) :
    ∃ g : V, Tendsto (fun x => opProd T k s x f) atTop (𝓝 g) := by
  have top := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute (ι := Nat.Primes)
    (T := fun p => (T p : V →ₗ[ℂ] V)) (fun p => hT p p.2) (by
      intro p q _
      change (T p : V →ₗ[ℂ] V) * (T q : V →ₗ[ℂ] V) = (T q : V →ₗ[ℂ] V) * (T p : V →ₗ[ℂ] V)
      ext v
      exact congrArg (fun S : V →L[ℂ] V => S v) (hC p q p.2 q.2))
  have hf : f ∈ ⨆ χ : Nat.Primes → ℂ, ⨅ p : Nat.Primes, Module.End.eigenspace (T p : V →ₗ[ℂ] V) (χ p) := by
    rw [top]; trivial
  induction hf using Submodule.iSup_induction' with
  | mem χ v hv =>
    by_cases h0 : v = 0
    · exact ⟨0, by simp [h0]⟩
    · let a : ℕ → ℂ := fun p => if hp : p.Prime then χ ⟨p, hp⟩ else 0
      have ha : ∀ p : ℕ, p.Prime → T p v = a p • v := by
        intro p hp
        have := Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hv ⟨p, hp⟩)
        simpa [a, hp] using this
      obtain ⟨l, hl⟩ := h v a ⟨h0, ha⟩
      refine ⟨l • v, ?_⟩
      simp_rw [op_eig T k s v a ha]
      exact hl.smul_const v
  | zero => exact ⟨0, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨g, hg⟩ := hu
    obtain ⟨g', hg'⟩ := hv
    exact ⟨g + g', by simpa using hg.add hg'⟩

end P273860

open P273860 OMA.S_mo_273860_c2 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_273860_c2.main := by
  intro V _ _ _ T k s hT hC
  have h12 : (∃ A : V →L[ℂ] V, Tendsto (opProd T k s) atTop (𝓝 A)) →
      ∀ f : V, ∃ g : V, Tendsto (fun x => opProd T k s x f) atTop (𝓝 g) := by
    rintro ⟨A, hA⟩ f
    exact ⟨A f, ((ContinuousLinearMap.apply ℂ V f).continuous.tendsto A).comp hA⟩
  have h3 : ∀ A : V →L[ℂ] V, Tendsto (opProd T k s) atTop (𝓝 A) →
      ∀ (f : V) (a : ℕ → ℂ), IsEigenform T f a →
        ∃ l : ℂ, Tendsto (eigProd a k s) atTop (𝓝 l) ∧ A f = l • f := by
    intro A hA f a hf
    have h := ((ContinuousLinearMap.apply ℂ V f).continuous.tendsto A).comp hA
    refine scalar_of_vec hf.1 (c := eigProd a k s) (g := A f) ?_
    simp_rw [← op_eig T k s f a hf.2]
    exact h
  refine ⟨⟨h12, op_of_pointwise _⟩, ⟨?_, ?_⟩, h3⟩
  · rintro ⟨A, hA⟩ f a hf
    obtain ⟨l, hl, -⟩ := h3 A hA f a hf
    exact ⟨l, hl⟩
  · intro h
    exact op_of_pointwise _ (pointwise_of_eig T k s hT hC h)

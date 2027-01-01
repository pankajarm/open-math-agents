import OMAStatements.S_mo_182743_c2
import Mathlib

/-! Each factor L(s + w, chi) has order 0 or 1 at s0 by non-vanishing on Re s >= 1 and the residue of the trivial character. -/

namespace RSPoles
open Filter Topology OMA.S_mo_182743_c2

lemma shift (w s₀ t : ℂ) (h : s₀ + w = t) : Tendsto (fun s : ℂ => s + w) (𝓝[≠] s₀) (𝓝[≠] t) := by
  subst h
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simpa using hs

lemma triv {N : ℕ} [NeZero N] (w s₀ : ℂ) (h : s₀ + w = 1) :
    HasPoleOfOrder (fun s => (1 : DirichletCharacter ℂ N).LFunction (s + w)) s₀ 1 := by
  refine ⟨∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹), ?_, ?_⟩
  · refine Finset.prod_ne_zero_iff.2 fun p hp => ?_
    have hp := (Nat.prime_of_mem_primeFactors hp).one_lt
    intro h
    have : (p : ℂ) = 1 := by
      have := sub_eq_zero.1 h
      rw [eq_comm, inv_eq_one] at this
      exact this
    have : p = 1 := by exact_mod_cast this
    omega
  · have := (DirichletCharacter.LFunctionTrivChar_residue_one (N := N)).comp (shift w s₀ 1 h)
    refine this.congr fun s => ?_
    have : s + w - 1 = s - s₀ := by rw [← h]; ring
    simp [this, DirichletCharacter.LFunctionTrivChar]

lemma regular {f : ℂ → ℂ} {s₀ : ℂ} (hf : ContinuousAt f s₀) (h : f s₀ ≠ 0) : HasPoleOfOrder f s₀ 0 :=
  ⟨f s₀, h, by simpa using hf.tendsto.mono_left nhdsWithin_le_nhds⟩

lemma diffAt {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (w v s₀ : ℂ) (h : χ = 1 → s₀ ≠ 1 - w - v) :
    DifferentiableAt ℂ (fun s => χ.LFunction (s + w + v)) s₀ := by
  have h1 : DifferentiableAt ℂ χ.LFunction (s₀ + w + v) := by
    refine DirichletCharacter.differentiableAt_LFunction χ _ ?_
    by_cases hχ : χ = 1
    · left; intro h2; exact h hχ (by rw [← h2]; ring)
    · exact Or.inr hχ
  exact h1.comp s₀ (by fun_prop)

lemma hprod {ι : Type} [Fintype ι] (f : ι → ℂ → ℂ) (s₀ : ℂ) (k : ι → ℕ)
    (h : ∀ i, HasPoleOfOrder (f i) s₀ (k i)) : HasPoleOfOrder (fun s => ∏ i, f i s) s₀ (∑ i, k i) := by
  choose c hc ht using h
  refine ⟨∏ i, c i, Finset.prod_ne_zero_iff.2 fun i _ => hc i, ?_⟩
  refine (tendsto_finsetProd _ fun i _ => ht i).congr fun s => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

open Classical in
lemma tempered {N n m : ℕ} [NeZero N] (χ : Fin n → DirichletCharacter ℂ N) (a : Fin n → ℂ)
    (ψ : Fin m → DirichletCharacter ℂ N) (b : Fin m → ℂ) (s₀ : ℂ)
    (hr : ∀ i j, 1 ≤ (s₀ + a i + b j).re) :
    HasPoleOfOrder (rsL χ a ψ b) s₀
          {x : Fin n × Fin m | χ x.1 * ψ x.2 = 1 ∧ s₀ = 1 - a x.1 - b x.2}.ncard := by
  have h := hprod (fun (x : Fin n × Fin m) s => (χ x.1 * ψ x.2).LFunction (s + a x.1 + b x.2)) s₀
    (fun x => if χ x.1 * ψ x.2 = 1 ∧ s₀ = 1 - a x.1 - b x.2 then 1 else 0) (fun x => by
      split_ifs with hx
      · rw [hx.1]
        have := triv (N := N) (a x.1 + b x.2) s₀ (by rw [hx.2]; ring)
        simpa only [add_assoc] using this
      · have hx' : χ x.1 * ψ x.2 = 1 → s₀ ≠ 1 - a x.1 - b x.2 := fun h1 h2 => hx ⟨h1, h2⟩
        refine regular (diffAt _ _ _ _ hx').continuousAt ?_
        refine DirichletCharacter.LFunction_ne_zero_of_one_le_re _ ?_ (hr _ _)
        by_cases h1 : χ x.1 * ψ x.2 = 1
        · right; intro h2; exact hx' h1 (by rw [← h2]; ring)
        · exact Or.inl h1)
  have e : (∑ x : Fin n × Fin m, if χ x.1 * ψ x.2 = 1 ∧ s₀ = 1 - a x.1 - b x.2 then 1 else 0) =
      {x : Fin n × Fin m | χ x.1 * ψ x.2 = 1 ∧ s₀ = 1 - a x.1 - b x.2}.ncard := by
    rw [Set.ncard_eq_toFinset_card', Finset.sum_boole]
    simp
  rw [e] at h
  have e2 : rsL χ a ψ b = fun s => ∏ x : Fin n × Fin m, (χ x.1 * ψ x.2).LFunction (s + a x.1 + b x.2) := by
    funext s; rw [Fintype.prod_prod_type]; rfl
  rw [e2]; exact h

lemma half (s : ℂ) : rsL (N := 1) (n := 2) (m := 1) (fun _ => 1) ![1 / 2, -1 / 2] (fun _ => 1) (fun _ => 0) s =
    riemannZeta (s + 1 / 2) * riemannZeta (s + -1 / 2) := by
  simp [rsL, Fin.prod_univ_two, DirichletCharacter.LFunction_modOne_eq]

lemma zpole (w s₀ : ℂ) (h : s₀ + w = 1) : Tendsto (fun s => (s - s₀) * riemannZeta (s + w)) (𝓝[≠] s₀) (𝓝 1) := by
  refine (riemannZeta_residue_one.comp (shift w s₀ 1 h)).congr fun s => ?_
  have : s + w - 1 = s - s₀ := by rw [← h]; ring
  simp [this]

lemma zreg (w s₀ : ℂ) (h : s₀ + w ≠ 1) :
    Tendsto (fun s => riemannZeta (s + w)) (𝓝[≠] s₀) (𝓝 (riemannZeta (s₀ + w))) := by
  have h1 : DifferentiableAt ℂ (fun s => riemannZeta (s + w)) s₀ :=
    (differentiableAt_riemannZeta h).comp s₀ (by fun_prop)
  exact h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

end RSPoles

open RSPoles OMA.S_mo_182743_c2 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_182743_c2.main := by
  refine ⟨fun N n m _ χ a ψ b => ⟨fun s hs => ?_, fun s₀ h => ?_, fun h s₀ => ?_, fun ha hb s₀ hs => ?_⟩, ?_, ?_, ?_⟩
  · refine hasProd_prod fun i _ => hasProd_prod fun j _ => ?_
    have := DirichletCharacter.LSeries_eulerProduct_hasProd (χ i * ψ j) (hs i j)
    rw [← DirichletCharacter.LFunction_eq_LSeries _ (hs i j)] at this
    simpa using this
  · exact DifferentiableAt.fun_finsetProd fun i _ => DifferentiableAt.fun_finsetProd fun j _ =>
      diffAt _ _ _ _ (h i j)
  · exact DifferentiableAt.fun_finsetProd fun i _ => DifferentiableAt.fun_finsetProd fun j _ =>
      diffAt _ _ _ _ (fun h1 => (h i j h1).elim)
  · exact tempered χ a ψ b s₀ fun i j => by simp [ha, hb, hs]
  · have := tempered (N := 1) (n := 2) (m := 1) (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0) 1 (by simp)
    simpa [Set.ncard_univ] using this
  · refine ⟨riemannZeta 0, by rw [riemannZeta_zero]; norm_num, ?_⟩
    have h1 := (zpole (1 / 2) (1 / 2) (by norm_num)).mul (zreg (-1 / 2) (1 / 2) (by norm_num))
    have e : (1 / 2 : ℂ) + -1 / 2 = 0 := by norm_num
    rw [e, one_mul] at h1
    refine h1.congr fun s => ?_
    rw [half]; ring
  · refine ⟨riemannZeta 2, riemannZeta_ne_zero_of_one_le_re (by norm_num), ?_⟩
    have h1 := (zpole (-1 / 2) (3 / 2) (by norm_num)).mul (zreg (1 / 2) (3 / 2) (by norm_num))
    have e : (3 / 2 : ℂ) + 1 / 2 = 2 := by norm_num
    rw [e, one_mul] at h1
    refine h1.congr fun s => ?_
    rw [half]; ring

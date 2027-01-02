import OMAStatements.S_mo_294283_c2
import Mathlib

namespace BGApprox

open OMA.S_mo_294283_c2

variable {G : Type} [Group G] {m : ℕ}

private lemma mem_fix (g : G) (v : V G m) : v ∈ fixedBy m g ↔ act g v = v := by
  unfold fixedBy; rw [LinearMap.mem_ker]; exact sub_eq_zero

private lemma act_one (v : V G m) : act 1 v = v := by
  ext z; change v (z.1 * 1, z.2) = v z; rw [mul_one]

private lemma act_mul (g h : G) (v : V G m) : act (g * h) v = act g (act h v) := by
  ext z; change v (z.1 * (g * h), z.2) = v (z.1 * g * h, z.2); rw [mul_assoc]

private lemma stab {v : V G m} (hv : v ∈ U G m) (g : G) : act g v ∈ U G m := by
  intro h hh hm
  rw [mem_fix] at hm
  refine hv (g⁻¹ * h * g) ?_ ?_
  · intro h1
    apply hh
    have : h = g * (g⁻¹ * h * g) * g⁻¹ := by group
    rw [this, h1]; group
  · rw [mem_fix, act_mul, act_mul, hm, ← act_mul, inv_mul_cancel, act_one]

/-- Vectors supported at the identity element. -/
private noncomputable def delta [DecidableEq G] : (Fin m → ℂ) →ₗ[ℂ] V G m where
  toFun c := fun z => if z.1 = 1 then c z.2 else 0
  map_add' c d := by ext z; by_cases h : z.1 = 1 <;> simp [h]
  map_smul' c d := by ext z; by_cases h : z.1 = 1 <;> simp [h]

private lemma codim [Finite G] (g : G) (hg : g ≠ 1) :
    Module.finrank ℂ (fixedBy m g) + m ≤ Module.finrank ℂ (V G m) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let F : (fixedBy m g) × (Fin m → ℂ) →ₗ[ℂ] V G m := LinearMap.coprod (fixedBy m g).subtype delta
  have hF : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨w, hw⟩, c⟩ h
    have h' : w + delta c = 0 := by simpa [F] using h
    rw [mem_fix] at hw
    have hc : c = 0 := by
      ext i
      have e1 := congrFun h' (1, i)
      have e2 := congrFun h' (g, i)
      have e3 : w (1 * g, i) = w (1, i) := congrFun hw (1, i)
      rw [one_mul] at e3
      simp only [delta, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, if_true, hg, if_false,
        add_zero] at e1 e2
      rw [← e3, e2, zero_add] at e1
      exact e1
    subst hc
    simp only [map_zero, add_zero] at h'
    subst h'; rfl
  have := LinearMap.finrank_le_finrank_of_injective hF
  rwa [Module.finrank_prod, Module.finrank_fin_fun] at this

private lemma conn [Fintype G] (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E + 1 < 2 * m) (f : E → V G m) (hf : ContDiff ℝ 1 f) (A : Set E)
    (hA : ∀ x ∈ A, f x ∈ U G m) :
    ∃ p ∈ U G m, ∀ x ∈ A, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • f x + t • p ∈ U G m := by
  let Φ : ∀ g : G, E × ℝ × (fixedBy m g) → V G m := fun g z => (z.2.2 : V G m) - z.2.1 • f z.1
  have hΦ : ∀ g, ContDiff ℝ 1 (Φ g) := by
    intro g
    have h1 : ContDiff ℝ 1 (fun z : E × ℝ × (fixedBy m g) => (z.2.2 : V G m)) :=
      (((fixedBy m g).subtype.restrictScalars ℝ).toContinuousLinearMap.contDiff).comp (contDiff_snd.comp contDiff_snd)
    exact h1.sub ((contDiff_fst.comp contDiff_snd).smul (hf.comp contDiff_fst))
  have hd : dimH (⋃ g ∈ {g : G | g ≠ 1}, Set.range (Φ g)) < Module.finrank ℝ (V G m) := by
    have hfin : Module.finrank ℝ (V G m) = 2 * Module.finrank ℂ (V G m) := by
      rw [← Module.finrank_mul_finrank ℝ ℂ (V G m), Complex.finrank_real_complex]
    have hle : dimH (⋃ g ∈ {g : G | g ≠ 1}, Set.range (Φ g)) ≤ ((Module.finrank ℝ (V G m) - 1 : ℕ) : ENNReal) := by
      rw [dimH_bUnion (Set.to_countable _)]
      refine iSup₂_le fun g hg => (hΦ g).dimH_range_le.trans ?_
      have h1 := codim (m := m) g hg
      have h2 : Module.finrank ℝ (fixedBy m g) = 2 * Module.finrank ℂ (fixedBy m g) := by
        rw [← Module.finrank_mul_finrank ℝ ℂ (fixedBy m g), Complex.finrank_real_complex]
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, h2, hfin]
      exact_mod_cast (by omega)
    refine hle.trans_lt ?_
    have h3 : 0 < Module.finrank ℂ (V G m) := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_pos Fintype.card_pos (by omega)
    exact_mod_cast (by omega)
  obtain ⟨p, hp⟩ := (dense_compl_of_dimH_lt_finrank hd).nonempty
  simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hp
  refine ⟨p, ?_, ?_⟩
  · intro g hg hm
    exact hp g hg ⟨(0, 0, ⟨p, hm⟩), by simp [Φ]⟩
  · rintro x hx t ⟨ht0, ht1⟩ g hg hm
    rcases eq_or_lt_of_le ht0 with h | h
    · subst h
      apply hA x hx g hg
      simpa using hm
    · apply hp g hg
      have hm' : t⁻¹ • ((1 - t) • f x + t • p) ∈ fixedBy m g :=
        ((fixedBy m g).restrictScalars ℝ).smul_mem _ hm
      refine ⟨(x, t⁻¹ * (1 - t), ⟨_, hm'⟩), ?_⟩
      change t⁻¹ • ((1 - t) • f x + t • p) - (t⁻¹ * (1 - t)) • f x = p
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ h.ne', one_smul]; abel

private lemma interp {ι : Type} (S : Finset (ι → ℂ)) (u : ι → ℂ) (hu : u ∉ S) :
    ∃ q : MvPolynomial ι ℂ, MvPolynomial.eval u q = 1 ∧ ∀ s ∈ S, MvPolynomial.eval s q = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert s S _ ih =>
    rw [Finset.mem_insert, not_or] at hu
    obtain ⟨q, h1, h2⟩ := ih hu.2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu.1
    have hi' : u i - s i ≠ 0 := sub_ne_zero.2 hi
    refine ⟨q * (MvPolynomial.C (u i - s i)⁻¹ * (MvPolynomial.X i - MvPolynomial.C (s i))), ?_, ?_⟩
    · simp [h1, hi']
    · intro r hr
      rcases Finset.mem_insert.1 hr with rfl | hr
      · simp
      · simp [h2 r hr]

/-- The action on polynomials. -/
private noncomputable def pact (g : G) (P : MvPolynomial (G × Fin m) ℂ) : MvPolynomial (G × Fin m) ℂ :=
  MvPolynomial.rename (fun z => (z.1 * g, z.2)) P

private lemma eval_pact (g : G) (P : MvPolynomial (G × Fin m) ℂ) (w : V G m) :
    MvPolynomial.eval w (pact g P) = MvPolynomial.eval (act g w) P := by
  unfold pact; rw [MvPolynomial.eval_rename]; rfl

private lemma sep [Finite G] (u v : V G m)
    (h : ∀ P : MvPolynomial (G × Fin m) ℂ, (∀ (g : G) (w : V G m), MvPolynomial.eval (act g w) P = MvPolynomial.eval w P) →
      MvPolynomial.eval u P = MvPolynomial.eval v P) : ∃ g : G, act g u = v := by
  classical
  have : Fintype G := Fintype.ofFinite G
  by_contra hne
  push Not at hne
  obtain ⟨q, h1, h2⟩ := interp (Finset.univ.image fun g : G => act g v) u (by
    intro hm
    obtain ⟨g, -, hg⟩ := Finset.mem_image.1 hm
    apply hne g⁻¹
    rw [← hg, ← act_mul, inv_mul_cancel, act_one])
  have hev : ∀ w : V G m, MvPolynomial.eval w (∏ g : G, pact g (1 - q)) =
      ∏ g : G, (1 - MvPolynomial.eval (act g w) q) := by
    intro w
    rw [map_prod]
    exact Finset.prod_congr rfl fun g _ => by rw [eval_pact]; simp
  have := h (∏ g : G, pact g (1 - q)) (by
    intro g w
    rw [hev, hev]
    refine Fintype.prod_equiv (Equiv.mulRight g) _ _ fun k => ?_
    change _ = 1 - MvPolynomial.eval (act (k * g) w) q
    rw [act_mul])
  rw [hev, hev, Finset.prod_eq_zero (Finset.mem_univ (1 : G)) (by rw [act_one, h1, sub_self])] at this
  rw [Finset.prod_eq_one (fun g _ => by
    rw [h2 _ (Finset.mem_image.2 ⟨g, Finset.mem_univ _, rfl⟩), sub_zero])] at this
  exact zero_ne_one this

end BGApprox

open OMA.S_mo_294283_c2 BGApprox in
theorem OMA.solution : type_of% @OMA.S_mo_294283_c2.main := by
  intro G _ _ m
  refine ⟨fun v => ⟨act_one v, fun g h => act_mul g h v⟩, fun v hv g => ⟨stab hv g, fun h => ?_⟩, codim, ?_, ?_⟩
  · by_contra hg
    exact hv g hg ((mem_fix g v).2 h)
  · intro E _ _ _ hE f hf A hA
    exact conn E hE f hf A hA
  · intro u v
    refine ⟨?_, sep u v⟩
    rintro ⟨g, rfl⟩ P hP
    exact (hP g u).symm

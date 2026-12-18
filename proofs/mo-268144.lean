import OMAStatements.S_mo_268144
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_mo_268144

namespace OMA.S_mo_268144.Proof

/-! ### Basic helpers -/

private lemma cornerInterior_subset_model (m k : ℕ) : cornerInterior m k ⊆ cornerModel m k :=
  fun _ hx i hi => (hx i hi).le

private lemma isOpen_cornerInterior (m k : ℕ) : IsOpen (cornerInterior m k) := by
  have heq : cornerInterior m k = ⋂ i ∈ bdyIndices m k, {x : Fin m → ℝ | 0 < x i} := by
    ext x
    simp only [cornerInterior, Set.mem_setOf_eq, Set.mem_iInter, bdyIndices, Finset.mem_filter,
      Finset.mem_univ, true_and]
  rw [heq]
  exact Set.Finite.isOpen_biInter (Finset.finite_toSet _) fun i _ =>
    isOpen_lt continuous_const (continuous_apply i)

private lemma prod_pos_of_interior {m k : ℕ} {x : Fin m → ℝ} (hx : x ∈ cornerInterior m k)
    (a : Fin m → ℕ) : 0 < ∏ i ∈ bdyIndices m k, (x i) ^ a i := by
  apply Finset.prod_pos
  intro i hi
  simp only [bdyIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact pow_pos (hx i hi) _

/-! ### Parts 1–2: Hierarchy inclusions -/

private lemma p1 (m k n l : ℕ) (f : (Fin m → ℝ) → (Fin n → ℝ))
    (hf : IsStronglySmooth m k n l f) : IsJoyceSmooth m k n l f := by
  refine ⟨hf.1, fun u hu j hj => ?_⟩
  rcases hf.2 u hu j hj with ⟨V, hVo, huV, hzero | ⟨a, F, _, hFc, hFp, hFeq⟩⟩
  · exact ⟨V, hVo, huV, Or.inl hzero⟩
  · exact ⟨V, hVo, huV, Or.inr ⟨a, F, hFc, hFp, hFeq⟩⟩

private lemma p2 (m k n l : ℕ) (f : (Fin m → ℝ) → (Fin n → ℝ))
    (hf : IsJoyceSmooth m k n l f) : IsWeaklySmooth m k n l f := hf.1

/-! ### Parts 3–5: Separating examples -/

private lemma contDiff_sqMap : ContDiff ℝ (⊤ : ℕ∞) sqMap := by
  rw [contDiff_pi]
  intro _
  exact (contDiff_apply ℝ ℝ 0).pow 2

private lemma contDiff_addMap : ContDiff ℝ (⊤ : ℕ∞) addMap := by
  rw [contDiff_pi]
  intro _
  exact (contDiff_apply ℝ ℝ 0).add (contDiff_apply ℝ ℝ 1)

private lemma p3 : IsWeaklySmooth 1 0 1 1 sqMap ∧ ¬ IsJoyceSmooth 1 0 1 1 sqMap := by
  constructor
  · refine ⟨fun x _ j _ => sq_nonneg (x 0), Set.univ, isOpen_univ, Set.subset_univ _,
      contDiff_sqMap.contDiffOn⟩
  · intro hJ
    have h0 : (0 : Fin 1 → ℝ) ∈ cornerModel 1 0 := fun _ hi => absurd hi (Nat.not_lt_zero _)
    rcases hJ.2 0 h0 0 Nat.zero_lt_one with ⟨V, hVo, h0V, hzero | ⟨a, F, _, hFp, hFeq⟩⟩
    · rcases Metric.isOpen_iff.mp hVo 0 h0V with ⟨ε, hε, hball⟩
      let x : Fin 1 → ℝ := fun _ => ε / 2
      have hxV : x ∈ V := hball (by
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro i; simp [x, abs_of_pos hε]; linarith)
      have hxM : x ∈ cornerModel 1 0 := fun _ hi => absurd hi (Nat.not_lt_zero _)
      have hsq := hzero x ⟨hxV, hxM⟩
      simp only [sqMap, x] at hsq
      have : 0 < (ε / 2) ^ 2 := by positivity
      linarith
    · have hEq0 := hFeq 0 ⟨h0V, h0⟩
      have hbdy : bdyIndices 1 0 = ∅ := by
        ext i; simp [bdyIndices]
      rw [hbdy, Finset.prod_empty, mul_one] at hEq0
      simp only [sqMap, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hEq0
      linarith [hFp 0 h0V]

private lemma p4 : IsWeaklySmooth 2 2 1 1 addMap ∧ ¬ IsJoyceSmooth 2 2 1 1 addMap := by
  constructor
  · refine ⟨fun x hx j _ => add_nonneg (hx 0 (by decide)) (hx 1 (by decide)),
      Set.univ, isOpen_univ, Set.subset_univ _, contDiff_addMap.contDiffOn⟩
  · intro hJ
    have h0 : (0 : Fin 2 → ℝ) ∈ cornerModel 2 2 := fun _ _ => le_refl 0
    rcases hJ.2 0 h0 0 Nat.zero_lt_one with ⟨V, hVo, h0V, hzero | ⟨a, F, _, hFp, hFeq⟩⟩
    · rcases Metric.isOpen_iff.mp hVo 0 h0V with ⟨ε, hε, hball⟩
      let x : Fin 2 → ℝ := fun _ => ε / 2
      have hxV : x ∈ V := hball (by
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro i; simp [x, abs_of_pos hε]; linarith)
      have hxM : x ∈ cornerModel 2 2 := fun _ _ => by simp [x]; linarith
      have := hzero x ⟨hxV, hxM⟩
      simp only [addMap, x] at this
      linarith
    · rcases Metric.isOpen_iff.mp hVo 0 h0V with ⟨ε, hε, hball⟩
      have hbdy : bdyIndices 2 2 = {0, 1} := by
        ext i; fin_cases i <;> simp [bdyIndices]
      have hEq0 := hFeq 0 ⟨h0V, h0⟩
      rw [hbdy, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)] at hEq0
      simp only [addMap, Pi.zero_apply, add_zero] at hEq0
      have hposF0 : 0 < F 0 := hFp 0 h0V
      have ha_ne : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
        by_contra h
        push_neg at h
        rw [h.1, h.2, pow_zero, mul_one, mul_one] at hEq0
        linarith
      rcases ha_ne with ha0 | ha1
      · let x : Fin 2 → ℝ := fun i => if i = 0 then 0 else ε / 2
        have hxV : x ∈ V := hball (by
          rw [Metric.mem_ball, dist_pi_lt_iff hε]
          intro i; fin_cases i <;> simp [x, abs_of_pos hε] <;> linarith)
        have hxM : x ∈ cornerModel 2 2 := fun i _ => by fin_cases i <;> simp [x]; linarith
        have hEqx := hFeq x ⟨hxV, hxM⟩
        rw [hbdy, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)] at hEqx
        simp only [addMap, x, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), zero_add,
          zero_pow ha0, zero_mul, mul_zero] at hEqx
        linarith
      · let x : Fin 2 → ℝ := fun i => if i = 0 then ε / 2 else 0
        have hxV : x ∈ V := hball (by
          rw [Metric.mem_ball, dist_pi_lt_iff hε]
          intro i; fin_cases i <;> simp [x, abs_of_pos hε] <;> linarith)
        have hxM : x ∈ cornerModel 2 2 := fun i _ => by fin_cases i <;> simp [x]; linarith
        have hEqx := hFeq x ⟨hxV, hxM⟩
        rw [hbdy, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)] at hEqx
        simp only [addMap, x, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), add_zero,
          zero_pow ha1, mul_zero] at hEqx
        linarith

private lemma p5 : IsInteriorJoyceSmooth 1 1 1 1 sqMap ∧ ¬ IsStronglySmooth 1 1 1 1 sqMap := by
  constructor
  · refine ⟨⟨fun x _ j _ => sq_nonneg (x 0), Set.univ, isOpen_univ, Set.subset_univ _,
      contDiff_sqMap.contDiffOn⟩, fun u _ j _ => ?_⟩
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ => 2, fun _ => 1,
      contDiffOn_const, fun _ _ => zero_lt_one, fun x _ => ?_⟩
    have hbdy : bdyIndices 1 1 = {0} := by ext i; fin_cases i; simp [bdyIndices]
    rw [hbdy, Finset.prod_singleton, one_mul]; rfl
  · intro hS
    have h0 : (0 : Fin 1 → ℝ) ∈ cornerModel 1 1 := fun _ _ => le_refl 0
    rcases hS.2 0 h0 0 Nat.zero_lt_one with ⟨V, hVo, h0V, hzero | ⟨a, F, hdeg, hFc, hFp, hFeq⟩⟩
    · rcases Metric.isOpen_iff.mp hVo 0 h0V with ⟨ε, hε, hball⟩
      let x : Fin 1 → ℝ := fun _ => ε / 2
      have hxV : x ∈ V := hball (by
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro i; simp [x, abs_of_pos hε]; linarith)
      have hxM : x ∈ cornerModel 1 1 := fun _ _ => by simp [x]; linarith
      have := hzero x ⟨hxV, hxM⟩
      simp only [sqMap, x] at this
      have : 0 < (ε / 2) ^ 2 := by positivity
      linarith
    · have hbdy : bdyIndices 1 1 = {0} := by ext i; fin_cases i; simp [bdyIndices]
      rw [hbdy, Finset.sum_singleton] at hdeg
      have ha0 : a 0 = 0 ∨ a 0 = 1 := by omega
      rcases ha0 with h0a | h1a
      · have hEq0 := hFeq 0 ⟨h0V, h0⟩
        rw [hbdy, Finset.prod_singleton, h0a, pow_zero, mul_one] at hEq0
        simp only [sqMap, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hEq0
        linarith [hFp 0 h0V]
      · -- For small t > 0, t^2 = F(const t) * t, so F(const t) = t → 0, contradicting F 0 > 0.
        have hFcont : ContinuousAt F 0 := (hFc.continuousOn).continuousAt (hVo.mem_nhds h0V)
        have hF0 : 0 < F 0 := hFp 0 h0V
        rcases Metric.continuousAt_iff.mp hFcont (F 0 / 2) (half_pos hF0) with ⟨δ1, hδ1, hcont⟩
        rcases Metric.isOpen_iff.mp hVo 0 h0V with ⟨δ2, hδ2, hball⟩
        let t := min (min (δ1 / 2) (δ2 / 2)) (F 0 / 4)
        have ht_pos : 0 < t := lt_min (lt_min (half_pos hδ1) (half_pos hδ2)) (by linarith)
        let x : Fin 1 → ℝ := fun _ => t
        have hxV : x ∈ V := hball (by
          rw [Metric.mem_ball, dist_pi_lt_iff hδ2]
          intro i; simp [x, abs_of_pos ht_pos]
          have : t ≤ δ2 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
          linarith)
        have hxM : x ∈ cornerModel 1 1 := fun _ _ => by simp [x]; linarith
        have hEqx := hFeq x ⟨hxV, hxM⟩
        rw [hbdy, Finset.prod_singleton, h1a, pow_one] at hEqx
        simp only [sqMap, x] at hEqx
        have hFx : F x = t := by
          have : t * (t - F x) = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · linarith
          · linarith
        have hdist : dist x 0 < δ1 := by
          rw [dist_pi_lt_iff hδ1]
          intro i; simp [x, abs_of_pos ht_pos]
          have : t ≤ δ1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
          linarith
        have hFdist := hcont hdist
        rw [hFx, Real.dist_eq, abs_lt] at hFdist
        have ht_le : t ≤ F 0 / 4 := min_le_right _ _
        linarith

/-! ### Parts 6–11: Categorical closure (id, comp, terminal, bdyIncl) -/

private lemma p6 (m k : ℕ) : IsStronglySmooth m k m k id := by
  refine ⟨⟨fun _ hx => hx, Set.univ, isOpen_univ, Set.subset_univ _, contDiff_id.contDiffOn⟩,
    fun u _ j hj => ?_⟩
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, Or.inr ⟨fun i => if i = j then 1 else 0,
    fun _ => 1, ?_, contDiffOn_const, fun _ _ => zero_lt_one, fun x _ => ?_⟩⟩
  · have hjmem : j ∈ bdyIndices m k := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [Finset.sum_ite_eq', if_pos hjmem]
  · have hjmem : j ∈ bdyIndices m k := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [one_mul, Finset.prod_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro h; exact absurd hjmem h

private lemma p7 (m k n l p r : ℕ) (f : (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin p → ℝ))
    (hf : IsWeaklySmooth m k n l f) (hg : IsWeaklySmooth n l p r g) :
    IsWeaklySmooth m k p r (g ∘ f) := by
  rcases hf with ⟨hfM, Uf, hUfo, hUfM, hfC⟩
  rcases hg with ⟨hgM, Ug, hUgo, hUgM, hgC⟩
  refine ⟨hgM.comp hfM, Uf ∩ f ⁻¹' Ug, ?_, ?_, ?_⟩
  · exact hfC.continuousOn.isOpen_inter_preimage hUfo hUgo
  · intro x hx
    exact ⟨hUfM hx, hUgM (hfM hx)⟩
  · exact hgC.comp (hfC.mono Set.inter_subset_left) Set.inter_subset_right

private lemma contDiffOn_prod_pow {m : ℕ} {V : Set (Fin m → ℝ)} {ι : Type*}
    (s : Finset ι) (F : ι → (Fin m → ℝ) → ℝ) (b : ι → ℕ)
    (hF : ∀ j ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (F j) V) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∏ j ∈ s, (F j x) ^ b j) V := by
  classical
  induction s using Finset.induction with
  | empty => simp [contDiffOn_const]
  | @insert j s hjs ih =>
    have heq : (fun x => ∏ q ∈ insert j s, (F q x) ^ b q) =
        (fun x => (F j x) ^ b j * ∏ q ∈ s, (F q x) ^ b q) := by
      funext x; exact Finset.prod_insert hjs
    rw [heq]
    exact ((hF j (Finset.mem_insert_self j s)).pow (b j)).mul
      (ih fun q hq => hF q (Finset.mem_insert_of_mem hq))

private lemma p8 (m k n l p r : ℕ) (f : (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin p → ℝ))
    (hf : IsJoyceSmooth m k n l f) (hg : IsJoyceSmooth n l p r g) :
    IsJoyceSmooth m k p r (g ∘ f) := by
  classical
  refine ⟨p7 m k n l p r f g hf.1 hg.1, fun u hu q hq => ?_⟩
  rcases hf.1 with ⟨hfM, Uf, hUfo, hUfM, hfC⟩
  rcases hg.2 (f u) (hfM hu) q hq with ⟨Vg, hVgo, hfuVg, hgzero | ⟨b, G, hGc, hGp, hGeq⟩⟩
  · let V := Uf ∩ f ⁻¹' Vg
    have hVo : IsOpen V := hfC.continuousOn.isOpen_inter_preimage hUfo hVgo
    have huV : u ∈ V := ⟨hUfM hu, hfuVg⟩
    refine ⟨V, hVo, huV, Or.inl fun x hx => hgzero (f x) ⟨hx.1.2, hfM hx.2⟩⟩
  · -- For each j ∈ bdyIndices n l, choose V_j around u.
    have hchoose : ∀ j : Fin n, j ∈ bdyIndices n l →
        ∃ Vj : Set (Fin m → ℝ), IsOpen Vj ∧ u ∈ Vj ∧
          ((∀ x ∈ Vj ∩ cornerModel m k, f x j = 0) ∨
           ∃ (a : Fin m → ℕ) (F : (Fin m → ℝ) → ℝ),
             ContDiffOn ℝ (⊤ : ℕ∞) F Vj ∧ (∀ x ∈ Vj, 0 < F x) ∧
             ∀ x ∈ Vj ∩ cornerModel m k, f x j = F x * ∏ i ∈ bdyIndices m k, (x i) ^ a i) :=
      fun j hj => hf.2 u hu j (Finset.mem_filter.mp hj).2
    choose Vf hVfo huVf hVfeq using hchoose
    let V : Set (Fin m → ℝ) := (Uf ∩ f ⁻¹' Vg) ∩ ⋂ (j : Fin n) (hj : j ∈ bdyIndices n l), Vf j hj
    have hVo : IsOpen V :=
      (hfC.continuousOn.isOpen_inter_preimage hUfo hVgo).inter
        (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun hj => hVfo j hj)
    have huV : u ∈ V := ⟨⟨hUfM hu, hfuVg⟩, Set.mem_iInter₂.mpr fun j hj => huVf j hj⟩
    by_cases hzero_branch : ∃ (j : Fin n) (hj : j ∈ bdyIndices n l),
        b j ≠ 0 ∧ ∀ x ∈ Vf j hj ∩ cornerModel m k, f x j = 0
    · rcases hzero_branch with ⟨j0, hj0, hbj0, hf0⟩
      refine ⟨V, hVo, huV, Or.inl fun x hx => ?_⟩
      have hfxVg : f x ∈ Vg := hx.1.1.2
      have hfxM : f x ∈ cornerModel n l := hfM hx.2
      rw [Function.comp_apply, hGeq (f x) ⟨hfxVg, hfxM⟩]
      have hfj0 : f x j0 = 0 := hf0 x ⟨Set.mem_iInter₂.mp hx.1.2 j0 hj0, hx.2⟩
      have hprod0 : ∏ j ∈ bdyIndices n l, (f x j) ^ b j = 0 :=
        Finset.prod_eq_zero hj0 (by rw [hfj0, zero_pow hbj0])
      rw [hprod0, mul_zero]
    · push_neg at hzero_branch
      -- For every j ∈ bdyIndices n l with b j ≠ 0, f_j has a positive factorization.
      -- For j with b j = 0, use a = 0, F = 1.
      have hpos_j : ∀ (j : Fin n) (hj : j ∈ bdyIndices n l),
          ∃ (aj : Fin m → ℕ) (Fj : (Fin m → ℝ) → ℝ),
            ContDiffOn ℝ (⊤ : ℕ∞) Fj V ∧ (∀ x ∈ V, 0 < Fj x) ∧
            ∀ x ∈ V ∩ cornerModel m k,
              (f x j) ^ b j = (Fj x) ^ b j * ∏ i ∈ bdyIndices m k, (x i) ^ (b j * aj i) := by
        intro j hj
        by_cases hbj : b j = 0
        · refine ⟨fun _ => 0, fun _ => 1, contDiffOn_const, fun _ _ => zero_lt_one, fun x _ => ?_⟩
          simp [hbj]
        · rcases hVfeq j hj with hfj0 | ⟨aj, Fj, hFjc, hFjp, hFjeq⟩
          · rcases hzero_branch j hj hbj with ⟨x0, hx0, hne⟩
            exact absurd (hfj0 x0 hx0) hne
          · have hsub : V ⊆ Vf j hj := fun x hx => Set.mem_iInter₂.mp hx.2 j hj
            refine ⟨aj, Fj, hFjc.mono hsub, fun x hx => hFjp x (hsub hx), fun x hx => ?_⟩
            rw [hFjeq x ⟨hsub hx.1, hx.2⟩, mul_pow, ← Finset.prod_pow]
            congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← pow_mul, mul_comm]
      choose aF FF hFFc hFFp hFFeq using hpos_j
      let a : Fin m → ℕ := fun i => ∑ j ∈ (bdyIndices n l).attach, b j.1 * aF j.1 j.2 i
      let F : (Fin m → ℝ) → ℝ := fun x =>
        G (f x) * ∏ j ∈ (bdyIndices n l).attach, (FF j.1 j.2 x) ^ b j.1
      refine ⟨V, hVo, huV, Or.inr ⟨a, F, ?_, ?_, ?_⟩⟩
      · have hGf : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => G (f x)) V :=
          hGc.comp (hfC.mono fun x hx => hx.1.1) (fun x hx => hx.1.2)
        have hP : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∏ j ∈ (bdyIndices n l).attach, (FF j.1 j.2 x) ^ b j.1) V :=
          contDiffOn_prod_pow (bdyIndices n l).attach (fun j => FF j.1 j.2) (fun j => b j.1)
            (fun j _ => hFFc j.1 j.2)
        exact hGf.mul hP
      · intro x hx
        exact mul_pos (hGp (f x) hx.1.2)
          (Finset.prod_pos fun j _ => pow_pos (hFFp j.1 j.2 x hx) _)
      · intro x hx
        rw [Function.comp_apply, hGeq (f x) ⟨hx.1.1.2, hfM hx.2⟩]
        dsimp only [F, a]
        have h1 : ∏ j ∈ bdyIndices n l, (f x j) ^ b j =
            ∏ j ∈ (bdyIndices n l).attach, (f x j.1) ^ b j.1 :=
          (Finset.prod_attach (bdyIndices n l) (fun j => (f x j) ^ b j)).symm
        rw [h1]
        have h2 : ∏ j ∈ (bdyIndices n l).attach, (f x j.1) ^ b j.1 =
            (∏ j ∈ (bdyIndices n l).attach, (FF j.1 j.2 x) ^ b j.1) *
            ∏ j ∈ (bdyIndices n l).attach, ∏ i ∈ bdyIndices m k, (x i) ^ (b j.1 * aF j.1 j.2 i) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ => hFFeq j.1 j.2 x hx
        rw [h2, ← mul_assoc]
        congr 1
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.prod_pow_eq_pow_sum]

private lemma p9 (m k n l p r : ℕ) (f : (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin p → ℝ))
    (hf : IsStronglySmooth m k n l f) (hg : IsStronglySmooth n l p r g) :
    IsStronglySmooth m k p r (g ∘ f) := by
  classical
  refine ⟨p7 m k n l p r f g hf.1 hg.1, fun u hu q hq => ?_⟩
  rcases hf.1 with ⟨hfM, Uf, hUfo, hUfM, hfC⟩
  rcases hg.2 (f u) (hfM hu) q hq with ⟨Vg, hVgo, hfuVg, hgzero | ⟨b, G, hbdeg, hGc, hGp, hGeq⟩⟩
  · let V := Uf ∩ f ⁻¹' Vg
    have hVo : IsOpen V := hfC.continuousOn.isOpen_inter_preimage hUfo hVgo
    have huV : u ∈ V := ⟨hUfM hu, hfuVg⟩
    refine ⟨V, hVo, huV, Or.inl fun x hx => hgzero (f x) ⟨hx.1.2, hfM hx.2⟩⟩
  · have hchoose : ∀ j : Fin n, j ∈ bdyIndices n l →
        ∃ Vj : Set (Fin m → ℝ), IsOpen Vj ∧ u ∈ Vj ∧
          ((∀ x ∈ Vj ∩ cornerModel m k, f x j = 0) ∨
           ∃ (a : Fin m → ℕ) (F : (Fin m → ℝ) → ℝ),
             (∑ i ∈ bdyIndices m k, a i) ≤ 1 ∧
             ContDiffOn ℝ (⊤ : ℕ∞) F Vj ∧ (∀ x ∈ Vj, 0 < F x) ∧
             ∀ x ∈ Vj ∩ cornerModel m k, f x j = F x * ∏ i ∈ bdyIndices m k, (x i) ^ a i) :=
      fun j hj => hf.2 u hu j (Finset.mem_filter.mp hj).2
    choose Vf hVfo huVf hVfeq using hchoose
    let V : Set (Fin m → ℝ) := (Uf ∩ f ⁻¹' Vg) ∩ ⋂ (j : Fin n) (hj : j ∈ bdyIndices n l), Vf j hj
    have hVo : IsOpen V :=
      (hfC.continuousOn.isOpen_inter_preimage hUfo hVgo).inter
        (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun hj => hVfo j hj)
    have huV : u ∈ V := ⟨⟨hUfM hu, hfuVg⟩, Set.mem_iInter₂.mpr fun j hj => huVf j hj⟩
    by_cases hzero_branch : ∃ (j : Fin n) (hj : j ∈ bdyIndices n l),
        b j ≠ 0 ∧ ∀ x ∈ Vf j hj ∩ cornerModel m k, f x j = 0
    · rcases hzero_branch with ⟨j0, hj0, hbj0, hf0⟩
      refine ⟨V, hVo, huV, Or.inl fun x hx => ?_⟩
      rw [Function.comp_apply, hGeq (f x) ⟨hx.1.1.2, hfM hx.2⟩]
      have hfj0 : f x j0 = 0 := hf0 x ⟨Set.mem_iInter₂.mp hx.1.2 j0 hj0, hx.2⟩
      have hprod0 : ∏ j ∈ bdyIndices n l, (f x j) ^ b j = 0 :=
        Finset.prod_eq_zero hj0 (by rw [hfj0, zero_pow hbj0])
      rw [hprod0, mul_zero]
    · push_neg at hzero_branch
      have hpos_j : ∀ (j : Fin n) (hj : j ∈ bdyIndices n l),
          ∃ (aj : Fin m → ℕ) (Fj : (Fin m → ℝ) → ℝ),
            (∑ i ∈ bdyIndices m k, aj i) ≤ 1 ∧
            ContDiffOn ℝ (⊤ : ℕ∞) Fj V ∧ (∀ x ∈ V, 0 < Fj x) ∧
            ∀ x ∈ V ∩ cornerModel m k,
              (f x j) ^ b j = (Fj x) ^ b j * ∏ i ∈ bdyIndices m k, (x i) ^ (b j * aj i) := by
        intro j hj
        by_cases hbj : b j = 0
        · refine ⟨fun _ => 0, fun _ => 1, by simp, contDiffOn_const, fun _ _ => zero_lt_one,
            fun x _ => by simp [hbj]⟩
        · rcases hVfeq j hj with hfj0 | ⟨aj, Fj, hajdeg, hFjc, hFjp, hFjeq⟩
          · rcases hzero_branch j hj hbj with ⟨x0, hx0, hne⟩
            exact absurd (hfj0 x0 hx0) hne
          · have hsub : V ⊆ Vf j hj := fun x hx => Set.mem_iInter₂.mp hx.2 j hj
            refine ⟨aj, Fj, hajdeg, hFjc.mono hsub, fun x hx => hFjp x (hsub hx), fun x hx => ?_⟩
            rw [hFjeq x ⟨hsub hx.1, hx.2⟩, mul_pow, ← Finset.prod_pow]
            congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← pow_mul, mul_comm]
      choose aF FF hFFdeg hFFc hFFp hFFeq using hpos_j
      let a : Fin m → ℕ := fun i => ∑ j ∈ (bdyIndices n l).attach, b j.1 * aF j.1 j.2 i
      let F : (Fin m → ℝ) → ℝ := fun x =>
        G (f x) * ∏ j ∈ (bdyIndices n l).attach, (FF j.1 j.2 x) ^ b j.1
      refine ⟨V, hVo, huV, Or.inr ⟨a, F, ?_, ?_, ?_, ?_⟩⟩
      · dsimp only [a]
        rw [Finset.sum_comm]
        calc ∑ j ∈ (bdyIndices n l).attach, ∑ i ∈ bdyIndices m k, b j.1 * aF j.1 j.2 i
            = ∑ j ∈ (bdyIndices n l).attach, b j.1 * ∑ i ∈ bdyIndices m k, aF j.1 j.2 i :=
              Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
          _ ≤ ∑ j ∈ (bdyIndices n l).attach, b j.1 * 1 :=
              Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hFFdeg j.1 j.2)
          _ = ∑ j ∈ bdyIndices n l, b j := by
              simp only [mul_one]; exact Finset.sum_attach (bdyIndices n l) b
          _ ≤ 1 := hbdeg
      · have hGf : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => G (f x)) V :=
          hGc.comp (hfC.mono fun x hx => hx.1.1) (fun x hx => hx.1.2)
        have hP : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∏ j ∈ (bdyIndices n l).attach, (FF j.1 j.2 x) ^ b j.1) V :=
          contDiffOn_prod_pow (bdyIndices n l).attach (fun j => FF j.1 j.2) (fun j => b j.1)
            (fun j _ => hFFc j.1 j.2)
        exact hGf.mul hP
      · intro x hx
        exact mul_pos (hGp (f x) hx.1.2)
          (Finset.prod_pos fun j _ => pow_pos (hFFp j.1 j.2 x hx) _)
      · intro x hx
        rw [Function.comp_apply, hGeq (f x) ⟨hx.1.1.2, hfM hx.2⟩]
        dsimp only [F, a]
        have h1 : ∏ j ∈ bdyIndices n l, (f x j) ^ b j =
            ∏ j ∈ (bdyIndices n l).attach, (f x j.1) ^ b j.1 :=
          (Finset.prod_attach (bdyIndices n l) (fun j => (f x j) ^ b j)).symm
        rw [h1]
        have h2 : ∏ j ∈ (bdyIndices n l).attach, (f x j.1) ^ b j.1 =
            (∏ j ∈ (bdyIndices n l).attach, (FF j.1 j.2 x) ^ b j.1) *
            ∏ j ∈ (bdyIndices n l).attach, ∏ i ∈ bdyIndices m k, (x i) ^ (b j.1 * aF j.1 j.2 i) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ => hFFeq j.1 j.2 x hx
        rw [h2, ← mul_assoc]
        congr 1
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.prod_pow_eq_pow_sum]

private lemma p10 (m k : ℕ) : IsStronglySmooth m k 0 0 (fun _ => Fin.elim0) := by
  refine ⟨⟨fun _ _ i => Fin.elim0 i, Set.univ, isOpen_univ, Set.subset_univ _, ?_⟩,
    fun _ _ j => Fin.elim0 j⟩
  rw [contDiffOn_pi]
  intro i; exact Fin.elim0 i

private lemma p11 (m k : ℕ) : IsStronglySmooth m k (m + 1) (k + 1) (bdyIncl m) := by
  refine ⟨⟨fun x hx j hj => ?_, Set.univ, isOpen_univ, Set.subset_univ _, ?_⟩,
    fun u _ j hj => ?_⟩
  · refine Fin.cases (fun _ => le_refl 0) (fun j' hj => hx j' (Nat.lt_of_succ_lt_succ hj)) j hj
  · rw [contDiffOn_pi]
    intro j
    refine Fin.cases contDiffOn_const (fun j' => (contDiff_apply ℝ ℝ j').contDiffOn) j
  · refine Fin.cases (fun _ => ?_) (fun j' hj => ?_) j hj
    · exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, Or.inl fun _ _ => rfl⟩
    · have hj' : j'.val < k := Nat.lt_of_succ_lt_succ hj
      have hjmem : j' ∈ bdyIndices m k := Finset.mem_filter.mpr ⟨Finset.mem_univ j', hj'⟩
      refine ⟨Set.univ, isOpen_univ, Set.mem_univ _,
        Or.inr ⟨fun i => if i = j' then 1 else 0, fun _ => 1, ?_, contDiffOn_const,
          fun _ _ => zero_lt_one, fun x _ => ?_⟩⟩
      · rw [Finset.sum_ite_eq', if_pos hjmem]
      · rw [one_mul, Finset.prod_eq_single j']
        · simp [bdyIncl]
        · intro i _ hij; simp [hij]
        · intro h; exact absurd hjmem h

/-! ### Parts 12–14: Interior preservation and zero-locus properties -/

private lemma p12 (m k n l : ℕ) (f : (Fin m → ℝ) → (Fin n → ℝ))
    (hf : IsInteriorJoyceSmooth m k n l f) :
    Set.MapsTo f (cornerInterior m k) (cornerInterior n l) := by
  intro u hu j hj
  rcases hf.2 u (cornerInterior_subset_model m k hu) j hj with ⟨V, _, huV, a, F, _, hFp, hFeq⟩
  rw [hFeq u ⟨huV, cornerInterior_subset_model m k hu⟩]
  exact mul_pos (hFp u huV) (prod_pos_of_interior hu a)

private lemma p13 : ¬ Set.MapsTo sqMap (cornerInterior 1 0) (cornerInterior 1 1) := by
  intro h
  have h0 : (0 : Fin 1 → ℝ) ∈ cornerInterior 1 0 := fun _ hi => absurd hi (Nat.not_lt_zero _)
  have h1 := h h0 0 Nat.zero_lt_one
  simp [sqMap] at h1

private lemma p14 (x : Fin 2 → ℝ) (hx : x ∈ cornerModel 2 2) :
    addMap x 0 = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hx0 : 0 ≤ x 0 := hx 0 (by decide)
    have hx1 : 0 ≤ x 1 := hx 1 (by decide)
    have h0 : x 0 = 0 := by dsimp only [addMap] at h; linarith
    have h1 : x 1 = 0 := by dsimp only [addMap] at h; linarith
    ext i; fin_cases i <;> simp [h0, h1]
  · rintro rfl; simp [addMap]

/-! ### Parts 15–17: Logarithmic (`b`-)1-form pullbacks -/

private lemma partialDeriv_eq_fderiv {m : ℕ} {g : (Fin m → ℝ) → ℝ} {V : Set (Fin m → ℝ)}
    (hVo : IsOpen V) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g V) (i : Fin m) {x : Fin m → ℝ} (hx : x ∈ V) :
    partialDeriv i g x = fderiv ℝ g x (Pi.single i (1 : ℝ)) := by
  have hdiff : DifferentiableAt ℝ g x :=
    (hg.differentiableOn (by simp)).differentiableAt (hVo.mem_nhds hx)
  have hline : HasDerivAt (fun t : ℝ => x + t • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ)) |>.const_add x
  have hf0 : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
    simpa using hdiff.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => g (x + t • Pi.single i (1 : ℝ)))
      (fderiv ℝ g x (Pi.single i (1 : ℝ))) 0 :=
    hf0.comp_hasDerivAt 0 hline
  exact hcomp.deriv

private lemma continuousOn_partialDeriv {m : ℕ} {g : (Fin m → ℝ) → ℝ} {V : Set (Fin m → ℝ)}
    (hVo : IsOpen V) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g V) (i : Fin m) :
    ContinuousOn (partialDeriv i g) V := by
  have hcont : ContinuousOn (fun x => fderiv ℝ g x (Pi.single i (1 : ℝ))) V :=
    (hg.continuousOn_fderiv_of_isOpen hVo (by simp)).clm_apply continuousOn_const
  exact hcont.congr fun x hx => partialDeriv_eq_fderiv hVo hg i hx

private lemma p15 (m k n l : ℕ) (f : (Fin m → ℝ) → (Fin n → ℝ))
    (hf : IsInteriorJoyceSmooth m k n l f)
    (u : Fin m → ℝ) (hu : u ∈ cornerModel m k) (j : Fin n) (hj : j.val < l) :
    ∃ (V : Set (Fin m → ℝ)) (a : Fin m → ℕ), IsOpen V ∧ u ∈ V ∧
      ∀ i ∈ bdyIndices m k,
        ∃ φ : (Fin m → ℝ) → ℝ, ContinuousOn φ V ∧
          (u i = 0 → φ u = (a i : ℝ)) ∧
          ∀ x ∈ V ∩ cornerInterior m k,
            x i * partialDeriv i (fun y => f y j) x / f x j = φ x := by
  rcases hf.2 u hu j hj with ⟨V, hVo, huV, a, F, hFc, hFp, hFeq⟩
  refine ⟨V, a, hVo, huV, fun i hi => ?_⟩
  let φ : (Fin m → ℝ) → ℝ := fun x => x i * partialDeriv i F x / F x + (a i : ℝ)
  refine ⟨φ, ?_, ?_, ?_⟩
  · have h1 : ContinuousOn (fun x : Fin m → ℝ => x i) V := (continuous_apply i).continuousOn
    have h2 : ContinuousOn (partialDeriv i F) V := continuousOn_partialDeriv hVo hFc i
    have h3 : ContinuousOn F V := hFc.continuousOn
    exact ((h1.mul h2).div h3 fun x hx => (hFp x hx).ne').add continuousOn_const
  · intro hui
    simp [φ, hui]
  · intro x ⟨hxV, hxInt⟩
    -- On the open neighborhood V ∩ cornerInterior m k of x, f y j = F y * ∏ r, (y r)^(a r).
    have hopen : IsOpen (V ∩ cornerInterior m k) := hVo.inter (isOpen_cornerInterior m k)
    have hFx : 0 < F x := hFp x hxV
    have hxi : 0 < x i := hxInt i (Finset.mem_filter.mp hi).2
    have hP : 0 < ∏ r ∈ bdyIndices m k, (x r) ^ a r := prod_pos_of_interior hxInt a
    let P_other : ℝ := ∏ r ∈ (bdyIndices m k).erase i, (x r) ^ a r
    have hP_eq : ∏ r ∈ bdyIndices m k, (x r) ^ a r = (x i) ^ a i * P_other :=
      (Finset.mul_prod_erase (bdyIndices m k) (fun r => (x r) ^ a r) hi).symm
    have hF_deriv : HasDerivAt (fun t : ℝ => F (x + t • Pi.single i (1 : ℝ)))
        (partialDeriv i F x) 0 := by
      have hdiff : DifferentiableAt ℝ F x :=
        (hFc.differentiableOn (by simp)).differentiableAt (hVo.mem_nhds hxV)
      have hline : HasDerivAt (fun t : ℝ => x + t • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ)) |>.const_add x
      have hf0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
        simpa using hdiff.hasFDerivAt
      have hc := hf0.comp_hasDerivAt 0 hline
      rw [← partialDeriv_eq_fderiv hVo hFc i hxV] at hc
      exact hc
    have hpow_deriv : HasDerivAt (fun t : ℝ => (x i + t) ^ a i)
        ((a i : ℝ) * (x i) ^ (a i - 1)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x i + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x i)
      simpa [Pi.pow_def] using h1.pow (a i)
    have hprod_deriv : HasDerivAt (fun t : ℝ => F (x + t • Pi.single i (1 : ℝ)) *
        ((x i + t) ^ a i * P_other))
        (partialDeriv i F x * ((x i) ^ a i * P_other) +
          F x * ((a i : ℝ) * (x i) ^ (a i - 1) * P_other)) 0 := by
      have h2 := hpow_deriv.mul_const P_other
      have h3 := hF_deriv.mul h2
      simpa [Pi.mul_def] using h3
    -- Locally near t = 0, f (x + t • e_i) j = F (x + t • e_i) * ((x i + t)^(a i) * P_other).
    have hev : (fun t : ℝ => f (x + t • Pi.single i (1 : ℝ)) j) =ᶠ[nhds 0]
        (fun t : ℝ => F (x + t • Pi.single i (1 : ℝ)) * ((x i + t) ^ a i * P_other)) := by
      have hcont_line : Continuous (fun t : ℝ => x + t • Pi.single i (1 : ℝ)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hnhds : (fun t : ℝ => x + t • Pi.single i (1 : ℝ)) ⁻¹' (V ∩ cornerInterior m k) ∈ nhds (0 : ℝ) :=
        hcont_line.continuousAt.preimage_mem_nhds (hopen.mem_nhds (by simpa using ⟨hxV, hxInt⟩))
      filter_upwards [hnhds] with t ht
      rw [hFeq _ ⟨ht.1, cornerInterior_subset_model m k ht.2⟩]
      congr 1
      dsimp only
      let y : Fin m → ℝ := x + t • Pi.single i (1 : ℝ)
      change ∏ r ∈ bdyIndices m k, y r ^ a r = (x i + t) ^ a i * P_other
      rw [← Finset.mul_prod_erase (bdyIndices m k) (fun r => y r ^ a r) hi]
      congr 1
      · simp [y, Pi.single_eq_same]
      · refine Finset.prod_congr rfl fun r hr => ?_
        have hri : r ≠ i := (Finset.mem_erase.mp hr).1
        simp [y, Pi.single_eq_of_ne hri]
    have hf_deriv : partialDeriv i (fun y => f y j) x =
        partialDeriv i F x * ((x i) ^ a i * P_other) +
          F x * ((a i : ℝ) * (x i) ^ (a i - 1) * P_other) :=
      (hev.hasDerivAt_iff.mpr hprod_deriv).deriv
    have hfxj : f x j = F x * ((x i) ^ a i * P_other) := by
      rw [hFeq x ⟨hxV, cornerInterior_subset_model m k hxInt⟩, hP_eq]
    rw [hf_deriv, hfxj]
    have hP_other_ne : P_other ≠ 0 := by
      have : (x i) ^ a i * P_other ≠ 0 := (hP_eq ▸ hP).ne'
      exact right_ne_zero_of_mul this
    have hxi_pow_ne : (x i) ^ a i ≠ 0 := (pow_pos hxi _).ne'
    have hmul_pow : x i * ((a i : ℝ) * (x i) ^ (a i - 1)) = (a i : ℝ) * (x i) ^ a i := by
      cases hai : a i with
      | zero => simp
      | succ d => simp [pow_succ]; ring
    dsimp only [φ]
    field_simp [hFx.ne', hxi_pow_ne, hP_other_ne]
    nlinarith [hmul_pow]

private lemma p16 (M : ℝ) :
    ∃ x : Fin 1 → ℝ, x 0 ≠ 0 ∧ |x 0| < 1 ∧
      M < partialDeriv 0 (fun y => sqMap y 0) x / sqMap x 0 := by
  let t : ℝ := 1 / (max M 0 + 2)
  have ht_pos : 0 < t := by
    have : 0 < max M 0 + 2 := by linarith [le_max_right M 0]
    exact one_div_pos.mpr this
  have ht_lt1 : t < 1 := by
    have h1 : 1 < max M 0 + 2 := by linarith [le_max_right M 0]
    exact (div_lt_one (by linarith)).mpr h1
  let x : Fin 1 → ℝ := fun _ => t
  refine ⟨x, ht_pos.ne', by simp [x, abs_of_pos ht_pos, ht_lt1], ?_⟩
  have hd : partialDeriv 0 (fun y => sqMap y 0) x = 2 * t := by
    have h1 : HasDerivAt (fun s : ℝ => (t + s) ^ 2) (2 * t) 0 := by
      have hlin : HasDerivAt (fun s : ℝ => t + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add t
      have h2 := hlin.pow 2
      simpa [Pi.pow_def] using h2
    have heq : (fun s : ℝ => sqMap (x + s • Pi.single 0 (1 : ℝ)) 0) = (fun s : ℝ => (t + s) ^ 2) := by
      funext s; simp [sqMap, x]
    unfold partialDeriv
    rw [heq]
    exact h1.deriv
  rw [hd]
  simp only [sqMap, x]
  have hdiv : 2 * t / t ^ 2 = 2 * (max M 0 + 2) := by
    have hne : max M 0 + 2 ≠ 0 := by linarith [le_max_right M 0]
    dsimp only [t]
    field_simp [hne]
  rw [hdiv]
  linarith [le_max_left M 0, le_max_right M 0]

private lemma p17 :
    ¬ ∃ φ : (Fin 2 → ℝ) → ℝ, ContinuousAt φ 0 ∧
      ∀ x ∈ cornerInterior 2 2,
        x 0 * partialDeriv 0 (fun y => addMap y 0) x / addMap x 0 = φ x := by
  rintro ⟨φ, hcont, hφ⟩
  have hpd : ∀ x : Fin 2 → ℝ, partialDeriv 0 (fun y => addMap y 0) x = 1 := by
    intro x
    have heq : (fun s : ℝ => addMap (x + s • Pi.single 0 (1 : ℝ)) 0) =
        (fun s : ℝ => (x 0 + x 1) + s) := by
      funext s; simp [addMap, Pi.single_eq_same]
      ring
    unfold partialDeriv
    rw [heq]
    have h1 : HasDerivAt (fun s : ℝ => (x 0 + x 1) + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0 + x 1)
    exact h1.deriv
  rcases Metric.continuousAt_iff.mp hcont (1 / 12 : ℝ) (by norm_num) with ⟨δ, hδ, hball⟩
  let t : ℝ := δ / 4
  have ht : 0 < t := by dsimp only [t]; linarith
  -- Point 1: (t, t), where φ = 1/2
  let x1 : Fin 2 → ℝ := fun _ => t
  have hx1_int : x1 ∈ cornerInterior 2 2 := fun _ _ => ht
  have hφ1 : φ x1 = 1 / 2 := by
    have := (hφ x1 hx1_int).symm
    rw [hpd] at this
    simp only [addMap, x1, mul_one] at this
    rw [this]; field_simp [ht.ne']; ring
  have hd1 : dist x1 0 < δ := by
    rw [dist_pi_lt_iff hδ]; intro i; simp [x1, abs_of_pos ht]; dsimp only [t]; linarith
  have h1 := hball hd1
  rw [hφ1, Real.dist_eq, abs_lt] at h1
  -- Point 2: (t, 2*t), where φ = 1/3
  let x2 : Fin 2 → ℝ := fun i => if i = 0 then t else 2 * t
  have hx2_int : x2 ∈ cornerInterior 2 2 := fun i _ => by fin_cases i <;> simp [x2] <;> linarith
  have hφ2 : φ x2 = 1 / 3 := by
    have := (hφ x2 hx2_int).symm
    rw [hpd] at this
    simp only [addMap, x2, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), mul_one] at this
    rw [this]; field_simp [ht.ne']; ring
  have hd2 : dist x2 0 < δ := by
    rw [dist_pi_lt_iff hδ]; intro i; fin_cases i <;> simp [x2, abs_of_pos ht] <;> (dsimp only [t]; linarith)
  have h2 := hball hd2
  rw [hφ2, Real.dist_eq, abs_lt] at h2
  linarith

end OMA.S_mo_268144.Proof

theorem OMA.solution : type_of% @OMA.S_mo_268144.main :=
  ⟨OMA.S_mo_268144.Proof.p1,
   OMA.S_mo_268144.Proof.p2,
   OMA.S_mo_268144.Proof.p3,
   OMA.S_mo_268144.Proof.p4,
   OMA.S_mo_268144.Proof.p5,
   OMA.S_mo_268144.Proof.p6,
   OMA.S_mo_268144.Proof.p7,
   OMA.S_mo_268144.Proof.p8,
   OMA.S_mo_268144.Proof.p9,
   OMA.S_mo_268144.Proof.p10,
   OMA.S_mo_268144.Proof.p11,
   OMA.S_mo_268144.Proof.p12,
   OMA.S_mo_268144.Proof.p13,
   OMA.S_mo_268144.Proof.p14,
   OMA.S_mo_268144.Proof.p15,
   OMA.S_mo_268144.Proof.p16,
   OMA.S_mo_268144.Proof.p17⟩

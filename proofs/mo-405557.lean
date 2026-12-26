import OMAStatements.S_mo_405557
import Mathlib

namespace OMA_H_S
open OMA.S_mo_405557 MvPolynomial

lemma cert_nonneg {σ ι : Type} {g : ι → R σ} {p : R σ} (h : certified g p) (w : σ → ℝ)
    (hw : ∀ i, 0 ≤ eval w (g i)) : 0 ≤ eval w p := by
  obtain ⟨n, b, s, c, hc, rfl⟩ := h
  rw [map_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [map_mul, map_mul, map_pow, map_prod, eval_C]
  exact mul_nonneg (mul_nonneg (hc j) (sq_nonneg _)) (Finset.prod_nonneg fun i _ => hw i)

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_405557.main := by
  classical
  open OMA.S_mo_405557 MvPolynomial in
  refine ⟨?_, ?_⟩
  · intro σ ι _ _ g N b s
    refine ⟨{ toFun := fun c => ∑ j, C (c j) * (b j)^2 * ∏ i ∈ s j, g i
              map_add' := ?_, map_smul' := ?_ }, fun c => rfl⟩
    · intro x y
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    · intro r x
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Finset.smul_sum,
        MvPolynomial.smul_eq_C_mul, mul_assoc]
  · intro d n p
    refine ⟨?_, ?_⟩
    · intro a m score F ⟨ha, hm, hpos⟩
      let N : OMA.S_mo_405557.V d → ℝ := fun x => ∑ i, (x i - a i)^2
      have hN : ∀ x, 0 ≤ N x := fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
      have step : ∀ x ∈ OMA.S_mo_405557.feasible p, ∃ y ∈ OMA.S_mo_405557.feasible p,
          N y ≤ N x / 4 ∧ ∃ t : Set (OMA.S_mo_405557.V d), t ⊆ OMA.S_mo_405557.feasible p ∧
            x ∈ t ∧ y ∈ t ∧ IsPreconnected t := by
        intro x hx
        have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
        obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ
          (fun j => eval x (score j)) Finset.univ_nonempty
        have hreg : ∀ i, 0 ≤ eval x (OMA.S_mo_405557.region p score j i) := by
          rintro (i | k)
          · exact hx i
          · simp only [OMA.S_mo_405557.region, map_sub]
            linarith [hj k (Finset.mem_univ _)]
        let y : OMA.S_mo_405557.V d := fun k => eval x (F j k)
        let γ : ℝ → OMA.S_mo_405557.V d := fun t k => (1-t) * x k + t * y k
        have hγ : ∀ t ∈ Set.Icc (0:ℝ) 1, γ t ∈ OMA.S_mo_405557.feasible p := by
          intro t ht i
          let w : Option (Fin d) → ℝ := fun o => o.elim t x
          have hw : (fun o => w (some o)) = x := rfl
          have h := OMA_H_S.cert_nonneg ((hpos j).1 i) w (by
            rintro (_ | o)
            · simp only [OMA.S_mo_405557.cylinder, map_mul, map_sub, map_one, eval_X]
              exact mul_nonneg ht.1 (sub_nonneg.2 ht.2)
            · simp only [OMA.S_mo_405557.cylinder, eval_rename]
              exact hreg o)
          have e : eval w (bind₁ (OMA.S_mo_405557.stepTo (F j)) (p i)) = eval (γ t) (p i) := by
            have h1 := eval₂Hom_bind₁ (RingHom.id ℝ) w (OMA.S_mo_405557.stepTo (F j)) (p i)
            have h2 : (fun k => eval w (OMA.S_mo_405557.stepTo (F j) k)) = γ t := by
              funext k
              simp only [OMA.S_mo_405557.stepTo, map_add, map_mul, map_sub, map_one, eval_X,
                eval_rename]
              rfl
            rw [← h2]
            exact h1
          rwa [e] at h
        have h0 : γ 0 = x := by funext k; simp [γ]
        have h1 : γ 1 = y := by funext k; simp [γ]
        have hy : y ∈ OMA.S_mo_405557.feasible p := h1 ▸ hγ 1 ⟨zero_le_one, le_rfl⟩
        refine ⟨y, hy, ?_, γ '' Set.Icc 0 1, ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩,
          ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩, ?_⟩
        · have hk : ∀ k, 4*((d:ℝ)+1) * (y k - a k)^2 ≤ N x := by
            intro k
            have h := OMA_H_S.cert_nonneg ((hpos j).2 k) x hreg
            simp only [OMA.S_mo_405557.decrease, map_sub, map_sum, map_mul, map_pow, eval_X,
              eval_C] at h
            simp only [N, y]
            linarith
          have hs := Finset.sum_le_sum (s := Finset.univ) fun k _ => hk k
          rw [← Finset.mul_sum] at hs
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
          change 4 * ((d:ℝ)+1) * N y ≤ (d:ℝ) * N x at hs
          have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
          have : ((d:ℝ)+1) * (4 * N y) ≤ ((d:ℝ)+1) * N x := by nlinarith [hN x]
          have := le_of_mul_le_mul_left this (by linarith)
          linarith
        · rintro _ ⟨t, ht, rfl⟩
          exact hγ t ht
        · refine isPreconnected_Icc.image γ (Continuous.continuousOn ?_)
          exact continuous_pi fun k => by fun_prop
      refine ⟨⟨a, ha⟩, isPreconnected_of_forall a fun x hx => ?_⟩
      refine ⟨connectedComponentIn (OMA.S_mo_405557.feasible p) x,
        connectedComponentIn_subset _ _, ?_, mem_connectedComponentIn hx,
        isPreconnected_connectedComponentIn⟩
      set S := OMA.S_mo_405557.feasible p with hS
      set K := connectedComponentIn S x with hK
      have step' : ∀ z : K, ∃ y : K, N y.1 ≤ N z.1 / 4 := by
        rintro ⟨z, hz⟩
        obtain ⟨y, hy, hle, t, ht, hzt, hyt, hpre⟩ := step z (connectedComponentIn_subset _ _ hz)
        refine ⟨⟨y, ?_⟩, hle⟩
        rw [hK, connectedComponentIn_eq hz]
        exact hpre.subset_connectedComponentIn hzt ht hyt
      choose f hf using step'
      let u : ℕ → K := fun k => Nat.rec ⟨x, mem_connectedComponentIn hx⟩ (fun _ z => f z) k
      have hu : ∀ k, N (u k).1 ≤ (1/4 : ℝ)^k * N x := by
        intro k
        induction k with
        | zero => simp [u]
        | succ k ih =>
          have := hf (u k)
          change N (f (u k)).1 ≤ _
          rw [pow_succ]
          linarith
      have hNt : Filter.Tendsto (fun k => N (u k).1) Filter.atTop (nhds 0) := by
        refine squeeze_zero (fun k => hN _) hu ?_
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
          (by norm_num)).mul_const (N x)
      have hlim : Filter.Tendsto (fun k => (u k).1) Filter.atTop (nhds a) := by
        rw [tendsto_pi_nhds]
        intro i
        have hsq : Filter.Tendsto (fun k => ((u k).1 i - a i)^2) Filter.atTop (nhds 0) :=
          squeeze_zero (fun k => sq_nonneg _)
            (fun k => Finset.single_le_sum (f := fun i => ((u k).1 i - a i)^2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hNt
        have h := hsq.sqrt
        simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h
        exact tendsto_sub_nhds_zero_iff.1 ((tendsto_zero_iff_abs_tendsto_zero _).2 h)
      have hcl : a ∈ closure K :=
        mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun k => (u k).2)
      have hins : IsPreconnected (insert a K) :=
        isPreconnected_connectedComponentIn.subset_closure (Set.subset_insert _ _)
          (Set.insert_subset hcl subset_closure)
      exact hins.subset_connectedComponentIn (Set.mem_insert_of_mem _ (mem_connectedComponentIn hx))
        (Set.insert_subset ha (connectedComponentIn_subset _ _)) (Set.mem_insert _ _)
    · rintro ⟨x, hx, y, hy, h, q, hhx, hhy, hc⟩ hpre
      obtain ⟨z, hz, hz0⟩ := hpre.intermediate_value hx hy
        (MvPolynomial.continuous_eval h).continuousOn ⟨hhx.le, hhy.le⟩
      have := OMA_H_S.cert_nonneg hc z hz
      simp only [map_sub, map_neg, map_one, map_mul, hz0] at this
      linarith

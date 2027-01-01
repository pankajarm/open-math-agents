import OMAStatements.S_arxiv_2409_08707_c2
import Mathlib

namespace MeanEqProof

open OMA.S_arxiv_2409_08707_c2

variable {X : Type} [MetricSpace X]

lemma dmin_le {m : ℕ} (x : Fin m → X) (i j : Fin m) (h : i < j) :
    Dmin x ≤ dist (x i) (x j) := by
  unfold Dmin
  exact ciInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact dist_nonneg⟩ (⟨(i, j), h⟩ : {p : Fin m × Fin m // p.1 < p.2})

lemma le_dmax {m : ℕ} (x : Fin m → X) (i j : Fin m) (h : i < j) :
    dist (x i) (x j) ≤ Dmax x := by
  unfold Dmax
  exact le_ciSup (f := fun p : {p : Fin m × Fin m // p.1 < p.2} => dist (x p.1.1) (x p.1.2))
    (Set.finite_range _).bddAbove ⟨(i, j), h⟩

lemma nonempty_pairs {m : ℕ} (hm : 2 ≤ m) : Nonempty {p : Fin m × Fin m // p.1 < p.2} :=
  ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩⟩

lemma dmax_cast {m : ℕ} (hm : 2 ≤ m) (x : Fin (m + 1) → X) :
    Dmax (fun k : Fin m => x k.castSucc) ≤ Dmax x := by
  have := nonempty_pairs hm
  unfold Dmax
  refine ciSup_le fun p => ?_
  exact le_dmax x p.1.1.castSucc p.1.2.castSucc (Fin.castSucc_lt_castSucc_iff.mpr p.2)

lemma dmin_cast {m : ℕ} (hm : 2 ≤ m) (x : Fin (m + 1) → X) :
    Dmin x ≤ Dmin (fun k : Fin m => x k.castSucc) := by
  have := nonempty_pairs hm
  unfold Dmin
  refine le_ciInf fun p => ?_
  exact dmin_le x p.1.1.castSucc p.1.2.castSucc (Fin.castSucc_lt_castSucc_iff.mpr p.2)

lemma avg_mono {a b : ℕ → ℝ} (h : ∀ i, a i ≤ b i) (n : ℕ) :
    (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, a i ≤ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, b i := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun i _ => h i

lemma avg_le {a : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, a i ≤ c) (n : ℕ) :
    (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, a i ≤ c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hc]
  · have : ∑ i ∈ Finset.range n, a i ≤ n * c := by
      have := Finset.sum_le_sum (s := Finset.range n) fun i (_ : i ∈ Finset.range n) => h i
      simpa using this
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [one_div, inv_mul_le_iff₀ hn']
    exact this

lemma part1 (ϕ : X ≃ₜ X) (m : ℕ) (hm : 2 ≤ m) (h : MeanEquicontinuous ϕ m) :
    MeanEquicontinuous ϕ (m + 1) := by
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := h ε hε
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have h1 := hδ' (fun k : Fin m => x k.castSucc) (lt_of_le_of_lt (dmax_cast hm x) hx)
  refine lt_of_le_of_lt ?_ h1
  unfold besicovitch
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n => ?_)
  apply ENNReal.ofReal_le_ofReal
  exact avg_mono (fun i => dmin_cast hm (fun k => (⇑ϕ)^[i] (x k))) n

lemma part2 [CompactSpace X] (ϕ : X ≃ₜ X) (he : Equicontinuous (fun n : ℕ => (⇑ϕ)^[n]))
    (m : ℕ) (hm : 2 ≤ m) : MeanEquicontinuous ϕ m := by
  have hue := CompactSpace.uniformEquicontinuous_of_equicontinuous he
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformEquicontinuous_iff.mp hue (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have h01 : (⟨0, by omega⟩ : Fin m) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
  have hd : dist (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) < δ :=
    lt_of_le_of_lt (le_dmax x _ _ h01) hx
  have hb : ∀ i, Dmin (fun k => (⇑ϕ)^[i] (x k)) ≤ ε / 2 := fun i =>
    (dmin_le _ _ _ h01).trans (hδ' _ _ hd i).le
  have : besicovitch ϕ x ≤ ENNReal.ofReal (ε / 2) := by
    unfold besicovitch
    refine Filter.limsup_le_of_le (h := Filter.Eventually.of_forall fun n => ?_)
    exact ENNReal.ofReal_le_ofReal (avg_le (by positivity) hb n)
  refine lt_of_le_of_lt this ?_
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)

end MeanEqProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_08707_c2.main :=
  ⟨fun _ _ _ ϕ m hm h => MeanEqProof.part1 ϕ m hm h,
   fun _ _ _ ϕ he m hm => MeanEqProof.part2 ϕ he m hm⟩

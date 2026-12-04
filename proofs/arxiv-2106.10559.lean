import OMAStatements.S_arxiv_2106_10559
import Mathlib

namespace OMA.W232d

open OMA.S_arxiv_2106_10559

def G : Graph 4 3 where
  left := ![0, 1, 2]
  right := ![1, 2, 3]
  loopless := by decide

lemma pick_some {f v : Fin 4} {w : Fin 3 → ℕ} {u : unitInterval} {e : Fin 3}
    (h : G.pick f v w u = some e) : v ≠ f ∧ G.incident v e := by
  classical
  unfold Graph.pick at h
  by_cases hv : v = f
  · rw [if_pos hv] at h; exact absurd h (by simp)
  rw [if_neg hv] at h
  refine ⟨hv, ?_⟩
  dsimp only at h
  split_ifs at h with h1 h2
  · have := Finset.min'_mem _ h1
    rw [← Option.some_injective _ h] at *
    have hm := (Finset.mem_filter.mp this).1
    exact (Finset.mem_filter.mp hm).2
  · have := Finset.min'_mem _ h2
    rw [← Option.some_injective _ h] at *
    exact (Finset.mem_filter.mp this).2

lemma opp_ok : ∀ v : Fin 4, ∀ e : Fin 3, v ≠ 2 → v ≠ 3 → G.incident v e →
    G.opposite v e ≠ 3 := by
  unfold Graph.incident Graph.opposite G
  decide

lemma walk_ne (w : Fin 3 → ℕ) (u : ℕ → unitInterval) (t : ℕ) : G.walk 0 2 w u t ≠ 3 := by
  induction t with
  | zero => simp [Graph.walk]
  | succ t ih =>
    rw [Graph.walk]
    split
    · exact ih
    · rename_i e he
      obtain ⟨h1, h2⟩ := pick_some he
      exact opp_ok _ _ h1 ih h2

lemma reinf (u : ℕ × ℕ → unitInterval) (a : ℕ) : G.reinforced 0 2 u a 2 = 1 := by
  induction a with
  | zero => simp [Graph.reinforced]
  | succ a ih =>
    rw [Graph.reinforced]
    simp only
    rw [ih, if_neg]
    rintro ⟨t, ht⟩
    obtain ⟨h1, h2⟩ := pick_some ht
    have h3 := walk_ne (G.reinforced 0 2 u a) (fun t => u (a, t)) t
    revert h1 h2 h3
    generalize G.walk 0 2 (G.reinforced 0 2 u a) (fun t => u (a, t)) t = v
    unfold Graph.incident G
    decide +revert

end OMA.W232d

open OMA.S_arxiv_2106_10559 OMA.W232d Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2106_10559.main) := by
  intro hmain
  have hadj : ∀ v v' : Fin 4, G.adjacent v v' → G.adjacent v' v := by
    rintro v v' ⟨e, he⟩
    exact ⟨e, by tauto⟩
  have h01 : G.adjacent 0 1 := ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  have h12 : G.adjacent 1 2 := ⟨1, Or.inl ⟨rfl, rfl⟩⟩
  have h23 : G.adjacent 2 3 := ⟨2, Or.inl ⟨rfl, rfl⟩⟩
  have hto : ∀ v : Fin 4, Relation.ReflTransGen G.adjacent 0 v := by
    have r1 := Relation.ReflTransGen.single h01
    have r2 := r1.tail h12
    have r3 := r2.tail h23
    intro v; fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact r1
    · exact r2
    · exact r3
  have hfrom : ∀ v : Fin 4, Relation.ReflTransGen G.adjacent v 0 := by
    have r1 := Relation.ReflTransGen.single (hadj _ _ h01)
    have r2 := r1.head (hadj _ _ h12)
    have r3 := r2.head (hadj _ _ h23)
    intro v; fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact r1
    · exact r2
    · exact r3
  have hconn : ∀ v v' : Fin 4, Relation.ReflTransGen G.adjacent v v' :=
    fun v v' => (hfrom v).trans (hto v')
  have hsimp : G.intoFoodSimple 2 := by
    unfold Graph.intoFoodSimple
    intro e e' he he' hset
    fin_cases e <;> fin_cases e' <;> simp_all [Graph.incident, G] <;>
      (have := congrArg (fun S : Set (Fin 4) => (1 : Fin 4) ∈ S) hset; simp at this)
  have hnadj : ¬ G.adjacent 0 2 := by
    unfold Graph.adjacent G
    decide
  obtain ⟨χ, hconv, hpos⟩ := hmain 4 3 G 0 2 (by decide) hconn hsimp
  have hp := hpos hnadj 2
  have : MeasureTheory.IsProbabilityMeasure samples := by
    unfold samples; infer_instance
  have : (MeasureTheory.ae samples).NeBot :=
    MeasureTheory.ae_neBot.mpr (MeasureTheory.IsProbabilityMeasure.ne_zero _)
  obtain ⟨u, hu⟩ := hconv.exists
  have h1 := hu 2
  simp only [reinf] at h1
  have h0 : Tendsto (fun a : ℕ => ((1 : ℕ) : ℝ) / (a : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat : Tendsto (fun a : ℕ => 1 / (a : ℝ)) atTop (𝓝 0))
  have := tendsto_nhds_unique h1 h0
  linarith

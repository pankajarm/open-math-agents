import OMAStatements.S_e_frac_matching_local
import Mathlib

namespace OMA_H_S
open OMA.S_e_frac_matching_local
open scoped BigOperators

variable {n : ℕ}

lemma weak (G : SimpleGraph (Fin n)) (y : Fin n → Fin n → ℝ) (C : Finset (Fin n))
    (hy : IsFracMatching G y) (hC : IsVertexCover G C) : matchingSize y ≤ (C.card : ℝ) := by
  obtain ⟨h0, hs, hz, hl⟩ := hy
  have key : ∀ u v, y u v ≤ (if u ∈ C then y u v else 0) + (if v ∈ C then y v u else 0) := by
    intro u v
    by_cases h : G.Adj u v
    · rw [hs v u]
      have := h0 u v
      rcases hC u v h with h | h <;> simp only [h, if_true] <;> split_ifs <;> linarith
    · rw [hs v u, hz u v h]; simp
  have h1 : ∑ u, ∑ v, y u v ≤ ∑ u, ∑ v, ((if u ∈ C then y u v else 0) + (if v ∈ C then y v u else 0)) :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => key u v
  have h2 : ∑ u, ∑ v, (if u ∈ C then y u v else 0) = ∑ u ∈ C, load y u := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_mem, Finset.univ_inter, load]
  have h3 : ∑ u, ∑ v, (if v ∈ C then y v u else 0) = ∑ u ∈ C, load y u := by
    rw [Finset.sum_comm]; exact h2
  have h4 : ∑ u ∈ C, load y u ≤ C.card := by
    calc _ ≤ ∑ u ∈ C, (1:ℝ) := Finset.sum_le_sum fun u _ => hl u
      _ = _ := by simp
  simp only [Finset.sum_add_distrib] at h1
  rw [h2, h3] at h1
  unfold matchingSize load
  unfold load at h1 h4
  linarith

lemma two (G : SimpleGraph (Fin n)) (x y : Fin n → Fin n → ℝ)
    (hx : IsMaximalFracMatching G x) (hy : IsFracMatching G y) :
    matchingSize y ≤ 2 * matchingSize x := by
  classical
  obtain ⟨⟨h0, hs, hz, hl⟩, hm⟩ := hx
  set S := Finset.univ.filter (fun u => load x u = 1) with hS
  have hc : IsVertexCover G S := by
    intro u v h
    simpa [hS] using hm u v h
  refine (weak G y S hy hc).trans ?_
  have : (S.card : ℝ) = ∑ u ∈ S, load x u := by
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ))]
    · simp
    · intro u hu; simpa [hS] using hu
  rw [this]
  unfold matchingSize
  have : ∑ u ∈ S, load x u ≤ ∑ u, load x u :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun u _ _ => Finset.sum_nonneg fun v _ => h0 u v)
  linarith

variable (G : SimpleGraph (Fin n)) (col : Fin n → Bool)

lemma nodup (u : Fin n) : (nbrList G u).Nodup := by
  classical
  unfold nbrList; exact Finset.sort_nodup _ _

lemma mem_nbr (u v : Fin n) : v ∈ nbrList G u ↔ G.Adj u v := by
  classical
  unfold nbrList; simp

lemma prop_adj (x t u v) (h : ¬ G.Adj u v) : bipProp G col x t u v = 0 := by
  classical
  unfold bipProp
  rw [if_neg]
  rintro ⟨-, h2⟩
  exact h ((mem_nbr G u v).1 (List.mem_of_getElem? h2))

lemma prop_nonneg (x) (hl : ∀ u, load x u ≤ 1) (t u v) : 0 ≤ bipProp G col x t u v := by
  classical
  unfold bipProp
  split_ifs
  · linarith [hl u]
  · exact le_rfl

lemma prop_sum (x) (hl : ∀ u, load x u ≤ 1) (t u) : ∑ v, bipProp G col x t u v ≤ 1 - load x u := by
  classical
  unfold bipProp
  by_cases h : ∃ w, col u = false ∧ (nbrList G u)[t]? = some w
  · obtain ⟨w, hc, hw⟩ := h
    simp [hc, hw]
  · push Not at h
    rw [Finset.sum_eq_zero]
    · linarith [hl u]
    · intro v _
      rw [if_neg]; rintro ⟨a, b⟩; exact h v a b

lemma in_nonneg (x) (hl : ∀ u, load x u ≤ 1) (t v) : 0 ≤ bipInProp G col x t v :=
  Finset.sum_nonneg fun u _ => prop_nonneg G col x hl t u v

lemma scale_bounds (x) (hl : ∀ u, load x u ≤ 1) (t v) :
    0 ≤ bipScale G col x t v ∧ bipScale G col x t v ≤ 1 ∧
    bipScale G col x t v * bipInProp G col x t v ≤ 1 - load x v := by
  classical
  unfold bipScale
  have hi := in_nonneg G col x hl t v
  have hv : 0 ≤ 1 - load x v := by linarith [hl v]
  split_ifs with h
  · exact ⟨zero_le_one, le_rfl, by linarith⟩
  · push Not at h
    have hp : 0 < bipInProp G col x t v := lt_of_le_of_lt hv h
    refine ⟨div_nonneg hv hi, (div_le_one hp).2 h.le, ?_⟩
    rw [div_mul_cancel₀ _ hp.ne']

lemma step_ge (hb : IsBipartiteColoring G col) (x) (hl : ∀ u, load x u ≤ 1) (t a b) :
    x a b ≤ bipStep G col t x a b := by
  unfold bipStep
  split_ifs
  · exact le_add_of_nonneg_right (mul_nonneg (scale_bounds G col x hl t b).1 (prop_nonneg G col x hl t a b))
  · exact le_add_of_nonneg_right (mul_nonneg (scale_bounds G col x hl t a).1 (prop_nonneg G col x hl t b a))
  · exact le_rfl

lemma load_black (x) (t a) (ha : col a = false) (hb : IsBipartiteColoring G col) :
    load (bipStep G col t x) a = load x a + ∑ b, bipScale G col x t b * bipProp G col x t a b := by
  unfold load
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold bipStep
  cases hcb : col b
  · have : ¬ G.Adj a b := fun h => hb a b h (by rw [ha, hcb])
    simp [ha, prop_adj G col x t a b this]
  · simp [ha]

lemma load_white (x) (t a) (ha : col a = true) (hb : IsBipartiteColoring G col) :
    load (bipStep G col t x) a = load x a + bipScale G col x t a * bipInProp G col x t a := by
  unfold load bipInProp
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold bipStep
  cases hcb : col b
  · simp [ha]
  · have : ¬ G.Adj b a := fun h => hb b a h (by rw [ha, hcb])
    simp [ha, prop_adj G col x t b a this]

lemma step_valid (hb : IsBipartiteColoring G col) (x) (hx : IsFracMatching G x) (t) :
    IsFracMatching G (bipStep G col t x) := by
  obtain ⟨h0, hs, hz, hl⟩ := hx
  refine ⟨fun u v => (h0 u v).trans (step_ge G col hb x hl t u v), ?_, ?_, ?_⟩
  · intro u v
    unfold bipStep
    cases hu : col u <;> cases hv : col v <;> simp [hs u v]
  · intro u v h
    have h' : ¬ G.Adj v u := fun a => h a.symm
    unfold bipStep
    simp [prop_adj G col x t u v h, prop_adj G col x t v u h', hz u v h]
  · intro a
    cases ha : col a
    · rw [load_black G col x t a ha hb]
      have : ∑ b, bipScale G col x t b * bipProp G col x t a b ≤ ∑ b, bipProp G col x t a b :=
        Finset.sum_le_sum fun b _ => mul_le_of_le_one_left (prop_nonneg G col x hl t a b)
          (scale_bounds G col x hl t b).2.1
      linarith [prop_sum G col x hl t a]
    · rw [load_white G col x t a ha hb]
      linarith [(scale_bounds G col x hl t a).2.2]

lemma run_valid (hb : IsBipartiteColoring G col) (t) : IsFracMatching G (bipRun G col t) := by
  induction t with
  | zero => exact ⟨by simp [bipRun], by simp [bipRun], by simp [bipRun], by simp [bipRun, load]⟩
  | succ t ih => exact step_valid G col hb _ ih t

lemma mono (hb : IsBipartiteColoring G col) (t u v) :
    bipRun G col t u v ≤ bipRun G col (t+1) u v :=
  step_ge G col hb _ (run_valid G col hb t).2.2.2 t u v

lemma load_mono (hb : IsBipartiteColoring G col) (u) : Monotone (fun t => load (bipRun G col t) u) :=
  monotone_nat_of_le_succ fun t => Finset.sum_le_sum fun v _ => mono G col hb t u v

lemma sat (hb : IsBipartiteColoring G col) (t a b) (ha : col a = false)
    (h : (nbrList G a)[t]? = some b) :
    load (bipRun G col (t+1)) a = 1 ∨ load (bipRun G col (t+1)) b = 1 := by
  classical
  have hv := run_valid G col hb t
  have hv' := run_valid G col hb (t+1)
  have hl := hv.2.2.2
  have hab : G.Adj a b := (mem_nbr G a b).1 (List.mem_of_getElem? h)
  have hcb : col b = true := by
    have := hb a b hab
    rw [ha] at this
    cases hc : col b
    · exact absurd hc.symm this
    · rfl
  have hp : bipProp G col (bipRun G col t) t a b = 1 - load (bipRun G col t) a := by
    unfold bipProp; rw [if_pos ⟨ha, h⟩]
  by_cases hc : bipInProp G col (bipRun G col t) t b ≤ 1 - load (bipRun G col t) b
  · left
    have hsc : bipScale G col (bipRun G col t) t b = 1 := by
      unfold bipScale; rw [if_pos hc]
    refine le_antisymm (hv'.2.2.2 a) ?_
    change 1 ≤ load (bipStep G col t (bipRun G col t)) a
    rw [load_black G col _ t a ha hb]
    have := Finset.single_le_sum (f := fun c => bipScale G col (bipRun G col t) t c * bipProp G col (bipRun G col t) t a c)
      (fun c _ => mul_nonneg (scale_bounds G col _ hl t c).1 (prop_nonneg G col _ hl t a c))
      (Finset.mem_univ b)
    rw [hsc, hp, one_mul] at this
    linarith
  · right
    change load (bipStep G col t (bipRun G col t)) b = 1
    rw [load_white G col _ t b hcb hb]
    have hpos : 0 < bipInProp G col (bipRun G col t) t b := by
      push Not at hc; linarith [hl b]
    unfold bipScale
    rw [if_neg hc, div_mul_cancel₀ _ hpos.ne']
    ring

lemma maxi (hb : IsBipartiteColoring G col) (Δ) (hd : ∀ u, col u = false → vdeg G u ≤ Δ) :
    IsMaximalFracMatching G (bipRun G col Δ) := by
  classical
  have hv := run_valid G col hb Δ
  refine ⟨hv, ?_⟩
  have main : ∀ a b, G.Adj a b → col a = false →
      load (bipRun G col Δ) a = 1 ∨ load (bipRun G col Δ) b = 1 := by
    intro a b hab ha
    obtain ⟨t, ht, e⟩ := List.getElem_of_mem ((mem_nbr G a b).2 hab)
    have hlen : (nbrList G a).length = vdeg G a := by
      unfold nbrList vdeg; simp
    have htΔ : t + 1 ≤ Δ := by have := hd a ha; omega
    rcases sat G col hb t a b ha (by rw [List.getElem?_eq_getElem ht, e]) with h | h
    · exact Or.inl (le_antisymm (hv.2.2.2 a) (h ▸ load_mono G col hb a htΔ))
    · exact Or.inr (le_antisymm (hv.2.2.2 b) (h ▸ load_mono G col hb b htΔ))
  intro a b hab
  cases ha : col a
  · exact main a b hab ha
  · have : col b = false := by
      have := hb a b hab
      rw [ha] at this
      cases hc : col b
      · rfl
      · exact absurd hc.symm this
    exact (main b a hab.symm this).symm

section Loc
variable (G₁ G₂ : SimpleGraph (Fin n)) (col₁ col₂ : Fin n → Bool)

lemma agree0 (k w) (h : AgreeUpTo G₁ G₂ col₁ col₂ k w) :
    col₁ w = col₂ w ∧ ∀ z, G₁.Adj w z ↔ G₂.Adj w z := by
  cases k with
  | zero => simpa only [AgreeUpTo] using h
  | succ k =>
    simp only [AgreeUpTo] at h
    exact h.1

lemma agree_succ (k w) (h : AgreeUpTo G₁ G₂ col₁ col₂ (k+1) w) :
    AgreeUpTo G₁ G₂ col₁ col₂ 0 w ∧ ∀ z, G₁.Adj w z → AgreeUpTo G₁ G₂ col₁ col₂ k z := by
  rw [AgreeUpTo] at h
  exact h

lemma agree_mono : ∀ k w, AgreeUpTo G₁ G₂ col₁ col₂ (k+1) w → AgreeUpTo G₁ G₂ col₁ col₂ k w := by
  intro k
  induction k with
  | zero => intro w h; exact (agree_succ _ _ _ _ _ _ h).1
  | succ k ih =>
    intro w h
    have h' := agree_succ _ _ _ _ _ _ h
    rw [AgreeUpTo]
    exact ⟨h'.1, fun z hz => ih z (h'.2 z hz)⟩

lemma nbr_eq (u) (h : ∀ z, G₁.Adj u z ↔ G₂.Adj u z) : nbrList G₁ u = nbrList G₂ u := by
  classical
  unfold nbrList
  congr 1
  ext z; simp [h z]

def Good (t : ℕ) (u : Fin n) : Prop :=
  (∀ v, bipRun G₁ col₁ t u v = bipRun G₂ col₂ t u v)

lemma loc (hb₁ : IsBipartiteColoring G₁ col₁) (hb₂ : IsBipartiteColoring G₂ col₂) :
    ∀ t u, AgreeUpTo G₁ G₂ col₁ col₂ (2*t) u →
      ∀ v, bipRun G₁ col₁ t u v = bipRun G₂ col₂ t u v := by
  intro t
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro u hu v
    have e2 : 2*(t+1) = (2*t+1)+1 := by ring
    rw [e2] at hu
    have hu1 := agree_mono G₁ G₂ col₁ col₂ _ _ hu
    have hu0 := agree_mono G₁ G₂ col₁ col₂ _ _ hu1
    by_cases hadj : G₁.Adj u v
    swap
    · have h' : ¬ G₂.Adj u v := fun h => hadj (((agree0 _ _ _ _ _ _ hu).2 v).2 h)
      rw [(run_valid G₁ col₁ hb₁ (t+1)).2.2.1 u v hadj, (run_valid G₂ col₂ hb₂ (t+1)).2.2.1 u v h']
    have hv1 : AgreeUpTo G₁ G₂ col₁ col₂ (2*t+1) v := (agree_succ _ _ _ _ _ _ hu).2 v hadj
    have hv0 := agree_mono G₁ G₂ col₁ col₂ _ _ hv1
    have key : ∀ w, AgreeUpTo G₁ G₂ col₁ col₂ (2*t) w →
        load (bipRun G₁ col₁ t) w = load (bipRun G₂ col₂ t) w ∧
        col₁ w = col₂ w ∧ ∀ z, bipProp G₁ col₁ (bipRun G₁ col₁ t) t w z
          = bipProp G₂ col₂ (bipRun G₂ col₂ t) t w z := by
      intro w hw
      have h0 := agree0 _ _ _ _ _ _ hw
      have hl : load (bipRun G₁ col₁ t) w = load (bipRun G₂ col₂ t) w :=
        Finset.sum_congr rfl fun z _ => ih w hw z
      refine ⟨hl, h0.1, fun z => ?_⟩
      unfold bipProp
      rw [hl, h0.1, nbr_eq G₁ G₂ w h0.2]
    have sc : ∀ w, AgreeUpTo G₁ G₂ col₁ col₂ (2*t+1) w →
        bipScale G₁ col₁ (bipRun G₁ col₁ t) t w = bipScale G₂ col₂ (bipRun G₂ col₂ t) t w := by
      intro w hw
      have hw0 := agree_mono G₁ G₂ col₁ col₂ _ _ hw
      have hin : bipInProp G₁ col₁ (bipRun G₁ col₁ t) t w = bipInProp G₂ col₂ (bipRun G₂ col₂ t) t w := by
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases h : G₁.Adj w z
        · exact (key z ((agree_succ _ _ _ _ _ _ hw).2 z h)).2.2 w
        · have h' : ¬ G₂.Adj w z := fun a => h (((agree0 _ _ _ _ _ _ hw).2 z).2 a)
          rw [prop_adj G₁ col₁ _ t z w (fun a => h a.symm), prop_adj G₂ col₂ _ t z w (fun a => h' a.symm)]
      unfold bipScale
      rw [hin, (key w hw0).1]
    change bipStep G₁ col₁ t (bipRun G₁ col₁ t) u v = bipStep G₂ col₂ t (bipRun G₂ col₂ t) u v
    unfold bipStep
    rw [(key u hu0).2.1, (key v hv0).2.1, ih u hu0 v, sc u hu1, sc v hv1,
      (key u hu0).2.2 v, (key v hv0).2.2 u]
end Loc

lemma unif (Δ : ℕ) (G : SimpleGraph (Fin n)) (hΔ : 0 < Δ) (hd : ∀ u, vdeg G u = Δ) :
      IsMaximalFracMatching G (uniformFrac G Δ) ∧
      matchingSize (uniformFrac G Δ) = (n : ℝ) / 2 ∧
      ∀ y : Fin n → Fin n → ℝ, IsFracMatching G y →
        matchingSize y ≤ matchingSize (uniformFrac G Δ) := by
  classical
  have hl : ∀ u, load (uniformFrac G Δ) u = 1 := by
    intro u
    have := hd u
    unfold vdeg at this
    unfold load uniformFrac
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, this, nsmul_eq_mul]
    have : (Δ:ℝ) ≠ 0 := by positivity
    field_simp
  have hs : matchingSize (uniformFrac G Δ) = (n : ℝ) / 2 := by
    unfold matchingSize; simp [hl]
  refine ⟨⟨⟨?_, ?_, ?_, fun u => (hl u).le⟩, fun u v _ => Or.inl (hl u)⟩, hs, ?_⟩
  · intro u v; unfold uniformFrac; split_ifs <;> positivity
  · intro u v; unfold uniformFrac; simp only [G.adj_comm]
  · intro u v h; unfold uniformFrac; simp [h]
  · intro y hy
    rw [hs]
    unfold matchingSize
    have : ∑ u, load y u ≤ ∑ u : Fin n, (1:ℝ) := Finset.sum_le_sum fun u _ => hy.2.2.2 u
    simp at this
    linarith

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_e_frac_matching_local.main := by
  refine ⟨fun n G y C => OMA_H_S.weak G y C, fun n G x y => OMA_H_S.two G x y,
    fun n G col hb => ⟨OMA_H_S.run_valid G col hb, OMA_H_S.mono G col hb, OMA_H_S.maxi G col hb⟩,
    ?_, fun n Δ G => OMA_H_S.unif Δ G⟩
  intro n G₁ G₂ c₁ c₂ h₁ h₂ t u v hu _
  exact OMA_H_S.loc G₁ G₂ c₁ c₂ h₁ h₂ t u hu v

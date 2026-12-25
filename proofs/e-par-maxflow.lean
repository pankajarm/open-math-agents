import OMAStatements.S_e_par_maxflow
import Mathlib
namespace OMA_H_O
open OMA.S_e_par_maxflow Finset

variable {n : ℕ}

lemma dle (G : Fin n → Fin n → Prop) (s u : Fin n) : graphDist G s u ≤ n := by
  classical
  unfold graphDist
  split_ifs with h
  · exact (Nat.find_spec h).1.le
  · exact le_rfl

lemma dwalk (G : Fin n → Fin n → Prop) (s u : Fin n) (hd : graphDist G s u < n) :
    HasWalkLen G (graphDist G s u) s u := by
  classical
  unfold graphDist at hd ⊢
  split_ifs at hd ⊢ with h
  · exact (Nat.find_spec h).2
  · exact absurd hd (lt_irrefl _)

lemma dmin (G : Fin n → Fin n → Prop) (s u : Fin n) (k : ℕ) (hw : HasWalkLen G k s u) :
    graphDist G s u ≤ k := by
  classical
  by_cases hk : k < n
  · unfold graphDist
    split_ifs with h
    · exact Nat.find_min' h ⟨hk, hw⟩
    · exact absurd ⟨k, hk, hw⟩ h
  · exact (dle G s u).trans (not_lt.mp hk)

lemma dstep (G : Fin n → Fin n → Prop) (s u v : Fin n) (h : G u v) :
    graphDist G s v ≤ graphDist G s u + 1 := by
  by_cases hk : graphDist G s u < n
  · exact dmin G s v _ ⟨u, dwalk G s u hk, h⟩
  · have := dle G s v
    omega

lemma front (G : Fin n → Fin n → Prop) : ∀ (k : ℕ) (u v : Fin n), HasWalkLen G (k+1) u v →
    ∃ w, G u w ∧ HasWalkLen G k w v := by
  intro k
  induction k with
  | zero =>
    rintro u v ⟨w, hw, h⟩
    have hw' : u = w := hw
    subst hw'
    exact ⟨v, h, rfl⟩
  | succ k ih =>
    rintro u v ⟨w, hw, h⟩
    obtain ⟨x, hx, hx'⟩ := ih u w hw
    exact ⟨x, hx, w, hx', h⟩

lemma tolist (G H : Fin n → Fin n → Prop) (hGH : ∀ u v, H u v → G u v) :
    ∀ (k : ℕ) (u v : Fin n), HasWalkLen H k u v →
    ∃ q : List (Fin n), IsWalk G u v (u :: q) ∧ (u :: q).length = k + 1 ∧
      ∀ e ∈ pathEdges (u :: q), H e.1 e.2 := by
  intro k
  induction k with
  | zero =>
    intro u v h
    have h' : u = v := h
    subst h'
    exact ⟨[], by simp [IsWalk], by simp, by simp [pathEdges]⟩
  | succ k ih =>
    intro u v h
    obtain ⟨w, hw, h'⟩ := front H k u v h
    obtain ⟨q, h1, h2, h3⟩ := ih w v h'
    refine ⟨w :: q, ?_, by simpa using h2, ?_⟩
    · simp only [IsWalk]
      exact ⟨trivial, hGH _ _ hw, h1⟩
    · intro e he
      simp only [pathEdges, List.mem_cons] at he
      rcases he with rfl | he
      · exact hw
      · exact h3 e he

lemma minpath (G : Fin n → Fin n → Prop) (s : Fin n) : ∀ (m : ℕ) (v : Fin n),
    HasWalkLen G m s v → (∀ j < m, ¬ HasWalkLen G j s v) →
    ∃ x : ℕ → Fin n, x 0 = s ∧ x m = v ∧ (∀ i < m, G (x i) (x (i+1))) ∧
      ∀ i ≤ m, HasWalkLen G i s (x i) ∧ ∀ j < i, ¬ HasWalkLen G j s (x i) := by
  intro m
  induction m with
  | zero =>
    intro v h _
    have h' : s = v := h
    subst h'
    refine ⟨fun _ => s, rfl, rfl, by simp, ?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨rfl, by simp⟩
  | succ m ih =>
    rintro v ⟨w, hw, hG⟩ hmin
    obtain ⟨x, h0, h1, h2, h3⟩ := ih w hw
      (fun j hj hwj => hmin (j+1) (by omega) ⟨w, hwj, hG⟩)
    refine ⟨fun i => if i ≤ m then x i else v, by simp [h0], by simp, ?_, ?_⟩
    · intro i hi
      by_cases h : i + 1 ≤ m
      · have h' : i ≤ m := by omega
        simp only [h, h', if_true]
        exact h2 i (by omega)
      · obtain rfl : i = m := by omega
        simpa [h1] using hG
    · intro i hi
      by_cases h : i ≤ m
      · simp only [h, if_true]
        exact h3 i h
      · obtain rfl : i = m + 1 := by omega
        simp only [h, if_false]
        exact ⟨⟨w, hw, hG⟩, hmin⟩

lemma getmin (G : Fin n → Fin n → Prop) (s v : Fin n) (h : ∃ k, HasWalkLen G k s v) :
    ∃ (m : ℕ) (x : ℕ → Fin n), x 0 = s ∧ x m = v ∧ (∀ i < m, G (x i) (x (i+1))) ∧
      HasWalkLen G m s v ∧ ∀ i ≤ m, ∀ j ≤ m, x i = x j → i = j := by
  classical
  obtain ⟨x, h0, h1, h2, h3⟩ := minpath G s (Nat.find h) v (Nat.find_spec h)
    (fun j hj => Nat.find_min h hj)
  refine ⟨_, x, h0, h1, h2, Nat.find_spec h, ?_⟩
  intro i hi j hj hx
  rcases lt_trichotomy i j with hl | hl | hl
  · exact absurd (hx ▸ (h3 i hi).1) ((h3 j hj).2 i hl)
  · exact hl
  · exact absurd (hx ▸ (h3 j hj).1) ((h3 i hi).2 j hl)

lemma reach_lt (G : Fin n → Fin n → Prop) (s v : Fin n) (h : ∃ k, HasWalkLen G k s v) :
    graphDist G s v < n := by
  obtain ⟨m, x, -, -, -, hw, hinj⟩ := getmin G s v h
  have := Fintype.card_le_of_injective (fun i : Fin (m+1) => x i.1)
    (fun i j hij => Fin.ext (hinj i.1 (by omega) j.1 (by omega) hij))
  simp only [Fintype.card_fin] at this
  have := dmin G s v m hw
  omega

lemma cutflow (cap : CapMatrix n) (s t : Fin n) (f : FlowMatrix n) (S : Finset (Fin n))
    (hf : IsValidFlow cap s t f) (hS : IsSTCut s t S) : flowVal f s = cutFlow f S := by
  classical
  have h1 : ∑ u ∈ S, ∑ w, f u w = flowVal f s := by
    refine Finset.sum_eq_single_of_mem s hS.1 ?_
    intro b hb hbs
    exact hf.2.2 b hbs (fun h => hS.2 (h ▸ hb))
  have h2 : ∑ u ∈ S, ∑ w ∈ S, f u w = 0 := by
    have h3 : ∑ u ∈ S, ∑ w ∈ S, f u w = - ∑ u ∈ S, ∑ w ∈ S, f u w := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => hf.1 w u
    omega
  rw [← h1]
  unfold cutFlow
  have h4 : ∀ u ∈ S, ∑ w, f u w = ∑ w ∈ S, f u w + ∑ w ∈ Sᶜ, f u w :=
    fun u _ => (Finset.sum_add_sum_compl S _).symm
  rw [Finset.sum_congr rfl h4, Finset.sum_add_distrib, h2, zero_add]

lemma weak (cap : CapMatrix n) (s t : Fin n) (f : FlowMatrix n) (S : Finset (Fin n))
    (hf : IsValidFlow cap s t f) (hS : IsSTCut s t S) : flowVal f s ≤ cutCap cap S := by
  rw [cutflow cap s t f S hf hS]
  exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hf.2.1 u v

lemma addv (cap : CapMatrix n) (s t : Fin n) (f g : FlowMatrix n)
    (hf : IsValidFlow cap s t f) (hg : IsResidualFlow cap s t f g) :
    IsValidFlow cap s t (addFlow f g) ∧
      flowVal (addFlow f g) s = flowVal f s + flowVal g s := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro u v
    have := hf.1 u v
    have := hg.1 u v
    simp only [addFlow]; omega
  · intro u v
    have := hg.2.1 u v
    simp only [addFlow, resCap] at *; omega
  · intro v h1 h2
    simp only [addFlow, Finset.sum_add_distrib, hf.2.2 v h1 h2, hg.2.2 v h1 h2, add_zero]
  · simp only [flowVal, addFlow, Finset.sum_add_distrib]

lemma unreach (cap : CapMatrix n) (s t : Fin n) (f : FlowMatrix n)
    (hf : IsValidFlow cap s t f) (h : ¬ ∃ k, HasWalkLen (resAdj cap f) k s t) :
    ∃ S : Finset (Fin n), IsSTCut s t S ∧ flowVal f s = cutCap cap S := by
  classical
  have hS : IsSTCut s t (univ.filter fun v => ∃ k, HasWalkLen (resAdj cap f) k s v) := by
    refine ⟨?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      exact ⟨0, rfl⟩
    · simpa only [mem_filter, mem_univ, true_and] using h
  refine ⟨_, hS, ?_⟩
  rw [cutflow cap s t f _ hf hS]
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
  simp only [mem_compl, mem_filter, mem_univ, true_and] at hu hv
  obtain ⟨k, hk⟩ := hu
  have h1 : ¬ resAdj cap f u v := fun ha => hv ⟨k+1, u, hk, ha⟩
  have h2 := hf.2.1 u v
  simp only [resAdj, resCap] at h1
  omega

lemma augment (cap : CapMatrix n) (s t : Fin n) (f : FlowMatrix n) (hst : s ≠ t)
    (hf : IsValidFlow cap s t f) (h : ∃ k, HasWalkLen (resAdj cap f) k s t) :
    ∃ g, IsResidualFlow cap s t f g ∧ flowVal g s = 1 := by
  classical
  obtain ⟨m, x, h0, h1, h2, -, hinj⟩ := getmin _ s t h
  let A : Fin n → Fin n → ℤ := fun u v =>
    ∑ i ∈ range m, if x i = u ∧ x (i+1) = v then (1:ℤ) else 0
  have hA0 : ∀ u v, 0 ≤ A u v := fun u v =>
    Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hA1 : ∀ u v, A u v ≤ resCap cap f u v := by
    intro u v
    have hr : 0 ≤ resCap cap f u v := by
      have := hf.2.1 u v
      simp only [resCap]; omega
    by_cases hex : ∃ i, i < m ∧ x i = u ∧ x (i+1) = v
    · obtain ⟨i, hi, hu, hv⟩ := hex
      have hs : A u v = 1 := by
        have : A u v = if x i = u ∧ x (i+1) = v then (1:ℤ) else 0 := by
          refine Finset.sum_eq_single_of_mem i (mem_range.mpr hi) ?_
          intro j hj hji
          refine if_neg fun hc => hji ?_
          exact hinj j (mem_range.mp hj).le i hi.le (hc.1.trans hu.symm)
        rw [this, if_pos ⟨hu, hv⟩]
      have h3 : 0 < resCap cap f u v := by
        have := h2 i hi
        rw [hu, hv] at this
        exact this
      omega
    · have : A u v = 0 := Finset.sum_eq_zero fun i hi =>
        if_neg fun hc => hex ⟨i, mem_range.mp hi, hc⟩
      omega
  have hrow : ∀ u, ∑ v, (A u v - A v u) =
      (if s = u then (1:ℤ) else 0) - (if t = u then (1:ℤ) else 0) := by
    intro u
    have e1 : ∑ v, A u v = ∑ i ∈ range m, if x i = u then (1:ℤ) else 0 := by
      simp only [A]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hx : x i = u <;> simp [hx]
    have e2 : ∑ v, A v u = ∑ i ∈ range m, if x (i+1) = u then (1:ℤ) else 0 := by
      simp only [A]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hx : x (i+1) = u <;> simp [hx]
    rw [Finset.sum_sub_distrib, e1, e2, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub' (fun i => if x i = u then (1:ℤ) else 0) m, h0, h1]
  refine ⟨fun u v => A u v - A v u, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u v
    ring
  · intro u v
    have := hA1 u v
    have := hA0 v u
    show A u v - A v u ≤ _
    omega
  · intro v hs ht
    show ∑ w, (A v w - A w v) = 0
    rw [hrow, if_neg (Ne.symm hs), if_neg (Ne.symm ht)]
    norm_num
  · show ∑ w, (A s w - A w s) = 1
    rw [hrow, if_pos rfl, if_neg (Ne.symm hst)]
    norm_num

lemma exmax (cap : CapMatrix n) (s t : Fin n) (hst : s ≠ t) :
    ∃ (f : FlowMatrix n) (S : Finset (Fin n)),
        IsValidFlow cap s t f ∧ IsSTCut s t S ∧
        flowVal f s = cutCap cap S ∧
        ∀ f' : FlowMatrix n, IsValidFlow cap s t f' → flowVal f' s ≤ flowVal f s := by
  classical
  obtain ⟨ub, ⟨f, hf, hfu⟩, hub⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ f : FlowMatrix n, IsValidFlow cap s t f ∧ flowVal f s = z)
    ⟨cutCap cap {s}, by
      rintro z ⟨f, hf, rfl⟩
      exact weak cap s t f {s} hf ⟨by simp, by simpa using hst.symm⟩⟩
    ⟨_, fun _ _ => 0, ⟨by simp, by simp, by simp⟩, rfl⟩
  have hmax : ∀ f' : FlowMatrix n, IsValidFlow cap s t f' → flowVal f' s ≤ flowVal f s :=
    fun f' hf' => hfu ▸ hub _ ⟨f', hf', rfl⟩
  have hun : ¬ ∃ k, HasWalkLen (resAdj cap f) k s t := by
    intro h
    obtain ⟨g, hg, hg1⟩ := augment cap s t f hst hf h
    obtain ⟨h1, h2⟩ := addv cap s t f g hf hg
    have := hmax _ h1
    omega
  obtain ⟨S, hS, hv⟩ := unreach cap s t f hf hun
  exact ⟨f, S, hf, hS, hv, hmax⟩

lemma phase (cap : CapMatrix n) (s t : Fin n) (f g : FlowMatrix n)
    (hg : IsBlockingFlow cap s t f g) :
    (∀ w : Fin n,
        graphDist (resAdj cap f) s w ≤ graphDist (resAdj cap (addFlow f g)) s w) ∧
      (graphDist (resAdj cap f) s t < n →
        graphDist (resAdj cap f) s t < graphDist (resAdj cap (addFlow f g)) s t) := by
  obtain ⟨hr, hlev, hbl⟩ := hg
  have key : ∀ (k : ℕ) (w : Fin n), HasWalkLen (resAdj cap (addFlow f g)) k s w →
      graphDist (resAdj cap f) s w ≤ k ∧ (graphDist (resAdj cap f) s w = k →
        HasWalkLen (fun u v => resAdj cap f u v ∧ g u v < resCap cap f u v) k s w) := by
    intro k
    induction k with
    | zero =>
      intro w h
      exact ⟨dmin _ s w 0 h, fun _ => h⟩
    | succ k ih =>
      rintro v ⟨w, hw, hG⟩
      obtain ⟨i1, i2⟩ := ih w hw
      have hlt : g w v < resCap cap f w v := by
        simp only [resAdj, resCap, addFlow] at hG ⊢
        omega
      by_cases ha : resAdj cap f w v
      · have := dstep _ s w v ha
        exact ⟨by omega, fun he => ⟨w, i2 (by omega), ha, hlt⟩⟩
      · have h1 := hr.1 w v
        have h2 : 0 < g v w := by
          simp only [resAdj] at ha
          omega
        have := hlev v w h2
        exact ⟨by omega, fun he => by omega⟩
  have mono : ∀ w : Fin n,
      graphDist (resAdj cap f) s w ≤ graphDist (resAdj cap (addFlow f g)) s w := by
    intro w
    by_cases h : graphDist (resAdj cap (addFlow f g)) s w < n
    · exact (key _ w (dwalk _ s w h)).1
    · exact (dle _ s w).trans (not_lt.mp h)
  refine ⟨mono, fun hlt => lt_of_le_of_ne (mono t) fun he => ?_⟩
  have hw := (key _ t (dwalk _ s t (he ▸ hlt))).2 he
  obtain ⟨q, h1, h2, h3⟩ := tolist (resAdj cap f) _ (fun _ _ h => h.1) _ s t hw
  obtain ⟨e, he1, he2⟩ := hbl _ h1 (by rw [h2, he])
  exact absurd he2 (h3 e he1).2.ne

end OMA_H_O
open OMA_H_O OMA.S_e_par_maxflow in
theorem OMA.solution : type_of% @OMA.S_e_par_maxflow.main := by
  have cut : ∀ (n : ℕ) (cap : CapMatrix n) (s t : Fin n) (f : FlowMatrix n),
      IsValidFlow cap s t f → graphDist (resAdj cap f) s t = n →
      ∃ S : Finset (Fin n), IsSTCut s t S ∧ flowVal f s = cutCap cap S := by
    intro n cap s t f hf hd
    exact unreach cap s t f hf fun h => (reach_lt _ s t h).ne hd
  refine ⟨fun n cap s t f S hf hS => ⟨cutflow cap s t f S hf hS, weak cap s t f S hf hS⟩,
    fun n cap s t f g hf hg => addv cap s t f g hf hg,
    fun n cap s t f _ hf hd => cut n cap s t f hf hd,
    fun n cap s t hst => exmax cap s t hst,
    fun n cap s t f g _ hg => phase cap s t f g hg, ?_⟩
  intro n cap s t seq hst h0 hstep
  have key : ∀ (k : ℕ) (hk : k < n + 1), IsValidFlow cap s t (seq ⟨k, hk⟩) ∧
      k ≤ graphDist (resAdj cap (seq ⟨k, hk⟩)) s t := by
    intro k
    induction k with
    | zero => exact fun hk => ⟨h0, Nat.zero_le _⟩
    | succ k ih =>
      intro hk
      obtain ⟨i1, i2⟩ := ih (by omega)
      have hs := hstep ⟨k, by omega⟩
      simp only [Fin.castSucc_mk, Fin.succ_mk] at hs
      rcases hs with ⟨hd, he⟩ | ⟨g, hg, he⟩
      · rw [he]
        exact ⟨i1, by omega⟩
      · rw [he]
        refine ⟨(addv cap s t _ g i1 hg.1).1, ?_⟩
        obtain ⟨p1, p2⟩ := phase cap s t _ g hg
        have p3 := p1 t
        by_cases hd : graphDist (resAdj cap (seq ⟨k, by omega⟩)) s t < n
        · have := p2 hd
          omega
        · omega
  obtain ⟨hv, hd⟩ := key n (by omega)
  refine ⟨hv, fun f' hf' => ?_⟩
  obtain ⟨S, hS, he⟩ := cut n cap s t _ hv (le_antisymm (dle _ s t) hd)
  have := weak cap s t f' S hf' hS
  rw [← he] at this
  exact this

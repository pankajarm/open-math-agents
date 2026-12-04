import OMAStatements.S_mo_107202
import Mathlib

namespace OMA.S_mo_107202.Sol

open OMA.S_mo_107202 SimpleGraph

noncomputable def xc (n m : ℕ) (k : ℕ) : ℝ :=
  if k < m then (k : ℝ) / n else ((k : ℝ) - m + 1)

noncomputable def pt (n m : ℕ) (i : Fin n) : Plane :=
  EuclideanSpace.single (0 : Fin 2) (xc n m i.val)

lemma dist_pt (n m : ℕ) (i j : Fin n) : dist (pt n m i) (pt n m j) = |xc n m i - xc n m j| := by
  simp [pt, Real.dist_eq]

lemma xc_lt_one {n m k : ℕ} (hk : k < m) (hmn : m ≤ n) : xc n m k < 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  simp only [xc, if_pos hk]
  rw [div_lt_one hn]; exact_mod_cast (show k < n by omega)

lemma xc_nonneg {n m k : ℕ} : 0 ≤ xc n m k := by
  unfold xc
  split_ifs with h
  · positivity
  · have : (m : ℝ) ≤ k := by exact_mod_cast (show m ≤ k by omega)
    linarith

lemma xc_mono {n m k : ℕ} (hmn : m ≤ n) (hk : k + 1 < n) : xc n m k ≤ xc n m (k + 1) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold xc
  split_ifs with h1 h2 h2
  · apply div_le_div_of_nonneg_right _ hn.le; push_cast; linarith
  · have : (k : ℝ) / n ≤ 1 := by
      rw [div_le_one hn]; exact_mod_cast (show k ≤ n by omega)
    have : (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ k + 1 by omega)
    linarith
  · omega
  · push_cast; linarith

lemma pt_inj (n m : ℕ) (hmn : m ≤ n) : Function.Injective (pt n m) := by
  intro i j h
  have h2 : dist (pt n m i) (pt n m j) = 0 := by rw [h]; simp
  rw [dist_pt, abs_eq_zero, sub_eq_zero] at h2
  have hn : (0 : ℝ) < n := by
    have := i.2; exact_mod_cast (show 0 < n by omega)
  apply Fin.ext
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · simp only [xc, if_pos hi, if_pos hj] at h2
    rw [div_left_inj' hn.ne'] at h2; exact_mod_cast h2
  · have := xc_lt_one (n := n) hi hmn
    simp only [xc, if_neg hj] at h2 this
    have : (m : ℝ) ≤ j.val := by exact_mod_cast (show m ≤ j.val by omega)
    linarith
  · have := xc_lt_one (n := n) hj hmn
    simp only [xc, if_neg hi] at h2 this
    have : (m : ℝ) ≤ i.val := by exact_mod_cast (show m ≤ i.val by omega)
    linarith
  · simp only [xc, if_neg hi, if_neg hj] at h2
    have : (i.val : ℝ) = j.val := by linarith
    exact_mod_cast this

/-- the graph built from G -/
def Gc {n : ℕ} (m : ℕ) (G : SimpleGraph (Fin n)) : SimpleGraph {v : Fin n // v.val < m} :=
  G.comap Subtype.val

noncomputable def cl {n : ℕ} (m : ℕ) (G : SimpleGraph (Fin n)) :
    SimpleGraph {v : Fin n // v.val < m} := by
  classical
  exact if (Gc m G).Connected then Gc m G else (Gc m G)ᶜ

def hasN {n : ℕ} (m : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∃ c : Fin n, c.val < m ∧ G.Adj c v

def cross {n : ℕ} (m : ℕ) (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  u.val < m ∧ m ≤ v.val ∧ (hasN m G v → G.Adj u v)

def HHrel {n : ℕ} (m : ℕ) (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  (∃ hu : u.val < m, ∃ hv : v.val < m, (cl m G).Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
    cross m G u v ∨ cross m G v u

lemma HHrel_symm {n : ℕ} (m : ℕ) (G : SimpleGraph (Fin n)) (u v : Fin n)
    (h : HHrel m G u v) : HHrel m G v u := by
  rcases h with ⟨hu, hv, h⟩ | h | h
  · exact Or.inl ⟨hv, hu, h.symm⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

lemma HHrel_irrefl {n : ℕ} (m : ℕ) (G : SimpleGraph (Fin n)) (u : Fin n) :
    ¬ HHrel m G u u := by
  rintro (⟨hu, hv, h⟩ | h | h)
  · exact (cl m G).loopless.irrefl _ h
  · exact absurd h.2.1 (by have := h.1; omega)
  · exact absurd h.2.1 (by have := h.1; omega)

noncomputable def HH {n : ℕ} (m : ℕ) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (HHrel m G)

lemma HH_adj {n : ℕ} (m : ℕ) (G : SimpleGraph (Fin n)) (u v : Fin n) :
    (HH m G).Adj u v ↔ HHrel m G u v := by
  unfold HH
  rw [fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact HHrel_symm m G _ _ h
  · intro h
    refine ⟨fun e => ?_, Or.inl h⟩
    subst e; exact HHrel_irrefl m G _ h

lemma cl_connected {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) (G : SimpleGraph (Fin n)) :
    (cl m G).Connected := by
  have : Nonempty {v : Fin n // v.val < m} := ⟨⟨⟨0, by omega⟩, hm⟩⟩
  unfold cl
  split_ifs with h
  · exact h
  · exact (connected_or_connected_compl (G := Gc m G)).resolve_left h

lemma HH_connected {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) (G : SimpleGraph (Fin n)) :
    (HH m G).Connected := by
  have hc := cl_connected hm hmn G
  let f : cl m G →g HH m G := ⟨Subtype.val, fun {a b} h => (HH_adj m G _ _).2 (Or.inl ⟨a.2, b.2, h⟩)⟩
  let c0 : Fin n := ⟨0, by omega⟩
  have hc0 : c0.val < m := hm
  have key : ∀ v, (HH m G).Reachable c0 v := by
    intro v
    by_cases hv : v.val < m
    · exact (hc.preconnected ⟨c0, hc0⟩ ⟨v, hv⟩).map f
    · by_cases hN : hasN m G v
      · obtain ⟨c, hcm, hcv⟩ := hN
        have r1 : (HH m G).Reachable c0 c := (hc.preconnected ⟨c0, hc0⟩ ⟨c, hcm⟩).map f
        exact r1.trans (Adj.reachable ((HH_adj m G _ _).2 (Or.inr (Or.inl ⟨hcm, by omega, fun _ => hcv⟩))))
      · exact Adj.reachable ((HH_adj m G _ _).2 (Or.inr (Or.inl ⟨hc0, by omega, fun h => absurd h hN⟩)))
  have : Nonempty (Fin n) := ⟨c0⟩
  exact ⟨fun u v => (key u).symm.trans (key v)⟩

lemma weight_mono {n : ℕ} (p : Fin n → Plane) {G G' : SimpleGraph (Fin n)} (h : G ≤ G') :
    weight p G ≤ weight p G' := by
  classical
  unfold weight
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, h h1.2⟩ h2
  · exact dist_nonneg
  · exact le_rfl

lemma sum_range_tele (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f (i + 1) - f i) = f n - f 0 := Finset.sum_range_sub f n

lemma weight_path {n m K : ℕ} (hm : 0 < m) (hK : 0 < K) (hn : n = m + K) :
    weight (pt n m) (pathGraph n) = K := by
  classical
  have hmn : m ≤ n := by omega
  unfold weight
  have inner : ∀ i : Fin n, (∑ j : Fin n, if i < j ∧ (pathGraph n).Adj i j then
      dist (pt n m i) (pt n m j) else 0) =
      if i.val + 1 < n then xc n m (i.val + 1) - xc n m i.val else 0 := by
    intro i
    split_ifs with hi
    · rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
      · have h1 : i < (⟨i.val + 1, hi⟩ : Fin n) := by
          rw [Fin.lt_def]; simp
        have h2 : (pathGraph n).Adj i ⟨i.val + 1, hi⟩ := by
          rw [pathGraph_adj]; left; rfl
        have := xc_mono (n := n) (m := m) (k := i.val) hmn hi
        rw [if_pos ⟨h1, h2⟩, dist_pt, abs_sub_comm, abs_of_nonneg]
        simp only at this ⊢
        linarith
      · intro j _ hj
        rw [if_neg]
        rintro ⟨h1, h2⟩
        rw [pathGraph_adj] at h2
        rw [Fin.lt_def] at h1
        apply hj; ext; simp only; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    · apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      rintro ⟨h1, h2⟩
      rw [pathGraph_adj] at h2
      rw [Fin.lt_def] at h1
      have := j.2
      omega
  simp_rw [inner]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i + 1 < n then xc n m (i + 1) - xc n m i else 0) n]
  obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [hn', Finset.sum_range_succ, if_neg (by omega), add_zero]
  rw [Finset.sum_congr rfl (fun i hi => if_pos (by rw [Finset.mem_range] at hi; omega))]
  rw [sum_range_tele]
  have h0 : xc n m 0 = 0 := by simp [xc, hm]
  have h1 : xc n m n' = K := by
    simp only [xc, if_neg (show ¬ n' < m by omega)]
    have : (n' : ℝ) + 1 = m + K := by exact_mod_cast (show n' + 1 = m + K by omega)
    linarith
  rw [← hn', h0, h1, sub_zero]

lemma sum_fin_id (K : ℕ) : ∑ t : Fin K, (t.val : ℝ) = K * (K - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun t => (t : ℝ)) K]
  induction K with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma weight_tree_lb {n m K : ℕ} (hm : 0 < m) (hK : 0 < K) (hn : n = m + K)
    (G T : SimpleGraph (Fin n)) (hT : T ≤ HH m G) (hTt : T.IsTree) :
    (K : ℝ) * (K - 1) / 2 < weight (pt n m) T := by
  classical
  have hmn : m ≤ n := by omega
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  let l : Fin K → Fin n := fun t => ⟨m + t.val, by omega⟩
  have hw : ∀ t : Fin K, ∃ w : Fin n, w.val < m ∧ T.Adj w (l t) := by
    intro t
    obtain ⟨w, hw⟩ := hTt.1.preconnected.exists_adj_of_nontrivial (l t)
    refine ⟨w, ?_, hw.symm⟩
    rcases (HH_adj m G _ _).1 (hT hw) with ⟨h1, _, _⟩ | h | h
    · simp [l] at h1
    · exact absurd h.1 (by simp [l])
    · exact h.1
  choose w hwm hwa using hw
  let F : Fin n × Fin n → ℝ := fun q =>
    if q.1 < q.2 ∧ T.Adj q.1 q.2 then dist (pt n m q.1) (pt n m q.2) else 0
  have hF : weight (pt n m) T = ∑ q ∈ Finset.univ ×ˢ Finset.univ, F q := by
    unfold weight
    rw [Finset.sum_product]
  let g : Fin K → Fin n × Fin n := fun t => (w t, l t)
  have hg : Function.Injective g := by
    intro s t h
    have := congrArg (fun q => q.2.val) h
    simp [g, l] at this
    exact Fin.ext this
  have hsub : ∑ t : Fin K, F (g t) ≤ ∑ q ∈ Finset.univ ×ˢ Finset.univ, F q := by
    rw [← Finset.sum_image (fun s _ t _ h => hg h)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q _; simp
    · intro q _ _; simp only [F]; split_ifs
      · exact dist_nonneg
      · exact le_rfl
  have hval : ∀ t : Fin K, (t.val : ℝ) < F (g t) := by
    intro t
    have hlt : w t < l t := by rw [Fin.lt_def]; simp [l]; have := hwm t; omega
    simp only [F, g]
    rw [if_pos ⟨hlt, hwa t⟩, dist_pt]
    have hx1 := xc_lt_one (n := n) (hwm t) hmn
    have hx0 := xc_nonneg (n := n) (m := m) (k := (w t).val)
    have hl : xc n m (l t).val = t.val + 1 := by
      simp only [l, xc, if_neg (show ¬ m + t.val < m by omega)]
      push_cast; ring
    rw [hl, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  have : Finset.univ.Nonempty (α := Fin K) := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  rw [← sum_fin_id, hF]
  exact lt_of_lt_of_le (Finset.sum_lt_sum_of_nonempty this (fun t _ => hval t)) hsub

lemma expensive_HH (a : ℝ) (ha : 0 < a) {n m K : ℕ} (hK : K = ⌈2 * a⌉₊ + 1) (hm : 0 < m)
    (hn : n = m + K) (G : SimpleGraph (Fin n)) : expensive a (pt n m) (HH m G) := by
  have hK0 : 0 < K := by omega
  have hmn : m ≤ n := by omega
  refine ⟨HH_connected hm hmn G, ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hP : (pathGraph n).Connected := ⟨pathGraph_preconnected n⟩
  obtain ⟨B, hBle, hB⟩ := hP.exists_isTree_le
  refine ⟨B, hB, fun T hT hTt => ?_⟩
  have h1 := weight_mono (pt n m) hBle
  rw [weight_path hm hK0 hn] at h1
  have h2 := weight_tree_lb hm hK0 hn G T hT hTt
  have h3 : 2 * a ≤ (K : ℝ) - 1 := by
    have := Nat.le_ceil (2 * a)
    have : (K : ℝ) = (⌈2 * a⌉₊ : ℝ) + 1 := by rw [hK]; push_cast; ring
    linarith
  have hK1 : (0 : ℝ) ≤ K := by positivity
  calc a * weight (pt n m) B ≤ a * K := mul_le_mul_of_nonneg_left h1 ha.le
    _ ≤ K * (K - 1) / 2 := by nlinarith
    _ < weight (pt n m) T := h2

lemma cl_adj {n m : ℕ} (G : SimpleGraph (Fin n)) (a b : {v : Fin n // v.val < m}) :
    (cl m G).Adj a b ↔ ((Gc m G).Connected ∧ G.Adj a b) ∨
      (¬ (Gc m G).Connected ∧ a ≠ b ∧ ¬ G.Adj a b) := by
  unfold cl Gc
  split_ifs with h
  · simp [h]
  · simp [h]

abbrev Extra (K : ℕ) := Prop × (Fin K → Prop) × (Fin K → Fin K → Prop)

theorem sol : type_of% @OMA.S_mo_107202.main := by
  intro a ha
  set K := ⌈2 * a⌉₊ + 1 with hK
  refine ⟨Nat.card (Extra K), K + 1, Nat.card_pos, ?_⟩
  intro n hNn
  set m := n - K with hm'
  have hm : 0 < m := by omega
  have hn : n = m + K := by omega
  have hmn : m ≤ n := by omega
  refine ⟨pt n m, pt_inj n m hmn, fun i => by simp [pt], ?_⟩
  let l : Fin K → Fin n := fun t => ⟨m + t.val, by omega⟩
  let Φ : SimpleGraph (Fin n) → {G : SimpleGraph (Fin n) // expensive a (pt n m) G} × Extra K :=
    fun G => (⟨HH m G, expensive_HH a ha hK hm hn G⟩,
      (Gc m G).Connected, fun t => hasN m G (l t), fun s t => G.Adj (l s) (l t))
  have hinj : Function.Injective Φ := by
    intro G1 G2 h
    simp only [Φ, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨hH, hP, hN, hL⟩ := h
    have hHa : ∀ u v, (HH m G1).Adj u v ↔ (HH m G2).Adj u v := by
      intro u v; rw [hH]
    have hNv : ∀ v : Fin n, m ≤ v.val → (hasN m G1 v ↔ hasN m G2 v) := by
      intro v hv
      have := congrFun hN ⟨v.val - m, by omega⟩
      have hv' : l ⟨v.val - m, by omega⟩ = v := by ext; simp [l]; omega
      rw [hv'] at this; rw [this]
    -- cluster-lonely case
    have cl_lo : ∀ u v : Fin n, u.val < m → m ≤ v.val → (G1.Adj u v ↔ G2.Adj u v) := by
      intro u v hu hv
      have e := hHa u v
      have c1 : (HH m G1).Adj u v ↔ (hasN m G1 v → G1.Adj u v) := by
        rw [HH_adj]
        constructor
        · rintro (⟨_, hv', _⟩ | h | h)
          · omega
          · exact h.2.2
          · exact absurd h.1 (by omega)
        · intro h; exact Or.inr (Or.inl ⟨hu, hv, h⟩)
      have c2 : (HH m G2).Adj u v ↔ (hasN m G2 v → G2.Adj u v) := by
        rw [HH_adj]
        constructor
        · rintro (⟨_, hv', _⟩ | h | h)
          · omega
          · exact h.2.2
          · exact absurd h.1 (by omega)
        · intro h; exact Or.inr (Or.inl ⟨hu, hv, h⟩)
      rw [c1, c2] at e
      by_cases h1 : hasN m G1 v
      · have h2 := (hNv v hv).1 h1
        constructor
        · intro _; exact (e.1 (fun _ => ‹G1.Adj u v›)) h2
        · intro _; exact (e.2 (fun _ => ‹G2.Adj u v›)) h1
      · have h2 : ¬ hasN m G2 v := fun h => h1 ((hNv v hv).2 h)
        constructor
        · intro h; exact absurd ⟨u, hu, h⟩ h1
        · intro h; exact absurd ⟨u, hu, h⟩ h2
    ext u v
    by_cases hu : u.val < m <;> by_cases hv : v.val < m
    · have e := hHa u v
      have c : ∀ G : SimpleGraph (Fin n), (HH m G).Adj u v ↔ (cl m G).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
        intro G
        rw [HH_adj]
        constructor
        · rintro (⟨_, _, h⟩ | h | h)
          · exact h
          · exact absurd h.2.1 (by omega)
          · exact absurd h.2.1 (by omega)
        · intro h; exact Or.inl ⟨hu, hv, h⟩
      rw [c, c, cl_adj, cl_adj, hP] at e
      by_cases huv : u = v
      · subst huv; simp
      have huv' : (⟨u, hu⟩ : {v : Fin n // v.val < m}) ≠ ⟨v, hv⟩ := by
        intro h; exact huv (congrArg Subtype.val h)
      by_cases hc : (Gc m G2).Connected
      · simpa [hc] using e
      · simp only [hc, false_and, false_or, true_and, not_false_eq_true, ne_eq, huv',
          not_false_eq_true] at e
        exact not_iff_not.1 e
    · exact cl_lo u v hu (by omega)
    · rw [G1.adj_comm, G2.adj_comm]; exact cl_lo v u hv (by omega)
    · have := congrFun (congrFun hL ⟨u.val - m, by omega⟩) ⟨v.val - m, by omega⟩
      have hu' : l ⟨u.val - m, by omega⟩ = u := by ext; simp [l]; omega
      have hv' : l ⟨v.val - m, by omega⟩ = v := by ext; simp [l]; omega
      rw [hu', hv'] at this
      rw [this]
  have := Nat.card_le_card_of_injective Φ hinj
  rw [Nat.card_prod, mul_comm] at this
  exact this

end OMA.S_mo_107202.Sol

theorem OMA.solution : type_of% @OMA.S_mo_107202.main := OMA.S_mo_107202.Sol.sol

import OMAStatements.S_e_emst_3d
import Mathlib

namespace OMA_H_O
open OMA.S_e_emst_3d

lemma tw {d n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d)) (G : SimpleGraph (Fin n))
    (S : Finset (Sym2 (Fin n))) (hS : ∀ e, e ∈ S ↔ e ∈ G.edgeSet) :
    totalWeight P G = ∑ e ∈ S, edgeDist P e := by
  classical
  unfold totalWeight
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext e
  rw [hS, SimpleGraph.mem_edgeFinset]

lemma dich {n : ℕ} {T : SimpleGraph (Fin n)} (u v : Fin n) {x w : Fin n} (p : T.Walk x w) :
    ((T.deleteEdges {s(u, v)}).Reachable u x ∨ (T.deleteEdges {s(u, v)}).Reachable v x) →
    ((T.deleteEdges {s(u, v)}).Reachable u w ∨ (T.deleteEdges {s(u, v)}).Reachable v w) := by
  induction p with
  | nil => exact id
  | @cons x y z h p ih =>
    intro hx
    apply ih
    by_cases e : s(x, y) = s(u, v)
    · rcases Sym2.eq_iff.1 e with ⟨_, h2⟩ | ⟨_, h2⟩
      · right; rw [h2]
      · left; rw [h2]
    · have ha : (T.deleteEdges {s(u, v)}).Adj x y := by
        rw [SimpleGraph.deleteEdges_adj]; exact ⟨h, e⟩
      exact hx.imp (fun k => k.trans ha.reachable) (fun k => k.trans ha.reachable)

lemma exch {d n : ℕ} {P : Fin n → EuclideanSpace ℝ (Fin d)} {T : SimpleGraph (Fin n)}
    (hT : IsEMST P T) (u v a b : Fin n) (huv : T.Adj u v)
    (ha : (T.deleteEdges {s(u, v)}).Reachable u a)
    (hb : (T.deleteEdges {s(u, v)}).Reachable v b) :
    dist (P u) (P v) ≤ dist (P a) (P b) := by
  classical
  have hbr : ¬ (T.deleteEdges {s(u, v)}).Reachable u v := by
    have := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hT.1.isAcyclic huv
    rw [SimpleGraph.isBridge_iff] at this
    first | exact this | exact this.2
  have hac : (T.deleteEdges {s(u, v)}).IsAcyclic :=
    hT.1.isAcyclic.anti (SimpleGraph.deleteEdges_le _)
  have hd := fun w => dich u v (hT.1.connected.preconnected u w).some (Or.inl (SimpleGraph.Reachable.refl _))
  have hTe : ∀ e, e ∈ T.edgeSet ↔ e = s(u, v) ∨ e ∈ (T.deleteEdges {s(u, v)}).edgeSet := by
    intro e
    rw [SimpleGraph.edgeSet_deleteEdges]
    by_cases h : e = s(u, v)
    · simp [h, huv]
    · simp [h]
  have hue : s(u, v) ∉ (T.deleteEdges {s(u, v)}).edgeSet := by
    rw [SimpleGraph.edgeSet_deleteEdges]; simp
  generalize T.deleteEdges {s(u, v)} = H at *
  have hab : ¬ H.Reachable a b := fun h => hbr (ha.trans (h.trans hb.symm))
  have hne : a ≠ b := fun h => hab (h ▸ SimpleGraph.Reachable.refl _)
  have hNe : ∀ e, e ∈ (H ⊔ SimpleGraph.edge a b).edgeSet ↔ e = s(a, b) ∨ e ∈ H.edgeSet := by
    intro e
    rw [SimpleGraph.edgeSet_sup, SimpleGraph.edge_edgeSet_of_ne hne]
    simp [or_comm]
  have hle : H ≤ H ⊔ SimpleGraph.edge a b := le_sup_left
  have hadj : (H ⊔ SimpleGraph.edge a b).Adj a b := (hNe s(a, b)).2 (Or.inl rfl)
  have hr : ∀ w, (H ⊔ SimpleGraph.edge a b).Reachable u w := by
    intro w
    rcases hd w with h | h
    · exact h.mono hle
    · exact (ha.mono hle).trans (hadj.reachable.trans ((hb.symm.trans h).mono hle))
  have hN : (H ⊔ SimpleGraph.edge a b).IsTree := by
    haveI : Nonempty (Fin n) := ⟨u⟩
    exact ⟨⟨fun x y => (hr x).symm.trans (hr y)⟩,
      (SimpleGraph.isAcyclic_add_edge_iff_of_not_reachable a b hab).2 hac⟩
  have key := hT.2 _ hN
  let S := Finset.univ.filter (fun e => e ∈ H.edgeSet)
  have hS : ∀ e, e ∈ S ↔ e ∈ H.edgeSet := fun e => by simp [S]
  rw [tw P T (insert s(u, v) S) (fun e => by rw [Finset.mem_insert, hS, hTe]),
    tw P _ (insert s(a, b) S) (fun e => by rw [Finset.mem_insert, hS, hNe]),
    Finset.sum_insert (by rw [hS]; exact hue),
    Finset.sum_insert (by rw [hS]; exact fun h => hab (SimpleGraph.Adj.reachable h))] at key
  have k2 : dist (P u) (P v) + _ ≤ dist (P a) (P b) + _ := key
  linarith

open MeasureTheory Metric in
lemma pack {d : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d))) (hs : ∀ c ∈ s, ‖c‖ ≤ 1)
    (h : ∀ c ∈ s, ∀ e ∈ s, c ≠ e → 1 ≤ ‖c - e‖) : s.card ≤ 3 ^ d := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
  have D : Set.PairwiseDisjoint (s : Set (EuclideanSpace ℝ (Fin d))) (fun c => ball c (1/2 : ℝ)) := by
    intro c hc e he hce
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    linarith [h c hc e he hce]
  have A : (⋃ c ∈ s, ball c (1/2 : ℝ)) ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (3/2) := by
    refine Set.iUnion₂_subset fun c hc => ball_subset_ball' ?_
    rw [dist_zero_right]; linarith [hs c hc]
  have I := measure_mono (μ := μ) A
  rw [measure_biUnion_finset D (fun c _ => measurableSet_ball)] at I
  simp only [μ, Measure.addHaar_ball_of_pos volume _ (show (0:ℝ) < 1/2 by norm_num),
    Measure.addHaar_ball_of_pos volume _ (show (0:ℝ) < 3/2 by norm_num), Finset.sum_const,
    nsmul_eq_mul, finrank_euclideanSpace, Fintype.card_fin] at I
  rw [← mul_assoc] at I
  have J := (ENNReal.mul_le_mul_iff_left (measure_ball_pos volume _ zero_lt_one).ne'
    measure_ball_lt_top.ne).1 I
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at J
  have e : (3/2 : ℝ)^d = 3^d * (1/2)^d := by rw [← mul_pow]; norm_num
  rw [e] at J
  exact_mod_cast le_of_mul_le_mul_right J (by positivity)

lemma ang {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E)
    (h1 : ‖x‖ ≤ ‖x - y‖) (h2 : ‖y‖ ≤ ‖x - y‖) : 2 * inner ℝ x y ≤ ‖x‖ * ‖y‖ := by
  have h := norm_sub_sq_real x y
  have := norm_nonneg x
  have := norm_nonneg y
  rcases le_total ‖x‖ ‖y‖ with g | g <;> nlinarith

lemma sepn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E)
    (hx : x ≠ 0) (hy : y ≠ 0) (h : 2 * inner ℝ x y ≤ ‖x‖ * ‖y‖) :
    1 ≤ ‖(‖x‖⁻¹ • x) - (‖y‖⁻¹ • y)‖ := by
  have px := norm_pos_iff.2 hx
  have py := norm_pos_iff.2 hy
  have e := norm_sub_sq_real (‖x‖⁻¹ • x) (‖y‖⁻¹ • y)
  have nx : ‖(‖x‖⁻¹ • x)‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx
  have ny : ‖(‖y‖⁻¹ • y)‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hy
  rw [nx, ny, real_inner_smul_left, real_inner_smul_right] at e
  have : 2 * (‖x‖⁻¹ * (‖y‖⁻¹ * inner ℝ x y)) ≤ 1 := by
    have : 2 * (‖x‖⁻¹ * (‖y‖⁻¹ * inner ℝ x y)) = (2 * inner ℝ x y) / (‖x‖ * ‖y‖) := by
      field_simp
    rw [this]; exact (div_le_one (by positivity)).2 h
  nlinarith [norm_nonneg ((‖x‖⁻¹ • x) - (‖y‖⁻¹ • y))]

lemma walkd {d n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d)) {T : SimpleGraph (Fin n)}
    {a b : Fin n} (p : T.Walk a b) : dist (P a) (P b) ≤ (p.edges.map (edgeDist P)).sum := by
  induction p with
  | nil => simp
  | @cons x y z h p ih =>
    rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons]
    have : edgeDist P s(x, y) = dist (P x) (P y) := rfl
    rw [this]
    linarith [dist_triangle (P x) (P y) (P z)]

lemma lowb {d n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d)) {T : SimpleGraph (Fin n)}
    (hT : T.Connected) (a b : Fin n) : dist (P a) (P b) ≤ totalWeight P T := by
  classical
  obtain ⟨p, hp⟩ := (hT.preconnected a b).exists_isPath
  refine (walkd P p).trans ?_
  rw [← List.sum_toFinset _ hp.isTrail.edges_nodup,
    tw P T (Finset.univ.filter (fun e => e ∈ T.edgeSet)) (by simp)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact p.edges_subset_edgeSet (List.mem_toFinset.1 he)
  · intro e _ _
    induction e using Sym2.ind with
    | _ x y =>
      show (0:ℝ) ≤ dist (P x) (P y)
      exact dist_nonneg

lemma pc (m : ℕ) : (pathGraph (m+1)).Connected := by
  have h : ∀ (i : ℕ) (hi : i < m + 1), (pathGraph (m+1)).Reachable ⟨0, by omega⟩ ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ i ih =>
      intro hi
      have : (pathGraph (m+1)).Adj ⟨i, by omega⟩ ⟨i+1, hi⟩ := Or.inl rfl
      exact (ih (by omega)).trans this.reachable
  exact ⟨fun x y => (h x.1 x.2).symm.trans (h y.1 y.2)⟩

def ed (m : ℕ) (i : Fin m) : Sym2 (Fin (m+1)) := s(i.castSucc, i.succ)

lemma ed_inj (m : ℕ) : Function.Injective (ed m) := by
  intro i j h
  rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.castSucc_injective _ h1
  · have a := congrArg Fin.val h1
    have b := congrArg Fin.val h2
    simp at a b
    omega

lemma ed_mem (m : ℕ) (e : Sym2 (Fin (m+1))) :
    e ∈ Finset.univ.map ⟨ed m, ed_inj m⟩ ↔ e ∈ (pathGraph (m+1)).edgeSet := by
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨i, rfl⟩
    exact Or.inl (by simp)
  · induction e using Sym2.ind with
    | _ x y =>
      intro h
      rcases h with h | h
      · have h : x.1 + 1 = y.1 := h
        exact ⟨⟨x.1, by omega⟩, Sym2.eq_iff.2 (Or.inl ⟨Fin.ext rfl, Fin.ext h⟩)⟩
      · have h : y.1 + 1 = x.1 := h
        exact ⟨⟨y.1, by omega⟩, Sym2.eq_iff.2 (Or.inr ⟨Fin.ext rfl, Fin.ext h⟩)⟩

lemma ptree (m : ℕ) : (pathGraph (m+1)).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨pc m, ?_⟩
  have : (pathGraph (m+1)).edgeSet = ↑(Finset.univ.map ⟨ed m, ed_inj m⟩) := by
    ext e; rw [Finset.mem_coe, ed_mem]
  rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  simp

lemma tele : ∀ (m : ℕ) (t : Fin (m+1) → ℝ),
    ∑ i : Fin m, (t i.succ - t i.castSucc) = t (Fin.last m) - t 0
  | 0, t => by simp
  | m + 1, t => by
      rw [Fin.sum_univ_castSucc]
      have := tele m (fun i => t i.castSucc)
      simp only [Fin.succ_castSucc, Fin.succ_last] at *
      rw [this]
      simp

lemma dd {d : ℕ} (p dir : EuclideanSpace ℝ (Fin d)) {a b : ℝ} (h : a ≤ b) :
    dist (p + a • dir) (p + b • dir) = (b - a) * ‖dir‖ := by
  rw [dist_add_left, dist_comm, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_of_nonneg (by linarith)]

end OMA_H_O

open OMA.S_e_emst_3d OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_e_emst_3d.main := by
  classical
  constructor
  · intro d n P T hT
    have hc := fun u v w => dich (T := T) u v (hT.1.connected.preconnected u w).some
      (Or.inl (SimpleGraph.Reachable.refl _))
    have hL : ∀ u v w, T.Adj u v → T.Adj u w → v ≠ w → dist (P u) (P v) ≤ dist (P w) (P v) := by
      intro u v w h1 h2 h3
      refine exch hT u v w v h1 ?_ (SimpleGraph.Reachable.refl _)
      apply SimpleGraph.Adj.reachable
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨h2, fun h => ?_⟩
      rcases Sym2.eq_iff.1 h with ⟨_, h⟩ | ⟨h, _⟩
      · exact h3 h.symm
      · exact h1.ne h
    have hA : ∀ u v w : Fin n, T.Adj u v → T.Adj u w → v ≠ w →
        2 * inner ℝ (P v - P u) (P w - P u) ≤ ‖P v - P u‖ * ‖P w - P u‖ := by
      intro u v w h1 h2 h3
      have a := hL u v w h1 h2 h3
      have b := hL u w v h2 h1 h3.symm
      rw [dist_comm (P u), dist_comm (P w), dist_eq_norm, dist_eq_norm] at a
      rw [dist_comm (P u), dist_eq_norm, dist_eq_norm] at b
      apply ang <;> simpa using by assumption
    refine ⟨exch hT, ?_, ?_, hA, ?_⟩
    · intro u v w h
      have p1 : 0 ≤ dist (P u) (P v) := dist_nonneg
      rcases hc u v w with g | g
      · have := exch hT u v w v h g (SimpleGraph.Reachable.refl _)
        rw [dist_comm (P w)] at this
        exact ⟨le_max_of_le_right this, by nlinarith [sq_nonneg (dist (P u) (P w))]⟩
      · have := exch hT u v u w h (SimpleGraph.Reachable.refl _) g
        exact ⟨le_max_of_le_left this, by nlinarith [sq_nonneg (dist (P v) (P w))]⟩
    · intro u v huv hw
      obtain ⟨p, hp⟩ := (hT.1.connected.preconnected u v).exists_isPath
      cases p with
      | nil => exact absurd rfl huv
      | @cons _ w _ h p =>
        by_cases e : w = v
        · exact e ▸ h
        exfalso
        have hs := (SimpleGraph.Walk.cons_isPath_iff h p).1 hp
        have hr : (T.deleteEdges {s(u, w)}).Reachable w v :=
          ⟨p.toDeleteEdge s(u, w) (fun hh => hs.2 (p.fst_mem_support_of_mem_edges hh))⟩
        have := exch hT u w u v h (SimpleGraph.Reachable.refl _) hr
        linarith [hw w h.ne' e]
    · intro hP u
      unfold vertexDeg
      let f : Fin n → EuclideanSpace ℝ (Fin d) := fun v => ‖P v - P u‖⁻¹ • (P v - P u)
      have nz : ∀ v, T.Adj u v → P v - P u ≠ 0 := fun v h => sub_ne_zero.2 (fun h' => h.ne' (hP h'))
      have hsep : ∀ v w, T.Adj u v → T.Adj u w → v ≠ w → 1 ≤ ‖f v - f w‖ := fun v w h1 h2 h3 =>
        sepn _ _ (nz v h1) (nz w h2) (hA u v w h1 h2 h3)
      have hinj : Set.InjOn f (Finset.univ.filter (fun v => T.Adj u v) : Finset (Fin n)) := by
        intro v hv w hw' hvw
        by_contra hne
        have := hsep v w (by simpa using hv) (by simpa using hw') hne
        rw [hvw, sub_self, norm_zero] at this
        linarith
      have hcard := Finset.card_image_of_injOn hinj
      have := pack ((Finset.univ.filter (fun v => T.Adj u v)).image f) (by
        intro c hc
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hc
        exact (norm_smul_inv_norm (𝕜 := ℝ) (nz v (by simpa using hv))).le) (by
        intro c hc e he hce
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hc
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 he
        exact hsep v w (by simpa using hv) (by simpa using hw) (fun h => hce (h ▸ rfl)))
      rw [hcard] at this
      convert this
  · intro d n hn p₀ dir t ht
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    intro P
    have hw : totalWeight P (pathGraph (m+1)) = (t (Fin.last m) - t 0) * ‖dir‖ := by
      rw [tw P _ _ (ed_mem m), Finset.sum_map, ← tele, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      exact dd p₀ dir (ht (Fin.castSucc_lt_succ).le)
    refine ⟨⟨ptree m, fun T' hT' => ?_⟩, hw⟩
    rw [hw, ← dd p₀ dir (ht (Fin.zero_le _))]
    exact lowb P hT'.connected 0 (Fin.last m)

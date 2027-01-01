import OMAStatements.S_oeis_a001187_c2
import Mathlib

/-!
Proof of Braun's conjecture (the Konvalinka–Pak theorem): `n!` times the volume of the Cayley polytope in
dimension `n` is the number of connected labeled graphs on `n + 1` vertices.

Plan.
* `g n t` is the volume of `P n t = {1 ≤ x_0 ≤ 2t, 1 ≤ x_{i+1} ≤ 2 x_i}`; Fubini gives
  `g (n+1) t = ∫_1^{2t} g n`, and `g n t = Σ_k f_k d_{n-k} (2t)^k` with `f_k = 2^C(k,2)/k!` and `d` the
  coefficients of `1/F`, `F = Σ f_k z^k`.  So `Σ_n g n 1 z^n = F(2z)/F(z)`.
* Splitting a graph on `n+1` vertices by the connected component of the vertex `0` gives
  `2^C(n+1,2) = Σ_k C(n,k) c(k+1) 2^C(n-k,2)`, i.e. `Γ · F = F(2z)` for `Γ = Σ c(k+1)/k! z^k`.
-/

namespace A001187c2

open MeasureTheory Finset
open scoped ENNReal

/-! Algebra -/

/-- `f k = 2^(k choose 2) / k!`. -/
noncomputable def f (k : ℕ) : ℝ := 2 ^ (k.choose 2) / (k.factorial : ℝ)

lemma f_zero : f 0 = 1 := by simp [f]

lemma choose_succ_two (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  have h := Nat.choose_succ_succ' k 1
  simp at h
  omega

lemma f_succ (k : ℕ) : f (k + 1) = f k * 2 ^ k / (k + 1) := by
  unfold f
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [choose_succ_two, pow_add, Nat.factorial_succ]
  push_cast
  field_simp

noncomputable def F : PowerSeries ℝ := PowerSeries.mk f

noncomputable def F2 : PowerSeries ℝ := PowerSeries.mk (fun k => f k * 2 ^ k)

/-- coefficients of `1 / F`. -/
noncomputable def d (m : ℕ) : ℝ := PowerSeries.coeff m F⁻¹

lemma F_const : PowerSeries.constantCoeff F ≠ 0 := by
  rw [F, PowerSeries.constantCoeff_mk, f_zero]
  exact one_ne_zero

lemma d_zero : d 0 = 1 := by
  unfold d
  rw [PowerSeries.coeff_inv]
  simp [F, PowerSeries.constantCoeff_mk, f_zero]

lemma d_rec (n : ℕ) : ∑ k ∈ range (n + 2), f k * d (n + 1 - k) = 0 := by
  have h := congrArg (PowerSeries.coeff (n + 1)) (PowerSeries.mul_inv_cancel F F_const)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i F * PowerSeries.coeff j F⁻¹)] at h
  have h2 : ∑ k ∈ range (n + 1).succ, f k * d (n + 1 - k) = 0 := by
    simpa [F, d, PowerSeries.coeff_mk] using h
  exact h2

/-- The explicit polynomial `g n t = Σ_k f k * d (n - k) * (2 t)^k`. -/
noncomputable def g (n : ℕ) (t : ℝ) : ℝ := ∑ k ∈ range (n + 1), f k * d (n - k) * (2 * t) ^ k

lemma g_zero (t : ℝ) : g 0 t = 1 := by simp [g, f_zero, d_zero]

lemma g_cont (n : ℕ) : Continuous (g n) := by
  unfold g
  fun_prop

lemma g_succ (n : ℕ) (t : ℝ) :
    g (n + 1) t = ∑ k ∈ range (n + 1), f (k + 1) * d (n - k) * ((2 * t) ^ (k + 1) - 1) := by
  have h := d_rec n
  rw [Finset.sum_range_succ'] at h
  unfold g
  rw [Finset.sum_range_succ']
  simp only [Nat.add_sub_add_right, f_zero, pow_zero, Nat.sub_zero, mul_one, one_mul] at h ⊢
  have h' : d (n + 1) = - ∑ k ∈ range (n + 1), f (k + 1) * d (n - k) := by linarith
  have e : ∀ k ∈ range (n + 1), f (k + 1) * d (n - k) * ((2 * t) ^ (k + 1) - 1) =
      f (k + 1) * d (n - k) * (2 * t) ^ (k + 1) - f (k + 1) * d (n - k) := fun k _ => by ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, h']
  ring

lemma integral_g (n : ℕ) (t : ℝ) : ∫ a in (1:ℝ)..(2 * t), g n a = g (n + 1) t := by
  rw [g_succ]
  unfold g
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have e : (fun a : ℝ => f k * d (n - k) * (2 * a) ^ k) =
        fun a => (f k * d (n - k) * 2 ^ k) * a ^ k := by
      funext a; ring
    rw [e, intervalIntegral.integral_const_mul, integral_pow, f_succ, one_pow]
    ring
  · intro k _
    exact (by fun_prop : Continuous fun a : ℝ => f k * d (n - k) * (2 * a) ^ k).intervalIntegrable _ _

lemma g_nonneg (n : ℕ) : ∀ t : ℝ, 1 / 2 ≤ t → 0 ≤ g n t := by
  induction n with
  | zero => intro t _; rw [g_zero]; exact zero_le_one
  | succ n ih =>
    intro t ht
    rw [← integral_g]
    apply intervalIntegral.integral_nonneg (by linarith)
    intro u hu
    exact ih u (by linarith [hu.1])

/-! The volume -/

/-- The Cayley polytope with first coordinate bounded by `2 t`. -/
def P (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 1 ≤ x i) ∧ (∀ i : Fin n, i.val = 0 → x i ≤ 2 * t) ∧
    ∀ i j : Fin n, j.val = i.val + 1 → x j ≤ 2 * x i}

lemma P_succ_eq (n : ℕ) (t : ℝ) :
    P (n + 1) t = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) ⁻¹'
      {p : ℝ × (Fin n → ℝ) | 1 ≤ p.1 ∧ p.1 ≤ 2 * t ∧ p.2 ∈ P n p.1} := by
  ext x
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1 0, h2 0 rfl, fun i => h1 i.succ, fun i hi => h3 0 i.succ (by simp [hi]),
      fun i j hij => h3 i.succ j.succ (by simp [hij])⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact h1
      · exact h3 i
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · intro _; exact h2
      · intro h; simp at h
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro h; simp at h
      · intro h
        exact h4 j (by simpa using h)
      · intro h; simp at h
      · intro h
        exact h5 i j (by simpa using h)

lemma isClosed_imp_aux {α : Type*} [TopologicalSpace α] (q : Prop) (s : α → Prop)
    (hs : IsClosed {a | s a}) : IsClosed {a | q → s a} := by
  by_cases hq : q
  · have h : {a | q → s a} = {a | s a} := by
      ext a
      exact ⟨fun h => h hq, fun h _ => h⟩
    rw [h]
    exact hs
  · have h : {a | q → s a} = Set.univ := by
      ext a
      exact ⟨fun _ => trivial, fun _ h => absurd h hq⟩
    rw [h]
    exact isClosed_univ

lemma measurable_S (n : ℕ) (t : ℝ) :
    MeasurableSet {p : ℝ × (Fin n → ℝ) | 1 ≤ p.1 ∧ p.1 ≤ 2 * t ∧ p.2 ∈ P n p.1} := by
  apply IsClosed.measurableSet
  have h : {p : ℝ × (Fin n → ℝ) | 1 ≤ p.1 ∧ p.1 ≤ 2 * t ∧ p.2 ∈ P n p.1} =
      {p : ℝ × (Fin n → ℝ) | 1 ≤ p.1 ∧ p.1 ≤ 2 * t ∧ (∀ i, 1 ≤ p.2 i) ∧
        (∀ i : Fin n, i.val = 0 → p.2 i ≤ 2 * p.1) ∧
        ∀ i j : Fin n, j.val = i.val + 1 → p.2 j ≤ 2 * p.2 i} := rfl
  rw [h]
  refine IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ ?_)))
  · exact isClosed_le continuous_const continuous_fst
  · exact isClosed_le continuous_fst continuous_const
  · have h2 : {p : ℝ × (Fin n → ℝ) | ∀ i, 1 ≤ p.2 i} = ⋂ i, {p : ℝ × (Fin n → ℝ) | 1 ≤ p.2 i} := by
      ext p; simp
    rw [h2]
    exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
  · have h2 : {p : ℝ × (Fin n → ℝ) | ∀ i : Fin n, i.val = 0 → p.2 i ≤ 2 * p.1} =
        ⋂ i : Fin n, {p : ℝ × (Fin n → ℝ) | i.val = 0 → p.2 i ≤ 2 * p.1} := by
      ext p; simp
    rw [h2]
    exact isClosed_iInter fun i => isClosed_imp_aux _ _ (isClosed_le (by fun_prop) (by fun_prop))
  · have h2 : {p : ℝ × (Fin n → ℝ) | ∀ i j : Fin n, j.val = i.val + 1 → p.2 j ≤ 2 * p.2 i} =
        ⋂ i : Fin n, ⋂ j : Fin n, {p : ℝ × (Fin n → ℝ) | j.val = i.val + 1 → p.2 j ≤ 2 * p.2 i} := by
      ext p; simp
    rw [h2]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_imp_aux _ _ (isClosed_le (by fun_prop) (by fun_prop))

lemma vol_P (n : ℕ) : ∀ t : ℝ, 1 / 2 ≤ t → volume (P n t) = ENNReal.ofReal (g n t) := by
  induction n with
  | zero =>
    intro t _
    have h : P 0 t = Set.univ := by ext x; simp [P]
    rw [h, g_zero, volume_pi, Measure.pi_univ]
    simp
  | succ n ih =>
    intro t ht
    rw [P_succ_eq,
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).measure_preimage_equiv,
      Measure.volume_eq_prod, Measure.prod_apply (measurable_S n t)]
    have h1 : ∀ a : ℝ, volume (Prod.mk a ⁻¹'
        {p : ℝ × (Fin n → ℝ) | 1 ≤ p.1 ∧ p.1 ≤ 2 * t ∧ p.2 ∈ P n p.1}) =
        (Set.Icc (1:ℝ) (2 * t)).indicator (fun a => ENNReal.ofReal (g n a)) a := by
      intro a
      by_cases ha : a ∈ Set.Icc (1:ℝ) (2 * t)
      · rw [Set.indicator_of_mem ha, ← ih a (by linarith [ha.1])]
        congr 1
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        exact ⟨fun h => h.2.2, fun h => ⟨ha.1, ha.2, h⟩⟩
      · rw [Set.indicator_of_notMem ha]
        have : Prod.mk a ⁻¹' {p : ℝ × (Fin n → ℝ) | 1 ≤ p.1 ∧ p.1 ≤ 2 * t ∧ p.2 ∈ P n p.1} = ∅ := by
          ext y
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          exact ha ⟨h.1, h.2.1⟩
        rw [this, measure_empty]
    simp_rw [h1]
    rw [lintegral_indicator measurableSet_Icc, ← integral_g,
      intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal]
    · exact (g_cont n).integrableOn_Icc
    · exact (ae_restrict_iff' measurableSet_Icc).2
        (Filter.Eventually.of_forall fun a ha => g_nonneg n a (by linarith [ha.1]))

theorem vol_cayley (n : ℕ) :
    volume (OMA.S_oeis_a001187_c2.cayleyPolytope n) = ENNReal.ofReal (g n 1) := by
  have h : OMA.S_oeis_a001187_c2.cayleyPolytope n = P n 1 := by
    ext x; simp [OMA.S_oeis_a001187_c2.cayleyPolytope, P]
  rw [h]
  exact vol_P n 1 (by norm_num)

/-! Graphs -/

/-- number of connected labeled graphs on `k` vertices -/
noncomputable def c (k : ℕ) : ℕ := Nat.card {G : SimpleGraph (Fin k) // G.Connected}

lemma card_simpleGraph (W : Type*) [Finite W] :
    Nat.card (SimpleGraph W) = 2 ^ ((Nat.card W).choose 2) := by
  classical
  have := Fintype.ofFinite W
  let e : SimpleGraph W ≃ Set {e : Sym2 W // ¬ e.IsDiag} :=
    { toFun := fun G => {e | e.val ∈ G.edgeSet}
      invFun := fun s => SimpleGraph.fromEdgeSet (Subtype.val '' s)
      left_inv := by
        intro G
        ext u v
        rw [SimpleGraph.fromEdgeSet_adj]
        constructor
        · rintro ⟨⟨⟨e, he⟩, h1, h2⟩, _⟩
          simp only [Set.mem_ofPred_eq] at h1 h2
          subst h2
          exact h1
        · intro h
          exact ⟨⟨⟨s(u, v), by simpa using h.ne⟩, h, rfl⟩, h.ne⟩
      right_inv := by
        intro s
        ext ⟨e, he⟩
        simp [SimpleGraph.edgeSet_fromEdgeSet, he] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_set, Sym2.card_subtype_not_diag,
    Nat.card_eq_fintype_card]

lemma card_connected (W : Type*) [Finite W] (k : ℕ) (h : Nat.card W = k) :
    Nat.card {H : SimpleGraph W // H.Connected} = c k := by
  have e : W ≃ Fin k := Finite.equivFinOfCardEq h
  unfold c
  refine Nat.card_congr ((Equiv.simpleGraph e).subtypeEquiv fun H => ?_)
  exact (SimpleGraph.Iso.comap e.symm H).connected_iff.symm

/-- glue a graph on `S` and a graph on the complement of `S`. -/
def glue {V : Type*} (S : Set V) (H1 : SimpleGraph S) (H2 : SimpleGraph (Sᶜ : Set V)) :
    SimpleGraph V where
  Adj u v := (∃ (hu : u ∈ S) (hv : v ∈ S), H1.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
    (∃ (hu : u ∈ Sᶜ) (hv : v ∈ Sᶜ), H2.Adj ⟨u, hu⟩ ⟨v, hv⟩)
  symm := ⟨fun u v h => by
    rcases h with ⟨hu, hv, h⟩ | ⟨hu, hv, h⟩
    · exact Or.inl ⟨hv, hu, h.symm⟩
    · exact Or.inr ⟨hv, hu, h.symm⟩⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨hu, hv, h⟩ | ⟨hu, hv, h⟩
    · exact H1.irrefl h
    · exact H2.irrefl h⟩

lemma glue_adj {V : Type*} (S : Set V) (H1 : SimpleGraph S) (H2 : SimpleGraph (Sᶜ : Set V))
    (u v : V) : (glue S H1 H2).Adj u v ↔
      ((∃ (hu : u ∈ S) (hv : v ∈ S), H1.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
        (∃ (hu : u ∈ Sᶜ) (hv : v ∈ Sᶜ), H2.Adj ⟨u, hu⟩ ⟨v, hv⟩)) := Iff.rfl

lemma induce_connected_of_supp {V : Type*} (G : SimpleGraph V) (r : V) (S : Set V)
    (h : (G.connectedComponentMk r).supp = S) : (G.induce S).Connected := by
  subst h
  exact (G.connectedComponentMk r).connected_toSimpleGraph

lemma supp_glue {V : Type*} (r : V) (S : Set V) (hr : r ∈ S) (H1 : SimpleGraph S)
    (h1 : H1.Connected) (H2 : SimpleGraph (Sᶜ : Set V)) :
    ((glue S H1 H2).connectedComponentMk r).supp = S := by
  ext v
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  constructor
  · rintro ⟨p⟩
    have key : ∀ (u w : V) (p : (glue S H1 H2).Walk u w), w ∈ S → u ∈ S := by
      intro u w p
      induction p with
      | nil => exact id
      | cons hadj p ih =>
        intro hw
        have h3 := ih hw
        rcases (glue_adj S H1 H2 _ _).1 hadj with ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩
        · exact hu
        · exact absurd h3 hv
    exact key v r p hr
  · intro hv
    have h := h1.preconnected ⟨v, hv⟩ ⟨r, hr⟩
    let φ : H1 →g glue S H1 H2 := ⟨Subtype.val, fun {a b} hab => Or.inl ⟨a.2, b.2, hab⟩⟩
    exact h.map φ

lemma glue_induce {V : Type*} (G : SimpleGraph V) (r : V) (S : Set V)
    (h : (G.connectedComponentMk r).supp = S) : glue S (G.induce S) (G.induce Sᶜ) = G := by
  ext u v
  rw [glue_adj]
  constructor
  · rintro (⟨hu, hv, h⟩ | ⟨hu, hv, h⟩)
    · exact h
    · exact h
  · intro hadj
    by_cases hu : u ∈ S
    · refine Or.inl ⟨hu, ?_, hadj⟩
      subst h
      exact SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp _ hu hadj
    · refine Or.inr ⟨hu, ?_, hadj⟩
      intro hv
      apply hu
      subst h
      exact SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp _ hv hadj.symm

lemma induce_glue_left {V : Type*} (S : Set V) (H1 : SimpleGraph S) (H2 : SimpleGraph (Sᶜ : Set V)) :
    (glue S H1 H2).induce S = H1 := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  rw [SimpleGraph.induce_adj, glue_adj]
  constructor
  · rintro (⟨_, _, h⟩ | ⟨hu', _, _⟩)
    · exact h
    · exact absurd hu hu'
  · intro h
    exact Or.inl ⟨hu, hv, h⟩

lemma induce_glue_right {V : Type*} (S : Set V) (H1 : SimpleGraph S) (H2 : SimpleGraph (Sᶜ : Set V)) :
    (glue S H1 H2).induce Sᶜ = H2 := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  rw [SimpleGraph.induce_adj, glue_adj]
  constructor
  · rintro (⟨hu', _, _⟩ | ⟨_, _, h⟩)
    · exact absurd hu' hu
    · exact h
  · intro h
    exact Or.inr ⟨hu, hv, h⟩

/-- graphs whose component of `r` is `S` are pairs (connected graph on `S`, graph on `Sᶜ`). -/
noncomputable def fiberEquiv {V : Type*} (r : V) (S : Set V) (hr : r ∈ S) :
    {G : SimpleGraph V // (G.connectedComponentMk r).supp = S} ≃
      {H : SimpleGraph S // H.Connected} × SimpleGraph (Sᶜ : Set V) where
  toFun G := (⟨G.1.induce S, induce_connected_of_supp G.1 r S G.2⟩, G.1.induce Sᶜ)
  invFun H := ⟨glue S H.1.1 H.2, supp_glue r S hr H.1.1 H.1.2 H.2⟩
  left_inv G := Subtype.ext (glue_induce G.1 r S G.2)
  right_inv H := Prod.ext (Subtype.ext (induce_glue_left S H.1.1 H.2)) (induce_glue_right S H.1.1 H.2)

/-- the component of `r` without `r`, as a finset -/
noncomputable def kappa {V : Type*} [Fintype V] (r : V) (G : SimpleGraph V) : Finset V := by
  classical exact (Finset.univ.filter (fun v => G.Reachable v r)).erase r

lemma mem_kappa {V : Type*} [Fintype V] (r : V) (G : SimpleGraph V) (v : V) :
    v ∈ kappa r G ↔ v ≠ r ∧ G.Reachable v r := by
  classical
  simp [kappa]

lemma kappa_iff {V : Type*} [Fintype V] [DecidableEq V] (r : V) (T : Finset V) (hrT : r ∉ T)
    (G : SimpleGraph V) :
    kappa r G = T ↔ (G.connectedComponentMk r).supp = (↑(insert r T) : Set V) := by
  have hreach : ∀ v, v ∈ (G.connectedComponentMk r).supp ↔ G.Reachable v r := fun v => by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  constructor
  · intro h
    ext v
    rw [hreach, ← h]
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, mem_kappa]
    by_cases hv : v = r
    · subst hv
      simp
    · simp [hv]
  · intro h
    ext v
    have h2 := hreach v
    rw [h] at h2
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at h2
    rw [mem_kappa, ← h2]
    constructor
    · rintro ⟨h3, h4 | h4⟩
      · exact absurd h4 h3
      · exact h4
    · intro hv
      exact ⟨fun h5 => hrT (h5 ▸ hv), Or.inr hv⟩

theorem graph_rec (n : ℕ) : 2 ^ ((n + 1).choose 2) =
    ∑ k ∈ range (n + 1), n.choose k * (c (k + 1) * 2 ^ ((n - k).choose 2)) := by
  classical
  obtain ⟨r, -⟩ : ∃ r : Fin (n + 1), r = 0 := ⟨0, rfl⟩
  have h1 : Fintype.card (SimpleGraph (Fin (n + 1))) = 2 ^ ((n + 1).choose 2) := by
    rw [← Nat.card_eq_fintype_card, card_simpleGraph, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h2 := Finset.card_eq_sum_card_fiberwise (f := kappa r)
    (s := (Finset.univ : Finset (SimpleGraph (Fin (n + 1)))))
    (t := (Finset.univ.erase r).powerset)
    (fun G _ => Finset.mem_powerset.2 (fun v hv => by
      rw [mem_kappa] at hv
      exact Finset.mem_erase.2 ⟨hv.1, Finset.mem_univ _⟩))
  rw [Finset.card_univ, h1] at h2
  rw [h2]
  have h3 : ∀ T ∈ (Finset.univ.erase r).powerset,
      (Finset.univ.filter (fun G : SimpleGraph (Fin (n + 1)) => kappa r G = T)).card =
        c (T.card + 1) * 2 ^ ((n - T.card).choose 2) := by
    intro T hT
    have hrT : r ∉ T := fun h => by
      have h4 := Finset.mem_powerset.1 hT h
      simp at h4
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      Nat.card_congr (Equiv.subtypeEquivRight (kappa_iff r T hrT)),
      Nat.card_congr (fiberEquiv r (↑(insert r T)) (by simp)), Nat.card_prod]
    congr 1
    · apply card_connected
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_insert_of_notMem hrT]
    · rw [card_simpleGraph, Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_coe_finset,
        Finset.card_insert_of_notMem hrT, Nat.card_eq_fintype_card, Fintype.card_fin]
      congr 2
      omega
  rw [Finset.sum_congr rfl h3]
  have h5 := Finset.sum_powerset_apply_card (fun m => c (m + 1) * 2 ^ ((n - m).choose 2))
    (x := Finset.univ.erase r)
  rw [h5, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel]
  simp only [smul_eq_mul]

/-! Putting the pieces together -/

lemma gamma_eq (n : ℕ) : (c (n + 1) : ℝ) / n.factorial = g n 1 := by
  have hΓ : PowerSeries.mk (fun k => (c (k + 1) : ℝ) / k.factorial) * F = F2 := by
    ext m
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (PowerSeries.mk (fun k => (c (k + 1) : ℝ) / k.factorial)) *
        PowerSeries.coeff j F)]
    simp only [F, F2, PowerSeries.coeff_mk]
    have h := congrArg (Nat.cast : ℕ → ℝ) (graph_rec m)
    push_cast at h
    have hm : f m * 2 ^ m = 2 ^ ((m + 1).choose 2) / (m.factorial : ℝ) := by
      unfold f
      rw [choose_succ_two, pow_add]
      ring
    rw [hm, h, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m := by
      have := Finset.mem_range.1 hk
      omega
    have e1 : (m.factorial : ℝ) ≠ 0 := by positivity
    have e2 : (k.factorial : ℝ) ≠ 0 := by positivity
    have e3 : ((m - k).factorial : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_choose ℝ hk']
    unfold f
    field_simp
  have hΓ2 : PowerSeries.mk (fun k => (c (k + 1) : ℝ) / k.factorial) = F2 * F⁻¹ := by
    rw [← hΓ, mul_assoc, PowerSeries.mul_inv_cancel F F_const, mul_one]
  have h := congrArg (PowerSeries.coeff n) hΓ2
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i F2 * PowerSeries.coeff j F⁻¹)] at h
  rw [h]
  unfold g
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [F2, PowerSeries.coeff_mk, d, mul_one]
  ring

end A001187c2

theorem OMA.solution : type_of% @OMA.S_oeis_a001187_c2.main := by
  intro j hj
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  show ((n.factorial : ENNReal)) * MeasureTheory.volume (OMA.S_oeis_a001187_c2.cayleyPolytope n) =
    (Nat.card {G : SimpleGraph (Fin (n + 1)) // G.Connected} : ENNReal)
  rw [A001187c2.vol_cayley, ← A001187c2.gamma_eq n,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ENNReal.mul_div_cancel (by positivity) (ENNReal.natCast_ne_top _)]
  rfl

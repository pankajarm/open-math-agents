import OMAStatements.S_mo_327780
import Mathlib

namespace OMA.P327780
open OMA.S_mo_327780 Filter Topology

noncomputable def G {n : ℕ} (p ε : ℝ) (π : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (cost p i j * π i j + ε * (π i j * (Real.log (π i j) - 1)))

lemma Wreg_eq {n : ℕ} (p ε : ℝ) (P Q : Fin n → ℝ) :
    Wreg p ε P Q = sInf (G p ε '' couplings P Q) := rfl

lemma W_eq {n : ℕ} (p : ℝ) (P Q : Fin n → ℝ) : W p P Q = Wreg p 0 P Q := by
  unfold W Wreg; simp

lemma feasible_eq {n : ℕ} (p c : ℝ) (Q : Fin n → ℝ) :
    feasible p c Q = feasibleReg p 0 c Q := by
  ext P; simp only [feasible, feasibleReg, Set.mem_ofPred_eq, W_eq]

lemma simplex_eq (n : ℕ) : simplex n = stdSimplex ℝ (Fin n) := rfl

lemma simplex_compact (n : ℕ) : IsCompact (simplex n) := by
  rw [simplex_eq]; exact isCompact_stdSimplex _ _

lemma simplex_convex (n : ℕ) : Convex ℝ (simplex n) := by
  rw [simplex_eq]; exact convex_stdSimplex _ _

lemma le_one_of_simplex {n : ℕ} {Q : Fin n → ℝ} (hQ : Q ∈ simplex n) (j : Fin n) : Q j ≤ 1 := by
  rw [← hQ.2]; exact Finset.single_le_sum (fun i _ => hQ.1 i) (Finset.mem_univ j)

lemma coupling_le {n : ℕ} {P Q : Fin n → ℝ} (hQ : Q ∈ simplex n) {π : Fin n → Fin n → ℝ}
    (hπ : π ∈ couplings P Q) (i j : Fin n) : π i j ≤ 1 := by
  have : π i j ≤ ∑ k, π k j :=
    Finset.single_le_sum (f := fun k => π k j) (fun k _ => hπ.1 k j) (Finset.mem_univ i)
  rw [hπ.2.2 j] at this
  exact this.trans (le_one_of_simplex hQ j)

lemma h_cont : Continuous fun x : ℝ => x * (Real.log x - 1) := by
  have : (fun x : ℝ => x * (Real.log x - 1)) = fun x => x * Real.log x - x := by
    funext x; ring
  rw [this]; exact Real.continuous_mul_log.sub continuous_id

lemma coord_cont {n : ℕ} (i j : Fin n) : Continuous fun π : Fin n → Fin n → ℝ => π i j :=
  (continuous_apply j).comp (continuous_apply i)

lemma G_cont {n : ℕ} (p ε : ℝ) : Continuous (G (n := n) p ε) := by
  unfold G
  apply continuous_finsetSum; intro i _
  apply continuous_finsetSum; intro j _
  exact (continuous_const.mul (coord_cont i j)).add
    (continuous_const.mul (h_cont.comp (coord_cont i j)))

lemma box_compact (n : ℕ) : IsCompact (Set.pi Set.univ fun _ : Fin n =>
    Set.pi Set.univ fun _ : Fin n => Set.Icc (0:ℝ) 1) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

lemma couplings_closed {n : ℕ} (P Q : Fin n → ℝ) : IsClosed (couplings P Q) := by
  unfold couplings
  rw [Set.ofPred_and, Set.ofPred_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const (coord_cont i j)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_eq (continuous_finsetSum _ fun j _ => coord_cont i j) continuous_const
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j =>
      isClosed_eq (continuous_finsetSum _ fun i _ => coord_cont i j) continuous_const

lemma couplings_compact {n : ℕ} (P : Fin n → ℝ) {Q : Fin n → ℝ} (hQ : Q ∈ simplex n) :
    IsCompact (couplings P Q) := by
  apply (box_compact n).of_isClosed_subset (couplings_closed P Q)
  intro π hπ
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]
  exact fun i j => ⟨hπ.1 i j, coupling_le hQ hπ i j⟩

lemma couplings_nonempty {n : ℕ} {P Q : Fin n → ℝ} (hP : P ∈ simplex n) (hQ : Q ∈ simplex n) :
    (couplings P Q).Nonempty := by
  refine ⟨fun i j => P i * Q j, fun i j => mul_nonneg (hP.1 i) (hQ.1 j), fun i => ?_, fun j => ?_⟩
  · simp only
    rw [← Finset.mul_sum, hQ.2, mul_one]
  · simp only
    rw [← Finset.sum_mul, hP.2, one_mul]

lemma attain {n : ℕ} (p ε : ℝ) {P Q : Fin n → ℝ} (hP : P ∈ simplex n) (hQ : Q ∈ simplex n) :
    ∃ π ∈ couplings P Q, Wreg p ε P Q = G p ε π ∧ ∀ π' ∈ couplings P Q, G p ε π ≤ G p ε π' := by
  obtain ⟨π, hπ, hmin⟩ := (couplings_compact P hQ).exists_isMinOn (couplings_nonempty hP hQ)
    (G_cont p ε).continuousOn
  refine ⟨π, hπ, ?_, fun π' h' => hmin h'⟩
  rw [Wreg_eq]
  apply IsLeast.csInf_eq
  refine ⟨Set.mem_image_of_mem _ hπ, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hmin hx

lemma Wreg_le {n : ℕ} (p ε : ℝ) {P Q : Fin n → ℝ} (hP : P ∈ simplex n) (hQ : Q ∈ simplex n)
    {π : Fin n → Fin n → ℝ} (hπ : π ∈ couplings P Q) : Wreg p ε P Q ≤ G p ε π := by
  obtain ⟨π0, -, h0, hmin⟩ := attain p ε hP hQ
  rw [h0]; exact hmin π hπ

lemma G_split {n : ℕ} (p ε : ℝ) (π : Fin n → Fin n → ℝ) :
    G p ε π = G p 0 π + ε * ∑ i, ∑ j, (π i j * (Real.log (π i j) - 1)) := by
  simp only [G, zero_mul, add_zero, Finset.sum_add_distrib, Finset.mul_sum]

lemma h_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x * (Real.log x - 1) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos h0 (by linarith [Real.log_nonpos h0 h1])

lemma h_ge {x : ℝ} (h0 : 0 ≤ x) : -1 ≤ x * (Real.log x - 1) := by
  rcases h0.eq_or_lt with h | h
  · subst h; simp
  · have := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
    rw [Real.log_inv] at this
    have h2 : x * (-Real.log x) ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left this h.le
    rw [mul_sub, mul_inv_cancel₀ h.ne', mul_neg, mul_one] at h2
    have e : x * (Real.log x - 1) = x * Real.log x - x := by ring
    rw [e]; linarith

lemma sum_h_le {n : ℕ} {π : Fin n → Fin n → ℝ} (h0 : ∀ i j, 0 ≤ π i j) (h1 : ∀ i j, π i j ≤ 1) :
    ∑ i, ∑ j, (π i j * (Real.log (π i j) - 1)) ≤ 0 :=
  Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => h_le (h0 i j) (h1 i j)

lemma sum_h_ge {n : ℕ} {π : Fin n → Fin n → ℝ} (h0 : ∀ i j, 0 ≤ π i j) :
    -((n:ℝ) * n) ≤ ∑ i, ∑ j, (π i j * (Real.log (π i j) - 1)) := by
  have : ∑ _i : Fin n, ∑ _j : Fin n, (-1:ℝ) = -((n:ℝ) * n) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [← this]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h_ge (h0 i j)

lemma compare {n : ℕ} (p : ℝ) {ε : ℝ} (hε : 0 ≤ ε) {P Q : Fin n → ℝ} (hP : P ∈ simplex n)
    (hQ : Q ∈ simplex n) :
    Wreg p ε P Q ≤ W p P Q ∧ W p P Q ≤ Wreg p ε P Q + ε * (n * n) := by
  rw [W_eq]
  obtain ⟨π0, h0c, h0, -⟩ := attain p 0 hP hQ
  obtain ⟨π1, h1c, h1, -⟩ := attain p ε hP hQ
  constructor
  · rw [h0]
    refine (Wreg_le p ε hP hQ h0c).trans ?_
    rw [G_split]
    have := sum_h_le h0c.1 (coupling_le hQ h0c)
    nlinarith
  · rw [h1]
    refine (Wreg_le p 0 hP hQ h1c).trans ?_
    rw [G_split p ε π1]
    have := sum_h_ge (n := n) h1c.1
    nlinarith

lemma cost_diag {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (i : Fin n) : cost p i i = 0 := by
  simp only [cost, sub_self, abs_zero]; exact Real.zero_rpow (by linarith)

lemma shift {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {P Q : Fin n → ℝ} (hP : P ∈ simplex n)
    (hQ : Q ∈ simplex n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    W p ((1 - t) • P + t • Q) Q ≤ (1 - t) * W p P Q := by
  have hP' : (1 - t) • P + t • Q ∈ simplex n :=
    simplex_convex n hP hQ (by linarith) ht0 (by ring)
  rw [W_eq, W_eq]
  obtain ⟨π, hπ, h0, -⟩ := attain p 0 hP hQ
  set π' : Fin n → Fin n → ℝ := fun i j => (1 - t) * π i j + t * (if i = j then Q i else 0)
    with hπ'
  have hc : π' ∈ couplings ((1 - t) • P + t • Q) Q := by
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · have := hπ.1 i j
      have := hQ.1 i
      simp only [hπ']
      split_ifs <;> nlinarith
    · simp only [hπ', Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, hπ.2.1 i, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · simp only [hπ', Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, hπ.2.2 j]
      ring
  refine (Wreg_le p 0 hP' hQ hc).trans (le_of_eq ?_)
  rw [h0]
  simp only [G, zero_mul, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  simp only [hπ', mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, cost_diag hp, zero_mul, add_zero]
  apply Finset.sum_congr rfl; intro j _
  ring

lemma FR_compact {n : ℕ} (p : ℝ) {ε : ℝ} (c : ℝ) {Q : Fin n → ℝ} (hQ : Q ∈ simplex n) :
    IsCompact (feasibleReg p ε c Q) := by
  set K := {π : Fin n → Fin n → ℝ | (∀ i j, 0 ≤ π i j) ∧ (∀ j, ∑ i, π i j = Q j) ∧
    G p ε π ≤ c} with hK
  have hKc : IsCompact K := by
    apply (box_compact n).of_isClosed_subset
    · rw [hK, Set.ofPred_and, Set.ofPred_and]
      refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_iInter fun j =>
          isClosed_le continuous_const (coord_cont i j)
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun j =>
          isClosed_eq (continuous_finsetSum _ fun i _ => coord_cont i j) continuous_const
      · exact isClosed_le (G_cont p ε) continuous_const
    · intro π hπ
      simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]
      intro i j
      exact ⟨hπ.1 i j, coupling_le hQ (P := fun i => ∑ j, π i j)
        ⟨hπ.1, fun i => rfl, hπ.2.1⟩ i j⟩
  have hR : Continuous fun π : Fin n → Fin n → ℝ => fun i => ∑ j, π i j :=
    continuous_pi fun i => continuous_finsetSum _ fun j _ => coord_cont i j
  have heq : feasibleReg p ε c Q = (fun π : Fin n → Fin n → ℝ => fun i => ∑ j, π i j) '' K := by
    ext P
    constructor
    · rintro ⟨hP, hW⟩
      obtain ⟨π, hπ, h1, -⟩ := attain p ε hP hQ
      refine ⟨π, ⟨hπ.1, hπ.2.2, ?_⟩, ?_⟩
      · rw [← h1]; exact hW
      · funext i; exact hπ.2.1 i
    · rintro ⟨π, hπ, rfl⟩
      have hS : (fun i => ∑ j, π i j) ∈ simplex n := by
        refine ⟨fun i => Finset.sum_nonneg fun j _ => hπ.1 i j, ?_⟩
        rw [Finset.sum_comm]; simp only [hπ.2.1]; exact hQ.2
      exact ⟨hS, (Wreg_le p ε hS hQ ⟨hπ.1, fun i => rfl, hπ.2.1⟩).trans hπ.2.2⟩
  rw [heq]; exact hKc.image hR

lemma small {N c A : ℝ} (hN : 0 ≤ N) (hc : 0 < c) (hA : 0 ≤ A) :
    ∀ δ > 0, ∃ η > 0, ∀ x : ℝ, 0 < x → x < η → x * N / c * A < δ := by
  intro δ hδ
  refine ⟨δ * c / (N * A + 1), by positivity, fun x hx hxη => ?_⟩
  have hNA : 0 ≤ N * A := mul_nonneg hN hA
  rw [lt_div_iff₀ (by positivity)] at hxη
  rw [div_mul_eq_mul_div, div_lt_iff₀ hc]
  nlinarith

end OMA.P327780

open OMA.P327780 OMA.S_mo_327780 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_327780.main := by
  intro n hn p hp c hc Q hQ f hf hfc
  have hS := simplex_compact n
  set F := feasible p c Q with hF
  set N : ℝ := (n:ℝ) * n with hN
  have hN0 : 0 ≤ N := by positivity
  have hFc : IsCompact F := by rw [hF, feasible_eq]; exact FR_compact p c hQ
  have hFS : F ⊆ simplex n := fun P h => h.1
  have hWQ : W p Q Q ≤ 0 := by
    rw [W_eq]
    have hd : (fun i j => if i = j then Q i else 0) ∈ couplings Q Q := by
      refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
      · dsimp only
        split_ifs
        · exact hQ.1 i
        · exact le_rfl
      · simp
      · simp
    refine (Wreg_le p 0 hQ hQ hd).trans (le_of_eq ?_)
    simp [G, mul_ite, cost_diag hp]
  have hQF : Q ∈ F := ⟨hQ, hWQ.trans hc.le⟩
  have hQFR : ∀ ε, 0 < ε → Q ∈ feasibleReg p ε c Q := fun ε hε =>
    ⟨hQ, ((compare p hε.le hQ hQ).1.trans hWQ).trans hc.le⟩
  have hFsub : ∀ ε, 0 < ε → F ⊆ feasibleReg p ε c Q := fun ε hε P hP =>
    ⟨hP.1, (compare p hε.le hP.1 hQ).1.trans hP.2⟩
  have hFRW : ∀ ε, 0 < ε → ∀ P ∈ feasibleReg p ε c Q, W p P Q ≤ c + ε * N := by
    intro ε hε P hP
    have := (compare p hε.le hP.1 hQ).2
    linarith [hP.2]
  obtain ⟨Pm, hPmS, hPm⟩ := hS.exists_isMinOn ⟨Q, hQ⟩ hfc
  set K := f Q - f Pm with hKdef
  have hK : 0 ≤ K := sub_nonneg.mpr (hPm hQ)
  obtain ⟨P0, hP0F, hP0⟩ := hFc.exists_isMinOn ⟨Q, hQF⟩ (hfc.mono hFS)
  have hv0 : sInf (f '' F) = f P0 :=
    IsLeast.csInf_eq ⟨Set.mem_image_of_mem _ hP0F, by rintro _ ⟨x, hx, rfl⟩; exact hP0 hx⟩
  have hshift : ∀ ε, 0 < ε → ∀ P ∈ feasibleReg p ε c Q, ∃ P' ∈ F,
      dist P P' ≤ ε * N / c * 2 ∧ f P' ≤ f P + ε * N / c * K := by
    intro ε hε P hP
    set t := ε * N / (c + ε * N) with ht
    have hcN : 0 < c + ε * N := by positivity
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hcN]; linarith
    have htle : t ≤ ε * N / c := div_le_div_of_nonneg_left (by positivity) hc (le_add_of_nonneg_right (by positivity))
    have h1t : (1 - t) * (c + ε * N) = c := by
      rw [ht]; field_simp; ring
    refine ⟨(1 - t) • P + t • Q, ⟨simplex_convex n hP.1 hQ (by linarith) ht0 (by ring), ?_⟩, ?_, ?_⟩
    · calc W p ((1 - t) • P + t • Q) Q ≤ (1 - t) * W p P Q := shift hp hP.1 hQ ht0 ht1
        _ ≤ (1 - t) * (c + ε * N) :=
          mul_le_mul_of_nonneg_left (hFRW ε hε P hP) (by linarith)
        _ = c := h1t
    · have e1 : dist P ((1 - t) • P + t • Q) = t * dist P Q := by
        rw [dist_eq_norm, dist_eq_norm]
        have : P - ((1 - t) • P + t • Q) = t • (P - Q) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [this, norm_smul, Real.norm_of_nonneg ht0]
      have hPQ : dist P Q ≤ 2 := by
        rw [dist_pi_le_iff (by norm_num)]
        intro i
        rw [Real.dist_eq, abs_le]
        have := le_one_of_simplex hP.1 i
        have := le_one_of_simplex hQ i
        have := hP.1.1 i
        have := hQ.1 i
        constructor <;> linarith
      rw [e1]
      exact mul_le_mul htle hPQ dist_nonneg (by positivity)
    · have hconv := hf.2 hP.1 hQ (show 0 ≤ 1 - t by linarith) ht0 (by ring)
      simp only [smul_eq_mul] at hconv
      have hfP : f Pm ≤ f P := hPm hP.1
      nlinarith [mul_le_mul_of_nonneg_left hfP ht0, mul_le_mul_of_nonneg_right htle hK]
  have ha : ∀ ε : ℝ, 0 < ε → ∃ P ∈ feasibleReg p ε c Q, IsMinOn f (feasibleReg p ε c Q) P :=
    fun ε hε => (FR_compact p c hQ).exists_isMinOn ⟨Q, hQFR ε hε⟩ (hfc.mono fun P h => h.1)
  have hkey : ∀ ε, 0 < ε → ∀ P ∈ feasibleReg p ε c Q, IsMinOn f (feasibleReg p ε c Q) P →
      f P ≤ f P0 ∧ f P0 ≤ f P + ε * N / c * K ∧
      ∃ P' ∈ F, dist P P' ≤ ε * N / c * 2 ∧ f P' ≤ f P0 + ε * N / c * K := by
    intro ε hε P hP hmin
    have h1 : f P ≤ f P0 := hmin (hFsub ε hε hP0F)
    obtain ⟨P', hP'F, hd, hfP'⟩ := hshift ε hε P hP
    have h2 : f P0 ≤ f P' := hP0 hP'F
    exact ⟨h1, by linarith, P', hP'F, hd, by linarith⟩
  set M := {P | P ∈ F ∧ IsMinOn f F P} with hM
  have happrox : ∀ δ > 0, ∃ η > 0, ∀ P ∈ F, f P ≤ f P0 + η → Metric.infDist P M < δ := by
    intro δ hδ
    set C := F ∩ {P | δ ≤ Metric.infDist P M} with hC
    have hCc : IsCompact C :=
      hFc.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt M))
    rcases C.eq_empty_or_nonempty with hCe | hCne
    · refine ⟨1, one_pos, fun P hP _ => ?_⟩
      by_contra hcon
      have : P ∈ C := ⟨hP, not_lt.mp hcon⟩
      rw [hCe] at this; exact this
    · obtain ⟨P1, hP1C, hP1⟩ := hCc.exists_isMinOn hCne (hfc.mono (fun P h => hFS h.1))
      have hgt : f P0 < f P1 := by
        by_contra hle0
        have hle := not_lt.mp hle0
        have hP1M : P1 ∈ M := ⟨hP1C.1, fun x hx => le_trans hle (hP0 hx)⟩
        have h3 : δ ≤ Metric.infDist P1 M := hP1C.2
        rw [Metric.infDist_zero_of_mem hP1M] at h3
        linarith
      refine ⟨(f P1 - f P0) / 2, by linarith, fun P hP hfP => ?_⟩
      by_contra hcon
      have hPC : P ∈ C := ⟨hP, not_lt.mp hcon⟩
      have : f P1 ≤ f P := hP1 hPC
      linarith
  have hb : Tendsto (fun ε => sInf (f '' feasibleReg p ε c Q)) (𝓝[>] 0) (𝓝 (sInf (f '' F))) := by
    rw [hv0, Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    obtain ⟨η, hη, hsm⟩ := small hN0 hc hK δ hδ
    refine ⟨η, hη, fun {x} hx hxη => ?_⟩
    have hx0 : 0 < x := hx
    rw [Real.dist_eq, sub_zero, abs_of_pos hx0] at hxη
    obtain ⟨Px, hPx, hmin⟩ := ha x hx0
    have hinf : sInf (f '' feasibleReg p x c Q) = f Px :=
      IsLeast.csInf_eq ⟨Set.mem_image_of_mem _ hPx, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
    obtain ⟨k1, k2, -⟩ := hkey x hx0 Px hPx hmin
    have := hsm x hx0 hxη
    rw [hinf, Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine ⟨ha, hb, fun Pε hPε => ?_⟩
  have hc' : Tendsto (fun ε => Metric.infDist (Pε ε) M) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    obtain ⟨η1, hη1, happ⟩ := happrox (δ / 2) (by linarith)
    obtain ⟨η2, hη2, hsm2⟩ := small hN0 hc hK η1 hη1
    obtain ⟨η3, hη3, hsm3⟩ := small hN0 hc (show (0:ℝ) ≤ 2 by norm_num) (δ / 2) (by linarith)
    refine ⟨min η2 η3, lt_min hη2 hη3, fun {x} hx hxη => ?_⟩
    have hx0 : 0 < x := hx
    rw [Real.dist_eq, sub_zero, abs_of_pos hx0] at hxη
    obtain ⟨hPx, hmin⟩ := hPε x hx0
    obtain ⟨-, -, P', hP'F, hd, hfP'⟩ := hkey x hx0 (Pε x) hPx hmin
    have a2 := hsm2 x hx0 (lt_of_lt_of_le hxη (min_le_left _ _))
    have a3 := hsm3 x hx0 (lt_of_lt_of_le hxη (min_le_right _ _))
    have hP'M := happ P' hP'F (by linarith)
    have htri := Metric.infDist_le_infDist_add_dist (x := Pε x) (y := P') (s := M)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    linarith
  refine ⟨hc', fun Pstar hstar => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have e : M = {Pstar} := hstar
  rw [e] at hc'
  simpa [Metric.infDist_singleton] using hc'


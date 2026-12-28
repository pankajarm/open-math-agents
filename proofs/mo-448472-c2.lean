import OMAStatements.S_mo_448472_c2
import Mathlib
open Matrix
namespace OMA.S_mo_448472_c2
noncomputable section
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

def T (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {v | ∀ j, v j = 1 ∨ v j = -1}

lemma span_T : Submodule.span ℝ (T n) = ⊤ := by
  rw [eq_top_iff, ← (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have h1 : (WithLp.toLp 2 (fun _ => (1:ℝ)) : E) ∈ T n := fun i => Or.inl rfl
  have h2 : (WithLp.toLp 2 (fun i => if i = j then (-1:ℝ) else 1) : E) ∈ T n := by
    intro i; by_cases h : i = j <;> simp [h]
  have : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j = (1/2:ℝ) • ((WithLp.toLp 2 (fun _ => (1:ℝ)) : E) - WithLp.toLp 2 (fun i => if i = j then (-1:ℝ) else 1)) := by
    ext i
    by_cases h : i = j <;> simp [h] <;> norm_num
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span h1) (Submodule.subset_span h2))

lemma exists_matrix (b : Set E) (hbT : b ⊆ T n) (hli : LinearIndependent ℝ (Subtype.val : b → E))
    (hsp : Submodule.span ℝ b = ⊤) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, IsSignMatrix M ∧ M.det ≠ 0 ∧ ∀ v ∈ b, ∃ i, rowPoint M i = v := by
  let B : Module.Basis b ℝ E := Module.Basis.mk hli (by rw [Subtype.range_coe]; exact hsp.ge)
  haveI : Fintype b := FiniteDimensional.fintypeBasisIndex B
  have hc : Fintype.card b = n := by
    rw [← Module.finrank_eq_card_basis B]; simp
  let e : b ≃ Fin n := Fintype.equivFinOfCardEq hc
  refine ⟨Matrix.of fun i j => (e.symm i).1 j, fun i j => hbT (e.symm i).2 j, ?_,
    fun v hv => ⟨e ⟨v, hv⟩, by ext j; simp [rowPoint]⟩⟩
  intro hdet
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hli' : LinearIndependent ℝ (fun i : Fin n => ((e.symm i).1 : E)) :=
    hli.comp e.symm e.symm.injective
  rw [Fintype.linearIndependent_iff] at hli'
  apply hc0
  funext i
  apply hli' c
  ext j
  have := congrFun hc j
  simpa [Matrix.vecMul, dotProduct] using this

def wv (M : Matrix (Fin n) (Fin n) ℝ) : E := WithLp.toLp 2 (M⁻¹ *ᵥ fun _ => (1 : ℝ))

lemma inner_row_w (M : Matrix (Fin n) (Fin n) ℝ) (h : M.det ≠ 0) (i : Fin n) :
    inner ℝ (rowPoint M i) (wv M) = 1 := by
  have : M *ᵥ (M⁻¹ *ᵥ fun _ => (1 : ℝ)) = fun _ => 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mulVec]
  have := congrFun this i
  simpa [rowPoint, wv, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm] using this

lemma inner_span_w {k : ℕ} (m : Matrix (Fin k) (Fin n) ℝ) (w : E)
    (h : ∀ i, inner ℝ (rowPoint m i) w = 1) : ∀ a ∈ rowSpan m, inner ℝ a w = 1 := by
  intro a ha
  obtain ⟨c, hc, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype ha
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hc, sum_inner]
  simp [inner_smul_left, h, hc]

lemma exists_foot {k : ℕ} (m : Matrix (Fin k) (Fin n) ℝ) (hk : 1 ≤ k) (h0 : (0:E) ∉ rowSpan m) :
    ∃ p : E, p ∈ rowSpan m ∧ p ≠ 0 ∧ rowDist m = ‖p‖ ∧ ∀ a ∈ rowSpan m, inner ℝ a p = ‖p‖^2 := by
  haveI : Nonempty (rowSpan m) := ⟨⟨rowPoint m ⟨0,hk⟩, subset_affineSpan _ _ ⟨_, rfl⟩⟩⟩
  set p : E := (EuclideanGeometry.orthogonalProjection (rowSpan m) (0:E) : E) with hpdef
  have hp : p ∈ rowSpan m := SetLike.coe_mem _
  have hp0 : p ≠ 0 := fun h => h0 (h ▸ hp)
  have hin : ∀ a ∈ rowSpan m, inner ℝ a p = ‖p‖^2 := by
    intro a ha
    have h1 := EuclideanGeometry.orthogonalProjection_vsub_mem_direction_orthogonal (rowSpan m) (0:E)
    have h2 : a - p ∈ (rowSpan m).direction := AffineSubspace.vsub_mem_direction ha hp
    have h3 := Submodule.inner_right_of_mem_orthogonal h2 h1
    rw [← hpdef] at h3
    simp only [vsub_eq_sub, sub_zero, inner_sub_left, real_inner_self_eq_norm_sq] at h3
    linarith
  refine ⟨p, hp, hp0, le_antisymm ?_ ?_, hin⟩
  · have := Metric.infDist_le_dist_of_mem (x := (0:E)) hp
    simpa [rowDist, dist_eq_norm] using this
  · unfold rowDist
    rw [Metric.le_infDist ⟨p, hp⟩]
    intro a ha
    have h1 := hin a ha
    have h2 := real_inner_le_norm a p
    have h3 : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    rw [dist_eq_norm, zero_sub, norm_neg]
    nlinarith

lemma core {k : ℕ} (m : Matrix (Fin k) (Fin n) ℝ) (p : E) (hp0 : p ≠ 0)
    (b0 b : Set E) (hb0 : b0 ⊆ b) (hpb : p ∈ Submodule.span ℝ b0)
    (hin : ∀ a ∈ b0, inner ℝ a p = ‖p‖^2)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsSignMatrix M) (hdet : M.det ≠ 0)
    (hrow : ∀ v ∈ b, ∃ i, rowPoint M i = v) :
    d n ≤ ‖p‖ ∧ (d n = ‖p‖ → ∀ v ∈ b, inner ℝ v p = ‖p‖^2) := by
  have hpp : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  have hw : ∀ v ∈ b, inner ℝ v (wv M) = 1 := by
    intro v hv; obtain ⟨i, rfl⟩ := hrow v hv; exact inner_row_w M hdet i
  have h : ∀ a ∈ Submodule.span ℝ b0, inner ℝ a (wv M - (‖p‖^2)⁻¹ • p) = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      rw [inner_sub_right, hw x (hb0 hx), inner_smul_right, hin x hx]; field_simp; ring
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hpw : inner ℝ p (wv M) = 1 := by
    have := h p hpb
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at this
    have h2 : (‖p‖^2)⁻¹ * ‖p‖^2 = 1 := by field_simp
    linarith
  have hcs := real_inner_le_norm p (wv M)
  have hwpos : 0 < ‖wv M‖ := by
    by_contra hh
    have : ‖wv M‖ = 0 := le_antisymm (not_lt.mp hh) (norm_nonneg _)
    rw [hpw, this] at hcs; linarith
  have hd : d n ≤ 1 / ‖wv M‖ := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro r ⟨m', -, -, rfl⟩; positivity
    · exact ⟨M, hM, hdet, rfl⟩
  have hle : 1 / ‖wv M‖ ≤ ‖p‖ := by
    rw [div_le_iff₀ hwpos]; linarith
  refine ⟨hd.trans hle, fun heq v hv => ?_⟩
  have h1 : 1 / ‖wv M‖ = ‖p‖ := le_antisymm hle (heq ▸ hd)
  have h2 : ‖p‖ * ‖wv M‖ = 1 := by rw [← h1]; field_simp
  have h3 : inner ℝ p (wv M) = ‖p‖ * ‖wv M‖ := by rw [hpw, h2]
  rw [inner_eq_norm_mul_iff_real] at h3
  have h4 := hw v hv
  have h5 : inner ℝ v (‖p‖ • wv M) = ‖p‖ := by rw [inner_smul_right, h4, mul_one]
  rw [← h3, inner_smul_right] at h5
  have h6 : ‖wv M‖ = 1 / ‖p‖ := by field_simp; linarith
  rw [h6] at h5
  field_simp at h5
  linarith

lemma rows_T {k : ℕ} (m : Matrix (Fin k) (Fin n) ℝ) (hm : IsSignMatrix m) :
    Set.range (rowPoint m) ⊆ T n := by
  rintro _ ⟨i, rfl⟩ j; exact hm i j

lemma part2 {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (m : Matrix (Fin k) (Fin n) ℝ)
    (hm : IsSignMatrix m) (h0 : (0:E) ∉ rowSpan m) :
    d n ≤ rowDist m ∧ (rowDist m = d n → k = n ∧ LinearIndependent ℝ (rowPoint m)) := by
  obtain ⟨p, hp, hp0, hdist, hin⟩ := exists_foot m hk h0
  rw [hdist]
  obtain ⟨b0, hb0R, hb0sp, hb0li⟩ := exists_linearIndependent ℝ (Set.range (rowPoint m))
  have hRA : Set.range (rowPoint m) ⊆ rowSpan m := subset_affineSpan _ _
  have hpsp : p ∈ Submodule.span ℝ b0 := by
    rw [hb0sp]; exact affineSpan_subset_span hp
  have hin0 : ∀ a ∈ b0, inner ℝ a p = ‖p‖^2 := fun a ha => hin a (hRA (hb0R ha))
  by_cases htop : Submodule.span ℝ (Set.range (rowPoint m)) = ⊤
  · obtain ⟨M, hM, hdet, hrow⟩ := exists_matrix b0 (hb0R.trans (rows_T m hm)) hb0li (hb0sp.trans htop)
    refine ⟨(core m p hp0 b0 b0 subset_rfl hpsp hin0 M hM hdet hrow).1, fun _ => ?_⟩
    have h1 := finrank_range_le_card (R := ℝ) (rowPoint m)
    rw [Set.finrank, htop, finrank_top, finrank_euclideanSpace] at h1
    simp only [Fintype.card_fin] at h1
    have hkn' : k = n := le_antisymm hkn h1
    subst hkn'
    exact ⟨rfl, linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge (by simp)⟩
  · have : ∃ v ∈ T n, v ∉ Submodule.span ℝ (Set.range (rowPoint m)) := by
      by_contra hh
      push_neg at hh
      apply htop
      rw [eq_top_iff, ← span_T]
      exact Submodule.span_le.mpr hh
    obtain ⟨v, hvT, hv⟩ := this
    have : ∃ v ∈ T n, v ∉ Submodule.span ℝ (Set.range (rowPoint m)) ∧ inner ℝ v p ≠ ‖p‖^2 := by
      by_cases hc : inner ℝ v p = ‖p‖^2
      · refine ⟨-v, fun j => ?_, fun h => hv (by simpa using Submodule.neg_mem _ h), ?_⟩
        · rcases hvT j with h | h <;> simp [h]
        · rw [inner_neg_left, hc]
          have : 0 < ‖p‖ := norm_pos_iff.mpr hp0
          intro h; nlinarith
      · exact ⟨v, hvT, hv, hc⟩
    obtain ⟨v, hvT, hv, hvp⟩ := this
    rw [← hb0sp] at hv
    have hli1 := LinearIndepOn.id_insert hb0li hv
    have hsub : insert v b0 ⊆ T n := Set.insert_subset hvT (hb0R.trans (rows_T m hm))
    obtain ⟨b, hbT, hb1, hbsp, hbli⟩ := exists_linearIndepOn_id_extension hli1 hsub
    have hbtop : Submodule.span ℝ b = ⊤ := by
      rw [eq_top_iff, ← span_T]; exact Submodule.span_le.mpr hbsp
    obtain ⟨M, hM, hdet, hrow⟩ := exists_matrix b hbT hbli hbtop
    have hc := core m p hp0 b0 b ((Set.subset_insert _ _).trans hb1) hpsp hin0 M hM hdet hrow
    exact ⟨hc.1, fun h => absurd (hc.2 h.symm v (hb1 (Set.mem_insert _ _))) hvp⟩

lemma sign_finite : {m : Matrix (Fin n) (Fin n) ℝ | IsSignMatrix m}.Finite := by
  have : {m : Matrix (Fin n) (Fin n) ℝ | IsSignMatrix m} ⊆
      Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ (fun _ : Fin n => ({1, -1} : Set ℝ))) := by
    intro m hm i _ j _; exact hm i j
  exact (Set.Finite.pi (fun _ => Set.Finite.pi (fun _ => Set.toFinite _))).subset this

lemma part1 (hn : 1 ≤ n) :
    ∃ m : Matrix (Fin n) (Fin n) ℝ, IsSignMatrix m ∧ (0:E) ∉ rowSpan m ∧ rowDist m = d n := by
  have hfin : {r : ℝ | ∃ m : Matrix (Fin n) (Fin n) ℝ, IsSignMatrix m ∧ m.det ≠ 0 ∧
      r = 1 / ‖(WithLp.toLp 2 (m⁻¹ *ᵥ fun _ => (1 : ℝ)) : EuclideanSpace ℝ (Fin n))‖}.Finite := by
    refine (sign_finite.image (fun m : Matrix (Fin n) (Fin n) ℝ =>
      1 / ‖(WithLp.toLp 2 (m⁻¹ *ᵥ fun _ => (1 : ℝ)) : EuclideanSpace ℝ (Fin n))‖)).subset ?_
    rintro r ⟨m, hm, -, rfl⟩; exact ⟨m, hm, rfl⟩
  have hne : {r : ℝ | ∃ m : Matrix (Fin n) (Fin n) ℝ, IsSignMatrix m ∧ m.det ≠ 0 ∧
      r = 1 / ‖(WithLp.toLp 2 (m⁻¹ *ᵥ fun _ => (1 : ℝ)) : EuclideanSpace ℝ (Fin n))‖}.Nonempty := by
    obtain ⟨b, hbT, -, hbsp, hbli⟩ := exists_linearIndepOn_id_extension
      (linearIndependent_empty ℝ E) (Set.empty_subset (T n))
    have hbtop : Submodule.span ℝ b = ⊤ := by
      rw [eq_top_iff, ← span_T]; exact Submodule.span_le.mpr hbsp
    obtain ⟨M, hM, hdet, -⟩ := exists_matrix b hbT hbli hbtop
    exact ⟨_, M, hM, hdet, rfl⟩
  obtain ⟨M, hM, hdet, hd⟩ := hne.csInf_mem hfin
  have hw := inner_span_w M (wv M) (inner_row_w M hdet)
  have h0 : (0:E) ∉ rowSpan M := fun h => by simpa using hw 0 h
  refine ⟨M, hM, h0, ?_⟩
  obtain ⟨p, hp, hp0, hdist, hin⟩ := exists_foot M hn h0
  have hpp : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  have hu : wv M - (‖p‖^2)⁻¹ • p = 0 := by
    have : M *ᵥ (wv M - (‖p‖^2)⁻¹ • p).ofLp = 0 := by
      funext i
      have h1 := inner_row_w M hdet i
      have h2 := hin _ (subset_affineSpan _ _ ⟨i, rfl⟩)
      have h3 : inner ℝ (rowPoint M i) (wv M - (‖p‖^2)⁻¹ • p) = 0 := by
        rw [inner_sub_right, h1, inner_smul_right, h2]; field_simp; ring
      simpa [rowPoint, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm] using h3
    have := Matrix.eq_zero_of_mulVec_eq_zero hdet this
    ext j; simpa using congrFun this j
  have hweq : wv M = (‖p‖^2)⁻¹ • p := sub_eq_zero.mp hu
  have : d n = 1 / ‖wv M‖ := hd
  rw [hdist, this, hweq, norm_smul, norm_inv, norm_pow, norm_norm]
  field_simp

end
end OMA.S_mo_448472_c2

theorem OMA.solution : type_of% @OMA.S_mo_448472_c2.main :=
  fun _ hn => ⟨OMA.S_mo_448472_c2.part1 hn, fun _ hk hkn m hm h0 => OMA.S_mo_448472_c2.part2 hk hkn m hm h0⟩

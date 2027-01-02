import OMAStatements.S_mo_365677_c2
import Mathlib

namespace P365677
open OMA.S_mo_365677_c2 Filter Topology

lemma mem_line (t : ℂ) (v : Fin 2 → ℂ) : v ∈ line t ↔ v 0 = t * v 1 := by
  rw [line, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp [mul_comm]
  · intro h; refine ⟨v 1, ?_⟩
    ext i; fin_cases i <;> simp [h, mul_comm]

lemma mem_W (v : Fin 2 → ℂ) : v ∈ W ↔ v 1 = 0 := by
  rw [W, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp
  · intro h; refine ⟨v 0, ?_⟩
    ext i; fin_cases i <;> simp [h]

lemma eq_line (F : Submodule ℂ (Fin 2 → ℂ)) (hF : ∀ v ∈ F, v 1 = 0 → v = 0) (v) (hv : v ∈ F)
    (h1 : v 1 ≠ 0) : F = line (v 0 / v 1) := by
  ext u
  rw [mem_line]
  constructor
  · intro hu
    have h2 := hF (u - (u 1 / v 1) • v) (F.sub_mem hu (F.smul_mem _ hv)) (by simp [h1])
    have h3 := congrFun h2 0
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
    rw [sub_eq_zero.1 h3]; ring
  · intro hu
    have : u = (u 1 / v 1) • v := by
      ext i; fin_cases i
      · simp [hu]; ring
      · simp [h1]
    rw [this]; exact F.smul_mem _ hv

lemma mixed_line (t : ℂ) : IsMixed (line t) := by
  refine isCompl_iff.2 ⟨Submodule.disjoint_def.2 fun v h1 h2 => ?_, codisjoint_iff.2 ?_⟩
  · rw [mem_line] at h1; rw [mem_W] at h2
    ext i; fin_cases i <;> simp [h1, h2]
  · rw [eq_top_iff]; intro v _
    refine Submodule.mem_sup.2 ⟨![t * v 1, v 1], by simp [mem_line], ![v 0 - t * v 1, 0], by simp [mem_W], ?_⟩
    ext i; fin_cases i <;> simp

lemma map_line (M : Matrix (Fin 2) (Fin 2) ℂ) (t t' : ℂ) (h : M 1 0 = 0) (h0 : M 1 1 ≠ 0) :
    (line t).map M.mulVecLin = line t' ↔ M 0 0 * t + M 0 1 = t' * M 1 1 := by
  rw [line, Submodule.map_span, Set.image_singleton]
  have e : M.mulVecLin ![t, 1] = ![M 0 0 * t + M 0 1, M 1 1] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h]
  rw [e]
  constructor
  · intro h2
    have : ![M 0 0 * t + M 0 1, M 1 1] ∈ line t' := h2 ▸ Submodule.mem_span_singleton_self _
    simpa [mem_line] using this
  · intro h2
    have := eq_line (Submodule.span ℂ {![M 0 0 * t + M 0 1, M 1 1]}) (by
      intro v hv hv1
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
      have : a = 0 := by simpa [h0] using hv1
      simp [this]) _ (Submodule.mem_span_singleton_self _) (by simpa using h0)
    rw [this]; congr 1; simp [h2, h0]

theorem aux : type_of% @OMA.S_mo_365677_c2.main := by
  refine ⟨fun F => ⟨fun ⟨h0, h⟩ => ?_, ?_⟩, ⟨fun F => ⟨fun h => ?_, ?_⟩, ?_⟩, fun t t' => ⟨?_, ?_⟩,
    fun c => ⟨fun s hs => ?_, ?_, fun s => ?_⟩⟩
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    have hF : ∀ v ∈ F, v 1 = 0 → v = 0 := fun v hv h1 => by
      by_contra h2
      have := h v hv h2
      simp [h1] at this
    have h1 : v 1 ≠ 0 := fun h1 => hv0 (hF v hv h1)
    refine ⟨_, ?_, eq_line F hF v hv h1⟩
    have h3 := h v hv hv0
    have h4 : v 0 / v 1 = v 0 * (starRingEnd ℂ) (v 1) * (((Complex.normSq (v 1))⁻¹ : ℝ) : ℂ) := by
      rw [div_eq_mul_inv, Complex.inv_def]; ring
    rw [h4, Complex.im_mul_ofReal]
    exact mul_pos h3 (inv_pos.2 (Complex.normSq_pos.2 h1))
  · rintro ⟨t, ht, rfl⟩
    have hv : ![t, 1] ∈ line t := by simp [mem_line]
    refine ⟨fun h => ?_, fun v hv h0 => ?_⟩
    · rw [h, Submodule.mem_bot] at hv
      simpa using congrFun hv 1
    · rw [mem_line] at hv
      have h1 : v 1 ≠ 0 := fun h1 => h0 (by ext i; fin_cases i <;> simp [hv, h1])
      rw [hv, mul_assoc, Complex.mul_conj, Complex.im_mul_ofReal]
      exact mul_pos ht (Complex.normSq_pos.2 h1)
  · have hF : ∀ v ∈ F, v 1 = 0 → v = 0 := fun v hv h1 =>
      Submodule.disjoint_def.1 h.disjoint v hv ((mem_W v).2 h1)
    have h2 : (![0, 1] : Fin 2 → ℂ) ∈ F ⊔ W := by rw [h.sup_eq_top]; trivial
    obtain ⟨f, hf, w, hw, e⟩ := Submodule.mem_sup.1 h2
    rw [mem_W] at hw
    have h3 := congrFun e 1
    simp [hw] at h3
    exact ⟨_, eq_line F hF f hf (by simp [h3])⟩
  · rintro ⟨t, rfl⟩; exact mixed_line t
  · intro h
    have h1 : (![1, 0] : Fin 2 → ℂ) ∈ W := by simp [mem_W]
    have := Submodule.disjoint_def.1 h.disjoint _ h1 h1
    simpa using congrFun this 0
  · rintro ⟨g, hd, hW, hF⟩
    have h10 : g 1 0 = 0 := by
      have h1 : (![1, 0] : Fin 2 → ℂ) ∈ W := by simp [mem_W]
      have h2 := Submodule.mem_map_of_mem (f := (g.map (fun m : ℤ => (m : ℂ))).mulVecLin) h1
      rw [hW, mem_W] at h2
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h2
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hd
    have hu : IsUnit (g 0 0 * g 1 1) := Int.isUnit_iff.2 hd
    have ha := Int.isUnit_iff.1 (isUnit_of_mul_isUnit_left hu)
    have hb := Int.isUnit_iff.1 (isUnit_of_mul_isUnit_right hu)
    rw [map_line _ _ _ (by simp [h10]) (by rcases hb with h | h <;> simp [h])] at hF
    simp only [Matrix.map_apply] at hF
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hF <;> push_cast at hF
    · exact ⟨g 0 1, Or.inl (by linear_combination -hF)⟩
    · exact ⟨-g 0 1, Or.inr (by push_cast; linear_combination hF)⟩
    · exact ⟨g 0 1, Or.inr (by linear_combination -hF)⟩
    · exact ⟨-g 0 1, Or.inl (by push_cast; linear_combination hF)⟩
  · have hW : ∀ a n : ℤ, (a = 1 ∨ a = -1) →
        W.map ((!![a, n; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).map (fun m : ℤ => (m : ℂ))).mulVecLin = W := by
      intro a n ha
      ext v
      rw [Submodule.mem_map, mem_W]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [mem_W] at hu
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu]
      · intro hv
        refine ⟨![a * v 0, 0], by simp [mem_W], ?_⟩
        ext i; fin_cases i
        · rcases ha with rfl | rfl <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv]
    rintro ⟨n, h | h⟩
    · refine ⟨!![1, n; 0, 1], by simp [Matrix.det_fin_two], hW 1 n (by simp), ?_⟩
      rw [map_line _ _ _ (by simp) (by simp)]; simp [h]
    · refine ⟨!![-1, n; 0, 1], by simp [Matrix.det_fin_two], hW (-1) n (by simp), ?_⟩
      rw [map_line _ _ _ (by simp) (by simp)]; simp [h]
  · simp [mem_line, hs]
  · rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      apply tendsto_inv₀_cobounded.comp
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (f := fun s : ℝ => s + c.im) (fun s => ?_)
        (tendsto_atTop_add_const_right _ _ tendsto_id)
      refine le_trans (le_of_eq ?_) (Complex.im_le_norm _)
      simp [add_comm]
  · rw [map_line _ _ _ (by simp) (by simp)]; simp

end P365677

theorem OMA.solution : type_of% @OMA.S_mo_365677_c2.main := P365677.aux

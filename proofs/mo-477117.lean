import OMAStatements.S_mo_477117
import Mathlib

namespace OMA.W220

theorem liouville_not_countable : ¬ {x : ℝ | Liouville x}.Countable := by
  intro hc
  have h1 : {x : ℝ | Liouville x}ᶜ ∈ residual ℝ := by
    have h : (⋂ x ∈ {x : ℝ | Liouville x}, ({x}ᶜ : Set ℝ)) ∈ residual ℝ :=
      (countable_bInter_mem hc).mpr fun x _ =>
        residual_of_dense_open isOpen_compl_singleton (dense_compl_singleton x)
    refine Filter.mem_of_superset h ?_
    intro y hy hyT
    simp only [Set.mem_iInter] at hy
    exact hy y hyT rfl
  have h2 : ({x : ℝ | Liouville x} ∩ {x : ℝ | Liouville x}ᶜ) ∈ residual ℝ :=
    Filter.inter_mem eventually_residual_liouville h1
  rw [Set.inter_compl_self] at h2
  have h3 : Dense (∅ : Set ℝ) := dense_of_mem_residual h2
  obtain ⟨x, hx⟩ := h3.nonempty
  exact hx

noncomputable def g (x : ℝ) : ℝ := if x ≤ 0 then x else x + 1

theorem g_inj : Function.Injective g := by
  intro x y h
  unfold g at h
  split_ifs at h <;> linarith

noncomputable def S : Set ℝ := {0, 1} ∪ g '' {x : ℝ | Liouville x}

theorem S_gap : ∀ y ∈ S, 0 ≤ y → y ≤ 1 → y = 0 ∨ y = 1 := by
  intro y hy h0 h1
  rcases hy with hy | ⟨x, _, rfl⟩
  · simpa using hy
  · unfold g at *
    split_ifs at * with h
    · left; linarith
    · exfalso; linarith

theorem S_null : MeasureTheory.volume S = 0 := by
  have hsub : S ⊆ {0, 1} ∪ ({x : ℝ | Liouville x} ∪ (fun x => x + 1) '' {x : ℝ | Liouville x}) := by
    intro y hy
    rcases hy with hy | ⟨x, hx, rfl⟩
    · exact Or.inl hy
    · right
      unfold g
      split_ifs
      · exact Or.inl hx
      · exact Or.inr ⟨x, hx, rfl⟩
  refine MeasureTheory.measure_mono_null hsub ?_
  rw [MeasureTheory.measure_union_null_iff, MeasureTheory.measure_union_null_iff]
  refine ⟨?_, volume_setOfPred_liouville, ?_⟩
  · exact (Set.toFinite ({0, 1} : Set ℝ)).measure_zero _
  · rw [Set.image_add_right, MeasureTheory.measure_preimage_add_right]
    exact volume_setOfPred_liouville

theorem S_unc : ¬ S.Countable := by
  intro h
  apply liouville_not_countable
  exact Set.countable_of_injective_of_countable_image (g_inj.injOn)
    (h.mono Set.subset_union_right)

theorem noflat (a b : ℝ) (D : Set ℝ) (hD1 : Set.Ioo a b ⊆ D) (hD2 : D ⊆ Set.Icc a b) (f : ℝ → ℝ)
    (hmono : MonotoneOn f D) (hdense : D ⊆ closure (OMA.S_mo_477117.discontSet f D))
    (u w : ℝ) (hu : u ∈ D) (hw : w ∈ D) (huw : u < w) (hf : f u = f w) : False := by
  have hin : ∀ y ∈ Set.Ioo u w, y ∈ D ∧ f y = f u := by
    intro y hy
    have hyD : y ∈ D := hD1 ⟨lt_of_le_of_lt (hD2 hu).1 hy.1, lt_of_lt_of_le hy.2 (hD2 hw).2⟩
    refine ⟨hyD, le_antisymm ?_ (hmono hu hyD hy.1.le)⟩
    rw [hf]
    exact hmono hyD hw hy.2.le
  have hm : (u + w) / 2 ∈ Set.Ioo u w := ⟨by linarith, by linarith⟩
  have hcl := hdense (hin _ hm).1
  rw [mem_closure_iff_nhds] at hcl
  obtain ⟨x, hxI, hxd⟩ := hcl (Set.Ioo u w) (Ioo_mem_nhds hm.1 hm.2)
  apply hxd.2
  have hev : f =ᶠ[nhdsWithin x D] fun _ => f u := by
    have : Set.Ioo u w ∈ nhdsWithin x D :=
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hxI.1 hxI.2)
    filter_upwards [this] with y hy
    exact (hin y hy).2
  exact (continuousWithinAt_const).congr_of_eventuallyEq hev (hin x hxI).2

end OMA.W220

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477117.main) := by
  intro h
  obtain ⟨a, b, hab, D, hD1, hD2, f, hmono, hcount, hdense, hsum, himg⟩ :=
    h OMA.W220.S OMA.W220.S_null OMA.W220.S_unc
  have h0 : (0 : ℝ) ∈ f '' D := by rw [himg]; exact Or.inl (by simp)
  have h1 : (1 : ℝ) ∈ f '' D := by rw [himg]; exact Or.inl (by simp)
  obtain ⟨u, hu, hfu⟩ := h0
  obtain ⟨v, hv, hfv⟩ := h1
  have huv : u < v := by
    by_contra hcon
    have := hmono hv hu (not_lt.mp hcon)
    rw [hfu, hfv] at this
    linarith
  have hwD : (u + v) / 2 ∈ D :=
    hD1 ⟨by linarith [(hD2 hu).1], by linarith [(hD2 hv).2]⟩
  have hwS : f ((u + v) / 2) ∈ OMA.W220.S := by rw [← himg]; exact ⟨_, hwD, rfl⟩
  have hl : f u ≤ f ((u + v) / 2) := hmono hu hwD (by linarith)
  have hr : f ((u + v) / 2) ≤ f v := hmono hwD hv (by linarith)
  rw [hfu] at hl
  rw [hfv] at hr
  rcases OMA.W220.S_gap _ hwS hl hr with h | h
  · exact OMA.W220.noflat a b D hD1 hD2 f hmono hdense u ((u + v) / 2) hu hwD (by linarith)
      (by rw [hfu, h])
  · exact OMA.W220.noflat a b D hD1 hD2 f hmono hdense ((u + v) / 2) v hwD hv (by linarith)
      (by rw [hfv, h])

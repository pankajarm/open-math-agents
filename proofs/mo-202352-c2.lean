import OMAStatements.S_mo_202352_c2
import Mathlib

namespace W9_202352
open OMA.S_mo_202352_c2

theorem fwd {k n : ℕ} (π : Equiv.Perm (Fin k)) (σ : Equiv.Perm (Fin n))
    (h : Contains (permCells σ) (permCells π)) : PatternIn π σ := by
  obtain ⟨f, g, hf, hg, hc⟩ := h
  have hmem : ∀ i : Fin k, ∃ a : Fin n, (a : ℕ) = f i ∧ (σ a : ℕ) = g (π i) := by
    intro i
    have hi : ((i : ℕ), (π i : ℕ)) ∈ permCells π := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have := hc _ hi
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp this
    simp only [Prod.mk.injEq] at ha
    exact ⟨a, ha.1, ha.2⟩
  choose F hF1 hF2 using hmem
  refine ⟨F, ?_, ?_⟩
  · intro i j hij
    have : f i < f j := hf (show (i : ℕ) < j from hij)
    rw [← hF1, ← hF1] at this
    exact this
  · intro i j
    have e : σ (F i) < σ (F j) ↔ g (π i) < g (π j) := by
      rw [Fin.lt_def, hF2, hF2]
    rw [e, hg.lt_iff_lt, Fin.lt_def]

theorem bwd {k n : ℕ} (π : Equiv.Perm (Fin k)) (σ : Equiv.Perm (Fin n))
    (h : PatternIn π σ) : Contains (permCells σ) (permCells π) := by
  obtain ⟨F, hF, hord⟩ := h
  -- row map and column map on all of ℕ
  let G : Fin k → ℕ := fun m => (σ (F (π.symm m)) : ℕ)
  have hG : StrictMono G := by
    intro m m' hmm
    have : π (π.symm m) < π (π.symm m') := by simpa using hmm
    exact (hord _ _).mp this
  let f : ℕ → ℕ := fun m => if hm : m < k then (F ⟨m, hm⟩ : ℕ) else n + m
  let g : ℕ → ℕ := fun m => if hm : m < k then G ⟨m, hm⟩ else n + m
  have hfmono : StrictMono f := by
    intro a b hab
    simp only [f]
    by_cases hb : b < k
    · have ha : a < k := lt_trans hab hb
      rw [dif_pos ha, dif_pos hb]
      exact hF (show (⟨a, ha⟩ : Fin k) < ⟨b, hb⟩ from hab)
    · rw [dif_neg hb]
      split_ifs with ha
      · have := (F ⟨a, ha⟩).isLt; omega
      · omega
  have hgmono : StrictMono g := by
    intro a b hab
    simp only [g]
    by_cases hb : b < k
    · have ha : a < k := lt_trans hab hb
      rw [dif_pos ha, dif_pos hb]
      exact hG (show (⟨a, ha⟩ : Fin k) < ⟨b, hb⟩ from hab)
    · rw [dif_neg hb]
      split_ifs with ha
      · have := (σ (F (π.symm ⟨a, ha⟩))).isLt; simp only [G]; omega
      · omega
  refine ⟨f, g, hfmono, hgmono, ?_⟩
  intro c hc
  simp only [permCells, Finset.mem_image, Finset.mem_univ, true_and] at hc
  obtain ⟨i, rfl⟩ := hc
  simp only [permCells, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  refine ⟨F i, ?_, ?_⟩
  · simp [f, i.isLt]
  · simp [g, G, (π i).isLt]

end W9_202352

theorem OMA.solution : type_of% @OMA.S_mo_202352_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro D
    exact ⟨id, id, strictMono_id, strictMono_id, fun c hc => by simpa using hc⟩
  · rintro D E F ⟨f, g, hf, hg, h1⟩ ⟨f', g', hf', hg', h2⟩
    exact ⟨f ∘ f', g ∘ g', hf.comp hf', hg.comp hg', fun c hc => h1 _ (h2 c hc)⟩
  · intro k n π σ
    exact ⟨W9_202352.fwd π σ, W9_202352.bwd π σ⟩

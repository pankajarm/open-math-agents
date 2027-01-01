import OMAStatements.S_mo_346396_c2
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_346396_c2
open scoped unitInterval

private lemma normalized_contraction {F : Type} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
    (P : Set F) (e : F) (he : e ∈ P) (hc : Convex ℝ P)
    (hs : ∀ u ∈ P, ∀ a : ℝ, 0 < a → a • u ∈ P)
    (N : F → ℝ) (hN : Continuous N) (hp : ∀ u ∈ P, 0 < N u)
    (hh : ∀ u ∈ P, ∀ a : ℝ, 0 < a → N (a • u) = a * N u) :
    ContractibleSpace {u : F // u ∈ P ∧ N u = 1} := by
  let S := {u : F // u ∈ P ∧ N u = 1}
  let normed : P → S := fun u =>
    ⟨(N u)⁻¹ • (u : F), hs u u.2 _ (inv_pos.mpr (hp u u.2)), by
      rw [hh u u.2 _ (inv_pos.mpr (hp u u.2)), inv_mul_cancel₀ (hp u u.2).ne']⟩
  have hn : Continuous normed := by
    have h : Continuous (fun u : P => (N u)⁻¹) :=
      (hN.comp continuous_subtype_val).inv₀ (fun u => (hp u u.2).ne')
    exact (h.smul continuous_subtype_val).subtype_mk _
  let path : I × S → P := fun p =>
    ⟨p.1.1 • e + (1 - p.1.1) • p.2.val,
      hc he p.2.2.1 p.1.2.1 (sub_nonneg.mpr p.1.2.2) (add_sub_cancel _ _)⟩
  have ht : Continuous path := by unfold path S; fun_prop
  refine (contractible_iff_id_nullhomotopic S).mpr
    ⟨normed ⟨e, he⟩, ⟨⟨⟨normed ∘ path, hn.comp ht⟩, ?_, ?_⟩⟩⟩
  · intro u
    apply Subtype.ext
    change (N (path (0, u)))⁻¹ • (path (0, u)).val = u.val
    simp [path, u.2.2]
  · intro u
    change normed (path (1, u)) = normed ⟨e, he⟩
    apply congrArg normed
    apply Subtype.ext
    simp [path]

theorem OMA.solution : type_of% @OMA.S_mo_346396_c2.main := by
  intro F _ _ _ _ _ val lap e ve de hv hd
  let P := positive val lap
  let L := fun u x => 12 * val u x - 6 * lap u x
  have mem (u : F) : u ∈ P ↔ ∀ x, 0 < val u x ∧ 0 < L u x := by
    constructor
    · intro h x
      exact ⟨(h x).1, (div_pos_iff_of_pos_right (pow_pos (h x).1 3)).mp (h x).2⟩
    · intro h x
      exact ⟨(h x).1, div_pos (h x).2 (pow_pos (h x).1 3)⟩
  have he : e ∈ P := (mem e).mpr fun x => by norm_num [L, ve, de]
  have hs (u : F) (hu : u ∈ P) (a : ℝ) (ha : 0 < a) : a • u ∈ P := by
    apply (mem _).mpr
    intro x
    obtain ⟨h, h'⟩ := (mem _).mp hu x
    have hx : L (a • u) x = a * L u x := by simp [L]; ring
    rw [hx, map_smul, Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_pos ha h, mul_pos ha h'⟩
  have hc : Convex ℝ P := by
    intro u hu v hv' a b ha hb hab
    apply (mem _).mpr
    intro x
    obtain ⟨hu1, hu2⟩ := (mem _).mp hu x
    obtain ⟨hv1, hv2⟩ := (mem _).mp hv' x
    have hx : L (a • u + b • v) x = a * L u x + b * L v x := by simp [L]; ring
    rw [hx, map_add, Pi.add_apply, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply]
    exact ⟨convex_Ioi (𝕜 := ℝ) (0 : ℝ) hu1 hv1 ha hb hab,
      convex_Ioi (𝕜 := ℝ) (0 : ℝ) hu2 hv2 ha hb hab⟩
  refine ⟨?_, hc, hc.contractibleSpace ⟨e, he⟩, normalized_contraction P e he hc hs⟩
  let good := {p : F × FourSphere | 0 < val p.1 p.2 ∧ 0 < L p.1 p.2}
  have hg : IsOpen good :=
    (isOpen_lt continuous_const hv).inter (isOpen_lt continuous_const
      ((continuous_const.mul hv).sub (continuous_const.mul hd)))
  have heq : P = (Prod.fst '' goodᶜ)ᶜ := by
    ext u
    simp [mem, good, Set.mem_image, Prod.exists]
  change IsOpen P
  rw [heq]
  exact (isClosedMap_fst_of_compactSpace _ hg.isClosed_compl).isOpen_compl

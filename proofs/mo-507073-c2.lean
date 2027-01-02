import OMAStatements.S_mo_507073_c2
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

open OMA.S_mo_507073_c2
open Subgroup Representation
variable {G : Type} [Group G] [Fintype G]

private theorem section_exists [Group.IsSolvable G] (M : Subgroup G) (hM : IsCoatom M) :
    ∃ D : Subgroup G, D.Normal ∧ (D ⊓ M).Normal ∧ Nat.card (↥(D ⊓ M)) * M.index = Nat.card D := by
  classical
  obtain ⟨n,hn⟩ := Group.IsSolvable.solvable (G := G)
  have h : ∃ i, derivedSeries G i ≤ M := ⟨n,hn ▸ bot_le⟩
  have ht := Nat.find_spec h
  have hu : Nat.find h ≠ 0 := by
    intro hz
    rw [hz,derivedSeries_zero] at ht
    exact hM.1 (top_le_iff.mp ht)
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hu
  let D := derivedSeries G i
  have hd : ¬ D ≤ M := Nat.find_min h (show i < Nat.find h by omega)
  have hs : M ⊔ D = ⊤ := hM.lt_iff.mp (lt_of_le_not_ge le_sup_left fun h => hd (le_trans le_sup_right h))
  rw [hi,derivedSeries_succ] at ht
  have hm : (D ⊓ M).Normal := by
    apply normalizer_eq_top_iff.mp
    apply top_le_iff.mp
    rw [← hs]
    refine sup_le (le_normalizer_iff_commutator_le_right.mpr ?_)
      (le_normalizer_iff_commutator_le_right.mpr ?_)
    · exact le_inf ((commutator_mono le_rfl inf_le_left).trans (commutator_le_right M D))
        ((commutator_mono le_rfl inf_le_right).trans M.commutator_le_self)
    · exact (commutator_mono le_rfl inf_le_left).trans (le_inf D.commutator_le_self ht)
  refine ⟨D,inferInstance,hm,?_⟩
  have hind : D.index * M.index = (D ⊓ M).index := by
    have hrel := relIndex_sup_right M D
    rw [hs,relIndex_top_right] at hrel
    rw [hrel,← inf_relIndex_right D M]
    exact relIndex_mul_index inf_le_right
  apply Nat.eq_of_mul_eq_mul_right (show 0 < D.index from Nat.pos_of_ne_zero FiniteIndex.index_ne_zero)
  rw [mul_assoc, mul_comm M.index, hind,card_mul_index,card_mul_index]

private theorem sqnorm {χ : G → ℂ} (hq : quasiprimitive χ) (N : Subgroup G) (hn : N.Normal)
    [Fintype N] : ∃ m : ℕ, 0 < m ∧
      (∑ g : N, χ g * χ (g⁻¹ : N)) = (Nat.card N : ℂ) * m^2 := by
  obtain ⟨m,hm,W,_,_,_,σ,hσ,hc⟩ := hq N hn
  have : σ.IsIrreducible := hσ
  have hnz : (Nat.card N : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := N)).ne'
  let := invertibleOfNonzero hnz
  have hh := card_inv_mul_sum_char_mul_char_eq_finrank σ σ
  rw [IsIrreducible.finrank_intertwiningMap_self,Nat.cast_one] at hh
  have ho : (∑ g, σ.character g * σ.character g⁻¹) = (Nat.card N : ℂ) := by
    have e := congrArg (fun z : ℂ => (Nat.card N : ℂ) * z) hh
    simpa only [← mul_assoc,mul_inv_cancel₀ hnz,one_mul,mul_one] using e
  refine ⟨m,hm,?_⟩
  rw [← ho, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by rw [hc,hc]; ring

private theorem square_index [Group.IsSolvable G] (χ : G → ℂ) (hq : quasiprimitive χ)
    (H : Subgroup G) (ψ : H → ℂ) (hi : inducedBy χ H ψ)
    (M : Subgroup G) (hM : IsCoatom M) (hm : H ≤ M) : IsSquare M.index := by
  classical
  obtain ⟨D,hd,hl,hcard⟩ := section_exists M hM
  let L := D ⊓ M
  have hvan : ∀ x : D, (x : G) ∉ L → χ x = 0 := by
    intro x hx
    have hno (g : G) : g * ↑x * g⁻¹ ∉ H := by
      intro hg
      have hm' : g * ↑x * g⁻¹ ∈ L := ⟨hd.conj_mem _ x.property g, hm hg⟩
      exact hx (by simpa [mul_assoc,L] using hl.conj_mem' _ hm' g)
    have h0 := hi x
    have hnz : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := H)).ne'
    simpa [hno,hnz] using h0
  let hld : L ≤ D := inf_le_left
  obtain ⟨m,hm',he⟩ := sqnorm hq D hd
  obtain ⟨r,_,hf⟩ := sqnorm hq L hl
  have hsum : (∑ x : L, χ x * χ (x⁻¹ : L)) = ∑ x : D, χ x * χ (x⁻¹ : D) := by
    refine Fintype.sum_of_injective (inclusion hld) (inclusion_injective hld) (fun x : L => χ x * χ (x⁻¹ : L)) (fun x : D => χ x * χ (x⁻¹ : D)) ?_ (fun _ => rfl)
    intro x hx
    rw [hvan x (fun h => hx ⟨⟨_,h⟩,Subtype.ext rfl⟩),zero_mul]
  rw [he,hf] at hsum
  have hj : Nat.card L * r^2 = Nat.card D * m^2 := by exact_mod_cast hsum
  have hr : r^2 = M.index * m^2 := Nat.eq_of_mul_eq_mul_left Nat.card_pos
    (by rw [← mul_assoc,show Nat.card L * M.index = Nat.card D from hcard]; exact hj)
  rw [← Rat.isSquare_natCast_iff,isSquare_iff_exists_sq]
  refine ⟨(r : ℚ) / m, ?_⟩
  rw [div_pow,eq_div_iff (by positivity : (m : ℚ)^2 ≠ 0)]
  exact_mod_cast hr.symm

theorem OMA.solution : type_of% @OMA.S_mo_507073_c2.main := by
  classical
  intro G _ _ _ V _ _ _ ρ _ hq H W _ _ _ σ hi
  have hd : Module.finrank ℂ V = H.index * Module.finrank ℂ W := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H))
    rw [← mul_assoc,card_mul_index]
    have he := hi 1
    have hh (x : G) : x * 1 * x⁻¹ ∈ H := by simp
    have hz (x : G) : (if h : x * 1 * x⁻¹ ∈ H then σ.character ⟨_,h⟩ else (0 : ℂ)) =
        (Module.finrank ℂ W : ℂ) := by
      rw [dif_pos (hh x),show (⟨x * 1 * x⁻¹,hh x⟩ : H) = 1 by ext; simp, char_one]
    rw [char_one] at he
    simp_rw [hz] at he
    rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,Fintype.card_eq_nat_card] at he
    exact_mod_cast he
  have big (M : Subgroup G) (hM : IsCoatom M) (hle : H ≤ M) :
      IsSquare M.index ∧ M.index ∣ Module.finrank ℂ V :=
    ⟨square_index _ hq H _ hi M hM hle, (index_dvd_of_le hle).trans ⟨_,hd⟩⟩
  refine ⟨big, fun hs => ?_⟩
  by_contra hn
  obtain ⟨M,hM,hle⟩ := (eq_top_or_exists_le_coatom H).resolve_left hn
  obtain ⟨⟨x,hx⟩,hdvd⟩ := big M hM hle
  rw [hx] at hdvd
  have hx1 := Nat.isUnit_iff.mp (hs x hdvd)
  exact hM.1 (index_eq_one.mp (by simp [hx,hx1]))

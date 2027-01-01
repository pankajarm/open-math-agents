import OMAStatements.S_arxiv_2106_07776_c2
import Mathlib

namespace Wr
open OMA.S_arxiv_2106_07776_c2

lemma c2_cases (q : C2) : q = 1 ∨ q = Multiplicative.ofAdd 1 := by revert q; decide
lemma c2_ne : (Multiplicative.ofAdd 1 : C2) ≠ 1 := by decide
lemma c2_sq : (Multiplicative.ofAdd 1 : C2) * Multiplicative.ofAdd 1 = 1 := by decide
lemma c2_inv : (Multiplicative.ofAdd 1 : C2)⁻¹ = Multiplicative.ofAdd 1 := by decide

lemma wext {H : Type} {a b : RegularWreathProduct H C2} (h1 : a.left 1 = b.left 1)
    (h2 : a.left (Multiplicative.ofAdd 1) = b.left (Multiplicative.ofAdd 1))
    (h3 : a.right = b.right) : a = b := by
  apply RegularWreathProduct.ext
  · funext q
    rcases c2_cases q with rfl | rfl
    · exact h1
    · exact h2
  · exact h3

/-- If every element of `H` is conjugate to its inverse, the same holds in `H ≀ C2`. -/
lemma ambiv_wreath {H : Type} [Group H] (ih : ∀ a : H, IsConj a a⁻¹)
    (w : RegularWreathProduct H C2) : IsConj w w⁻¹ := by
  rcases c2_cases w.right with h | h
  · obtain ⟨g, hg⟩ := isConj_iff.1 (ih (w.left 1))
    obtain ⟨k, hk⟩ := isConj_iff.1 (ih (w.left (Multiplicative.ofAdd 1)))
    refine isConj_iff.2 ⟨⟨fun q => if q = 1 then g else k, 1⟩, ?_⟩
    apply wext
    · simp [h, hg]
    · simp [h, hk]
    · simp [h]
  · obtain ⟨g, hg⟩ := isConj_iff.1 (ih (w.left 1 * w.left (Multiplicative.ofAdd 1)))
    set a := w.left 1 with ha
    set b := w.left (Multiplicative.ofAdd 1) with hb
    refine isConj_iff.2 ⟨⟨fun q => if q = 1 then g else b * g * a, 1⟩, ?_⟩
    apply wext
    · simp [h, c2_ne, c2_inv, ← ha, ← hb, mul_assoc]
    · have h5 : b * g * a * b * g⁻¹ = a⁻¹ := by
        have : b * g * a * b * g⁻¹ = b * (g * (a * b) * g⁻¹) := by group
        rw [this, hg]; group
      simpa [h, c2_ne, c2_inv, c2_sq, ← ha, ← hb, mul_assoc] using h5
    · simp [h, c2_inv]

lemma ambiv : ∀ (n : ℕ) (a : A n), IsConj a a⁻¹
  | 0, a => by
    have : a⁻¹ = a := Subsingleton.elim (α := PUnit) _ _
    rw [this]
  | n + 1, a => ambiv_wreath (H := A n) (ambiv n) a

section avg
variable {H : Type} [Group H] [Fintype H] [DecidableEq H] {M : Type} [AddCommGroup M] [Module ℂ M]

open Classical in
/-- Averaging over conjugates of `w` is summing over the class of `w`, with the right multiplicity. -/
lemma avg (F : H → M) (w : H) :
    ∑ h : H, F (h * w * h⁻¹) = ((Nat.card H : ℂ) / (Nat.card (ConjClasses.mk w).carrier : ℂ)) •
      ∑ v ∈ (ConjClasses.mk w).carrier.toFinset, F v := by
  set T := (ConjClasses.mk w).carrier.toFinset with hT
  have hmem : ∀ v, v ∈ T ↔ IsConj v w := fun v => by
    rw [hT, Set.mem_toFinset, ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
  have h1 : ∀ v ∈ T, ∑ h : H, F (h * v * h⁻¹) = ∑ h : H, F (h * w * h⁻¹) := by
    intro v hv
    obtain ⟨g, hg⟩ := isConj_iff.1 ((hmem v).1 hv).symm
    rw [← hg, ← Equiv.sum_comp (Equiv.mulRight g) fun h => F (h * w * h⁻¹)]
    refine Finset.sum_congr rfl fun h _ => ?_
    congr 1
    simp [mul_assoc]
  have h2 : ∀ h : H, ∑ v ∈ T, F (h * v * h⁻¹) = ∑ v ∈ T, F v := by
    intro h
    refine Finset.sum_bij' (fun v _ => h * v * h⁻¹) (fun v _ => h⁻¹ * v * h) ?_ ?_ ?_ ?_ ?_
    · intro v hv
      rw [hmem] at hv ⊢
      exact IsConj.trans (isConj_iff.2 ⟨h⁻¹, by group⟩) hv
    · intro v hv
      rw [hmem] at hv ⊢
      exact IsConj.trans (isConj_iff.2 ⟨h, by group⟩) hv
    · intro v _; group
    · intro v _; group
    · intro v _; rfl
  have h3 : (T.card : ℂ) • ∑ h : H, F (h * w * h⁻¹) = (Nat.card H : ℂ) • ∑ v ∈ T, F v := by
    have h4 := Finset.sum_comm (s := T) (t := Finset.univ) (f := fun v h => F (h * v * h⁻¹))
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl fun h _ => h2 h, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card] at h4
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    exact h4
  have h5 : (Nat.card (ConjClasses.mk w).carrier : ℂ) = T.card := by
    rw [Nat.card_eq_fintype_card, hT, Set.toFinset_card]
  have h6 : (T.card : ℂ) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact Finset.card_ne_zero.2 ⟨w, (hmem w).2 (IsConj.refl w)⟩
  rw [h5, div_eq_inv_mul, mul_smul, ← h3, smul_smul, inv_mul_cancel₀ h6, one_smul]

end avg

variable {n : ℕ}

lemma conj_swap (h : A n) : first h * swap n * (first h)⁻¹ = first h * second h⁻¹ * swap n := by
  apply wext <;> simp [first, second, swap, c2_inv, c2_sq]

lemma conj_inj : Function.Injective fun h : A n => first h * swap n * (first h)⁻¹ := by
  intro a b h
  have h1 := congrFun (congrArg RegularWreathProduct.left h) 1
  simpa [first, swap, c2_ne, c2_inv] using h1

lemma mul_two (h k : A n) : (first h * swap n * (first h)⁻¹) * (first k * swap n * (first k)⁻¹) =
    first (h * k⁻¹) * second (h⁻¹ * k) := by
  apply wext <;> simp [first, second, swap, c2_ne, c2_inv, c2_sq]

open Classical in
theorem square (n : ℕ) : orbitSum n ^ 2 =
    ∑ᶠ c : ConjClasses (A n), ((Nat.card (A n) : ℂ) / (Nat.card c.carrier : ℂ)) •
      (classSum first c * classSum second c) := by
  have : Fintype (A n) := Fintype.ofFinite _
  let s : RegularWreathProduct (A n) C2 → Alg n := fun y => MonoidAlgebra.single y 1
  have hs : ∀ a b, s a * s b = s (a * b) := fun a b => by
    simp only [s]; rw [MonoidAlgebra.single_mul_single, one_mul]
  have ho : orbitSum n = ∑ h : A n, s (first h * swap n * (first h)⁻¹) := by
    unfold orbitSum
    rw [finsum_mem_range conj_inj, finsum_eq_sum_of_fintype]
  have hc : ∀ (ι : A n → RegularWreathProduct (A n) C2) (c : ConjClasses (A n)),
      classSum ι c = ∑ x ∈ c.carrier.toFinset, s (ι x) := by
    intro ι c
    unfold classSum
    rw [← finsum_mem_coe_finset, Set.coe_toFinset]
  have hl : orbitSum n ^ 2 = ∑ u : A n, ∑ h : A n, s (first u * second (h * u⁻¹ * h⁻¹)) := by
    rw [ho, pow_two, Finset.sum_mul_sum]
    simp only [hs, mul_two]
    rw [Finset.sum_comm' (s := Finset.univ) (t := fun _ => Finset.univ) (t' := Finset.univ)
      (s' := fun _ => Finset.univ) (by simp)]
    have e1 : ∀ k : A n, ∑ h : A n, s (first (h * k⁻¹) * second (h⁻¹ * k)) =
        ∑ u : A n, s (first u * second (k⁻¹ * u⁻¹ * k)) := by
      intro k
      rw [← Equiv.sum_comp (Equiv.mulRight k⁻¹) fun u => s (first u * second (k⁻¹ * u⁻¹ * k))]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp [mul_assoc]
    rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Equiv.sum_comp (Equiv.inv (A n)) fun h => s (first u * second (h * u⁻¹ * h⁻¹))]
    simp
  rw [hl, finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise Finset.univ (fun u : A n => ConjClasses.mk u)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hc, hc, Finset.sum_mul_sum, Finset.smul_sum]
  have hset : (Finset.univ.filter fun u : A n => ConjClasses.mk u = c) = c.carrier.toFinset := by
    ext u
    simp [ConjClasses.mem_carrier_iff_mk_eq]
  rw [hset]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : ConjClasses.mk u⁻¹ = c := by
    rw [Set.mem_toFinset, ConjClasses.mem_carrier_iff_mk_eq] at hu
    rw [← hu, ConjClasses.mk_eq_mk_iff_isConj]
    exact (ambiv n u).symm
  rw [avg (fun v => s (first u * second v)) u⁻¹, hu']
  simp only [hs]

end Wr

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_07776_c2.main := Wr.square

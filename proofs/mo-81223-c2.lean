import OMAStatements.S_mo_81223_c2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_81223_c2

theorem OMA.solution : type_of% @OMA.S_mo_81223_c2.main := by
  intro I _ _ L m r mul strict hr root S p q
  have hS : 0 < S := Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
  let t := fun i => 1 / (r i*S)
  have hp (i : I) : 0 < p i := div_pos (hr i) hS
  have ht (i : I) : 0 < t i := div_pos one_pos (mul_pos (hr i) hS)
  have ps : ∑ i, p i = 1 := by
    unfold p
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    exact div_self hS.ne'
  have qs (i : I) : ∑ j, q i j = p i := by
    simp only [q,p,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← root]
    have hi := hr i
    field_simp
  have opt : feasible m p q := ⟨hp,fun i _ => ht i,ps,qs⟩
  let G := fun a x : ℝ => x*L x - (x*L a + x - a)
  have tangent (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
      0 ≤ G a x ∧ (G a x = 0 ↔ x = a) := by
    by_cases h : x = a
    · subst x
      simp [G]
    have ne : a / x ≠ 1 := fun e => h ((div_eq_one_iff_eq hx.ne').mp e).symm
    have u := mul (a/x) x (div_pos ha hx) hx
    rw [div_mul_cancel₀ _ hx.ne'] at u
    have v := mul_lt_mul_of_pos_right (strict _ (div_pos ha hx) ne) hx
    rw [sub_mul,div_mul_cancel₀ _ hx.ne',one_mul] at v
    have pos : 0 < G a x := by
      unfold G
      rw [u]
      linarith
    exact ⟨pos.le,iff_of_false pos.ne' h⟩
  have fit (x : I → ℝ) (y : ∀ i, Fin (m i) → ℝ) (h : feasible m x y) :
      L (1 / S^2) ≤ objective L m x y ∧
      (objective L m x y = L (1 / S^2) ↔ x = p ∧ y = q) := by
    obtain ⟨hx,hy,hs,hb⟩ := h
    let e := fun i => G (p i) (x i) + ∑ j, G (t i) (y i j)
    have terms (i : I) : e i = (x i * L (x i) + ∑ j, y i j * L (y i j)) -
        x i * L (1 / S^2) - 2*x i + 2*p i := by
      have prod : p i * t i = 1 / S^2 := by
        unfold p t
        have hi := hr i
        field_simp
      have sumt : ∑ _ : Fin (m i), t i = p i := qs i
      unfold e G
      rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
        ← Finset.sum_mul,hb,sumt,← prod,mul _ _ (hp i) (ht i)]
      ring
    have total : ∑ i, e i = objective L m x y - L (1 / S^2) := by
      simp only [terms,Finset.sum_add_distrib,Finset.sum_sub_distrib,
        ← Finset.sum_mul,← Finset.mul_sum,hs,ps,objective]
      ring
    have hi (i : I) := tangent _ _ (hp i) (hx i)
    have hj (i : I) (j : Fin (m i)) := tangent _ _ (ht i) (hy i j)
    have hn (i : I) : 0 ≤ ∑ j, G (t i) (y i j) :=
      Finset.sum_nonneg (fun j _ => (hj i j).1)
    have he (i : I) : 0 ≤ e i := add_nonneg (hi i).1 (hn i)
    refine ⟨sub_nonneg.mp (total ▸ (show 0 ≤ ∑ i, e i from Finset.sum_nonneg (fun i _ => he i))),?_⟩
    rw [← sub_eq_zero,← total,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => he i)]
    constructor
    · intro hz
      have hh (i : I) : G (p i) (x i) = 0 ∧ (∑ j, G (t i) (y i j)) = 0 :=
        (add_eq_zero_iff_of_nonneg (hi i).1 (hn i)).mp (hz i (Finset.mem_univ i))
      refine ⟨funext (fun i => (hi i).2.mp (hh i).1),?_⟩
      funext i j
      have tt := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (hj i j).1)).mp (hh i).2
      exact (hj i j).2.mp (tt j (Finset.mem_univ j))
    · rintro ⟨h1,h2⟩ i _
      unfold e
      rw [h1,h2]
      simp [G,q,t]
  exact ⟨opt,(fit p q opt).2.mpr ⟨rfl,rfl⟩,fit⟩

import OMAStatements.S_mo_333085_c2
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_333085_c2 Finset

private theorem boundDegree (N : ℕ) (a b d : ℤ) (ha : 0 < a) (hb : -(N:ℤ) ≤ b)
    (hd : 0 < d*a) (hg : d*(d*a+b) ≤ 2*(N:ℤ)^2 - 2) :
    0 < d ∧ d < 3 * (N:ℤ) := by
  have h : 0 < d := by
    by_contra! hn
    exact (not_le.mpr hd) (mul_nonpos_of_nonpos_of_nonneg hn ha.le)
  refine ⟨h, ?_⟩
  by_contra! h'
  have hda : d ≤ d*a := le_mul_of_one_le_right h.le ha
  have h2 : 2*(N:ℤ) ≤ d*a + b := by linarith
  have h3 : 3*(N:ℤ)*(2*N) ≤ d*(d*a+b) :=
    mul_le_mul h' h2 (by omega) h.le
  nlinarith [sq_nonneg (N:ℤ)]

theorem OMA.solution : type_of% @OMA.S_mo_333085_c2.main := by
  intro S _ D _ I H K B gen pos low
  classical
  have hcount : ∀ N : ℕ, 0 < N → B ≤ N → ∀ G : Finset ℕ,
      (∀ g ∈ G, g ≤ N^2 ∧ ∃ s, passes (I s) (H s) (K s) g) →
      G.card ≤ Fintype.card S * (3*N) := by
    intro N _ hB G hall
    let f : S × ℕ → ℕ := fun p =>
      let x := (p.2 : ℤ) • H p.1
      (I p.1 x (x + K p.1) + 2).toNat / 2
    have hs : Set.SurjOn f (↑((univ : Finset S) ×ˢ range (3*N))) (↑G) := by
      intro g hg
      obtain ⟨hgN, s, C, hC, he⟩ := hall g hg
      obtain ⟨d, rfl⟩ := gen s C
      have hx := he
      simp only [map_smul, LinearMap.smul_apply, map_add, zsmul_eq_mul, Int.cast_id] at hC hx
      have hgZ : (g:ℤ) ≤ (N:ℤ)^2 := by exact_mod_cast hgN
      have hBN : (B:ℤ) ≤ N := by exact_mod_cast hB
      obtain ⟨hd, hdN⟩ := boundDegree N _ _ d (pos s) ((neg_le_neg hBN).trans (low s))
        hC (by rw [mul_add]; linarith only [hx,hgZ])
      refine ⟨(s,d.toNat), mem_product.mpr ⟨mem_univ _, mem_range.mpr (by omega)⟩, ?_⟩
      simp only [f, Int.toNat_of_nonneg hd.le, ← he]
      omega
    simpa [card_product] using card_le_card_of_surjOn f hs
  refine ⟨hcount, ?_⟩
  · intro m
    by_contra! h
    let N := B + m + 3 * Fintype.card S + 1
    have hsmall : 3 * Fintype.card S + 1 ≤ N := by unfold N; omega
    have hbig : m < N := by unfold N; omega
    have hlt : Fintype.card S * (3*N) + m < N^2 := by
      nlinarith [Nat.mul_le_mul_right N hsmall]
    have hc := hcount N (by omega) (by unfold N; omega) (Ioc m (N^2))
      (fun g hg => ⟨(mem_Ioc.mp hg).2, h g (mem_Ioc.mp hg).1⟩)
    rw [Nat.card_Ioc] at hc
    omega

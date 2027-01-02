import OMAStatements.S_arxiv_2604_15189_c2
open OMA.S_arxiv_2604_15189_c2
namespace ExpoTrace
noncomputable section
open Finset

private lemma bounds {P Q i j k l : ℕ} (_hp : 0 < P) (hq : 0 < Q)
    (cop : P.Coprime Q) (lt : i < k) (eq : Q*i+P*j = Q*k+P*l) :
    P ≤ k ∧ Q ≤ j := by
  have hk := Nat.mul_lt_mul_of_pos_left lt hq
  have hj : l < j := by
    by_contra! hl
    have := Nat.mul_le_mul_left P hl
    omega
  have he : Q * (k-i) = P * (j-l) := by rw [Nat.mul_sub, Nat.mul_sub]; omega
  have h₁ : P ∣ k-i := cop.dvd_of_dvd_mul_left ⟨j-l, he⟩
  have h₂ : Q ∣ j-l := cop.symm.dvd_of_dvd_mul_left ⟨k-i, he.symm⟩
  exact ⟨(Nat.le_of_dvd (by omega) h₁).trans (Nat.sub_le _ _),
    (Nat.le_of_dvd (by omega) h₂).trans (Nat.sub_le _ _)⟩

private lemma exponent (p q i j : ℕ) (hq : 0 < q) :
    Real.exp ((p : ℝ) / q) ^ i * Real.exp (((p : ℝ) / q)^3) ^ j =
      Real.exp (((p * (q^2*i+p^2*j) : ℕ) : ℝ) / ((q^3 : ℕ) : ℝ)) := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  have h : (q : ℝ) ≠ 0 := by positivity
  field_simp

private lemma sharp (hi : independence) (g p q : ℕ) (hp : 0 < p)
    (hq : 0 < q) (hc : Nat.Coprime p q) :
    relation g (Real.exp ((p : ℝ) / q)) (Real.exp (((p : ℝ) / q)^3)) ↔
        max (p^2) (q^2) ≤ g := by
  have hP := pow_pos hp 2
  have hQ := pow_pos hq 2
  have cop := (hc.pow_left 2).pow_right 2
  constructor
  · rintro ⟨s,a,hs,ha,hz⟩
    by_contra h
    let m := fun u : ℕ × ℕ => p * (q^2*u.1+p^2*u.2)
    have inj : Set.InjOn m (↑s) := by
      rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl e
      have u : i+j ≤ g := (ha _ hij).1
      have v : k+l ≤ g := (ha _ hkl).1
      have r : q^2*i+p^2*j = q^2*k+p^2*l := Nat.eq_of_mul_eq_mul_left hp e
      rcases lt_trichotomy i k with lt|eq|gt
      · obtain ⟨h₁,h₂⟩ := bounds hP hQ cop lt r
        exact (h (max_le (by omega) (by omega))).elim
      · subst k
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hP (Nat.add_left_cancel r))
      · obtain ⟨h₁,h₂⟩ := bounds hP hQ cop gt r.symm
        exact (h (max_le (by omega) (by omega))).elim
    apply hi (q^3) (pow_pos hq 3) s m a hs inj (fun u hu => (ha u hu).2)
    simpa only [exponent p q _ _ hq, m] using hz
  · intro h
    let a := fun u : ℕ × ℕ => if u.1 = 0 then (-1 : ℤ) else 1
    have ne : (p^2,0) ≠ (0,q^2) := by
      intro e
      exact hP.ne' (congrArg Prod.fst e)
    refine ⟨{(p^2,0),(0,q^2)},a,⟨_,mem_insert_self ..⟩,?_,?_⟩
    · intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl
      · simp [a,hp.ne',(max_le_iff.mp h).1]
      · simp [a,(max_le_iff.mp h).2]
    · rw [sum_pair ne]
      simp only [exponent p q _ _ hq, a, if_neg hP.ne', if_true]
      simp [Nat.mul_comm]

end
end ExpoTrace
open ExpoTrace
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_15189_c2.main := by
  intro hi g
  refine ⟨sharp hi g, ?_⟩
  intro S h
  let f := fun u : ℕ × ℕ => trajectory (((u.1+1 : ℕ) : ℝ) / ((u.2+1 : ℕ) : ℝ))
  let B := Finset.range g.sqrt ×ˢ Finset.range g.sqrt
  classical
  have sub : S ⊆ B.image f := by
    intro v hv
    obtain ⟨⟨p,q,hp,hq,hc,rfl⟩,rel⟩ := h v hv
    have r := (sharp hi g p q hp hq hc).mp rel
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp r
    have u := Nat.le_sqrt'.mpr h₁
    have w := Nat.le_sqrt'.mpr h₂
    refine Finset.mem_image.mpr ⟨(p-1,q-1),?_,?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show p-1 < g.sqrt by omega),
        Finset.mem_range.mpr (show q-1 < g.sqrt by omega)⟩
    · simp only [f, Nat.sub_add_cancel hp, Nat.sub_add_cancel hq]
  have hb : B.card ≤ g := by
    simpa only [B, Finset.card_product, Finset.card_range] using Nat.sqrt_le g
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans hb)

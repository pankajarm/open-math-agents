import OMAStatements.S_arxiv_2207_03926_c2
import Mathlib

namespace PersW
open OMA.S_arxiv_2207_03926_c2

lemma fin_supp {X : Type} [MetricSpace X] {n : ℕ} (x : Fin n → X) (k : ℕ) :
    {p : ℝ × ℝ | mult x k p.1 p.2 ≠ 0}.Finite := by
  let R : Set ℝ := Set.range fun q : Fin n × Fin n => dist (x q.1) (x q.2)
  have hR : R.Finite := Set.finite_range _
  have key : ∀ r, r ∉ R → rips x r = ripsLt x r := by
    intro r hr
    funext s
    apply propext
    exact ⟨fun h i hi j hj => lt_of_le_of_ne (h i hi j hj) fun he => hr ⟨(i, j), he⟩,
      fun h i hi j hj => (h i hi j hj).le⟩
  refine (hR.prod hR).subset ?_
  rintro ⟨b, d⟩ h
  by_contra hc
  rw [Set.mem_prod, not_and_or] at hc
  apply h
  rcases hc with hc | hc
  · simp only [mult, key _ hc]; ring
  · simp only [mult, key _ hc]; ring

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] (f : X → Y) (a e : ℝ) (ha : 0 < a) (he : 0 < e)
    (hf : ∀ u v, dist (f u) (f v) = a * dist u v ^ e)

include ha he hf

lemma mult_eq {n : ℕ} (x : Fin n → X) (k : ℕ) (b d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    mult (fun i => f (x i)) k (a * b ^ e) (a * d ^ e) = mult x k b d := by
  have h1 : ∀ r, 0 < r → rips (fun i => f (x i)) (a * r ^ e) = rips x r := by
    intro r hr
    funext s
    simp only [rips, hf, mul_le_mul_iff_right₀ ha, Real.rpow_le_rpow_iff dist_nonneg hr.le he]
  have h2 : ∀ r, 0 < r → ripsLt (fun i => f (x i)) (a * r ^ e) = ripsLt x r := by
    intro r hr
    funext s
    simp only [ripsLt, hf, mul_lt_mul_iff_right₀ ha, Real.rpow_lt_rpow_iff dist_nonneg hr.le he]
  simp only [mult, h1 b hb, h1 d hd, h2 b hb, h2 d hd]

omit hf in
lemma exists_phi : ∃ F : PosPair → PosPair, Function.Bijective F ∧
    (∀ p, (F p).1 = (a * p.1.1 ^ e, a * p.1.2 ^ e)) ∧ ∀ p, loglog (F p) = Real.log e + loglog p := by
  have pos : ∀ p : PosPair, 0 < p.1.1 ∧ 0 < p.1.2 := fun p => ⟨p.2.1, p.2.1.trans p.2.2⟩
  refine ⟨fun p => ⟨(a * p.1.1 ^ e, a * p.1.2 ^ e), mul_pos ha (Real.rpow_pos_of_pos p.2.1 _),
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow p.2.1.le p.2.2 he) ha⟩, ⟨?_, ?_⟩, fun p => rfl, ?_⟩
  · intro p q h
    have h := Prod.ext_iff.1 (Subtype.ext_iff.1 h)
    have inj : ∀ s t : ℝ, 0 < s → 0 < t → a * s ^ e = a * t ^ e → s = t := by
      intro s t hs ht hst
      exact (Real.rpow_left_inj hs.le ht.le he.ne').1 (mul_left_cancel₀ ha.ne' hst)
    exact Subtype.ext (Prod.ext (inj _ _ (pos p).1 (pos q).1 h.1) (inj _ _ (pos p).2 (pos q).2 h.2))
  · intro q
    have q1 : 0 < q.1.1 / a := div_pos (pos q).1 ha
    have q2 : 0 < q.1.2 / a := div_pos (pos q).2 ha
    refine ⟨⟨((q.1.1 / a) ^ e⁻¹, (q.1.2 / a) ^ e⁻¹), Real.rpow_pos_of_pos q1 _,
      Real.rpow_lt_rpow q1.le (div_lt_div_of_pos_right q.2.2 ha) (inv_pos.2 he)⟩, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · change a * ((q.1.1 / a) ^ e⁻¹) ^ e = q.1.1
      rw [Real.rpow_inv_rpow q1.le he.ne', mul_div_cancel₀ _ ha.ne']
    · change a * ((q.1.2 / a) ^ e⁻¹) ^ e = q.1.2
      rw [Real.rpow_inv_rpow q2.le he.ne', mul_div_cancel₀ _ ha.ne']
  · intro p
    unfold loglog
    change Real.log (Real.log ((a * p.1.2 ^ e) / (a * p.1.1 ^ e))) = _
    have h1 : 1 < p.1.2 / p.1.1 := (one_lt_div (pos p).1).2 p.2.2
    rw [mul_div_mul_left _ _ ha.ne', ← Real.div_rpow (pos p).2.le (pos p).1.le, Real.log_rpow (by linarith),
      Real.log_mul he.ne' (Real.log_pos h1).ne']

lemma law_eq {n : ℕ} (x : Fin n → X) (k : ℕ) (A v : ℝ) : lawL (fun i => f (x i)) k A v = lawL x k A v := by
  classical
  obtain ⟨F, hF, hF1, hF2⟩ := exists_phi a e ha he
  have hm : ∀ p : PosPair, mult (fun i => f (x i)) k (F p).1.1 (F p).1.2 = mult x k p.1.1 p.1.2 := by
    intro p
    rw [hF1]
    exact mult_eq f a e ha he hf x k _ _ p.2.1 (p.2.1.trans p.2.2)
  have hsup : (Function.support fun p : PosPair => (mult x k p.1.1 p.1.2 : ℝ)).Finite := by
    refine Set.Finite.subset ((fin_supp x k).preimage (f := (Subtype.val : PosPair → ℝ × ℝ))
      Subtype.val_injective.injOn) ?_
    intro p hp
    exact fun h => hp (by simp [h])
  have ht : total (fun i => f (x i)) k = total x k := by
    unfold total
    exact (finsum_eq_of_bijective F hF fun p => by rw [hm]).symm
  by_cases h0 : total x k = 0
  · unfold lawL; rw [ht, h0, div_zero, div_zero]
  have hs : (∑ᶠ q : PosPair, (mult (fun i => f (x i)) k q.1.1 q.1.2 : ℝ) * loglog q) =
      total x k * Real.log e + ∑ᶠ q : PosPair, (mult x k q.1.1 q.1.2 : ℝ) * loglog q := by
    rw [← finsum_eq_of_bijective F hF
      (f := fun p : PosPair => (mult x k p.1.1 p.1.2 : ℝ) * Real.log e + (mult x k p.1.1 p.1.2 : ℝ) * loglog p)
      fun p => by rw [hm, hF2, mul_add]]
    rw [finsum_add_distrib, ← finsum_mul']
    · rfl
    · exact hsup
    · exact hsup.subset fun p hp h => hp (by simp [h])
    · exact hsup.subset fun p hp h => hp (by simp [h])
  have hl : ∀ p, ell (fun i => f (x i)) k A (F p) = ell x k A p := by
    intro p
    unfold ell
    rw [hs, ht, hF2]
    field_simp
    ring
  unfold lawL
  rw [ht]
  congr 1
  exact (finsum_eq_of_bijective F hF fun p => by rw [hm, hl]).symm

end PersW

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03926_c2.main := by
  intro X Y _ _ f a e ha he hf n x k
  exact ⟨PersW.fin_supp x k, PersW.mult_eq f a e ha he hf x k, PersW.law_eq f a e ha he hf x k⟩

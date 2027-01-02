import OMAStatements.S_mo_221224_c2
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic.Linarith
open OMA.S_mo_221224_c2
open BoundingSieve Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable (s : BoundingSieve) (L : ℕ)

private lemma normalization (w : ℕ → ℝ) :
    (∑ l ∈ s.prodPrimes.divisors, (μ l : ℝ) * coord s w l) = w 1 := by
  unfold coord
  simp_rw [mul_sum]
  rw [sum_comm]
  have eq (d : ℕ) (hd : d ∈ s.prodPrimes.divisors) :
      (∑ l ∈ s.prodPrimes.divisors, (μ l : ℝ) * (if l ∣ d then s.nu d * w d else 0)) =
      (if d = 1 then 1 else 0 : ℝ) * (s.nu d * w d) := by
    simp_rw [mul_ite_zero, ← sum_filter, ← sum_mul]
    rw [Nat.divisors_filter_dvd_of_dvd prodPrimes_ne_zero (Nat.dvd_of_mem_divisors hd),
      ← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
    simp
  rw [sum_congr rfl eq, sum_eq_single_of_mem 1
    (Nat.mem_divisors.mpr ⟨one_dvd _,prodPrimes_ne_zero⟩)]
  · simp [s.nu_mult.map_one]
  · intro d _ hd
    simp [hd]

private lemma interpolate (y : ℕ → ℝ) (D : Finset ℕ)
    (hd : D ⊆ s.prodPrimes.divisors) :
    ∃ w : ℕ → ℝ, (∀ d ∉ D, w d = 0) ∧ ∀ l ∈ D, coord s w l = y l := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases h : D.Nonempty
    · obtain ⟨a,ha,hmin⟩ := exists_min_image D id h
      obtain ⟨w,hw,hy⟩ := ih (D.erase a) (erase_ssubset ha) ((erase_subset _ _).trans hd)
      have ad := hd ha
      have hnu := nu_ne_zero (Nat.dvd_of_mem_divisors ad)
      let c := (y a - coord s w a) / s.nu a
      let v := fun d => w d + if d = a then c else 0
      have cv (l : ℕ) : coord s v l = coord s w l + if l ∣ a then s.nu a * c else 0 := by
        unfold coord v
        simp_rw [mul_add, ite_add_zero, sum_add_distrib]
        congr 1
        rw [sum_eq_single_of_mem a ad]
        · simp
        · intro d _ hda
          simp [hda]
      refine ⟨v,fun d hn => ?_,fun l hl => ?_⟩
      · have he : d ≠ a := by rintro rfl; exact hn ha
        simp [v,he,hw d (fun h' => hn (mem_erase.mp h').2)]
      · rw [cv]
        by_cases he : l = a
        · subst l
          rw [if_pos (dvd_refl _), show s.nu a * c = y a - coord s w a from
            mul_div_cancel₀ _ hnu]
          ring
        · have hx : ¬ l ∣ a := fun hv => he (le_antisymm
            (Nat.le_of_dvd (Nat.pos_of_mem_divisors ad) hv) (hmin l hl))
          rw [if_neg hx,add_zero,hy l (mem_erase.mpr ⟨he,hl⟩)]
    · exact ⟨0,fun _ _ => rfl,fun l hl => (h ⟨l,hl⟩).elim⟩

private lemma high (w : ℕ → ℝ) (hw : ∀ d > L, w d = 0) (l : ℕ) (hl : L < l) :
    coord s w l = 0 := by
  apply sum_eq_zero
  intro d hd
  split_ifs with hv
  · rw [hw d (hl.trans_le (Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) hv)),mul_zero]
  · rfl

theorem OMA.solution : type_of% @OMA.S_mo_221224_c2.main := by
  intro s L hL
  have hG : 0 < mass s L := by
    apply sum_pos'
    · intro d hd
      split_ifs
      · exact (selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
      · exact le_rfl
    · exact ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,prodPrimes_ne_zero⟩,
        by rw [if_pos hL]; exact selbergTerms_pos (one_dvd _)⟩
  let D := s.prodPrimes.divisors.filter (· ≤ L)
  let y := fun l => (μ l : ℝ) * s.selbergTerms l * (mass s L)⁻¹
  obtain ⟨w,hw,hy⟩ := interpolate s y D (filter_subset _ _)
  have supp : ∀ d > L, w d = 0 := fun d hd => hw d (fun hm =>
    hd.not_ge (mem_filter.mp hm).2)
  have unit : w 1 = 1 := by
    rw [← normalization s w]
    calc
      _ = mass s L * (mass s L)⁻¹ := by
        conv_rhs => lhs; unfold mass
        rw [sum_mul]
        apply sum_congr rfl
        intro l hl
        split_ifs with h
        · rw [hy l (mem_filter.mpr ⟨hl,h⟩)]
          have hm : (μ l : ℝ)^2 = 1 := by
            exact_mod_cast moebius_sq_eq_one_of_squarefree (squarefree_of_mem_divisors_prodPrimes hl)
          unfold y
          rw [← mul_assoc,← mul_assoc,← sq,hm,one_mul]
        · rw [high s L w supp l (lt_of_not_ge h),mul_zero,zero_mul]
      _ = 1 := mul_inv_cancel₀ hG.ne'
  have mixed (v : ℕ → ℝ) (hv : feasible L v) :
      (∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ * coord s w l * coord s v l) =
        (mass s L)⁻¹ := by
    calc
      _ = (∑ l ∈ s.prodPrimes.divisors, (μ l : ℝ) * coord s v l) * (mass s L)⁻¹ := by
        rw [sum_mul]
        apply sum_congr rfl
        intro l hl
        by_cases h : l ≤ L
        · rw [hy l (mem_filter.mpr ⟨hl,h⟩)]
          have ht := (selbergTerms_pos (Nat.dvd_of_mem_divisors hl)).ne'
          unfold y
          field_simp
        · simp [high s L v hv.2 l (lt_of_not_ge h)]
      _ = _ := by rw [normalization,hv.1,one_mul]
  have opt : s.mainSum (lambdaSquared w) = (mass s L)⁻¹ := by
    rw [mainSum_lambdaSquared_eq_sum_mul_sum_sq]
    simpa only [coord,sq,mul_assoc] using mixed w ⟨unit,supp⟩
  have bound := s.siftedSum_le_mainSum_errSum_of_upperMoebius _
    (upperMoebius_lambdaSquared w unit)
  rw [opt] at bound
  refine ⟨hG,w,⟨unit,supp⟩,opt,bound,?_⟩
  intro v hv
  have ex : s.mainSum (lambdaSquared v) = (mass s L)⁻¹ +
      ∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ * (coord s v l - coord s w l)^2 := by
    rw [mainSum_lambdaSquared_eq_sum_mul_sum_sq]
    have idn : (mass s L)⁻¹ = 2 *
        (∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ * coord s w l * coord s v l) -
        (∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ * coord s w l * coord s w l) := by
      rw [mixed v hv,mixed w ⟨unit,supp⟩]
      ring
    rw [idn,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro l hl
    unfold coord
    ring
  refine ⟨?_,ex⟩
  rw [ex]
  exact le_add_of_nonneg_right (sum_nonneg fun l hl => mul_nonneg
    (inv_nonneg.mpr (selbergTerms_pos (Nat.dvd_of_mem_divisors hl)).le) (sq_nonneg _))

import OMAStatements.S_arxiv_2409_02024_c2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_arxiv_2409_02024_c2 MeasureTheory
noncomputable section

private lemma mismatch (r : ℝ) (hr : 0 < r) :
    ¬ ∃ c : ℝ,
      leading r (1/2) (1/2) = c * printed61 r (1/2) ∧
      leading r (1/2) (1/3) = c * printed61 r (1/3) := by
  rintro ⟨c,h,k⟩
  have bad : printed61 r (1/2) * leading r (1/2) (1/3) -
      printed61 r (1/3) * leading r (1/2) (1/2) = (23*r+5)/288 := by
    unfold printed61 leading
    ring
  rw [h,k] at bad
  linarith

private def Y (q y : ℝ) := speed q / (pole q-y)
private def coeff (r b q : ℝ) := ((r+2*b)*pole q+r)/speed q
private def A (n L K v : ℝ) := 2*n*L - (2*n+K)*v - v^2

variable {q : ℝ}

private lemma pole_gt (hq : 0 < q) (ht : q < 1) : 1 < pole q := by
  rw [pole,lt_div_iff₀ (by positivity)]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ht.ne)]

private lemma sp (hq : 0 < q) (ht : q < 1) : 0 < speed q :=
  div_pos (by nlinarith) (by positivity)

private lemma relation (hq : 0 < q) : (pole q)^2 - (speed q)^2 = 1 := by
  unfold pole speed
  field_simp
  ring

private lemma therm (hq : 0 < q) (ht : q < 1) (r b : ℝ) :
    2*leading r b q = r+2*b - coeff r b q := by
  have h := sub_pos.mpr ht
  have h' : 0 < 1-q^2 := by nlinarith
  unfold leading coeff speed pole
  field_simp
  ring

private lemma trace_one (hq : 0 < q) (ht : q < 1) {x : ℝ} (hx : x < 1) :
    2*q*(x-q)/(1-2*q*x+q^2) = Y q x - 1 := by
  have d : 0 < pole q - x := by linarith [pole_gt hq ht]
  have e : 1-2*q*x+q^2 = 2*q*(pole q-x) := by
    unfold pole
    field_simp
    ring
  have f : speed q = pole q - q := by
    unfold pole speed
    field_simp
    ring
  rw [e,Y,f]
  field_simp
  ring

private lemma boundary (hq : 0 < q) (ht : q < 1) {x : ℝ} (hx : -1 < x ∧ x < 1) (r b : ℝ) :
    fieldTerm q x * (-(r+b)/(1-x)+b/(1+x)) = r+2*b - coeff r b q * Y q x := by
  have d : 0 < pole q-x := by linarith [pole_gt hq ht,hx.2]
  have l : 0 < 1-x := by linarith [hx.2]
  have a : 0 < 1+x := by linarith [hx.1]
  have s := sp hq ht
  unfold fieldTerm coeff Y
  field_simp
  ring

private lemma difference (hq : 0 < q) (ht : q < 1) {x y : ℝ}
    (hx : x < 1) (hy : y < 1) (hne : x ≠ y) :
    fieldTerm q x * (x-y)⁻¹ + fieldTerm q y * (y-x)⁻¹ = 1 - Y q x * Y q y := by
  have dx : 0 < pole q-x := by linarith [pole_gt hq ht]
  have dy : 0 < pole q-y := by linarith [pole_gt hq ht]
  have d := sub_ne_zero.mpr hne
  rw [← neg_sub x y,inv_neg]
  unfold fieldTerm Y
  field_simp
  have h := relation hq
  grind

private lemma repulsion {n : ℕ} (hq : 0 < q) (ht : q < 1) {x : Cube n} (hx : interior x) :
    (∑ i, (1 - (speed q)^2/(pole q-x i)^2 +
      fieldTerm q (x i) * (2 * ∑ j, (x i-x j)⁻¹))) =
    (n:ℝ)^2 - (∑ i, Y q (x i))^2 := by
  let g (i j : Fin n) := fieldTerm q (x i) * (x i - x j)⁻¹
  let d (i : Fin n) := 1 - (speed q)^2/(pole q-x i)^2
  have pair (i j : Fin n) :
      g i j + g j i + (if j = i then d i else 0) = 1 - Y q (x i) * Y q (x j) := by
    by_cases e : j = i
    · subst j
      simp [g,d,Y,← sq,div_pow]
    · rw [if_neg e,add_zero]
      exact difference hq ht (hx.2 i).2 (hx.2 j).2 (hx.1.ne (Ne.symm e))
  have flip : (∑ i, ∑ j, g j i) = ∑ i, ∑ j, g i j := Finset.sum_comm
  calc
    _ = ∑ i, ∑ j, (g i j + g j i + (if j = i then d i else 0)) := by
      simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      rw [flip]
      simp only [g,d,← Finset.mul_sum,mul_left_comm (fieldTerm q _) 2]
      ring
    _ = _ := by
      simp only [pair,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

private lemma trace_eq {n : ℕ} (hq : 0 < q) (ht : q < 1) {x : Cube n} (hx : interior x) :
    obs q x = (∑ i, Y q (x i)) - n := by
  simp only [obs,fun i => trace_one hq ht (hx.2 i).2,Finset.sum_sub_distrib]
  simp

private lemma master {n : ℕ} (hq : 0 < q) (ht : q < 1) {x : Cube n} (hx : interior x)
    (r b : ℝ) :
    divergence r b q x = A n (leading r b q) (coeff r b q) (obs q x) := by
  have part (i : Fin n) :
      1 - (speed q)^2/(pole q-x i)^2 + fieldTerm q (x i) * logDensityDeriv r b x i =
      (1 - (speed q)^2/(pole q-x i)^2 + fieldTerm q (x i) * (2 * ∑ j, (x i-x j)⁻¹)) +
      (r+2*b - coeff r b q * Y q (x i)) := by
    rw [logDensityDeriv,mul_add,boundary hq ht (hx.2 i)]
    ring
  unfold divergence
  simp only [part]
  rw [Finset.sum_add_distrib,repulsion hq ht hx,Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum,trace_eq hq ht hx]
  unfold A
  linear_combination -(n:ℝ) * therm hq ht r b

private def alpha (q : ℝ) := speed q / (pole q+1)
private def beta (q : ℝ) := (1/(pole q-1)) * (speed q / (pole q-1)^2)

private lemma point_bounds {n : ℕ} (hq : 0 < q) (ht : q < 1) {x : Cube n} (hx : interior x) :
    n * (alpha q - 1) ≤ obs q x ∧ correction q x ≤ n * beta q := by
  have h := pole_gt hq ht
  have s := sp hq ht
  constructor
  · rw [trace_eq hq ht hx,mul_sub,mul_one]
    apply sub_le_sub _ le_rfl
    calc
      _ = ∑ _i : Fin n, alpha q := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        exact div_le_div_of_nonneg_left s.le (by linarith [(hx.2 i).2]) (by linarith [(hx.2 i).1])
  · unfold correction
    calc
      _ ≤ ∑ _i : Fin n, beta q := by
        apply Finset.sum_le_sum
        intro i _
        have l : 0 < pole q - 1 := by linarith
        have d : pole q - 1 ≤ pole q - x i := by linarith [(hx.2 i).2]
        unfold fieldTerm beta
        apply mul_le_mul _ _ (div_nonneg s.le (sq_nonneg _)) (by positivity)
        · exact (div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (l.le.trans d)).trans
            (one_div_le_one_div_of_le l d)
        · exact div_le_div_of_nonneg_left s.le (by positivity) (by nlinarith)
      _ = _ := by simp

private lemma estimate {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T D J : X → ℝ} {n L K a b : ℝ} (hn : 0 < n) (ha : 0 < a)
    (hsize : |K| + |L| ≤ n*a)
    (point : ∀ᵐ x ∂μ, (D x = A n L K (T x)) ∧ n*(a-1) ≤ T x ∧ J x ≤ n*b)
    (it : Integrable T μ) (idv : Integrable D μ) (hd : (∫ x, D x ∂μ) = 0)
    (iw : Integrable (fun x => T x * D x + J x) μ)
    (hw : (∫ x, T x * D x + J x ∂μ) = 0) :
    n * |(∫ x, T x ∂μ) - L| ≤ |K*L + L^2| + b/a := by
  let m := ∫ x, T x ∂μ
  have hm : n*(a-1) ≤ m := by
    have hl := integral_mono_ae (integrable_const (μ := μ) (n*(a-1))) it
      (point.mono (fun _ h => h.2.1))
    simpa [m] using hl
  let F : X → ℝ := fun x =>
    A n L K m - D x - (2*n+K+2*m)*(T x-m)
  have it' : Integrable (fun x => T x - m) μ := it.sub (integrable_const m)
  have ht' : (∫ x, T x - m ∂μ) = 0 := by
    rw [integral_sub it (integrable_const m)]
    simp [m]
  have iF : Integrable F μ :=
    ((integrable_const _).sub idv).sub (it'.const_mul _)
  have hF : (∫ x, F x ∂μ) = A n L K m := by
    unfold F
    have i0 : Integrable (fun x => A n L K m - D x) μ := (integrable_const _).sub idv
    rw [integral_sub i0 (it'.const_mul _),
      integral_sub (integrable_const _) idv,integral_const_mul,ht',hd]
    simp
  have hFs : ∀ᵐ x ∂μ, F x = (T x - m)^2 := by
    apply point.mono
    intro x h
    dsimp only [F]
    rw [h.1]
    unfold A
    ring
  have h0 : 0 ≤ A n L K m := by
    rw [← hF]
    exact integral_nonneg_of_ae (hFs.mono (fun x h => h.symm ▸ sq_nonneg (T x-m)))
  let G : X → ℝ := fun x =>
    n*b - (T x * D x + J x - m * D x) + A n L K m * (T x-m)
  have iG : Integrable G μ :=
    ((integrable_const _).sub (iw.sub (idv.const_mul m))).add (it'.const_mul _)
  have hG : (∫ x, G x ∂μ) = n*b := by
    unfold G
    have i1 : Integrable (fun x => T x * D x + J x - m * D x) μ :=
      iw.sub (idv.const_mul m)
    have i2 : Integrable (fun x => n*b - (T x * D x + J x - m * D x)) μ :=
      (integrable_const _).sub i1
    rw [integral_add i2 (it'.const_mul _),
      integral_sub (integrable_const _) i1,
      integral_sub iw (idv.const_mul m),integral_const_mul m,integral_const_mul (A n L K m),ht',hd,hw]
    simp
  have hcomp : ∀ᵐ x ∂μ, n*a * F x ≤ G x := by
    apply (point.and hFs).mono
    rintro x ⟨⟨hD,hT,hJ⟩,hSq⟩
    have hmul : n*a ≤ 2*n+K+T x+m := by
      linarith only [hm,hT,hsize,neg_le_abs K,abs_nonneg L]
    rw [hSq]
    calc
      _ ≤ (2*n+K+T x+m)*(T x-m)^2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
      _ ≤ n*b - J x + (2*n+K+T x+m)*(T x-m)^2 := le_add_of_nonneg_left (sub_nonneg.mpr hJ)
      _ = _ := by
        dsimp only [G]
        rw [hD]
        unfold A
        ring
  have hb : A n L K m ≤ b/a := by
    have h := integral_mono_ae (iF.const_mul (n*a)) iG hcomp
    rw [integral_const_mul,hF,hG,mul_assoc] at h
    apply (le_div_iff₀ ha).mpr
    rw [mul_comm]
    exact le_of_mul_le_mul_left h hn
  have hl : n ≤ 2*n+K+m+L := by
    linarith only [hm,hsize,neg_le_abs K,neg_le_abs L]
  have ident : (2*n+K+m+L)*(m-L) = -(K*L+L^2 + A n L K m) := by unfold A; ring
  change n * |m-L| ≤ _
  calc
    _ ≤ |2*n+K+m+L| * |m-L| :=
      mul_le_mul_of_nonneg_right (hl.trans (le_abs_self _)) (abs_nonneg _)
    _ = |K*L+L^2 + A n L K m| := by rw [← abs_mul,ident,abs_neg]
    _ ≤ _ := by
      have h := abs_add_le (K*L + L^2) (A n L K m)
      rw [abs_of_nonneg h0] at h
      exact h.trans (add_le_add_right hb _)

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_02024_c2.main := by
  intro r hr
  refine ⟨?_,mismatch r hr⟩
  intro b q _ hq ht
  have hp := pole_gt hq ht
  have hs := sp hq ht
  have ha : 0 < alpha q := div_pos hs (by linarith)
  have hb : 0 < beta q := by
    have h : 0 < pole q-1 := by linarith
    unfold beta
    positivity
  let K := coeff r b q
  let L := leading r b q
  obtain ⟨N,hN⟩ := exists_nat_gt ((|K|+|L|)/alpha q)
  refine ⟨|K*L + L^2| + beta q / alpha q,N,by positivity,?_⟩
  intro n hn μ hpr hJ
  let := hpr
  have hsize := (div_lt_iff₀ ha).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hn' : 0 < (n:ℝ) :=
    (div_nonneg (by positivity) ha.le).trans_lt (hN.trans_le (Nat.cast_le.mpr hn))
  rcases hJ with ⟨hx,it,idv,hd,iw,hw⟩
  apply estimate (J := correction q) hn' ha hsize.le _ it idv hd iw hw
  exact hx.mono fun _ h => ⟨master hq ht h r b,point_bounds hq ht h⟩

end

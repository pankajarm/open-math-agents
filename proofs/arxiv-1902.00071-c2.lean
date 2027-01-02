import OMAStatements.S_arxiv_1902_00071_c2

open OMA.S_arxiv_1902_00071_c2
open scoped InnerProductSpace
noncomputable section

namespace LooplessCalculation
variable {n b : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ L V : ℝ}

private def noise (b : ℕ) (v : Fin n → E) (s : Finset (Fin n)) := ∑ i, weight b s i • v i

private def delta (D : Gradients E n μ L V) (x w : E) (i : Fin n) :=
  D.g i x - D.g i w - (D.G x - D.G w)

private lemma centered (D : Gradients E n μ L V) (x w : E) :
    ∑ i, delta D x w i = 0 := by
  unfold delta
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,D.mean,D.mean,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,smul_sub,sub_self]

private lemma errorNoise (D : Gradients E n μ L V) (x w : E) (hb : 0 < b)
    (s : Finset (Fin n)) (hs : s.card = b) :
    estimate D b x w s - D.G x = noise b (delta D x w) s := by
  have key : ∀ i, weight b s i • delta D x w i =
      if i ∈ s then (b : ℝ)⁻¹ • delta D x w i else 0 := by
    intro i
    unfold weight
    split <;> simp
  have h : (b : ℝ) ≠ 0 := by positivity
  unfold noise
  simp_rw [key]
  rw [← Finset.sum_filter,show Finset.univ.filter (fun i => i ∈ s) = s by ext; simp,
    ← Finset.smul_sum]
  unfold estimate delta
  conv_rhs => rw [Finset.sum_sub_distrib,Finset.sum_const,hs,← Nat.cast_smul_eq_nsmul ℝ,
    smul_sub,inv_smul_smul₀ h]
  abel

private lemma expectInner (S : Sampling n b) (v : Fin n → E)
    (hv : ∑ i, v i = 0) (x : E) : avg S (fun s => ⟪x,noise b v s⟫_ℝ) = 0 := by
  unfold avg noise
  simp only [inner_sum,real_inner_smul_right,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,S.first]
  rw [← Finset.mul_sum,← inner_sum,hv,inner_zero_right,mul_zero]

private lemma variance (S : Sampling n b) (v : Fin n → E) (hv : ∑ i, v i = 0) :
    avg S (fun s => ‖noise b v s‖^2) =
      (((n : ℝ)-b) / (b*n*((n : ℝ)-1))) * ∑ i, ‖v i‖^2 := by
  unfold avg noise
  simp only [← real_inner_self_eq_norm_sq,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have key (j : Fin n) :
      (∑ s, S.p s * (weight b s i * (weight b s j * ⟪v j,v i⟫_ℝ))) =
        (((b : ℝ)-1) / (b*n*((n : ℝ)-1)) +
          (if i = j then ((n : ℝ)-b) / (b*n*((n : ℝ)-1)) else 0)) * ⟪v j,v i⟫_ℝ := by
    rw [← S.second,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [key,add_mul,ite_mul,zero_mul]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← sum_inner,hv,inner_zero_left]
  simp


private lemma avgCongr (S : Sampling n b) {f g : Finset (Fin n) → ℝ}
    (h : ∀ s, s.card = b → f s = g s) : avg S f = avg S g := by
  apply Finset.sum_congr rfl
  intro s _
  by_cases he : S.p s = 0
  · simp [he]
  rw [h s (S.support s he)]

private lemma avgAdd (S : Sampling n b) (f g : Finset (Fin n) → ℝ) :
    avg S (fun s => f s + g s) = avg S f + avg S g := by
  simp [avg,mul_add,Finset.sum_add_distrib]

private lemma avgConst (S : Sampling n b) (c : ℝ) :
    avg S (fun _ => c) = c := by rw [avg,← Finset.sum_mul,S.total,one_mul]

private lemma avgScale (S : Sampling n b) (c : ℝ) (f : Finset (Fin n) → ℝ) :
    avg S (fun s => c * f s) = c * avg S f := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma varianceFormula (D : Gradients E n μ L V) (S : Sampling n b)
    (hb : 0 < b) (x w : E) :
    avg S (fun s => ‖estimate D b x w s - D.G x‖^2) =
      (((n : ℝ)-b) / (b*n*((n : ℝ)-1))) * ∑ i, ‖delta D x w i‖^2 := by
  rw [← variance S _ (centered D x w)]
  exact avgCongr S fun s hs => by rw [errorNoise D x w hb s hs]

private lemma expectedNext (D : Gradients E n μ L V) (S : Sampling n b)
    (hb : 0 < b) (α : ℝ) (x w : E) :
    avg S (fun s => ‖x - α • estimate D b x w s‖^2) =
      ‖x - α • D.G x‖^2 +
      α^2 * ((((n : ℝ)-b) / (b*n*((n : ℝ)-1))) * ∑ i, ‖delta D x w i‖^2) := by
  let z := x - α • D.G x
  let v := delta D x w
  have hv : ∑ i, v i = 0 := centered D x w
  calc
    _ = avg S (fun s => (‖z‖^2 + (-2*α) * ⟪z,noise b v s⟫_ℝ) + α^2 * ‖noise b v s‖^2) := by
      apply avgCongr S
      intro s hs
      have hu : x - α • estimate D b x w s = z - α • noise b v s := by
        unfold z v
        rw [← errorNoise D x w hb s hs,smul_sub]
        abel
      rw [hu,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      ring
    _ = _ := by
      rw [avgAdd,avgAdd,avgConst,avgScale,avgScale,expectInner S v hv,variance S v hv,
        mul_zero,add_zero]

private lemma nextBound (D : Gradients E n μ L V) (S : Sampling n b)
    (hn : 1 < (n : ℝ)) (hb : 0 < b) (hbn : (b : ℝ) ≤ n)
    (hv : 0 ≤ V) (α : ℝ) (ha : 0 < α) (x w : E) :
    avg S (fun s => ‖x - α • estimate D b x w s‖^2) ≤
      (1 - 2*α*μ + α^2*L^2)*‖x‖^2 +
      α^2 * ((((n : ℝ)-b)*V/b) * (2*‖x‖^2+2*‖w‖^2)) := by
  have hn' : 0 < (n : ℝ)-1 := by linarith
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hp : 0 < (n : ℝ) := by linarith
  rw [expectedNext D S hb]
  apply add_le_add
  · rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    linarith only [mul_le_mul_of_nonneg_left (D.coercive x) ha.le,
      mul_le_mul_of_nonneg_left (D.growth x) (sq_nonneg α)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg α)
  have h := sub_nonneg.mpr hbn
  have hd : ‖x-w‖^2 ≤ 2*‖x‖^2 + 2*‖w‖^2 := by
    nlinarith [norm_sub_le x w,norm_nonneg (x-w),sq_nonneg (‖x‖-‖w‖)]
  calc
    _ ≤ (((n : ℝ)-b) / (b*n*((n : ℝ)-1))) *
        (n * ((n : ℝ)-1) * V * ‖x-w‖^2) :=
      mul_le_mul_of_nonneg_left (D.scatter x w) (by positivity)
    _ = (((n : ℝ)-b)*V/b) * ‖x-w‖^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

private lemma parameters {N B : ℝ} (hn : 0 < N) (hb : 0 < B) (hbn : B ≤ N)
    (hm : 0 < μ) (hl : μ ≤ L) (hv : L^2 ≤ 2*V) :
    let α := step N B μ L V
    0 < α ∧ α * μ ≤ refresh N B / 2 ∧ α * L^2 ≤ μ/4 ∧
    α * ((N-B)*V/B) ≤ μ/8 ∧ (2*B + N*refresh N B) / (α*μ) = budget N B μ L V := by
  have hp : 0 < L := lt_of_lt_of_le hm hl
  have h1 : 4*B*L^2 ≤ scale N B L V := le_max_left _ _
  have h2 : 8*(N-B)*V ≤ scale N B L V := le_max_right _ _
  have h3 : 2*N*μ^2 ≤ scale N B L V := by
    have hs : μ^2 ≤ L^2 := by nlinarith
    linarith only [h1,h2,mul_le_mul_of_nonneg_left hs hn.le,
      mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hbn)]
  have hs : 0 < scale N B L V := lt_of_lt_of_le (by positivity) h1
  dsimp only [step,refresh,budget]
  refine ⟨by positivity,?_,?_,?_,?_⟩
  · field_simp
    linarith only [h3]
  · field_simp
    linarith only [h1]
  · field_simp
    linarith only [h2]
  · field_simp
    ring

private lemma drift {α p ν X W : ℝ} (hm : 0 < μ) (ha : 0 < α) (hp : 0 < p)
    (hx : 0 ≤ X) (hw : 0 ≤ W) (ha1 : α*μ ≤ p/2)
    (ha2 : α*L^2 ≤ μ/4) (ha3 : α*ν ≤ μ/8) :
    (1-2*α*μ + α^2*L^2)*X + α^2*(ν*(2*X+2*W)) +
    (α*μ/(2*p))*((1-p)*W + p*X) ≤ (1-α*μ)*(X + (α*μ/(2*p))*W) := by
  let c := α*μ/(2*p)
  have hc : 0 ≤ c := by unfold c; positivity
  have hcp : c*p = α*μ/2 := by unfold c; field_simp
  have xcoef : 1-2*α*μ + α^2*L^2 + 2*α^2*ν + c*p ≤ 1-α*μ := by
    linarith only [hcp,mul_le_mul_of_nonneg_left ha2 ha.le,mul_le_mul_of_nonneg_left ha3 ha.le]
  have wcoef : 2*α^2*ν + c*(1-p) ≤ c*(1-α*μ) := by
    linarith only [hcp,mul_le_mul_of_nonneg_left ha1 hc,mul_le_mul_of_nonneg_left ha3 ha.le]
  change _ + c * _ ≤ _ * (X + c*W)
  linarith only [mul_le_mul_of_nonneg_right xcoef hx,mul_le_mul_of_nonneg_right wcoef hw]

private lemma iterateBound (D : Gradients E n μ L V) (S : Sampling n b)
    (hn : 1 < (n : ℝ)) (hb : 0 < b) (hbn : (b : ℝ) ≤ n)
    (hv : 0 ≤ V) (hm : 0 < μ) (α : ℝ) (ha : 0 < α)
    (ha1 : α*μ ≤ refresh n b / 2) (ha2 : α*L^2 ≤ μ/4)
    (ha3 : α*((n-b)*V/b) ≤ μ/8) :
    ∀ k x w, expected D S α k x w ≤ (1 - α*μ)^k * energy n b μ α x w := by
  let p := refresh n b
  let c := α*μ/(2*p)
  have hn0 : 0 < (n : ℝ) := by linarith
  have hp : 0 < p := by unfold p refresh; positivity
  have hp1 : p ≤ 1 := (div_le_one hn0).mpr hbn
  have hdec : 0 ≤ 1-α*μ := by change α*μ ≤ p/2 at ha1; linarith
  intro k
  induction k with
  | zero => intro x w; simp [expected]
  | succ k ih =>
    intro x w
    let y := fun s => x - α • estimate D b x w s
    have hpow := pow_nonneg hdec k
    calc
      _ ≤ avg S (fun s => (1-α*μ)^k * (‖y s‖^2 + c*((1-p)*‖w‖^2 + p*‖x‖^2))) := by
        rw [expected]
        apply Finset.sum_le_sum
        intro s _
        apply mul_le_mul_of_nonneg_left _ (S.pos s)
        change (1-p)*expected D S α k (y s) w + p*expected D S α k (y s) x ≤ _
        have a := mul_le_mul_of_nonneg_left (ih (y s) w) (sub_nonneg.mpr hp1)
        have b' := mul_le_mul_of_nonneg_left (ih (y s) x) hp.le
        refine (add_le_add a b').trans ?_
        unfold c p energy
        exact le_of_eq (by ring)
      _ = (1-α*μ)^k * (avg S (fun s => ‖y s‖^2) + c*((1-p)*‖w‖^2 + p*‖x‖^2)) := by
        rw [avgScale,avgAdd,avgConst]
      _ ≤ _ := by
        conv_rhs => rw [pow_succ,mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hpow
        refine (add_le_add (nextBound D S hn hb hbn hv α ha x w) (le_refl _)).trans ?_
        exact drift hm ha hp (sq_nonneg ‖x‖) (sq_nonneg ‖w‖) ha1 ha2 ha3

private lemma complexity {c u t : ℝ} (k : ℕ) (hc : 0 < c) (hu : 0 < u)
    (hu1 : u ≤ 1) (h : c / u * t ≤ c * (k : ℝ)) :
    (1-u)^k ≤ Real.exp (-t) := by
  rw [div_mul_eq_mul_div,div_le_iff₀ hu, mul_assoc] at h
  have ht := le_of_mul_le_mul_left h hc
  calc
    _ ≤ Real.exp (-u)^k :=
      pow_le_pow_left₀ (sub_nonneg.mpr hu1) (by linarith [Real.add_one_le_exp (-u)]) k
    _ ≤ _ := by rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; linarith

end LooplessCalculation

open LooplessCalculation in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_00071_c2.main := by
  intro n μ L V hn hm hl hv
  have hn2 : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hl0 : 0 < L := lt_of_lt_of_le hm hl
  have hv0 : 0 < V := by linarith [sq_pos_of_pos hl0]
  have hden : 0 < L^2 + 2 * V := by positivity
  have left (B : ℝ) (h : B ≤ threshold n L V) : scale n B L V = 8 * (n-B) * V := by
    apply max_eq_right
    linarith only [(le_div_iff₀ hden).mp h]
  have right (B : ℝ) (h : threshold n L V ≤ B) : scale n B L V = 4 * B * L^2 := by
    apply max_eq_left
    linarith only [(div_le_iff₀ hden).mp h]
  refine ⟨⟨(le_div_iff₀ hden).mpr ?_,(div_lt_iff₀ hden).mpr ?_⟩,?_,?_,?_⟩
  · linarith only [hv,mul_le_mul_of_nonneg_right hn2 hv0.le]
  · linarith only [mul_pos hn0 (sq_pos_of_pos hl0)]
  · intro B C hbc hct
    unfold budget
    rw [left C hct,left B (hbc.le.trans hct)]
    exact div_lt_div_of_pos_right (by linarith only [mul_lt_mul_of_pos_right hbc hv0]) (sq_pos_of_pos hm)
  · intro B C hbt hbc
    unfold budget
    rw [right B hbt,right C (hbt.trans hbc.le)]
    exact div_lt_div_of_pos_right
      (by linarith only [mul_lt_mul_of_pos_right hbc (sq_pos_of_pos hl0)]) (sq_pos_of_pos hm)
  · intro E _ _ b hb hbn D S
    let α := step n b μ L V
    have hb0 : 0 < (b : ℝ) := by exact_mod_cast hb
    have hbn' : (b : ℝ) ≤ n := by exact_mod_cast hbn
    obtain ⟨ha,h1,h2,h3,work⟩ := parameters hn0 hb0 hbn' hm hl hv
    have iter := iterateBound D S (by linarith) hb hbn' hv0.le hm α ha h1 h2 h3
    refine ⟨varianceFormula D S hb,⟨ha,work⟩,iter,?_⟩
    intro k t h x w
    rw [← work] at h
    have hr : 0 < refresh n b := div_pos hb0 hn0
    have hr1 : refresh n b ≤ 1 := (div_le_one hn0).mpr hbn'
    have bound := complexity k (by positivity) (mul_pos ha hm) (by linarith only [h1,hr1]) h
    refine (iter k x w).trans (mul_le_mul_of_nonneg_right bound ?_)
    unfold energy
    positivity
end

import OMAStatements.S_mo_195535_c2

open OMA.S_mo_195535_c2 Filter Topology
noncomputable section

private lemma singleContact {t z : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hz : |z| ≤ t/2) :
    Real.exp z ≤ (1+z)*Real.exp (t^2/8+t^3) := by
  have hb := (abs_le.mp hz).1
  have he := (abs_le.mp (Real.exp_bound (x:=z) (by linarith) (n:=3) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hz₂ := sq_le_sq.mpr (show |z| ≤ |t/2| by rwa [abs_of_nonneg (by positivity : 0 ≤ t/2)])
  have hz₃ := pow_le_pow_left₀ (abs_nonneg z) hz 3
  have hz₄ : t^4 ≤ t^3 := by
    rw [pow_succ t 3]
    exact mul_le_of_le_one_right (by positivity) ht'
  have hx := mul_le_mul_of_nonneg_right hb (show 0 ≤ t^2/8+t^3 by positivity)
  have hy := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t^2/8+t^3))
    (show 0 ≤ 1+z by linarith)
  nlinarith only [he,hz₂,hz₃,hz₄,hx,hy,show 0 ≤ t^3 by positivity]

private def test (S : Stack) (t : ℝ) (i : Fin S.n) (y : ℝ) :=
  Real.exp (t*S.x i - (t^2/8+t^3)*(S.h i:ℝ)) * (1+t*(y-S.x i))

private lemma touch (S : Stack) (t : ℝ) (i : Fin S.n) (y : ℝ) :
    test S t i y ≤ Real.exp (t*y - (t^2/8+t^3)*(S.h i:ℝ)) := by
  rw [show t*y - (t^2/8+t^3)*(S.h i:ℝ) =
    (t*S.x i - (t^2/8+t^3)*(S.h i:ℝ)) + t*(y-S.x i) by ring, Real.exp_add]
  unfold test
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [add_comm]
  exact Real.add_one_le_exp _

private lemma gapBd (S : Stack) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (e : Fin S.m) :
    gap S (test S t) e ≤ gap S (fun _ _ => 1) e := by
  have hu := touch S t (S.top e) (S.z e)
  unfold gap
  cases hb : S.bot e with
  | none =>
    obtain ⟨h₀,_,hz⟩ := S.table e hb
    simp only [Option.elim_none,sub_zero]
    apply hu.trans
    simpa [h₀] using (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht hz))
  | some i =>
    obtain ⟨hi,_,hz⟩ := S.below e i hb
    simp only [Option.elim_some,sub_self,sub_nonpos]
    apply hu.trans
    have h : |t*(S.z e-S.x i)| ≤ t/2 := by
      rw [abs_mul,abs_of_nonneg ht]
      linarith [mul_le_mul_of_nonneg_left hz ht]
    have hc := singleContact ht ht' h
    rw [hi,Nat.cast_add,Nat.cast_one]
    let r := t^2/8+t^3
    let a := t*S.x i-r*((S.h i:ℝ)+1)
    calc
      _ = Real.exp a * Real.exp (t*(S.z e-S.x i)) := by
        rw [← Real.exp_add]; unfold a r; ring_nf
      _ ≤ Real.exp a * ((1 + t*(S.z e-S.x i)) * Real.exp r) :=
        mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
      _ = test S t i (S.z e) := by
        rw [mul_left_comm,← Real.exp_add]
        unfold test a r
        ring_nf

private lemma transformBound (S : Stack) (hs : balanced S) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∑ i, Real.exp (t*S.x i - (t^2/8+t^3)*(S.h i:ℝ))) ≤ weight S := by
  obtain ⟨f,hf,h⟩ := hs
  have htest := h (test S t) (by
    intro i
    let v := Real.exp (t*S.x i - (t^2/8+t^3)*(S.h i:ℝ))
    refine ⟨v*(1-t*S.x i),v*t,fun x => ?_⟩
    unfold test v
    ring)
  have hunit := h (fun _ _ => 1) (by intro i; exact ⟨1,0,by simp⟩)
  simp only [mul_one] at hunit
  have hedge : (∑ e, f e * gap S (test S t) e) ≤ ∑ e, f e * gap S (fun _ _ => 1) e :=
    Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (gapBd S t ht ht' e) (hf e)
  rw [← hunit,← htest] at hedge
  apply le_trans _ hedge
  apply Finset.sum_le_sum
  intro i _
  have h₁ := (abs_le.mp (S.attached i)).1
  have h₂ := mul_le_mul_of_nonneg_left h₁ ht
  have h₃ : 0 ≤ test S t i (S.p i) := mul_nonneg (Real.exp_pos _).le (by linarith)
  apply le_add_of_le_of_nonneg _ (mul_nonneg (S.positive i) h₃)
  simp [test]

private lemma scaled (S : Stack) (hs : balanced S) (D H u : ℝ)
    (hd : 0 < D) (hu : 0 ≤ u) (hud : u ≤ D) (hh : ∀ i, (S.h i:ℝ) ≤ H*D^2) :
    areaSum S D (fun p => Real.exp (u*p.1-u^2*p.2/8)) ≤
    Real.exp (u^3*H/D) * (weight S/D^3) := by
  have ht : 0 ≤ u/D := div_nonneg hu hd.le
  have h := transformBound S hs (u/D) ht ((div_le_one hd).mpr hud)
  unfold areaSum
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← Real.exp_add,Real.exp_le_exp]
  have hi := mul_le_mul_of_nonneg_left (hh i) (pow_nonneg ht 3)
  have he : (u/D)^3*(H*D^2) = u^3*H/D := by field_simp
  rw [he] at hi
  have he2 : u*(S.x i/D)-u^2*((S.h i:ℝ)/D^2)/8 = (u/D)*S.x i-(u/D)^2*(S.h i:ℝ)/8 := by
    field_simp
    <;> ring
  dsimp only
  rw [he2]
  linarith only [hi]

theorem OMA.solution : type_of% @OMA.S_mo_195535_c2.main := by
  refine ⟨transformBound,?_⟩
  intro S D L R H M _ _ _ _ hb hd hD hH hw convergence u hu
  let F : ℝ × ℝ → ℝ := fun p => Real.exp (u*p.1-u^2*p.2/8)
  have hf := convergence F (by unfold F; fun_prop)
  have hz : Tendsto (fun n => u^3*H/D n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hD
  have he : Tendsto (fun n => Real.exp (u^3*H/D n) * (weight (S n)/(D n)^3)) atTop (𝓝 M) := by
    simpa using (Real.continuous_exp.continuousAt.tendsto.comp hz).mul hw
  apply le_of_tendsto_of_tendsto hf he
  filter_upwards [hD.eventually (eventually_ge_atTop u)] with n hn
  exact scaled _ (hb n) (D n) H u (hd n) hu hn (hH n)

end

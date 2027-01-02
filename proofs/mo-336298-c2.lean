import OMAStatements.S_mo_336298_c2

open OMA.S_mo_336298_c2
namespace HeightTwo
noncomputable section
variable {R : Type} [CommRing R]

open scoped Classical in
private def squareZeroPD (I : Ideal R) (hz : ∀ x ∈ I, ∀ y ∈ I, x * y = 0) :
    DividedPowers I where
  dpow n x := if x ∈ I then (if n = 0 then 1 else if n = 1 then x else 0) else 0
  dpow_null h := if_neg h
  dpow_zero h := by simp [h]
  dpow_one h := by simp [h]
  dpow_mem {n x} hn hx := by
    by_cases h : n = 1 <;> simp [hx, hn, h]
  dpow_add {n x y} hx hy := by
    have hxy := I.add_mem hx hy
    match n with
    | 0 => simp [hx,hy,hxy]
    | 1 => simp [hx,hy,hxy,Finset.Nat.antidiagonal_succ, add_comm]
    | n + 2 =>
      simp only [if_pos hx, if_pos hy, if_pos hxy]
      rw [if_neg (by omega : n + 2 ≠ 0), if_neg (by omega : n + 2 ≠ 1)]
      symm
      apply Finset.sum_eq_zero
      rintro ⟨i,j⟩ hij
      have e : i + j = n + 2 := Finset.mem_antidiagonal.mp hij
      dsimp
      split_ifs <;> first | omega | exact hz x hx y hy | simp
  dpow_mul {n a x} hx := by
    have h := I.mul_mem_left a hx
    match n with
    | 0 | 1 | _ + 2 => simp [h,hx]
  mul_dpow {m n x} hx := by
    match m,n with
    | 0,n => simp [hx]
    | m,0 => simp [hx]
    | 1,1 => simp [hx,hz x hx x hx]
    | 1,n+2 => simp [hx, Nat.add_comm 1]
    | m+2,n+1 =>
                  simp [hx, Nat.add_assoc, Nat.add_comm]
                  intro he
                  omega
  dpow_comp {m n x} hn hx := by
    match n with
    | 0 => exact (hn rfl).elim
    | 1 => simp [hx, Nat.uniformBell_one_right]
    | n+2 =>
      cases m with
      | zero => simp [hx, Nat.uniformBell_zero_left]
      | succ m =>
        have h : 2 ≤ (m+1)*(n+2) := by rw [Nat.succ_mul]; omega
        simp [hx, show (m+1)*(n+2) ≠ 1 by omega]

-- The kernel descriptions are taken on all points of the quotient ring.
private lemma inKer (F : FormalGroup R) {m n : ℕ} (h : m ≤ n) (x : R) :
    Ideal.Quotient.mk (level F n) x ∈ RingHom.ker (restriction F h) ↔
      hasse F ^ m ∣ x := by
  change Ideal.Quotient.mk (level F m) x = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, level, Ideal.mem_span_singleton]

private lemma pdSmall (F : FormalGroup R) {m n : ℕ} (h : m ≤ n) (hn : n ≤ 2*m) :
    Nonempty (DividedPowers (RingHom.ker (restriction F h))) := by
  refine ⟨squareZeroPD _ ?_⟩
  intro x hx y hy
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, level, Ideal.mem_span_singleton]
  refine dvd_trans (pow_dvd_pow (hasse F) hn) ?_
  rw [two_mul,pow_add]
  exact mul_dvd_mul ((inKer F h _).mp hx) ((inKer F h _).mp hy)

private lemma strictPowers [IsDomain R] (t : R) (ht : t ≠ 0) (hu : ¬ IsUnit t)
    {m n : ℕ} (hd : t ^ n ∣ t ^ m) : n ≤ m := by
  by_contra! h
  have d : t ^ (m+1) ∣ t ^ m := dvd_trans (pow_dvd_pow t h) hd
  obtain ⟨r,hr⟩ := d
  rw [pow_succ, mul_assoc] at hr
  exact hu (isUnit_iff_dvd_one.mpr ⟨r, mul_left_cancel₀ (pow_ne_zero m ht)
    ((mul_one (t ^ m)).trans hr)⟩)

private lemma necessary [IsDomain R] [CharP R 2] (F : FormalGroup R)
    (ht : hasse F ≠ 0) (hu : ¬IsUnit (hasse F)) {m n : ℕ} (h : m ≤ n)
    (d : DividedPowers (RingHom.ker (restriction F h))) : n ≤ 2*m := by
  have two : (2 : R ⧸ level F n) = 0 := by
    have e := congrArg (Ideal.Quotient.mk (level F n)) (CharP.cast_eq_zero R 2)
    rw [map_natCast, map_zero] at e
    exact e
  have hm := (inKer F h _).mpr (dvd_refl (hasse F ^ m))
  have sq := DividedPowers.nilpotent_of_mem_dpIdeal (by decide : (2:ℕ) ≠ 0)
    (fun {_} _ => by rw [nsmul_eq_mul, Nat.cast_ofNat, two, zero_mul]) d hm
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, level, Ideal.mem_span_singleton,
    ← pow_mul, Nat.mul_comm] at sq
  exact strictPowers _ ht hu sq

open MvPowerSeries
variable {S : Type} [CommRing S]

private lemma hasseMap (F : FormalGroup R) (f : R →+* S) :
    hasse (F.map f) = f (hasse F) := by
  have eq : MvPowerSeries.map f (doubleSeries F) = doubleSeries (F.map f) := by
    have a : HasSubst (![PowerSeries.X, PowerSeries.X] : Fin 2 → PowerSeries R) :=
      HasSubst.X_X
    unfold doubleSeries
    rw [MvPowerSeries.map_subst a]
    have e : (fun i => MvPowerSeries.map f
        ((![PowerSeries.X, PowerSeries.X] : Fin 2 → PowerSeries R) i)) =
        (![PowerSeries.X, PowerSeries.X] : Fin 2 → PowerSeries S) := by
      funext i
      fin_cases i <;> simp [PowerSeries.X]
    rw [e]
    rfl
  unfold hasse
  rw [← eq]
  exact MvPowerSeries.coeff_map f (Finsupp.single () 2) _

private lemma represents (F : FormalGroup R) (f : R →+* S) (n : ℕ) :
    hasse (F.map f) ^ n = 0 ↔ ∃! g : (R ⧸ level F n) →+* S,
      g.comp (Ideal.Quotient.mk (level F n)) = f := by
  rw [hasseMap, ← map_pow]
  constructor
  · intro e
    have hz : ∀ x ∈ level F n, f x = 0 := by
      intro x hx
      obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [map_mul,e,zero_mul]
    refine ⟨Ideal.Quotient.lift _ f hz, rfl, ?_⟩
    intro g hg
    apply DFunLike.ext
    intro x
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun hg u
  · rintro ⟨g,rfl,_⟩
    rw [RingHom.comp_apply, (Ideal.Quotient.eq_zero_iff_mem.mpr
      (show hasse F ^ n ∈ level F n from Ideal.subset_span (Set.mem_singleton _))), map_zero]
-- The doubling series in residue characteristic two has no linear term.
private lemma low [CharP R 2] (F : FormalGroup R) :
    PowerSeries.constantCoeff (doubleSeries F) = 0 ∧
    PowerSeries.coeff 1 (doubleSeries F) = 0 := by
  let a : Fin 2 → PowerSeries R := ![PowerSeries.X, PowerSeries.X]
  have ha : HasSubst a := HasSubst.X_X
  have h0 : ∀ i, MvPowerSeries.constantCoeff (a i) = 0 := by
    intro i
    fin_cases i <;> simp [a, PowerSeries.X]
  refine ⟨MvPowerSeries.constantCoeff_subst_eq_zero ha h0 F.zero_constantCoeff, ?_⟩
  let f := F.toPowerSeries - (X 0 + X 1)
  have h : (↑(2:ℕ)) ≤ MvPowerSeries.order f := by
    apply MvPowerSeries.nat_le_order
    intro d hd
    rcases (show Finsupp.degree d = 0 ∨ Finsupp.degree d = 1 by omega) with he|he
    · rw [(Finsupp.degree_eq_zero_iff d).mp he, coeff_zero_eq_constantCoeff_apply]
      simp [f,F.zero_constantCoeff]
    · obtain ⟨i,rfl⟩ := (Finsupp.sum_eq_one_iff d).mp he
      fin_cases i <;> simp [f, F.lin_coeff_X, F.lin_coeff_Y, coeff_index_single_X]
  have ha1 : 1 ≤ ⨅ i, MvPowerSeries.order (a i) :=
    le_iInf fun i => MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (h0 i)
  have hh : (↑(2:ℕ)) ≤ MvPowerSeries.order (f.subst a) := by
    have hm := mul_le_mul_left ha1 (MvPowerSeries.order f)
    rw [one_mul] at hm
    exact h.trans (hm.trans (MvPowerSeries.le_order_subst ha f))
  have he : coeff (Finsupp.single () 1) (f.subst a) = 0 := by
    apply MvPowerSeries.coeff_of_lt_order
    exact lt_of_lt_of_le (by simp) hh
  unfold f at he
  rw [subst_sub ha, subst_add ha, subst_X ha, subst_X ha] at he
  change PowerSeries.coeff 1 (doubleSeries F - (PowerSeries.X + PowerSeries.X)) = 0 at he
  have two : (2 : R) = 0 := CharP.cast_eq_zero R 2
  simpa [one_add_one_eq_two,two] using he

private lemma compose2 (A B : PowerSeries R) (hb : PowerSeries.constantCoeff B = 0) :
    PowerSeries.coeff 2 (PowerSeries.subst B A) =
      A.coeff 1 * B.coeff 2 + A.coeff 2 * (B.coeff 1)^2 := by
  have two : PowerSeries.coeff 2 (B^2) = (B.coeff 1)^2 := by
    rw [pow_two,PowerSeries.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, PowerSeries.coeff_zero_eq_constantCoeff,hb,pow_two]
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hb)]
  rw [finsum_eq_finsetSum_of_support_subset _ (s := ({1,2}:Finset ℕ))]
  · simp [two,smul_eq_mul]
  · intro d hd
    rw [Function.mem_support] at hd
    by_cases h : d ≤ 2
    · rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl|rfl|rfl
      · simp [PowerSeries.coeff_one] at hd
      · simp
      · simp
    · have e : PowerSeries.coeff 2 (B^d) = 0 := PowerSeries.coeff_of_lt_order 2
        (lt_of_lt_of_le (by exact_mod_cast Nat.lt_of_not_ge h)
          (PowerSeries.le_order_pow_of_constantCoeff_eq_zero d hb))
      exfalso
      apply hd
      rw [e,smul_zero]

private lemma coords [CharP R 2] (F G : FormalGroup R) (u : PowerSeries R)
    (hu : PowerSeries.constantCoeff u = 0) (unit : IsUnit (u.coeff 1))
    (e : PowerSeries.subst (doubleSeries F) u = PowerSeries.subst u (doubleSeries G)) :
    hasse F = u.coeff 1 * hasse G ∧ ∀ n, level F n = level G n := by
  have E := congrArg (PowerSeries.coeff 2) e
  rw [compose2 _ _ (low F).1, compose2 _ _ hu, (low F).2, (low G).2] at E
  have H : hasse F = u.coeff 1 * hasse G := by
    apply unit.mul_left_cancel
    unfold hasse
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero,zero_mul,add_zero,zero_add] at E
    rw [E]
    ring
  refine ⟨H, fun n => ?_⟩
  unfold level
  rw [H,mul_pow, Ideal.span_singleton_mul_left_unit (unit.pow n)]


-- This family has height one off the zero of t and becomes additive at t = 0.
private def law (t : R) : MvPowerSeries (Fin 2) R :=
  X 0 + X 1 + C t * (X 0 * X 1)

private lemma evalLaw {σ : Type} (t : R)
    (a b : MvPowerSeries σ R) (h : HasSubst ![a,b]) :
    (law t).subst ![a,b] = a+b+C t*(a*b) := by
  simp [law, subst_add h, subst_mul h, subst_C, subst_X h]

private def family (t : R) : FormalGroup R where
  toPowerSeries := law t
  zero_constantCoeff := by simp [law]
  lin_coeff_X := by
    simp [law, coeff_C_mul, X, monomial_mul_monomial, coeff_monomial,
      Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
  lin_coeff_Y := by
    simp [law, coeff_C_mul, X, monomial_mul_monomial, coeff_monomial,
      Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
  assoc := by
    have hz : (law t).constantCoeff = 0 := by simp [law]
    have hl := HasSubst.cons_subst_zero_left (0 : Fin 3) 1 2 hz
    have hr := HasSubst.cons_subst_zero_right (0 : Fin 3) 1 2 hz
    rw [evalLaw t _ _ hl, evalLaw t _ _ hr,
        evalLaw t _ _ HasSubst.X_X, evalLaw t _ _ HasSubst.X_X]
    ring

private lemma realizes [CharP R 2] (t : R) :
    ∃ F : FormalGroup R, F.IsComm ∧ F.toPowerSeries = X 0 + X 1 + C t * (X 0 * X 1) ∧
      doubleSeries F = PowerSeries.C t * PowerSeries.X ^ 2 ∧ hasse F = t := by
  have hc : (family t).IsComm := by
    constructor
    change law t = (law t).subst ![X 1, X 0]
    rw [evalLaw t _ _ HasSubst.X_X]
    unfold law
    ring
  have he : doubleSeries (family t) = PowerSeries.C t * PowerSeries.X ^ 2 := by
    unfold doubleSeries
    change (law t).subst ![PowerSeries.X, PowerSeries.X] = _
    rw [evalLaw t (PowerSeries.X : PowerSeries R) PowerSeries.X HasSubst.X_X]
    change PowerSeries.X + PowerSeries.X + PowerSeries.C t * (PowerSeries.X * PowerSeries.X) = _
    have hz : (2 : PowerSeries R) = 0 := by
      have e := congrArg (PowerSeries.C : R →+* PowerSeries R) (CharP.cast_eq_zero R 2)
      rw [map_natCast,map_zero] at e
      exact e
    rw [← two_mul, hz, zero_mul, zero_add, pow_two]
  refine ⟨family t, hc, rfl, he, ?_⟩
  rw [hasse, he, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  simp

end
end HeightTwo

open HeightTwo
theorem OMA.solution : type_of% @OMA.S_mo_336298_c2.main := by
  refine ⟨fun _ _ _ t => realizes t, fun _ _ _ _ F f n => ⟨hasseMap F f, represents F f n⟩,
    fun _ _ _ F G u => coords F G u, ?_⟩
  intro A _ _ _ F _ ht hu m n _ h
  exact ⟨fun ⟨d⟩ => necessary F ht hu h d, pdSmall F h⟩

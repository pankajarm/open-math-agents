import OMAStatements.S_mo_273939_c2
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.SetTheory.Cardinal.Finite

open OMA.S_mo_273939_c2

private def ray {n : ℕ} (a b : ZMod n) : ZMod n →+ ZMod n × ZMod n where
  toFun t := (t*a, t*b)
  map_zero' := by simp
  map_add' x y := by simp [add_mul]

private lemma vector_mem {n : ℕ} (a b : ZMod n) : (a,b) ∈ (ray a b).range :=
  ⟨1, by change (1*a,1*b) = _; simp⟩

private def chart (n : ℕ) : ZMod n ⊕ {b : ZMod n // ¬IsUnit b} → Copies n
  | .inl a => ⟨(ray 1 a).range, ray 1 a, by
      intro x y h
      have h' : x * 1 = y * 1 := congrArg Prod.fst h
      simpa using h', rfl⟩
  | .inr b => ⟨(ray b.val 1).range, ray b.val 1, by
      intro x y h
      have h' : x * 1 = y * 1 := congrArg Prod.snd h
      simpa using h', rfl⟩

private lemma disjoint_charts {n : ℕ} (a : ZMod n) (b : {b : ZMod n // ¬IsUnit b}) :
    chart n (.inl a) ≠ chart n (.inr b) := by
  intro h
  have eq : (ray 1 a).range = (ray b.val 1).range := congrArg Subtype.val h
  have mem := vector_mem (1 : ZMod n) a
  rw [eq] at mem
  obtain ⟨x, hx⟩ := mem
  exact b.property (isUnit_iff_exists_inv'.mpr ⟨x, congrArg Prod.fst hx⟩)

private lemma chart_inj (n : ℕ) : Function.Injective (chart n) := by
  rintro (a|a) (b|b) h
  · have eq : (ray 1 a).range = (ray 1 b).range := congrArg Subtype.val h
    have mem := vector_mem (1 : ZMod n) a
    rw [eq] at mem
    obtain ⟨x, hx⟩ := mem
    change (x*1,x*b) = ((1 : ZMod n),a) at hx
    simp only [Prod.mk.injEq, mul_one] at hx
    rw [hx.1, one_mul] at hx
    exact congrArg Sum.inl hx.2.symm
  · exact (disjoint_charts a b h).elim
  · exact (disjoint_charts b a h.symm).elim
  · have eq : (ray a.val 1).range = (ray b.val 1).range := congrArg Subtype.val h
    have mem := vector_mem a.val (1 : ZMod n)
    rw [eq] at mem
    obtain ⟨x, hx⟩ := mem
    change (x*b.val,x*1) = (a.val,(1 : ZMod n)) at hx
    simp only [Prod.mk.injEq, mul_one] at hx
    rw [hx.2, one_mul] at hx
    exact congrArg Sum.inr (Subtype.ext hx.1.symm)

private lemma scale_range {n : ℕ} (a b c d : ZMod n) (h : c*d = 1) :
    (ray (d*a) (d*b)).range = (ray a b).range := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x*d, by simp [ray, mul_assoc]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x*c, by simp [ray, ← mul_assoc, show x*c*d = x by rw [mul_assoc, h, mul_one]]⟩

private lemma coords {n : ℕ} [NeZero n] (f : ZMod n →+ ZMod n × ZMod n) :
    f = ray (f 1).1 (f 1).2 := by
  apply AddMonoidHom.ext
  intro x
  have h := map_nsmul f x.val (1 : ZMod n)
  rw [Nat.smul_one_eq_cast, ZMod.natCast_zmod_val] at h
  rw [h]
  apply Prod.ext <;> simp [ray, nsmul_eq_mul]

private lemma killed {p k : ℕ} (hp : p.Prime) (x : ZMod (p^(k+1))) (hx : ¬IsUnit x) :
    (↑(p^k) : ZMod (p^(k+1))) * x = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h : p ∣ x.val := by
    by_contra h
    exact hx (by simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos k)).mpr h)
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact dvd_trans (dvd_of_eq (pow_succ p k)) (Nat.mul_dvd_mul_left (p^k) h)

private lemma chart_surj {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Function.Surjective (chart (p^(k+1))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rintro ⟨H,f,hf,rfl⟩
  obtain ⟨a,b,h⟩ : ∃ a b, f = ray a b := ⟨_,_,coords f⟩
  subst f
  by_cases ha : IsUnit a
  · obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp ha
    refine ⟨.inl (d*b), Subtype.ext ?_⟩
    change (ray 1 (d*b)).range = (ray a b).range
    simpa only [mul_comm d a, hd] using scale_range a b a d hd
  have hb : IsUnit b := by
    by_contra hb
    have e : (↑(p^k) : ZMod (p^(k+1))) = 0 := hf (by
      change (↑(p^k)*a, ↑(p^k)*b) = (0*a,0*b)
      rw [killed hp a ha, killed hp b hb, zero_mul, zero_mul])
    have lt : p^k < p^(k+1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k)
    exact (not_le_of_gt lt) (Nat.le_of_dvd (pow_pos hp.pos _) ((ZMod.natCast_eq_zero_iff _ _).mp e))
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp hb
  refine ⟨.inr ⟨d*a, fun hu => ha (isUnit_of_mul_isUnit_right hu)⟩, Subtype.ext ?_⟩
  change (ray (d*a) 1).range = (ray a b).range
  simpa only [mul_comm d b, hd] using scale_range a b b d hd

private lemma count {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Nat.card (Copies (p^(k+1))) = p^k * (p+1) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let n := p^(k+1)
  let e : (ZMod n)ˣ ≃ {b : ZMod n // IsUnit b} :=
    Equiv.ofBijective (fun u => ⟨u.val,u.isUnit⟩)
      ⟨fun _ _ h => Units.ext (congrArg Subtype.val h), by
        rintro ⟨b,u,rfl⟩
        exact ⟨u,rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective (chart n) ⟨chart_inj n, chart_surj hp k⟩),
    Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, ← Fintype.card_congr e, ZMod.card,
    ZMod.card_units_eq_totient]
  dsimp [n]
  rw [Nat.totient_prime_pow_succ hp, pow_succ, Nat.mul_sub, mul_one, Nat.mul_add,
    mul_one, Nat.sub_sub_self (Nat.le_mul_of_pos_right _ hp.pos)]

theorem OMA.solution : type_of% @OMA.S_mo_273939_c2.main := by
  refine ⟨fun _ hp => count hp, ?_, ?_⟩
  · intro n hn
    rw [Nat.card_pi]
    conv_rhs => rw [← Finset.prod_attach]
    apply Finset.prod_congr rfl
    intro p _
    have hp := Nat.prime_of_mem_primeFactors p.property
    have pos : 0 < n.factorization p.val :=
      hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors p.property)
    simpa only [Nat.sub_add_cancel pos] using count hp (n.factorization p.val - 1)
  · intro p hp k
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,
      ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ,
      Finset.sum_range_succ, count hp (k+1), Nat.mul_add, mul_one, ← pow_succ]
    ac_rfl

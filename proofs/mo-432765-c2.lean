import OMAStatements.S_mo_432765_c2

open OMA.S_mo_432765_c2 Polynomial

variable {k : Type} [Field k]

private theorem powMultiplicity (a : k) (u : k[X]) (hu : u ≠ 0) (p : ℕ) :
    rootMultiplicity a (u^p) = p * rootMultiplicity a u := by
  induction p with
  | zero =>
    rw [pow_zero,zero_mul]
    exact rootMultiplicity_eq_zero (by simp [IsRoot])
  | succ n ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hu) hu),ih,Nat.succ_mul]

private theorem separate {p : ℕ} (hp : p.Prime) :
    Function.Injective (fun a : k => cls k p (linearFactor k a)) := by
  classical
  intro a b e
  by_contra ne
  unfold cls at e
  obtain ⟨w,hw⟩ := QuotientGroup.eq_iff_div_mem.mp e
  change w^p = linearFactor k a / linearFactor k b at hw
  let u := w.val
  have hu : u ≠ 0 := w.ne_zero
  have eq : u^p * algebraMap k[X] (RatFunc k) (X - C b) =
      algebraMap k[X] (RatFunc k) (X - C a) := by
    have h := congrArg Units.val ((eq_div_iff_mul_eq').mp hw)
    rw [Units.val_mul,Units.val_pow_eq_pow_val] at h
    exact h
  have poly : u.num ^ p * (X-C b) = u.denom ^ p * (X-C a) := by
    apply RatFunc.algebraMap_injective k
    rw [map_mul,map_mul,map_pow,map_pow,←eq]
    have c := (div_eq_iff (RatFunc.algebraMap_ne_zero u.denom_ne_zero)).mp u.num_div_denom
    rw [c,mul_pow]
    ring
  have hn := RatFunc.num_ne_zero hu
  have hd := u.denom_ne_zero
  have h := congrArg (rootMultiplicity a) poly
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hn) (X_sub_C_ne_zero b)),
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hd) (X_sub_C_ne_zero a)),
      powMultiplicity a _ hn,powMultiplicity a _ hd,rootMultiplicity_X_sub_C_self,
      rootMultiplicity_X_sub_C,if_neg ne,add_zero] at h
  have dv : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p _)).mp
    (show p ∣ p * rootMultiplicity a u.denom + 1 from h ▸ dvd_mul_right p _)
  exact hp.not_dvd_one dv

private theorem killed (p : ℕ) (u : Additive (Level k p)) : p • u = 0 := by
  apply Additive.toMul.injective
  change u.toMul ^ p = (1 : Level k p)
  obtain ⟨w,e⟩ := QuotientGroup.mk_surjective u.toMul
  rw [←e,←QuotientGroup.mk_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨w,rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_432765_c2.main := by
  classical
  intro k _ _ p hp
  refine ⟨?_,separate hp,?_⟩
  · intro v
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective v
    exact ⟨⟨fun n => cls k (exponent p n) a,fun _ => ⟨a,rfl,rfl⟩⟩,rfl⟩
  intro R M _ _ _ red π sur hfg
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin (R:=R) (M:=M)
  let make := fun d : Fin n → Fin p => ∑ i, (d i).val • π (g i)
  have sm : Function.Surjective make := by
    intro v
    obtain ⟨x,rfl⟩ := sur v
    have hx : x ∈ Submodule.span R (Set.range g) := by rw [hg]; trivial
    obtain ⟨r,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx
    choose d s hs using fun i => red (r i)
    refine ⟨d,?_⟩
    unfold make
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hs i,add_smul,mul_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,
      map_add,map_nsmul,map_nsmul,killed]
    exact (add_zero ((d i).val • π (g i))).symm
  let _ : Finite (Additive (Level k p)) := Finite.of_surjective _ sm
  have hh : Function.Injective (fun a : k => Additive.ofMul (cls k p (linearFactor k a))) :=
    Additive.ofMul.injective.comp (separate hp)
  let _ : Finite k := Finite.of_injective _ hh
  exact _root_.not_finite k

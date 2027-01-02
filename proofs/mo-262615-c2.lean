import OMAStatements.S_mo_262615_c2

open OMA.S_mo_262615_c2
variable {p N : ℕ} [Fact p.Prime] {χ : AddChar (Q p N) ℂ}

private lemma res (a : Q p N) : (a.val : compatible p).val (N+1) = a := by
  change (↑a.val : ∀ n, ZMod (p^n)) (N+1) = a
  rw [Pi.natCast_apply, ZMod.natCast_zmod_val]

private lemma repMul (g h : H p) (v : Q p N → ℂ) :
    rep χ (g*h) v = rep χ g (rep χ h v) := by
  funext i
  let n := N+1
  change χ ((g.z.val n+h.z.val n+g.x.val n*h.y.val n)+(g.y.val n+h.y.val n)*i) *
    v (i+(g.x.val n+h.x.val n)) = χ (g.z.val n + g.y.val n*i) *
      (χ (h.z.val n + h.y.val n*(i+g.x.val n))*v (i+g.x.val n+h.x.val n))
  rw [← mul_assoc,← χ.map_add_eq_mul,add_assoc i]
  congr 2
  ring

private lemma preserve (g : H p) (v : Q p N → ℂ) : energy (rep χ g v) = energy v := by
  have norm (x : Q p N) : Complex.normSq (χ x) = 1 := by
    have hp : 0 < ringChar (Q p N) := by rw [ZMod.ringChar_zmod_n];exact NeZero.pos _
    have h : ‖χ x‖ = 1 := Complex.norm_eq_one_of_mem_rootsOfUnity (χ.val_mem_rootsOfUnity x hp)
    rw [← Complex.sq_norm,h,one_pow]
  simp only [energy,rep,map_mul,norm,one_mul]
  exact Equiv.sum_comp (Equiv.addRight (g.x.val (N+1))) (fun t => Complex.normSq (v t))

private lemma invert (hc : χ.IsPrimitive) (v : Q p N → ℂ) (i j : Q p N) :
    recover χ (moment χ v) i j =
      (↑(Fintype.card (Q p N)) : ℂ) * v j * star (v i) / (energy v : ℂ) := by
  simp only [recover,moment,rep,sectionAt,res,show (0 : compatible p).val (N+1) = 0 from rfl,
    zero_add,← mul_div_assoc,← Finset.sum_div,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm,Finset.sum_eq_single i]
  · have eq : i + (j-i) = j := by ring
    simp only [eq,← mul_assoc,← χ.map_add_eq_mul,← mul_add,neg_add_cancel,mul_zero,
      χ.map_zero_eq_one,one_mul]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
  · intro t _ hne
    simp only [← mul_assoc,← χ.map_add_eq_mul,← mul_add,← Finset.sum_mul,
      AddChar.sum_mulShift _ hc]
    have hn : -i + t ≠ 0 := by rw [add_comm,← sub_eq_add_neg]; exact sub_ne_zero.mpr hne
    simp [hn]
  · simp

private lemma minors (hc : χ.IsPrimitive) (F : H p → ℂ) (hf : F ∈ moments χ)
    (i j k l : Q p N) : recover χ F i j * recover χ F k l =
        recover χ F i l * recover χ F k j := by
  have con (i j : Q p N) : Continuous (fun f => recover χ f i j) :=
    continuous_finsetSum _ (fun b _ => continuous_const.mul (continuous_apply _))
  have closed : IsClosed {f | recover χ f i j * recover χ f k l =
        recover χ f i l * recover χ f k j} :=
    isClosed_eq ((con i j).mul (con k l)) ((con i l).mul (con k j))
  apply closure_minimal _ closed hf
  rintro _ ⟨v,_,rfl⟩
  simp only [Set.mem_setOf_eq,invert hc]
  ring

private lemma nonconvex (hc : χ.IsPrimitive) : ¬ Convex ℝ (moments χ) := by
  haveI : Fact (1 < p^(N+1)) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.succ_ne_zero N)⟩
  let v (i t : Q p N) : ℂ := if t = i then 1 else 0
  have hv (i) : v i ≠ 0 := fun h => by simpa [v] using congrFun h i
  have he (i) : energy (v i) = 1 := by simp [energy,v,apply_ite]
  have hm (i) : moment χ (v i) ∈ moments χ := subset_closure ⟨v i,hv i,rfl⟩
  let h : ℝ := 1/2
  have hh : 0 ≤ h := by norm_num [h]
  let f := h • moment χ (v 0) + h • moment χ (v 1)
  intro hc'
  have hf : f ∈ moments χ := hc' (hm 0) (hm 1) hh hh (by norm_num [h])
  have eq (i j : Q p N) : recover χ f i j =
      (h : ℂ) * recover χ (moment χ (v 0)) i j + (h : ℂ) * recover χ (moment χ (v 1)) i j := by
    simp only [recover,f,Pi.add_apply,Pi.smul_apply,Complex.real_smul,
      Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hh' := minors hc f hf 0 0 1 1
  simp only [eq,invert hc,he] at hh'
  have hq : (Fintype.card (Q p N) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hne : (h : ℂ) ≠ 0 := by norm_num [h]
  simp [v,hne] at hh'
  exact (Fact.out : p.Prime).ne_zero hh'

theorem OMA.solution : type_of% @OMA.S_mo_262615_c2.main := by
  intro p N hp
  refine ⟨⟨_,AddChar.zmodChar_primitive_of_primitive_root _
    (Complex.isPrimitiveRoot_exp (p^(N+1)) (NeZero.ne _))⟩,?_⟩
  intro χ hc
  refine ⟨repMul,?_,preserve,?_,invert hc,minors hc,nonconvex hc⟩
  · intro g c v w
    funext i
    simp only [rep,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · intro g hx hy hz v
    funext i
    simp [rep,hx,hy,hz,χ.map_zero_eq_one]

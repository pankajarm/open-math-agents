import OMAStatements.S_mo_233979_c2

open OMA.S_mo_233979_c2
open scoped unitInterval

private theorem atCircle {n : ℕ} (d : ℕ) (z : ℂ) (b : V n) (hz : ‖z‖ = 1) :
    line d z b = base n := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (ne_zero_of_eq_one hz)
  have hp : ((z,0) : W n) ≠ 0 := fun e => hn (congrArg Prod.fst e)
  unfold line ray
  rw [hz,sub_self,zero_smul,dif_pos hp]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨z,Prod.ext (mul_one _) (smul_zero _)⟩

private theorem deformation (n d : ℕ) :
    ∃ f g : C(B n,CP n), (∀ x, f x = hopf n d x) ∧
      (∀ x, g x = line d x.val.1 x.val.2) ∧ f.Homotopic g := by
  let v : I × B n → W n := fun y =>
    (y.2.val.1, (1 - y.1.val * ‖y.2.val.1‖) • power d y.2.val.2)
  have hv : ∀ y, v y ≠ 0 := by
    intro y h
    have hz : y.2.val.1 = 0 := congrArg Prod.fst h
    have hb : (1 - y.1.val * ‖y.2.val.1‖) • power d y.2.val.2 = 0 :=
      congrArg Prod.snd h
    rw [hz,norm_zero,mul_zero,sub_zero,one_smul] at hb
    have hx : y.2.val.2 = 0 := by
      funext i
      by_contra hi
      exact pow_ne_zero (d+1) hi (congrFun hb i)
    have hu := y.2.property
    rw [Prod.norm_def,hz,hx,norm_zero,norm_zero,max_self] at hu
    exact zero_ne_one hu
  have vc : Continuous v := by
    have hc : Continuous (fun y : I × B n => power d y.2.val.2) := by
      apply continuous_pi
      intro i
      unfold power
      fun_prop
    unfold v
    exact Continuous.prodMk (by fun_prop) (Continuous.smul (show Continuous (fun y : I × B n => 1 - y.1.val * ‖y.2.val.1‖) by fun_prop) hc)
  let H : C(I × B n,CP n) :=
    ⟨fun y => Projectivization.mk' ℂ ⟨v y,hv y⟩,
      continuous_coinduced_rng.comp (vc.subtype_mk hv)⟩
  have he (y) : H y = ray (v y) := by
    rw [ray,dif_pos (hv y)]
    rfl
  let f : C(B n,CP n) := ⟨fun x => H (0,x), H.continuous.comp (by fun_prop)⟩
  let g : C(B n,CP n) := ⟨fun x => H (1,x), H.continuous.comp (by fun_prop)⟩
  refine ⟨f,g,?_,?_,⟨⟨H,fun _ => rfl,fun _ => rfl⟩⟩⟩
  · intro x
    change H (0,x) = _
    rw [he]
    simp [v,hopf]
  · intro x
    change H (1,x) = _
    rw [he]
    simp [v,line]

private theorem noFill (n d : ℕ) (h : essential n d) : ¬ fills n d := by
  rintro ⟨E,h₁,h₂⟩
  obtain ⟨f,g,hf,hg,hfg⟩ := deformation n d
  have he (x : B n) : E x.val = g x := by
    rw [hg]
    have hu := x.property
    rw [Prod.norm_def,max_eq_iff] at hu
    rcases hu with ⟨hz,hb⟩ | ⟨hb,hz⟩
    · rw [hz] at hb
      exact (h₂ _ _ hz hb).trans (atCircle _ _ _ hz).symm
    · rw [hb] at hz
      exact h₁ _ _ hz hb
  apply h f hf (E 0) ∘ hfg.trans
  let H : C(I × B n,CP n) :=
    ⟨fun y => E ((1 - y.1.val) • y.2.val), by fun_prop⟩
  refine ⟨⟨H,?_,?_⟩⟩
  · intro x
    change E ((1 - (0 : I).val) • x.val) = g x
    simp [he]
  · intro x
    change E ((1 - (1 : I).val) • x.val) = E 0
    simp

theorem OMA.solution : type_of% @OMA.S_mo_233979_c2.main := by
  intro n _
  refine ⟨deformation n,fun h => ⟨fun d => noFill n d (h d),?_⟩⟩
  intro q hq
  have nz : q ≠ 0 := by
    intro h₀
    obtain ⟨d,hd⟩ := hq h₀
    exact noFill n d (h d) hd
  refine ⟨nz, fun r => ⟨?_,?_⟩⟩
  · rintro ⟨w,f⟩
    have hw := (w (-2 * n) 1 (.inr le_rfl)).resolve_left (by simpa using nz)
    have hf := (f (-(n : ℤ)) 1 (.inr le_rfl)).resolve_left (by simpa using nz)
    omega
  · rintro rfl
    rw [show (n : ℤ) + 1 + -1 = n by omega]
    exact ⟨fun _ _ h => h.imp_left (fun e => by rw [e,mul_zero]),
      fun _ _ h => h.imp_left (fun e => by rw [e,mul_zero])⟩

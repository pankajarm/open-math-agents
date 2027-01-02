import OMAStatements.S_mo_458650_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

open OMA.S_mo_458650_c2

variable {U : Type} [Ring U] [Algebra ℂ U] {h e f : U}

private theorem shift (_he : h*e - e*h = 2*e)
    (hf : h*f - f*h = -(2*f)) (ef : e*f-f*e=h)
    {x} (hx : GT h e f x) : ∃ y, GT h e f y ∧ f*x=y*f := by
  have hs : f*h = (h+2)*f := by
    rw [add_mul, ← neg_neg (2*f), ← hf]
    noncomm_ring
  have ht : GT h e f (h+2) := .add .axis (by simpa [map_ofNat] using GT.scalar (U:=U) (h:=h) (e:=e) (f:=f) 2)
  induction hx with
  | scalar z => exact ⟨_,.scalar _, (Algebra.commutes z f).symm⟩
  | axis => exact ⟨_,ht,hs⟩
  | pair =>
    refine ⟨f*e + (-1)*(h+2),.add .pair (.mul (by
      simpa using GT.scalar (U:=U) (h:=h) (e:=e) (f:=f) (-1)) ht),?_⟩
    rw [add_mul, mul_assoc (-1), ← hs, mul_assoc f e, sub_eq_iff_eq_add.mp ef]
    noncomm_ring
  | add _ _ ix iy =>
    obtain ⟨x,hx,px⟩ := ix
    obtain ⟨y,hy,py⟩ := iy
    exact ⟨_,.add hx hy,by rw [mul_add,px,py,add_mul]⟩
  | mul _ _ ix iy =>
    obtain ⟨x,hx,px⟩ := ix
    obtain ⟨y,hy,py⟩ := iy
    exact ⟨_,.mul hx hy,by rw [← mul_assoc,px,mul_assoc,py,mul_assoc]⟩

private theorem gtComm (x : U) (a : x*h=h*x) (b : x*(f*e) = f*e*x)
    {y : U} (m : GT h e f y) : x*y = y*x := by
  induction m with
  | scalar z => exact (Algebra.commutes z x).symm
  | axis => exact a
  | pair => exact b
  | add _ _ iy iz => rw [mul_add,iy,iz,add_mul]
  | mul _ _ iy iz => rw [← mul_assoc,iy,mul_assoc,iz,mul_assoc]

private def W (h : U) (c : ℂ) (x : U) := h*x-x*h = algebraMap ℂ U c*x

private theorem wmul {a b : ℂ} {x y : U}
    (ax : W h a x) (by' : W h b y) : W h (a+b) (x*y) := by
  unfold W at *
  calc
    _ = (h*x-x*h)*y+x*(h*y-y*h) := by noncomm_ring
    _ = _ := by
      rw [ax,by',map_add,add_mul,← mul_assoc x,(Algebra.commutes b x).symm]
      noncomm_ring

private theorem wpow {a : ℂ} {x : U} (ax : W h a x) (n : ℕ) :
    W h (n*a) (x^n) := by
  induction n with
  | zero => simp [W]
  | succ n ih => simpa [add_mul, pow_succ] using wmul ih ax

theorem OMA.solution : type_of% @OMA.S_mo_458650_c2.main := by
  intro U _ _ h e f he hf ef pb
  have we : W h 2 e := by simpa [W,map_ofNat] using he
  have wf : W h (-2) f := by simpa [W,map_ofNat] using hf
  have wh : W h 0 h := by simp [W]
  have hp : h*(f*e) = (f*e)*h := by
    simpa [W,sub_eq_zero] using wmul wf we
  have hc {x} (m : GT h e f x) := gtComm h rfl hp m
  constructor
  · intro x
    refine ⟨hc,?_⟩
    intro hx
    obtain ⟨s,c,hx',lin⟩ := pb x
    let d : I → ℂ := fun i => c i * ((i.1:ℂ)*(-2) + i.2.1*0 + i.2.2*2)
    have ker : ∀ i ∈ s, d i = 0 := by
      apply lin
      have hh := sub_eq_zero.mpr hx
      rw [hx', Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib] at hh
      refine Eq.trans (Finset.sum_congr rfl ?_) hh
      intro i _
      have ww := wmul (wmul (wpow wf i.1) (wpow wh i.2.1)) (wpow we i.2.2)
      unfold W at ww
      unfold d mon
      rw [map_mul,mul_assoc (algebraMap ℂ U (c i)),← ww, mul_sub,
        ← mul_assoc (algebraMap ℂ U (c i)) h, (Algebra.commutes (c i) h)]
      noncomm_ring
    have bal (a b : ℕ) : GT h e f (f^a*h^b*e^a) := by
      induction a with
      | zero =>
        simp only [pow_zero,one_mul,mul_one]
        induction b with
        | zero => simpa using GT.scalar (h:=h) (e:=e) (f:=f) 1
        | succ b hb => rw [pow_succ]; exact .mul hb .axis
      | succ a ha =>
        obtain ⟨y,hy,eq⟩ := shift he hf ef ha
        rw [pow_succ' f, pow_succ e,mul_assoc f,← mul_assoc,← mul_assoc f,
          mul_assoc f,mul_assoc f, eq,mul_assoc]
        exact .mul hy .pair
    have hz : GT h e f 0 := by simpa using GT.scalar (h:=h) (e:=e) (f:=f) 0
    rw [hx']
    apply Finset.sum_induction _ _ (fun _ _ => GT.add) hz
    intro i hi
    rcases mul_eq_zero.mp (ker i hi) with z|z
    · simpa [z] using hz
    have ii : i.1 = i.2.2 := by
      have eq : ((i.2.2:ℂ)-i.1)*2 = 0 := Eq.trans (by ring) z
      exact_mod_cast (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right two_ne_zero)).symm
    unfold mon
    rw [← ii]
    exact .mul (.scalar _) (bal _ _)
  intro x y hx hy
  exact gtComm x (hc hx).symm (gtComm _ hp.symm rfl hx).symm hy

import OMAStatements.S_arxiv_2306_17787_c2
import Mathlib.Algebra.Group.Commute.Basic

open OMA.S_arxiv_2306_17787_c2

set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_17787_c2.main := by
  intro H _
  dsimp only
  have idem (x : B H) : prod x x = x ↔ x.1=x.2.1 ∧ x.2.2 = 1 := by
    rcases x with ⟨a,b,h⟩
    have ht : h*h=h ↔ h=1 := ⟨fun h0 => mul_left_cancel (h0.trans (mul_one h).symm), by rintro rfl; simp⟩
    simp only [prod,Prod.mk.injEq,ht]
    constructor
    · rintro ⟨ha,hb,hh⟩
      exact ⟨by omega,hh⟩
    · rintro ⟨rfl,rfl⟩
      simp
  have rangeEq (x : B H) :
      prod x (dualElt x) = diag x.1 1 ∧ prod (dualElt x) x = diag x.2.1 1 := by
    simp [prod,dualElt,diag]
  refine ⟨?_,?_,?_,?_,idem,?_,?_,?_,?_⟩
  · rintro ⟨a,b,h⟩ ⟨c,d,k⟩ ⟨e,f,l⟩
    simp only [prod,Prod.mk.injEq,mul_assoc]
    refine ⟨?_,?_,trivial⟩ <;> omega
  · rintro ⟨a,b,h⟩
    simp [prod,diag,dualElt]
  · rintro ⟨a,b,h⟩ ⟨c,d,k⟩ hx hy
    have hx0 := (idem _).mp hx
    dsimp only at hx0
    obtain ⟨rfl,rfl⟩ := hx0
    have hy0 := (idem _).mp hy
    dsimp only at hy0
    obtain ⟨rfl,rfl⟩ := hy0
    simp [prod]
    omega
  · intro x y
    exact ⟨by dsimp [prod]; omega,rfl⟩
  · rintro ⟨a,b,h⟩ ⟨c,d,k⟩ hx hy he hk
    rw [(rangeEq _).1] at hx hy
    simp [diag] at hx hy
    dsimp only at he hk
    simp [hk]
    omega
  · intro n
    refine ⟨by simp [prod,diag],?_⟩
    intro x
    rw [(rangeEq _).1,(rangeEq _).2]
    rcases x with ⟨a,b,h⟩
    simp only [diag,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl,_⟩,⟨rfl,_⟩⟩
      exact ⟨h, by simp, by intro k hk; exact hk.2.2.symm⟩
    · rintro ⟨k,⟨ha,hb,_⟩,_⟩
      simp [ha,hb]
  · simp [rel,prod,diag]
  · intro N _ commute P Q g hr
    dsimp only [rel] at hr
    obtain ⟨hpq,hg1,hgi,hgm,hpg⟩ := hr
    have back (h : H) : g h⁻¹ * g h = 1 := by simpa using hgi h⁻¹
    have cancel (x : N) (h : H) (he : x * g h⁻¹ = 1) : x = g h := by
      calc
        x = x * (g h⁻¹ * g h) := by rw [back,mul_one]
        _ = g h := by rw [← mul_assoc,he,one_mul]
    have hg (h k : H) : g h * g k = g (h*k) := cancel _ _ (hgm h k)
    have mid (h : H) : P * g h * Q = g h := cancel _ _ (hpg h)
    have unique (x y z : N) (hy : x*y=1) (hz : x*z=1) : y=z := by
      have he := commute (y*x) (z*x)
        (by rw [mul_assoc,← mul_assoc x y,hy,one_mul])
        (by rw [mul_assoc,← mul_assoc x z,hz,one_mul])
      have hh := congrArg (· * z) he
      simpa only [mul_assoc,hz,hy,mul_one] using hh
    have gcQ (h : H) : Commute (g h) Q := by
      apply unique (g h⁻¹ * P) (g h * Q) (Q * g h)
      · rw [mul_assoc,← mul_assoc P,mid,back]
      · rw [mul_assoc,← mul_assoc P,hpq,one_mul,back]
    have uniqueL (x y z : N) (hy : y*x=1) (hz : z*x=1) : y=z := by
      have he := commute (x*y) (x*z)
        (by rw [mul_assoc,← mul_assoc y x,hy,one_mul])
        (by rw [mul_assoc,← mul_assoc z x,hz,one_mul])
      have hh := congrArg (z * ·) he.symm
      simpa only [← mul_assoc,hz,hy,one_mul] using hh
    have gcP (h : H) : Commute (g h) P := by
      apply uniqueL (Q * g h⁻¹) (g h * P) (P * g h)
      · rw [← mul_assoc,mul_assoc _ P,hpq,mul_one,hgi]
      · rw [← mul_assoc,mid,hgi]
    have cut (b c : ℕ) : P^b * Q^c = Q^(c-b) * P^(b-c) := by
      induction b generalizing c with
      | zero => simp
      | succ b ih =>
        cases c with
        | zero => simp
        | succ c =>
          rw [pow_succ,pow_succ' Q,mul_assoc,← mul_assoc P Q,hpq,one_mul,ih]
          simp
    let F : B H → N := fun x => Q^x.1 * P^x.2.1 * g x.2.2
    refine ⟨F,⟨by simp [F,hg1,diag],by simp [F,hg1],by simp [F,hg1],
      by simp [F,diag],?_⟩,?_⟩
    · rintro ⟨a,b,h⟩ ⟨c,d,k⟩
      change Q^(a+(c-b)) * P^(d+(b-c)) * g (h*k) =
        Q^a * P^b * g h * (Q^c * P^d * g k)
      rw [pow_add,Nat.add_comm d,pow_add,← hg]
      have comm := ((gcQ h).pow_right c).mul_right ((gcP h).pow_right d)
      rw [mul_assoc _ (g h),← mul_assoc (g h),comm.eq]
      have hh : P^b * (Q^c * (P^d * (g h * g k))) =
          Q^(c-b) * (P^(b-c) * (P^d * (g h * g k))) := by
        rw [← mul_assoc,cut,mul_assoc]
      simp only [mul_assoc,hh]
    · rintro f ⟨fe,fp,fq,fg,fm⟩
      have up (a : ℕ) : f (a,0,1) = Q^a := by
        induction a with
        | zero => simpa [diag] using fe
        | succ a ih =>
          rw [pow_succ,← ih,← fq,← fm]
          simp [prod]
      have down (b : ℕ) : f (0,b,1) = P^b := by
        induction b with
        | zero => simpa [diag] using fe
        | succ b ih =>
          rw [pow_succ',← ih,← fp,← fm]
          simp [prod]
      funext x
      rcases x with ⟨a,b,h⟩
      change _ = Q^a * P^b * g h
      rw [← up,← down,← fg,← fm,← fm]
      simp [prod,diag]

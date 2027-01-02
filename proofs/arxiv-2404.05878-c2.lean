import OMAStatements.S_arxiv_2404_05878_c2
open OMA.S_arxiv_2404_05878_c2
namespace QuarticChart
variable {K : Type} [Field K] {n : ℕ}

private theorem expand (p : P K n) (x y z i j k s : K) :
    val p (x+s*i) (y+s*j) (z+s*k) =
    val p x y z + s*diff p x y z i j k + s^2*rest p x y z i j k s := by
  induction p with
  | c => simp [val,diff,rest]
  | add p q ih jh => rw [val,ih,jh,val,diff,rest]; ring
  | mx p ih | my p ih | mz p ih => rw [val,ih,val,diff,rest]; ring

private theorem flat (p : P K n) (x y z : K) : diff p x y z 0 0 0 = 0 := by
  induction p <;> simp_all [diff]

end QuarticChart

open QuarticChart in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_05878_c2.main := by
  intro K _ q r
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨x,y,z,t⟩ ⟨_,hy,hz,_⟩
    dsimp only [chart,back] at *
    simp only [sub_add_cancel,div_mul_cancel₀ _ hy,div_mul_cancel₀ _ hz]
  · rintro ⟨x,y,z,t⟩ ⟨_,hy,hz,_⟩
    dsimp only [chart,back] at *
    simp only [add_sub_cancel_right,mul_div_cancel_right₀ _ hy,mul_div_cancel_right₀ _ hz]
  · intro a v s
    have hq := expand q a.x a.y 0 v.x v.y 0 s
    simp only [mul_zero,add_zero] at hq
    have hr := expand r a.x a.y a.z v.x v.y v.z s
    dsimp only [remainder,push,shift,chart]
    rw [hq,hr]
    congr 1 <;> ring
  · intro a b
    have J : jac (push q r a) = b.y * b.z := by
      dsimp only [jac,det4,minor,push,b]
      simp only [flat, mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one]
    refine ⟨J,?_⟩
    rintro ⟨hx,hy,hz,ht⟩
    rw [J,show a.x = b.x by rfl]
    field_simp

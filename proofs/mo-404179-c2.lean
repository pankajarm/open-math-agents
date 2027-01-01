import OMAStatements.S_mo_404179_c2
import Mathlib.Logic.Function.Iterate

open OMA.S_mo_404179_c2

namespace TorsionTowers

variable {p : ℕ} {A : Type} [AddCommGroup A]

private lemma killed (x : towers p A) (n : ℕ) : p^n • x.val n = 0 := by
  induction n with
  | zero => simpa using x.property.1
  | succ n ih => rw [pow_succ,mul_smul,x.property.2 n,ih]

private lemma liftPoint (hp : Function.Surjective (fun x : A => p • x))
    (n : ℕ) (a : A) (ha : p^n • a = 0) : ∃ x : towers p A, x.val n = a := by
  obtain ⟨s,hs⟩ := Function.surjective_iff_hasRightInverse.mp hp
  let x (i : ℕ) := if i ≤ n then p^(n-i) • a else s^[i-n] a
  have low (i : ℕ) (hi : i ≤ n) : x i = p^(n-i) • a := if_pos hi
  have high (i : ℕ) (hi : n ≤ i) : x i = s^[i-n] a := by
    rcases hi.eq_or_lt with h | h
    · subst i
      simp [x]
    · exact if_neg (not_le.mpr h)
  have hx : ∀ i, p • x (i+1) = x i := by
    intro i
    by_cases h : i < n
    · rw [low (i+1) h,low i h.le,← mul_smul,← pow_succ',show n-(i+1)+1=n-i by omega]
    · rw [high (i+1) (by omega),high i (by omega),show i+1-n=i-n+1 by omega,
        Function.iterate_succ_apply']
      exact hs _
  exact ⟨⟨x,by simpa [x] using ha,hx⟩,by simp [x]⟩

end TorsionTowers

open TorsionTowers

theorem OMA.solution : type_of% @OMA.S_mo_404179_c2.main := by
  intro p G A B _ _ _ _ _ _ _ _ σ idσ mulσ contσ
  let ρ (g : G) : towers p A →+ towers p A := {
    toFun := fun x => ⟨fun i => σ g (x.val i), by simp [x.property.1],
      fun n => by rw [← map_nsmul,x.property.2 n]⟩
    map_zero' := by apply Subtype.ext; funext i; exact map_zero (σ g)
    map_add' := by intro x y; apply Subtype.ext; funext i; exact map_add (σ g) _ _ }
  have one (x) : ρ 1 x = x := Subtype.ext (funext fun i => idσ (x.val i))
  have mul (g h x) : ρ (g*h) x = ρ g (ρ h x) :=
    Subtype.ext (funext fun i => mulσ g h (x.val i))
  have cont : Continuous (fun z : G × towers p A => ρ z.1 z.2) := by
    have c : Continuous (fun z : G × A => σ z.1 z.2) :=
      continuous_prod_of_discrete_right.mpr contσ
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact c.comp (continuous_fst.prodMk ((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_snd)))
  let δ (g : G) (f : towers p A →+ B) := f.comp (ρ g⁻¹)
  refine ⟨ρ,δ,cont,fun _ _ _ => rfl,one,mul,fun _ _ _ => rfl,?_,?_,?_,?_⟩
  · intro f
    ext x
    simp [δ,one]
  · intro g h f
    ext x
    simp [δ,mul]
  · intro f hf
    exact hf.comp (cont.comp (continuous_fst.inv.prodMk continuous_snd))
  · intro hp
    refine ⟨liftPoint hp,fun g => ⟨?_,?_⟩⟩
    · intro fixed n a ha
      obtain ⟨x,rfl⟩ := liftPoint hp n a ha
      exact congrArg (fun z : towers p A => z.val n) (fixed x)
    · intro fixed x
      exact Subtype.ext (funext fun n => fixed n _ (killed x n))

import OMAStatements.S_mo_363652_c2
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Choose
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

open OMA.S_mo_363652_c2

variable {k A B C : Type} [Field k] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module k A] [Module k B] [Module k C]

private theorem exactCard [Fintype A] [Fintype B] [Fintype C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (he : ∀ x, g x = 0 ↔ ∃ y, f y = x) :
    Fintype.card B = Fintype.card A * Fintype.card C := by
  classical
  choose s hs using hg
  let u : A × C → B := fun x => f x.1 + s x.2
  have eq (x : A × C) : g (u x) = x.2 := by
    dsimp [u]
    rw [map_add,(he _).mpr ⟨x.1,rfl⟩,zero_add,hs]
  have hb : Function.Bijective u := by
    constructor
    · rintro ⟨x,y⟩ ⟨a,b⟩ h
      have r : y = b := (eq (x,y)).symm.trans ((congrArg g h).trans (eq (a,b)))
      subst b
      have r := hf (show f x = f a from add_right_cancel h)
      rw [r]
    · intro b
      obtain ⟨a,ha⟩ := (he (b-s (g b))).mp (by rw [map_sub,hs,sub_self])
      exact ⟨(a,g b),show f a + _ = b by rw [ha,sub_add_cancel]⟩
  simpa using (Fintype.card_congr (Equiv.ofBijective u hb)).symm

private theorem inj {f : A →ₗ[k] B} (h : ∀ x, f x = 0 → x = 0) :
    Function.Injective f := by
  intro x y e
  exact sub_eq_zero.mp (h _ (by rw [map_sub,e,sub_self]))

private theorem same {a b : ℕ} [Fintype k]
    (h : Fintype.card k ^ a = Fintype.card k ^ b) : a = b := by
  rcases lt_trichotomy a b with ha|ha|ha
  · exact False.elim ((Nat.pow_lt_pow_right Fintype.one_lt_card ha).ne h)
  · exact ha
  exact False.elim ((Nat.pow_lt_pow_right Fintype.one_lt_card ha).ne h.symm)

private theorem law [Fintype k] {a b c d i : ℕ} (seq : cellLES k a b c d i) :
    c + i = a + 1 ∧ d + i = b := by
  obtain ⟨f,g,δ,h,hf,hh,hfg,hgδ,hδh,⟨z,rfl⟩|⟨nz,rfl⟩⟩ := seq
  · subst δ
    have sg : Function.Surjective g := fun x => (hgδ x).mp rfl
    have ih : Function.Injective h := inj fun x hx => by
      obtain ⟨y,hy⟩ := (hδh _).mp hx
      exact hy.symm
    constructor
    · apply same (k:=k)
      simpa [V,Fintype.card_fun,pow_succ] using exactCard f g hf sg hfg
    apply same (k:=k)
    simpa [V,Fintype.card_fun] using (Fintype.card_congr (Equiv.ofBijective h ⟨ih,hh⟩)).symm
  · have idel : Function.Injective δ := inj fun x hx => by
      by_contra hne
      apply nz
      apply LinearMap.ext
      intro y
      calc
        δ y = δ ((y/x) • x) := by rw [smul_eq_mul,div_mul_cancel₀ _ hne]
        _ = 0 := by rw [map_smul,hx,smul_zero]
    have sf : Function.Surjective f := by
      intro y
      apply (hfg y).mp
      apply idel
      rw [(hgδ _).mpr ⟨y,rfl⟩,map_zero]
    constructor
    · have e : a = c := same (k:=k) (by
        simpa [V,Fintype.card_fun] using Fintype.card_congr (Equiv.ofBijective f ⟨hf,sf⟩))
      omega
    apply same (k:=k)
    simpa [V,Fintype.card_fun,pow_succ,mul_comm] using (exactCard δ h idel hh hδh).symm

theorem OMA.solution : type_of% @OMA.S_mo_363652_c2.main := by
  intro k _ _ X base E O step hE hO he ho
  have count (mixed x n r) (b : Built base step mixed x n r) :
      E x + O x + 2*r = n := by
    induction b with
    | start => omega
    | even _ e ih =>
      have := law (he _ _ _ e)
      omega
    | odd _ _ o ih =>
      have := law (ho _ _ _ o)
      omega
  refine ⟨fun mixed x n r b => ⟨count _ _ _ _ b,?_⟩,?_⟩
  · have := count _ _ _ _ b
    omega
  intro x n r h
  have clean : O x = 0 ∧ r = 0 := by
    induction h with
    | start => exact ⟨hO,rfl⟩
    | even _ e ih =>
      have := law (he _ _ _ e)
      omega
    | odd _ ff _ _ => cases ff
  have := count _ _ _ _ h
  refine ⟨by omega,clean.1,clean.2,?_⟩
  intro m z g
  have := count _ _ _ _ g
  omega

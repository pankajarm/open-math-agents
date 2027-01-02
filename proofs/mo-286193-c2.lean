import OMAStatements.S_mo_286193_c2
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.Basic

open OMA.S_mo_286193_c2
open Fin.NatCast

theorem OMA.solution : type_of% @OMA.S_mo_286193_c2.main := by
  intro G R _ _ H
  let act (n m : ℕ) (f : Fin (m+1) → Fin (n+1)) :
      Quotient (orbit H n) → Quotient (orbit H m) :=
    Quotient.map (fun x => x ∘ f) (by
      rintro x y ⟨g,hg⟩
      exact ⟨g,fun i => hg (f i)⟩)
  let L (n m : ℕ) (f : Fin (m+1) → Fin (n+1)) := Finsupp.lmapDomain R R (act n m f)
  have basis (n m f x) (a : R) : L n m f (Finsupp.single (cls H x) a) =
      Finsupp.single (cls H (x ∘ f)) a := Finsupp.mapDomain_single
  have ident (n) : L n n id = LinearMap.id := by
    have h : act n n id = id := by
      funext x
      induction x using Quotient.inductionOn
      rfl
    rw [show L n n id = Finsupp.lmapDomain R R (act n n id) from rfl,h,Finsupp.lmapDomain_id]
  have comp (n m k f g) : L n k (f ∘ g) = (L m k g).comp (L n m f) := by
    have h : act n k (f ∘ g) = act m k g ∘ act n m f := by
      funext x
      induction x using Quotient.inductionOn
      rfl
    unfold L
    rw [h,Finsupp.lmapDomain_comp]
  refine ⟨?_,?_,L,basis,ident,comp,?_,?_⟩
  · intro u v
    constructor
    · intro eq
      obtain ⟨g,hg⟩ := Quotient.exact eq
      obtain ⟨h,h0⟩ := hg 0
      obtain ⟨k,h1⟩ := hg 1
      have he : 1 = g * h.val := by simpa [pair] using h0
      refine ⟨h⁻¹,k,?_⟩
      have e : h.val⁻¹ = g := by rw [← one_mul h.val⁻¹,he,mul_assoc,mul_inv_cancel,mul_one]
      simpa [pair,e] using h1
    · rintro ⟨h,k,rfl⟩
      apply Quotient.sound
      refine ⟨h.val,fun i => ?_⟩
      fin_cases i
      · exact ⟨h⁻¹,by simp [pair]⟩
      · exact ⟨k,by simp [pair]⟩
  · intro z
    induction z using Quotient.inductionOn with
    | _ x =>
      refine ⟨(x 0)⁻¹ * x 1,Quotient.sound ⟨(x 0)⁻¹,fun i => ⟨1,?_⟩⟩⟩
      fin_cases i <;> simp [pair]
  · intro n x
    have step (k : ℕ) : (L n n (fun i => i+1))^[k] x = L n n (fun i => i+k) x := by
      induction k with
      | zero =>
        simp only [Nat.cast_zero,add_zero]
        exact (LinearMap.congr_fun (ident n) x).symm
      | succ k ih =>
        rw [Function.iterate_succ_apply',ih,← LinearMap.comp_apply,← comp]
        congr 2
        funext i
        simp [Function.comp,add_comm,add_left_comm]
    have h : (fun i : Fin (n+1) => i + ((n+1 : ℕ) : Fin (n+1))) = id := by
      funext i
      rw [Fin.natCast_self,add_zero]
      rfl
    rw [step,h,ident]
    rfl
  · intro u a
    rw [basis]
    have h : cls H (pair u ∘ (fun i => i+1)) = cls H (pair u⁻¹) := by
      apply Quotient.sound
      refine ⟨u⁻¹,fun i => ⟨1,?_⟩⟩
      fin_cases i <;> simp [pair,Function.comp,show (1 : Fin 2) + 1 = 0 by decide]
    rw [h]

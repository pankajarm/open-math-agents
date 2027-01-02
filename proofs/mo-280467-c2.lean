import OMAStatements.S_mo_280467_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_280467_c2

variable {X : Type} {d : X → X → ℝ}

private theorem constants (d : X → X → ℝ) (c : ℝ) : Lip d (fun _ => c) :=
  ⟨|c|,0,abs_nonneg _,le_refl _,fun _ => le_refl _,by simp⟩

private theorem arith (h : ∀ x y, 0 ≤ d x y) (f g) (hf : Lip d f) (hg : Lip d g) :
    Lip d (fun x => f x - g x) ∧ Lip d (fun x => f x*g x) := by
  obtain ⟨M,L,hm,hl,bf,lf⟩ := hf
  obtain ⟨N,K,hn,hk,bg,lg⟩ := hg
  constructor
  · refine ⟨M+N,L+K,add_nonneg hm hn,add_nonneg hl hk,?_,?_⟩
    · intro x
      exact (abs_sub _ _).trans (add_le_add (bf x) (bg x))
    · intro x y
      rw [show f x - g x - (f y - g y) = (f x-f y)-(g x-g y) by ring, add_mul]
      exact (abs_sub _ _).trans (add_le_add (lf x y) (lg x y))
  · refine ⟨M*N,M*K+N*L,mul_nonneg hm hn,by positivity,?_,?_⟩
    · intro x
      rw [abs_mul]
      exact mul_le_mul (bf x) (bg x) (abs_nonneg _) hm
    · intro x y
      rw [show f x*g x - f y*g y = f x*(g x-g y)+g y*(f x-f y) by ring,
        add_mul,mul_assoc,mul_assoc]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (bf x) (lg x y) (abs_nonneg _) hm)
        (mul_le_mul (bg y) (lf x y) (abs_nonneg _) hn)

private theorem recInv (w : X → ℝ) (hw : Lip d w) (hone : ∀ x, 1 ≤ w x) :
    ∃ g, Lip d g ∧ ∀ x, g x * w x = 1 := by
  obtain ⟨_,K,_,hk,_,hl⟩ := hw
  have hp (x) : 0 < w x := lt_of_lt_of_le zero_lt_one (hone x)
  refine ⟨fun x => (w x)⁻¹, ⟨1,K,zero_le_one,hk,?_,?_⟩,
    fun x => inv_mul_cancel₀ (hp x).ne'⟩
  · intro x
    rw [abs_of_pos (inv_pos.mpr (hp x))]
    exact inv_le_one_of_one_le₀ (hone x)
  · intro x y
    have hprod := one_le_mul_of_one_le_of_one_le (hone x) (hone y)
    rw [show (w x)⁻¹ - (w y)⁻¹ = (w y - w x)/(w x*w y) by
      have h1 := (hp x).ne'
      have h2 := (hp y).ne'
      field_simp, abs_div, abs_of_pos (mul_pos (hp x) (hp y)),abs_sub_comm]
    exact (div_le_self (abs_nonneg _) hprod).trans (hl x y)

theorem OMA.solution : type_of% @OMA.S_mo_280467_c2.main := by
  intro X d hd hz hs ht
  refine ⟨constants d,arith hd,?_,?_⟩
  · intro u v hu hv
    have plus (f g : X → ℝ) (hf : Lip d f) (hg : Lip d g) :
        Lip d (fun x => f x + g x) := by
      simpa using (arith hd _ _ hf (arith hd _ _ (constants d 0) hg).1).1
    have sq (f) (hf : Lip d f) : Lip d (fun x => f x ^ 2) := by
      simpa [pow_two] using (arith hd _ _ hf hf).2
    exact recInv _ (plus _ _ (plus _ _ (constants d 1) (sq u hu)) (sq v hv))
      (fun x => by linarith [sq_nonneg (u x),sq_nonneg (v x)])
  · rintro f ⟨⟨M,hM,hb⟩,hc⟩ ε he
    obtain ⟨δ,hδ,hf⟩ := hc ε he
    let L := 2*M/δ
    have hL : 0 ≤ L := by unfold L; positivity
    let S (x : X) := Set.range (fun y => f y + L*d x y)
    let g (x : X) := sInf (S x)
    have ne (x) : (S x).Nonempty := ⟨_,x,rfl⟩
    have lo (x) : -M ≤ g x := by
      apply le_csInf (ne x)
      rintro _ ⟨y,rfl⟩
      exact le_add_of_le_of_nonneg (abs_le.mp (hb y)).1 (mul_nonneg hL (hd x y))
    have up (x y) : g x ≤ f y + L*d x y := by
      apply csInf_le _ (show f y + L*d x y ∈ S x from ⟨y,rfl⟩)
      refine ⟨-M,?_⟩
      rintro _ ⟨z,rfl⟩
      exact le_add_of_le_of_nonneg (abs_le.mp (hb z)).1 (mul_nonneg hL (hd x z))
    have top (x) : g x ≤ f x := by simpa [hz] using up x x
    have est (x y) : g x - g y ≤ L*d x y := by
      rw [sub_le_comm]
      apply le_csInf (ne y)
      rintro _ ⟨z,rfl⟩
      linarith [up x z,mul_le_mul_of_nonneg_left (ht x y z) hL]
    refine ⟨g,⟨M,L,hM,hL,fun x => abs_le.mpr ⟨lo x,(top x).trans (abs_le.mp (hb x)).2⟩,?_⟩,?_⟩
    · intro x y
      rw [abs_le]
      exact ⟨by linarith [est y x,hs x y,congrArg (L*·) (hs x y)],est x y⟩
    · intro x
      rw [abs_of_nonneg (sub_nonneg.mpr (top x)), sub_le_comm]
      apply le_csInf (ne x)
      rintro _ ⟨y,rfl⟩
      by_cases h : d x y < δ
      · linarith [(abs_le.mp (hf x y h)).2,mul_nonneg hL (hd x y)]
      · have hq : L * δ = 2*M := div_mul_cancel₀ _ hδ.ne'
        linarith [mul_le_mul_of_nonneg_left (le_of_not_gt h) hL,
          (abs_le.mp (hb x)).2,(abs_le.mp (hb y)).1]

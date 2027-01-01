import OMAStatements.S_mo_478194_c2
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Data.Complex.Basic

open OMA.S_mo_478194_c2

theorem OMA.solution : type_of% @OMA.S_mo_478194_c2.main := by
  classical
  intro K G _ _ π Γ d surj ε
  have onto : Function.Surjective (index d Γ) :=
    (QuotientGroup.mk'_surjective (Γ.map d)).comp surj
  choose s hs using onto
  have trivialΓ (a : G) (ha : a ∈ Γ) : index d Γ a = 1 :=
    (QuotientGroup.eq_one_iff (N := Γ.map d) (d a)).mpr ⟨a,ha,rfl⟩
  have trivialH (h : d.ker) : index d Γ h.val = 1 := by
    change QuotientGroup.mk' (Γ.map d) (d h.val) = 1
    rw [MonoidHom.mem_ker.mp h.property,map_one]
  have dec (x : G) : ∃ (a : G) (h : d.ker), a ∈ Γ ∧ x = a * (s (index d Γ x) * h.val) := by
    let b := s (index d Γ x)
    have eq : index d Γ x = index d Γ b := (hs _).symm
    have mem : d x / d b ∈ Γ.map d := QuotientGroup.eq_iff_div_mem.mp eq
    obtain ⟨a,ha,e⟩ := mem
    have ker : (a * b)⁻¹ * x ∈ d.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,map_mul,e,div_mul_cancel,inv_mul_cancel]
    refine ⟨a,⟨_,ker⟩,ha,?_⟩
    change x = a * (b * ((a * b)⁻¹ * x))
    rw [← mul_assoc,mul_inv_cancel_left]
  refine ⟨s,hs,?_,?_⟩
  · intro φ
    constructor
    · intro fam
      have chosen := dec
      choose a h ha decomp using chosen
      let F := fun x => φ (index d Γ x) (h x)
      have eval (b : G) (hb : b ∈ Γ) (i : classes d Γ) (k : d.ker) :
          F (b * (s i * k.val)) = φ i k := by
        let x := b * (s i * k.val)
        have eq : index d Γ x = i := by
          unfold x
          rw [map_mul,map_mul,trivialΓ _ hb,hs,trivialH,one_mul,mul_one]
        change φ (index d Γ x) (h x) = φ i k
        rw [eq]
        apply fam.1
        have e := decomp x
        rw [eq] at e
        have e' : s i * (h x).val = (a x)⁻¹ * (b * (s i * k.val)) :=
          (inv_mul_eq_iff_eq_mul.mpr e).symm
        rw [e',← mul_assoc (a x)⁻¹,mul_inv_cancel_right]
        exact Γ.mul_mem (Γ.inv_mem (ha x)) hb
      have rest (i) (k : d.ker) : F (s i * k.val) = φ i k := by
        simpa only [one_mul] using eval 1 Γ.one_mem i k
      refine ⟨F,⟨⟨?_,?_⟩,rest⟩,?_⟩
      · intro b hb x
        obtain ⟨c,k,hc,r⟩ := dec x
        rw [r,← mul_assoc,eval _ (Γ.mul_mem hb hc),eval _ hc]
      · intro x
        obtain ⟨c,k,hc,r⟩ := dec x
        rw [r,mul_assoc,mul_assoc (s _)]
        change F (c * (s (index d Γ x) * (k * ε).val)) = _
        rw [eval _ hc,eval _ hc,fam.2]
      · rintro F' ⟨g',res'⟩
        funext x
        obtain ⟨c,k,hc,r⟩ := dec x
        rw [r,g'.1 _ hc,res',eval _ hc]
    · rintro ⟨F,⟨g,r⟩,_⟩
      constructor
      · intro i h k hk
        rw [← r,← r]
        have e := g.1 _ hk (s i * k.val)
        rwa [inv_mul_cancel_right] at e
      · intro i h
        rw [← r,← r,Subgroup.coe_mul,← mul_assoc,g.2]
  · intro χ F gen T
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro a ha x
      unfold T
      rw [map_mul,trivialΓ _ ha,one_mul,gen.1 _ ha]
    · intro x
      unfold T
      rw [map_mul,trivialH,mul_one,gen.2,mul_neg]
    · intro h
      simp [T,trivialH]
    · intro i h
      unfold T
      rw [map_mul,hs,trivialH,mul_one]

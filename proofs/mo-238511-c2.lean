import OMAStatements.S_mo_238511_c2
import Mathlib.Algebra.Group.Prod

open OMA.S_mo_238511_c2

theorem OMA.solution : type_of% @OMA.S_mo_238511_c2.main := by
  intro F E B _ _ _ S hz
  have inner (u : F) : S.conjAct (S.inl u) = MulAut.conj u := by
    ext y
    apply S.inl_injective
    rw [S.inl_conjAct_comm, MulAut.conj_apply, map_mul, map_mul, map_inv]
  have inj : Function.Injective (S.rightHom.prod S.conjAct) := by
    apply (injective_iff_map_eq_one _).mpr
    intro x hx
    have k : x ∈ S.rightHom.ker := MonoidHom.mem_ker.mpr (congrArg Prod.fst hx)
    rw [← S.range_inl_eq_ker_rightHom] at k
    obtain ⟨u, rfl⟩ := k
    have c : S.conjAct (S.inl u) = 1 := congrArg Prod.snd hx
    rw [inner] at c
    have z : u ∈ Subgroup.center F := by
      apply Subgroup.mem_center_iff.mpr
      intro y
      have e : u * y * u⁻¹ = y := DFunLike.congr_fun c y
      exact (mul_inv_eq_iff_eq_mul.mp e).symm
    rw [hz, Subgroup.mem_bot] at z
    rw [z, map_one]
  let f := (outerMap F).comp S.conjAct
  have k : S.rightHom.ker ≤ f.ker := by
    rw [← S.range_inl_eq_ker_rightHom]
    rintro _ ⟨u, rfl⟩
    apply MonoidHom.mem_ker.mpr
    change outerMap F (S.conjAct (S.inl u)) = 1
    rw [inner]
    exact (QuotientGroup.eq_one_iff (N := inn F) _).mpr ⟨u, rfl⟩
  let ρ := S.rightHom.liftOfSurjective S.rightHom_surjective ⟨f, k⟩
  have eq (x : E) : ρ (S.rightHom x) = outerMap F (S.conjAct x) :=
    S.rightHom.liftOfRightInverse_comp_apply _ _ ⟨f, k⟩ x
  refine ⟨ρ, ⟨eq, ?_⟩, ?_⟩
  · intro b a
    constructor
    · intro ha
      obtain ⟨x, rfl⟩ := S.rightHom_surjective b
      have t : a * (S.conjAct x)⁻¹ ∈ inn F := by
        apply (QuotientGroup.eq_one_iff (N := inn F) _).mp
        change outerMap F (a * (S.conjAct x)⁻¹) = 1
        rw [map_mul, map_inv, ← eq, ha, mul_inv_cancel]
      obtain ⟨u, hu⟩ := t
      have h1 : S.rightHom (S.inl u * x) = S.rightHom x := by
        rw [map_mul, S.rightHom_inl, one_mul]
      have h2 : S.conjAct (S.inl u * x) = a := by
        rw [map_mul, inner]
        exact eq_mul_inv_iff_mul_eq.mp hu
      refine ⟨S.inl u * x, ⟨h1,h2⟩, ?_⟩
      rintro y ⟨h3,h4⟩
      exact inj (Prod.ext (h3.trans h1.symm) (h4.trans h2.symm))
    · rintro ⟨x, ⟨rfl,rfl⟩, _⟩
      exact eq x
  · intro σ hs
    apply MonoidHom.ext
    intro b
    obtain ⟨x, rfl⟩ := S.rightHom_surjective b
    exact (hs.1 x).trans (eq x).symm

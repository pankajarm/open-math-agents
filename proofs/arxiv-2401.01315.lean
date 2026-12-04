import OMAStatements.S_arxiv_2401_01315
import Mathlib

theorem OMA.W265.card_mulAut (K : Type) [Group K] [Finite K] :
    Nat.card (MulAut K) ≤ (Nat.card K - 1).factorial := by
  classical
  let r : MulAut K → Equiv.Perm {x : K // x ≠ 1} := fun e =>
    e.toEquiv.subtypeEquiv (fun x => by
      change x ≠ 1 ↔ e x ≠ 1
      rw [Ne, Ne, map_eq_one_iff e e.injective])
  have hr : Function.Injective r := by
    intro e₁ e₂ h
    ext x
    by_cases hx : x = 1
    · subst hx; simp
    · have := congrArg (fun σ : Equiv.Perm {x : K // x ≠ 1} => (σ ⟨x, hx⟩ : K)) h
      simpa [r] using this
  have hfin : Finite (Equiv.Perm {x : K // x ≠ 1}) := inferInstance
  calc Nat.card (MulAut K) ≤ Nat.card (Equiv.Perm {x : K // x ≠ 1}) :=
        Nat.card_le_card_of_injective r hr
    _ = (Nat.card {x : K // x ≠ 1}).factorial := Nat.card_perm
    _ = (Nat.card K - 1).factorial := by
        congr 1
        haveI := Fintype.ofFinite K
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
          Fintype.card_subtype_eq]

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_01315.main := by
  intro F G H _ _ _ _ ι φ hφ hker n i ⟨S, hSi, hSn⟩
  have hKF : Nat.card φ.ker ≤ Nat.card F := by
    rw [← hker]
    exact Nat.card_le_card_of_surjective ι.rangeRestrict ι.rangeRestrict_surjective
  haveI : Finite φ.ker := by
    rw [← hker]
    exact Finite.of_surjective ι.rangeRestrict ι.rangeRestrict_surjective
  let c : G →* MulAut φ.ker := MulAut.conjNormal
  let T : Subgroup G := S.comap φ ⊓ c.ker
  refine ⟨T, ?_, ?_⟩
  · have h1 : (S.comap φ).index = i := by rw [Subgroup.index_comap_of_surjective S hφ, hSi]
    have h2 : c.ker.index ≤ (Nat.card F - 1).factorial := by
      rw [Subgroup.index_ker]
      haveI : Finite (MulAut φ.ker) :=
        Finite.of_injective (fun e : MulAut φ.ker => e.toEquiv) (fun a b h => by
          ext x; exact congrArg (fun e : Equiv φ.ker φ.ker => (e x : G)) h)
      calc Nat.card c.range ≤ Nat.card (MulAut φ.ker) :=
            Nat.card_le_card_of_injective _ Subtype.val_injective
        _ ≤ (Nat.card φ.ker - 1).factorial := OMA.W265.card_mulAut _
        _ ≤ (Nat.card F - 1).factorial := Nat.factorial_le (Nat.sub_le_sub_right hKF 1)
    calc T.index ≤ (S.comap φ).index * c.ker.index := Subgroup.index_inf_le
      _ ≤ i * (Nat.card F - 1).factorial := by rw [h1]; exact Nat.mul_le_mul_left _ h2
  · let f : T →* S := (φ.comp T.subtype).codRestrict S (fun t => t.2.1)
    have hD : derivedSeries T n ≤ f.ker := by
      intro x hx
      have := map_derivedSeries_le_derivedSeries f n ⟨x, hx, rfl⟩
      rw [hSn, Subgroup.mem_bot] at this
      exact this
    rw [derivedSeries_succ, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro y _
    have hxk : (x : G) ∈ φ.ker := by
      have := hD hx
      rw [MonoidHom.mem_ker] at this
      exact congrArg Subtype.val this
    have hy : c y = 1 := y.2.2
    have := congrArg (fun e : MulAut φ.ker => ((e ⟨x, hxk⟩ : φ.ker) : G)) hy
    simp only [c, MulAut.conjNormal_apply, MulAut.one_apply] at this
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    calc (y : G) * x = (y : G) * x * (y : G)⁻¹ * y := by group
      _ = x * y := by rw [this]

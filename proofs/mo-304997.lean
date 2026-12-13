import OMAStatements.S_mo_304997
import Mathlib
-- Credit: @pankajarm

namespace OMA.X304997

open OMA.S_mo_304997

section
variable {G M : Type} [Group G] [Group M]
      {P : Subgroup G} {π : P →* M} {P' : Subgroup M}
      {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]
      {σ : P' → (V →ₗ[k] V)}

theorem pre_one (hσ1 : σ 1 = LinearMap.id) (F : PreimageIndRep G M P π P' k V σ)
    (p : P) (hp : π p = 1) (x : G) : F.1 (p.1 * x) = F.1 x := by
  have h1 : π p ∈ P' := by rw [hp]; exact P'.one_mem
  have h := F.2 p h1 x
  have e : (⟨π p, h1⟩ : P') = 1 := Subtype.ext hp
  rw [h, e, hσ1]
  rfl

theorem pre_eq (hσ1 : σ 1 = LinearMap.id) (F : PreimageIndRep G M P π P' k V σ)
    (p q : P) (hpq : π p = π q) (x : G) : F.1 (p.1 * x) = F.1 (q.1 * x) := by
  have h := pre_one hσ1 F (p * q⁻¹) (by rw [map_mul, map_inv, hpq, mul_inv_cancel]) (q.1 * x)
  rw [← h]
  simp [mul_assoc]

def phiFun (f : IndRep G P k (IndRep M P' k V σ) (infIndAction P π P' k V σ)) :
    PreimageIndRep G M P π P' k V σ :=
  ⟨fun g => (f.1 g).1 1, by
    intro p hp g
    have h := f.2 p g
    have h2 : (f.1 (p.1 * g)).1 1 = (infIndAction P π P' k V σ p (f.1 g)).1 1 :=
      congrArg (fun u => u.1 1) h
    show (f.1 (p.1 * g)).1 1 = _
    rw [h2]
    have h3 := (f.1 g).2 ⟨π p, hp⟩ 1
    simp only [mul_one] at h3
    rw [← h3]
    show (f.1 g).1 (1 * π p) = _
    rw [one_mul]⟩

noncomputable def psiFun (hπ : Function.Surjective π) (hσ1 : σ 1 = LinearMap.id)
    (F : PreimageIndRep G M P π P' k V σ) :
    IndRep G P k (IndRep M P' k V σ) (infIndAction P π P' k V σ) :=
  ⟨fun g => ⟨fun m => F.1 ((Function.surjInv hπ m).1 * g), by
      intro h m
      set s := Function.surjInv hπ
      have hs : ∀ m, π (s m) = m := Function.surjInv_eq hπ
      let p : P := s (h.1 * m) * (s m)⁻¹
      have hpv : π p = h.1 := by
        simp only [p, map_mul, map_inv, hs]; group
      have hp : π p ∈ P' := by rw [hpv]; exact h.2
      have e1 := F.2 p hp ((s m).1 * g)
      have e2 : (⟨π p, hp⟩ : P') = h := Subtype.ext hpv
      rw [e2] at e1
      rw [← e1]
      simp [p, mul_assoc]⟩, by
    intro p g
    apply Subtype.ext
    funext m
    show F.1 ((Function.surjInv hπ m).1 * (p.1 * g)) =
      F.1 ((Function.surjInv hπ (m * π p)).1 * g)
    have hs : ∀ m, π (Function.surjInv hπ m) = m := Function.surjInv_eq hπ
    rw [← mul_assoc]
    have := pre_eq hσ1 F (Function.surjInv hπ m * p) (Function.surjInv hπ (m * π p))
      (by rw [map_mul, hs, hs]) g
    simpa using this⟩

noncomputable def phiEquiv (hπ : Function.Surjective π) (hσ1 : σ 1 = LinearMap.id) :
    IndRep G P k (IndRep M P' k V σ) (infIndAction P π P' k V σ) ≃ₗ[k]
          PreimageIndRep G M P π P' k V σ where
  toFun := phiFun
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := psiFun hπ hσ1
  left_inv f := by
    apply Subtype.ext
    funext g
    apply Subtype.ext
    funext m
    show (f.1 ((Function.surjInv hπ m).1 * g)).1 1 = (f.1 g).1 m
    have h := f.2 (Function.surjInv hπ m) g
    have h2 : (f.1 ((Function.surjInv hπ m).1 * g)).1 1 =
        (infIndAction P π P' k V σ (Function.surjInv hπ m) (f.1 g)).1 1 :=
      congrArg (fun u => u.1 1) h
    rw [h2]
    show (f.1 g).1 (1 * π (Function.surjInv hπ m)) = _
    rw [one_mul, Function.surjInv_eq hπ m]
  right_inv F := by
    apply Subtype.ext
    funext g
    show F.1 ((Function.surjInv hπ 1).1 * g) = F.1 g
    exact pre_one hσ1 F _ (Function.surjInv_eq hπ 1) g

end

end OMA.X304997

theorem OMA.solution : type_of% @OMA.S_mo_304997.main := by
  intro G M _ _ P π P' k V _ _ _ σ hπ hσ1 _
  refine ⟨OMA.X304997.phiEquiv hπ hσ1, fun f g => rfl, fun f g g' => ?_⟩
  show (f.1 (g * g')).1 1 = (f.1 (g * g')).1 1
  rfl

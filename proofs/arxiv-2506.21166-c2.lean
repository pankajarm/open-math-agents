import OMAStatements.S_arxiv_2506_21166_c2

open OMA.S_arxiv_2506_21166_c2

namespace FibreObstruction

/-- A section as sets suffices for the count. -/
private noncomputable def splitKer {L M N : Type}
    [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
    (f : L →+ M) (g : M →+ N) (hf : Function.Surjective f) :
    Kernel (g.comp f) ≃ Kernel g × Kernel f := by
  choose s hs using hf
  exact
    { toFun := fun x => (⟨f x.val, x.property⟩, ⟨x.val - s (f x.val), by
        rw [map_sub, hs, sub_self]⟩)
      invFun := fun p => ⟨p.2.val + s p.1.val, by
        rw [AddMonoidHom.comp_apply, map_add, p.2.property, zero_add, hs, p.1.property]⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun p => by
        apply Prod.ext <;> apply Subtype.ext <;> simp [p.2.property,hs] }

private theorem count {d : ℕ} {G I : Type} [AddCommGroup G] [Fintype G]
    (hd : 3 ≤ d) (M : Monodromy d G I) :
    ∃ t : ℕ, 2 ≤ t ∧ d = Fintype.card G * t := by
  classical
  obtain ⟨x₀,h₀⟩ := M.onto 0
  have lifts (g : G) : ∃ i, M.shift i = g := by
    obtain ⟨y,hy⟩ := M.onto g
    obtain ⟨i,hi⟩ := M.trans x₀ y
    exact ⟨i, by simpa [hi,hy,h₀] using (M.equivariant i x₀).symm⟩
  choose j hj using lifts
  let F := {x : Fin d // M.label x = 0}
  let pack : G × F ≃ Fin d :=
    { toFun := fun p => M.act (j p.1) p.2.val
      invFun := fun x => (M.label x, ⟨(M.act (j (M.label x))).symm x, by
        have h := M.equivariant (j (M.label x)) ((M.act (j (M.label x))).symm x)
        rw [Equiv.apply_symm_apply,hj] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm)⟩)
      left_inv := fun p => by
        have lab : M.label (M.act (j p.1) p.2.val) = p.1 := by
          rw [M.equivariant,hj,p.2.property,add_zero]
        exact Prod.ext lab (Subtype.ext (by dsimp; rw [lab, Equiv.symm_apply_apply]))
      right_inv := fun x => Equiv.apply_symm_apply _ _ }
  have eq := (Fintype.card_congr pack).symm
  rw [Fintype.card_fin, Fintype.card_prod] at eq
  refine ⟨Fintype.card F, ?_, eq⟩
  by_contra small
  have one : Fintype.card F = 1 := by
    have : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨⟨x₀,h₀⟩⟩
    omega
  rw [one,mul_one] at eq
  have inj := ((Fintype.bijective_iff_surjective_and_card M.label).mpr
    ⟨M.onto, by rw [Fintype.card_fin,eq]⟩).1
  have commute (i : I) : Deck M.act (M.act i) := by
    intro j' x
    apply inj
    simp only [M.equivariant]
    exact add_left_comm _ _ _
  obtain ⟨a,ha⟩ := M.trans x₀ ⟨0, by omega⟩
  obtain ⟨b,hb⟩ := M.trans x₀ ⟨1, by omega⟩
  obtain ⟨c,hc⟩ := M.trans x₀ ⟨2, by omega⟩
  rcases M.deckBound _ _ _ (commute a) (commute b) (commute c) with h|h|h
  · rw [h,hb] at ha
    have bad : (1 : ℕ) = 0 := congrArg Fin.val ha
    omega
  · rw [h,hc] at ha
    have bad : (2 : ℕ) = 0 := congrArg Fin.val ha
    omega
  · rw [h,hc] at hb
    have bad : (2 : ℕ) = 1 := congrArg Fin.val hb
    omega

end FibreObstruction

open FibreObstruction in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_21166_c2.main := by
  intro d h e hd hh J A B _ _ _ u φ v _ _ _ _ hu hφ comp dual tors expo G _ _ I M labels
  have ed : e ∣ d := by
    apply (expo d).mpr
    intro a ha
    obtain ⟨x,hx⟩ := hu a
    rw [← hx, ← map_nsmul, ← comp, hx, ha, map_zero, map_zero]
  let split : {x : J // d • x = 0} ≃ Kernel v × Kernel φ × Kernel u :=
    (Equiv.subtypeEquivRight (fun x => by
      change d • x = 0 ↔ v (φ (u x)) = 0
      rw [comp])).trans ((splitKer (φ.comp u) v (hφ.comp hu)).trans
        (Equiv.prodCongr (Equiv.refl _) (splitKer u φ hu)))
  have card := Fintype.card_congr split
  rw [tors,Fintype.card_prod,Fintype.card_prod,dual,← labels] at card
  obtain ⟨t,ht,dt⟩ := count hd M
  have K : Fintype.card (Kernel φ) = t ^ 2 * d ^ (2 * h - 2) := by
    apply Nat.mul_left_cancel (Nat.pow_pos (n := 2) (Fintype.card_pos (α := G)))
    calc
      _ = d ^ (2 * h) := by rw [card]; ring
      _ = d ^ 2 * d ^ (2 * h - 2) := by
        rw [← pow_add, show 2 + (2 * h - 2) = 2 * h by omega]
      _ = _ := by rw [dt]; ring
  have H : 4 * d ^ (2 * h - 2) ≤ Fintype.card (Kernel φ) := by
    rw [K]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht 2)
  refine ⟨ed,⟨t,ht,dt,K⟩,H,?_,?_⟩
  · rw [K]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ed _) _
  · have pos : 0 < d := by omega
    have pd := Nat.pow_pos (n := 2*h-2) pos
    have le := Nat.pow_le_pow_left (Nat.le_of_dvd pos ed) (2*h-2)
    omega

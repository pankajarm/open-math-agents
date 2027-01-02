import OMAStatements.S_mo_404537_c2
import Mathlib

open OMA.S_mo_404537_c2 Matrix

namespace P404537

variable {n : ℕ} {F : Type} [Field F] [StarRing F]

/-- determinant with values in the norm-one group -/
def D : unitaryGroup (Fin n) F →* unitary F :=
  (Matrix.detMonoidHom.comp (unitaryGroup (Fin n) F).subtype).codRestrict (unitary F)
    (fun g => det_of_mem_unitary g.2)

lemma D_coe (g : unitaryGroup (Fin n) F) : ((D g : unitary F) : F) = (g : Matrix (Fin n) (Fin n) F).det := rfl

/-- the diagonal matrix `(w, 1, ..., 1)` -/
def dg (i : Fin n) (w : unitary F) : unitaryGroup (Fin n) F :=
  ⟨diagonal (Function.update (fun _ => (1 : F)) i w), by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]⟩

lemma D_dg (i : Fin n) (w : unitary F) : D (dg i w) = w := by
  apply Subtype.ext
  rw [D_coe]
  show (diagonal (Function.update (fun _ => (1 : F)) i w)).det = w
  rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
  simp

lemma D_surj (hn : 0 < n) : Function.Surjective (D (n := n) (F := F)) := fun w =>
  ⟨dg ⟨0, hn⟩ w, D_dg _ w⟩

/-- scalar unitary matrices -/
def sc (w : unitary F) : unitaryGroup (Fin n) F :=
  ⟨(w : F) • (1 : Matrix (Fin n) (Fin n) F), by
    rw [mem_unitaryGroup_iff', star_smul, star_one, smul_mul_smul_comm, one_mul,
      Unitary.coe_star_mul_self, one_smul]⟩

lemma D_sc (w : unitary F) : D (sc (n := n) w) = w ^ n := by
  apply Subtype.ext
  rw [D_coe]
  show ((w : F) • (1 : Matrix (Fin n) (Fin n) F)).det = _
  rw [det_smul]; simp

lemma N_eq (hn : 0 < n) :
    scalarSU n F = ((powMonoidHom n : unitary F →* unitary F).range).comap D := by
  apply le_antisymm
  · rw [scalarSU, Subgroup.closure_le]
    rintro g (⟨u, hu⟩ | hg)
    · have h1 := mem_unitaryGroup_iff'.1 g.2
      rw [hu, star_smul, star_one, smul_mul_smul_comm, one_mul] at h1
      have h2 : star u * u = 1 := by
        have := congrFun (congrFun h1 ⟨0, hn⟩) ⟨0, hn⟩
        simpa using this
      have hw : u ∈ unitary F := ⟨h2, by rw [mul_comm]; exact h2⟩
      refine ⟨⟨u, hw⟩, ?_⟩
      have : g = sc ⟨u, hw⟩ := Subtype.ext hu
      rw [this, D_sc]; rfl
    · refine ⟨1, ?_⟩
      rw [map_one]
      apply Subtype.ext
      rw [D_coe]
      exact (mem_specialUnitaryGroup_iff.1 hg).2.symm
  · rintro g ⟨w, hw⟩
    have hw' : w ^ n = D g := hw
    have e : g = sc w * ((sc w)⁻¹ * g) := by rw [mul_inv_cancel_left]
    rw [e]
    refine mul_mem (Subgroup.subset_closure (Or.inl ⟨w, rfl⟩)) (Subgroup.subset_closure (Or.inr ?_))
    rw [mem_specialUnitaryGroup_iff]
    refine ⟨((sc w)⁻¹ * g).2, ?_⟩
    rw [← D_coe, map_mul, map_inv, D_sc, hw', inv_mul_cancel]
    rfl

instance [Finite F] : IsCyclic (unitary F) :=
  isCyclic_of_injective (Unitary.toUnits (R := F)) Unitary.toUnits_injective

lemma card_U [Fintype F] {q : ℕ} (hF : Fintype.card F = q ^ 2) (hs : ∀ x : F, star x = x ^ q) :
    Nat.card (unitary F) = q + 1 := by
  have hq : 1 < q := by
    have := Fintype.one_lt_card (α := F)
    rw [hF] at this
    by_contra h
    have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl <;> simp at *
  have hc : Nat.card Fˣ = (q + 1) * (q - 1) := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, hF]
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    simp; ring_nf; omega
  have h1 : Nat.card (unitary F) = Nat.card (powMonoidHom (q + 1) : Fˣ →* Fˣ).ker := by
    have hmem : ∀ x : F, x ∈ unitary F ↔ x ^ (q + 1) = 1 := by
      intro x
      rw [pow_succ, ← hs]
      exact ⟨fun h => h.1, fun h => ⟨h, by rw [mul_comm]; exact h⟩⟩
    refine Nat.card_congr
      { toFun := fun x => ⟨Unitary.toUnits x, ?_⟩
        invFun := fun u => ⟨((u : Fˣ) : F), ?_⟩
        left_inv := fun x => rfl
        right_inv := fun u => Subtype.ext (Units.ext rfl) }
    · rw [MonoidHom.mem_ker]
      exact Units.ext (by simpa using (hmem _).1 x.2)
    · rw [hmem]
      have := congrArg Units.val (MonoidHom.mem_ker.1 u.2)
      simpa using this
  have h2 := IsCyclic.index_powMonoidHom_ker (G := Fˣ) (q + 1)
  have h3 := Subgroup.card_mul_index (powMonoidHom (q + 1) : Fˣ →* Fˣ).ker
  rw [h2, hc, Nat.gcd_eq_right (Dvd.intro _ rfl), Nat.mul_div_cancel_left _ (Nat.succ_pos q)] at h3
  rw [h1]
  exact Nat.eq_of_mul_eq_mul_right (by omega) h3

end P404537

open P404537 in
theorem OMA.solution : type_of% @OMA.S_mo_404537_c2.main := by
  intro n q F _ _ _ hn hF hs
  have hc := card_U hF hs
  have hN := N_eq (F := F) hn
  refine ⟨hc, ?_, ?_, fun g => ?_, ?_⟩
  · rw [hN]; infer_instance
  · rw [hN, Subgroup.index_comap_of_surjective _ (D_surj hn), IsCyclic.index_powMonoidHom_range, hc,
      Nat.gcd_comm]
  · rw [hN]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, w.2, (congrArg Subtype.val hw).symm⟩
    · rintro ⟨w, hw, h⟩
      exact ⟨⟨w, hw⟩, Subtype.ext h.symm⟩
  · obtain ⟨z, hz⟩ := IsCyclic.exists_monoid_generator (α := unitary F)
    refine ⟨dg ⟨0, hn⟩ z, _, rfl, fun h => ?_⟩
    obtain ⟨k, hk⟩ := Submonoid.mem_powers_iff _ _ |>.1 (hz (D h))
    refine ⟨k, (dg ⟨0, hn⟩ z ^ k)⁻¹ * h, ?_, by rw [mul_inv_cancel_left]⟩
    rw [hN, Subgroup.mem_comap, map_mul, map_inv, map_pow, D_dg, hk, inv_mul_cancel]
    exact one_mem _

import OMAStatements.S_mo_485050
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace OMA.S_mo_485050.Proof

/-! ### Basic group and conjugacy lemmas -/

private lemma inv_one (G : GroupData) : G.inv G.one = G.one := by
  have h := G.mul_inv G.one
  rw [G.one_mul] at h
  exact h

private lemma inv_inv (G : GroupData) (g : G.Carrier) : G.inv (G.inv g) = g := by
  calc G.inv (G.inv g) = G.mul (G.inv (G.inv g)) G.one := (G.mul_one _).symm
    _ = G.mul (G.inv (G.inv g)) (G.mul (G.inv g) g) := by rw [G.inv_mul]
    _ = G.mul (G.mul (G.inv (G.inv g)) (G.inv g)) g := (G.mul_assoc _ _ _).symm
    _ = G.mul G.one g := by rw [G.inv_mul]
    _ = g := G.one_mul g

private lemma inv_mul_rev (G : GroupData) (g h : G.Carrier) :
    G.inv (G.mul g h) = G.mul (G.inv h) (G.inv g) := by
  have h1 : G.mul (G.mul (G.inv h) (G.inv g)) (G.mul g h) = G.one := by
    rw [G.mul_assoc, ← G.mul_assoc (G.inv g) g h, G.inv_mul, G.one_mul, G.inv_mul]
  calc G.inv (G.mul g h) = G.mul G.one (G.inv (G.mul g h)) := (G.one_mul _).symm
    _ = G.mul (G.mul (G.mul (G.inv h) (G.inv g)) (G.mul g h)) (G.inv (G.mul g h)) := by rw [h1]
    _ = G.mul (G.mul (G.inv h) (G.inv g)) (G.mul (G.mul g h) (G.inv (G.mul g h))) := G.mul_assoc _ _ _
    _ = G.mul (G.mul (G.inv h) (G.inv g)) G.one := by rw [G.mul_inv]
    _ = G.mul (G.inv h) (G.inv g) := G.mul_one _

private lemma conj_refl (G : GroupData) (H : G.Carrier → Prop) : Conjugate G H H := by
  refine ⟨G.one, fun x => ?_⟩
  rw [inv_one, G.one_mul, G.mul_one]

private lemma conj_symm {G : GroupData} {H₁ H₂ : G.Carrier → Prop}
    (h : Conjugate G H₁ H₂) : Conjugate G H₂ H₁ := by
  rcases h with ⟨g, hg⟩
  refine ⟨G.inv g, fun x => ?_⟩
  have h1 := hg (G.mul g (G.mul x (G.inv g)))
  have h2 : G.mul (G.inv g) (G.mul (G.mul g (G.mul x (G.inv g))) g) = x := by
    rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.mul_assoc, G.inv_mul, G.mul_one]
  rw [h2] at h1
  rw [inv_inv]
  exact h1.symm

private lemma conj_trans {G : GroupData} {H₁ H₂ H₃ : G.Carrier → Prop}
    (h1 : Conjugate G H₁ H₂) (h2 : Conjugate G H₂ H₃) : Conjugate G H₁ H₃ := by
  rcases h1 with ⟨g₁, hg₁⟩
  rcases h2 with ⟨g₂, hg₂⟩
  refine ⟨G.mul g₁ g₂, fun x => ?_⟩
  rw [hg₁ x, hg₂ (G.mul (G.inv g₁) (G.mul x g₁)), inv_mul_rev]
  have hEq : G.mul (G.inv g₂) (G.mul (G.mul (G.inv g₁) (G.mul x g₁)) g₂) =
      G.mul (G.mul (G.inv g₂) (G.inv g₁)) (G.mul x (G.mul g₁ g₂)) := by
    simp only [G.mul_assoc]
  rw [hEq]

private lemma stab_act_conj {G : GroupData} (A : GroupAction G) (g : G.Carrier) (p : A.Space) :
    Conjugate G (Stab A (A.act g p)) (Stab A p) := by
  refine ⟨g, fun x => ?_⟩
  simp only [Stab]
  constructor
  · intro h
    calc A.act (G.mul (G.inv g) (G.mul x g)) p
        = A.act (G.inv g) (A.act x (A.act g p)) := by rw [A.act_mul, A.act_mul]
      _ = A.act (G.inv g) (A.act g p) := by rw [h]
      _ = A.act (G.mul (G.inv g) g) p := (A.act_mul _ _ _).symm
      _ = p := by rw [G.inv_mul, A.act_one]
  · intro h
    calc A.act x (A.act g p)
        = A.act G.one (A.act x (A.act g p)) := (A.act_one _).symm
      _ = A.act (G.mul g (G.inv g)) (A.act x (A.act g p)) := by rw [G.mul_inv]
      _ = A.act g (A.act (G.mul (G.inv g) (G.mul x g)) p) := by
            rw [A.act_mul, A.act_mul, A.act_mul]
      _ = A.act g p := by rw [h]

/-! ### Parts 1–5 -/

private lemma part1 (G : GroupData) (A : GroupAction G) (E : G.Carrier → Prop)
    (g : G.Carrier) (p : A.Space) :
    OrbitStratum A E (A.act g p) ↔ OrbitStratum A E p := by
  have h := stab_act_conj A g p
  exact ⟨fun h1 => conj_trans (conj_symm h) h1, fun h2 => conj_trans h h2⟩

private lemma part2 (G : GroupData) (A : GroupAction G) (E₁ E₂ : G.Carrier → Prop) :
    (Conjugate G E₁ E₂ → ∀ p : A.Space, OrbitStratum A E₁ p ↔ OrbitStratum A E₂ p) ∧
    (¬ Conjugate G E₁ E₂ → ∀ p : A.Space, ¬ (OrbitStratum A E₁ p ∧ OrbitStratum A E₂ p)) := by
  refine ⟨fun h p => ⟨fun h1 => conj_trans h1 h, fun h2 => conj_trans h2 (conj_symm h)⟩,
          fun hno p ⟨h1, h2⟩ => hno (conj_trans (conj_symm h1) h2)⟩

private lemma part3 (G : GroupData) (A : GroupAction G) (D : OrbitDimSystem A)
    (hfin : ∀ p : A.Space, IsFiniteSub G (Stab A p)) (p : A.Space) :
    D.orbitDim p = D.dimG ∧ D.IsClosedOrbit p := by
  have hall : ∀ q : A.Space, D.orbitDim q = D.dimG := by
    intro q
    have h0 := D.finite_stab_dim_zero q (hfin q)
    have hsum := D.orbit_stabilizer_dim q
    omega
  refine ⟨hall p, D.closed_of_minimal_dim p fun q hlt => ?_⟩
  rw [hall q, hall p] at hlt
  exact Nat.lt_irrefl _ hlt

private lemma part4 (G : GroupData) (H K : G.Carrier → Prop)
    (hfin : IsFiniteSub G H) (hsub : ∀ x, K x → H x) :
    Conjugate G K H ↔ ∀ x, K x ↔ H x := by
  constructor
  · rintro ⟨g, hg⟩
    rcases hfin with ⟨n, toFin, ofFin, hleft, hright⟩
    -- Define f : Fin n → Fin n via x ↦ g * x * g⁻¹ (which maps H into K ⊆ H)
    have hmap : ∀ a : { x : G.Carrier // H x }, K (G.mul g (G.mul a.1 (G.inv g))) := by
      intro a
      rw [hg]
      have hEq : G.mul (G.inv g) (G.mul (G.mul g (G.mul a.1 (G.inv g))) g) = a.1 := by
        rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.mul_assoc, G.inv_mul, G.mul_one]
      rw [hEq]
      exact a.2
    let f : Fin n → Fin n := fun i =>
      toFin ⟨G.mul g (G.mul (ofFin i).1 (G.inv g)), hsub _ (hmap (ofFin i))⟩
    have hfinj : Function.Injective f := by
      intro i j hij
      have h1 := congr_arg ofFin hij
      simp only [f, hleft] at h1
      have h2 : G.mul g (G.mul (ofFin i).1 (G.inv g)) = G.mul g (G.mul (ofFin j).1 (G.inv g)) :=
        congr_arg Subtype.val h1
      have h3 : (ofFin i).1 = (ofFin j).1 := by
        have hL := congr_arg (fun z => G.mul (G.inv g) (G.mul z g)) h2
        have hsimp : ∀ z : G.Carrier,
            G.mul (G.inv g) (G.mul (G.mul g (G.mul z (G.inv g))) g) = z := fun z => by
          rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.mul_assoc, G.inv_mul, G.mul_one]
        simpa only [hsimp] using hL
      have h4 : ofFin i = ofFin j := Subtype.ext h3
      have h5 := congr_arg toFin h4
      simpa only [hright] using h5
    have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
    intro x
    refine ⟨hsub x, fun hx => ?_⟩
    rcases hfsurj (toFin ⟨x, hx⟩) with ⟨i, hi⟩
    have h1 := congr_arg ofFin hi
    simp only [f, hleft] at h1
    have h2 : G.mul g (G.mul (ofFin i).1 (G.inv g)) = x := congr_arg Subtype.val h1
    rw [← h2]
    exact hmap (ofFin i)
  · intro hiff
    refine ⟨G.one, fun x => ?_⟩
    rw [inv_one, G.one_mul, G.mul_one]
    exact hiff x

private lemma part5 (G : GroupData) (A : GroupAction G) (E : G.Carrier → Prop)
    (hfin : ∀ p : A.Space, IsFiniteSub G (Stab A p))
    (p : A.Space) (hpE : OrbitStratum A E p) (S : LunaSliceAt A p) :
    SmoothInSlice S (OrbitStratum A E) ∧
    ∀ (g : G.Carrier) (s : S.Slice),
      OrbitStratum A E (A.act g (S.embed s)) ↔ FixedLocus S.rep (S.chart s) := by
  have hlin : IsLinearSubspace S.rep (FixedLocus S.rep) :=
    ⟨fun h hh => S.rep.act_zero h hh,
     fun u v hu hv h hh => by rw [S.rep.act_add h hh, hu h hh, hv h hh],
     fun c v hv h hh => by rw [S.rep.act_smul h hh, hv h hh]⟩
  have hiff : ∀ (g : G.Carrier) (s : S.Slice),
      OrbitStratum A E (A.act g (S.embed s)) ↔ FixedLocus S.rep (S.chart s) := by
    intro g s
    rw [part1 G A E g (S.embed s)]
    have h1 : OrbitStratum A E (S.embed s) ↔ Conjugate G (Stab A (S.embed s)) (Stab A p) :=
      ⟨fun h => conj_trans h (conj_symm hpE), fun h => conj_trans h hpE⟩
    rw [h1, part4 G (Stab A p) (Stab A (S.embed s)) (hfin p) (S.stab_subset s)]
    constructor
    · intro h h' hh'
      exact (S.chart_stab s h' hh').mp ((h h').mpr hh')
    · intro h x
      refine ⟨S.stab_subset s x, fun hx => (S.chart_stab s x hx).mpr (h x hx)⟩
  exact ⟨⟨FixedLocus S.rep, hlin, hiff⟩, hiff⟩

end OMA.S_mo_485050.Proof

theorem OMA.solution : type_of% @OMA.S_mo_485050.main :=
  ⟨OMA.S_mo_485050.Proof.part1,
   OMA.S_mo_485050.Proof.part2,
   OMA.S_mo_485050.Proof.part3,
   OMA.S_mo_485050.Proof.part4,
   OMA.S_mo_485050.Proof.part5⟩

import OMAStatements.S_mo_447346

namespace OMA.S_mo_447346.Proof

open OMA.S_mo_447346

/-! ### Basic `AbGrp` and `AbHom` helpers -/

private theorem ab_add_zero (G : AbGrp) (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_add_neg_cancel (G : AbGrp) (a : G.Carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm]; exact G.neg_add_cancel a

private theorem ab_eq_of_sub_eq_zero (G : AbGrp) {a b : G.Carrier}
    (h : G.add a (G.neg b) = G.zero) : a = b := by
  have h1 := congrArg (fun x => G.add x b) h
  rw [G.add_assoc, G.neg_add_cancel, ab_add_zero, G.zero_add] at h1
  exact h1

private theorem ab_inj_of_ker_zero {G H : AbGrp} (f : AbHom G H)
    (hker : ∀ x, f.toFun x = H.zero → x = G.zero) : IsAbInj f := by
  intro a b hab
  have hsub : f.toFun (G.add a (G.neg b)) = H.zero := by
    rw [f.map_add, f.map_neg, hab, ab_add_neg_cancel]
  exact ab_eq_of_sub_eq_zero G (hker _ hsub)

private def abHomComp {A B C : AbGrp} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add := fun a b => by rw [f.map_add, g.map_add]
  map_neg := fun a => by rw [f.map_neg, g.map_neg]

private theorem abIso_comp {A B C : AbGrp} {f : AbHom A B} {g : AbHom B C}
    (hf : IsAbIso f) (hg : IsAbIso g) : IsAbIso (abHomComp g f) := by
  constructor
  · intro a₁ a₂ heq
    exact hf.1 a₁ a₂ (hg.1 _ _ heq)
  · intro c
    rcases hg.2 c with ⟨b, rfl⟩
    rcases hf.2 b with ⟨a, rfl⟩
    exact ⟨a, rfl⟩

private noncomputable def abHomInv {A B : AbGrp} (f : AbHom A B) (hf : IsAbIso f) : AbHom B A where
  toFun := fun b => Classical.choose (hf.2 b)
  map_zero := hf.1 _ _ (by rw [Classical.choose_spec (hf.2 B.zero), f.map_zero])
  map_add := fun b₁ b₂ => hf.1 _ _ (by
    rw [Classical.choose_spec (hf.2 (B.add b₁ b₂)), f.map_add,
        Classical.choose_spec (hf.2 b₁), Classical.choose_spec (hf.2 b₂)])
  map_neg := fun b => hf.1 _ _ (by
    rw [Classical.choose_spec (hf.2 (B.neg b)), f.map_neg, Classical.choose_spec (hf.2 b)])

private theorem abHomInv_iso {A B : AbGrp} (f : AbHom A B) (hf : IsAbIso f) :
    IsAbIso (abHomInv f hf) := by
  constructor
  · intro b₁ b₂ heq
    have h1 := congrArg f.toFun heq
    simp only [abHomInv] at h1
    rw [Classical.choose_spec (hf.2 b₁), Classical.choose_spec (hf.2 b₂)] at h1
    exact h1
  · intro a
    exact ⟨f.toFun a, hf.1 _ _ (Classical.choose_spec (hf.2 (f.toFun a)))⟩

private theorem abIso_symm {A B : AbGrp} (h : AbIso A B) : AbIso B A := by
  rcases h with ⟨f, hf⟩
  exact ⟨abHomInv f hf, abHomInv_iso f hf⟩

private theorem abIso_trans {A B C : AbGrp} (h1 : AbIso A B) (h2 : AbIso B C) : AbIso A C := by
  rcases h1 with ⟨f, hf⟩
  rcases h2 with ⟨g, hg⟩
  exact ⟨abHomComp g f, abIso_comp hf hg⟩

private theorem not_isAbZero_of_iso_Z {A : AbGrp} (h : AbIso A ZGrp) : ¬ IsAbZero A := by
  rcases h with ⟨f, hf⟩
  intro hzero
  rcases hf.2 (1 : Int) with ⟨a, ha⟩
  rw [hzero a, f.map_zero] at ha
  change (0 : Int) = 1 at ha
  omega

/-! ### Part 1: Retract splitting and Five Lemma for `LESMorphism` -/

private theorem part1a (A B : AbGrp) (s : AbHom A B) (r : AbHom B A)
    (h : ∀ a, r.toFun (s.toFun a) = a) :
    IsAbInj s ∧ IsAbSurj r ∧ (IsAbIso s ↔ IsAbSurj s) := by
  have hinj : IsAbInj s := fun a₁ a₂ heq => by
    have h1 := congrArg r.toFun heq
    rw [h a₁, h a₂] at h1
    exact h1
  refine ⟨hinj, fun a => ⟨s.toFun a, h a⟩, ⟨fun hi => hi.2, fun hs => ⟨hinj, hs⟩⟩⟩

private theorem part1b (L1 L2 : HomotopyLES) (M : LESMorphism L1 L2)
    (hF : ∀ k, IsAbIso (M.fF k)) (hE : ∀ k, IsAbIso (M.fE k)) :
    ∀ k, 1 ≤ k → IsAbIso (M.fB k) := by
  intro k hk
  rcases k with _ | m
  · omega
  · constructor
    · apply ab_inj_of_ker_zero
      intro x hx
      have hbdry2 : (L2.bdry m).toFun ((M.fB (m + 1)).toFun x) = (L2.F m).zero := by
        rw [hx, (L2.bdry m).map_zero]
      rw [M.comm_bdry m x] at hbdry2
      have hbdry1 : (L1.bdry m).toFun x = (L1.F m).zero :=
        (hF m).1 _ _ (hbdry2.trans (M.fF m).map_zero.symm)
      rcases (L1.exact_B m x).mp hbdry1 with ⟨e1, he1⟩
      have hp2 : (L2.p (m + 1)).toFun ((M.fE (m + 1)).toFun e1) = (L2.B (m + 1)).zero := by
        rw [M.comm_p (m + 1) e1, he1, hx]
      rcases (L2.exact_E (m + 1) _).mp hp2 with ⟨f2, hf2⟩
      rcases (hF (m + 1)).2 f2 with ⟨f1, rfl⟩
      rw [M.comm_i (m + 1) f1] at hf2
      have hi1 : (L1.i (m + 1)).toFun f1 = e1 := (hE (m + 1)).1 _ _ hf2
      rw [← he1, ← hi1]
      exact (L1.exact_E (m + 1) _).mpr ⟨f1, rfl⟩
    · intro y
      rcases (hF m).2 ((L2.bdry m).toFun y) with ⟨f1, hf1⟩
      have hi2 : (M.fE m).toFun ((L1.i m).toFun f1) = (L2.E m).zero := by
        rw [← M.comm_i m f1, hf1]
        exact (L2.exact_F m _).mpr ⟨y, rfl⟩
      have hi1 : (L1.i m).toFun f1 = (L1.E m).zero :=
        (hE m).1 _ _ (hi2.trans (M.fE m).map_zero.symm)
      rcases (L1.exact_F m f1).mp hi1 with ⟨b1, hb1⟩
      let y' := (L2.B (m + 1)).add y ((L2.B (m + 1)).neg ((M.fB (m + 1)).toFun b1))
      have hbdry_y' : (L2.bdry m).toFun y' = (L2.F m).zero := by
        simp only [y', (L2.bdry m).map_add, (L2.bdry m).map_neg, M.comm_bdry m b1, hb1, hf1,
          ab_add_neg_cancel]
      rcases (L2.exact_B m y').mp hbdry_y' with ⟨e2, he2⟩
      rcases (hE (m + 1)).2 e2 with ⟨e1, rfl⟩
      refine ⟨(L1.B (m + 1)).add b1 ((L1.p (m + 1)).toFun e1), ?_⟩
      rw [(M.fB (m + 1)).map_add, ← M.comm_p (m + 1) e1, he2]
      simp only [y']
      rw [(L2.B (m + 1)).add_comm y, ← (L2.B (m + 1)).add_assoc,
          ab_add_neg_cancel, (L2.B (m + 1)).zero_add]

/-! ### Part 2: Aspherical surface regime -/

private theorem part2 (L : HomotopyLES)
    (hF : ∀ k, 1 ≤ k → IsAbZero (L.F k))
    (hE : ∀ k, 1 ≤ k → IsAbZero (L.E k))
    (hi0 : IsAbInj (L.i 0)) :
    (∀ k, 1 ≤ k → IsAbZero (L.B k)) ∧
    (∀ (Ω : Nat → AbGrp) (Γ : ∀ k, AbHom (Ω k) (L.B k)),
      (∀ k, 1 ≤ k → IsAbZero (Ω k)) →
      ∀ k, 1 ≤ k → IsAbIso (Γ k)) := by
  have hB : ∀ k, 1 ≤ k → IsAbZero (L.B k) := by
    intro k hk b
    rcases k with _ | m
    · omega
    · have hbdry : (L.bdry m).toFun b = (L.F m).zero := by
        cases m with
        | zero =>
          have hi : (L.i 0).toFun ((L.bdry 0).toFun b) = (L.E 0).zero :=
            (L.exact_F 0 _).mpr ⟨b, rfl⟩
          exact hi0 _ _ (hi.trans (L.i 0).map_zero.symm)
        | succ m' => exact hF (m' + 1) (by omega) _
      rcases (L.exact_B m b).mp hbdry with ⟨e, he⟩
      rw [← he, hE (m + 1) (by omega) e, (L.p (m + 1)).map_zero]
  refine ⟨hB, fun Ω Γ hΩ k hk => ?_⟩
  constructor
  · intro a₁ a₂ _
    rw [hΩ k hk a₁, hΩ k hk a₂]
  · intro b
    exact ⟨(Ω k).zero, by rw [(Γ k).map_zero, hB k hk b]⟩

/-! ### Part 3: 2-Sphere regime (`F = S²`) -/

private theorem z_to_z2_surj_eq (φ : AbHom ZGrp Z2Grp) (hsurj : IsAbSurj φ) :
    ∀ n : Int, φ.toFun n = decide (n % 2 ≠ 0) := by
  have h1 : φ.toFun (1 : Int) = true := by
    cases h : φ.toFun (1 : Int) with
    | true => rfl
    | false =>
      have hall_nat : ∀ k : Nat, φ.toFun (k : Int) = false := by
        intro k
        induction k with
        | zero => exact φ.map_zero
        | succ k ih =>
          have hadd : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
          rw [hadd]
          have := φ.map_add (k : Int) (1 : Int)
          change φ.toFun ((k : Int) + 1) = xor (φ.toFun (k : Int)) (φ.toFun (1 : Int)) at this
          exact this.trans (by rw [ih, h]; rfl)
      have hall : ∀ n : Int, φ.toFun n = false := by
        intro n
        cases n with
        | ofNat k => exact hall_nat k
        | negSucc k =>
          have hneg : Int.negSucc k = -((k + 1 : Nat) : Int) := by omega
          rw [hneg]
          have := φ.map_neg ((k + 1 : Nat) : Int)
          change φ.toFun (-((k + 1 : Nat) : Int)) = φ.toFun ((k + 1 : Nat) : Int) at this
          rw [this, hall_nat (k + 1)]
      rcases hsurj true with ⟨n, hn⟩
      rw [hall n] at hn
      cases hn
  have hnat : ∀ k : Nat, φ.toFun (k : Int) = decide (((k : Int) % 2) ≠ 0) := by
    intro k
    induction k with
    | zero => exact φ.map_zero
    | succ k ih =>
      have hadd : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hadd]
      have := φ.map_add (k : Int) (1 : Int)
      change φ.toFun ((k : Int) + 1) = xor (φ.toFun (k : Int)) (φ.toFun (1 : Int)) at this
      refine this.trans ?_
      rw [ih, h1]
      have hmod : ((k : Int) + 1) % 2 = 0 ∨ ((k : Int) + 1) % 2 = 1 := by omega
      rcases hmod with hm | hm
      · have hkm : (k : Int) % 2 = 1 := by omega
        simp [hm, hkm]; rfl
      · have hkm : (k : Int) % 2 = 0 := by omega
        simp [hm, hkm]; rfl
  intro n
  cases n with
  | ofNat k => exact hnat k
  | negSucc k =>
    have hneg : Int.negSucc k = -((k + 1 : Nat) : Int) := by omega
    rw [hneg]
    have := φ.map_neg ((k + 1 : Nat) : Int)
    change φ.toFun (-((k + 1 : Nat) : Int)) = φ.toFun ((k + 1 : Nat) : Int) at this
    rw [this, hnat (k + 1)]
    have hmod : (-((k + 1 : Nat) : Int)) % 2 = 0 ↔ ((k + 1 : Nat) : Int) % 2 = 0 := by omega
    simp only [ne_eq, hmod]
    rfl

private theorem part3 (L_loop L_emb : HomotopyLES) (M : LESMorphism L_loop L_emb)
    (hF : ∀ k, IsAbIso (M.fF k)) (hE : ∀ k, IsAbIso (M.fE k))
    (hE1 : IsAbZero (L_loop.E 1))
    (hF0 : AbIso (L_loop.F 0) ZGrp) (hE0 : AbIso (L_loop.E 0) Z2Grp)
    (hi0 : IsAbSurj (L_loop.i 0))
    (hF1 : IsAbZero (L_loop.F 1)) (hF2 : IsAbZero (L_loop.F 2))
    (hE2 : AbIso (L_loop.E 2) ZGrp) :
    (∀ k, 1 ≤ k → IsAbIso (M.fB k)) ∧
    AbIso (L_emb.B 1) ZGrp ∧
    ¬ IsAbZero (L_emb.B 1) ∧
    AbIso (L_emb.B 2) ZGrp ∧
    ¬ IsAbZero (L_emb.B 2) := by
  have hfB := part1b L_loop L_emb M hF hE
  -- B 1 ≅ ZGrp
  have hB1_loop : AbIso (L_loop.B 1) ZGrp := by
    rcases hF0 with ⟨fF0, hfF0⟩
    rcases hE0 with ⟨fE0, hfE0⟩
    let φ : AbHom ZGrp Z2Grp := abHomComp fE0 (abHomComp (L_loop.i 0) (abHomInv fF0 hfF0))
    have hφ_surj : IsAbSurj φ := by
      intro b
      rcases hfE0.2 b with ⟨e, rfl⟩
      rcases hi0 e with ⟨f0, rfl⟩
      rcases (abHomInv_iso fF0 hfF0).2 f0 with ⟨z, hz⟩
      exact ⟨z, by show fE0.toFun ((L_loop.i 0).toFun ((abHomInv fF0 hfF0).toFun z)) = _; rw [hz]⟩
    have hφ_eq := z_to_z2_surj_eq φ hφ_surj
    -- Build iso ZGrp → L_loop.B 1 via n ↦ bdry_0⁻¹ (fF0⁻¹ (2 * n))
    have hbdry_inj : IsAbInj (L_loop.bdry 0) := by
      apply ab_inj_of_ker_zero
      intro b hb
      rcases (L_loop.exact_B 0 b).mp hb with ⟨e, he⟩
      rw [← he, hE1 e, (L_loop.p 1).map_zero]
    have h2_mem : ∀ n : Int, ∃ b : (L_loop.B 1).Carrier,
        fF0.toFun ((L_loop.bdry 0).toFun b) = 2 * n := by
      intro n
      have hker : (L_loop.i 0).toFun ((abHomInv fF0 hfF0).toFun (2 * n)) = (L_loop.E 0).zero := by
        apply hfE0.1
        rw [fE0.map_zero]
        have hval := hφ_eq (2 * n)
        have hmod : (2 * n) % 2 = 0 := by omega
        simp [hmod] at hval
        exact hval
      rcases (L_loop.exact_F 0 _).mp hker with ⟨b, hb⟩
      refine ⟨b, ?_⟩
      rw [hb]
      exact Classical.choose_spec (hfF0.2 (2 * n))
    let g : AbHom ZGrp (L_loop.B 1) := {
      toFun := fun (n : Int) => Classical.choose (h2_mem n)
      map_zero := hbdry_inj _ _ (hfF0.1 _ _ (by
        rw [(L_loop.bdry 0).map_zero, fF0.map_zero]
        exact Classical.choose_spec (h2_mem 0)))
      map_add := fun (n₁ n₂ : Int) => hbdry_inj _ _ (hfF0.1 _ _ (by
        rw [(L_loop.bdry 0).map_add, fF0.map_add]
        have h12 := Classical.choose_spec (h2_mem (n₁ + n₂))
        have h1 := Classical.choose_spec (h2_mem n₁)
        have h2 := Classical.choose_spec (h2_mem n₂)
        change fF0.toFun ((L_loop.bdry 0).toFun (Classical.choose (h2_mem (n₁ + n₂)))) =
          ZGrp.add (fF0.toFun ((L_loop.bdry 0).toFun (Classical.choose (h2_mem n₁))))
            (fF0.toFun ((L_loop.bdry 0).toFun (Classical.choose (h2_mem n₂))))
        rw [h12, h1, h2]
        change 2 * (n₁ + n₂) = 2 * n₁ + 2 * n₂; omega))
      map_neg := fun (n : Int) => hbdry_inj _ _ (hfF0.1 _ _ (by
        rw [(L_loop.bdry 0).map_neg, fF0.map_neg]
        have hn := Classical.choose_spec (h2_mem (-n))
        have h1 := Classical.choose_spec (h2_mem n)
        change fF0.toFun ((L_loop.bdry 0).toFun (Classical.choose (h2_mem (-n)))) =
          ZGrp.neg (fF0.toFun ((L_loop.bdry 0).toFun (Classical.choose (h2_mem n))))
        rw [hn, h1]
        change 2 * (-n) = -(2 * n); omega))
    }
    have hg_iso : IsAbIso g := by
      constructor
      · intro n₁ n₂ heq
        change Int at n₁ n₂
        have h1 := congrArg (fun b => fF0.toFun ((L_loop.bdry 0).toFun b)) heq
        have hn1 := Classical.choose_spec (h2_mem n₁)
        have hn2 := Classical.choose_spec (h2_mem n₂)
        change fF0.toFun ((L_loop.bdry 0).toFun (Classical.choose (h2_mem n₁))) =
          fF0.toFun ((L_loop.bdry 0).toFun (Classical.choose (h2_mem n₂))) at h1
        rw [hn1, hn2] at h1
        change 2 * n₁ = 2 * n₂ at h1
        show n₁ = n₂
        omega
      · intro b
        let z : Int := fF0.toFun ((L_loop.bdry 0).toFun b)
        have hz_even : z % 2 = 0 := by
          have hval := hφ_eq z
          have hφz : φ.toFun z = false := by
            show fE0.toFun ((L_loop.i 0).toFun ((abHomInv fF0 hfF0).toFun z)) = Z2Grp.zero
            have hinv : (abHomInv fF0 hfF0).toFun z = (L_loop.bdry 0).toFun b :=
              hfF0.1 _ _ (Classical.choose_spec (hfF0.2 z))
            rw [hinv, (L_loop.exact_F 0 _).mpr ⟨b, rfl⟩, fE0.map_zero]
          rw [hφz] at hval
          exact Classical.byContradiction fun hne => by simp [hne] at hval
        refine ⟨z / 2, hbdry_inj _ _ (hfF0.1 _ _ ?_)⟩
        rw [Classical.choose_spec (h2_mem (z / 2))]
        change 2 * (z / 2) = z
        omega
    exact abIso_symm ⟨g, hg_iso⟩
  have hB1_emb : AbIso (L_emb.B 1) ZGrp :=
    abIso_trans (abIso_symm ⟨M.fB 1, hfB 1 (by omega)⟩) hB1_loop
  -- B 2 ≅ ZGrp
  have hp2_iso : IsAbIso (L_loop.p 2) := by
    constructor
    · apply ab_inj_of_ker_zero
      intro e he
      rcases (L_loop.exact_E 2 e).mp he with ⟨f2, hf2⟩
      rw [← hf2, hF2 f2, (L_loop.i 2).map_zero]
    · intro b
      exact (L_loop.exact_B 1 b).mp (hF1 _)
  have hB2_emb : AbIso (L_emb.B 2) ZGrp :=
    abIso_trans (abIso_symm ⟨M.fB 2, hfB 2 (by omega)⟩)
      (abIso_trans (abIso_symm ⟨L_loop.p 2, hp2_iso⟩) hE2)
  exact ⟨hfB, hB1_emb, not_isAbZero_of_iso_Z hB1_emb, hB2_emb, not_isAbZero_of_iso_Z hB2_emb⟩

/-! ### Part 4: Concrete witnesses -/

private def zeroGrp : AbGrp where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  neg_add_cancel := fun _ => rfl

private def zeroHom (G H : AbGrp) : AbHom G H where
  toFun := fun _ => H.zero
  map_zero := rfl
  map_add := fun _ _ => (ab_add_zero H H.zero).symm
  map_neg := fun _ => by
    have h := H.neg_add_cancel H.zero
    rw [ab_add_zero] at h
    exact h.symm

private def idHom (G : AbGrp) : AbHom G G where
  toFun := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl

private def zMod2Hom : AbHom ZGrp Z2Grp where
  toFun := fun (n : Int) => decide (n % 2 ≠ 0)
  map_zero := rfl
  map_add := fun (a b : Int) => by
    change decide ((a + b) % 2 ≠ 0) = xor (decide (a % 2 ≠ 0)) (decide (b % 2 ≠ 0))
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · have : (a + b) % 2 = 0 := by omega
      simp [ha, hb, this]
    · have : (a + b) % 2 = 1 := by omega
      simp [ha, hb, this]
    · have : (a + b) % 2 = 1 := by omega
      simp [ha, hb, this]
    · have : (a + b) % 2 = 0 := by omega
      simp [ha, hb, this]
  map_neg := fun (a : Int) => by
    change decide ((-a) % 2 ≠ 0) = decide (a % 2 ≠ 0)
    have h : (-a) % 2 = 0 ↔ a % 2 = 0 := by omega
    simp only [ne_eq, h]

private def zMul2Hom : AbHom ZGrp ZGrp where
  toFun := fun (n : Int) => 2 * n
  map_zero := rfl
  map_add := fun (a b : Int) => by change 2 * (a + b) = 2 * a + 2 * b; omega
  map_neg := fun (a : Int) => by change 2 * (-a) = -(2 * a); omega

private def sphereLES : HomotopyLES where
  F := fun k => match k with | 0 => ZGrp | _ + 1 => zeroGrp
  E := fun k => match k with | 0 => Z2Grp | 1 => zeroGrp | 2 => ZGrp | _ + 3 => zeroGrp
  B := fun k => match k with | 0 => zeroGrp | 1 => ZGrp | 2 => ZGrp | _ + 3 => zeroGrp
  B0_zero := fun _ => rfl
  i := fun k => match k with | 0 => zMod2Hom | _ + 1 => zeroHom _ _
  p := fun k => match k with | 2 => idHom ZGrp | _ => zeroHom _ _
  bdry := fun k => match k with | 0 => zMul2Hom | _ + 1 => zeroHom _ _
  exact_E := fun k => by
    rcases k with _ | _ | _ | k
    · intro b
      constructor
      · intro _
        cases b with
        | false => exact ⟨(0 : Int), rfl⟩
        | true => exact ⟨(1 : Int), rfl⟩
      · intro _; rfl
    · intro b; exact ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
    · intro b; exact ⟨fun hb => ⟨(), hb.symm⟩, fun ⟨_, ha⟩ => ha.symm⟩
    · intro b; exact ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
  exact_B := fun k => by
    rcases k with _ | _ | k
    · intro (b : Int)
      constructor
      · intro hb
        change 2 * b = 0 at hb
        exact ⟨(), by change (0 : Int) = b; omega⟩
      · rintro ⟨_, rfl⟩; rfl
    · intro b; exact ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩
    · intro b; exact ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
  exact_F := fun k => by
    rcases k with _ | k
    · intro (b : Int)
      constructor
      · intro hb
        change decide (b % 2 ≠ 0) = false at hb
        have h0 : b % 2 = 0 := Classical.byContradiction fun hne => by simp [hne] at hb
        exact ⟨(b / 2 : Int), by change 2 * (b / 2) = b; omega⟩
      · rintro ⟨(a : Int), rfl⟩
        change decide ((2 * a) % 2 ≠ 0) = false
        have h0 : (2 * a) % 2 = 0 := by omega
        simp [h0]
    · intro b; exact ⟨fun _ => ⟨(sphereLES_B_zero k), rfl⟩, fun _ => rfl⟩
where
  sphereLES_B_zero (k : Nat) : (match k + 2 with | 0 => zeroGrp | 1 => ZGrp | 2 => ZGrp | _ + 3 => zeroGrp).Carrier :=
    match k with | 0 => (0 : Int) | _ + 1 => ()

private def diskLES : HomotopyLES where
  F := fun _ => zeroGrp
  E := fun _ => zeroGrp
  B := fun _ => zeroGrp
  B0_zero := fun _ => rfl
  i := fun _ => zeroHom zeroGrp zeroGrp
  p := fun _ => zeroHom zeroGrp zeroGrp
  bdry := fun _ => zeroHom zeroGrp zeroGrp
  exact_E := fun _ _ => ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
  exact_B := fun _ _ => ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
  exact_F := fun _ _ => ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩

private theorem part4 :
    (∃ (L_loop L_emb : HomotopyLES) (M : LESMorphism L_loop L_emb),
      (∀ k, IsAbIso (M.fF k)) ∧
      (∀ k, IsAbIso (M.fE k)) ∧
      (∀ k, 1 ≤ k → IsAbIso (M.fB k)) ∧
      AbIso (L_emb.B 1) ZGrp ∧
      AbIso (L_emb.B 2) ZGrp ∧
      ¬ IsAbZero (L_emb.B 2)) ∧
    (∃ (L_disk : HomotopyLES),
      (∀ k, 1 ≤ k → IsAbZero (L_disk.F k)) ∧
      (∀ k, 1 ≤ k → IsAbZero (L_disk.E k)) ∧
      IsAbInj (L_disk.i 0) ∧
      (∀ k, 1 ≤ k → IsAbZero (L_disk.B k))) := by
  constructor
  · let M : LESMorphism sphereLES sphereLES := {
      fF := fun k => idHom (sphereLES.F k)
      fE := fun k => idHom (sphereLES.E k)
      fB := fun k => idHom (sphereLES.B k)
      comm_i := fun _ _ => rfl
      comm_p := fun _ _ => rfl
      comm_bdry := fun _ _ => rfl
    }
    have hid : ∀ (G : AbGrp), IsAbIso (idHom G) := fun G => ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩
    refine ⟨sphereLES, sphereLES, M, fun k => hid _, fun k => hid _, fun k _ => hid _,
      ⟨idHom ZGrp, hid ZGrp⟩, ⟨idHom ZGrp, hid ZGrp⟩, not_isAbZero_of_iso_Z ⟨idHom ZGrp, hid ZGrp⟩⟩
  · exact ⟨diskLES, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end OMA.S_mo_447346.Proof

theorem OMA.solution : type_of% @OMA.S_mo_447346.main :=
  ⟨⟨OMA.S_mo_447346.Proof.part1a, OMA.S_mo_447346.Proof.part1b⟩,
   OMA.S_mo_447346.Proof.part2,
   OMA.S_mo_447346.Proof.part3,
   OMA.S_mo_447346.Proof.part4⟩

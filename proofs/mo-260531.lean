import OMAStatements.S_mo_260531

namespace OMA.S_mo_260531

/-! ### Part 1: Universal Isometry Homotopy Theorem -/

private lemma part1 (C : CStarHomotopyCat) (S : CompactStabilization C) (v : S.isom.Carrier) :
    C.Homotopy (S.ad v) (C.id S.K) := by
  have hw2 : C.Homotopy (S.ad S.isom.w2) (C.id S.K) :=
    C.homotopy_trans (C.homotopy_symm (S.ad_homotopy_of_orth _ _ S.isom.w1_orth_w2)) S.ad_w1_homotopy_id
  have hw2v : C.Homotopy (S.ad S.isom.w1) (S.ad (S.isom.mul S.isom.w2 v)) :=
    S.ad_homotopy_of_orth _ _ (S.isom.orth_mul_right _ _ v S.isom.w1_orth_w2)
  have h1 : C.Homotopy (C.comp (S.ad v) (S.ad S.isom.w2)) (C.id S.K) := by
    rw [← S.ad_mul]
    exact C.homotopy_trans (C.homotopy_symm hw2v) S.ad_w1_homotopy_id
  have h2 : C.Homotopy (S.ad v) (C.comp (S.ad v) (S.ad S.isom.w2)) := by
    have := C.homotopy_comp (C.homotopy_refl (S.ad v)) (C.homotopy_symm hw2)
    rwa [C.comp_id] at this
  exact C.homotopy_trans h2 h1

/-! ### Helper Monoidal Lemmas -/

private lemma runitInv_nat (C : CStarHomotopyCat) {A B : C.Obj} (f : C.Hom A B) :
    C.comp (C.runitInv A) (C.tensorMap f (C.id C.unit)) = C.comp f (C.runitInv B) := by
  have h := congrArg (fun g => C.comp (C.runitInv A) (C.comp g (C.runitInv B))) (C.runit_nat f)
  simp only [C.comp_assoc, C.runit_inv, C.comp_id] at h
  rw [← C.comp_assoc (C.runitInv A) (C.runit A), C.inv_runit, C.id_comp] at h
  exact h

private lemma lunitInv_nat (C : CStarHomotopyCat) {A B : C.Obj} (f : C.Hom A B) :
    C.comp (C.lunitInv A) (C.tensorMap (C.id C.unit) f) = C.comp f (C.lunitInv B) := by
  have h := congrArg (fun g => C.comp (C.lunitInv A) (C.comp g (C.lunitInv B))) (C.lunit_nat f)
  simp only [C.comp_assoc, C.lunit_inv, C.comp_id] at h
  rw [← C.comp_assoc (C.lunitInv A) (C.lunit A), C.inv_lunit, C.id_comp] at h
  exact h

private lemma triangle_inv (C : CStarHomotopyCat) (A B : C.Obj) :
    C.comp (C.tensorMap (C.runitInv A) (C.id B)) (C.assoc A C.unit B) =
    C.tensorMap (C.id A) (C.lunitInv B) := by
  have h1 := congrArg (fun g => C.comp (C.tensorMap (C.runitInv A) (C.id B))
    (C.comp g (C.tensorMap (C.id A) (C.lunitInv B)))) (C.triangle A B)
  rw [← C.comp_assoc (C.tensorMap (C.runitInv A) (C.id B)) (C.tensorMap (C.runit A) (C.id B)),
      ← C.tensorMap_comp, C.inv_runit, C.id_comp, C.tensorMap_id, C.id_comp] at h1
  rw [C.comp_assoc (C.assoc A C.unit B), ← C.tensorMap_comp, C.id_comp, C.lunit_inv,
      C.tensorMap_id, C.comp_id] at h1
  exact h1

private lemma lunitInv_braid (C : CStarHomotopyCat) (A : C.Obj) :
    C.comp (C.lunitInv A) (C.braid C.unit A) = C.runitInv A := by
  have h := congrArg (fun g => C.comp (C.lunitInv A) (C.comp (C.braid C.unit A)
    (C.comp g (C.runitInv A)))) (C.lunit_braid A)
  rw [C.comp_assoc, C.runit_inv, C.comp_id] at h
  rw [← C.comp_assoc (C.braid C.unit A) (C.braid A C.unit), C.braid_inv, C.id_comp,
      ← C.comp_assoc (C.lunitInv A) (C.lunit A), C.inv_lunit, C.id_comp] at h
  exact h.symm

/-! ### Part 2: Right-Tensor Form -/

private lemma part2 (C : CStarHomotopyCat) (S : CompactStabilization C) (KH : C.Obj)
    (E : CornerEmbeddingData C S KH) {A B : C.Obj} (alpha : C.Hom A B)
    (hbeta : ∃ beta : C.Hom B (C.tensor A KH),
      C.Homotopy (C.comp alpha beta) (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi)) ∧
      C.Homotopy (C.comp beta (C.tensorMap alpha (C.id KH)))
        (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi))) :
    IsStableHomotopyEquiv C S.K alpha := by
  rcases hbeta with ⟨beta, hleft, hright⟩
  let gamma : C.Hom (C.tensor B S.K) (C.tensor A S.K) :=
    C.comp (C.tensorMap beta (C.id S.K)) (C.comp (C.assoc A KH S.K) (C.tensorMap (C.id A) E.theta))
  have hcorner : ∀ X : C.Obj,
      C.Homotopy
        (C.comp (C.tensorMap (C.comp (C.runitInv X) (C.tensorMap (C.id X) E.phi)) (C.id S.K))
          (C.comp (C.assoc X KH S.K) (C.tensorMap (C.id X) E.theta)))
        (C.id (C.tensor X S.K)) := by
    intro X
    have heq :
        C.comp (C.tensorMap (C.comp (C.runitInv X) (C.tensorMap (C.id X) E.phi)) (C.id S.K))
          (C.comp (C.assoc X KH S.K) (C.tensorMap (C.id X) E.theta)) =
        C.tensorMap (C.id X) (S.ad E.cornerIsom) := by
      rw [← C.id_comp (C.id S.K), C.tensorMap_comp, C.comp_assoc,
          ← C.comp_assoc (C.tensorMap (C.tensorMap (C.id X) E.phi) (C.id S.K)) (C.assoc X KH S.K),
          C.assoc_nat, ← C.comp_assoc (C.tensorMap (C.runitInv X) (C.id S.K)),
          ← C.comp_assoc (C.tensorMap (C.runitInv X) (C.id S.K)),
          triangle_inv, C.comp_assoc, ← C.tensorMap_comp, ← C.tensorMap_comp,
          C.id_comp, C.id_comp, E.corner_eq_ad]
    rw [heq, ← C.tensorMap_id X S.K]
    exact C.tensorMap_homotopy (C.homotopy_refl (C.id X)) (part1 C S E.cornerIsom)
  refine ⟨gamma, ?_, ?_⟩
  · have h1 : C.comp (C.tensorMap alpha (C.id S.K)) gamma =
        C.comp (C.tensorMap (C.comp alpha beta) (C.id S.K))
          (C.comp (C.assoc A KH S.K) (C.tensorMap (C.id A) E.theta)) := by
      dsimp only [gamma]
      rw [← C.comp_assoc, ← C.tensorMap_comp, C.id_comp]
    rw [h1]
    exact C.homotopy_trans
      (C.homotopy_comp (C.tensorMap_homotopy hleft (C.homotopy_refl (C.id S.K)))
        (C.homotopy_refl _))
      (hcorner A)
  · have h1 : C.comp gamma (C.tensorMap alpha (C.id S.K)) =
        C.comp (C.tensorMap (C.comp beta (C.tensorMap alpha (C.id KH))) (C.id S.K))
          (C.comp (C.assoc B KH S.K) (C.tensorMap (C.id B) E.theta)) := by
      dsimp only [gamma]
      rw [C.comp_assoc, C.comp_assoc, ← C.tensorMap_comp, C.id_comp, C.comp_id]
      have h2 : C.tensorMap alpha E.theta =
          C.comp (C.tensorMap alpha (C.tensorMap (C.id KH) (C.id S.K)))
            (C.tensorMap (C.id B) E.theta) := by
        rw [← C.tensorMap_comp, C.comp_id, C.tensorMap_id, C.id_comp]
      rw [h2, ← C.comp_assoc (C.assoc A KH S.K), ← C.assoc_nat,
          ← C.comp_assoc, ← C.comp_assoc (C.tensorMap beta (C.id S.K)),
          ← C.tensorMap_comp, C.id_comp, C.comp_assoc]
    rw [h1]
    exact C.homotopy_trans
      (C.homotopy_comp (C.tensorMap_homotopy hright (C.homotopy_refl (C.id S.K)))
        (C.homotopy_refl _))
      (hcorner B)

/-! ### Part 3: Verbatim Left-Tensor Form -/

private lemma part3 (C : CStarHomotopyCat) (S : CompactStabilization C) (KH : C.Obj)
    (E : CornerEmbeddingData C S KH) {A B : C.Obj} (alpha : C.Hom A B)
    (hbeta : ∃ beta : C.Hom B (C.tensor KH A),
      C.Homotopy (C.comp alpha beta) (C.comp (C.lunitInv A) (C.tensorMap E.phi (C.id A))) ∧
      C.Homotopy (C.comp beta (C.tensorMap (C.id KH) alpha))
        (C.comp (C.lunitInv B) (C.tensorMap E.phi (C.id B)))) :
    IsStableHomotopyEquiv C S.K alpha := by
  rcases hbeta with ⟨beta, hleft, hright⟩
  apply part2 C S KH E alpha
  refine ⟨C.comp beta (C.braid KH A), ?_, ?_⟩
  · have h1 := C.homotopy_comp hleft (C.homotopy_refl (C.braid KH A))
    rw [C.comp_assoc, C.comp_assoc, C.braid_nat, ← C.comp_assoc (C.lunitInv A), lunitInv_braid] at h1
    exact h1
  · have h1 := C.homotopy_comp hright (C.homotopy_refl (C.braid KH B))
    rw [C.comp_assoc (C.lunitInv B), C.braid_nat, ← C.comp_assoc (C.lunitInv B), lunitInv_braid] at h1
    rw [C.comp_assoc, C.braid_nat, ← C.comp_assoc] at h1
    exact h1

/-! ### Part 4: Full Characterization when K(H) = K -/

private lemma part4 (C : CStarHomotopyCat) (S : CompactStabilization C)
    (E : CornerEmbeddingData C S S.K) {A B : C.Obj} (alpha : C.Hom A B) :
    (IsStableHomotopyEquiv C S.K alpha ↔
      ∃ beta : C.Hom B (C.tensor A S.K),
        C.Homotopy (C.comp alpha beta) (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi)) ∧
        C.Homotopy (C.comp beta (C.tensorMap alpha (C.id S.K)))
          (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi))) ∧
    (IsStableHomotopyEquiv C S.K alpha ↔
      ∃ beta : C.Hom B (C.tensor S.K A),
        C.Homotopy (C.comp alpha beta) (C.comp (C.lunitInv A) (C.tensorMap E.phi (C.id A))) ∧
        C.Homotopy (C.comp beta (C.tensorMap (C.id S.K) alpha))
          (C.comp (C.lunitInv B) (C.tensorMap E.phi (C.id B)))) := by
  have htoRight : IsStableHomotopyEquiv C S.K alpha →
      ∃ beta : C.Hom B (C.tensor A S.K),
        C.Homotopy (C.comp alpha beta) (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi)) ∧
        C.Homotopy (C.comp beta (C.tensorMap alpha (C.id S.K)))
          (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi)) := by
    rintro ⟨gamma, hgl, hgr⟩
    let beta : C.Hom B (C.tensor A S.K) :=
      C.comp (C.runitInv B) (C.comp (C.tensorMap (C.id B) E.phi) gamma)
    refine ⟨beta, ?_, ?_⟩
    · have heq : C.comp alpha beta =
          C.comp (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi))
            (C.comp (C.tensorMap alpha (C.id S.K)) gamma) := by
        dsimp only [beta]
        rw [← C.comp_assoc alpha (C.runitInv B), ← runitInv_nat,
            C.comp_assoc, C.comp_assoc, ← C.comp_assoc (C.tensorMap alpha (C.id C.unit)),
            ← C.tensorMap_comp, C.comp_id, C.id_comp]
        have hswap : C.tensorMap alpha E.phi =
            C.comp (C.tensorMap (C.id A) E.phi) (C.tensorMap alpha (C.id S.K)) := by
          rw [← C.tensorMap_comp, C.id_comp, C.comp_id]
        rw [hswap, C.comp_assoc]
      rw [heq]
      have h := C.homotopy_comp (C.homotopy_refl (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi))) hgl
      rwa [C.comp_id] at h
    · have heq : C.comp beta (C.tensorMap alpha (C.id S.K)) =
          C.comp (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi))
            (C.comp gamma (C.tensorMap alpha (C.id S.K))) := by
        dsimp only [beta]
        rw [C.comp_assoc, C.comp_assoc, C.comp_assoc]
      rw [heq]
      have h := C.homotopy_comp (C.homotopy_refl (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi))) hgr
      rwa [C.comp_id] at h
  refine ⟨⟨htoRight, part2 C S S.K E alpha⟩, ⟨?_, part3 C S S.K E alpha⟩⟩
  intro hst
  rcases htoRight hst with ⟨beta, hleft, hright⟩
  refine ⟨C.comp beta (C.braid A S.K), ?_, ?_⟩
  · have h1 := C.homotopy_comp hleft (C.homotopy_refl (C.braid A S.K))
    rw [C.comp_assoc, C.comp_assoc, C.braid_nat, ← C.comp_assoc (C.runitInv A)] at h1
    have hinv : C.comp (C.runitInv A) (C.braid A C.unit) = C.lunitInv A := by
      rw [← lunitInv_braid, C.comp_assoc, C.braid_inv, C.comp_id]
    rw [hinv] at h1
    exact h1
  · have h1 := C.homotopy_comp hright (C.homotopy_refl (C.braid B S.K))
    have hinv : C.comp (C.runitInv B) (C.braid B C.unit) = C.lunitInv B := by
      rw [← lunitInv_braid, C.comp_assoc, C.braid_inv, C.comp_id]
    rw [C.comp_assoc (C.runitInv B), C.braid_nat, ← C.comp_assoc (C.runitInv B), hinv] at h1
    rw [C.comp_assoc, C.braid_nat, ← C.comp_assoc] at h1
    exact h1

/-! ### Part 5: Non-Vacuity and Concrete Hilbert Basis Bijections -/

private def boolCat : CStarHomotopyCat where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => true
  comp := fun f g => f && g
  id_comp := fun f => Bool.true_and f
  comp_id := fun f => Bool.and_true f
  comp_assoc := fun f g h => Bool.and_assoc f g h
  Homotopy := fun f g => f = g
  homotopy_refl := fun _ => rfl
  homotopy_symm := Eq.symm
  homotopy_trans := Eq.trans
  homotopy_comp := fun h1 h2 => by rw [h1, h2]
  tensor := fun _ _ => ()
  unit := ()
  tensorMap := fun f g => f && g
  tensorMap_id := fun _ _ => rfl
  tensorMap_comp := fun f1 f2 g1 g2 => by cases f1 <;> cases f2 <;> cases g1 <;> cases g2 <;> rfl
  tensorMap_homotopy := fun h1 h2 => by rw [h1, h2]
  assoc := fun _ _ _ => true
  assoc_nat := fun f g h => by cases f <;> cases g <;> cases h <;> rfl
  lunit := fun _ => true
  lunitInv := fun _ => true
  lunit_inv := fun _ => rfl
  inv_lunit := fun _ => rfl
  lunit_nat := fun f => by cases f <;> rfl
  runit := fun _ => true
  runitInv := fun _ => true
  runit_inv := fun _ => rfl
  inv_runit := fun _ => rfl
  runit_nat := fun f => by cases f <;> rfl
  triangle := fun _ _ => rfl
  braid := fun _ _ => true
  braid_inv := fun _ _ => rfl
  braid_nat := fun f g => by cases f <;> cases g <;> rfl
  lunit_braid := fun _ => rfl

private def trivialIsom : IsometryMonoid where
  Carrier := Unit
  one := ()
  mul := fun _ _ => ()
  Orthogonal := fun _ _ => True
  orth_mul_right := fun _ _ _ _ => trivial
  w1 := ()
  w2 := ()
  w1_orth_w2 := trivial

private def boolStab : CompactStabilization boolCat where
  K := ()
  isom := trivialIsom
  ad := fun _ => true
  ad_one := rfl
  ad_mul := fun _ _ => rfl
  ad_homotopy_of_orth := fun _ _ _ => rfl
  ad_w1_homotopy_id := rfl

private def boolCorner : CornerEmbeddingData boolCat boolStab boolStab.K where
  phi := true
  theta := true
  thetaInv := true
  theta_inv := rfl
  inv_theta := rfl
  cornerIsom := ()
  corner_eq_ad := rfl

private def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + (n + 1)

private def cantorPair (p : Nat × Nat) : Nat :=
  tri (p.1 + p.2) + p.1

private def cantorUnpair : Nat → Nat × Nat
  | 0 => (0, 0)
  | k + 1 =>
    let p := cantorUnpair k
    if p.2 = 0 then (0, p.1 + 1) else (p.1 + 1, p.2 - 1)

private lemma cantor_right_inv (k : Nat) : cantorPair (cantorUnpair k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [cantorUnpair]
    generalize hp : cantorUnpair k = p at ih ⊢
    rcases p with ⟨m, n⟩
    by_cases hn : n = 0
    · subst hn
      simp only [ite_true, cantorPair, Nat.zero_add, Nat.add_zero, tri] at ih ⊢
      omega
    · simp only [hn, ite_false, cantorPair] at ih ⊢
      have hsum : m + 1 + (n - 1) = m + n := by omega
      rw [hsum]
      omega

private lemma cantor_step_unpair (m n : Nat) :
    cantorUnpair (cantorPair (m, n)) = (m, n) := by
  have haux : ∀ s m n : Nat, m + n = s → cantorUnpair (cantorPair (m, n)) = (m, n) := by
    intro s
    induction s with
    | zero =>
      intro m n h
      have hm : m = 0 := by omega
      have hn : n = 0 := by omega
      subst hm; subst hn; rfl
    | succ s ih =>
      intro m
      induction m with
      | zero =>
        intro n h
        have hn : n = s + 1 := by omega
        subst hn
        have hprev : cantorPair (0, s + 1) = cantorPair (s, 0) + 1 := by
          simp [cantorPair, tri]
          omega
        rw [hprev]
        dsimp only [cantorUnpair]
        rw [ih s 0 (Nat.add_zero s)]
        rfl
      | succ m' ihm =>
        intro n h
        have hprev : cantorPair (m' + 1, n) = cantorPair (m', n + 1) + 1 := by
          dsimp only [cantorPair]
          have hsum : m' + 1 + n = m' + (n + 1) := by omega
          rw [hsum]
          omega
        rw [hprev]
        dsimp only [cantorUnpair]
        rw [ihm (n + 1) (by omega)]
        simp
  exact haux (m + n) m n rfl

private lemma part5 :
    (∃ (C : CStarHomotopyCat) (S : CompactStabilization C),
      Nonempty (CornerEmbeddingData C S S.K) ∧
      ∃ (A B : C.Obj) (f g : C.Hom A B), ¬ C.Homotopy f g) ∧
    (∃ w1 w2 : NatInj, ∀ m n : Nat, w1.fn m ≠ w2.fn n) ∧
    (∀ d : Nat, 1 ≤ d → Nonempty (TypeBij (Fin d × Nat) Nat)) ∧
    Nonempty (TypeBij (Nat × Nat) Nat) := by
  refine ⟨⟨boolCat, boolStab, ⟨boolCorner⟩, (), (), true, false, Bool.noConfusion⟩, ?_, ?_, ?_⟩
  · exact ⟨⟨fun n => 2 * n, fun _ _ h => by omega⟩,
      ⟨fun n => 2 * n + 1, fun _ _ h => by omega⟩,
      fun m n => by dsimp only; omega⟩
  · intro d hd
    have hd_pos : 0 < d := by omega
    refine ⟨⟨fun p => d * p.2 + p.1.val,
      fun k => (⟨k % d, Nat.mod_lt k hd_pos⟩, k / d),
      fun ⟨i, n⟩ => ?_,
      fun k => Nat.div_add_mod k d⟩⟩
    apply Prod.ext
    · apply Fin.ext
      change (d * n + i.val) % d = i.val
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    · change (d * n + i.val) / d = n
      rw [Nat.mul_add_div hd_pos, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
  · exact ⟨⟨cantorPair, cantorUnpair, fun ⟨m, n⟩ => cantor_step_unpair m n, cantor_right_inv⟩⟩

end OMA.S_mo_260531

theorem OMA.solution : type_of% @OMA.S_mo_260531.main :=
  ⟨OMA.S_mo_260531.part1,
   fun C S KH E _ _ alpha h => OMA.S_mo_260531.part2 C S KH E alpha h,
   fun C S KH E _ _ alpha h => OMA.S_mo_260531.part3 C S KH E alpha h,
   fun C S E _ _ alpha => OMA.S_mo_260531.part4 C S E alpha,
   OMA.S_mo_260531.part5⟩

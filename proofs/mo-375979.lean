import OMAStatements.S_mo_375979

open OMA.S_mo_375979

private lemma signAct_zero {L : Type} (G : GradedLie L) (k : Nat) :
    signAct G.neg k G.zero = G.zero := by
  unfold signAct
  split
  · rfl
  · exact G.neg_zero

private lemma gradedLie_even_self {L : Type} (G : GradedLie L) (p : Nat) (x : L)
    (hx : G.homog p x) (heven : p % 2 = 0) : G.bracket x x = G.zero := by
  have hskew := G.skew_symm p p x x hx hx
  have hpp : (p * p) % 2 = 0 := by rw [Nat.mul_mod, heven]
  have hodd : (p * p + 1) % 2 = 1 := by omega
  unfold signAct at hskew
  rw [if_neg (by omega : (p * p + 1) % 2 ≠ 0)] at hskew
  apply G.two_torsion_free
  calc
    G.add (G.bracket x x) (G.bracket x x)
        = G.add (G.neg (G.bracket x x)) (G.bracket x x) :=
          congrArg (fun z => G.add z (G.bracket x x)) hskew
    _ = G.zero := G.add_left_neg _

private lemma sumNat_append (l1 l2 : List Nat) :
    sumNat (l1 ++ l2) = sumNat l1 + sumNat l2 := by
  induction l1 with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp only [List.cons_append, sumNat, ih]
    omega

private lemma sumPred_append (l1 l2 : List Nat) :
    sumPred (l1 ++ l2) = sumPred l1 + sumPred l2 := by
  induction l1 with
  | nil => simp [sumPred]
  | cons x xs ih =>
    simp only [List.cons_append, sumPred, ih]
    omega

private lemma altBetti_of_le (b : Nat → Nat) (n : Nat) (hb : isHomologySphere b n) :
    ∀ m : Nat, 1 ≤ m → m ≤ n → altBetti b m = 1 := by
  intro m hm1 hmn
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp [altBetti, hb.2.1]
    · have hm1' : 1 ≤ m := by omega
      have hmn' : m ≤ n := by omega
      have hbm : b m = 0 := hb.2.2.2 m (by omega) (by omega)
      simp only [altBetti, ih hm1' hmn', hbm]
      split <;> omega

private lemma vec3_add_assoc (x y z : Vec3) :
    ((x.1 + y.1) + z.1, (x.2.1 + y.2.1) + z.2.1, (x.2.2 + y.2.2) + z.2.2) =
    (x.1 + (y.1 + z.1), x.2.1 + (y.2.1 + z.2.1), x.2.2 + (y.2.2 + z.2.2)) := by
  exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))

private lemma vec3_add_comm (x y : Vec3) :
    (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2) =
    (y.1 + x.1, y.2.1 + x.2.1, y.2.2 + x.2.2) := by
  exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))

private lemma heisenberg_zero_left (d : Nat) (y : Vec3) :
    heisenbergBracket d (0, 0, 0) y = (0, 0, 0) := by
  unfold heisenbergBracket
  split <;> simp

private lemma heisenberg_zero_right (d : Nat) (x : Vec3) :
    heisenbergBracket d x (0, 0, 0) = (0, 0, 0) := by
  unfold heisenbergBracket
  split <;> simp

private lemma heisenberg_homog_bracket (d p q : Nat) (x y : Vec3)
    (hx : vec3Homog d p x) (hy : vec3Homog d q y) :
    vec3Homog d (p + q) (heisenbergBracket d x y) := by
  rcases hx with rfl | ⟨hp, _⟩ | ⟨_, hx1, hx2⟩
  · left; exact heisenberg_zero_left d y
  · rcases hy with rfl | ⟨hq, _⟩ | ⟨_, hy1, hy2⟩
    · left; exact heisenberg_zero_right d x
    · right; right
      refine ⟨by omega, ?_, ?_⟩
      · unfold heisenbergBracket; split <;> rfl
      · unfold heisenbergBracket; split <;> rfl
    · left
      unfold heisenbergBracket
      rw [hy1, hy2]
      split <;> simp
  · left
    unfold heisenbergBracket
    rw [hx1, hx2]
    split <;> simp

private lemma heisenberg_skew_symm (d p q : Nat) (x y : Vec3)
    (hx : vec3Homog d p x) (hy : vec3Homog d q y) :
    heisenbergBracket d x y =
      signAct (fun u : Vec3 => (-u.1, -u.2.1, -u.2.2)) (p * q + 1) (heisenbergBracket d y x) := by
  rcases hx with rfl | ⟨hp, _⟩ | ⟨_, hx1, hx2⟩
  · rw [heisenberg_zero_left, heisenberg_zero_right]
    unfold signAct; split <;> rfl
  · rcases hy with rfl | ⟨hq, _⟩ | ⟨_, hy1, hy2⟩
    · rw [heisenberg_zero_right, heisenberg_zero_left]
      unfold signAct; split <;> rfl
    · rw [hp, hq]
      unfold heisenbergBracket signAct
      by_cases hd : d % 2 = 0
      · have hdd : (d * d) % 2 = 0 := by rw [Nat.mul_mod, hd]
        have hodd : (d * d + 1) % 2 ≠ 0 := by omega
        rw [if_pos hd, if_pos hd, if_neg hodd]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        have h1 : y.1 * x.2.1 = x.2.1 * y.1 := Int.mul_comm ..
        have h2 : y.2.1 * x.1 = x.1 * y.2.1 := Int.mul_comm ..
        dsimp only
        rw [h1, h2]
        omega
      · have hd1 : d % 2 = 1 := by omega
        have hdd : (d * d) % 2 = 1 := by rw [Nat.mul_mod, hd1]
        have heven : (d * d + 1) % 2 = 0 := by omega
        rw [if_neg hd, if_neg hd, if_pos heven]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        have h1 : y.1 * x.2.1 = x.2.1 * y.1 := Int.mul_comm ..
        have h2 : y.2.1 * x.1 = x.1 * y.2.1 := Int.mul_comm ..
        dsimp only
        rw [h1, h2]
        omega
    · have h1 : heisenbergBracket d x y = (0, 0, 0) := by
        unfold heisenbergBracket; rw [hy1, hy2]; split <;> simp
      have h2 : heisenbergBracket d y x = (0, 0, 0) := by
        unfold heisenbergBracket; rw [hy1, hy2]; split <;> simp
      rw [h1, h2]
      unfold signAct; split <;> rfl
  · have h1 : heisenbergBracket d x y = (0, 0, 0) := by
      unfold heisenbergBracket; rw [hx1, hx2]; split <;> simp
    have h2 : heisenbergBracket d y x = (0, 0, 0) := by
      unfold heisenbergBracket; rw [hx1, hx2]; split <;> simp
    rw [h1, h2]
    unfold signAct; split <;> rfl

private lemma heisenberg_nested_zero (d : Nat) (x y z : Vec3) :
    heisenbergBracket d x (heisenbergBracket d y z) = (0, 0, 0) := by
  unfold heisenbergBracket
  split <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_375979.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Whitehead-Samelson graded Lie identities
    intro L G p x hx
    refine ⟨fun heven => gradedLie_even_self G p x hx heven, fun hodd => ?_⟩
    have h1 : G.bracket x (G.bracket x x) = G.zero := by
      have hjac := G.jacobi p p p x x x hx hx hx
      have hpp : (p * p) % 2 ≠ 0 := by
        have : (p * p) % 2 = 1 := by rw [Nat.mul_mod, hodd]
        omega
      unfold signAct at hjac
      rw [if_neg hpp] at hjac
      have hneg : G.neg (G.bracket x (G.bracket x x)) = G.zero :=
        G.three_torsion_free _ hjac
      calc
        G.bracket x (G.bracket x x)
            = G.add G.zero (G.bracket x (G.bracket x x)) := (G.zero_add _).symm
        _ = G.add (G.neg (G.bracket x (G.bracket x x))) (G.bracket x (G.bracket x x)) := by
          rw [hneg]
        _ = G.zero := G.add_left_neg _
    have h2 : G.bracket (G.bracket x x) x = G.zero := by
      have hskew := G.skew_symm (p + p) p (G.bracket x x) x (G.homog_bracket p p x x hx hx) hx
      rw [hskew, h1]
      exact signAct_zero G _
    have h3 : G.bracket (G.bracket x x) (G.bracket x x) = G.zero :=
      gradedLie_even_self G (p + p) (G.bracket x x) (G.homog_bracket p p x x hx hx) (by omega)
    exact ⟨h1, h2, h3⟩
  · -- Part 2: Friedlander-Halperin invariants
    refine ⟨?_, ?_, ?_⟩
    · intro e1 e2 o1 o2
      refine ⟨?_, ?_⟩
      · unfold homotopyEuler
        simp only [List.length_append]
        omega
      · unfold formalDim
        rw [sumNat_append, sumPred_append]
        omega
    · intro k hk
      simp only [homotopyEuler, formalDim, sumNat, sumPred, List.length_nil, List.length_cons]
      omega
    · intro e o he hfd
      simp only [formalDim, sumNat, sumPred] at hfd
      omega
  · -- Part 3: Hurewicz-Whitehead homology-sphere rigidity
    refine ⟨?_, ?_⟩
    · intro b n d hb hnd
      induction d with
      | zero =>
        have := hb.1
        omega
      | succ d ih =>
        by_cases hdn : n = d + 1
        · subst hdn
          have hprev : altBetti b (d + 1) = 1 := altBetti_of_le b (d + 1) hb (d + 1) (by omega) (by omega)
          rw [altBetti, hprev, hb.2.2.1]
          split <;> omega
        · have hnd' : n ≤ d := by omega
          have hbd : b (d + 1) = 0 := hb.2.2.2 (d + 1) (by omega) (by omega)
          rw [altBetti, ih hnd', hbd]
          split <;> omega
    · intro pi1 pi2 b1 b2 n1 n2 hc1 hc2 hpi hb1 hb2
      have hn : n1 = n2 := by
        by_cases hlt : n1 < n2
        · exfalso
          have h0 := hc2.2.2 n1 hc1.1 hlt
          rw [← hpi n1] at h0
          exact hc1.2.1 h0
        · by_cases hgt : n2 < n1
          · exfalso
            have h0 := hc1.2.2 n2 hc2.1 hgt
            rw [hpi n2] at h0
            exact hc2.2.1 h0
          · omega
      refine ⟨hn, ?_⟩
      subst hn
      intro k
      by_cases hk0 : k = 0
      · subst hk0; rw [hb1.2.1, hb2.2.1]
      · by_cases hkn : k = n1
        · subst hkn; rw [hb1.2.2.1, hb2.2.2.1]
        · rw [hb1.2.2.2 k hk0 hkn, hb2.2.2.2 k hk0 hkn]
  · -- Part 4: Separation of abelian vs. graded Heisenberg Lie algebras
    intro d
    let GA : GradedLie Vec3 :=
      { zero := (0, 0, 0)
        add := fun u v => (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
        neg := fun u => (-u.1, -u.2.1, -u.2.2)
        bracket := abelianBracket
        homog := vec3Homog d
        add_assoc := vec3_add_assoc
        add_comm := vec3_add_comm
        zero_add := fun x => Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))
        add_left_neg := fun x => Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))
        neg_zero := rfl
        neg_add := fun x y => Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))
        bracket_zero_left := fun _ => rfl
        bracket_zero_right := fun _ => rfl
        homog_zero := fun _ => Or.inl rfl
        homog_bracket := fun _ _ _ _ _ _ => Or.inl rfl
        skew_symm := fun _ _ _ _ _ _ => by unfold abelianBracket signAct; split <;> rfl
        jacobi := fun _ _ _ _ _ _ _ _ _ => by unfold abelianBracket signAct; split <;> split <;> split <;> rfl
        two_torsion_free := fun x hx => by
          have h1 := congrArg (fun v : Vec3 => v.1) hx
          have h2 := congrArg (fun v : Vec3 => v.2.1) hx
          have h3 := congrArg (fun v : Vec3 => v.2.2) hx
          dsimp only at h1 h2 h3
          exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))
        three_torsion_free := fun x hx => by
          have h1 := congrArg (fun v : Vec3 => v.1) hx
          have h2 := congrArg (fun v : Vec3 => v.2.1) hx
          have h3 := congrArg (fun v : Vec3 => v.2.2) hx
          dsimp only at h1 h2 h3
          exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega)) }
    let GH : GradedLie Vec3 :=
      { zero := (0, 0, 0)
        add := fun u v => (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
        neg := fun u => (-u.1, -u.2.1, -u.2.2)
        bracket := heisenbergBracket d
        homog := vec3Homog d
        add_assoc := vec3_add_assoc
        add_comm := vec3_add_comm
        zero_add := fun x => Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))
        add_left_neg := fun x => Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))
        neg_zero := rfl
        neg_add := fun x y => Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))
        bracket_zero_left := heisenberg_zero_left d
        bracket_zero_right := heisenberg_zero_right d
        homog_zero := fun _ => Or.inl rfl
        homog_bracket := heisenberg_homog_bracket d
        skew_symm := heisenberg_skew_symm d
        jacobi := fun p q r x y z _ _ _ => by
          rw [heisenberg_nested_zero, heisenberg_nested_zero, heisenberg_nested_zero]
          unfold signAct; split <;> split <;> split <;> rfl
        two_torsion_free := fun x hx => by
          have h1 := congrArg (fun v : Vec3 => v.1) hx
          have h2 := congrArg (fun v : Vec3 => v.2.1) hx
          have h3 := congrArg (fun v : Vec3 => v.2.2) hx
          dsimp only at h1 h2 h3
          exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))
        three_torsion_free := fun x hx => by
          have h1 := congrArg (fun v : Vec3 => v.1) hx
          have h2 := congrArg (fun v : Vec3 => v.2.1) hx
          have h3 := congrArg (fun v : Vec3 => v.2.2) hx
          dsimp only at h1 h2 h3
          exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega)) }
    refine ⟨⟨GA, GH, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨f, hsurj, hf0, hfbr⟩
    rcases hsurj (1, 0, 0) with ⟨u, hu⟩
    rcases hsurj (0, 1, 0) with ⟨v, hv⟩
    have h := hfbr u v
    rw [abelianBracket, hf0, hu, hv] at h
    unfold heisenbergBracket at h
    split at h
    · have h3 := congrArg (fun w : Vec3 => w.2.2) h
      simp at h3
    · have h3 := congrArg (fun w : Vec3 => w.2.2) h
      simp at h3

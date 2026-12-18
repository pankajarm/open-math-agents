import OMAStatements.S_mo_122351

namespace OMA.S_mo_122351.Proof

open OMA.S_mo_122351

/-! ### Basic `GroupData` and `AbGroupData` lemmas -/

private theorem grp_inv_inv (G : GroupData) (a : G.carrier) : G.inv (G.inv a) = a := by
  have h1 := G.mul_left_inv (G.inv a)
  have h2 := congrArg (fun x => G.mul x a) h1
  rw [G.mul_assoc, G.mul_left_inv, G.mul_one, G.one_mul] at h2
  exact h2

private theorem grp_inv_mul (G : GroupData) (a b : G.carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h1 : G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b) = G.one := by
    rw [G.mul_assoc, ← G.mul_assoc (G.inv a), G.mul_left_inv, G.one_mul, G.mul_left_inv]
  have h2 := congrArg (fun x => G.mul x (G.inv (G.mul a b))) h1
  rw [G.mul_assoc, G.mul_right_inv, G.mul_one, G.one_mul] at h2
  exact h2.symm

private theorem grp_inv_one (G : GroupData) : G.inv G.one = G.one := by
  have h := G.mul_left_inv G.one
  rw [G.mul_one] at h
  exact h

private theorem ab_add_right_neg (A : AbGroupData) (a : A.carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm]; exact A.add_left_neg a

private theorem ab_neg_zero (A : AbGroupData) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [A.add_zero] at h
  exact h

private theorem ab_neg_add (A : AbGroupData) (a b : A.carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have h1 : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg b), A.add_comm (A.neg b) a, A.add_assoc a,
        A.add_left_neg, A.add_zero, A.add_left_neg]
  have h2 := congrArg (fun x => A.add x (A.neg (A.add a b))) h1
  rw [A.add_assoc, ab_add_right_neg, A.add_zero, A.zero_add] at h2
  exact h2.symm

/-! ### `inertiaAct` lemmas -/

private theorem eq_rec_eq_rec {α : Type} {P : α → Type} {a b c : α} (h1 : a = b) (h2 : b = c) (x : P a) :
    Eq.rec (motive := fun z _ => P z) (Eq.rec (motive := fun z _ => P z) x h1) h2 =
      Eq.rec (motive := fun z _ => P z) x (h1.trans h2) := by
  cases h1; cases h2; rfl

private theorem act_eq_rec {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (g : G.carrier) {s₁ s₂ : C.pt} (h : s₁ = s₂) (u : (C.stalk s₁).carrier) :
    C.act g s₂ (Eq.rec (motive := fun s' _ => (C.stalk s').carrier) u h) =
      Eq.rec (motive := fun s' _ => (C.stalk s').carrier) (C.act g s₁ u) (congrArg (C.actPt g) h) := by
  cases h; rfl

private theorem eq_rec_zero {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    {s₁ s₂ : C.pt} (h : s₁ = s₂) :
    Eq.rec (motive := fun s' _ => (C.stalk s').carrier) (C.stalk s₁).zero h = (C.stalk s₂).zero := by
  cases h; rfl

private theorem eq_rec_add {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    {s₁ s₂ : C.pt} (h : s₁ = s₂) (a b : (C.stalk s₁).carrier) :
    Eq.rec (motive := fun s' _ => (C.stalk s').carrier) ((C.stalk s₁).add a b) h =
      (C.stalk s₂).add
        (Eq.rec (motive := fun s' _ => (C.stalk s').carrier) a h)
        (Eq.rec (motive := fun s' _ => (C.stalk s').carrier) b h) := by
  cases h; rfl

private theorem eq_rec_neg {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    {s₁ s₂ : C.pt} (h : s₁ = s₂) (a : (C.stalk s₁).carrier) :
    Eq.rec (motive := fun s' _ => (C.stalk s').carrier) ((C.stalk s₁).neg a) h =
      (C.stalk s₂).neg (Eq.rec (motive := fun s' _ => (C.stalk s').carrier) a h) := by
  cases h; rfl

private theorem inertiaAct_zero {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (h : G.carrier) (hh : I.mem h) (s : C.pt) :
    inertiaAct C h hh s (C.stalk s).zero = (C.stalk s).zero := by
  unfold inertiaAct
  rw [C.act_zero]
  exact eq_rec_zero C (C.actPt_inertia h hh s)

private theorem inertiaAct_add {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (h : G.carrier) (hh : I.mem h) (s : C.pt) (u v : (C.stalk s).carrier) :
    inertiaAct C h hh s ((C.stalk s).add u v) =
      (C.stalk s).add (inertiaAct C h hh s u) (inertiaAct C h hh s v) := by
  unfold inertiaAct
  rw [C.act_add]
  exact eq_rec_add C (C.actPt_inertia h hh s) (C.act h s u) (C.act h s v)

private theorem inertiaAct_neg {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (h : G.carrier) (hh : I.mem h) (s : C.pt) (u : (C.stalk s).carrier) :
    inertiaAct C h hh s ((C.stalk s).neg u) = (C.stalk s).neg (inertiaAct C h hh s u) := by
  unfold inertiaAct
  rw [C.act_neg]
  exact eq_rec_neg C (C.actPt_inertia h hh s) (C.act h s u)

private theorem inertiaAct_mul {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (h₁ h₂ : G.carrier) (hh₁ : I.mem h₁) (hh₂ : I.mem h₂) (s : C.pt) (u : (C.stalk s).carrier) :
    inertiaAct C (G.mul h₁ h₂) (I.mul_mem hh₁ hh₂) s u =
      inertiaAct C h₁ hh₁ s (inertiaAct C h₂ hh₂ s u) := by
  unfold inertiaAct
  rw [C.act_mul, act_eq_rec]
  exact (eq_rec_eq_rec (P := fun s' => (C.stalk s').carrier) _ _ _).trans
    (eq_rec_eq_rec (P := fun s' => (C.stalk s').carrier) _ _ _).symm

private theorem inertiaAct_conj {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (g h : G.carrier) (hh : I.mem h)
    (hconj : I.mem (G.mul (G.mul (G.inv g) h) g))
    (s : C.pt) (u : (C.stalk s).carrier) :
    inertiaAct C h hh (C.actPt g s) (C.act g s u) =
      C.act g s (inertiaAct C (G.mul (G.mul (G.inv g) h) g) hconj s u) := by
  unfold inertiaAct
  have hmul : G.mul h g = G.mul g (G.mul (G.mul (G.inv g) h) g) := by
    rw [← G.mul_assoc g, ← G.mul_assoc g, G.mul_right_inv, G.one_mul]
  have h1 : C.act (G.mul h g) s u =
      Eq.rec (motive := fun s' _ => (C.stalk s').carrier)
        (C.act h (C.actPt g s) (C.act g s u)) (C.actPt_mul h g s).symm :=
    C.act_mul h g s u
  have h2 : C.act (G.mul g (G.mul (G.mul (G.inv g) h) g)) s u =
      Eq.rec (motive := fun s' _ => (C.stalk s').carrier)
        (C.act g (C.actPt (G.mul (G.mul (G.inv g) h) g) s)
          (C.act (G.mul (G.mul (G.inv g) h) g) s u))
        (C.actPt_mul g (G.mul (G.mul (G.inv g) h) g) s).symm :=
    C.act_mul g (G.mul (G.mul (G.inv g) h) g) s u
  rw [act_eq_rec]
  have h1' : Eq.rec (motive := fun s' _ => (C.stalk s').carrier)
      (C.act (G.mul h g) s u) ((C.actPt_mul h g s).trans (C.actPt_inertia h hh (C.actPt g s))) =
      Eq.rec (motive := fun s' _ => (C.stalk s').carrier)
        (C.act h (C.actPt g s) (C.act g s u)) (C.actPt_inertia h hh (C.actPt g s)) := by
    rw [h1]
    exact eq_rec_eq_rec (P := fun s' => (C.stalk s').carrier) _ _ _
  have h2' : Eq.rec (motive := fun s' _ => (C.stalk s').carrier)
      (C.act (G.mul g (G.mul (G.mul (G.inv g) h) g)) s u)
      ((C.actPt_mul g (G.mul (G.mul (G.inv g) h) g) s).trans
        (congrArg (C.actPt g) (C.actPt_inertia (G.mul (G.mul (G.inv g) h) g) hconj s))) =
      Eq.rec (motive := fun s' _ => (C.stalk s').carrier)
        (C.act g (C.actPt (G.mul (G.mul (G.inv g) h) g) s)
          (C.act (G.mul (G.mul (G.inv g) h) g) s u))
        (congrArg (C.actPt g) (C.actPt_inertia (G.mul (G.mul (G.inv g) h) g) hconj s)) := by
    rw [h2]
    exact eq_rec_eq_rec (P := fun s' => (C.stalk s').carrier) _ _ _
  rw [← h1', ← h2']
  generalize (C.actPt_mul h g s).trans (C.actPt_inertia h hh (C.actPt g s)) = p1
  generalize (C.actPt_mul g (G.mul (G.mul (G.inv g) h) g) s).trans
    (congrArg (C.actPt g) (C.actPt_inertia (G.mul (G.mul (G.inv g) h) g) hconj s)) = p2
  revert p1 p2
  rw [hmul]
  intro p1 p2
  rfl

/-! ### Subgroup intersections and finite-index closure -/

private def subInter {G : GroupData} (H₁ H₂ : Subgroup G) : Subgroup G where
  mem := fun x => H₁.mem x ∧ H₂.mem x
  one_mem := ⟨H₁.one_mem, H₂.one_mem⟩
  mul_mem := fun ha hb => ⟨H₁.mul_mem ha.1 hb.1, H₂.mul_mem ha.2 hb.2⟩
  inv_mem := fun ha => ⟨H₁.inv_mem ha.1, H₂.inv_mem ha.2⟩

private theorem isNormal_inter {G : GroupData} {H₁ H₂ : Subgroup G}
    (h₁ : IsNormalIn G H₁) (h₂ : IsNormalIn G H₂) : IsNormalIn G (subInter H₁ H₂) :=
  fun g h hh => ⟨h₁ g h hh.1, h₂ g h hh.2⟩

private theorem hasFiniteIndex_self {G : GroupData} (I : Subgroup G) : HasFiniteIndexIn I I := by
  refine ⟨fun _ h => h, 1, fun _ => ⟨0, Nat.zero_lt_one⟩, fun x y hx hy => ?_⟩
  constructor
  · intro _; rfl
  · intro _; exact I.mul_mem (I.inv_mem hx) hy

private theorem hasFiniteIndex_inter {G : GroupData} {I H₁ H₂ : Subgroup G}
    (h₁ : HasFiniteIndexIn I H₁) (h₂ : HasFiniteIndexIn I H₂) :
    HasFiniteIndexIn I (subInter H₁ H₂) := by
  rcases h₁ with ⟨hle1, q1, cls1, hcls1⟩
  rcases h₂ with ⟨hle2, q2, cls2, hcls2⟩
  refine ⟨fun x hx => hle1 x hx.1, q1 * q2, ?_, ?_⟩
  · intro x
    refine ⟨(cls1 x).val * q2 + (cls2 x).val, ?_⟩
    have hlt1 := (cls1 x).isLt
    have hlt2 := (cls2 x).isLt
    have hq2pos : 0 < q2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt2
    have hle : ((cls1 x).val + 1) * q2 ≤ q1 * q2 := Nat.mul_le_mul_right q2 hlt1
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega
  · intro x y hx hy
    simp only [subInter, Fin.mk.injEq]
    constructor
    · rintro ⟨hm1, hm2⟩
      have e1 : (cls1 x).val = (cls1 y).val := congrArg Fin.val ((hcls1 x y hx hy).mp hm1)
      have e2 : (cls2 x).val = (cls2 y).val := congrArg Fin.val ((hcls2 x y hx hy).mp hm2)
      rw [e1, e2]
    · intro heq
      have hlt2x := (cls2 x).isLt
      have hlt2y := (cls2 y).isLt
      have hq2pos : 0 < q2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt2x
      have hmod : ((cls1 x).val * q2 + (cls2 x).val) % q2 = ((cls1 y).val * q2 + (cls2 y).val) % q2 :=
        congrArg (· % q2) heq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt hlt2x, Nat.mod_eq_of_lt hlt2y] at hmod
      have hdiv : ((cls1 x).val * q2 + (cls2 x).val) / q2 = ((cls1 y).val * q2 + (cls2 y).val) / q2 :=
        congrArg (· / q2) heq
      rw [Nat.mul_comm (cls1 x).val q2, Nat.mul_comm (cls1 y).val q2,
          Nat.mul_add_div hq2pos, Nat.mul_add_div hq2pos,
          Nat.div_eq_of_lt hlt2x, Nat.div_eq_of_lt hlt2y, Nat.add_zero, Nat.add_zero] at hdiv
      exact ⟨(hcls1 x y hx hy).mpr (Fin.ext hdiv), (hcls2 x y hx hy).mpr (Fin.ext hmod)⟩

/-! ### Socle filtration properties -/

private theorem socleMem_zero {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (H : Subgroup G) (hHI : SubLe H I) (s : C.pt) :
    ∀ n : Nat, socleMem C H hHI s n (C.stalk s).zero := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    intro h hh
    rw [inertiaAct_zero, ab_neg_zero, (C.stalk s).add_zero]
    exact ih

private theorem socleMem_add {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (H : Subgroup G) (hHI : SubLe H I) (s : C.pt) :
    ∀ (n : Nat) {u v : (C.stalk s).carrier},
      socleMem C H hHI s n u → socleMem C H hHI s n v →
      socleMem C H hHI s n ((C.stalk s).add u v) := by
  intro n
  induction n with
  | zero =>
    intro u v hu hv
    show (C.stalk s).add u v = (C.stalk s).zero
    rw [hu, hv, (C.stalk s).add_zero]
  | succ n ih =>
    intro u v hu hv h hh
    rw [inertiaAct_add, ab_neg_add]
    have hrearr :
        (C.stalk s).add ((C.stalk s).add (inertiaAct C h (hHI h hh) s u) (inertiaAct C h (hHI h hh) s v))
          ((C.stalk s).add ((C.stalk s).neg u) ((C.stalk s).neg v)) =
        (C.stalk s).add ((C.stalk s).add (inertiaAct C h (hHI h hh) s u) ((C.stalk s).neg u))
          ((C.stalk s).add (inertiaAct C h (hHI h hh) s v) ((C.stalk s).neg v)) := by
      let A := C.stalk s
      rw [A.add_assoc, ← A.add_assoc (inertiaAct C h (hHI h hh) s v),
          A.add_comm (inertiaAct C h (hHI h hh) s v) (A.neg u),
          A.add_assoc (A.neg u), ← A.add_assoc]
    rw [hrearr]
    exact ih (hu h hh) (hv h hh)

private theorem socleMem_neg {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (H : Subgroup G) (hHI : SubLe H I) (s : C.pt) :
    ∀ (n : Nat) {u : (C.stalk s).carrier},
      socleMem C H hHI s n u → socleMem C H hHI s n ((C.stalk s).neg u) := by
  intro n
  induction n with
  | zero =>
    intro u hu
    show (C.stalk s).neg u = (C.stalk s).zero
    rw [hu, ab_neg_zero]
  | succ n ih =>
    intro u hu h hh
    rw [inertiaAct_neg, ← ab_neg_add]
    exact ih (hu h hh)

private theorem socleMem_mono_succ {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (H : Subgroup G) (hHI : SubLe H I) (s : C.pt) :
    ∀ (n : Nat) {u : (C.stalk s).carrier},
      socleMem C H hHI s n u → socleMem C H hHI s (n + 1) u := by
  intro n
  induction n with
  | zero =>
    intro u hu h hh
    show (C.stalk s).add (inertiaAct C h (hHI h hh) s u) ((C.stalk s).neg u) = (C.stalk s).zero
    rw [hu, inertiaAct_zero, ab_neg_zero, (C.stalk s).add_zero]
  | succ n ih =>
    intro u hu h hh
    exact ih (hu h hh)

private theorem socleMem_mono_le {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (H : Subgroup G) (hHI : SubLe H I) (s : C.pt) {n m : Nat} (hle : n ≤ m)
    {u : (C.stalk s).carrier} (hu : socleMem C H hHI s n u) :
    socleMem C H hHI s m u := by
  induction hle with
  | refl => exact hu
  | step _ ih => exact socleMem_mono_succ C H hHI s _ ih

private theorem socleMem_antitone_sub {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    {H₁ H₂ : Subgroup G} (h12 : SubLe H₁ H₂) (hH₁I : SubLe H₁ I) (hH₂I : SubLe H₂ I) (s : C.pt) :
    ∀ (n : Nat) {u : (C.stalk s).carrier},
      socleMem C H₂ hH₂I s n u → socleMem C H₁ hH₁I s n u := by
  intro n
  induction n with
  | zero => intro u hu; exact hu
  | succ n ih =>
    intro u hu h hh
    exact ih (hu h (h12 h hh))

private theorem socleMem_act {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (H : Subgroup G) (hHI : SubLe H I) (hHnorm : IsNormalIn G H) :
    ∀ (n : Nat) (g : G.carrier) (s : C.pt) {u : (C.stalk s).carrier},
      socleMem C H hHI s n u → socleMem C H hHI (C.actPt g s) n (C.act g s u) := by
  intro n
  induction n with
  | zero =>
    intro g s u hu
    show C.act g s u = (C.stalk (C.actPt g s)).zero
    rw [hu, C.act_zero]
  | succ n ih =>
    intro g s u hu h hh
    have hh' : H.mem (G.mul (G.mul (G.inv g) h) g) := by
      have h1 := hHnorm (G.inv g) h hh
      rw [grp_inv_inv] at h1
      exact h1
    rw [inertiaAct_conj C g h (hHI h hh) (hHI _ hh') s u, ← C.act_neg, ← C.act_add]
    exact ih g s (hu _ hh')

private theorem socleMem_trans {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (H : Subgroup G) (hHI : SubLe H I) :
    ∀ (n : Nat) (e : C.edge) {u : (C.stalk (C.src e)).carrier},
      socleMem C H hHI (C.src e) n u → socleMem C H hHI (C.tgt e) n (C.trans e u) := by
  intro n
  induction n with
  | zero =>
    intro e u hu
    show C.trans e u = (C.stalk (C.tgt e)).zero
    rw [hu, C.trans_zero]
  | succ n ih =>
    intro e u hu h hh
    have htr : inertiaAct C h (hHI h hh) (C.tgt e) (C.trans e u) =
        C.trans e (inertiaAct C h (hHI h hh) (C.src e) u) :=
      (C.trans_inertia e h (hHI h hh) u).symm
    rw [htr, ← C.trans_neg, ← C.trans_add]
    exact ih e (hu h hh)

private theorem socleMem_eq_rec {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (H : Subgroup G) (hHI : SubLe H I) (n : Nat) {s₁ s₂ : C.pt} (heq : s₁ = s₂)
    (u : (C.stalk s₁).carrier) (hu : socleMem C H hHI s₁ n u) :
    socleMem C H hHI s₂ n (Eq.rec (motive := fun s' _ => (C.stalk s').carrier) u heq) := by
  cases heq; exact hu

private def socleSubsheaf {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (H : Subgroup G) (hHI : SubLe H I) (hHnorm : IsNormalIn G H) (n : Nat) : Subsheaf C where
  mem := fun s u => socleMem C H hHI s n u
  zero_mem := fun s => socleMem_zero C H hHI s n
  add_mem := fun s {_ _} hu hv => socleMem_add C H hHI s n hu hv
  neg_mem := fun s {_} hu => socleMem_neg C H hHI s n hu
  act_mem := fun g s {_} hu => socleMem_act C H hHI hHnorm n g s hu
  trans_mem := fun e {_} hu => socleMem_trans C H hHI n e hu

/-! ### Part 1: Sheaf-level Grothendieck monodromy filtration -/

private theorem part1 (G : GroupData) (I : Subgroup G) (hInorm : IsNormalIn G I)
    (C : ConstructibleSheaf G I) (hqu : StratumwiseQuasiUnipotent C) :
    Nonempty (FiniteQuotientFiltration C) := by
  -- Build finite intersection H0 and uniform bound N over all r < C.numStrata
  have hglobal : ∀ k : Nat, k ≤ C.numStrata →
      ∃ (H : Subgroup G) (hHI : SubLe H I) (N : Nat),
        IsNormalIn G H ∧ HasFiniteIndexIn I H ∧
        ∀ (s : C.pt), (C.stratum s).val < k → ∀ (u : (C.stalk s).carrier), socleMem C H hHI s N u := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨I, fun _ h => h, 0, hInorm, hasFiniteIndex_self I, fun s hs => ?_⟩
      omega
    | succ k ih =>
      intro hle
      rcases ih (Nat.le_of_succ_le hle) with ⟨H1, hH1I, N1, hH1norm, hH1fin, hH1soc⟩
      rcases hqu ⟨k, hle⟩ with ⟨Hk, hHkI, dk, hHknorm, hHkfin, hHksoc⟩
      refine ⟨subInter H1 Hk, fun x hx => hH1I x hx.1, N1 + dk,
        isNormal_inter hH1norm hHknorm, hasFiniteIndex_inter hH1fin hHkfin, fun s hs u => ?_⟩
      by_cases hlt : (C.stratum s).val < k
      · exact socleMem_mono_le C _ _ s (Nat.le_add_right N1 dk)
          (socleMem_antitone_sub C (H₁ := subInter H1 Hk) (H₂ := H1) (fun _ hx => hx.1) _ hH1I s N1 (hH1soc s hlt u))
      · have heq : C.stratum s = ⟨k, hle⟩ := Fin.ext (show (C.stratum s).val = k by omega)
        exact socleMem_mono_le C _ _ s (Nat.le_add_left dk N1)
          (socleMem_antitone_sub C (H₁ := subInter H1 Hk) (H₂ := Hk) (fun _ hx => hx.2) _ hHkI s dk (hHksoc s heq u))
  rcases hglobal C.numStrata (Nat.le_refl _) with ⟨H0, hH0I, N, hH0norm, hH0fin, hH0soc⟩
  rcases hH0fin with ⟨_, q, cls, hcls⟩
  refine ⟨{
    len := N
    step := fun i => socleSubsheaf C H0 hH0I hH0norm i.val
    bot := fun _ _ => Iff.rfl
    top := fun s u => hH0soc s (C.stratum s).isLt u
    mono := fun i s u hu => socleMem_mono_succ C H0 hH0I s i.val hu
    quotSize := q
    quotMap := cls
    inertia_factors := fun i s u hu x y hx hy hxy => by
      have hmem : H0.mem (G.mul (G.inv x) y) := (hcls x y hx hy).mpr hxy
      have hdiff : socleMem C H0 hH0I s i.val
          ((C.stalk s).add (inertiaAct C (G.mul (G.inv x) y) (hH0I _ hmem) s u) ((C.stalk s).neg u)) :=
        hu (G.mul (G.inv x) y) hmem
      have hact : socleMem C H0 hH0I s i.val
          (inertiaAct C x hx s ((C.stalk s).add (inertiaAct C (G.mul (G.inv x) y) (hH0I _ hmem) s u)
            ((C.stalk s).neg u))) :=
        socleMem_eq_rec C H0 hH0I i.val (C.actPt_inertia x hx s) _
          (socleMem_act C H0 hH0I hH0norm i.val x s hdiff)
      rw [inertiaAct_add, inertiaAct_neg, ← inertiaAct_mul] at hact
      have hmul : G.mul x (G.mul (G.inv x) y) = y := by
        rw [← G.mul_assoc, G.mul_right_inv, G.one_mul]
      have heq_y : inertiaAct C (G.mul x (G.mul (G.inv x) y)) (I.mul_mem hx (hH0I _ hmem)) s u =
          inertiaAct C y hy s u := by
        have h' : ∀ (z : G.carrier) (hz : I.mem z), z = y →
            inertiaAct C z hz s u = inertiaAct C y hy s u := by
          intro z hz rfl; rfl
        exact h' _ _ hmul
      rw [heq_y] at hact
      exact hact
  }⟩

/-! ### Part 2: Normal-core upgrade -/

private def conjSubgroup {G : GroupData} (H : Subgroup G) (c : G.carrier) : Subgroup G where
  mem := fun x => H.mem (G.mul (G.mul c x) (G.inv c))
  one_mem := by rw [G.mul_one, G.mul_right_inv]; exact H.one_mem
  mul_mem := fun {a b} ha hb => by
    have h : G.mul (G.mul c (G.mul a b)) (G.inv c) =
        G.mul (G.mul (G.mul c a) (G.inv c)) (G.mul (G.mul c b) (G.inv c)) := by
      rw [G.mul_assoc (G.mul c a), ← G.mul_assoc (G.inv c), ← G.mul_assoc (G.inv c),
          G.mul_left_inv, G.one_mul, G.mul_assoc, G.mul_assoc, ← G.mul_assoc c a]
    rw [h]
    exact H.mul_mem ha hb
  inv_mem := fun {a} ha => by
    have h : G.mul (G.mul c (G.inv a)) (G.inv c) = G.inv (G.mul (G.mul c a) (G.inv c)) := by
      rw [grp_inv_mul, grp_inv_mul, grp_inv_inv, G.mul_assoc]
    rw [h]
    exact H.inv_mem ha

private theorem hasFiniteIndex_conj {G : GroupData} {I H : Subgroup G}
    (hInorm : IsNormalIn G I) (hHfin : HasFiniteIndexIn I H) (c : G.carrier) :
    HasFiniteIndexIn I (subInter I (conjSubgroup H c)) := by
  rcases hHfin with ⟨_, q, cls, hcls⟩
  refine ⟨fun _ hx => hx.1, q, fun x => cls (G.mul (G.mul c x) (G.inv c)), fun x y hx hy => ?_⟩
  have hcx : I.mem (G.mul (G.mul c x) (G.inv c)) := hInorm c x hx
  have hcy : I.mem (G.mul (G.mul c y) (G.inv c)) := hInorm c y hy
  have hiff := hcls _ _ hcx hcy
  have hmul : G.mul (G.inv (G.mul (G.mul c x) (G.inv c))) (G.mul (G.mul c y) (G.inv c)) =
      G.mul (G.mul c (G.mul (G.inv x) y)) (G.inv c) := by
    rw [grp_inv_mul, grp_inv_mul, grp_inv_inv, G.mul_assoc, G.mul_assoc,
        ← G.mul_assoc (G.inv c) (G.mul c y), ← G.mul_assoc (G.inv c) c,
        G.mul_left_inv, G.one_mul, ← G.mul_assoc (G.inv x) y, ← G.mul_assoc c]
  rw [hmul] at hiff
  constructor
  · intro h; exact hiff.mp h.2
  · intro h; exact ⟨I.mul_mem (I.inv_mem hx) hy, hiff.mpr h⟩

private theorem part2 (G : GroupData) (I H : Subgroup G)
    (hInorm : IsNormalIn G I) (hHfin : HasFiniteIndexIn I H)
    (cs : List G.carrier)
    (hcov : ∀ g h, (∀ c ∈ cs, H.mem (G.mul (G.mul c h) (G.inv c))) →
      H.mem (G.mul (G.mul g h) (G.inv g))) :
    ∃ K : Subgroup G, SubLe K H ∧ IsNormalIn G K ∧ HasFiniteIndexIn I K := by
  let K : Subgroup G := {
    mem := fun h => I.mem h ∧ ∀ g, H.mem (G.mul (G.mul g h) (G.inv g))
    one_mem := ⟨I.one_mem, fun g => by rw [G.mul_one, G.mul_right_inv]; exact H.one_mem⟩
    mul_mem := fun {a b} ha hb => ⟨I.mul_mem ha.1 hb.1, fun g => by
      have h : G.mul (G.mul g (G.mul a b)) (G.inv g) =
          G.mul (G.mul (G.mul g a) (G.inv g)) (G.mul (G.mul g b) (G.inv g)) := by
        rw [G.mul_assoc (G.mul g a), ← G.mul_assoc (G.inv g), ← G.mul_assoc (G.inv g),
            G.mul_left_inv, G.one_mul, G.mul_assoc, G.mul_assoc, ← G.mul_assoc g a]
      rw [h]
      exact H.mul_mem (ha.2 g) (hb.2 g)⟩
    inv_mem := fun {a} ha => ⟨I.inv_mem ha.1, fun g => by
      have h : G.mul (G.mul g (G.inv a)) (G.inv g) = G.inv (G.mul (G.mul g a) (G.inv g)) := by
        rw [grp_inv_mul, grp_inv_mul, grp_inv_inv, G.mul_assoc]
      rw [h]
      exact H.inv_mem (ha.2 g)⟩
  }
  have hKH : SubLe K H := fun x hx => by
    have h1 := hx.2 G.one
    rw [G.one_mul, grp_inv_one, G.mul_one] at h1
    exact h1
  have hKnorm : IsNormalIn G K := fun g h hh => ⟨hInorm g h hh.1, fun g' => by
    have heq : G.mul (G.mul g' (G.mul (G.mul g h) (G.inv g))) (G.inv g') =
        G.mul (G.mul (G.mul g' g) h) (G.inv (G.mul g' g)) := by
      rw [grp_inv_mul, G.mul_assoc, G.mul_assoc, G.mul_assoc, G.mul_assoc, ← G.mul_assoc g' g]
    rw [heq]
    exact hh.2 (G.mul g' g)⟩
  -- Build finite intersection over cs
  have hlist : ∀ L : List G.carrier,
      ∃ J : Subgroup G, HasFiniteIndexIn I J ∧
        ∀ x, J.mem x ↔ I.mem x ∧ ∀ c ∈ L, H.mem (G.mul (G.mul c x) (G.inv c)) := by
    intro L
    induction L with
    | nil =>
      exact ⟨I, hasFiniteIndex_self I, fun x => ⟨fun hx => ⟨hx, fun _ hc => nomatch hc⟩, fun h => h.1⟩⟩
    | cons c L' ih =>
      rcases ih with ⟨J', hJ'fin, hJ'mem⟩
      refine ⟨subInter (subInter I (conjSubgroup H c)) J',
        hasFiniteIndex_inter (hasFiniteIndex_conj hInorm hHfin c) hJ'fin, fun x => ?_⟩
      simp only [subInter, conjSubgroup, hJ'mem, List.mem_cons]
      constructor
      · rintro ⟨⟨hxI, hxc⟩, _, hxL'⟩
        refine ⟨hxI, fun c' hc' => ?_⟩
        rcases hc' with rfl | hc'
        · exact hxc
        · exact hxL' c' hc'
      · rintro ⟨hxI, hall⟩
        exact ⟨⟨hxI, hall c (Or.inl rfl)⟩, hxI, fun c' hc' => hall c' (Or.inr hc')⟩
  rcases hlist cs with ⟨J, ⟨_, q, cls, hcls⟩, hJmem⟩
  have hKfin : HasFiniteIndexIn I K := by
    refine ⟨fun _ hx => hx.1, q, cls, fun x y hx hy => ?_⟩
    rw [← hcls x y hx hy, hJmem]
    constructor
    · intro hK
      exact ⟨hK.1, fun c _ => hK.2 c⟩
    · rintro ⟨hI, hcs⟩
      exact ⟨hI, fun g => hcov g _ hcs⟩
  exact ⟨K, hKH, hKnorm, hKfin⟩

/-! ### Part 3: Concrete 2-stratum witness -/

private def zEvenSub : Subgroup zTimesZ2 where
  mem := fun x => x.2 = false
  one_mem := rfl
  mul_mem := fun ha hb => by simp [zTimesZ2, ha, hb]
  inv_mem := fun ha => by simp [zTimesZ2, ha]

private theorem zEvenSub_normal : IsNormalIn zTimesZ2 zEvenSub := by
  intro g h hh
  cases g with | mk a1 b1 =>
  cases h with | mk a2 b2 =>
  simp only [zEvenSub] at hh
  subst hh
  show xor (xor b1 false) b1 = false
  cases b1 <;> rfl

private theorem zEvenSub_fin : HasFiniteIndexIn (fullSubgroup zTimesZ2) zEvenSub := by
  refine ⟨fun _ _ => trivial, 2, fun x => if x.2 then ⟨1, by decide⟩ else ⟨0, by decide⟩,
    fun x y _ _ => ?_⟩
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  cases b1 <;> cases b2 <;> simp [zEvenSub, zTimesZ2]

private theorem pigeonhole_fin : ∀ (q : Nat) (f : Nat → Fin q),
    ∃ i j : Nat, i < j ∧ f i = f j := by
  intro q
  induction q with
  | zero => intro f; exact Fin.elim0 (f 0)
  | succ q ih =>
    intro f
    by_cases hlast : ∃ i j : Nat, i < j ∧ (f i).val = q ∧ (f j).val = q
    · rcases hlast with ⟨i, j, hlt, hi, hj⟩
      exact ⟨i, j, hlt, Fin.ext (by omega)⟩
    · -- At most one index maps to q; shift past it!
      have hex : ∃ M : Nat, ∀ k, M ≤ k → (f k).val < q := by
        by_cases h1 : ∃ i : Nat, (f i).val = q
        · rcases h1 with ⟨i, hi⟩
          refine ⟨i + 1, fun k hk => ?_⟩
          have hlt := (f k).isLt
          have hne : (f k).val ≠ q := fun hkq => hlast ⟨i, k, by omega, hi, hkq⟩
          omega
        · refine ⟨0, fun k _ => ?_⟩
          have hlt := (f k).isLt
          have hne : (f k).val ≠ q := fun hkq => h1 ⟨k, hkq⟩
          omega
      rcases hex with ⟨M, hM⟩
      let f' : Nat → Fin q := fun k => ⟨(f (M + k)).val, hM (M + k) (Nat.le_add_right M k)⟩
      rcases ih f' with ⟨i, j, hlt, heq⟩
      have hval : (f' i).val = (f' j).val := congrArg Fin.val heq
      exact ⟨M + i, M + j, by omega, Fin.ext hval⟩

private theorem part3 :
    StratumwiseQuasiUnipotent witnessSheaf ∧
    (¬ ∃ (q : Nat) (f : zTimesZ2.carrier → Fin q),
      ∀ x y, f x = f y →
        ∀ u : (witnessSheaf.stalk false).carrier,
          witnessSheaf.act x false u = witnessSheaf.act y false u) ∧
    ∃ (F : FiniteQuotientFiltration witnessSheaf) (hlen : F.len = 2),
      (∃ u, (F.step ⟨1, by omega⟩).mem false u ∧ u ≠ (witnessSheaf.stalk false).zero) ∧
      (∃ u, ¬ (F.step ⟨1, by omega⟩).mem false u) := by
  have hHI : SubLe zEvenSub (fullSubgroup zTimesZ2) := fun _ _ => trivial
  have hsoc_false : ∀ u : (witnessSheaf.stalk false).carrier,
      socleMem witnessSheaf zEvenSub hHI false 2 u := by
    intro u h1 hh1 h2 hh2
    cases u with | mk u1 u2 =>
    cases h1 with | mk a1 b1 =>
    cases h2 with | mk a2 b2 =>
    simp only [zEvenSub] at hh1 hh2
    subst hh1; subst hh2
    show (((u1 + a1 * u2) + -u1) + a2 * (u2 + -u2) + -((u1 + a1 * u2) + -u1),
      (u2 + -u2) + -(u2 + -u2)) = (0, 0)
    exact Prod.ext (by omega) (by omega)
  have hsoc_true : ∀ u : (witnessSheaf.stalk true).carrier,
      socleMem witnessSheaf zEvenSub hHI true 1 u := by
    intro u h1 hh1
    cases h1 with | mk a1 b1 =>
    simp only [zEvenSub] at hh1
    subst hh1
    change Int at u
    show u + -u = 0
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro r
    rcases r with ⟨rval, hrlt⟩
    rcases rval with _ | _ | rval
    · refine ⟨zEvenSub, hHI, 2, zEvenSub_normal, zEvenSub_fin, fun s hs u => ?_⟩
      cases s with
      | false => exact hsoc_false u
      | true => simp [witnessSheaf] at hs
    · refine ⟨zEvenSub, hHI, 1, zEvenSub_normal, zEvenSub_fin, fun s hs u => ?_⟩
      cases s with
      | false => simp [witnessSheaf] at hs
      | true => exact hsoc_true u
    · change rval + 2 < 2 at hrlt; omega
  · rintro ⟨q, f, hf⟩
    rcases pigeonhole_fin q (fun n => f ((n : Int), false)) with ⟨i, j, hlt, heq⟩
    have hact := hf ((i : Int), false) ((j : Int), false) heq (0, 1)
    have h1 : (0 + (i : Int) * 1, (1 : Int)) = (0 + (j : Int) * 1, (1 : Int)) := hact
    have h2 : (i : Int) = (j : Int) := by
      have := congrArg Prod.fst h1
      omega
    omega
  · rcases zEvenSub_fin with ⟨_, q, cls, hcls⟩
    let F : FiniteQuotientFiltration witnessSheaf := {
      len := 2
      step := fun i => socleSubsheaf witnessSheaf zEvenSub hHI zEvenSub_normal i.val
      bot := fun _ _ => Iff.rfl
      top := fun s u => by
        cases s with
        | false => exact hsoc_false u
        | true => exact socleMem_mono_succ witnessSheaf zEvenSub hHI true 1 (hsoc_true u)
      mono := fun i s u hu => socleMem_mono_succ witnessSheaf zEvenSub hHI s i.val hu
      quotSize := q
      quotMap := cls
      inertia_factors := fun i s u hu x y hx hy hxy => by
        have hmem : zEvenSub.mem (zTimesZ2.mul (zTimesZ2.inv x) y) := (hcls x y hx hy).mpr hxy
        have hdiff := hu (zTimesZ2.mul (zTimesZ2.inv x) y) hmem
        have hact := socleMem_act witnessSheaf zEvenSub hHI zEvenSub_normal i.val x s hdiff
        have hact' : socleMem witnessSheaf zEvenSub hHI s i.val
            (inertiaAct witnessSheaf x hx s
              ((witnessSheaf.stalk s).add
                (inertiaAct witnessSheaf (zTimesZ2.mul (zTimesZ2.inv x) y) (hHI _ hmem) s u)
                ((witnessSheaf.stalk s).neg u))) := hact
        rw [inertiaAct_add, inertiaAct_neg, ← inertiaAct_mul] at hact'
        have hmul : zTimesZ2.mul x (zTimesZ2.mul (zTimesZ2.inv x) y) = y := by
          rw [← zTimesZ2.mul_assoc, zTimesZ2.mul_right_inv, zTimesZ2.one_mul]
        have heq_y : inertiaAct witnessSheaf (zTimesZ2.mul x (zTimesZ2.mul (zTimesZ2.inv x) y))
            ((fullSubgroup zTimesZ2).mul_mem hx (hHI _ hmem)) s u =
            inertiaAct witnessSheaf y hy s u := by
          have h' : ∀ (z : zTimesZ2.carrier) (hz : (fullSubgroup zTimesZ2).mem z), z = y →
              inertiaAct witnessSheaf z hz s u = inertiaAct witnessSheaf y hy s u := by
            intro z hz rfl; rfl
          exact h' _ _ hmul
        rw [heq_y] at hact'
        exact hact'
    }
    refine ⟨F, rfl, ?_, ?_⟩
    · refine ⟨((1 : Int), (0 : Int)), ?_, ?_⟩
      · intro h hh
        cases h with | mk a b =>
        simp only [zEvenSub] at hh
        subst hh
        show ((1 + a * 0) + -1, 0 + -0) = (0, 0)
        exact Prod.ext (by simp) (by omega)
      · intro heq
        have h1 : (1 : Int) = 0 := congrArg Prod.fst heq
        omega
    · refine ⟨((0 : Int), (1 : Int)), fun hmem => ?_⟩
      have h1 := hmem ((1 : Int), false) rfl
      have h2 : ((0 + (1 : Int) * 1) + -0, (1 : Int) + -1) = (0, 0) := h1
      have h3 := congrArg Prod.fst h2
      omega

end OMA.S_mo_122351.Proof

theorem OMA.solution : type_of% @OMA.S_mo_122351.main :=
  ⟨OMA.S_mo_122351.Proof.part1,
   OMA.S_mo_122351.Proof.part2,
   OMA.S_mo_122351.Proof.part3⟩

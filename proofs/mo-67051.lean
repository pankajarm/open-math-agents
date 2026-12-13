import OMAStatements.S_mo_67051
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_67051

theorem x6_add_zero (G : AbData) (x : G.Carrier) : G.add x G.zero = x := by
  rw [G.add_comm, G.zero_add]

theorem x6_neg_add (G : AbData) (x : G.Carrier) : G.add (G.neg x) x = G.zero := by
  rw [G.add_comm, G.add_neg]

theorem x6_cancel (G : AbData) {a b c : G.Carrier} (h : G.add a b = G.add a c) : b = c := by
  have : G.add (G.neg a) (G.add a b) = G.add (G.neg a) (G.add a c) := by rw [h]
  rwa [← G.add_assoc, ← G.add_assoc, x6_neg_add, G.zero_add, G.zero_add] at this

theorem x6_hom_zero {A B : AbData} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h : B.add (f.toFun A.zero) (f.toFun A.zero) = B.add (f.toFun A.zero) B.zero := by
    rw [← f.map_add, A.zero_add, x6_add_zero]
  exact x6_cancel B h

theorem x6_eq_neg (G : AbData) {a b : G.Carrier} (h : G.add a b = G.zero) : b = G.neg a := by
  apply x6_cancel G (a := a)
  rw [h, G.add_neg]

theorem x6_hom_neg {A B : AbData} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply x6_eq_neg
  rw [← f.map_add, A.add_neg, x6_hom_zero]

theorem x6_eq_of_sub (G : AbData) {a b : G.Carrier} (h : G.add a (G.neg b) = G.zero) : a = b :=
  calc a = G.add a G.zero := (x6_add_zero G a).symm
    _ = G.add a (G.add (G.neg b) b) := by rw [x6_neg_add]
    _ = G.add (G.add a (G.neg b)) b := by rw [G.add_assoc]
    _ = b := by rw [h, G.zero_add]

theorem x6_sub_self (G : AbData) (a : G.Carrier) : G.add a (G.neg a) = G.zero := G.add_neg a

theorem x6_totsq {N : Nat} (D : BoundedDoubleCx N) (n : Nat) (x : TotCarrier D (n + 2)) :
    totD D n (totD D (n + 1) x) = totZero D n := by
  funext α
  obtain ⟨a, ha⟩ := α
  simp only [totD, totZero]
  split_ifs with h1 h2
  · rw [(D.dv _ n).map_add, D.dv_comp]
    erw [(D.dh ⟨a, h1⟩ n).map_add, D.dh_comp a (by omega) n]
    have e := D.anticomm ⟨a, h1⟩ n (x ⟨a + 1, by omega⟩)
    rw [(D.obj ⟨a, ha⟩ n).zero_add]
    erw [x6_add_zero, AbData.add_comm]
    exact e
  · rw [(D.dv _ n).map_add, D.dv_comp]
    have e := D.anticomm ⟨a, h1⟩ n (x ⟨a + 1, by omega⟩)
    rw [(D.obj ⟨a, ha⟩ n).zero_add]
    erw [AbData.add_comm]
    exact e
  · exact D.dv_comp _ _ _


theorem x6_split_totD {N : Nat} (D : BoundedDoubleCx N)
    (hdh : ∀ (α : Fin N) (n : Nat) (x : (D.obj α.succ (n + 1)).Carrier),
      (D.dh α n).toFun x = (D.obj α.castSucc n).zero) (n : Nat) (x : TotCarrier D (n + 1))
    (α : Fin (N + 1)) : totD D n x α = (D.dv α n).toFun (x α) := by
  simp only [totD]
  split_ifs with h
  · erw [hdh, x6_add_zero]
  · rfl

theorem x6_part1 (N : Nat) (D : BoundedDoubleCx N) :
      (∀ (n : Nat) (x : TotCarrier D (n + 2)),
        totD D n (totD D (n + 1) x) = totZero D n) ∧
      ((∀ (α : Fin N) (n : Nat) (x : (D.obj α.succ (n + 1)).Carrier),
          (D.dh α n).toFun x = (D.obj α.castSucc n).zero) →
        ∀ (n : Nat) (x : TotCarrier D (n + 1)),
          (IsTotCycle D n x ↔ ∀ α, IsVertCycle D α n (x α)) ∧
          (IsTotBoundary D n x ↔ ∀ α, IsVertBoundary D α n (x α))) := by
  refine ⟨x6_totsq D, fun hdh n x => ⟨?_, ?_⟩⟩
  · unfold IsTotCycle IsVertCycle
    rw [funext_iff]
    simp only [x6_split_totD D hdh, totZero]
  · unfold IsTotBoundary IsVertBoundary
    constructor
    · rintro ⟨y, rfl⟩ α
      exact ⟨y α, (x6_split_totD D hdh _ y α).symm⟩
    · intro h
      choose y hy using h
      refine ⟨y, funext fun α => ?_⟩
      rw [x6_split_totD D hdh]
      exact hy α


instance x6Zero (G : AbData) : Zero G.Carrier := ⟨G.zero⟩
instance x6Add (G : AbData) : Add G.Carrier := ⟨G.add⟩
instance x6Neg (G : AbData) : Neg G.Carrier := ⟨G.neg⟩

instance x6inst (G : AbData) : AddCommGroup G.Carrier where
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero := x6_add_zero G
  add_comm := G.add_comm
  neg_add_cancel := x6_neg_add G
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

theorem x6_a (G : AbData) (a b : G.Carrier) : G.add a b = a + b := rfl
theorem x6_z (G : AbData) : G.zero = 0 := rfl
theorem x6_n (G : AbData) (a : G.Carrier) : G.neg a = -a := rfl
theorem x6_ha {A B : AbData} (f : AbHom A B) (a b : A.Carrier) :
    f.toFun (a + b) = f.toFun a + f.toFun b := f.map_add a b
theorem x6_hz {A B : AbData} (f : AbHom A B) : f.toFun 0 = 0 := x6_hom_zero f
theorem x6_hn {A B : AbData} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (-a) = -f.toFun a := x6_hom_neg f a

/-- pair builder -/
def x6mk (D : BoundedDoubleCx 1) (n : Nat) (a : (D.obj ⟨0, by decide⟩ n).Carrier)
    (b : (D.obj ⟨1, by decide⟩ n).Carrier) : TotCarrier D n :=
  fun α =>
    match α with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b

theorem x6_ext (D : BoundedDoubleCx 1) (n : Nat) (f g : TotCarrier D n)
    (h0 : f ⟨0, by decide⟩ = g ⟨0, by decide⟩) (h1 : f ⟨1, by decide⟩ = g ⟨1, by decide⟩) :
    f = g := by
  funext α
  match α with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1

/-- typed dh -/
def x6dh (D : BoundedDoubleCx 1) (n : Nat) :
    AbHom (D.obj ⟨1, by decide⟩ (n + 1)) (D.obj ⟨0, by decide⟩ n) := D.dh ⟨0, by decide⟩ n

theorem x6_t0 (D : BoundedDoubleCx 1) (n : Nat) (x : TotCarrier D (n + 1)) :
    totD D n x ⟨0, by decide⟩ = (D.obj ⟨0, by decide⟩ n).add
      ((D.dv ⟨0, by decide⟩ n).toFun (x ⟨0, by decide⟩))
      ((D.dh ⟨0, by decide⟩ n).toFun (x ⟨1, by decide⟩)) := rfl

theorem x6_t1 (D : BoundedDoubleCx 1) (n : Nat) (x : TotCarrier D (n + 1)) :
    totD D n x ⟨1, by decide⟩ = (D.dv ⟨1, by decide⟩ n).toFun (x ⟨1, by decide⟩) := rfl

theorem x6_part2 (D : BoundedDoubleCx 1) (n : Nat) :
      (∀ (c₀ : (D.obj ⟨0, by decide⟩ (n + 1)).Carrier),
        IsVertCycle D ⟨0, by decide⟩ n c₀ →
          (IsTotBoundary D n (col0Incl D (n + 1) c₀) ↔
            ∃ c₁ : (D.obj ⟨1, by decide⟩ (n + 2)).Carrier,
              IsVertCycle D ⟨1, by decide⟩ (n + 1) c₁ ∧
              VertHomologous D ⟨0, by decide⟩ n c₀
                ((D.dh ⟨0, by decide⟩ (n + 1)).toFun c₁))) ∧
      (∀ (x : TotCarrier D (n + 1)),
        IsTotCycle D n x →
          (IsVertBoundary D ⟨1, by decide⟩ n (x ⟨1, by decide⟩) ↔
            ∃ c₀ : (D.obj ⟨0, by decide⟩ (n + 1)).Carrier,
              IsVertCycle D ⟨0, by decide⟩ n c₀ ∧
              TotHomologous D n x (col0Incl D (n + 1) c₀))) ∧
      (∀ (c₁ : (D.obj ⟨1, by decide⟩ (n + 2)).Carrier),
        IsVertCycle D ⟨1, by decide⟩ (n + 1) c₁ →
          ((∃ x : TotCarrier D (n + 2), IsTotCycle D (n + 1) x ∧ x ⟨1, by decide⟩ = c₁) ↔
            IsVertBoundary D ⟨0, by decide⟩ n
              ((D.dh ⟨0, by decide⟩ (n + 1)).toFun c₁))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c₀ _
    constructor
    · rintro ⟨y, hy⟩
      have e0 := congrFun hy ⟨0, by decide⟩
      have e1 := congrFun hy ⟨1, by decide⟩
      rw [x6_t0] at e0
      rw [x6_t1] at e1
      change (D.dv _ (n + 1)).toFun (y _) + (x6dh D (n + 1)).toFun (y _) = c₀ at e0
      refine ⟨y ⟨1, by decide⟩, e1, y ⟨0, by decide⟩, ?_⟩
      change (D.dv _ (n + 1)).toFun (y _) = c₀ + -(x6dh D (n + 1)).toFun (y _)
      rw [← e0]
      abel
    · rintro ⟨c₁, hc₁, z, hz⟩
      change (D.dv _ (n + 1)).toFun z = c₀ + -(x6dh D (n + 1)).toFun c₁ at hz
      refine ⟨x6mk D (n + 2) z c₁, x6_ext D _ _ _ ?_ ?_⟩
      · rw [x6_t0]
        change (D.dv _ (n + 1)).toFun z + (x6dh D (n + 1)).toFun c₁ = c₀
        rw [hz]
        abel
      · rw [x6_t1]
        exact hc₁
  · intro x hx
    have e0 := congrFun hx ⟨0, by decide⟩
    have e1 := congrFun hx ⟨1, by decide⟩
    rw [x6_t0] at e0
    rw [x6_t1] at e1
    change (D.dv _ n).toFun (x _) + (x6dh D n).toFun (x _) = 0 at e0
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨x _ + -(x6dh D (n + 1)).toFun w, ?_, ?_⟩
      · have an := D.anticomm (0 : Fin 1) n w
        change (x6dh D n).toFun ((D.dv _ (n + 1)).toFun w) +
          (D.dv _ n).toFun ((x6dh D (n + 1)).toFun w) = 0 at an
        rw [hw] at an
        change (D.dv _ n).toFun (x _ + -(x6dh D (n + 1)).toFun w) = 0
        rw [x6_ha, x6_hn]
        have h3 : (D.dv _ n).toFun (x _) + -(D.dv _ n).toFun ((x6dh D (n + 1)).toFun w) =
            ((D.dv _ n).toFun (x _) + (x6dh D n).toFun (x _)) -
            ((x6dh D n).toFun (x _) + (D.dv _ n).toFun ((x6dh D (n + 1)).toFun w)) := by abel
        rw [h3, e0, an, sub_zero]
      · refine ⟨x6mk D (n + 2) 0 w, x6_ext D _ _ _ ?_ ?_⟩
        · rw [x6_t0]
          change (D.dv _ (n + 1)).toFun 0 + (x6dh D (n + 1)).toFun w =
            x _ + -(x _ + -(x6dh D (n + 1)).toFun w)
          rw [x6_hz]
          abel
        · rw [x6_t1]
          change (D.dv _ (n + 1)).toFun w = x _ + -0
          rw [hw]
          abel
    · rintro ⟨c₀, _, y, hy⟩
      have f1 := congrFun hy ⟨1, by decide⟩
      rw [x6_t1] at f1
      refine ⟨y ⟨1, by decide⟩, ?_⟩
      rw [f1]
      change x _ + -0 = x _
      abel
  · intro c₁ hc₁
    constructor
    · rintro ⟨x, hx, rfl⟩
      have e0 := congrFun hx ⟨0, by decide⟩
      rw [x6_t0] at e0
      change (D.dv _ (n + 1)).toFun (x _) + (x6dh D (n + 1)).toFun (x _) = 0 at e0
      refine ⟨-(x ⟨0, by decide⟩), ?_⟩
      change (D.dv _ (n + 1)).toFun (-x _) = (x6dh D (n + 1)).toFun (x _)
      rw [x6_hn]
      exact neg_eq_of_add_eq_zero_right e0
    · rintro ⟨z, hz⟩
      change (D.dv _ (n + 1)).toFun z = (x6dh D (n + 1)).toFun c₁ at hz
      refine ⟨x6mk D (n + 2) (-z) c₁, x6_ext D _ _ _ ?_ ?_, rfl⟩
      · rw [x6_t0]
        change (D.dv _ (n + 1)).toFun (-z) + (x6dh D (n + 1)).toFun c₁ = 0
        rw [x6_hn, hz]
        abel
      · rw [x6_t1]
        exact hc₁


theorem x6_snake (S : ShortExactSeq) (c : S.C.Carrier) (hc : S.C.add c c = S.C.zero) :
    (∃ a : S.A.Carrier, SnakeDeltaRel S c a) ∧
    (∀ a₁ a₂ : S.A.Carrier,
      SnakeDeltaRel S c a₁ → SnakeDeltaRel S c a₂ →
        ∃ u : S.A.Carrier, S.A.add a₁ (S.A.neg a₂) = S.A.add u u) := by
  constructor
  · obtain ⟨b, hb⟩ := S.p_surj c
    have : S.p.toFun (S.B.add b b) = S.C.zero := by rw [S.p.map_add, hb, hc]
    obtain ⟨a, ha⟩ := (S.exact _).1 this
    exact ⟨a, b, hb, ha⟩
  · rintro a₁ a₂ ⟨b₁, hb₁, ha₁⟩ ⟨b₂, hb₂, ha₂⟩
    have : S.p.toFun (S.B.add b₁ (S.B.neg b₂)) = S.C.zero := by
      rw [S.p.map_add, x6_hom_neg, hb₁, hb₂, S.C.add_neg]
    obtain ⟨u, hu⟩ := (S.exact _).1 this
    refine ⟨u, S.i_inj _ _ ?_⟩
    rw [x6_a, x6_a, x6_n, x6_ha, x6_ha, x6_hn]
    rw [x6_a, x6_n] at hu
    rw [x6_a] at ha₁ ha₂
    rw [ha₁, ha₂, hu]
    abel

/-- group to data -/
abbrev x6ofG (G : Type) [AddCommGroup G] : AbData :=
  ⟨G, 0, (· + ·), Neg.neg, add_assoc, zero_add, add_comm, add_neg_cancel⟩

/-- zero hom -/
abbrev x6zh (A B : AbData) : AbHom A B := ⟨fun _ => B.zero, fun _ _ => (B.zero_add _).symm⟩

/-- objects -/
abbrev x6obj (G0 G1 : AbData) : Fin 2 → Nat → AbData
  | ⟨0, _⟩, 1 => G0
  | ⟨1, _⟩, 2 => G1
  | _, _ => x6ofG Unit

/-- horizontal maps -/
abbrev x6dhF (G0 G1 : AbData) (φ : AbHom G1 G0) :
    (α : Fin 1) → (n : Nat) → AbHom (x6obj G0 G1 α.succ (n + 1)) (x6obj G0 G1 α.castSucc n)
  | ⟨0, _⟩, 1 => φ
  | _, _ => x6zh _ _

/-- two column complex -/
abbrev x6D (G0 G1 : AbData) (φ : AbHom G1 G0) : BoundedDoubleCx 1 where
  obj := x6obj G0 G1
  dv _ _ := x6zh _ _
  dh := x6dhF G0 G1 φ
  dv_comp _ _ _ := rfl
  dh_comp k hk := by omega
  anticomm α n x := by
    show AbData.add _ ((x6dhF G0 G1 φ α n).toFun (AbData.zero _)) (AbData.zero _) = _
    rw [x6_hom_zero, x6_add_zero]


/-- nonsplit -/
abbrev x6Sns : ShortExactSeq where
  A := x6ofG (Fin 2)
  B := x6ofG (Fin 4)
  C := x6ofG (Fin 2)
  i := ⟨![0, 2], by decide⟩
  p := ⟨![0, 1, 0, 1], by decide⟩
  i_inj := by decide
  p_surj := by decide
  exact := by decide

/-- split -/
abbrev x6Ssp : ShortExactSeq where
  A := x6ofG (Fin 2)
  B := x6ofG (Fin 2 × Fin 2)
  C := x6ofG (Fin 2)
  i := ⟨fun a => (a, 0), by decide⟩
  p := ⟨fun b => b.2, by decide⟩
  i_inj := by decide
  p_surj := by decide
  exact := by decide

/-- trivial -/
abbrev x6Str : ShortExactSeq where
  A := x6ofG (Fin 4)
  B := x6ofG (Fin 4)
  C := x6ofG Unit
  i := ⟨fun a => a, fun _ _ => rfl⟩
  p := ⟨fun _ => (), fun _ _ => rfl⟩
  i_inj _ _ h := h
  p_surj _ := ⟨0, rfl⟩
  exact b := ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩

/-- id hom -/
abbrev x6id (G : AbData) : AbHom G G := ⟨fun a => a, fun _ _ => rfl⟩

/-- D nonsplit -/
abbrev x6Dns : BoundedDoubleCx 1 := x6D (x6ofG (Fin 2)) (x6ofG (Fin 2)) (x6id _)
/-- D split -/
abbrev x6Dsp : BoundedDoubleCx 1 := x6D (x6ofG (Fin 2)) (x6ofG (Fin 2)) (x6zh _ _)
/-- D trivial -/
abbrev x6Dtr : BoundedDoubleCx 1 := x6D (x6ofG (Fin 2)) (x6ofG Unit) (x6zh _ _)

theorem x6_ns_triv (n : Nat) : TotHomologyTrivial x6Dns n := by
  intro x hx
  match n with
  | 0 =>
    refine ⟨x6mk _ 2 () (x ⟨0, by decide⟩), x6_ext _ _ _ _ ?_ rfl⟩
    show (0 : Fin 2) + x ⟨0, by decide⟩ = x ⟨0, by decide⟩
    exact zero_add _
  | 1 =>
    have e0 := congrFun hx ⟨0, by decide⟩
    change (0 : Fin 2) + x ⟨1, by decide⟩ = 0 at e0
    rw [zero_add] at e0
    refine ⟨fun _ => (x6Dns.obj _ _).zero, x6_ext _ _ _ _ rfl ?_⟩
    exact e0.symm
  | k + 2 =>
    exact ⟨fun _ => (x6Dns.obj _ _).zero, x6_ext _ _ _ _ rfl rfl⟩

theorem x6_sp0 : ¬ TotHomologyTrivial x6Dsp 0 := by
  intro h
  obtain ⟨y, hy⟩ := h (x6mk _ 1 (1 : Fin 2) ()) (x6_ext _ _ _ _ rfl rfl)
  have e0 := congrFun hy ⟨0, by decide⟩
  change (0 : Fin 2) + 0 = 1 at e0
  exact absurd e0 (by decide)

theorem x6_sp1 : ¬ TotHomologyTrivial x6Dsp 1 := by
  intro h
  obtain ⟨y, hy⟩ := h (x6mk _ 2 () (1 : Fin 2)) (x6_ext _ _ _ _ rfl rfl)
  have e1 := congrFun hy ⟨1, by decide⟩
  change (0 : Fin 2) = 1 at e1
  exact absurd e1 (by decide)

theorem x6_tr0 : ¬ TotHomologyTrivial x6Dtr 0 := by
  intro h
  obtain ⟨y, hy⟩ := h (x6mk _ 1 (1 : Fin 2) ()) (x6_ext _ _ _ _ rfl rfl)
  have e0 := congrFun hy ⟨0, by decide⟩
  change (0 : Fin 2) + 0 = 1 at e0
  exact absurd e0 (by decide)


theorem x6_part3b : ∃ (S_ns S_sp S_tr : ShortExactSeq)
         (hnsA : S_ns.A.Carrier = Fin 2) (hnsB : S_ns.B.Carrier = Fin 4)
         (hnsC : S_ns.C.Carrier = Fin 2)
         (hspA : S_sp.A.Carrier = Fin 2) (hspB : S_sp.B.Carrier = (Fin 2 × Fin 2))
         (hspC : S_sp.C.Carrier = Fin 2)
         (htrA : S_tr.A.Carrier = Fin 4) (htrB : S_tr.B.Carrier = Fin 4)
         (htrC : S_tr.C.Carrier = Unit)
         (D_ns D_sp D_tr : BoundedDoubleCx 1),
        (∀ x y : S_ns.A.Carrier, cast hnsA (S_ns.A.add x y) = cast hnsA x + cast hnsA y) ∧
        (∀ x y : S_ns.B.Carrier, cast hnsB (S_ns.B.add x y) = cast hnsB x + cast hnsB y) ∧
        (∀ x y : S_ns.C.Carrier, cast hnsC (S_ns.C.add x y) = cast hnsC x + cast hnsC y) ∧
        (∀ x y : S_sp.A.Carrier, cast hspA (S_sp.A.add x y) = cast hspA x + cast hspA y) ∧
        (∀ x y : S_sp.B.Carrier,
          cast hspB (S_sp.B.add x y) =
            ((cast hspB x).1 + (cast hspB y).1, (cast hspB x).2 + (cast hspB y).2)) ∧
        (∀ x y : S_sp.C.Carrier, cast hspC (S_sp.C.add x y) = cast hspC x + cast hspC y) ∧
        (∀ x y : S_tr.A.Carrier, cast htrA (S_tr.A.add x y) = cast htrA x + cast htrA y) ∧
        (∀ x y : S_tr.B.Carrier, cast htrB (S_tr.B.add x y) = cast htrB x + cast htrB y) ∧
        (∀ _ : S_tr.C.Carrier, cast htrC S_tr.C.zero = ()) ∧
        (∃ (e₁ : (D_ns.obj ⟨1, by decide⟩ 2).Carrier = S_ns.C.Carrier)
           (e₀ : (D_ns.obj ⟨0, by decide⟩ 1).Carrier = S_ns.A.Carrier),
          ∀ x, SnakeDeltaRel S_ns (cast e₁ x)
            (cast e₀ ((D_ns.dh ⟨0, by decide⟩ 1).toFun x))) ∧
        (∃ (e₁ : (D_sp.obj ⟨1, by decide⟩ 2).Carrier = S_sp.C.Carrier)
           (e₀ : (D_sp.obj ⟨0, by decide⟩ 1).Carrier = S_sp.A.Carrier),
          ∀ x, SnakeDeltaRel S_sp (cast e₁ x)
            (cast e₀ ((D_sp.dh ⟨0, by decide⟩ 1).toFun x))) ∧
        (∃ (e₁ : (D_tr.obj ⟨1, by decide⟩ 2).Carrier = S_tr.C.Carrier)
           (e₀ : (D_tr.obj ⟨0, by decide⟩ 1).Carrier = Fin 2),
          ∀ x, ∃ a : S_tr.A.Carrier,
            SnakeDeltaRel S_tr (cast e₁ x) a ∧
            (cast htrA a).val % 2 = (cast e₀ ((D_tr.dh ⟨0, by decide⟩ 1).toFun x)).val) ∧
        (∀ n : Nat, TotHomologyTrivial D_ns n) ∧
        (¬ TotHomologyTrivial D_sp 0 ∧ ¬ TotHomologyTrivial D_sp 1) ∧
        (¬ TotHomologyTrivial D_tr 0) := by
  refine ⟨x6Sns, x6Ssp, x6Str, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, x6Dns, x6Dsp, x6Dtr,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, ⟨rfl, rfl, ?_⟩,
    ⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩, x6_ns_triv, ⟨x6_sp0, x6_sp1⟩, x6_tr0⟩
  · intro x
    match x with
    | ⟨0, _⟩ => exact ⟨0, rfl, rfl⟩
    | ⟨1, _⟩ => exact ⟨1, rfl, rfl⟩
  · intro x
    match x with
    | ⟨0, _⟩ => exact ⟨(0, 0), rfl, rfl⟩
    | ⟨1, _⟩ => exact ⟨(0, 1), rfl, rfl⟩
  · intro x
    exact ⟨0, ⟨0, rfl, rfl⟩, rfl⟩

end OMA.S_mo_67051

open OMA.S_mo_67051 in
theorem OMA.solution : type_of% @OMA.S_mo_67051.main :=
  ⟨x6_part1, x6_part2, fun S c hc => x6_snake S c hc, x6_part3b⟩

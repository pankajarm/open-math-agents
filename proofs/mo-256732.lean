import OMAStatements.S_mo_256732
import Mathlib
-- Credit: @pankajarm

namespace OMA.X246A

open OMA.S_mo_256732

theorem he_refl (α : Type) : HasEquiv α α := ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩

theorem he_symm {α β : Type} (h : HasEquiv α β) : HasEquiv β α := by
  obtain ⟨f, g, h1, h2⟩ := h
  exact ⟨g, f, h2, h1⟩

theorem he_trans {α β γ : Type} (h : HasEquiv α β) (h' : HasEquiv β γ) : HasEquiv α γ := by
  obtain ⟨f, g, h1, h2⟩ := h
  obtain ⟨f', g', h1', h2'⟩ := h'
  exact ⟨fun x => f' (f x), fun z => g (g' z), fun x => by simp [h1, h1'],
    fun z => by simp [h2, h2']⟩

theorem he_of_eq {α β : Type} (h : α = β) : HasEquiv α β := by
  subst h; exact he_refl α

theorem he_of_bij {α β : Type} (f : α → β) (h : IsBijective f) : HasEquiv α β := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨f, g, h1, h2⟩

/-! Part 1 -/

theorem gammaComp_zeroTo {m n : Nat} (f : GammaOpHom m n) :
    gammaComp (zeroTo m) f = zeroTo n := by
  unfold gammaComp zeroTo
  congr 1
  funext x
  exact f.map_base

theorem ptMap_ext {H : HomotopySpaceCat} {X Y : PtSpace H} (f g : PtMap X Y)
    (h : f.map = g.map) : f = g := by
  cases f; cases g; cases h; rfl

def liftPt {H : HomotopySpaceCat} (A : GammaSpace H) (x0 : H.Map H.pt (A.obj 0)) :
    PtGammaSpace H where
  obj n := ⟨A.obj n, H.comp x0 (A.map (zeroTo n))⟩
  map {m n} f := ⟨A.map f, by
    show H.comp (H.comp x0 (A.map (zeroTo m))) (A.map f) = H.comp x0 (A.map (zeroTo n))
    rw [H.comp_assoc, ← A.map_comp, gammaComp_zeroTo]⟩
  map_id n := ptMap_ext _ _ (A.map_id n)
  map_comp f g := ptMap_ext _ _ (A.map_comp f g)

theorem pi0_sub {H : HomotopySpaceCat} : ∀ x y : H.pi0 H.pt, x = y := by
  obtain ⟨f, g, h1, _⟩ := H.pi0_pt
  intro x y
  rw [← h1 x, ← h1 y]

theorem pi0_nonempty {H : HomotopySpaceCat} : Nonempty (H.pi0 H.pt) := by
  obtain ⟨f, g, _, _⟩ := H.pi0_pt
  exact ⟨g ()⟩

theorem special_pi0_sub {H : HomotopySpaceCat} (A : GammaSpace H) (hA : IsSpecial A) :
    ∀ x y : H.pi0 (A.obj 0), x = y := by
  have h0 := H.pi0_we (hA 0)
  obtain ⟨g, h1, _⟩ := h0
  intro x y
  rw [← h1 x, ← h1 y]
  exact congrArg g (pi0_sub (H := H) _ _)

theorem not_special_adjoin {H : HomotopySpaceCat} (A : GammaSpace H) (hA : IsSpecial A) :
    ¬ IsSpecial (adjoinDisjointPt A) := by
  intro hB
  obtain ⟨g, _, h2⟩ := H.pi0_we (hA 0)
  obtain ⟨p⟩ := (pi0_nonempty : Nonempty (H.pi0 H.pt))
  have a : H.pi0 (A.obj 0) := g p
  obtain ⟨g', h1', _⟩ := H.pi0_we (hB 0)
  obtain ⟨e, e', he1, he2⟩ := H.pi0_disjoint (A.obj 0)
  have key : e' none = e' (some a) := by
    rw [← h1' (e' none), ← h1' (e' (some a))]
    exact congrArg g' (pi0_sub (H := H) _ _)
  have := congrArg e key
  rw [he2, he2] at this
  cases this

theorem part1 : ∀ (H : HomotopySpaceCat) (A : GammaSpace H),
      (IsReduced A →
        ∃ P : PtGammaSpace H,
          (∀ n, (P.obj n).space = A.obj n) ∧
          (∀ {m n} (f : GammaOpHom m n),
            HEq (P.map f).map (A.map f))) ∧
      (IsSpecial A →
        ∀ (x0 y0 : H.Map H.pt (A.obj 0)),
          (∃ P : PtGammaSpace H,
            (∀ n, (P.obj n).space = A.obj n) ∧
            (∀ n, HEq (P.obj n).base (H.comp x0 (A.map (zeroTo n))))) ∧
          (∀ n (u : H.pi0 H.pt),
            H.pi0_map (H.comp x0 (A.map (zeroTo n))) u =
            H.pi0_map (H.comp y0 (A.map (zeroTo n))) u)) ∧
      (IsSpecial A → ¬ IsSpecial (adjoinDisjointPt A)) := by
  intro H A
  refine ⟨?_, ?_, not_special_adjoin A⟩
  · intro hR
    have x0 : H.Map H.pt (A.obj 0) := by
      unfold S_mo_256732.IsReduced at hR
      rw [hR]; exact H.id H.pt
    exact ⟨liftPt A x0, fun _ => rfl, fun _ => HEq.rfl⟩
  · intro hS x0 y0
    refine ⟨⟨liftPt A x0, fun _ => rfl, fun _ => HEq.rfl⟩, ?_⟩
    intro n u
    rw [H.pi0_map_comp, H.pi0_map_comp, special_pi0_sub A hS (H.pi0_map x0 u) (H.pi0_map y0 u)]

/-! Part 2 -/

def kuLevel (L : LoopSystem) (K : PtSpace L.H) : Nat → PtSpace L.H
  | 0 => K
  | 1 => L.loop K
  | n + 2 => kuLevel L K n

def kuStruct (L : LoopSystem) (K : PtSpace L.H) (b : PtMap K (L.loop (L.loop K))) :
    ∀ n, PtMap (kuLevel L K n) (L.loop (kuLevel L K (n + 1)))
  | 0 => b
  | 1 => ptId (L.loop K)
  | n + 2 => kuStruct L K b n

theorem kuStruct_we (L : LoopSystem) (K : PtSpace L.H) (b : PtMap K (L.loop (L.loop K)))
    (hb : L.H.IsWE b.map) : ∀ n, L.H.IsWE (kuStruct L K b n).map
  | 0 => hb
  | 1 => L.H.we_id _
  | n + 2 => kuStruct_we L K b hb n

def KUspec (L : LoopSystem) (K : PtSpace L.H) (b : PtMap K (L.loop (L.loop K)))
    (hb : L.H.IsWE b.map) : OmegaSpectrum L where
  level := kuLevel L K
  structMap := kuStruct L K b
  isOmega := kuStruct_we L K b hb

def kgLevel (L : LoopSystem) (E : PosOmegaSpectrum L) : Nat → PtSpace L.H
  | 0 => L.loop (E.level 1)
  | n + 1 => E.level (n + 1)

def kgStruct (L : LoopSystem) (E : PosOmegaSpectrum L) :
    ∀ n, PtMap (kgLevel L E n) (L.loop (kgLevel L E (n + 1)))
  | 0 => ptId _
  | n + 1 => E.structMap (n + 1)

def kgSpec (L : LoopSystem) (E : PosOmegaSpectrum L) : OmegaSpectrum L where
  level := kgLevel L E
  structMap := kgStruct L E
  isOmega n := by
    cases n with
    | zero => exact L.H.we_id _
    | succ n => exact E.isPosOmega (n + 1) (by omega)

theorem kuLevel_even (L : LoopSystem) (K : PtSpace L.H) : ∀ j, kuLevel L K (2 * j) = K
  | 0 => rfl
  | j + 1 => by
    rw [show 2 * (j + 1) = 2 * j + 2 by ring]
    exact kuLevel_even L K j

theorem kuLevel_odd (L : LoopSystem) (K : PtSpace L.H) : ∀ j, kuLevel L K (2 * j + 1) = L.loop K
  | 0 => rfl
  | j + 1 => by
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring]
    exact kuLevel_odd L K j

theorem iterLoop_succ' (L : LoopSystem) : ∀ (k : Nat) (X : PtSpace L.H),
    iterLoop L (k + 1) X = iterLoop L k (L.loop X)
  | 0, _ => rfl
  | k + 1, X => by
    show L.loop (iterLoop L (k + 1) X) = L.loop (iterLoop L k (L.loop X))
    rw [iterLoop_succ' L k X]

theorem iterLoopMap_we (L : LoopSystem) : ∀ (k : Nat) {X Y : PtSpace L.H} (f : PtMap X Y),
    L.H.IsWE f.map → L.H.IsWE (iterLoopMap L k f).map
  | 0, _, _, _, h => h
  | k + 1, _, _, f, h => L.loop_preserves_we _ (iterLoopMap_we L k f h)

theorem ku_period_nat (L : LoopSystem) (K : PtSpace L.H) (b : PtMap K (L.loop (L.loop K)))
    (hb : L.H.IsWE b.map) (k : Nat) :
    HasEquiv (L.H.pi0 (iterLoop L k K).space) (L.H.pi0 (iterLoop L (k + 2) K).space) := by
  have e : iterLoop L (k + 2) K = iterLoop L k (L.loop (L.loop K)) := by
    rw [iterLoop_succ', iterLoop_succ']
  rw [e]
  exact he_of_bij _ (L.H.pi0_we (iterLoopMap_we L k b hb))

theorem ku_period (L : LoopSystem) (K : PtSpace L.H) (b : PtMap K (L.loop (L.loop K)))
    (hb : L.H.IsWE b.map) (m : Int) :
    HasEquiv (stablePi L (KUspec L K b hb) m) (stablePi L (KUspec L K b hb) (m + 2)) := by
  rcases m with k | k
  · have e : Int.ofNat k + 2 = Int.ofNat (k + 2) := rfl
    rw [e]
    exact ku_period_nat L K b hb k
  · rcases k with _ | _ | k
    · exact he_refl _
    · exact he_refl _
    · have e : Int.negSucc (k + 2) + 2 = Int.negSucc k := by
        simp only [Int.negSucc_eq]; push_cast; ring
      rw [e]
      exact he_refl _

theorem int_two_step (P : Int → Prop) (h0 : P 0) (h1 : P 1)
    (hup : ∀ m, P m → P (m + 2)) (hdown : ∀ m, P (m + 2) → P m) : ∀ m, P m := by
  have key : ∀ m, P m ∧ P (m + 1) := by
    intro m
    induction m using Int.induction_on with
    | zero => exact ⟨h0, by simpa using h1⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have := hup _ ih.1
      have e : ((i : Int) + 1 + 1) = (i : Int) + 2 := by ring
      rw [e]; exact this
    | pred i ih =>
      refine ⟨?_, ?_⟩
      · apply hdown
        have e : (-(i : Int) - 1 + 2) = -(i : Int) + 1 := by ring
        rw [e]; exact ih.2
      · have e : (-(i : Int) - 1 + 1) = -(i : Int) := by ring
        rw [e]; exact ih.1
  exact fun m => (key m).1

theorem part2 : ∀ (L : LoopSystem) (E : PosOmegaSpectrum L) (_ : BottPeriodicityData L E),
      ∃ (ku_gp KU : OmegaSpectrum L),
        (∀ k : Nat, HasEquiv (stablePi L ku_gp (Int.ofNat k)) (stablePi L KU (Int.ofNat k))) ∧
        (∀ m : Int, HasEquiv (stablePi L KU m) (stablePi L KU (m + 2))) ∧
        (∀ j : Nat, HasEquiv (stablePi L KU (Int.negSucc (2 * j + 1)))
          (homotopySet L 0 (L.loop (E.level 1)))) ∧
        (∀ j : Nat, HasEquiv (stablePi L KU (Int.negSucc (2 * j)))
          (homotopySet L 1 (L.loop (E.level 1)))) ∧
        (IsConnectivePosOmega L E →
          ∀ k : Nat, HasEquiv (stablePi L ku_gp (Int.negSucc k)) Unit) ∧
        (∀ F : OmegaSpectrum L,
          (∀ m : Int, HasEquiv (stablePi L F m) (stablePi L F (m + 2))) →
          HasEquiv (stablePi L F (Int.ofNat 0)) (stablePi L ku_gp (Int.ofNat 0)) →
          HasEquiv (stablePi L F (Int.ofNat 1)) (stablePi L ku_gp (Int.ofNat 1)) →
          ∀ m : Int, HasEquiv (stablePi L F m) (stablePi L KU m)) ∧
        (∀ f : SpectrumMap L ku_gp KU,
          L.H.IsWE (f.levelMap 0).map →
          ∀ k : Nat, IsBijective (L.H.pi0_map (iterLoopMap L k (f.levelMap 0)).map)) := by
  intro L E bd
  refine ⟨kgSpec L E, KUspec L (L.loop (E.level 1)) bd.bottMap bd.bott_we,
    fun k => he_refl _, ku_period L _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    show HasEquiv (L.H.pi0 (kuLevel L (L.loop (E.level 1)) (2 * j + 1 + 1)).space) _
    rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, kuLevel_even]
    exact he_refl _
  · intro j
    show HasEquiv (L.H.pi0 (kuLevel L (L.loop (E.level 1)) (2 * j + 1)).space) _
    rw [kuLevel_odd]
    exact he_refl _
  · intro hc k
    exact hc (k + 1) (by omega)
  · intro F hF h0 h1
    apply int_two_step
    · exact h0
    · exact h1
    · intro m hm
      exact he_trans (he_symm (hF m)) (he_trans hm (ku_period L _ _ _ m))
    · intro m hm
      exact he_trans (hF m) (he_trans hm (he_symm (ku_period L _ _ _ m)))
  · intro f hf k
    exact L.H.pi0_we (iterLoopMap_we L k _ hf)

/-! Part 3 -/

def finH : HomotopySpaceCat where
  Space := Nat
  Map X Y := Fin X → Fin Y
  id _ := fun x => x
  comp f g := fun x => g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  IsWE f := IsBijective f
  we_id _ := ⟨fun x => x, fun _ => rfl, fun _ => rfl⟩
  we_comp := by
    rintro X Y Z f g ⟨f', hf1, hf2⟩ ⟨g', hg1, hg2⟩
    exact ⟨fun z => f' (g' z), fun x => by simp [hf1, hg1], fun z => by simp [hf2, hg2]⟩
  we_two_of_three_left := by
    rintro X Y Z f g ⟨g', hg1, hg2⟩ ⟨h', hh1, hh2⟩
    refine ⟨fun y => h' (g y), fun x => hh1 x, fun y => ?_⟩
    have := hh2 (g y)
    have e := congrArg g' this
    simpa [hg1] using e
  we_two_of_three_right := by
    rintro X Y Z f g ⟨f', hf1, hf2⟩ ⟨h', hh1, hh2⟩
    refine ⟨fun z => f (h' z), fun y => ?_, fun z => hh2 z⟩
    have := hh1 (f' y)
    simp only [hf2] at this
    show f (h' (g y)) = y
    rw [this, hf2]
  pt := 1
  toPt _ := fun _ => 0
  toPt_unique f g := funext fun _ => Subsingleton.elim _ _
  prod X Y := X * Y
  fst X Y := fun p => (finProdFinEquiv.symm p).1
  snd X Y := fun p => (finProdFinEquiv.symm p).2
  pair f g := fun z => finProdFinEquiv (f z, g z)
  pair_fst f g := funext fun z => by simp
  pair_snd f g := funext fun z => by simp
  pair_unique h1 h2 e1 e2 := funext fun z =>
    finProdFinEquiv.symm.injective (Prod.ext (congrFun e1 z) (congrFun e2 z))
  addDisjointPt X := X + 1
  disjointMap f := fun i => Fin.cases 0 (fun j => (f j).succ) i
  disjointMap_id X := funext fun i => by cases i using Fin.cases <;> simp
  disjointMap_comp f g := funext fun i => by cases i using Fin.cases <;> simp
  disjointInl _ := Fin.succ
  disjointBase _ := fun _ => 0
  disjointRec f p := fun i => Fin.cases (p 0) f i
  disjointRec_inl f p := funext fun j => by simp
  disjointRec_base f p := funext fun x => by
    have : x = 0 := Subsingleton.elim _ _
    subst this; simp
  disjointRec_unique h1 h2 e1 e2 := funext fun i => by
    cases i using Fin.cases with
    | zero => exact congrFun e2 0
    | succ j => exact congrFun e1 j
  pi0 X := Fin X
  pi0_map f := f
  pi0_map_id _ _ := rfl
  pi0_map_comp _ _ _ := rfl
  pi0_we h := h
  pi0_pt := ⟨fun _ => (), fun _ => 0, fun x => Subsingleton.elim _ _, fun _ => rfl⟩
  pi0_disjoint X := ⟨finSuccEquiv X, (finSuccEquiv X).symm, fun x => by simp, fun y => by simp⟩

def finL : LoopSystem where
  H := finH
  loop X := X
  loopMap f := f
  loopMap_id _ := rfl
  loopMap_comp _ _ := rfl
  loop_preserves_we _ h := h

def trivA : GammaSpace finH where
  obj _ := (1 : Nat)
  map _ := fun x => x
  map_id _ := rfl
  map_comp _ _ := rfl

def finSp (n : Nat) : finH.Space := n

theorem iterProd_one : ∀ n, iterProd finH (finSp 1) n = finSp 1
  | 0 => rfl
  | n + 1 => by
    show @HMul.hMul Nat Nat Nat _ 1 (iterProd finH (finSp 1) n) = (1 : Nat)
    rw [iterProd_one n]
    rfl

theorem bij_fin1 : ∀ (m : Nat) (_ : m = 1) (f : Fin 1 → Fin m), IsBijective f := by
  intro m hm f
  subst hm
  exact ⟨fun x => x, fun x => Subsingleton.elim _ _, fun x => Subsingleton.elim _ _⟩

theorem trivA_special : IsSpecial trivA := by
  intro n
  exact bij_fin1 _ (iterProd_one n) _

def trivE : PosOmegaSpectrum finL where
  level _ := ⟨(1 : Nat), fun x => x⟩
  structMap _ := ptId _
  isPosOmega _ _ := finH.we_id _

def trivBott : BottPeriodicityData finL trivE where
  bottMap := ptId _
  bott_we := finH.we_id _

def twoKU : OmegaSpectrum finL where
  level _ := ⟨(2 : Nat), fun _ => 0⟩
  structMap _ := ptId _
  isOmega _ := finH.we_id _

theorem iterLoop_fin : ∀ (k : Nat) (X : PtSpace finL.H), iterLoop finL k X = X
  | 0, _ => rfl
  | k + 1, X => iterLoop_fin k X

theorem twoKU_pi (m : Int) : stablePi finL twoKU m = Fin 2 := by
  rcases m with k | k
  · show Fin (iterLoop finL k _).space = Fin 2
    rw [iterLoop_fin]; rfl
  · rfl

theorem part3 : ∃ (L : LoopSystem) (A : GammaSpace L.H) (E : PosOmegaSpectrum L)
       (_ : BottPeriodicityData L E) (KU : OmegaSpectrum L),
      IsReduced A ∧
      IsSpecial A ∧
      ¬ IsSpecial (adjoinDisjointPt A) ∧
      IsConnectivePosOmega L E ∧
      (∀ m : Int, HasEquiv (stablePi L KU m) (stablePi L KU (m + 2))) ∧
      (∃ a b : stablePi L KU (-1), a ≠ b) ∧
      (∃ c d : stablePi L KU (-2), c ≠ d) := by
  refine ⟨finL, trivA, trivE, trivBott, twoKU, rfl, trivA_special,
    not_special_adjoin trivA trivA_special, ?_, ?_, ?_, ?_⟩
  · intro n _
    exact ⟨fun _ => (), fun _ => (0 : Fin 1), fun x => Subsingleton.elim (α := Fin 1) _ _,
      fun _ => rfl⟩
  · intro m
    rw [twoKU_pi, twoKU_pi]
    exact he_refl _
  · rw [twoKU_pi]
    exact ⟨0, 1, by decide⟩
  · rw [twoKU_pi]
    exact ⟨0, 1, by decide⟩

end OMA.X246A

theorem OMA.solution : type_of% @OMA.S_mo_256732.main :=
  ⟨OMA.X246A.part1, OMA.X246A.part2, OMA.X246A.part3⟩

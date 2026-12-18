import OMAStatements.S_mo_235186
import Mathlib
-- Credit: @pankajarm

namespace OMA.W2c
open OMA.S_mo_235186

instance instZ (M : AbGrp) : Zero M.Carrier := ⟨M.zero⟩
instance instA (M : AbGrp) : Add M.Carrier := ⟨M.add⟩
instance instN (M : AbGrp) : Neg M.Carrier := ⟨M.neg⟩

instance instACG (M : AbGrp) : AddCommGroup M.Carrier where
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := fun a => by
    show M.add a M.zero = a
    rw [M.add_comm]; exact M.zero_add a
  nsmul := fun n a => M.nsmul n a
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun n a => by
    show M.add a (M.nsmul n a) = M.add (M.nsmul n a) a
    exact M.add_comm _ _
  zsmul := zsmulRec
  neg_add_cancel := M.add_left_neg
  add_comm := M.add_comm

theorem addE (M : AbGrp) (a b : M.Carrier) : M.add a b = a + b := rfl
theorem zeroE (M : AbGrp) : M.zero = (0 : M.Carrier) := rfl
theorem negE (M : AbGrp) (a : M.Carrier) : M.neg a = -a := rfl
theorem nsmulE (M : AbGrp) (n : ℕ) (a : M.Carrier) : M.nsmul n a = n • a := rfl

def homOf {A B : AbGrp} (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

theorem homOf_apply {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) : homOf f x = f.toFun x := rfl

theorem hom_zero {A B : AbGrp} (f : AbHom A B) : f.toFun 0 = 0 := (homOf f).map_zero
theorem hom_add {A B : AbGrp} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y
theorem hom_neg {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) : f.toFun (-x) = - f.toFun x :=
  (homOf f).map_neg x
theorem hom_sub {A B : AbGrp} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := (homOf f).map_sub x y
theorem hom_nsmul {A B : AbGrp} (f : AbHom A B) (n : ℕ) (x : A.Carrier) :
    f.toFun (n • x) = n • f.toFun x := (homOf f).map_nsmul n x

-- cocycle lemmas
theorem coc {G M : AbGrp} (c : SymCocycle2 G M) (x y z : G.Carrier) :
    c.f y z + c.f x (y + z) = c.f (x + y) z + c.f x y := c.cocycle x y z
theorem cnorm {G M : AbGrp} (c : SymCocycle2 G M) (x : G.Carrier) : c.f 0 x = 0 := c.norm_zero x
theorem cnorm' {G M : AbGrp} (c : SymCocycle2 G M) (x : G.Carrier) : c.f x 0 = 0 := by
  rw [c.sym]; exact c.norm_zero x

theorem coc_ext {G M : AbGrp} (c1 c2 : SymCocycle2 G M) (h : c1.f = c2.f) : c1 = c2 := by
  cases c1; cases c2; cases h; rfl

theorem rel_iff {G M : AbGrp} (c1 c2 : SymCocycle2 G M) :
    CohomExt1Rel G M c1 c2 ↔ ∃ h : G.Carrier → M.Carrier, h 0 = 0 ∧
      ∀ x y, c1.f x y - c2.f x y = h x + h y - h (x + y) := by
  constructor
  · rintro ⟨h, h0, hh⟩
    refine ⟨h, h0, fun x y => ?_⟩
    have := hh x y
    simp only [symCocycle2Add, symCocycle2Neg, addE, negE] at this
    rw [sub_eq_add_neg, this, sub_eq_add_neg]
  · rintro ⟨h, h0, hh⟩
    refine ⟨h, h0, fun x y => ?_⟩
    have := hh x y
    show c1.f x y + -c2.f x y = h x + h y + -h (x + y)
    rw [← sub_eq_add_neg, this, sub_eq_add_neg]

theorem rel_equiv (G M : AbGrp) : Equivalence (CohomExt1Rel G M) where
  refl c := (rel_iff c c).mpr ⟨fun _ => 0, rfl, fun x y => by simp⟩
  symm := by
    intro c1 c2 h
    obtain ⟨h, h0, hh⟩ := (rel_iff _ _).mp h
    refine (rel_iff _ _).mpr ⟨fun x => - h x, by simp [h0], fun x y => ?_⟩
    have := hh x y
    rw [← neg_sub, this]; dsimp only; abel
  trans := by
    intro c1 c2 c3 h12 h23
    obtain ⟨h, h0, hh⟩ := (rel_iff _ _).mp h12
    obtain ⟨k, k0, hk⟩ := (rel_iff _ _).mp h23
    refine (rel_iff _ _).mpr ⟨fun x => h x + k x, by simp [h0, k0], fun x y => ?_⟩
    have e1 := hh x y
    have e2 := hk x y
    calc c1.f x y - c3.f x y = (c1.f x y - c2.f x y) + (c2.f x y - c3.f x y) := by abel
      _ = _ := by rw [e1, e2]; dsimp only; abel

theorem mk_eq_iff {G M : AbGrp} (c1 c2 : SymCocycle2 G M) :
    cohomExt1Mk c1 = cohomExt1Mk c2 ↔ CohomExt1Rel G M c1 c2 := by
  constructor
  · intro h
    exact (Equivalence.eqvGen_iff (rel_equiv G M)).mp (Quot.eqvGen_exact h)
  · intro h; exact Quot.sound h

theorem mk_eq_iff' {G M : AbGrp} (c1 c2 : SymCocycle2 G M) :
    cohomExt1Mk c1 = cohomExt1Mk c2 ↔ ∃ h : G.Carrier → M.Carrier, h 0 = 0 ∧
      ∀ x y, c1.f x y - c2.f x y = h x + h y - h (x + y) := by
  rw [mk_eq_iff, rel_iff]

-- the extension group
structure Ex {G M : AbGrp} (c : SymCocycle2 G M) where
  m : M.Carrier
  g : G.Carrier

theorem Ex.ext' {G M : AbGrp} {c : SymCocycle2 G M} (a b : Ex c) (h1 : a.m = b.m) (h2 : a.g = b.g) :
    a = b := by
  cases a; cases b; cases h1; cases h2; rfl

instance instExAdd {G M : AbGrp} (c : SymCocycle2 G M) : Add (Ex c) :=
  ⟨fun a b => ⟨a.m + b.m + c.f a.g b.g, a.g + b.g⟩⟩
instance instExZero {G M : AbGrp} (c : SymCocycle2 G M) : Zero (Ex c) := ⟨⟨0, 0⟩⟩
instance instExNeg {G M : AbGrp} (c : SymCocycle2 G M) : Neg (Ex c) :=
  ⟨fun a => ⟨-a.m - c.f (-a.g) a.g, -a.g⟩⟩

theorem ex_add_m {G M : AbGrp} {c : SymCocycle2 G M} (a b : Ex c) : (a + b).m = a.m + b.m + c.f a.g b.g := rfl
theorem ex_add_g {G M : AbGrp} {c : SymCocycle2 G M} (a b : Ex c) : (a + b).g = a.g + b.g := rfl

instance instExACG {G M : AbGrp} (c : SymCocycle2 G M) : AddCommGroup (Ex c) where
  add_assoc a b d := by
    apply Ex.ext'
    · show a.m + b.m + c.f a.g b.g + d.m + c.f (a.g + b.g) d.g =
        a.m + (b.m + d.m + c.f b.g d.g) + c.f a.g (b.g + d.g)
      have := coc c a.g b.g d.g
      linear_combination (norm := abel) -this
    · exact add_assoc a.g b.g d.g
  zero_add a := by
    apply Ex.ext'
    · show 0 + a.m + c.f 0 a.g = a.m
      rw [cnorm]; abel
    · exact zero_add a.g
  add_zero a := by
    apply Ex.ext'
    · show a.m + 0 + c.f a.g 0 = a.m
      rw [cnorm']; abel
    · exact add_zero a.g
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    apply Ex.ext'
    · show -a.m - c.f (-a.g) a.g + a.m + c.f (-a.g) a.g = 0
      abel
    · exact neg_add_cancel a.g
  add_comm a b := by
    apply Ex.ext'
    · show a.m + b.m + c.f a.g b.g = b.m + a.m + c.f b.g a.g
      rw [c.sym]; abel
    · exact add_comm a.g b.g

def ι {G M : AbGrp} (c : SymCocycle2 G M) (m : M.Carrier) : Ex c := ⟨m, 0⟩
def σ {G M : AbGrp} (c : SymCocycle2 G M) (x : G.Carrier) : Ex c := ⟨0, x⟩

theorem ι_add {G M : AbGrp} (c : SymCocycle2 G M) (a b : M.Carrier) : ι c (a + b) = ι c a + ι c b := by
  apply Ex.ext'
  · show a + b = a + b + c.f 0 0
    rw [cnorm]; abel
  · show (0 : G.Carrier) = 0 + 0
    simp

def ιh {G M : AbGrp} (c : SymCocycle2 G M) : M.Carrier →+ Ex c :=
  AddMonoidHom.mk' (ι c) (ι_add c)

theorem ι_nsmul {G M : AbGrp} (c : SymCocycle2 G M) (n : ℕ) (a : M.Carrier) :
    ι c (n • a) = n • ι c a := (ιh c).map_nsmul n a

theorem ι_inj {G M : AbGrp} (c : SymCocycle2 G M) (a b : M.Carrier) (h : ι c a = ι c b) : a = b :=
  congrArg Ex.m h

theorem ισ {G M : AbGrp} (c : SymCocycle2 G M) (m : M.Carrier) (x : G.Carrier) :
    ι c m + σ c x = ⟨m, x⟩ := by
  apply Ex.ext'
  · show m + 0 + c.f 0 x = m
    rw [cnorm]; abel
  · show 0 + x = x
    simp

theorem ι_add_mk {G M : AbGrp} (c : SymCocycle2 G M) (m m' : M.Carrier) (x : G.Carrier) :
    ι c m + (⟨m', x⟩ : Ex c) = ⟨m + m', x⟩ := by
  apply Ex.ext'
  · show m + m' + c.f 0 x = m + m'
    rw [cnorm]; abel
  · show 0 + x = x
    simp

theorem σσ {G M : AbGrp} (c : SymCocycle2 G M) (x y : G.Carrier) :
    σ c x + σ c y = ι c (c.f x y) + σ c (x + y) := by
  rw [ισ]
  apply Ex.ext'
  · show 0 + 0 + c.f x y = c.f x y
    abel
  · rfl

def S {G M : AbGrp} (c : SymCocycle2 G M) (n : ℕ) (x : G.Carrier) : M.Carrier :=
  ∑ k ∈ Finset.range n, c.f (k • x) x

theorem nsmul_σ {G M : AbGrp} (c : SymCocycle2 G M) (n : ℕ) (x : G.Carrier) :
    n • σ c x = ⟨S c n x, n • x⟩ := by
  induction n with
  | zero =>
    rw [zero_nsmul]
    apply Ex.ext'
    · show (0 : M.Carrier) = ∑ k ∈ Finset.range 0, c.f (k • x) x
      simp
    · show (0 : G.Carrier) = 0 • x
      simp
  | succ n ih =>
    rw [succ_nsmul, ih]
    apply Ex.ext'
    · show S c n x + 0 + c.f (n • x) x = S c (n+1) x
      simp [S, Finset.sum_range_succ]
    · show n • x + x = (n+1) • x
      rw [succ_nsmul]

theorem S_mul {G M : AbGrp} (c : SymCocycle2 G M) (a b : ℕ) (x : G.Carrier) :
    S c (a * b) x = a • S c b x + S c a (b • x) := by
  have h1 := nsmul_σ c (a * b) x
  rw [mul_nsmul', nsmul_σ, ← ισ, nsmul_add, ← ι_nsmul, nsmul_σ, ι_add_mk] at h1
  exact (congrArg Ex.m h1).symm


theorem hom_vanish (p : ℕ) (G : PDivisibleGroup p) (M : AbGrp) (n : ℕ)
    (hM : ∀ m : M.Carrier, M.nsmul (p ^ n) m = M.zero) (f : AbHom G.G M) (x : G.G.Carrier) :
    f.toFun x = M.zero := by
  have hdiv : ∀ k (x : G.G.Carrier), ∃ y : G.G.Carrier, (p ^ k) • y = x := by
    intro k
    induction k with
    | zero => intro x; exact ⟨x, by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨y, hy⟩ := ih x
      obtain ⟨y', hy'⟩ := G.divisible y
      refine ⟨y', ?_⟩
      rw [pow_succ, mul_nsmul']
      rw [nsmulE] at hy'
      rw [hy', hy]
  obtain ⟨y, rfl⟩ := hdiv n x
  rw [hom_nsmul]
  exact hM _

def cN {G M : AbGrp} (c : SymCocycle2 G M) : ℕ → SymCocycle2 G M
  | 0 => symCocycle2Zero G M
  | k + 1 => symCocycle2Add G M c (cN c k)

theorem cN_f {G M : AbGrp} (c : SymCocycle2 G M) (k : ℕ) (x y : G.Carrier) :
    (cN c k).f x y = k • c.f x y := by
  induction k with
  | zero => rw [zero_nsmul]; rfl
  | succ k ih =>
    show c.f x y + (cN c k).f x y = _
    rw [ih, succ_nsmul']

theorem nsmul_mk {G M : AbGrp} (c : SymCocycle2 G M) (k : ℕ) :
    (cohomExt1AbGrp G M).nsmul k (cohomExt1Mk c) = cohomExt1Mk (cN c k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (cohomExt1AbGrp G M).add (cohomExt1Mk c) ((cohomExt1AbGrp G M).nsmul k (cohomExt1Mk c)) = _
    rw [ih]; rfl

def pullC {G1 G2 M : AbGrp} (φ : AbHom G1 G2) (c : SymCocycle2 G2 M) : SymCocycle2 G1 M where
  f x y := c.f (φ.toFun x) (φ.toFun y)
  sym x y := c.sym _ _
  norm_zero x := by
    show c.f (φ.toFun 0) (φ.toFun x) = 0
    rw [hom_zero, cnorm]
  cocycle x y z := by
    show c.f (φ.toFun y) (φ.toFun z) + c.f (φ.toFun x) (φ.toFun (y + z)) =
      c.f (φ.toFun (x + y)) (φ.toFun z) + c.f (φ.toFun x) (φ.toFun y)
    rw [hom_add, hom_add, coc]

theorem pull_mk {G1 G2 M : AbGrp} (φ : AbHom G1 G2) (c : SymCocycle2 G2 M) :
    (cohomExt1Pullback φ M).toFun (cohomExt1Mk c) = cohomExt1Mk (pullC φ c) := rfl

def pushC {G M1 M2 : AbGrp} (ψ : AbHom M1 M2) (c : SymCocycle2 G M1) : SymCocycle2 G M2 where
  f x y := ψ.toFun (c.f x y)
  sym x y := by rw [c.sym]
  norm_zero x := by
    show ψ.toFun (c.f 0 x) = 0
    rw [cnorm, hom_zero]
  cocycle x y z := by
    show ψ.toFun (c.f y z) + ψ.toFun (c.f x (y + z)) =
      ψ.toFun (c.f (x + y) z) + ψ.toFun (c.f x y)
    rw [← hom_add, ← hom_add, coc]

theorem push_mk {G M1 M2 : AbGrp} (ψ : AbHom M1 M2) (c : SymCocycle2 G M1) :
    (cohomExt1Pushforward G ψ).toFun (cohomExt1Mk c) = cohomExt1Mk (pushC ψ c) := rfl

theorem S_zero_pt {G M : AbGrp} (c : SymCocycle2 G M) (n : ℕ) : S c n 0 = 0 := by
  simp [S, smul_zero, cnorm]

theorem nsmul_key {G M : AbGrp} (c : SymCocycle2 G M) (n : ℕ) (x y : G.Carrier) :
    c.f (n • x) (n • y) - n • c.f x y = (-S c n x) + (-S c n y) - (-S c n (x + y)) := by
  have e := congrArg Ex.m (nsmul_add (σ c x) (σ c y) n)
  rw [σσ, nsmul_add, ← ι_nsmul, nsmul_σ, nsmul_σ, nsmul_σ, ι_add_mk, ex_add_m] at e
  dsimp only at e
  linear_combination (norm := abel) -e

theorem pull_nsmul {G M : AbGrp} (φ : AbHom G G) (n : ℕ) (hφ : ∀ x, φ.toFun x = G.nsmul n x)
    (q : CohomExt1 G M) :
    (cohomExt1Pullback φ M).toFun q = (cohomExt1AbGrp G M).nsmul n q := by
  induction q using Quot.ind with
  | mk c =>
  show (cohomExt1Pullback φ M).toFun (cohomExt1Mk c) = (cohomExt1AbGrp G M).nsmul n (cohomExt1Mk c)
  rw [pull_mk, nsmul_mk]
  apply (mk_eq_iff' _ _).mpr
  refine ⟨fun x => -S c n x, by simp [S_zero_pt], fun x y => ?_⟩
  show c.f (φ.toFun x) (φ.toFun y) - (cN c n).f x y = _
  rw [hφ, hφ, cN_f]
  exact nsmul_key c n x y

def compH {A B C : AbGrp} (f : AbHom A B) (g : AbHom B C) : AbHom A C where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]

theorem pull_comp {A B C M : AbGrp} (f : AbHom A B) (g : AbHom B C) (q : CohomExt1 C M) :
    (cohomExt1Pullback f M).toFun ((cohomExt1Pullback g M).toFun q) =
      (cohomExt1Pullback (compH f g) M).toFun q := by
  induction q using Quot.ind with
  | mk c => rfl

theorem dm_ext {p : ℕ} {G : PDivisibleGroup p} (a b : DieudonneMod p G)
    (h : ∀ n, a.level n = b.level n) : a = b := by
  cases a; cases b
  congr
  funext n
  exact h n

theorem dm_nsmul_level {p : ℕ} {G : PDivisibleGroup p} (k : ℕ) (ξ : DieudonneMod p G) (n : ℕ) :
    ((dieudonneAbGrp p G).nsmul k ξ).level n =
      (cohomExt1AbGrp G.G (zmodAbGrp (p ^ n) (Nat.pow_pos G.p_pos))).nsmul k (ξ.level n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (cohomExt1AbGrp G.G _).add (ξ.level n) (((dieudonneAbGrp p G).nsmul k ξ).level n) = _
    rw [ih]; rfl

theorem part2 (p : ℕ) (G : PDivisibleGroup p) (ξ : DieudonneMod p G) :
    (dieudonneFrob p G).toFun ((dieudonneVersch p G).toFun ξ) = (dieudonneAbGrp p G).nsmul p ξ ∧
    (dieudonneVersch p G).toFun ((dieudonneFrob p G).toFun ξ) = (dieudonneAbGrp p G).nsmul p ξ := by
  constructor
  · apply dm_ext; intro n
    rw [dm_nsmul_level]
    show (cohomExt1Pullback G.Frob _).toFun ((cohomExt1Pullback G.Versch _).toFun (ξ.level n)) = _
    rw [pull_comp]
    exact pull_nsmul _ _ (fun x => G.versch_frob x) _
  · apply dm_ext; intro n
    rw [dm_nsmul_level]
    show (cohomExt1Pullback G.Versch _).toFun ((cohomExt1Pullback G.Frob _).toFun (ξ.level n)) = _
    rw [pull_comp]
    exact pull_nsmul _ _ (fun x => G.frob_versch x) _


def dpr {B M : AbGrp} (d : SymCocycle2 B M) (H : B.Carrier → M.Carrier) (x y : B.Carrier) : M.Carrier :=
  d.f x y - (H x + H y - H (x + y))

theorem dpr_coc {B M : AbGrp} (d : SymCocycle2 B M) (H : B.Carrier → M.Carrier) (x y z : B.Carrier) :
    dpr d H y z + dpr d H x (y + z) = dpr d H (x + y) z + dpr d H x y := by
  unfold dpr
  have e := coc d x y z
  rw [← add_assoc x y z] 
  linear_combination (norm := abel) e

theorem dpr_sym {B M : AbGrp} (d : SymCocycle2 B M) (H : B.Carrier → M.Carrier) (x y : B.Carrier) :
    dpr d H x y = dpr d H y x := by
  unfold dpr; rw [d.sym, add_comm x y]; abel

theorem dpr_zero {B M : AbGrp} (d : SymCocycle2 B M) (H : B.Carrier → M.Carrier) (H0 : H 0 = 0)
    (y : B.Carrier) : dpr d H 0 y = 0 := by
  unfold dpr; rw [cnorm, H0, zero_add]; abel

theorem fib {A B C : AbGrp} {f : AbHom A B} {g : AbHom B C} (hex : IsShortExact f g)
    (b b' : B.Carrier) (h : g.toFun b = g.toFun b') : ∃ a, b = b' + f.toFun a := by
  have h1 : g.toFun (b - b') = C.zero := by rw [hom_sub, h, sub_self]; rfl
  obtain ⟨a, ha⟩ := (hex.2.2 _).mp h1
  exact ⟨a, by rw [ha]; abel⟩

theorem gf0 {A B C : AbGrp} {f : AbHom A B} {g : AbHom B C} (hex : IsShortExact f g) (a : A.Carrier) :
    g.toFun (f.toFun a) = 0 := (hex.2.2 _).mpr ⟨a, rfl⟩

theorem part3inj (p : ℕ) (A B C : PDivisibleGroup p) (f : AbHom A.G B.G) (g : AbHom B.G C.G)
    (hex : IsShortExact f g) (s : C.G.Carrier → B.G.Carrier) (hs : ∀ c, g.toFun (s c) = c)
    (M : AbGrp) (n : ℕ) (hM : ∀ m : M.Carrier, M.nsmul (p ^ n) m = M.zero)
    (q : (cohomExt1AbGrp C.G M).Carrier) (hq : (cohomExt1Pullback g M).toFun q = 0) : q = 0 := by
  induction q using Quot.ind with
  | mk d =>
  have hq' : cohomExt1Mk (pullC g d) = cohomExt1Mk (symCocycle2Zero B.G M) := hq
  obtain ⟨h, h0, hh⟩ := (mk_eq_iff' _ _).mp hq'
  have hfa : ∀ b a, h (b + f.toFun a) = h b + h (f.toFun a) := by
    intro b a
    have e := hh b (f.toFun a)
    have e2 : (pullC g d).f b (f.toFun a) = 0 := by
      show d.f (g.toFun b) (g.toFun (f.toFun a)) = 0
      rw [gf0 hex, cnorm']
    have e3 : (symCocycle2Zero B.G M).f b (f.toFun a) = 0 := rfl
    rw [e2, e3, sub_zero] at e
    linear_combination (norm := abel) e
  let φ : AbHom A.G M := ⟨fun a => h (f.toFun a), fun x y => by
    show h (f.toFun (x + y)) = h (f.toFun x) + h (f.toFun y)
    rw [hom_add, hfa]⟩
  have hv : ∀ a, h (f.toFun a) = 0 := fun a => hom_vanish p A M n hM φ a
  have hconst : ∀ b a, h (b + f.toFun a) = h b := by
    intro b a; rw [hfa, hv, add_zero]
  show cohomExt1Mk d = cohomExt1Mk (symCocycle2Zero C.G M)
  apply (mk_eq_iff' _ _).mpr
  refine ⟨fun c => h (s c), ?_, fun x y => ?_⟩
  · obtain ⟨a, ha⟩ := fib hex (s 0) 0 (by rw [hs, hom_zero])
    show h (s 0) = 0
    rw [ha, zero_add, hv]
  · have e := hh (s x) (s y)
    have e2 : (pullC g d).f (s x) (s y) = d.f x y := by
      show d.f (g.toFun (s x)) (g.toFun (s y)) = _
      rw [hs, hs]
    rw [e2] at e
    obtain ⟨a, ha⟩ := fib hex (s x + s y) (s (x + y)) (by rw [hom_add, hs, hs, hs])
    rw [ha, hconst] at e
    exact e

theorem part3ex (p : ℕ) (A B C : PDivisibleGroup p) (f : AbHom A.G B.G) (g : AbHom B.G C.G)
    (hex : IsShortExact f g) (s : C.G.Carrier → B.G.Carrier) (hs : ∀ c, g.toFun (s c) = c)
    (M : AbGrp) (y : CohomExt1 B.G M) :
    (cohomExt1Pullback f M).toFun y = cohomExt1Zero A.G M ↔
      ∃ x : CohomExt1 C.G M, (cohomExt1Pullback g M).toFun x = y := by
  classical
  constructor
  · induction y using Quot.ind with
    | mk d =>
    intro hy
    have hy' : cohomExt1Mk (pullC f d) = cohomExt1Mk (symCocycle2Zero A.G M) := hy
    obtain ⟨h, h0, hh⟩ := (mk_eq_iff' _ _).mp hy'
    have hh' : ∀ a a', d.f (f.toFun a) (f.toFun a') = h a + h a' - h (a + a') := by
      intro a a'
      have e := hh a a'
      have e3 : (symCocycle2Zero A.G M).f a a' = 0 := rfl
      rw [e3, sub_zero] at e
      exact e
    let s' : C.G.Carrier → B.G.Carrier := fun c => if c = 0 then 0 else s c
    have hs' : ∀ c, g.toFun (s' c) = c := by
      intro c
      by_cases hc : c = 0
      · simp only [s', hc, if_true]; exact hom_zero g
      · simp only [s', hc, if_false]; exact hs c
    have hs0 : s' 0 = 0 := by simp [s']
    have hαe : ∀ b, ∃ a, f.toFun a = b - s' (g.toFun b) := by
      intro b
      obtain ⟨a, ha⟩ := fib hex b (s' (g.toFun b)) (by rw [hs'])
      exact ⟨a, by rw [eq_sub_iff_add_eq, add_comm]; exact ha.symm⟩
    choose α hα using hαe
    have finj : ∀ a a', f.toFun a = f.toFun a' → a = a' := hex.1
    have α0 : α 0 = 0 := finj _ _ (by rw [hα, hom_zero, hom_zero, hs0, sub_zero])
    have αfa : ∀ a, α (f.toFun a) = a := fun a => finj _ _ (by rw [hα, gf0 hex, hs0, sub_zero])
    have αadd : ∀ a b, α (f.toFun a + b) = a + α b := fun a b => finj _ _ (by
      rw [hα, hom_add, hom_add, gf0 hex, zero_add, hα]; abel)
    let H : B.G.Carrier → M.Carrier := fun b => h (α b) - d.f (s' (g.toFun b)) (f.toFun (α b))
    have H0 : H 0 = 0 := by
      simp only [H]; rw [α0, hom_zero, hs0, h0, cnorm, sub_zero]
    have Hfa : ∀ a b, dpr d H (f.toFun a) b = 0 := by
      intro a b
      unfold dpr
      have e1 : H (f.toFun a) = h a := by
        simp only [H]; rw [αfa, gf0 hex, hs0, cnorm, sub_zero]
      have e2 : H (f.toFun a + b) = h (a + α b) - d.f (s' (g.toFun b)) (f.toFun a + f.toFun (α b)) := by
        simp only [H]; rw [αadd, hom_add, gf0 hex, zero_add, hom_add]
      have e3 : H b = h (α b) - d.f (s' (g.toFun b)) (f.toFun (α b)) := rfl
      rw [e1, e2, e3]
      have hb0 : b = s' (g.toFun b) + f.toFun (α b) := by rw [hα]; abel
      have hb : d.f (f.toFun a) b = d.f (f.toFun a) (s' (g.toFun b) + f.toFun (α b)) :=
        congrArg _ hb0
      have k1 := hh' a (α b)
      have k2 := coc d (f.toFun a) (f.toFun (α b)) (s' (g.toFun b))
      have k3 : d.f (s' (g.toFun b)) (f.toFun (α b)) = d.f (f.toFun (α b)) (s' (g.toFun b)) :=
        d.sym _ _
      have k4 : d.f (s' (g.toFun b)) (f.toFun a + f.toFun (α b)) =
          d.f (f.toFun a + f.toFun (α b)) (s' (g.toFun b)) := d.sym _ _
      rw [add_comm (f.toFun (α b)) (s' (g.toFun b))] at k2
      linear_combination (norm := abel) hb + k2 + k1 + k3 - k4
    have inv1 : ∀ a b b', dpr d H (f.toFun a + b) b' = dpr d H b b' := by
      intro a b b'
      have e := dpr_coc d H (f.toFun a) b b'
      rw [Hfa, Hfa] at e
      linear_combination (norm := abel) -e
    have inv : ∀ b1 b1' b2 b2', g.toFun b1 = g.toFun b1' → g.toFun b2 = g.toFun b2' →
        dpr d H b1 b2 = dpr d H b1' b2' := by
      intro b1 b1' b2 b2' e1 e2
      obtain ⟨a1, rfl⟩ := fib hex b1 b1' e1
      obtain ⟨a2, rfl⟩ := fib hex b2 b2' e2
      rw [add_comm, inv1, dpr_sym, add_comm, inv1, dpr_sym]
    let c : SymCocycle2 C.G M :=
      { f := fun x y => dpr d H (s' x) (s' y)
        sym := fun x y => dpr_sym d H _ _
        norm_zero := fun x => by
          show dpr d H (s' 0) (s' x) = 0
          rw [hs0, dpr_zero d H H0]
        cocycle := fun x y z => by
          show dpr d H (s' y) (s' z) + dpr d H (s' x) (s' (y + z)) =
            dpr d H (s' (x + y)) (s' z) + dpr d H (s' x) (s' y)
          rw [inv (s' x) (s' x) (s' (y + z)) (s' y + s' z) rfl (by rw [hom_add, hs', hs', hs']),
            inv (s' (x + y)) (s' x + s' y) (s' z) (s' z) (by rw [hom_add, hs', hs', hs']) rfl]
          exact dpr_coc d H _ _ _ }
    refine ⟨cohomExt1Mk c, ?_⟩
    rw [pull_mk]
    apply (mk_eq_iff' _ _).mpr
    refine ⟨fun b => -H b, by simp [H0], fun x y => ?_⟩
    show dpr d H (s' (g.toFun x)) (s' (g.toFun y)) - d.f x y = _
    rw [inv (s' (g.toFun x)) x (s' (g.toFun y)) y (hs' _) (hs' _)]
    unfold dpr
    dsimp only
    abel
  · rintro ⟨x, rfl⟩
    induction x using Quot.ind with
    | mk c =>
    show cohomExt1Mk (pullC f (pullC g c)) = cohomExt1Mk (symCocycle2Zero A.G M)
    congr 1
    apply coc_ext
    funext a a'
    show c.f (g.toFun (f.toFun a)) (g.toFun (f.toFun a')) = 0
    rw [gf0 hex, cnorm]


theorem fract_add_fract (a b : ℚ) : Int.fract (Int.fract a + b) = Int.fract (a + b) := by
  rw [Int.fract_eq_fract]
  exact ⟨-⌊a⌋, by rw [Int.fract]; push_cast; ring⟩

theorem fract_nat_mul_fract (k : ℕ) (a : ℚ) : Int.fract (k * Int.fract a) = Int.fract (k * a) := by
  rw [Int.fract_eq_fract]
  exact ⟨-(k * ⌊a⌋), by rw [Int.fract]; push_cast; ring⟩

def rr (p : ℕ) (u : ℕ × ℕ) : ℚ := Int.fract ((u.1 : ℚ) / (p : ℚ) ^ u.2)

theorem rr_wd (p : ℕ) (hp : 0 < p) (u v : ℕ × ℕ) (h : qpRel p u v) : rr p u = rr p v := by
  have h' : Nat.ModEq (p ^ (u.2 + v.2)) (u.1 * p ^ v.2) (v.1 * p ^ u.2) := h
  rw [Nat.modEq_iff_dvd] at h'
  obtain ⟨k, hk⟩ := h'
  have hk' : ((v.1 : ℚ) * (p : ℚ) ^ u.2 - (u.1 : ℚ) * (p : ℚ) ^ v.2) = (p : ℚ) ^ (u.2 + v.2) * k := by
    exact_mod_cast hk
  unfold rr
  rw [Int.fract_eq_fract]
  refine ⟨-k, ?_⟩
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [pow_add] at hk'
  field_simp
  push_cast
  linear_combination -hk'

def r (p : ℕ) (hp : 0 < p) : QpModZp p → ℚ := Quot.lift (rr p) (rr_wd p hp)

theorem r_mk (p : ℕ) (hp : 0 < p) (u : ℕ × ℕ) :
    r p hp (Quot.mk _ u) = Int.fract ((u.1 : ℚ) / (p : ℚ) ^ u.2) := rfl

theorem r_bounds (p : ℕ) (hp : 0 < p) (x : QpModZp p) : 0 ≤ r p hp x ∧ r p hp x < 1 := by
  induction x using Quot.ind with
  | mk u => exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem r_add (p : ℕ) (hp : 0 < p) (x y : (qpModZpAbGrp p hp).Carrier) :
    r p hp (x + y) = Int.fract (r p hp x + r p hp y) := by
  induction x using Quot.ind with
  | mk u =>
  induction y using Quot.ind with
  | mk v =>
  show r p hp (Quot.mk _ (u.1 * p ^ v.2 + v.1 * p ^ u.2, u.2 + v.2)) = _
  rw [r_mk, r_mk, r_mk, fract_add_fract, add_comm ((u.1 : ℚ) / (p : ℚ) ^ u.2), fract_add_fract]
  congr 1
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  rw [pow_add]
  field_simp
  ring

theorem r_zero (p : ℕ) (hp : 0 < p) : r p hp (0 : (qpModZpAbGrp p hp).Carrier) = 0 := by
  show r p hp (Quot.mk _ (0, 0)) = 0
  rw [r_mk]; simp

theorem r_inj (p : ℕ) (hp : 0 < p) (x y : (qpModZpAbGrp p hp).Carrier) (h : r p hp x = r p hp y) :
    x = y := by
  induction x using Quot.ind with
  | mk u =>
  induction y using Quot.ind with
  | mk v =>
  rw [r_mk, r_mk, Int.fract_eq_fract] at h
  obtain ⟨z, hz⟩ := h
  apply Quot.sound
  show Nat.ModEq (p ^ (u.2 + v.2)) (u.1 * p ^ v.2) (v.1 * p ^ u.2)
  rw [Nat.modEq_iff_dvd]
  refine ⟨-z, ?_⟩
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq : ((v.1 : ℚ) * (p : ℚ) ^ u.2 - (u.1 : ℚ) * (p : ℚ) ^ v.2) = (p : ℚ) ^ (u.2 + v.2) * ((-z : ℤ) : ℚ) := by
    field_simp at hz
    rw [pow_add]
    push_cast
    linear_combination -hz
  exact_mod_cast hq

theorem r_nsmul (p : ℕ) (hp : 0 < p) (k : ℕ) (x : (qpModZpAbGrp p hp).Carrier) :
    r p hp (k • x) = Int.fract (k * r p hp x) := by
  induction k with
  | zero => rw [zero_nsmul, r_zero]; simp
  | succ k ih =>
    rw [succ_nsmul, r_add, ih, fract_add_fract]
    have := (r_bounds p hp x)
    rw [Int.fract_eq_fract]
    refine ⟨-⌊r p hp x⌋, ?_⟩
    rw [Int.floor_eq_zero_iff.mpr ⟨this.1, this.2⟩]
    push_cast; ring

def xg (p : ℕ) (hp : 0 < p) (n : ℕ) : (qpModZpAbGrp p hp).Carrier := Quot.mk _ (1, n)

theorem r_xg (p : ℕ) (hp : 0 < p) (n : ℕ) : r p hp (xg p hp n) = Int.fract (1 / (p : ℚ) ^ n) := by
  show r p hp (Quot.mk _ (1, n)) = _
  rw [r_mk]; simp

theorem r_kx (p : ℕ) (hp : 0 < p) (n k : ℕ) :
    r p hp (k • xg p hp n) = Int.fract ((k : ℚ) / (p : ℚ) ^ n) := by
  rw [r_nsmul, r_xg, fract_nat_mul_fract]; ring_nf

theorem Nx0 (p : ℕ) (hp : 0 < p) (n : ℕ) : (p ^ n) • xg p hp n = 0 := by
  apply r_inj
  rw [r_kx, r_zero]
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  rw [div_self (pow_ne_zero _ hp')]
  simp

theorem xstep (p : ℕ) (hp : 0 < p) (n : ℕ) : p • xg p hp (n + 1) = xg p hp n := by
  apply r_inj
  rw [r_kx, r_xg]
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  congr 1
  field_simp
  ring

theorem tors (p : ℕ) (hp : 0 < p) (n : ℕ) (t : (qpModZpAbGrp p hp).Carrier) (ht : (p ^ n) • t = 0) :
    ∃ j : ℕ, t = j • xg p hp n := by
  have h1 := congrArg (r p hp) ht
  rw [r_nsmul, r_zero] at h1
  obtain ⟨m, hm⟩ := (Int.fract_eq_fract (a := ((p ^ n : ℕ) : ℚ) * r p hp t) (b := 0)).mp
    (by rw [h1]; simp)
  have hb := r_bounds p hp t
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hpos : (0 : ℚ) < (p : ℚ) ^ n := by positivity
  have hm0 : 0 ≤ m := by
    have : (0 : ℚ) ≤ m := by
      rw [← hm]; simp only [sub_zero]; exact mul_nonneg (by positivity) hb.1
    exact_mod_cast this
  refine ⟨m.toNat, ?_⟩
  apply r_inj
  rw [r_kx]
  have hmq : ((m.toNat : ℕ) : ℚ) = (m : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hm0
  rw [hmq, ← hm]
  push_cast
  simp only [sub_zero]
  rw [mul_div_cancel_left₀ _ (ne_of_gt hpos)]
  exact (Int.fract_eq_self.mpr ⟨hb.1, hb.2⟩).symm


theorem pdiv_iter (G : AbGrp) (p : ℕ) (hd : ∀ x : G.Carrier, ∃ y, G.nsmul p y = x) (k : ℕ)
    (x : G.Carrier) : ∃ y : G.Carrier, (p ^ k) • y = x := by
  induction k generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih x
    obtain ⟨y', hy'⟩ := hd y
    refine ⟨y', ?_⟩
    rw [pow_succ, mul_nsmul']
    rw [nsmulE] at hy'
    rw [hy', hy]

theorem z_val_nsmul (N : ℕ) (hN : 0 < N) (k : ℕ) (m : (zmodAbGrp N hN).Carrier) :
    Fin.val (n := N) ((zmodAbGrp N hN).nsmul k m) = (k * Fin.val (n := N) m) % N := by
  induction k with
  | zero => show 0 = _; simp
  | succ k ih =>
    show (Fin.val (n := N) m + Fin.val (n := N) ((zmodAbGrp N hN).nsmul k m)) % N = _
    rw [ih, Nat.add_mod_mod, Nat.add_mul, one_mul, add_comm]

theorem z_tors (N : ℕ) (hN : 0 < N) (m : (zmodAbGrp N hN).Carrier) : N • m = 0 := by
  apply Fin.ext
  rw [← nsmulE, z_val_nsmul]
  show _ = 0
  exact Nat.mul_mod_right _ _

def ofN (N : ℕ) (hN : 0 < N) (k : ℕ) : (zmodAbGrp N hN).Carrier :=
  (⟨k % N, Nat.mod_lt _ hN⟩ : Fin N)

theorem ofN_add (N : ℕ) (hN : 0 < N) (a b : ℕ) : ofN N hN (a + b) = ofN N hN a + ofN N hN b := by
  apply Fin.ext
  show (a + b) % N = (a % N + b % N) % N
  exact Nat.add_mod _ _ _

theorem ofN_zero (N : ℕ) (hN : 0 < N) : ofN N hN 0 = 0 := by
  apply Fin.ext
  show 0 % N = 0
  simp

def ofNh (N : ℕ) (hN : 0 < N) : ℕ →+ (zmodAbGrp N hN).Carrier where
  toFun := ofN N hN
  map_zero' := ofN_zero N hN
  map_add' := ofN_add N hN

theorem val_smul_one (N : ℕ) (hN : 0 < N) (m : (zmodAbGrp N hN).Carrier) :
    (Fin.val (n := N) m) • ofN N hN 1 = m := by
  apply Fin.ext
  rw [← nsmulE, z_val_nsmul]
  show (Fin.val (n := N) m * (1 % N)) % N = _
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_one, Nat.mod_eq_of_lt (Fin.isLt (n := N) m)]

theorem ext_tors (G : AbGrp) (N : ℕ) (hN : 0 < N) (q : (cohomExt1AbGrp G (zmodAbGrp N hN)).Carrier) :
    N • q = 0 := by
  induction q using Quot.ind with
  | mk c =>
  show (cohomExt1AbGrp G _).nsmul N (cohomExt1Mk c) = cohomExt1Mk (symCocycle2Zero G _)
  rw [nsmul_mk]
  congr 1
  apply coc_ext
  funext x y
  rw [cN_f, z_tors]
  rfl

theorem mod_smul {E : Type} [AddCommGroup E] (N : ℕ) (e : E) (he : N • e = 0) (k : ℕ) :
    (k % N) • e = k • e := by
  conv_rhs => rw [← Nat.mod_add_div k N]
  rw [add_nsmul, mul_comm, mul_nsmul', he, smul_zero, add_zero]

theorem tele {G M : Type} [AddCommGroup G] [AddCommGroup M] (h : G → M) (x : G) (j : ℕ) :
    ∑ k ∈ Finset.range j, (h (k • x) + h x - h (k • x + x)) = j • h x + h 0 - h (j • x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, succ_nsmul, succ_nsmul]
    abel

abbrev Zn (p : ℕ) (hp : 0 < p) (n : ℕ) : AbGrp := zmodAbGrp (p ^ n) (Nat.pow_pos hp)

def carry (p : ℕ) (hp : 0 < p) (x y : (qpModZpAbGrp p hp).Carrier) : ℕ :=
  if r p hp x + r p hp y < 1 then 0 else 1

theorem carry_eq (p : ℕ) (hp : 0 < p) (x y : (qpModZpAbGrp p hp).Carrier) :
    (carry p hp x y : ℚ) = r p hp x + r p hp y - r p hp (x + y) := by
  rw [r_add]
  have hx := r_bounds p hp x
  have hy := r_bounds p hp y
  unfold carry
  by_cases h : r p hp x + r p hp y < 1
  · rw [if_pos h, Int.fract_eq_self.mpr ⟨by linarith, h⟩]; simp
  · rw [if_neg h]
    have : Int.fract (r p hp x + r p hp y) = r p hp x + r p hp y - 1 :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨1, by ring⟩⟩
    rw [this]; simp

def eC (p : ℕ) (hp : 0 < p) (n : ℕ) : SymCocycle2 (qpModZpAbGrp p hp) (Zn p hp n) where
  f x y := ofN _ _ (carry p hp x y)
  sym x y := by unfold carry; rw [add_comm (r p hp x)]
  norm_zero x := by
    show ofN _ _ (carry p hp 0 x) = 0
    have : carry p hp 0 x = 0 := by
      unfold carry; rw [r_zero, zero_add, if_pos (r_bounds p hp x).2]
    rw [this, ofN_zero]
  cocycle x y z := by
    show ofN _ _ (carry p hp y z) + ofN _ _ (carry p hp x (y + z)) =
      ofN _ _ (carry p hp (x + y) z) + ofN _ _ (carry p hp x y)
    rw [← ofN_add, ← ofN_add]
    congr 1
    have : (carry p hp y z : ℚ) + carry p hp x (y + z) = carry p hp (x + y) z + carry p hp x y := by
      rw [carry_eq, carry_eq, carry_eq, carry_eq, add_assoc x y z]; ring
    exact_mod_cast this

def φ0 (p : ℕ) (hp : 0 < p) (n : ℕ) (c : SymCocycle2 (qpModZpAbGrp p hp) (Zn p hp n)) :
    (Zn p hp n).Carrier := S c (p ^ n) (xg p hp n)

theorem φ0_wd (p : ℕ) (hp : 0 < p) (n : ℕ) (c1 c2 : SymCocycle2 (qpModZpAbGrp p hp) (Zn p hp n))
    (h : CohomExt1Rel _ _ c1 c2) : φ0 p hp n c1 = φ0 p hp n c2 := by
  obtain ⟨h, h0, hh⟩ := (rel_iff _ _).mp h
  rw [← sub_eq_zero]
  unfold φ0 S
  rw [← Finset.sum_sub_distrib]
  simp only [hh]
  rw [tele, h0, Nx0, h0, z_tors]
  simp

def φH (p : ℕ) (hp : 0 < p) (n : ℕ) : AbHom (cohomExt1AbGrp (qpModZpAbGrp p hp) (Zn p hp n)) (Zn p hp n) where
  toFun := Quot.lift (φ0 p hp n) (fun c1 c2 h => φ0_wd p hp n c1 c2 h)
  map_add a b := by
    induction a using Quot.ind with
    | mk c1 =>
    induction b using Quot.ind with
    | mk c2 =>
    show φ0 p hp n (symCocycle2Add _ _ c1 c2) = φ0 p hp n c1 + φ0 p hp n c2
    unfold φ0 S
    rw [← Finset.sum_add_distrib]
    rfl

theorem φH_mk (p : ℕ) (hp : 0 < p) (n : ℕ) (c : SymCocycle2 (qpModZpAbGrp p hp) (Zn p hp n)) :
    (φH p hp n).toFun (cohomExt1Mk c) = S c (p ^ n) (xg p hp n) := rfl

theorem φ_e (p : ℕ) (hp2 : 2 ≤ p) (hp : 0 < p) (n : ℕ) :
    (φH p hp n).toFun (cohomExt1Mk (eC p hp n)) = ofN _ _ 1 := by
  rw [φH_mk]
  have hS : S (eC p hp n) (p ^ n) (xg p hp n) =
      ofN _ _ (∑ k ∈ Finset.range (p ^ n), carry p hp (k • xg p hp n) (xg p hp n)) := by
    unfold S
    exact (map_sum (ofNh (p ^ n) (Nat.pow_pos hp))
      (fun k => carry p hp (k • xg p hp n) (xg p hp n)) (Finset.range (p ^ n))).symm
  rw [hS]
  have hT : ((∑ k ∈ Finset.range (p ^ n), carry p hp (k • xg p hp n) (xg p hp n) : ℕ) : ℚ) =
      (p ^ n : ℕ) * Int.fract (1 / (p : ℚ) ^ n) := by
    push_cast
    simp only [carry_eq]
    rw [tele (G := (qpModZpAbGrp p hp).Carrier) (r p hp), r_zero, Nx0, r_zero, r_xg]
    simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    apply Fin.ext
    show _ % p ^ 0 = 1 % p ^ 0
    simp only [pow_zero, Nat.mod_one]
  · have hN : 2 ≤ p ^ n := le_trans hp2 (Nat.le_self_pow (by omega) p)
    have hNq : (2 : ℚ) ≤ (p : ℚ) ^ n := by exact_mod_cast hN
    have hf : Int.fract (1 / (p : ℚ) ^ n) = 1 / (p : ℚ) ^ n :=
      Int.fract_eq_self.mpr ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
    rw [hf] at hT
    have hT1 : (∑ k ∈ Finset.range (p ^ n), carry p hp (k • xg p hp n) (xg p hp n)) = 1 := by
      have : ((∑ k ∈ Finset.range (p ^ n), carry p hp (k • xg p hp n) (xg p hp n) : ℕ) : ℚ) = 1 := by
        rw [hT]; push_cast; field_simp
      exact_mod_cast this
    rw [hT1]

theorem hsplit {G M : AbGrp} (c : SymCocycle2 G M) (a b : G.Carrier) :
    σ c (a + b) = σ c a + σ c b - ι c (c.f a b) := by rw [σσ]; abel

theorem ι_zero {G M : AbGrp} (c : SymCocycle2 G M) : ι c 0 = 0 := rfl

theorem phi_inj (p : ℕ) (hp : 0 < p) (n : ℕ) (c : SymCocycle2 (qpModZpAbGrp p hp) (Zn p hp n))
    (hc : S c (p ^ n) (xg p hp n) = 0) :
    cohomExt1Mk c = cohomExt1Mk (symCocycle2Zero _ _) := by
  have hσt : ∀ t, (p ^ n) • t = 0 → (p ^ n) • σ c t = 0 := by
    intro t ht
    obtain ⟨j, rfl⟩ := tors p hp n t ht
    have e2 : σ c (j • xg p hp n) = j • σ c (xg p hp n) - ι c (S c j (xg p hp n)) := by
      rw [nsmul_σ, ← ισ]; abel
    rw [e2, nsmul_sub, ← ι_nsmul, z_tors, ι_zero, sub_zero, ← mul_nsmul', mul_comm, mul_nsmul',
      nsmul_σ, hc, Nx0]
    show j • (0 : Ex c) = 0
    exact smul_zero _
  have hwd : ∀ z z', (p ^ n) • z = (p ^ n) • z' → (p ^ n) • σ c z = (p ^ n) • σ c z' := by
    intro z z' h
    have ht : (p ^ n) • (z' - z) = 0 := by rw [nsmul_sub, h, sub_self]
    have e : z' = z + (z' - z) := by abel
    rw [e, hsplit, nsmul_sub, nsmul_add, hσt _ ht, ← ι_nsmul, z_tors, ι_zero]
    abel
  choose zr hzr using pdiv_iter (qpModZpAbGrp p hp) p (qpModZpPDiv p hp).divisible n
  have hT : ∀ y, (p ^ n) • σ c (zr y) = ⟨S c (p ^ n) (zr y), y⟩ := by
    intro y; rw [nsmul_σ, hzr]
  apply (mk_eq_iff' _ _).mpr
  refine ⟨fun y => -S c (p ^ n) (zr y), ?_, fun x y => ?_⟩
  · have e := hwd (zr 0) 0 (by rw [hzr, smul_zero])
    rw [nsmul_σ, nsmul_σ] at e
    have e2 := congrArg Ex.m e
    dsimp only at e2 ⊢
    rw [e2, S_zero_pt, neg_zero]
  · have e := hwd (zr x + zr y) (zr (x + y)) (by rw [nsmul_add, hzr, hzr, hzr])
    rw [hsplit, nsmul_sub, nsmul_add, ← ι_nsmul, z_tors, ι_zero, sub_zero, hT, hT, hT] at e
    have e2 := congrArg Ex.m e
    rw [ex_add_m] at e2
    dsimp only at e2 ⊢
    show c.f x y - 0 = _
    linear_combination (norm := abel) e2

theorem φH_zero (p : ℕ) (hp : 0 < p) (n : ℕ) (q : (cohomExt1AbGrp (qpModZpAbGrp p hp) (Zn p hp n)).Carrier)
    (h : (φH p hp n).toFun q = 0) : q = 0 := by
  induction q using Quot.ind with
  | mk c => exact phi_inj p hp n c h

theorem φH_inj (p : ℕ) (hp : 0 < p) (n : ℕ) (a b : (cohomExt1AbGrp (qpModZpAbGrp p hp) (Zn p hp n)).Carrier)
    (h : (φH p hp n).toFun a = (φH p hp n).toFun b) : a = b := by
  rw [← sub_eq_zero]
  apply φH_zero
  rw [hom_sub, h, sub_self]

def eQ (p : ℕ) (hp : 0 < p) (n : ℕ) : (cohomExt1AbGrp (qpModZpAbGrp p hp) (Zn p hp n)).Carrier :=
  cohomExt1Mk (eC p hp n)

def ψH (p : ℕ) (hp : 0 < p) (n : ℕ) : AbHom (Zn p hp n) (cohomExt1AbGrp (qpModZpAbGrp p hp) (Zn p hp n)) where
  toFun m := (Fin.val (n := p ^ n) m) • eQ p hp n
  map_add a b := by
    show ((Fin.val (n := p ^ n) a + Fin.val (n := p ^ n) b) % p ^ n) • _ = _
    rw [mod_smul _ _ (ext_tors _ _ _ _), add_nsmul]
    rfl

theorem φψ (p : ℕ) (hp2 : 2 ≤ p) (hp : 0 < p) (n : ℕ) (m : (Zn p hp n).Carrier) :
    (φH p hp n).toFun ((ψH p hp n).toFun m) = m := by
  show (φH p hp n).toFun ((Fin.val (n := p ^ n) m) • eQ p hp n) = m
  rw [hom_nsmul, eQ, φ_e p hp2]
  exact val_smul_one _ _ m

theorem ψφ (p : ℕ) (hp2 : 2 ≤ p) (hp : 0 < p) (n : ℕ)
    (q : (cohomExt1AbGrp (qpModZpAbGrp p hp) (Zn p hp n)).Carrier) :
    (ψH p hp n).toFun ((φH p hp n).toFun q) = q := by
  apply φH_inj
  rw [φψ p hp2]

theorem S_push {G M1 M2 : AbGrp} (π : AbHom M1 M2) (c : SymCocycle2 G M1) (N : ℕ) (x : G.Carrier) :
    S (pushC π c) N x = π.toFun (S c N x) := by
  unfold S
  rw [← homOf_apply, map_sum]
  rfl

theorem φ_compat (p : ℕ) (hp : 0 < p) (n : ℕ)
    (q : (cohomExt1AbGrp (qpModZpAbGrp p hp) (Zn p hp (n + 1))).Carrier) :
    (φH p hp n).toFun ((cohomExt1Pushforward _ (zmodStepProj p hp n)).toFun q) =
      (zmodStepProj p hp n).toFun ((φH p hp (n + 1)).toFun q) := by
  induction q using Quot.ind with
  | mk c =>
  show S (pushC (zmodStepProj p hp n) c) (p ^ n) (xg p hp n) =
    (zmodStepProj p hp n).toFun (S c (p ^ (n + 1)) (xg p hp (n + 1)))
  have hm : S c (p ^ (n + 1)) (xg p hp (n + 1)) =
      (p ^ n) • S c p (xg p hp (n + 1)) + S c (p ^ n) (p • xg p hp (n + 1)) :=
    S_mul c (p ^ n) p _
  rw [S_push, hm, xstep, hom_add, hom_nsmul, z_tors, zero_add]


theorem pz_ext {p : ℕ} {hp : 0 < p} (a b : PadicInt p hp) (h : ∀ n, a.seq n = b.seq n) : a = b := by
  cases a; cases b
  congr
  funext n
  exact h n

theorem limIso (p : ℕ) (G : PDivisibleGroup p)
    (φ : ∀ n, AbHom (cohomExt1AbGrp G.G (zmodAbGrp (p ^ n) (Nat.pow_pos G.p_pos)))
      (zmodAbGrp (p ^ n) (Nat.pow_pos G.p_pos)))
    (ψ : ∀ n, AbHom (zmodAbGrp (p ^ n) (Nat.pow_pos G.p_pos))
      (cohomExt1AbGrp G.G (zmodAbGrp (p ^ n) (Nat.pow_pos G.p_pos))))
    (h1 : ∀ n x, (ψ n).toFun ((φ n).toFun x) = x) (h2 : ∀ n y, (φ n).toFun ((ψ n).toFun y) = y)
    (hc : ∀ n q, (φ n).toFun ((cohomExt1Pushforward G.G (zmodStepProj p G.p_pos n)).toFun q) =
      (zmodStepProj p G.p_pos n).toFun ((φ (n + 1)).toFun q)) :
    ∃ (Φ : AbHom (dieudonneAbGrp p G) (padicIntAbGrp p G.p_pos))
      (Ψ : AbHom (padicIntAbGrp p G.p_pos) (dieudonneAbGrp p G)),
      (∀ x, Ψ.toFun (Φ.toFun x) = x) ∧ (∀ y, Φ.toFun (Ψ.toFun y) = y) := by
  let Φ : AbHom (dieudonneAbGrp p G) (padicIntAbGrp p G.p_pos) :=
    { toFun := fun (ξ : DieudonneMod p G) => ⟨fun n => (φ n).toFun (ξ.level n), fun n =>
        (hc n _).symm.trans (congrArg (φ n).toFun (ξ.compat n))⟩
      map_add := fun x y => pz_ext _ _ (fun n => (φ n).map_add _ _) }
  let Ψ : AbHom (padicIntAbGrp p G.p_pos) (dieudonneAbGrp p G) :=
    { toFun := fun (z : PadicInt p G.p_pos) => ⟨fun n => (ψ n).toFun (z.seq n), fun n => by
        have inj : ∀ a b, (φ n).toFun a = (φ n).toFun b → a = b := fun a b h => by
          rw [← h1 n a, h, h1]
        apply inj
        rw [hc, h2, h2, z.compat]⟩
      map_add := fun x y => dm_ext _ _ (fun n => (ψ n).map_add _ _) }
  refine ⟨Φ, Ψ, fun x => dm_ext _ _ (fun n => h1 n _), fun y => pz_ext _ _ (fun n => h2 n _)⟩

theorem pull_id (G M : AbGrp) (q : CohomExt1 G M) : (cohomExt1Pullback (abHomId G) M).toFun q = q := by
  induction q using Quot.ind with
  | mk c => rfl

theorem dm_id {p : ℕ} (G : PDivisibleGroup p) (hF : G.Frob = abHomId G.G) (x : DieudonneMod p G) :
    (dieudonneFrob p G).toFun x = x := by
  apply dm_ext; intro n
  show (cohomExt1Pullback G.Frob _).toFun (x.level n) = x.level n
  rw [hF, pull_id]

theorem dm_idV {p : ℕ} (G : PDivisibleGroup p) (hF : G.Versch = abHomId G.G) (x : DieudonneMod p G) :
    (dieudonneVersch p G).toFun x = x := by
  apply dm_ext; intro n
  show (cohomExt1Pullback G.Versch _).toFun (x.level n) = x.level n
  rw [hF, pull_id]

theorem dm_p {p : ℕ} (G : PDivisibleGroup p) (hF : ∀ y, G.Frob.toFun y = G.G.nsmul p y) (x : DieudonneMod p G) :
    (dieudonneFrob p G).toFun x = (dieudonneAbGrp p G).nsmul p x := by
  apply dm_ext; intro n
  rw [dm_nsmul_level]
  exact pull_nsmul _ _ hF _

theorem dm_pV {p : ℕ} (G : PDivisibleGroup p) (hF : ∀ y, G.Versch.toFun y = G.G.nsmul p y) (x : DieudonneMod p G) :
    (dieudonneVersch p G).toFun x = (dieudonneAbGrp p G).nsmul p x := by
  apply dm_ext; intro n
  rw [dm_nsmul_level]
  exact pull_nsmul _ _ hF _

theorem part3inj' (p : ℕ) (A B C : PDivisibleGroup p) (f : AbHom A.G B.G) (g : AbHom B.G C.G)
    (hex : IsShortExact f g) (s : C.G.Carrier → B.G.Carrier) (hs : ∀ c, g.toFun (s c) = c)
    (M : AbGrp) (n : ℕ) (hM : ∀ m : M.Carrier, M.nsmul (p ^ n) m = M.zero)
    (x y : (cohomExt1AbGrp C.G M).Carrier)
    (hxy : (cohomExt1Pullback g M).toFun x = (cohomExt1Pullback g M).toFun y) : x = y := by
  have := part3inj p A B C f g hex s hs M n hM (x - y) (by rw [hom_sub, hxy, sub_self])
  exact sub_eq_zero.mp this

theorem part4 (p : ℕ) (hp2 : 2 ≤ p) (hp : 0 < p) :
    (∀ n : Nat,
        ∃ (φ : AbHom (cohomExt1AbGrp (qpModZpAbGrp p hp) (zmodAbGrp (p ^ n) (Nat.pow_pos hp)))
                     (zmodAbGrp (p ^ n) (Nat.pow_pos hp)))
          (ψ : AbHom (zmodAbGrp (p ^ n) (Nat.pow_pos hp))
                     (cohomExt1AbGrp (qpModZpAbGrp p hp) (zmodAbGrp (p ^ n) (Nat.pow_pos hp)))),
          (∀ x, ψ.toFun (φ.toFun x) = x) ∧ (∀ y, φ.toFun (ψ.toFun y) = y)) ∧
      (∃ (Φ : AbHom (dieudonneAbGrp p (qpModZpPDiv p hp)) (padicIntAbGrp p hp))
         (Ψ : AbHom (padicIntAbGrp p hp) (dieudonneAbGrp p (qpModZpPDiv p hp))),
        (∀ x, Ψ.toFun (Φ.toFun x) = x) ∧ (∀ y, Φ.toFun (Ψ.toFun y) = y) ∧
        (∀ x, (dieudonneFrob p (qpModZpPDiv p hp)).toFun x = x) ∧
        (∀ x, (dieudonneVersch p (qpModZpPDiv p hp)).toFun x =
              (dieudonneAbGrp p (qpModZpPDiv p hp)).nsmul p x)) ∧
      (∃ (Φ : AbHom (dieudonneAbGrp p (muPInftyPDiv p hp)) (padicIntAbGrp p hp))
         (Ψ : AbHom (padicIntAbGrp p hp) (dieudonneAbGrp p (muPInftyPDiv p hp))),
        (∀ x, Ψ.toFun (Φ.toFun x) = x) ∧ (∀ y, Φ.toFun (Ψ.toFun y) = y) ∧
        (∀ x, (dieudonneFrob p (muPInftyPDiv p hp)).toFun x =
              (dieudonneAbGrp p (muPInftyPDiv p hp)).nsmul p x) ∧
        (∀ x, (dieudonneVersch p (muPInftyPDiv p hp)).toFun x = x)) ∧
      (∃ z : PadicInt p hp, z ≠ (padicIntAbGrp p hp).zero) := by
  refine ⟨fun n => ⟨φH p hp n, ψH p hp n, ψφ p hp2 hp n, φψ p hp2 hp n⟩, ?_, ?_, ?_⟩
  · obtain ⟨Φ, Ψ, a, b⟩ := limIso p (qpModZpPDiv p hp) (fun n => φH p hp n) (fun n => ψH p hp n)
      (fun n => ψφ p hp2 hp n) (fun n => φψ p hp2 hp n) (fun n => φ_compat p hp n)
    exact ⟨Φ, Ψ, a, b, dm_id _ rfl, dm_pV _ (fun _ => rfl)⟩
  · obtain ⟨Φ, Ψ, a, b⟩ := limIso p (muPInftyPDiv p hp) (fun n => φH p hp n) (fun n => ψH p hp n)
      (fun n => ψφ p hp2 hp n) (fun n => φψ p hp2 hp n) (fun n => φ_compat p hp n)
    exact ⟨Φ, Ψ, a, b, dm_p _ (fun _ => rfl), dm_idV _ rfl⟩
  · refine ⟨⟨fun n => ofN _ _ 1, fun n => ?_⟩, ?_⟩
    · apply Fin.ext
      show (1 % p ^ (n + 1)) % p ^ n = 1 % p ^ n
      exact Nat.mod_mod_of_dvd _ (pow_dvd_pow p n.le_succ)
    · intro h
      have := congrArg (fun w : PadicInt p hp => Fin.val (n := p ^ 1) (w.seq 1)) h
      change 1 % p ^ 1 = 0 at this
      rw [pow_one, Nat.mod_eq_of_lt (by omega)] at this
      exact one_ne_zero this

end OMA.W2c

theorem OMA.solution : type_of% @OMA.S_mo_235186.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p G M n hM f x
    exact OMA.W2c.hom_vanish p G M n hM f x
  · intro p G ξ
    exact OMA.W2c.part2 p G ξ
  · intro p A B C f g hex hs M n hM
    obtain ⟨s, hs⟩ := hs
    exact ⟨fun x y hxy => OMA.W2c.part3inj' p A B C f g hex s hs M n hM x y hxy,
      fun y => OMA.W2c.part3ex p A B C f g hex s hs M y⟩
  · intro p hp hp0
    exact OMA.W2c.part4 p hp hp0

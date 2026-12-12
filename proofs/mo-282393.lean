import OMAStatements.S_mo_282393
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_282393

namespace OMA.X282393

def idHom' {K : Type} {F : DiscreteField K} {d : Nat} {A : FinDimAlg F d} (M : LeftMod A) :
    AModHom M M :=
  { toFun := fun x => x, map_add := fun _ _ => rfl, map_smulK := fun _ _ => rfl,
    map_smulA := fun _ _ => rfl }

def toPow1 {K : Type} {F : DiscreteField K} {d : Nat} {A : FinDimAlg F d} (M : LeftMod A) :
    AModHom M (finPowMod M 1) :=
  { toFun := fun x _ => x, map_add := fun _ _ => rfl, map_smulK := fun _ _ => rfl,
    map_smulA := fun _ _ => rfl }

def fromPow1 {K : Type} {F : DiscreteField K} {d : Nat} {A : FinDimAlg F d} (M : LeftMod A) :
    AModHom (finPowMod M 1) M :=
  { toFun := fun y => y 0, map_add := fun _ _ => rfl, map_smulK := fun _ _ => rfl,
    map_smulA := fun _ _ => rfl }

def compHom {K : Type} {F : DiscreteField K} {d : Nat} {A : FinDimAlg F d} {M N P : LeftMod A}
    (f : AModHom M N) (g : AModHom N P) : AModHom M P :=
  { toFun := fun x => g.toFun (f.toFun x)
    map_add := fun x y => by rw [f.map_add, g.map_add]
    map_smulK := fun c x => by rw [f.map_smulK, g.map_smulK]
    map_smulA := fun a x => by rw [f.map_smulA, g.map_smulA] }

theorem selfSummand {K : Type} {F : DiscreteField K} {d : Nat} {A : FinDimAlg F d}
    (M : LeftMod A) : IsDirectSummand M (finPowMod M 1) :=
  ⟨toPow1 M, fromPow1 M, fun _ => rfl⟩

theorem frob_qf3 {K : Type} (F : DiscreteField K) {d : Nat} (A : FinDimAlg F d)
    (hA : IsFrobenius A) : IsQF3 A := by
  obtain ⟨Φ⟩ := hA
  refine ⟨regMod A, idHom' _, ⟨fun _ _ h => h, ?_⟩, ⟨1, selfSummand _⟩, ⟨1, ?_⟩⟩
  · intro x hx
    refine ⟨A.one, x, A.one_mul x, ?_⟩
    show A.mul A.one x ≠ _
    rw [A.one_mul]; exact hx
  · exact ⟨compHom Φ.toHom (toPow1 _), compHom (fromPow1 _) Φ.invHom, fun x => Φ.left_inv x⟩


theorem dual_ext {K : Type} {F : DiscreteField K} {d : Nat} {f g : DualElem F d}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

def extHom {K : Type} {F : DiscreteField K} {d : Nat} {A : FinDimAlg F d} {M N : LeftMod A}
    {n : Nat} (G : AModHom M (finPowMod (dualMod A) n)) (r : N.Carrier → M.Carrier)
    (hra : ∀ x y, r (N.add x y) = M.add (r x) (r y))
    (hrs : ∀ c x, r (N.smulK c x) = M.smulK c (r x)) :
    AModHom N (finPowMod (dualMod A) n) where
  toFun y k :=
    { toFun := fun x => (G.toFun (r (N.smulA x y)) k).toFun A.one
      map_add := fun x x' => by
        rw [N.add_smulA, hra, G.map_add]
      map_smul := fun c x => by
        rw [N.smulK_smulA, hrs, G.map_smulK] }
  map_add y y' := by
    funext k; apply dual_ext; intro x
    show (G.toFun (r (N.smulA x (N.add y y'))) k).toFun A.one = _
    rw [N.smulA_add, hra, G.map_add]
  map_smulK c y := by
    funext k; apply dual_ext; intro x
    show (G.toFun (r (N.smulA x (N.smulK c y))) k).toFun A.one = _
    rw [N.smulA_smulK, hrs, G.map_smulK]
  map_smulA a y := by
    funext k; apply dual_ext; intro x
    show (G.toFun (r (N.smulA x (N.smulA a y))) k).toFun A.one =
      (G.toFun (r (N.smulA (A.mul x a) y)) k).toFun A.one
    rw [N.mul_smulA]

theorem part1b : ∀ {K : Type} (F : DiscreteField K) {d : Nat} (A : FinDimAlg F d) (I M N : LeftMod A),
      IsFinInjective I →
      ∀ (ι : AModHom M N) (r : N.Carrier → M.Carrier),
        (∀ x y, r (N.add x y) = M.add (r x) (r y)) →
        (∀ c x, r (N.smulK c x) = M.smulK c (r x)) →
        (∀ m, r (ι.toFun m) = m) →
        ∀ (g : AModHom M I), ∃ (h : AModHom N I), ∀ m, h.toFun (ι.toFun m) = g.toFun m := by
  intro K F d A I M N hI ι r hra hrs hri g
  obtain ⟨n, i, p, hpi⟩ := hI
  refine ⟨compHom (extHom (compHom g i) r hra hrs) p, fun m => ?_⟩
  have h1 : (extHom (compHom g i) r hra hrs).toFun (ι.toFun m) = i.toFun (g.toFun m) := by
    funext k; apply dual_ext; intro x
    show ((compHom g i).toFun (r (N.smulA x (ι.toFun m))) k).toFun A.one = _
    rw [← ι.map_smulA, hri, (compHom g i).map_smulA]
    show ((compHom g i).toFun m k).toFun (A.mul A.one x) = _
    rw [A.one_mul]; rfl
  show p.toFun ((extHom (compHom g i) r hra hrs).toFun (ι.toFun m)) = _
  rw [h1, hpi]

section msum
variable {K : Type} {F : DiscreteField K} {d : Nat} {A : FinDimAlg F d}

def msum (M : LeftMod A) : {n : Nat} → (Fin n → M.Carrier) → M.Carrier
  | 0, _ => M.zero
  | n + 1, f => M.add (msum M (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

theorem idem_zero (M : LeftMod A) (x : M.Carrier) (h : M.add x x = x) : x = M.zero := by
  have h2 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2

theorem smulK_zero' (M : LeftMod A) (c : K) : M.smulK c M.zero = M.zero :=
  idem_zero M _ (by rw [← M.smulK_add, M.add_zero])

theorem smulA_zero' (M : LeftMod A) (a : Fin d → K) : M.smulA a M.zero = M.zero :=
  idem_zero M _ (by rw [← M.smulA_add, M.add_zero])

theorem hom_zero {M N : LeftMod A} (f : AModHom M N) : f.toFun M.zero = N.zero :=
  idem_zero N _ (by rw [← f.map_add, M.add_zero])

theorem msum_zero (M : LeftMod A) : ∀ {n : Nat}, msum M (fun _ : Fin n => M.zero) = M.zero
  | 0 => rfl
  | n + 1 => by simp only [msum]; rw [msum_zero M, M.add_zero]

theorem add4 (M : LeftMod A) (a b c e : M.Carrier) :
    M.add (M.add a b) (M.add c e) = M.add (M.add a c) (M.add b e) := by
  rw [M.add_assoc, ← M.add_assoc b, M.add_comm b c, M.add_assoc c, ← M.add_assoc a]

theorem msum_add (M : LeftMod A) : ∀ {n : Nat} (f g : Fin n → M.Carrier),
    msum M (fun k => M.add (f k) (g k)) = M.add (msum M f) (msum M g)
  | 0, _, _ => by simp only [msum]; rw [M.add_zero]
  | n + 1, f, g => by
    simp only [msum]
    rw [msum_add M (fun i : Fin n => f i.castSucc) (fun i : Fin n => g i.castSucc), add4]

theorem hom_msum {M N : LeftMod A} (φ : AModHom M N) : ∀ {n : Nat} (f : Fin n → M.Carrier),
    φ.toFun (msum M f) = msum N (fun k => φ.toFun (f k))
  | 0, _ => hom_zero φ
  | n + 1, f => by
    simp only [msum]
    rw [φ.map_add, hom_msum φ (fun i : Fin n => f i.castSucc)]

theorem msum_smulK (M : LeftMod A) (c : K) : ∀ {n : Nat} (f : Fin n → M.Carrier),
    M.smulK c (msum M f) = msum M (fun k => M.smulK c (f k))
  | 0, _ => smulK_zero' M c
  | n + 1, f => by
    simp only [msum]
    rw [M.smulK_add, msum_smulK M c (fun i : Fin n => f i.castSucc)]

theorem msum_smulA (M : LeftMod A) (a : Fin d → K) : ∀ {n : Nat} (f : Fin n → M.Carrier),
    M.smulA a (msum M f) = msum M (fun k => M.smulA a (f k))
  | 0, _ => smulA_zero' M a
  | n + 1, f => by
    simp only [msum]
    rw [M.smulA_add, msum_smulA M a (fun i : Fin n => f i.castSucc)]

theorem msum_pow_apply (M : LeftMod A) {m : Nat} : ∀ {n : Nat} (f : Fin n → Fin m → M.Carrier)
    (j : Fin m), msum (finPowMod M m) f j = msum M (fun k => f k j)
  | 0, _, _ => rfl
  | n + 1, f, j => by
    simp only [msum]
    show M.add (msum (finPowMod M m) (fun i : Fin n => f i.castSucc) j) (f (Fin.last n) j) = _
    rw [msum_pow_apply M (fun i : Fin n => f i.castSucc) j]

theorem msum_delta (M : LeftMod A) : ∀ {n : Nat} (j : Fin n) (v : M.Carrier),
    msum M (fun k : Fin n => if k = j then v else M.zero) = v
  | 0, j, _ => Fin.elim0 j
  | n + 1, j, v => by
    simp only [msum]
    refine Fin.lastCases ?_ ?_ j
    · have hne : ∀ i : Fin n, ¬ (i.castSucc = Fin.last n) := fun i h =>
        Nat.ne_of_lt i.isLt (congrArg Fin.val h)
      simp only [hne, ↓reduceIte, msum_zero, M.zero_add]
    · intro j
      have hne : ¬ (Fin.last n = j.castSucc) := fun h =>
        Nat.ne_of_lt j.isLt (congrArg Fin.val h).symm
      simp only [hne, ↓reduceIte, M.add_zero]
      have hfun : (fun i : Fin n => if i.castSucc = j.castSucc then v else M.zero) =
          (fun i : Fin n => if i = j then v else M.zero) := by
        funext i
        by_cases h : i = j
        · subst h; simp
        · have h' : i.castSucc ≠ j.castSucc := fun hc => h (Fin.castSucc_injective _ hc)
          simp [h, h']
      rw [hfun, msum_delta M j v]

end msum

def unitVec {K : Type} {F : DiscreteField K} {d : Nat} (A : FinDimAlg F d) {n : Nat} (k : Fin n) :
    Fin n → Fin d → K :=
  fun j => if j = k then A.one else (fun _ => F.zero)

theorem decomp {K : Type} {F : DiscreteField K} {d : Nat} (A : FinDimAlg F d) {n : Nat}
    (y : Fin n → Fin d → K) :
    msum (finPowMod (regMod A) n) (fun k => (finPowMod (regMod A) n).smulA (y k) (unitVec A k)) = y := by
  funext j
  rw [msum_pow_apply]
  have h : (fun k => (finPowMod (regMod A) n).smulA (y k) (unitVec A k) j) =
      (fun k => if k = j then y j else (regMod A).zero) := by
    funext k
    show A.mul (y k) (unitVec A k j) = _
    unfold unitVec
    by_cases hk : k = j
    · subst hk; simp only [↓reduceIte]; exact A.mul_one _
    · have hk' : ¬ j = k := fun h => hk h.symm
      simp only [hk, hk', ↓reduceIte]
      exact smulA_zero' (regMod A) (y k)
  rw [h, msum_delta]

def liftHom {K : Type} {F : DiscreteField K} {d : Nat} {A : FinDimAlg F d} {M : LeftMod A}
    {n : Nat} (v : Fin n → M.Carrier) : AModHom (finPowMod (regMod A) n) M where
  toFun y := msum M (fun k => M.smulA (y k) (v k))
  map_add y y' := by
    rw [← msum_add]
    congr 1; funext k
    exact M.add_smulA _ _ _
  map_smulK c y := by
    rw [msum_smulK]
    congr 1; funext k
    exact M.smulK_smulA _ _ _
  map_smulA a y := by
    rw [msum_smulA]
    congr 1; funext k
    exact M.mul_smulA _ _ _

theorem part1a : ∀ {K : Type} (F : DiscreteField K) {d : Nat} (A : FinDimAlg F d) (P M N : LeftMod A),
      IsFinProjective P →
      ∀ (p : AModHom M N) (s : N.Carrier → M.Carrier),
        (∀ y, p.toFun (s y) = y) →
        ∀ (g : AModHom P N), ∃ (h : AModHom P M), ∀ x, p.toFun (h.toFun x) = g.toFun x := by
  intro K F d A P M N hP p s hs g
  obtain ⟨n, i, q, hqi⟩ := hP
  refine ⟨compHom i (liftHom (fun k => s (g.toFun (q.toFun (unitVec A k))))), fun x => ?_⟩
  show p.toFun (msum M (fun k => M.smulA (i.toFun x k) (s (g.toFun (q.toFun (unitVec A k)))))) = _
  rw [hom_msum]
  have h1 : (fun k => p.toFun (M.smulA (i.toFun x k) (s (g.toFun (q.toFun (unitVec A k)))))) =
      (fun k => (compHom q g).toFun ((finPowMod (regMod A) n).smulA (i.toFun x k) (unitVec A k))) := by
    funext k
    rw [p.map_smulA, hs, (compHom q g).map_smulA]; rfl
  rw [h1, ← hom_msum, decomp]
  show g.toFun (q.toFun (i.toFun x)) = _
  rw [hqi]

def injHom {K : Type} {F : DiscreteField K} {d : Nat} {A : FinDimAlg F d} (M : LeftMod A)
    {m : Nat} (k : Fin m) : AModHom M (finPowMod M m) where
  toFun v j := if j = k then v else M.zero
  map_add x y := by
    funext j
    show (if j = k then M.add x y else M.zero) =
      M.add (if j = k then x else M.zero) (if j = k then y else M.zero)
    by_cases h : j = k
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]; exact (M.add_zero _).symm
  map_smulK c x := by
    funext j
    show (if j = k then M.smulK c x else M.zero) = M.smulK c (if j = k then x else M.zero)
    by_cases h : j = k
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]; exact (smulK_zero' M c).symm
  map_smulA a x := by
    funext j
    show (if j = k then M.smulA a x else M.zero) = M.smulA a (if j = k then x else M.zero)
    by_cases h : j = k
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]; exact (smulA_zero' M a).symm

def projHom {K : Type} {F : DiscreteField K} {d : Nat} {A : FinDimAlg F d} (M : LeftMod A)
    {m : Nat} (j : Fin m) : AModHom (finPowMod M m) M where
  toFun y := y j
  map_add _ _ := rfl
  map_smulK _ _ := rfl
  map_smulA _ _ := rfl

theorem decompPow {K : Type} {F : DiscreteField K} {d : Nat} {A : FinDimAlg F d} (M : LeftMod A)
    {m : Nat} (y : Fin m → M.Carrier) :
    msum (finPowMod M m) (fun k => (injHom M k).toFun (y k)) = y := by
  funext j
  rw [msum_pow_apply]
  have h : (fun k => (injHom M k).toFun (y k) j) = (fun k => if k = j then y j else M.zero) := by
    funext k
    show (if j = k then y k else M.zero) = _
    by_cases hk : k = j
    · subst hk; simp
    · have hk' : ¬ j = k := fun h => hk h.symm
      simp only [hk, hk', ↓reduceIte]
  rw [h, msum_delta]

theorem part3 : ∀ {K : Type} (F : DiscreteField K) {d : Nat} (A : FinDimAlg F d),
      IsQF3 A →
      ∀ a : Fin d → K,
        (∀ (f : AModHom (dualMod A) (regMod A)) (lam : (dualMod A).Carrier),
          A.mul a (f.toFun lam) = (regMod A).zero) →
        a = (regMod A).zero := by
  intro K F d A hQ a ha
  obtain ⟨E, ι, ⟨hinj, _⟩, ⟨n, i1, p1, hp1⟩, ⟨m, i2, p2, hp2⟩⟩ := hQ
  have hterm : ∀ k : Fin m, E.smulA a (p2.toFun ((injHom (dualMod A) k).toFun (i2.toFun (ι.toFun A.one) k))) = E.zero := by
    intro k
    set z := E.smulA a (p2.toFun ((injHom (dualMod A) k).toFun (i2.toFun (ι.toFun A.one) k)))
    have hz : i1.toFun z = (finPowMod (regMod A) n).zero := by
      funext j
      have := ha (compHom (compHom (compHom (injHom (dualMod A) k) p2) i1) (projHom (regMod A) j))
        (i2.toFun (ι.toFun A.one) k)
      refine Eq.trans ?_ this
      show i1.toFun z j = _
      rw [i1.map_smulA]
      rfl
    rw [← hp1 z, hz, hom_zero]
  have hx : ι.toFun A.one = msum E (fun k => p2.toFun ((injHom (dualMod A) k).toFun (i2.toFun (ι.toFun A.one) k))) := by
    rw [← hom_msum, decompPow, hp2]
  have h1 : ι.toFun a = ι.toFun (regMod A).zero := by
    rw [hom_zero]
    have : ι.toFun a = E.smulA a (ι.toFun A.one) := by
      rw [← ι.map_smulA]; congr 1; exact (A.mul_one a).symm
    rw [this, hx, msum_smulA]
    have h2 : (fun k => E.smulA a (p2.toFun ((injHom (dualMod A) k).toFun (i2.toFun (ι.toFun A.one) k)))) =
        (fun _ => E.zero) := funext hterm
    rw [h2, msum_zero]
  exact hinj h1

section grp
variable {K : Type} (F : DiscreteField K)

theorem f_mul_zero (r : K) : F.mul r F.zero = F.zero := by
  have h : F.mul r F.zero = F.add (F.mul r F.zero) (F.mul r F.zero) := by
    rw [← F.left_distrib, F.add_zero]
  have h2 := congrArg (F.add (F.neg (F.mul r F.zero))) h
  rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2
  exact h2.symm

theorem f_zero_mul (r : K) : F.mul F.zero r = F.zero := by
  rw [F.mul_comm]; exact f_mul_zero F r

theorem fs_zero : ∀ {n : Nat}, finSum F (fun _ : Fin n => F.zero) = F.zero
  | 0 => rfl
  | n + 1 => by simp only [finSum]; rw [fs_zero, F.add_zero]

theorem fs_delta : ∀ {n : Nat} (t : Fin n) (r : K),
    finSum F (fun i : Fin n => if i = t then r else F.zero) = r
  | 0, t, _ => Fin.elim0 t
  | n + 1, t, r => by
    simp only [finSum]
    refine Fin.lastCases ?_ ?_ t
    · have hne : ∀ i : Fin n, ¬ (i.castSucc = Fin.last n) := fun i h =>
        Nat.ne_of_lt i.isLt (congrArg Fin.val h)
      simp only [hne, ↓reduceIte, fs_zero, F.zero_add]
    · intro j
      have hne : ¬ (Fin.last n = j.castSucc) := fun h =>
        Nat.ne_of_lt j.isLt (congrArg Fin.val h).symm
      simp only [hne, ↓reduceIte, F.add_zero]
      have hfun : (fun i : Fin n => if i.castSucc = j.castSucc then r else F.zero) =
          (fun i : Fin n => if i = j then r else F.zero) := by
        funext i
        by_cases h : i = j
        · subst h; simp
        · have h' : i.castSucc ≠ j.castSucc := fun hc => h (Fin.castSucc_injective _ hc)
          simp [h, h']
      rw [hfun, fs_delta j r]

theorem fs_ext {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) : finSum F f = finSum F g := by
  rw [funext h]

theorem dual_fs {d : Nat} (lam : DualElem F d) : ∀ {n : Nat} (f : Fin n → Fin d → K),
    lam.toFun (fun i => finSum F (fun u : Fin n => f u i)) = finSum F (fun u => lam.toFun (f u))
  | 0, f => by
    show lam.toFun (fun _ => F.zero) = F.zero
    have h := lam.map_smul F.zero (fun _ => F.zero)
    simp only [f_zero_mul] at h
    exact h
  | n + 1, f => by
    simp only [finSum]
    rw [lam.map_add, dual_fs lam (fun u : Fin n => f u.castSucc)]

def delta {m : Nat} (h : Fin m) : Fin m → K := fun i => if i = h then F.one else F.zero

theorem dual_expand {d : Nat} (lam : DualElem F d) (x : Fin d → K) :
    lam.toFun x = finSum F (fun u => F.mul (x u) (lam.toFun (delta F u))) := by
  have hx : x = fun i => finSum F (fun u : Fin d => (fun u i => F.mul (x u) (delta F u i)) u i) := by
    funext i
    have : (fun u : Fin d => F.mul (x u) (delta F u i)) = (fun u => if u = i then x i else F.zero) := by
      funext u
      unfold delta
      by_cases h : u = i
      · subst h; simp [F.mul_one]
      · have h' : ¬ i = u := fun e => h e.symm
        simp only [h, h', ↓reduceIte]; exact f_mul_zero F _
    show x i = finSum F (fun u : Fin d => F.mul (x u) (delta F u i))
    rw [this, fs_delta]
  conv_lhs => rw [hx]
  rw [dual_fs]
  apply fs_ext; intro u
  exact lam.map_smul (x u) (delta F u)

end grp

def frobPhi {K : Type} (F : DiscreteField K) {d : Nat} (A : FinDimAlg F d) (e : Fin d) :
    AModHom (regMod A) (dualMod A) where
  toFun y :=
    { toFun := fun x => A.mul x y e
      map_add := fun x x' => by rw [A.add_mul]
      map_smul := fun c x => by rw [A.smul_mul] }
  map_add y y' := by
    apply dual_ext; intro x
    show A.mul x (fun i => F.add (y i) (y' i)) e = _
    rw [A.mul_add]
  map_smulK c y := by
    apply dual_ext; intro x
    show A.mul x (fun i => F.mul c (y i)) e = _
    rw [A.mul_smul]
  map_smulA a y := by
    apply dual_ext; intro x
    show A.mul x (A.mul a y) e = A.mul (A.mul x a) y e
    rw [A.mul_assoc]

theorem grp_cancel {m : Nat} (G : FinGroup m) (g y : Fin m) :
    G.mul (G.inv g) y = G.one ↔ y = g := by
  constructor
  · intro h
    have : G.mul g (G.mul (G.inv g) y) = G.mul g G.one := by rw [h]
    rw [← G.mul_assoc, G.mul_right_inv, G.one_mul, G.mul_one] at this
    exact this
  · rintro rfl; exact G.mul_left_inv _

theorem grp_cancel' {m : Nat} (G : FinGroup m) (u v : Fin m) :
    G.mul u v = G.one ↔ v = G.inv u := by
  constructor
  · intro h
    have : G.mul (G.inv u) (G.mul u v) = G.mul (G.inv u) G.one := by rw [h]
    rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one] at this
    exact this
  · rintro rfl; exact G.mul_right_inv _

theorem grp_inv_inv {m : Nat} (G : FinGroup m) (u : Fin m) : G.inv (G.inv u) = u := by
  have h := (grp_cancel' G (G.inv u) u).1 (G.mul_left_inv u)
  exact h.symm

theorem part2b_frob {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) :
    IsFrobenius (monoidAlg F G.toFinMonoid) := by
  set A := monoidAlg F G.toFinMonoid with hAdef
  let Φ := frobPhi F A G.one
  let Ψf : DualElem F m → (Fin m → K) := fun lam g => lam.toFun (delta F (G.inv g))
  have hmul : ∀ a b : Fin m → K, A.mul a b G.one =
      finSum F (fun x => finSum F (fun y =>
        if G.mul x y = G.one then F.mul (a x) (b y) else F.zero)) := fun _ _ => rfl
  have h1 : ∀ y, Ψf (Φ.toFun y) = y := by
    intro y; funext g
    show A.mul (delta F (G.inv g)) y G.one = y g
    rw [hmul]
    have : ∀ x, finSum F (fun y' => if G.mul x y' = G.one then F.mul (delta F (G.inv g) x) (y y') else F.zero)
        = if x = G.inv g then y g else F.zero := by
      intro x
      by_cases hx : x = G.inv g
      · subst hx
        simp only [delta, ↓reduceIte, F.one_mul]
        have : (fun y' => if G.mul (G.inv g) y' = G.one then y y' else F.zero) =
            (fun y' => if y' = g then y g else F.zero) := by
          funext y'
          by_cases hy : y' = g
          · subst hy; simp [G.mul_left_inv]
          · have : ¬ G.mul (G.inv g) y' = G.one := fun h => hy ((grp_cancel G g y').1 h)
            simp only [this, hy, ↓reduceIte]
        rw [this, fs_delta]
      · simp only [delta, hx, ↓reduceIte, f_zero_mul]
        have : (fun y' : Fin m => if G.mul x y' = G.one then F.zero else F.zero) = (fun _ => F.zero) := by
          funext y'; split <;> rfl
        rw [this, fs_zero]
    rw [fs_ext F this, fs_delta]
  have h2 : ∀ lam, Φ.toFun (Ψf lam) = lam := by
    intro lam
    apply dual_ext; intro x
    show A.mul x (Ψf lam) G.one = lam.toFun x
    rw [hmul, dual_expand F lam x]
    apply fs_ext; intro u
    have : (fun v => if G.mul u v = G.one then F.mul (x u) (Ψf lam v) else F.zero) =
        (fun v => if v = G.inv u then F.mul (x u) (lam.toFun (delta F u)) else F.zero) := by
      funext v
      by_cases hv : v = G.inv u
      · subst hv
        simp only [G.mul_right_inv, ↓reduceIte, Ψf, grp_inv_inv]
      · have : ¬ G.mul u v = G.one := fun h => hv ((grp_cancel' G u v).1 h)
        simp only [this, hv, ↓reduceIte]
    rw [this, fs_delta]
  let Ψ : AModHom (dualMod A) (regMod A) :=
    { toFun := Ψf
      map_add := fun _ _ => rfl
      map_smulK := fun _ _ => rfl
      map_smulA := fun a lam => by
        have e1 : (dualMod A).smulA a lam = Φ.toFun ((regMod A).smulA a (Ψf lam)) := by
          rw [Φ.map_smulA, h2]
        rw [e1, h1] }
  exact ⟨{ toHom := Φ, invHom := Ψ, left_inv := h1, right_inv := h2 }⟩

theorem part2b : ∀ {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m),
      IsFrobenius (monoidAlg F G.toFinMonoid) ∧ IsQF3 (monoidAlg F G.toFinMonoid) :=
  by intro K F m G; exact ⟨part2b_frob F G, frob_qf3 F _ (part2b_frob F G)⟩


abbrev crK {K : Type} (F : DiscreteField K) : CommRing K where
  add := F.add
  zero := F.zero
  neg := F.neg
  mul := F.mul
  one := F.one
  add_assoc := F.add_assoc
  zero_add := F.zero_add
  add_zero := F.add_zero
  add_comm := F.add_comm
  neg_add_cancel := F.add_left_neg
  mul_assoc := F.mul_assoc
  one_mul := F.one_mul
  mul_one := F.mul_one
  mul_comm := F.mul_comm
  left_distrib := F.left_distrib
  right_distrib := F.right_distrib
  zero_mul := fun r => by
    have h : F.mul F.zero r = F.add (F.mul F.zero r) (F.mul F.zero r) := by
      rw [← F.right_distrib, F.add_zero]
    have h2 := congrArg (F.add (F.neg (F.mul F.zero r))) h
    rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2
    exact h2.symm
  mul_zero := fun r => by
    have h : F.mul r F.zero = F.add (F.mul r F.zero) (F.mul r F.zero) := by
      rw [← F.left_distrib, F.add_zero]
    have h2 := congrArg (F.add (F.neg (F.mul r F.zero))) h
    rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2
    exact h2.symm
  nsmul := @nsmulRec K ⟨F.zero⟩ ⟨F.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec K ⟨F.zero⟩ ⟨F.add⟩ ⟨F.neg⟩ (@nsmulRec K ⟨F.zero⟩ ⟨F.add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  npow := @npowRec K ⟨F.one⟩ ⟨F.mul⟩
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl

theorem finSum_eq {K : Type} (F : DiscreteField K) : ∀ {n : Nat} (f : Fin n → K),
    finSum F f = @Finset.sum (Fin n) K (crK F).toAddCommMonoid Finset.univ f := by
  letI := crK F
  intro n f
  induction n with
  | zero => rfl
  | succ n ih => rw [Fin.sum_univ_castSucc]; simp only [finSum]; rw [ih]; rfl


theorem malg_mul {K : Type} (F : DiscreteField K) {m : Nat} (M : FinMonoid m) (a b : Fin m → K) (z : Fin m) :
    letI := crK F
    (monoidAlg F M).mul a b z = ∑ x, ∑ y, if M.mul x y = z then a x * b y else 0 := by
  letI := crK F
  show finSum F _ = _
  simp only [finSum_eq]
  rfl

def pr {m : Nat} (g : Fin m) (l : Fin 3) : Fin (m * 3) := ⟨g.val * 3 + l.val, by omega⟩

theorem pr_mul {m : Nat} (G : FinMonoid m) (L : FinMonoid 3) (g h : Fin m) (l l' : Fin 3) :
    (prodMonoid G L).mul (pr g l) (pr h l') = pr (G.mul g h) (L.mul l l') := by
  have e1 : ∀ (g : Fin m) (l : Fin 3) (p : (g.val*3+l.val)/3 < m), (⟨(g.val*3+l.val)/3, p⟩ : Fin m) = g :=
    fun g l p => Fin.ext (by simp only; omega)
  have e2 : ∀ (g : Fin m) (l : Fin 3) (p : (g.val*3+l.val)%3 < 3), (⟨(g.val*3+l.val)%3, p⟩ : Fin 3) = l :=
    fun g l p => Fin.ext (by simp only; omega)
  apply Fin.ext
  simp only [prodMonoid, pr, e1, e2]

theorem pr_one {m : Nat} (G : FinMonoid m) (L : FinMonoid 3) :
    (prodMonoid G L).one = pr G.one L.one := rfl

theorem pr_inj {m : Nat} {g h : Fin m} {l l' : Fin 3} : pr g l = pr h l' ↔ g = h ∧ l = l' := by
  constructor
  · intro e
    have e' := congrArg Fin.val e
    simp only [pr] at e'
    constructor <;> apply Fin.ext <;> omega
  · rintro ⟨rfl, rfl⟩; rfl

def pfst {m : Nat} (z : Fin (m * 3)) : Fin m := ⟨z.val / 3, by have := z.isLt; omega⟩
def psnd {m : Nat} (z : Fin (m * 3)) : Fin 3 := ⟨z.val % 3, by omega⟩

theorem pr_eta {m : Nat} (z : Fin (m * 3)) : pr (pfst z) (psnd z) = z := by
  apply Fin.ext; simp only [pr, pfst, psnd]; omega

theorem pfst_pr {m : Nat} (g : Fin m) (l : Fin 3) : pfst (pr g l) = g := by
  apply Fin.ext; simp only [pr, pfst]; omega
theorem psnd_pr {m : Nat} (g : Fin m) (l : Fin 3) : psnd (pr g l) = l := by
  apply Fin.ext; simp only [pr, psnd]; omega

def unpr {K : Type} {m : Nat} (f : Fin m → Fin 3 → K) : Fin (m * 3) → K := fun z => f (pfst z) (psnd z)

theorem unpr_pr {K : Type} {m : Nat} (f : Fin m → Fin 3 → K) (g : Fin m) (l : Fin 3) :
    unpr f (pr g l) = f g l := by simp only [unpr, pfst_pr, psnd_pr]

theorem pext {K : Type} {m : Nat} {y y' : Fin (m * 3) → K} (h : ∀ g l, y (pr g l) = y' (pr g l)) : y = y' := by
  funext z; rw [← pr_eta z]; exact h _ _

theorem sum_pr {R : Type} [AddCommMonoid R] {m : Nat} (f : Fin (m * 3) → R) :
    ∑ z, f z = ∑ g, ∑ l, f (pr g l) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv ⟨fun z => (pfst z, psnd z), fun p => pr p.1 p.2, fun z => pr_eta z,
    fun p => by simp [pfst_pr, psnd_pr]⟩ _ _ ?_)
  intro z; simp only [Equiv.coe_fn_mk, pr_eta]


theorem grp_eq {m : Nat} (G : FinGroup m) (h k g : Fin m) : G.mul h k = g ↔ k = G.mul (G.inv h) g := by
  constructor
  · rintro rfl; rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]
  · rintro rfl; rw [← G.mul_assoc, G.mul_right_inv, G.one_mul]

theorem MF {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) (L : FinMonoid 3)
    (a b : Fin (m * 3) → K) (g : Fin m) (l : Fin 3) :
    letI := crK F
    (monoidAlg F (prodMonoid G.toFinMonoid L)).mul a b (pr g l) =
      ∑ h, ∑ l1, ∑ l2, if L.mul l1 l2 = l then a (pr h l1) * b (pr (G.mul (G.inv h) g) l2) else 0 := by
  letI := crK F
  rw [malg_mul, sum_pr]
  simp only [sum_pr, pr_mul, pr_inj, ite_and, grp_eq]
  refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun l1 _ => ?_))
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l2 _ => ?_)
  rw [Finset.sum_ite_eq']
  simp


theorem alg_zero_mul {K : Type} {F : DiscreteField K} {d : Nat} (A : FinDimAlg F d) (e : Fin d → K) :
    A.mul (fun _ => F.zero) e = fun _ => F.zero := by
  letI := crK F
  have h := A.smul_mul F.zero (fun _ => F.zero) e
  have e1 : (fun i : Fin d => F.mul F.zero ((fun _ => F.zero) i)) = fun _ => F.zero := by
    funext i; exact zero_mul (0 : K)
  have e2 : (fun i : Fin d => F.mul F.zero (A.mul (fun _ => F.zero) e i)) = fun _ => F.zero := by
    funext i; exact zero_mul _
  rw [e1, e2] at h; exact h

theorem alg_neg_mul {K : Type} {F : DiscreteField K} {d : Nat} (A : FinDimAlg F d) (x e : Fin d → K) :
    A.mul (fun i => F.neg (x i)) e = fun i => F.neg (A.mul x e i) := by
  letI := crK F
  have h := A.smul_mul (F.neg F.one) x e
  have e1 : (fun i : Fin d => F.mul (F.neg F.one) (x i)) = fun i => F.neg (x i) := by
    funext i; exact neg_one_mul (x i)
  have e2 : (fun i : Fin d => F.mul (F.neg F.one) (A.mul x e i)) = fun i => F.neg (A.mul x e i) := by
    funext i; exact neg_one_mul _
  rw [e1, e2] at h; exact h

abbrev idealMod {K : Type} {F : DiscreteField K} {d : Nat} (A : FinDimAlg F d) (e : Fin d → K) :
    LeftMod A where
  Carrier := {y : Fin d → K // A.mul y e = y}
  zero := ⟨fun _ => F.zero, alg_zero_mul A e⟩
  add x y := ⟨fun i => F.add (x.1 i) (y.1 i), by rw [A.add_mul, x.2, y.2]⟩
  neg x := ⟨fun i => F.neg (x.1 i), by rw [alg_neg_mul, x.2]⟩
  smulK c x := ⟨fun i => F.mul c (x.1 i), by rw [A.smul_mul, x.2]⟩
  smulA a x := ⟨A.mul a x.1, by rw [A.mul_assoc, x.2]⟩
  add_assoc x y z := Subtype.ext ((regMod A).add_assoc x.1 y.1 z.1)
  zero_add x := Subtype.ext ((regMod A).zero_add x.1)
  add_zero x := Subtype.ext ((regMod A).add_zero x.1)
  add_comm x y := Subtype.ext ((regMod A).add_comm x.1 y.1)
  add_left_neg x := Subtype.ext ((regMod A).add_left_neg x.1)
  smulK_add c x y := Subtype.ext ((regMod A).smulK_add c x.1 y.1)
  add_smulK c c' x := Subtype.ext ((regMod A).add_smulK c c' x.1)
  mul_smulK c c' x := Subtype.ext ((regMod A).mul_smulK c c' x.1)
  one_smulK x := Subtype.ext ((regMod A).one_smulK x.1)
  smulA_add a x y := Subtype.ext ((regMod A).smulA_add a x.1 y.1)
  add_smulA a b x := Subtype.ext ((regMod A).add_smulA a b x.1)
  mul_smulA a b x := Subtype.ext ((regMod A).mul_smulA a b x.1)
  one_smulA x := Subtype.ext ((regMod A).one_smulA x.1)
  smulA_smulK c a x := Subtype.ext ((regMod A).smulA_smulK c a x.1)
  smulK_smulA c a x := Subtype.ext ((regMod A).smulK_smulA c a x.1)

theorem ideal_proj {K : Type} {F : DiscreteField K} {d : Nat} (A : FinDimAlg F d) (e : Fin d → K)
    (he : A.mul e e = e) (n : Nat) : IsFinProjective (finPowMod (idealMod A e) n) := by
  refine ⟨n, ⟨fun u j => (u j).1, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨fun v j => ⟨A.mul (v j) e, by rw [A.mul_assoc, he]⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro x y; funext j; apply Subtype.ext; exact A.add_mul _ _ _
  · intro c x; funext j; apply Subtype.ext; exact A.smul_mul _ _ _
  · intro a x; funext j; apply Subtype.ext; exact A.mul_assoc _ _ _
  · intro u; funext j; apply Subtype.ext; exact (u j).2


theorem MF3 {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m)
    (a b : Fin (m * 3) → K) (g : Fin m) :
    letI := crK F
    (monoidAlg F (prodMonoid G.toFinMonoid (leftZeroMonoid 2))).mul a b (pr g 0) =
        ∑ h, a (pr h 0) * b (pr (G.mul (G.inv h) g) 0) ∧
    (monoidAlg F (prodMonoid G.toFinMonoid (leftZeroMonoid 2))).mul a b (pr g 1) =
        ∑ h, (a (pr h 0) * b (pr (G.mul (G.inv h) g) 1) + a (pr h 1) * (b (pr (G.mul (G.inv h) g) 0) +
          b (pr (G.mul (G.inv h) g) 1) + b (pr (G.mul (G.inv h) g) 2))) ∧
    (monoidAlg F (prodMonoid G.toFinMonoid (leftZeroMonoid 2))).mul a b (pr g 2) =
        ∑ h, (a (pr h 0) * b (pr (G.mul (G.inv h) g) 2) + a (pr h 2) * (b (pr (G.mul (G.inv h) g) 0) +
          b (pr (G.mul (G.inv h) g) 1) + b (pr (G.mul (G.inv h) g) 2))) := by
  letI := crK F
  refine ⟨?_, ?_, ?_⟩ <;> rw [MF] <;> refine Finset.sum_congr rfl (fun h _ => ?_) <;>
    simp [Fin.sum_univ_three, leftZeroMonoid] <;> ring


theorem Fz {K : Type} (F : DiscreteField K) : letI := crK F; F.zero = 0 := rfl
theorem Fo {K : Type} (F : DiscreteField K) : letI := crK F; F.one = 1 := rfl
theorem Fa {K : Type} (F : DiscreteField K) (a b : K) : letI := crK F; F.add a b = a + b := rfl
theorem Fm {K : Type} (F : DiscreteField K) (a b : K) : letI := crK F; F.mul a b = a * b := rfl
theorem Fn {K : Type} (F : DiscreteField K) (a : K) : letI := crK F; F.neg a = - a := rfl

abbrev AL {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) :=
  monoidAlg F (prodMonoid G.toFinMonoid (leftZeroMonoid 2))

def DD {K : Type} (F : DiscreteField K) {m : Nat} (k : Fin m) (c : Fin 3) : Fin (m * 3) → K :=
  unpr (fun k' l => if k' = k ∧ l = c then F.one else F.zero)

def EE {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) (c : Fin 3) : Fin (m * 3) → K :=
  DD F G.one c

theorem inv_eq {m : Nat} (G : FinGroup m) (h g : Fin m) : G.mul (G.inv h) g = G.one ↔ h = g := by
  constructor
  · intro e
    have := congrArg (G.mul h) e
    rw [← G.mul_assoc, G.mul_right_inv, G.one_mul, G.mul_one] at this
    exact this.symm
  · rintro rfl; exact G.mul_left_inv h

theorem RE1 {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) (y : Fin (m * 3) → K) (g : Fin m) :
    letI := crK F
    (AL F G).mul y (EE F G 1) (pr g 0) = 0 ∧
    (AL F G).mul y (EE F G 1) (pr g 1) = y (pr g 0) + y (pr g 1) ∧
    (AL F G).mul y (EE F G 1) (pr g 2) = y (pr g 2) := by
  letI := crK F
  obtain ⟨h0, h1, h2⟩ := MF3 F G y (EE F G 1) g
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; simp [EE, DD, unpr_pr, Fz]
  · rw [h1]; simp only [EE, DD, unpr_pr, inv_eq]; simp [Fz, Fo, Finset.sum_add_distrib]
  · rw [h2]; simp only [EE, DD, unpr_pr, inv_eq]; simp [Fz, Fo, Finset.sum_add_distrib]

theorem RE2 {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) (y : Fin (m * 3) → K) (g : Fin m) :
    letI := crK F
    (AL F G).mul y (EE F G 2) (pr g 0) = 0 ∧
    (AL F G).mul y (EE F G 2) (pr g 1) = y (pr g 1) ∧
    (AL F G).mul y (EE F G 2) (pr g 2) = y (pr g 0) + y (pr g 2) := by
  letI := crK F
  obtain ⟨h0, h1, h2⟩ := MF3 F G y (EE F G 2) g
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; simp [EE, DD, unpr_pr, Fz]
  · rw [h1]; simp only [EE, DD, unpr_pr, inv_eq]; simp [Fz, Fo, Finset.sum_add_distrib]
  · rw [h2]; simp only [EE, DD, unpr_pr, inv_eq]; simp [Fz, Fo, Finset.sum_add_distrib]


abbrev grpOf {m : Nat} (G : FinGroup m) : Group (Fin m) where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.mul_left_inv
  npow := @npowRec (Fin m) ⟨G.one⟩ ⟨G.mul⟩
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl
  zpow := @zpowRec (Fin m) ⟨G.one⟩ ⟨G.mul⟩ ⟨G.inv⟩ (@npowRec (Fin m) ⟨G.one⟩ ⟨G.mul⟩)
  zpow_zero' := fun _ => rfl
  zpow_succ' := fun _ _ => rfl
  zpow_neg' := fun _ _ => rfl
  div := fun a b => G.mul a (G.inv b)
  div_eq_mul_inv := fun _ _ => rfl

theorem LD {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) (k : Fin m) (c : Fin 3)
    (a : Fin (m * 3) → K) (g : Fin m) (l : Fin 3) :
    letI := crK F
    (AL F G).mul (DD F k c) a (pr g l) =
      ∑ l2, if (leftZeroMonoid 2).mul c l2 = l then a (pr (G.mul (G.inv k) g) l2) else 0 := by
  letI := crK F
  rw [MF, Finset.sum_eq_single k, Finset.sum_eq_single c]
  · simp [DD, unpr_pr, Fo]
  · intro b _ hb; simp [DD, unpr_pr, hb, Fz]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb; simp [DD, unpr_pr, hb, Fz]
  · intro h; exact absurd (Finset.mem_univ _) h

def mulL_equiv {m : Nat} (G : FinGroup m) (k : Fin m) : Fin m ≃ Fin m where
  toFun x := G.mul k x
  invFun x := G.mul (G.inv k) x
  left_inv x := by simp only; rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]
  right_inv x := by simp only; rw [← G.mul_assoc, G.mul_right_inv, G.one_mul]


theorem delta_pr {K : Type} (F : DiscreteField K) {m : Nat} (k : Fin m) (l : Fin 3) :
    delta F (pr k l) = DD F k l := by
  funext z
  rw [← pr_eta z]
  simp only [delta, DD, unpr_pr, pr_inj]

theorem dual_exp_pr {K : Type} (F : DiscreteField K) {m : Nat} (lam : DualElem F (m * 3))
    (x : Fin (m * 3) → K) :
    letI := crK F
    lam.toFun x = ∑ k, ∑ l, x (pr k l) * lam.toFun (DD F k l) := by
  letI := crK F
  rw [dual_expand F lam x, finSum_eq, sum_pr]
  simp only [delta_pr]; rfl

theorem LamA {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) (lam : DualElem F (m * 3))
    (k : Fin m) (c : Fin 3) (a : Fin (m * 3) → K) :
    letI := crK F
    lam.toFun ((AL F G).mul (DD F k c) a) =
      ∑ k', ∑ l2, a (pr k' l2) * lam.toFun (DD F (G.mul k k') ((leftZeroMonoid 2).mul c l2)) := by
  letI := crK F
  rw [dual_exp_pr]
  simp only [LD, Finset.sum_mul]
  have hc : ∀ g, (∑ l, ∑ l2, (if (leftZeroMonoid 2).mul c l2 = l then a (pr (G.mul (G.inv k) g) l2) else 0) *
      lam.toFun (DD F g l)) = ∑ l2, a (pr (G.mul (G.inv k) g) l2) * lam.toFun (DD F g ((leftZeroMonoid 2).mul c l2)) := by
    intro g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l2 _ => ?_)
    simp [ite_mul]
  simp only [hc]
  refine (Fintype.sum_equiv (mulL_equiv G k) _ _ (fun k' => ?_)).symm
  simp only [mulL_equiv, Equiv.coe_fn_mk]
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]


abbrev SS {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) : LeftMod (AL F G) :=
  idealMod (AL F G) (EE F G 1)

theorem memS {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) (y : Fin (m * 3) → K) :
    (AL F G).mul y (EE F G 1) = y ↔ ∀ g, y (pr g 0) = F.zero := by
  constructor
  · intro h g; rw [← h]; exact (RE1 F G y g).1
  · intro h; apply pext; intro g l
    letI := crK F
    obtain ⟨h0, h1, h2⟩ := RE1 F G y g
    fin_cases l <;> simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk]
    · exact h0.trans (h g).symm
    · rw [h1, h g]; exact zero_add _
    · exact h2

theorem ginv {m : Nat} (G : FinGroup m) (h g : Fin m) :
    G.inv (G.mul (G.inv h) g) = G.mul (G.inv g) h := by
  refine ((grp_cancel' G _ _).1 ?_).symm
  rw [G.mul_assoc, ← G.mul_assoc g, G.mul_right_inv, G.one_mul, G.mul_left_inv]

def psiF {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) (lam : DualElem F (m * 3)) :
    Fin (m * 3) → K :=
  unpr (fun k l => if l = 0 then F.zero else if l = 1 then
    F.add (lam.toFun (DD F (G.inv k) 2)) (F.neg (lam.toFun (DD F (G.inv k) 0))) else
    F.add (lam.toFun (DD F (G.inv k) 0)) (F.neg (lam.toFun (DD F (G.inv k) 1))))

theorem psiF_mem {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) (lam : DualElem F (m * 3)) :
    (AL F G).mul (psiF F G lam) (EE F G 1) = psiF F G lam :=
  (memS F G _).2 (fun g => by simp [psiF, unpr_pr])

def PsiH {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) :
    AModHom (dualMod (AL F G)) (SS F G) where
  toFun lam := ⟨psiF F G lam, psiF_mem F G lam⟩
  map_add lam mu := by
    letI := crK F
    apply Subtype.ext; apply pext; intro g l
    show psiF F G _ (pr g l) = F.add (psiF F G lam (pr g l)) (psiF F G mu (pr g l))
    fin_cases l <;> simp [psiF, unpr_pr, Fa, Fn, Fz] <;> ring
  map_smulK c lam := by
    letI := crK F
    apply Subtype.ext; apply pext; intro g l
    show psiF F G _ (pr g l) = F.mul c (psiF F G lam (pr g l))
    fin_cases l <;> simp [psiF, unpr_pr, Fa, Fn, Fz, Fm] <;> ring
  map_smulA a lam := by
    letI := crK F
    apply Subtype.ext; apply pext; intro g l
    show psiF F G _ (pr g l) = (AL F G).mul a (psiF F G lam) (pr g l)
    obtain ⟨h0, h1, h2⟩ := MF3 F G a (psiF F G lam) g
    have hL : ∀ k c, ((dualMod (AL F G)).smulA a lam).toFun (DD F k c) =
        ∑ k', ∑ l2, a (pr k' l2) * lam.toFun (DD F (G.mul k k') ((leftZeroMonoid 2).mul c l2)) :=
      fun k c => LamA F G lam k c a
    fin_cases l
    · simp only [Fin.zero_eta, Fin.isValue] at h0 ⊢
      rw [h0]; simp [psiF, unpr_pr, Fz]
    · simp only [Fin.mk_one, Fin.isValue] at h1 ⊢
      rw [h1]
      simp only [psiF, unpr_pr, Fa, Fn, Fz, ginv]
      rw [LamA F G lam _ 0 a, LamA F G lam _ 1 a, LamA F G lam _ 2 a]
      simp [Fin.sum_univ_three, leftZeroMonoid]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      ring
    · simp only [Fin.reduceFinMk, Fin.isValue] at h2 ⊢
      rw [h2]
      simp only [psiF, unpr_pr, Fa, Fn, Fz, ginv]
      rw [LamA F G lam _ 0 a, LamA F G lam _ 1 a, LamA F G lam _ 2 a]
      simp [Fin.sum_univ_three, leftZeroMonoid]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      ring


def incS {K : Type} {F : DiscreteField K} {d : Nat} (A : FinDimAlg F d) (e : Fin d → K) :
    AModHom (idealMod A e) (regMod A) where
  toFun u := u.1
  map_add _ _ := rfl
  map_smulK _ _ := rfl
  map_smulA _ _ := rfl

theorem ginv_inv {m : Nat} (G : FinGroup m) (g : Fin m) : G.mul (G.inv (G.inv g)) G.one = g := by
  rw [grp_inv_inv, G.mul_one]

theorem psi_phi {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) (u : (SS F G).Carrier) :
    (PsiH F G).toFun ((compHom (incS (AL F G) (EE F G 1)) (frobPhi F (AL F G) (pr G.one 2))).toFun u) = u := by
  letI := crK F
  apply Subtype.ext
  apply pext; intro g l
  have hu0 := (memS F G u.1).1 u.2 g
  show psiF F G _ (pr g l) = u.1 (pr g l)
  have hD : ∀ k c, ((compHom (incS (AL F G) (EE F G 1)) (frobPhi F (AL F G) (pr G.one 2))).toFun u).toFun
      (DD F k c) = (AL F G).mul (DD F k c) u.1 (pr G.one 2) := fun _ _ => rfl
  fin_cases l <;> simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] <;>
    simp only [psiF, unpr_pr, hD, LD, ginv_inv] <;> simp [Fin.sum_univ_three, leftZeroMonoid, Fa, Fn, Fz] at hu0 ⊢
  · exact hu0.symm
  · rw [hu0]

theorem pow_summand {K : Type} {F : DiscreteField K} {d : Nat} {A : FinDimAlg F d} {M N : LeftMod A}
    (φ : AModHom M N) (ψ : AModHom N M) (h : ∀ x, ψ.toFun (φ.toFun x) = x) (n : Nat) :
    IsDirectSummand (finPowMod M n) (finPowMod N n) :=
  ⟨⟨fun u j => φ.toFun (u j), fun _ _ => funext (fun _ => φ.map_add _ _),
      fun _ _ => funext (fun _ => φ.map_smulK _ _), fun _ _ => funext (fun _ => φ.map_smulA _ _)⟩,
   ⟨fun u j => ψ.toFun (u j), fun _ _ => funext (fun _ => ψ.map_add _ _),
      fun _ _ => funext (fun _ => ψ.map_smulK _ _), fun _ _ => funext (fun _ => ψ.map_smulA _ _)⟩,
   fun u => funext (fun j => h (u j))⟩

theorem S_inj {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) :
    IsFinInjective (finPowMod (SS F G) 2) :=
  ⟨2, pow_summand _ (PsiH F G) (psi_phi F G) 2⟩

theorem EE_mem {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) (c : Fin 3) (hc : c ≠ 0) :
    (AL F G).mul (EE F G c) (EE F G 1) = EE F G c :=
  (memS F G _).2 (fun g => by simp [EE, DD, unpr_pr, Ne.symm hc])

theorem S_proj {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) :
    IsFinProjective (finPowMod (SS F G) 2) :=
  ideal_proj _ _ (EE_mem F G 1 (by decide)) 2


def EEj {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) (j : Fin 2) : Fin (m * 3) → K :=
  if j = 0 then EE F G 1 else EE F G 2

theorem EEj_mem {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) (j : Fin 2) :
    (AL F G).mul (EEj F G j) (EE F G 1) = EEj F G j := by
  unfold EEj; split
  · exact EE_mem F G 1 (by decide)
  · exact EE_mem F G 2 (by decide)

def iotaH {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) :
    AModHom (regMod (AL F G)) (finPowMod (SS F G) 2) where
  toFun x j := ⟨(AL F G).mul x (EEj F G j), by rw [(AL F G).mul_assoc, EEj_mem]⟩
  map_add x y := funext (fun j => Subtype.ext ((AL F G).add_mul _ _ _))
  map_smulK c x := funext (fun j => Subtype.ext ((AL F G).smul_mul _ _ _))
  map_smulA a x := funext (fun j => Subtype.ext ((AL F G).mul_assoc _ _ _))

theorem iota_inj {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) :
    Function.Injective (iotaH F G).toFun := by
  letI := crK F
  intro x x' h
  have h1 : (AL F G).mul x (EE F G 1) = (AL F G).mul x' (EE F G 1) := congrArg (fun w => (w 0).1) h
  have h2 : (AL F G).mul x (EE F G 2) = (AL F G).mul x' (EE F G 2) := congrArg (fun w => (w 1).1) h
  apply pext; intro g l
  have a1 := RE1 F G x g
  have a1' := RE1 F G x' g
  have a2 := RE2 F G x g
  have a2' := RE2 F G x' g
  have b11 := congrFun h1 (pr g 1)
  have b12 := congrFun h1 (pr g 2)
  have b21 := congrFun h2 (pr g 1)
  rw [a1.2.1, a1'.2.1] at b11
  rw [a1.2.2, a1'.2.2] at b12
  rw [a2.2.1, a2'.2.1] at b21
  fin_cases l <;> simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk]
  · rw [b21] at b11; exact add_right_cancel b11
  · exact b21
  · exact b12

def liftM {K : Type} (F : DiscreteField K) {m : Nat} (u v : Fin (m * 3) → K) : Fin (m * 3) → K :=
  unpr (fun k l => if l = 0 then F.add (u (pr k 1)) (F.neg (v (pr k 1))) else if l = 1 then v (pr k 1)
    else u (pr k 2))

theorem lift_ok {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) (u v : Fin (m * 3) → K)
    (hu : ∀ g, u (pr g 0) = F.zero) (hv : ∀ g, v (pr g 0) = F.zero)
    (hs : ∀ g, F.add (u (pr g 1)) (u (pr g 2)) = F.add (v (pr g 1)) (v (pr g 2))) :
    (AL F G).mul (liftM F u v) (EE F G 1) = u ∧ (AL F G).mul (liftM F u v) (EE F G 2) = v := by
  letI := crK F
  constructor <;> apply pext <;> intro g l
  · obtain ⟨a0, a1, a2⟩ := RE1 F G (liftM F u v) g
    fin_cases l <;> simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk]
    · rw [a0, hu]; rfl
    · rw [a1]; simp [liftM, unpr_pr, Fa, Fn]
    · rw [a2]; simp [liftM, unpr_pr]
  · obtain ⟨a0, a1, a2⟩ := RE2 F G (liftM F u v) g
    fin_cases l <;> simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk]
    · rw [a0, hv]; rfl
    · rw [a1]; simp [liftM, unpr_pr]
    · rw [a2]; simp [liftM, unpr_pr, Fa, Fn]
      have := hs g; simp only [Fa] at this
      linear_combination this


def ccE {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) : Fin (m * 3) → K :=
  fun z => F.add (EE F G 1 z) (F.neg (EE F G 2 z))

theorem inv_one_mul {m : Nat} (G : FinGroup m) (g : Fin m) : G.mul (G.inv G.one) g = g := by
  have : G.inv G.one = G.one := by
    have h := G.mul_left_inv G.one
    rw [G.mul_one] at h; exact h
  rw [this, G.one_mul]

theorem cc_mul {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) (y : Fin (m * 3) → K) (g : Fin m) :
    letI := crK F
    (AL F G).mul (ccE F G) y (pr g 0) = 0 ∧
    (AL F G).mul (ccE F G) y (pr g 1) = y (pr g 0) + y (pr g 1) + y (pr g 2) ∧
    (AL F G).mul (ccE F G) y (pr g 2) = -(y (pr g 0) + y (pr g 1) + y (pr g 2)) := by
  letI := crK F
  obtain ⟨h0, h1, h2⟩ := MF3 F G (ccE F G) y g
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; simp [ccE, EE, DD, unpr_pr, Fz, Fa, Fn]
  · rw [h1]; simp [ccE, EE, DD, unpr_pr, Fz, Fa, Fn, Fo, inv_one_mul]
  · rw [h2]; simp [ccE, EE, DD, unpr_pr, Fz, Fa, Fn, Fo, inv_one_mul]


theorem iota_ess {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) :
    IsEssentialMono (iotaH F G) := by
  letI := crK F
  refine ⟨iota_inj F G, fun x hx => ?_⟩
  have hu := (memS F G (x 0).1).1 (x 0).2
  have hv := (memS F G (x 1).1).1 (x 1).2
  by_cases hc : ∀ g, F.add ((x 0).1 (pr g 1)) ((x 0).1 (pr g 2)) = F.zero ∧
      F.add ((x 1).1 (pr g 1)) ((x 1).1 (pr g 2)) = F.zero
  · have hl := lift_ok F G (x 0).1 (x 1).1 hu hv (fun g => by rw [(hc g).1, (hc g).2])
    refine ⟨(AL F G).one, liftM F (x 0).1 (x 1).1, ?_, ?_⟩
    · funext j; apply Subtype.ext
      show (AL F G).mul (AL F G).one (x j).1 = (AL F G).mul _ (EEj F G j)
      rw [(AL F G).one_mul]
      fin_cases j
      · exact hl.1.symm
      · exact hl.2.symm
    · rw [(finPowMod (SS F G) 2).one_smulA]; exact hx
  · push_neg at hc
    obtain ⟨g, hg⟩ := hc
    have hcu := fun k => cc_mul F G (x 0).1 k
    have hcv := fun k => cc_mul F G (x 1).1 k
    have hl := lift_ok F G ((AL F G).mul (ccE F G) (x 0).1) ((AL F G).mul (ccE F G) (x 1).1)
      (fun k => (hcu k).1) (fun k => (hcv k).1)
      (fun k => by
        show (AL F G).mul (ccE F G) (x 0).1 (pr k 1) + (AL F G).mul (ccE F G) (x 0).1 (pr k 2) =
          (AL F G).mul (ccE F G) (x 1).1 (pr k 1) + (AL F G).mul (ccE F G) (x 1).1 (pr k 2)
        rw [(hcu k).2.1, (hcu k).2.2, (hcv k).2.1, (hcv k).2.2]; ring)
    refine ⟨ccE F G, liftM F ((AL F G).mul (ccE F G) (x 0).1) ((AL F G).mul (ccE F G) (x 1).1), ?_, ?_⟩
    · funext j; apply Subtype.ext
      show (AL F G).mul (ccE F G) (x j).1 = (AL F G).mul _ (EEj F G j)
      fin_cases j
      · exact hl.1.symm
      · exact hl.2.symm
    · intro h
      have e0 := congrArg (fun w => (w 0).1 (pr g 1)) h
      have e1 := congrArg (fun w => (w 1).1 (pr g 1)) h
      simp only at e0 e1
      change (AL F G).mul (ccE F G) (x 0).1 (pr g 1) = F.zero at e0
      change (AL F G).mul (ccE F G) (x 1).1 (pr g 1) = F.zero at e1
      rw [(hcu g).2.1, hu g] at e0
      rw [(hcv g).2.1, hv g] at e1
      simp only [Fz, Fa, zero_add] at e0 e1 hg
      by_cases h0 : (x 0).1 (pr g 1) + (x 0).1 (pr g 2) = 0
      · exact hg h0 e1
      · exact h0 e0

theorem four_qf3 {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) : IsQF3 (AL F G) :=
  ⟨finPowMod (SS F G) 2, iotaH F G, iota_ess F G, S_proj F G, S_inj F G⟩


def YW {K : Type} {m : Nat} (w : Fin 3 → K) : Fin (m * 3) → K := unpr (fun _ l => w l)

theorem xYW {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) (w : Fin 3 → K)
    (hw : F.add (F.add (w 0) (w 1)) (w 2) = F.zero) (x : Fin (m * 3) → K) :
    letI := crK F
    (AL F G).mul x (YW w) = fun z => (∑ h, x (pr h 0)) * YW w z := by
  letI := crK F
  simp only [Fa, Fz] at hw
  apply pext; intro g l
  obtain ⟨h0, h1, h2⟩ := MF3 F G x (YW w) g
  fin_cases l <;> simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk]
  · rw [h0]; simp [YW, unpr_pr, Finset.sum_mul]
  · rw [h1]; simp [YW, unpr_pr, Finset.sum_mul, hw]
  · rw [h2]; simp [YW, unpr_pr, Finset.sum_mul, hw]

theorem four_nf {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m) : ¬ IsFrobenius (AL F G) := by
  letI := crK F
  rintro ⟨Φ⟩
  set τ := Φ.toHom.toFun (AL F G).one with hτ
  have hΦ : ∀ y x, (Φ.toHom.toFun y).toFun x = τ.toFun ((AL F G).mul x y) := by
    intro y x
    have : Φ.toHom.toFun y = Φ.toHom.toFun ((regMod (AL F G)).smulA y (AL F G).one) := by
      rw [show (regMod (AL F G)).smulA y (AL F G).one = y from (AL F G).mul_one y]
    rw [this, Φ.toHom.map_smulA]
  have key : ∀ w : Fin 3 → K, F.add (F.add (w 0) (w 1)) (w 2) = F.zero →
      τ.toFun (YW w) = 0 → (YW w : Fin (m * 3) → K) = fun _ => F.zero := by
    intro w hw ht
    have h1 : Φ.toHom.toFun (YW w) = (dualMod (AL F G)).zero := by
      apply dual_ext; intro x
      rw [hΦ, xYW F G w hw x]
      show τ.toFun (fun i => F.mul _ (YW w i)) = F.zero
      rw [τ.map_smul, ht]; exact mul_zero _
    have h2 := Φ.left_inv (YW w)
    rw [h1, hom_zero] at h2
    exact h2.symm
  have hne : (1 : K) ≠ 0 := fun h => F.zero_ne_one h.symm
  let w1 : Fin 3 → K := fun l => if l = 1 then 1 else if l = 2 then -1 else 0
  let w2 : Fin 3 → K := fun l => if l = 0 then 1 else if l = 1 then -1 else 0
  have hw1 : F.add (F.add (w1 0) (w1 1)) (w1 2) = F.zero := by simp [w1, Fa, Fz]
  have hw2 : F.add (F.add (w2 0) (w2 1)) (w2 2) = F.zero := by simp [w2, Fa, Fz]
  by_cases ht1 : τ.toFun (YW w1) = 0
  · have := congrFun (key w1 hw1 ht1) (pr G.one 1)
    simp [YW, unpr_pr, w1] at this
    exact hne this
  · let w : Fin 3 → K := fun l => τ.toFun (YW w2) * w1 l + (-(τ.toFun (YW w1))) * w2 l
    have hw : F.add (F.add (w 0) (w 1)) (w 2) = F.zero := by simp [w, w1, w2, Fa, Fz]
    have hY : (YW w : Fin (m * 3) → K) = fun z => F.add (F.mul (τ.toFun (YW w2)) (YW w1 z))
        (F.mul (-(τ.toFun (YW w1))) (YW w2 z)) := by
      funext z; simp only [YW, unpr, w]; rfl
    have ht : τ.toFun (YW w) = 0 := by
      rw [hY, τ.map_add, τ.map_smul, τ.map_smul]
      simp only [Fa, Fm]; ring
    have := congrFun (key w hw ht) (pr G.one 0)
    simp only [YW, unpr_pr, w, w1, w2] at this
    simp [Fz] at this
    exact ht1 this


def G1 : FinGroup 1 where
  toFinMonoid := leftZeroMonoid 0
  inv x := x
  mul_left_inv _ := Subsingleton.elim _ _
  mul_right_inv _ := Subsingleton.elim _ _

theorem finMonoid_ext {c : Nat} (M N : FinMonoid c) (h1 : M.one = N.one) (h2 : M.mul = N.mul) : M = N := by
  cases M; cases N; simp only at h1 h2; subst h1; subst h2; rfl

theorem lz_eq : (prodMonoid G1.toFinMonoid (leftZeroMonoid 2) : FinMonoid 3) = leftZeroMonoid 2 :=
  finMonoid_ext _ _ (by decide) (by funext x y; revert x y; decide)

theorem five_b {K : Type} (F : DiscreteField K) :
    IsQF3 (monoidAlg F (leftZeroMonoid 2)) ∧ ¬ IsFrobenius (monoidAlg F (leftZeroMonoid 2)) := by
  have h1 := four_qf3 F G1
  have h2 := four_nf F G1
  unfold AL at h1 h2
  rw [lz_eq] at h1 h2
  exact ⟨h1, h2⟩


theorem mulLZ {K : Type} (F : DiscreteField K) (n : Nat) (a b : Fin (n + 1) → K) (z : Fin (n + 1)) :
    letI := crK F
    (monoidAlg F (leftZeroMonoid n)).mul a b z =
      a ⟨0, Nat.zero_lt_succ n⟩ * b z + (if z.val = 0 then 0 else a z * ∑ y, b y) := by
  letI := crK F
  rw [malg_mul]
  have h : ∀ x : Fin (n + 1), (∑ y, if (leftZeroMonoid n).mul x y = z then a x * b y else 0) =
      (if x = ⟨0, Nat.zero_lt_succ n⟩ then a ⟨0, Nat.zero_lt_succ n⟩ * b z else 0) +
      (if x = z then (if z.val = 0 then 0 else a z * ∑ y, b y) else 0) := by
    intro x
    simp only [leftZeroMonoid]
    by_cases hx : x.val = 0
    · have : x = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hx
      subst this
      by_cases hz : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = z
      · subst hz; simp
      · have : ¬ z.val = 0 := fun e => hz (Fin.ext e.symm)
        simp
        intro e; exfalso; apply this; rw [← e]; rfl
    · have : x ≠ ⟨0, Nat.zero_lt_succ n⟩ := fun e => hx (by rw [e])
      simp only [hx, ↓reduceIte, this]
      by_cases hxz : x = z
      · subst hxz; simp [hx, Finset.mul_sum]
      · simp [hxz]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]


theorem dexp {K : Type} (F : DiscreteField K) {d : Nat} (lam : DualElem F d) (x : Fin d → K) :
    letI := crK F
    lam.toFun x = ∑ u, x u * lam.toFun (delta F u) := by
  letI := crK F
  rw [dual_expand F lam x, finSum_eq]; rfl

theorem five_c {K : Type} (F : DiscreteField K) (n : Nat) (hn : 3 ≤ n)
    (f : AModHom (dualMod (monoidAlg F (leftZeroMonoid n))) (regMod (monoidAlg F (leftZeroMonoid n))))
    (lam : DualElem F (n + 1)) : f.toFun lam = (regMod (monoidAlg F (leftZeroMonoid n))).zero := by
  letI := crK F
  let A := monoidAlg F (leftZeroMonoid n)
  have hA : A = monoidAlg F (leftZeroMonoid n) := rfl
  let o : Fin (n + 1) := ⟨0, by omega⟩
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  let i2 : Fin (n + 1) := ⟨2, by omega⟩
  let i3 : Fin (n + 1) := ⟨3, by omega⟩
  have hsd : ∀ i : Fin (n + 1), ∑ y, delta F i y = 1 := by
    intro i; simp [delta, Fo, Fz]
  have he : ∀ (i : Fin (n + 1)), i.val ≠ 0 → ∀ w, A.mul (delta F i) w = fun z => if z = i then ∑ y, w y else 0 := by
    intro i hi w; funext z
    rw [hA, mulLZ]
    have : ¬ (0 : Fin (n + 1)) = i := fun e => hi (by rw [← e]; simp)
    by_cases hz : z = i
    · subst hz; simp [delta, hi, Fo, Fz, this]
    · have hz' : ¬ z = i := hz
      by_cases hz0 : z.val = 0
      · simp [delta, hz0, hz', Fo, Fz, this]
      · simp [delta, hz0, hz', Fo, Fz, this]
  have hxe : ∀ (i : Fin (n + 1)), i.val ≠ 0 → ∀ x u, A.mul x (delta F i) u =
      x o * (if u = i then 1 else 0) + (if u.val = 0 then 0 else x u) := by
    intro i hi x u
    rw [hA, mulLZ, hsd]
    simp [delta, Fo, Fz]; rfl
  have hsplit : ∀ (lam : DualElem F (n + 1)) x, lam.toFun x =
      x o * lam.toFun (delta F o) + ∑ u, (if u.val = 0 then 0 else x u) * lam.toFun (delta F u) := by
    intro lam x
    rw [dexp]
    have : ∀ u, x u * lam.toFun (delta F u) = (if u = o then x o * lam.toFun (delta F o) else 0) +
        (if u.val = 0 then 0 else x u) * lam.toFun (delta F u) := by
      intro u
      by_cases hu : u.val = 0
      · have hu' : u = o := Fin.ext hu
        rw [if_pos hu', if_pos hu, hu']; ring
      · have : u ≠ o := fun e => hu (by rw [e])
        simp [hu, this]
    rw [Finset.sum_congr rfl (fun u _ => this u)]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hlam : ∀ (lam : DualElem F (n + 1)) (i : Fin (n + 1)), i.val ≠ 0 → ∀ x,
      lam.toFun (A.mul x (delta F i)) = x o * lam.toFun (delta F i) +
        ∑ u, (if u.val = 0 then 0 else x u) * lam.toFun (delta F u) := by
    intro lam i hi x
    rw [dexp]
    simp only [hxe i hi, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, mul_assoc]
    simp [Finset.mul_sum]
  let eps0 : DualElem F (n + 1) := ⟨fun x => x o, fun _ _ => rfl, fun _ _ => rfl⟩
  let mu : DualElem F (n + 1) := ⟨fun x => x i1, fun _ _ => rfl, fun _ _ => rfl⟩
  have h1 : i1.val ≠ 0 := by simp [i1]
  have h2 : i2.val ≠ 0 := by simp [i2]
  have h3 : i3.val ≠ 0 := by simp [i3]
  have E1 : (dualMod A).smulA (delta F i1) mu = (dualMod A).add ((dualMod A).smulA (delta F i2) mu) eps0 := by
    apply dual_ext; intro x
    show A.mul x (delta F i1) i1 = A.mul x (delta F i2) i1 + x o
    rw [hxe i1 h1, hxe i2 h2]
    simp [i1, i2]; ring
  have E2 : (dualMod A).smulA (delta F i2) mu = (dualMod A).smulA (delta F i3) mu := by
    apply dual_ext; intro x
    show A.mul x (delta F i2) i1 = A.mul x (delta F i3) i1
    rw [hxe i2 h2, hxe i3 h3]
    simp [i1, i2, i3]
  have hs : ∑ y, f.toFun mu y = 0 := by
    have := congrArg f.toFun E2
    rw [f.map_smulA, f.map_smulA] at this
    have := congrFun this i2
    change A.mul (delta F i2) (f.toFun mu) i2 = A.mul (delta F i3) (f.toFun mu) i2 at this
    rw [he i2 h2, he i3 h3] at this
    simpa [i2, i3] using this
  have hf0 : ∀ z, f.toFun eps0 z = 0 := by
    intro z
    have := congrArg f.toFun E1
    rw [f.map_add, f.map_smulA, f.map_smulA] at this
    have := congrFun this z
    change A.mul (delta F i1) (f.toFun mu) z = A.mul (delta F i2) (f.toFun mu) z + f.toFun eps0 z at this
    rw [he i1 h1, he i2 h2, hs] at this
    simp at this; exact this.symm
  have hsw : ∑ y, f.toFun lam y = 0 := by
    have E3 : (dualMod A).smulA (delta F i1) lam = (dualMod A).add ((dualMod A).smulA (delta F i2) lam)
        ((dualMod A).smulK (lam.toFun (delta F i1) - lam.toFun (delta F i2)) eps0) := by
      apply dual_ext; intro x
      show lam.toFun (A.mul x (delta F i1)) = lam.toFun (A.mul x (delta F i2)) +
        (lam.toFun (delta F i1) - lam.toFun (delta F i2)) * x o
      rw [hlam lam i1 h1, hlam lam i2 h2]; ring
    have := congrArg f.toFun E3
    rw [f.map_add, f.map_smulA, f.map_smulA, f.map_smulK] at this
    have := congrFun this i1
    change A.mul (delta F i1) (f.toFun lam) i1 = A.mul (delta F i2) (f.toFun lam) i1 +
      (lam.toFun (delta F i1) - lam.toFun (delta F i2)) * f.toFun eps0 i1 at this
    rw [he i1 h1, he i2 h2, hf0] at this
    simpa [i1, i2] using this
  have E4 : lam = (dualMod A).add ((dualMod A).smulA (delta F i1) lam)
      ((dualMod A).smulK (lam.toFun (delta F o) - lam.toFun (delta F i1)) eps0) := by
    apply dual_ext; intro x
    show lam.toFun x = lam.toFun (A.mul x (delta F i1)) +
      (lam.toFun (delta F o) - lam.toFun (delta F i1)) * x o
    rw [hlam lam i1 h1, hsplit lam x]; ring
  have := congrArg f.toFun E4
  rw [f.map_add, f.map_smulA, f.map_smulK] at this
  funext z
  have hz := congrFun this z
  change f.toFun lam z = A.mul (delta F i1) (f.toFun lam) z +
      (lam.toFun (delta F o) - lam.toFun (delta F i1)) * f.toFun eps0 z at hz
  rw [he i1 h1, hsw, hf0] at hz
  simp at hz; exact hz


theorem frob_of_inv {K : Type} {F : DiscreteField K} {d : Nat} (A : FinDimAlg F d)
    (Φ : AModHom (regMod A) (dualMod A)) (ψ : DualElem F d → (Fin d → K))
    (h1 : ∀ y, ψ (Φ.toFun y) = y) (h2 : ∀ lam, Φ.toFun (ψ lam) = lam) : IsFrobenius A := by
  let Ψ : AModHom (dualMod A) (regMod A) :=
    { toFun := ψ
      map_add := fun lam mu => by
        have e : (dualMod A).add lam mu = Φ.toFun ((regMod A).add (ψ lam) (ψ mu)) := by
          rw [Φ.map_add, h2, h2]
        rw [e, h1]
      map_smulK := fun c lam => by
        have e : (dualMod A).smulK c lam = Φ.toFun ((regMod A).smulK c (ψ lam)) := by
          rw [Φ.map_smulK, h2]
        rw [e, h1]
      map_smulA := fun a lam => by
        have e1 : (dualMod A).smulA a lam = Φ.toFun ((regMod A).smulA a (ψ lam)) := by
          rw [Φ.map_smulA, h2]
        rw [e1, h1] }
  exact ⟨{ toHom := Φ, invHom := Ψ, left_inv := h1, right_inv := h2 }⟩

theorem five_a1 {K : Type} (F : DiscreteField K) : IsFrobenius (monoidAlg F (leftZeroMonoid 1)) := by
  letI := crK F
  refine frob_of_inv _ (frobPhi F _ 1) (fun lam z => if z = 0 then lam.toFun (delta F 1) - lam.toFun (delta F 0)
    else lam.toFun (delta F 0)) ?_ ?_
  · intro y; funext z
    have hP : ∀ x, ((frobPhi F (monoidAlg F (leftZeroMonoid 1)) 1).toFun y).toFun x =
        (monoidAlg F (leftZeroMonoid 1)).mul x y 1 := fun _ => rfl
    simp only [hP, mulLZ]
    fin_cases z <;> simp [delta, Fo, Fz, Fin.sum_univ_two] <;> ring
  · intro lam
    apply dual_ext; intro x
    show (monoidAlg F (leftZeroMonoid 1)).mul x _ 1 = _
    rw [mulLZ, dexp F lam x]
    simp [Fin.sum_univ_two]

theorem five_a {K : Type} (F : DiscreteField K) (n : Nat) (hn : n ≤ 1) :
    IsFrobenius (monoidAlg F (leftZeroMonoid n)) ∧ IsQF3 (monoidAlg F (leftZeroMonoid n)) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
  · exact part2b F G1
  · exact ⟨five_a1 F, frob_qf3 F _ (five_a1 F)⟩


theorem lz_one_ne {K : Type} (F : DiscreteField K) (n : Nat) :
    (monoidAlg F (leftZeroMonoid n)).one ≠ (regMod (monoidAlg F (leftZeroMonoid n))).zero := by
  intro h
  have := congrFun h ⟨0, Nat.zero_lt_succ n⟩
  simp [monoidAlg, leftZeroMonoid] at this
  exact F.zero_ne_one this.symm

theorem five_c2 {K : Type} (F : DiscreteField K) (n : Nat) (hn : 3 ≤ n) :
    ¬ IsQF3 (monoidAlg F (leftZeroMonoid n)) ∧ ¬ IsFrobenius (monoidAlg F (leftZeroMonoid n)) := by
  constructor
  · intro hQ
    apply lz_one_ne F n
    refine part3 F _ hQ _ (fun f lam => ?_)
    rw [five_c F n hn f lam]
    exact (monoidAlg F (leftZeroMonoid n)).one_mul _
  · rintro ⟨Φ⟩
    apply lz_one_ne F n
    have := Φ.left_inv (monoidAlg F (leftZeroMonoid n)).one
    rw [five_c F n hn Φ.invHom] at this
    exact this.symm

end OMA.X282393

theorem OMA.solution : type_of% @OMA.S_mo_282393.main :=
  ⟨OMA.X282393.part1a, OMA.X282393.part1b, fun F _ A h => OMA.X282393.frob_qf3 F A h,
   OMA.X282393.part2b, OMA.X282393.part3,
   fun F _ G => ⟨OMA.X282393.four_qf3 F G, OMA.X282393.four_nf F G⟩,
   fun F n => ⟨OMA.X282393.five_a F n, fun h => by subst h; exact OMA.X282393.five_b F,
     fun h => ⟨OMA.X282393.five_c F n h, OMA.X282393.five_c2 F n h⟩⟩,
   ⟨(OMA.X282393.five_a fieldF2 1 le_rfl).1, (OMA.X282393.five_a fieldF2 1 le_rfl).2,
    (OMA.X282393.five_b fieldF2).1, (OMA.X282393.five_b fieldF2).2,
    OMA.X282393.four_qf3 fieldF2 groupC2, OMA.X282393.four_nf fieldF2 groupC2,
    (OMA.X282393.five_c2 fieldF2 3 le_rfl).1, (OMA.X282393.five_c2 fieldF2 3 le_rfl).2⟩⟩

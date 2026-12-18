import OMAStatements.S_mo_251484

namespace OMA.P_mo_251484

open OMA.S_mo_251484

/-! ### Section 1: Basic `FinGroup`, `NormalSubgroup`, and `CharRing` Lemmas -/

private lemma mul_right_inv (G : FinGroup) (a : Fin G.n) :
    G.mul a (G.inv a) = G.one := by
  have h1 : G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a) = G.mul (G.inv (G.inv a)) G.one :=
    congrArg (G.mul (G.inv (G.inv a))) (G.mul_left_inv a)
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one] at h1
  have h2 := G.mul_left_inv (G.inv a)
  rw [← h1] at h2
  exact h2

private lemma inv_inv (G : FinGroup) (a : Fin G.n) : G.inv (G.inv a) = a := by
  have h1 : G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a) = G.mul (G.inv (G.inv a)) G.one :=
    congrArg (G.mul (G.inv (G.inv a))) (G.mul_left_inv a)
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one] at h1
  exact h1.symm

private lemma inv_mul (G : FinGroup) (a b : Fin G.n) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h1 : G.mul (G.inv (G.mul a b)) (G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a))) =
      G.mul (G.inv (G.mul a b)) G.one := by
    congr 1
    rw [G.mul_assoc, ← G.mul_assoc b (G.inv b), mul_right_inv, G.one_mul, mul_right_inv]
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one] at h1
  exact h1.symm

private lemma findFinAux_spec {k : Nat} (p : Fin k → Bool) (fallback : Fin k) :
    ∀ (i : Nat) (hi : i ≤ k),
      (∃ a : Fin k, a.val < i ∧ p a = true) → p (findFinAux p fallback i hi) = true
  | 0, _, ⟨_, hlt, _⟩ => (Nat.not_lt_zero _ hlt).elim
  | i + 1, hi, ⟨a, hlt, ha⟩ => by
    simp only [findFinAux]
    by_cases hp : p ⟨i, hi⟩ = true
    · simp only [hp, ↓reduceIte]
    · simp only [hp]
      have hne : a.val ≠ i := fun heq => hp (by
        have hfin : (⟨i, hi⟩ : Fin k) = a := Fin.ext heq.symm
        rw [hfin]; exact ha)
      exact findFinAux_spec p fallback i (Nat.le_of_lt hi) ⟨a, by omega, ha⟩

private lemma incl_preimageN (G : FinGroup) (N : NormalSubgroup G) (g : Fin G.n)
    (hg : N.mem g = true) : N.incl (preimageN G N g) = g := by
  rcases (N.mem_iff g).mp hg with ⟨a, rfl⟩
  have h := findFinAux_spec (fun b : Fin N.m => decide (N.incl b = N.incl a))
    ⟨0, N.pos⟩ N.m (Nat.le_refl N.m) ⟨a, a.isLt, decide_eq_true rfl⟩
  exact of_decide_eq_true h

private lemma preimageN_incl (G : FinGroup) (N : NormalSubgroup G) (a : Fin N.m) :
    preimageN G N (N.incl a) = a :=
  N.incl_inj _ _ (incl_preimageN G N (N.incl a) ((N.mem_iff _).mpr ⟨a, rfl⟩))

private lemma conjN_mem (G : FinGroup) (N : NormalSubgroup G) (g : Fin G.n) (a : Fin N.m) :
    N.mem (G.mul (G.mul (G.inv g) (N.incl a)) g) = true := by
  have h := N.normal (G.inv g) (N.incl a) ((N.mem_iff _).mpr ⟨a, rfl⟩)
  rwa [inv_inv] at h

private lemma incl_conjN (G : FinGroup) (N : NormalSubgroup G) (g : Fin G.n) (a : Fin N.m) :
    N.incl (conjN G N g a) = G.mul (G.mul (G.inv g) (N.incl a)) g :=
  incl_preimageN G N _ (conjN_mem G N g a)

private lemma conjN_inv_left (G : FinGroup) (N : NormalSubgroup G) (g : Fin G.n) (a : Fin N.m) :
    conjN G N (G.inv g) (conjN G N g a) = a := by
  apply N.incl_inj
  rw [incl_conjN, incl_conjN, inv_inv]
  simp only [G.mul_assoc]
  rw [mul_right_inv, G.mul_one, ← G.mul_assoc g (G.inv g), mul_right_inv, G.one_mul]

private lemma conjN_inv_right (G : FinGroup) (N : NormalSubgroup G) (g : Fin G.n) (a : Fin N.m) :
    conjN G N g (conjN G N (G.inv g) a) = a := by
  have h := conjN_inv_left G N (G.inv g) a
  rwa [inv_inv] at h

/-! ### Basic `CharRing` Lemmas -/

private lemma add_zero (R : CharRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private lemma add_right_neg (R : CharRing) (a : R.Carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private lemma add_left_cancel (R : CharRing) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private lemma right_distrib (R : CharRing) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private lemma mul_one (R : CharRing) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private lemma zero_mul (R : CharRing) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  have h := right_distrib R R.zero R.zero a
  rw [R.zero_add] at h
  have h2 : R.add (R.mul R.zero a) R.zero = R.add (R.mul R.zero a) (R.mul R.zero a) := by
    rw [add_zero]; exact h
  exact (add_left_cancel R h2).symm

private lemma mul_zero (R : CharRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  rw [R.mul_comm]; exact zero_mul R a

private lemma conj_zero (R : CharRing) : R.conj R.zero = R.zero := by
  have h := R.conj_add R.zero R.zero
  rw [R.zero_add] at h
  have h2 : R.add (R.conj R.zero) R.zero = R.add (R.conj R.zero) (R.conj R.zero) := by
    rw [add_zero]; exact h
  exact (add_left_cancel R h2).symm

private lemma natCast_eq_rec (R : CharRing) :
    ∀ k : Nat, natCast R k = Nat.rec R.zero (fun _ acc => R.add acc R.one) k
  | 0 => rfl
  | k + 1 => congrArg (fun x => R.add x R.one) (natCast_eq_rec R k)

private lemma natCast_cancel (R : CharRing) {k : Nat} (hk : 0 < k) {a b : R.Carrier}
    (h : R.mul (natCast R k) a = R.mul (natCast R k) b) : a = b := by
  rw [natCast_eq_rec] at h
  exact R.nat_pos_cancel k a b hk h

private lemma natCast_add (R : CharRing) (a b : Nat) :
    natCast R (a + b) = R.add (natCast R a) (natCast R b) := by
  induction b with
  | zero => exact (add_zero R _).symm
  | succ b ih =>
    change R.add (natCast R (a + b)) R.one = R.add (natCast R a) (R.add (natCast R b) R.one)
    rw [ih, R.add_assoc]

private lemma natCast_mul (R : CharRing) (a b : Nat) :
    natCast R (a * b) = R.mul (natCast R a) (natCast R b) := by
  induction b with
  | zero => exact (mul_zero R _).symm
  | succ b ih =>
    rw [Nat.mul_succ, natCast_add, ih, natCast, R.left_distrib, mul_one]

private lemma conj_natCast (R : CharRing) : ∀ k : Nat, R.conj (natCast R k) = natCast R k
  | 0 => conj_zero R
  | k + 1 => by simp only [natCast, R.conj_add, R.conj_one, conj_natCast R k]

private lemma natCast_ne_zero (R : CharRing) {k : Nat} (hk : 0 < k) :
    natCast R k ≠ R.zero := by
  intro h
  have h1 : R.mul (natCast R k) R.one = R.mul (natCast R k) R.zero := by
    rw [mul_one, mul_zero, h]
  exact R.one_ne_zero (natCast_cancel R hk h1)

private lemma natCast_inj (R : CharRing) {a b : Nat} (h : natCast R a = natCast R b) : a = b := by
  by_cases hlt : a < b
  · exfalso
    have hsub : b = a + (b - a) := by omega
    rw [hsub, natCast_add] at h
    have h0 : R.zero = natCast R (b - a) := add_left_cancel R (by rw [add_zero]; exact h)
    exact natCast_ne_zero R (by omega) h0.symm
  · by_cases hgt : b < a
    · exfalso
      have hsub : a = b + (a - b) := by omega
      rw [hsub, natCast_add] at h
      have h0 : natCast R (a - b) = R.zero := add_left_cancel R (by rw [add_zero]; exact h)
      exact natCast_ne_zero R (by omega) h0
    · omega

/-! ### Finite Sum Lemmas (`finSum`) -/

private lemma finSum_zero (R : CharRing) {k : Nat} (f : Fin k → R.Carrier)
    (hf : ∀ i, f i = R.zero) : finSum R f = R.zero := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => hf i.castSucc), hf (Fin.last m), R.zero_add]

private lemma finSum_add (R : CharRing) {k : Nat} (f g : Fin k → R.Carrier) :
    finSum R (fun i => R.add (f i) (g i)) = R.add (finSum R f) (finSum R g) := by
  induction k with
  | zero => exact (R.zero_add R.zero).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [R.add_assoc, ← R.add_assoc (finSum R (fun i => g i.castSucc)),
        R.add_comm (finSum R (fun i => g i.castSucc)), R.add_assoc, R.add_assoc]

private lemma finSum_mul_left (R : CharRing) {k : Nat} (c : R.Carrier) (f : Fin k → R.Carrier) :
    finSum R (fun i => R.mul c (f i)) = R.mul c (finSum R f) := by
  induction k with
  | zero => exact (mul_zero R c).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), R.left_distrib]

private lemma finSum_mul_right (R : CharRing) {k : Nat} (f : Fin k → R.Carrier) (c : R.Carrier) :
    finSum R (fun i => R.mul (f i) c) = R.mul (finSum R f) c := by
  induction k with
  | zero => exact (zero_mul R c).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), right_distrib]

private lemma finSum_conj (R : CharRing) {k : Nat} (f : Fin k → R.Carrier) :
    R.conj (finSum R f) = finSum R (fun i => R.conj (f i)) := by
  induction k with
  | zero => exact conj_zero R
  | succ m ih =>
    simp only [finSum, R.conj_add, ih (fun i => f i.castSucc)]

private lemma finSum_const (R : CharRing) :
    ∀ {k : Nat} (c : R.Carrier), finSum R (fun _ : Fin k => c) = R.mul (natCast R k) c
  | 0, c => (zero_mul R c).symm
  | m + 1, c => by
    simp only [finSum, natCast]
    rw [finSum_const R c, right_distrib, R.one_mul]

private lemma finSum_natCast (R : CharRing) :
    ∀ {k : Nat} (f : Fin k → Nat),
      ∃ s : Nat, finSum R (fun i => natCast R (f i)) = natCast R s ∧
        ∀ i, f i ≤ s
  | 0, _ => ⟨0, rfl, fun i => Fin.elim0 i⟩
  | m + 1, f => by
    rcases finSum_natCast R (fun i : Fin m => f i.castSucc) with ⟨s, hs, hle⟩
    refine ⟨s + f (Fin.last m), ?_, fun i => ?_⟩
    · simp only [finSum, hs, natCast_add]
    · by_cases heq : i = Fin.last m
      · subst heq; omega
      · have hlt : i.val < m := by
          have := i.isLt; have : i.val ≠ m := fun h => heq (Fin.ext h); omega
        have hi : (⟨i.val, hlt⟩ : Fin m).castSucc = i := Fin.ext rfl
        have := hle ⟨i.val, hlt⟩
        rw [hi] at this
        omega

private lemma finSum_swap (R : CharRing) {m n : Nat} (f : Fin m → Fin n → R.Carrier) :
    finSum R (fun i => finSum R (fun j => f i j)) =
    finSum R (fun j => finSum R (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero R _ (fun _ => rfl)).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

private lemma finSum_single (R : CharRing) :
    ∀ {k : Nat} (j : Fin k) (f : Fin k → R.Carrier),
      (∀ i, i ≠ j → f i = R.zero) → finSum R f = f j
  | 0, j, _, _ => Fin.elim0 j
  | m + 1, j, f, hf => by
    simp only [finSum]
    by_cases hlast : j = Fin.last m
    · subst hlast
      rw [finSum_zero R (fun i : Fin m => f i.castSucc) (fun i =>
        hf i.castSucc (fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h))), R.zero_add]
    · have hjlt : j.val < m := by
        have := j.isLt; have : j.val ≠ m := fun h => hlast (Fin.ext h); omega
      let j' : Fin m := ⟨j.val, hjlt⟩
      have hj_eq : j'.castSucc = j := Fin.ext rfl
      rw [hf (Fin.last m) (fun h => hlast h.symm), add_zero]
      rw [finSum_single R j' (fun i : Fin m => f i.castSucc) (fun i hi =>
        hf i.castSucc (fun h => hi (Fin.ext (congrArg (Fin.val : Fin (m + 1) → Nat) h))))]
      rw [hj_eq]

private def mySuccAbove {n : Nat} (k : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < k.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

private lemma mySuccAbove_ne {n : Nat} (k : Fin (n + 1)) (i : Fin n) :
    mySuccAbove k i ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  simp only [mySuccAbove] at hv
  split at hv <;> simp only at hv <;> omega

private lemma mySuccAbove_inj {n : Nat} (k : Fin (n + 1)) {i j : Fin n}
    (h : mySuccAbove k i = mySuccAbove k j) : i = j := by
  have hv := congrArg Fin.val h
  simp only [mySuccAbove] at hv
  split at hv <;> split at hv <;> simp only at hv <;> apply Fin.ext <;> omega

private lemma finSum_extract (R : CharRing) :
    ∀ {n : Nat} (f : Fin (n + 1) → R.Carrier) (k : Fin (n + 1)),
      finSum R f = R.add (f k) (finSum R (fun i : Fin n => f (mySuccAbove k i)))
  | 0, f, k => by
    have hk : k = Fin.last 0 := Fin.ext (by omega)
    subst hk
    simp only [finSum, R.zero_add, add_zero]
  | m + 1, f, k => by
    by_cases hlast : k = Fin.last (m + 1)
    · subst hlast
      rw [finSum, R.add_comm]
      congr 1
      have hfun : (fun i : Fin (m + 1) => f (mySuccAbove (Fin.last (m + 1)) i)) =
          (fun i : Fin (m + 1) => f i.castSucc) := by
        funext i; congr 1; apply Fin.ext
        have hi : i.val < m + 1 := i.isLt
        simp only [mySuccAbove, Fin.last, Fin.castSucc, hi, ↓reduceDIte]; rfl
      rw [hfun]
    · have hklt : k.val < m + 1 := by
        have := k.isLt; have : k.val ≠ m + 1 := fun h => hlast (Fin.ext h); omega
      let k' : Fin (m + 1) := ⟨k.val, hklt⟩
      have hk_eq : k = k'.castSucc := Fin.ext rfl
      have ih := finSum_extract R (fun i : Fin (m + 1) => f i.castSucc) k'
      rw [finSum, ih, R.add_assoc, ← hk_eq]
      congr 1
      rw [finSum]
      have hlast_eq : f (mySuccAbove k (Fin.last m)) = f (Fin.last (m + 1)) := by
        congr 1; apply Fin.ext; simp only [mySuccAbove, Fin.last]; split <;> simp only <;> omega
      have hcast_eq : (fun i : Fin m => f (mySuccAbove k i.castSucc)) =
          (fun i : Fin m => f (mySuccAbove k' i).castSucc) := by
        funext i; congr 1; apply Fin.ext
        simp only [mySuccAbove, Fin.castSucc, k']
        split <;> split <;> simp only [Fin.val_castAdd] at * <;> omega
      rw [hcast_eq, hlast_eq]

private lemma finSum_perm (R : CharRing) :
    ∀ {n : Nat} (f : Fin n → R.Carrier) (σ : Fin n → Fin n),
      (∀ y, ∃ x, σ x = y) → (∀ x y, σ x = σ y → x = y) →
      finSum R (fun i => f (σ i)) = finSum R f
  | 0, _, _, _, _ => rfl
  | m + 1, f, σ, hbij, hinj => by
    let k := σ (Fin.last m)
    rw [finSum_extract R f k]
    simp only [finSum]
    rw [R.add_comm]
    congr 1
    have hne : ∀ i : Fin m, σ i.castSucc ≠ k := by
      intro i h
      have := hinj i.castSucc (Fin.last m) h
      have hlt : i.castSucc.val < (Fin.last m).val := i.isLt
      rw [this] at hlt
      exact Nat.lt_irrefl _ hlt
    let τ : Fin m → Fin m := fun i =>
      if h : (σ i.castSucc).val < k.val then ⟨(σ i.castSucc).val, by omega⟩
      else ⟨(σ i.castSucc).val - 1, by
        have h1 := (σ i.castSucc).isLt
        have h2 : (σ i.castSucc).val ≠ k.val := fun heq => hne i (Fin.ext heq)
        omega⟩
    have hτ_spec : ∀ i : Fin m, mySuccAbove k (τ i) = σ i.castSucc := by
      intro i; apply Fin.ext; simp only [mySuccAbove, τ]
      by_cases h : (σ i.castSucc).val < k.val
      · simp only [h, ↓reduceDIte]
      · simp only [h, ↓reduceDIte]
        have h2 : (σ i.castSucc).val ≠ k.val := fun heq => hne i (Fin.ext heq)
        have hnotlt : ¬ (σ i.castSucc).val - 1 < k.val := by omega
        simp only [hnotlt, ↓reduceDIte]; omega
    have hτ_inj : ∀ i j : Fin m, τ i = τ j → i = j := by
      intro i j hij
      have h1 : σ i.castSucc = σ j.castSucc := by rw [← hτ_spec i, ← hτ_spec j, hij]
      exact Fin.ext (show i.val = j.val from congrArg (Fin.val : Fin (m + 1) → Nat) (hinj i.castSucc j.castSucc h1))
    have hτ_surj : ∀ j : Fin m, ∃ i : Fin m, τ i = j := by
      intro j
      rcases hbij (mySuccAbove k j) with ⟨x, hx⟩
      have hxne : x ≠ Fin.last m := fun h => by subst h; exact (mySuccAbove_ne k j) hx.symm
      have hxlt : x.val < m := by
        have := x.isLt; have : x.val ≠ m := fun h => hxne (Fin.ext h); omega
      refine ⟨⟨x.val, hxlt⟩, ?_⟩
      have hx_eq : (⟨x.val, hxlt⟩ : Fin m).castSucc = x := Fin.ext rfl
      exact mySuccAbove_inj k (by rw [hτ_spec, hx_eq, hx])
    have hfun : (fun i : Fin m => f (σ i.castSucc)) =
        (fun i : Fin m => (fun j : Fin m => f (mySuccAbove k j)) (τ i)) := by
      funext i; dsimp only; rw [hτ_spec]
    rw [hfun]
    exact finSum_perm R (fun j : Fin m => f (mySuccAbove k j)) τ hτ_surj hτ_inj

/-! ### Part 1: Deligne-Lusztig Equivariance ⇒ `G`-Invariance -/

private lemma scaledInnerN_conj (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (g : Fin G.n) (f h : Fin N.m → R.Carrier) :
    scaledInnerN G N R (conjFuncN G N R g f) (conjFuncN G N R g h) =
    scaledInnerN G N R f h := by
  dsimp only [scaledInnerN, conjFuncN]
  exact finSum_perm R (fun a => R.mul (f a) (R.conj (h a))) (conjN G N g)
    (fun b => ⟨conjN G N (G.inv g) b, conjN_inv_right G N g b⟩)
    (fun a b hab => by
      have := congrArg (conjN G N (G.inv g)) hab
      rwa [conjN_inv_left, conjN_inv_left] at this)

private lemma part1_dl_equivariance (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (TN : NormalIrrTable G N R) (Idx : Type)
    (act : Fin G.n → Idx → Idx) (fam : Idx → Fin N.m → R.Carrier)
    (heq : ∀ g t a, conjFuncN G N R g (fam t) a = fam (act g t) a) :
    IsGInvariant G N R TN (UnipotentFromFamily G N R TN fam) := by
  intro g j ⟨t, ht⟩
  refine ⟨act g t, ?_⟩
  have h1 : scaledInnerN G N R (TN.theta (TN.conjIdx g j)) (fam (act g t)) =
      scaledInnerN G N R (conjFuncN G N R g (TN.theta j)) (conjFuncN G N R g (fam t)) := by
    dsimp only [scaledInnerN]
    congr 1; funext a
    rw [TN.conj_eq g j a, heq g t a]
  rw [h1, scaledInnerN_conj]
  exact ht

/-! ### Part 2: Frobenius Reciprocity and Clifford's Orbit Theorem -/

/-- Sum over `G` of a function supported on `N` equals the sum over `N`. -/
private lemma finSum_extZeroN (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (f : Fin N.m → R.Carrier) :
    finSum R (fun g : Fin G.n => extZeroN G N R f g) = finSum R f := by
  -- Use double sum: `∑_{g ∈ G} ∑_{a ∈ N} (if N.incl a = g then f a else 0)`!
  have h1 : ∀ g : Fin G.n,
      extZeroN G N R f g = finSum R (fun a : Fin N.m => if N.incl a = g then f a else R.zero) := by
    intro g
    dsimp only [extZeroN]
    cases hmem : N.mem g
    · symm
      apply finSum_zero
      intro a
      have hne : N.incl a ≠ g := fun heq => by
        have := (N.mem_iff g).mpr ⟨a, heq⟩
        rw [hmem] at this; exact Bool.noConfusion this
      simp only [hne, ↓reduceIte]
    · have ha := incl_preimageN G N g hmem
      symm
      rw [finSum_single R (preimageN G N g) _ (fun a hne => by
        have hne' : N.incl a ≠ g := fun heq => hne (N.incl_inj _ _ (heq.trans ha.symm))
        simp only [hne', ↓reduceIte])]
      simp only [ha, ↓reduceIte]
  have h2 : (fun g : Fin G.n => extZeroN G N R f g) =
      (fun g : Fin G.n => finSum R (fun a : Fin N.m => if N.incl a = g then f a else R.zero)) :=
    funext h1
  rw [h2, finSum_swap]
  congr 1; funext a
  rw [finSum_single R (N.incl a) _ (fun g hne => by
    have hne' : N.incl a ≠ g := fun h => hne h.symm
    simp only [hne', ↓reduceIte])]
  simp only [↓reduceIte]

private lemma scaledInnerN_resFunc (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (TG : IrrTable G R) (TN : NormalIrrTable G N R) (C : ResIndCompat G N R TG TN)
    (i : Fin TG.r) (j : Fin TN.r) :
    scaledInnerN G N R (resFunc G N R (TG.chi i)) (TN.theta j) =
    R.mul (natCast R (C.resMult i j)) (natCast R N.m) := by
  dsimp only [scaledInnerN]
  have hfun : (fun a : Fin N.m => R.mul (resFunc G N R (TG.chi i) a) (R.conj (TN.theta j a))) =
      (fun a : Fin N.m => finSum R (fun k : Fin TN.r =>
        R.mul (natCast R (C.resMult i k)) (R.mul (TN.theta k a) (R.conj (TN.theta j a))))) := by
    funext a
    rw [C.res_decomp i a, ← finSum_mul_right]
    congr 1; funext k
    rw [R.mul_assoc]
  rw [hfun, finSum_swap]
  have hterm : ∀ k : Fin TN.r,
      finSum R (fun a : Fin N.m => R.mul (natCast R (C.resMult i k)) (R.mul (TN.theta k a) (R.conj (TN.theta j a)))) =
      R.mul (natCast R (C.resMult i k)) (if k = j then natCast R N.m else R.zero) := by
    intro k
    rw [finSum_mul_left]
    exact congrArg (R.mul _) (TN.ortho k j)
  rw [show (fun k => finSum R (fun a => R.mul (natCast R (C.resMult i k)) (R.mul (TN.theta k a) (R.conj (TN.theta j a))))) =
      (fun k => R.mul (natCast R (C.resMult i k)) (if k = j then natCast R N.m else R.zero)) from funext hterm]
  rw [finSum_single R j _ (fun k hne => by simp only [hne, ↓reduceIte, mul_zero])]
  simp only [↓reduceIte]

private lemma scaledInnerN_theta_resFunc (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (TG : IrrTable G R) (TN : NormalIrrTable G N R) (C : ResIndCompat G N R TG TN)
    (j : Fin TN.r) (i : Fin TG.r) :
    scaledInnerN G N R (TN.theta j) (resFunc G N R (TG.chi i)) =
    R.mul (natCast R (C.resMult i j)) (natCast R N.m) := by
  have hconj : scaledInnerN G N R (TN.theta j) (resFunc G N R (TG.chi i)) =
      R.conj (scaledInnerN G N R (resFunc G N R (TG.chi i)) (TN.theta j)) := by
    dsimp only [scaledInnerN]
    rw [finSum_conj]
    congr 1; funext a
    rw [R.conj_mul, R.conj_conj, R.mul_comm]
  rw [hconj, scaledInnerN_resFunc G N R TG TN C i j, R.conj_mul, conj_natCast, conj_natCast]

private lemma part2a_frobenius (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (TG : IrrTable G R) (TN : NormalIrrTable G N R) (C : ResIndCompat G N R TG TN)
    (j : Fin TN.r) (i : Fin TG.r) :
    C.indMult j i = C.resMult i j := by
  -- Way 1: via `C.ind_decomp` and `TG.ortho`
  have hway1 : scaledInner G R (scaledInd G N R (TN.theta j)) (TG.chi i) =
      R.mul (natCast R N.m) (R.mul (natCast R (C.indMult j i)) (natCast R G.n)) := by
    dsimp only [scaledInner]
    have hfun : (fun g : Fin G.n => R.mul (scaledInd G N R (TN.theta j) g) (R.conj (TG.chi i g))) =
        (fun g : Fin G.n => R.mul (natCast R N.m)
          (finSum R (fun k : Fin TG.r => R.mul (natCast R (C.indMult j k)) (R.mul (TG.chi k g) (R.conj (TG.chi i g)))))) := by
      funext g
      rw [C.ind_decomp j g, R.mul_assoc, ← finSum_mul_right]
      congr 1; congr 1; funext k; rw [R.mul_assoc]
    rw [hfun, finSum_mul_left, finSum_swap]
    congr 1
    have hterm : ∀ k : Fin TG.r,
        finSum R (fun g : Fin G.n => R.mul (natCast R (C.indMult j k)) (R.mul (TG.chi k g) (R.conj (TG.chi i g)))) =
        R.mul (natCast R (C.indMult j k)) (if k = i then natCast R G.n else R.zero) := by
      intro k
      rw [finSum_mul_left]
      exact congrArg (R.mul _) (TG.ortho k i)
    rw [show (fun k => finSum R (fun g => R.mul (natCast R (C.indMult j k)) (R.mul (TG.chi k g) (R.conj (TG.chi i g))))) =
        (fun k => R.mul (natCast R (C.indMult j k)) (if k = i then natCast R G.n else R.zero)) from funext hterm]
    rw [finSum_single R i _ (fun k hne => by simp only [hne, ↓reduceIte, mul_zero])]
    simp only [↓reduceIte]
  -- Way 2: swap sums, change variable `y = x⁻¹ g x`, use `TG.isClass i`, then `finSum_extZeroN`
  have hway2 : scaledInner G R (scaledInd G N R (TN.theta j)) (TG.chi i) =
      R.mul (natCast R G.n) (R.mul (natCast R (C.resMult i j)) (natCast R N.m)) := by
    dsimp only [scaledInner, scaledInd]
    have hfun : (fun g : Fin G.n => R.mul (finSum R (fun x : Fin G.n => extZeroN G N R (TN.theta j) (G.mul (G.mul (G.inv x) g) x))) (R.conj (TG.chi i g))) =
        (fun g : Fin G.n => finSum R (fun x : Fin G.n => R.mul (extZeroN G N R (TN.theta j) (G.mul (G.mul (G.inv x) g) x)) (R.conj (TG.chi i g)))) := by
      funext g; rw [← finSum_mul_right]
    rw [hfun, finSum_swap]
    have hinner : ∀ x : Fin G.n,
        finSum R (fun g : Fin G.n => R.mul (extZeroN G N R (TN.theta j) (G.mul (G.mul (G.inv x) g) x)) (R.conj (TG.chi i g))) =
        R.mul (natCast R (C.resMult i j)) (natCast R N.m) := by
      intro x
      have hclass : ∀ g : Fin G.n, TG.chi i g = TG.chi i (G.mul (G.mul (G.inv x) g) x) := by
        intro g
        have := TG.isClass i (G.inv x) g
        rw [inv_inv] at this
        exact this.symm
      have hf1 : (fun g : Fin G.n => R.mul (extZeroN G N R (TN.theta j) (G.mul (G.mul (G.inv x) g) x)) (R.conj (TG.chi i g))) =
          (fun g : Fin G.n => R.mul (extZeroN G N R (TN.theta j) (G.mul (G.mul (G.inv x) g) x)) (R.conj (TG.chi i (G.mul (G.mul (G.inv x) g) x)))) := by
        funext g; rw [hclass g]
      rw [hf1]
      rw [finSum_perm R (fun y : Fin G.n => R.mul (extZeroN G N R (TN.theta j) y) (R.conj (TG.chi i y)))
          (fun g => G.mul (G.mul (G.inv x) g) x)
          (fun y => ⟨G.mul (G.mul x y) (G.inv x), by
            simp only [G.mul_assoc]
            rw [G.mul_left_inv, G.mul_one, ← G.mul_assoc (G.inv x) x, G.mul_left_inv, G.one_mul]⟩)
          (fun g₁ g₂ heq => by
            have h1 := congrArg (fun z => G.mul (G.mul x z) (G.inv x)) heq
            simp only [G.mul_assoc] at h1
            rw [mul_right_inv, G.mul_one, ← G.mul_assoc x (G.inv x), mul_right_inv, G.one_mul,
                G.mul_one, ← G.mul_assoc x (G.inv x), mul_right_inv, G.one_mul] at h1
            exact h1)]
      have hf2 : (fun y : Fin G.n => R.mul (extZeroN G N R (TN.theta j) y) (R.conj (TG.chi i y))) =
          (fun y : Fin G.n => extZeroN G N R (fun a => R.mul (TN.theta j a) (R.conj (resFunc G N R (TG.chi i) a))) y) := by
        funext y
        dsimp only [extZeroN, resFunc]
        cases hmem : N.mem y
        · exact zero_mul R _
        · rw [incl_preimageN G N y hmem]; rfl
      rw [hf2, finSum_extZeroN]
      exact scaledInnerN_theta_resFunc G N R TG TN C j i
    rw [show (fun x => finSum R (fun g => R.mul (extZeroN G N R (TN.theta j) (G.mul (G.mul (G.inv x) g) x)) (R.conj (TG.chi i g)))) =
        (fun _ => R.mul (natCast R (C.resMult i j)) (natCast R N.m)) from funext hinner]
    exact finSum_const R _
  have heq := hway1.symm.trans hway2
  rw [R.mul_comm (natCast R (C.indMult j i)) (natCast R G.n),
      ← R.mul_assoc (natCast R N.m) (natCast R G.n),
      R.mul_comm (natCast R (C.resMult i j)) (natCast R N.m),
      ← R.mul_assoc (natCast R G.n) (natCast R N.m),
      R.mul_comm (natCast R G.n) (natCast R N.m)] at heq
  rw [R.mul_assoc, R.mul_assoc] at heq
  have h1 := natCast_cancel R N.pos heq
  have h2 := natCast_cancel R G.pos h1
  exact natCast_inj R h2

private lemma part2b_conj_mult (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (TG : IrrTable G R) (TN : NormalIrrTable G N R) (C : ResIndCompat G N R TG TN)
    (i : Fin TG.r) (g : Fin G.n) (j : Fin TN.r) :
    C.resMult i (TN.conjIdx g j) = C.resMult i j := by
  have h1 := scaledInnerN_resFunc G N R TG TN C i (TN.conjIdx g j)
  have h2 : scaledInnerN G N R (resFunc G N R (TG.chi i)) (TN.theta (TN.conjIdx g j)) =
      scaledInnerN G N R (conjFuncN G N R g (resFunc G N R (TG.chi i))) (conjFuncN G N R g (TN.theta j)) := by
    dsimp only [scaledInnerN]
    congr 1; funext a
    rw [TN.conj_eq g j a]
    congr 1
    dsimp only [conjFuncN, resFunc]
    rw [incl_conjN]
    have := TG.isClass i (G.inv g) (N.incl a)
    rw [inv_inv] at this
    exact this.symm
  rw [h2, scaledInnerN_conj, scaledInnerN_resFunc G N R TG TN C i j] at h1
  rw [R.mul_comm (natCast R (C.resMult i j)), R.mul_comm (natCast R (C.resMult i (TN.conjIdx g j)))] at h1
  exact natCast_inj R (natCast_cancel R N.pos h1.symm)

private lemma exists_fin_of_not_forall {k : Nat} (p : Fin k → Bool)
    (h : ¬ ∀ i : Fin k, p i = false) : ∃ i : Fin k, p i = true := by
  induction k with
  | zero => exact (h (fun i => Fin.elim0 i)).elim
  | succ m ih =>
    cases hlast : p (Fin.last m)
    · have h' : ¬ ∀ i : Fin m, p i.castSucc = false := by
        intro hall
        apply h
        intro i
        by_cases heq : i = Fin.last m
        · subst heq; exact hlast
        · have hlt : i.val < m := by
            have := i.isLt; have : i.val ≠ m := fun h => heq (Fin.ext h); omega
          have hi : (⟨i.val, hlt⟩ : Fin m).castSucc = i := Fin.ext rfl
          rw [← hi]; exact hall ⟨i.val, hlt⟩
      rcases ih (fun i => p i.castSucc) h' with ⟨i, hi⟩
      exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last m, hlast⟩

private lemma part2c_clifford_orbit (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (TG : IrrTable G R) (TN : NormalIrrTable G N R) (C : ResIndCompat G N R TG TN)
    (i : Fin TG.r) (j₁ j₂ : Fin TN.r)
    (h1 : 0 < C.resMult i j₁) (h2 : 0 < C.resMult i j₂) :
    ∃ g : Fin G.n, TN.conjIdx g j₁ = j₂ := by
  -- Way 1: `scaledInnerN (resFunc (scaledInd (TN.theta j₁))) (TN.theta j₂) ≠ R.zero`
  have hway1 : scaledInnerN G N R (resFunc G N R (scaledInd G N R (TN.theta j₁))) (TN.theta j₂) ≠ R.zero := by
    have hcalc : scaledInnerN G N R (resFunc G N R (scaledInd G N R (TN.theta j₁))) (TN.theta j₂) =
        R.mul (natCast R N.m) (R.mul (finSum R (fun k : Fin TG.r => natCast R (C.indMult j₁ k * C.resMult k j₂))) (natCast R N.m)) := by
      dsimp only [scaledInnerN, resFunc]
      have hf : (fun a : Fin N.m => R.mul (scaledInd G N R (TN.theta j₁) (N.incl a)) (R.conj (TN.theta j₂ a))) =
          (fun a : Fin N.m => R.mul (natCast R N.m)
            (finSum R (fun k : Fin TG.r => R.mul (natCast R (C.indMult j₁ k)) (R.mul (resFunc G N R (TG.chi k) a) (R.conj (TN.theta j₂ a)))))) := by
        funext a
        rw [C.ind_decomp j₁ (N.incl a), R.mul_assoc, ← finSum_mul_right]
        congr 1; congr 1; funext k; rw [R.mul_assoc]; rfl
      rw [hf, finSum_mul_left, finSum_swap]
      congr 1
      rw [← finSum_mul_right]
      congr 1; funext k
      rw [finSum_mul_left]
      change R.mul (natCast R (C.indMult j₁ k)) (scaledInnerN G N R (resFunc G N R (TG.chi k)) (TN.theta j₂)) = _
      rw [scaledInnerN_resFunc G N R TG TN C k j₂, natCast_mul, R.mul_assoc]
    rw [hcalc]
    rcases finSum_natCast R (fun k : Fin TG.r => C.indMult j₁ k * C.resMult k j₂) with ⟨s, hs, hle⟩
    rw [hs, ← natCast_mul, ← natCast_mul]
    have hs_pos : 0 < s := by
      have hi := hle i
      rw [part2a_frobenius G N R TG TN C j₁ i] at hi
      have hprod : 0 < C.resMult i j₁ * C.resMult i j₂ := Nat.mul_pos h1 h2
      omega
    exact natCast_ne_zero R (Nat.mul_pos N.pos (Nat.mul_pos hs_pos N.pos))
  -- Way 2: directly from `scaledInd`
  have hway2 : scaledInnerN G N R (resFunc G N R (scaledInd G N R (TN.theta j₁))) (TN.theta j₂) =
      finSum R (fun x : Fin G.n => if TN.conjIdx x j₁ = j₂ then natCast R N.m else R.zero) := by
    dsimp only [scaledInnerN, resFunc, scaledInd]
    have hf : (fun a : Fin N.m => R.mul (finSum R (fun x : Fin G.n => extZeroN G N R (TN.theta j₁) (G.mul (G.mul (G.inv x) (N.incl a)) x))) (R.conj (TN.theta j₂ a))) =
        (fun a : Fin N.m => finSum R (fun x : Fin G.n => R.mul (TN.theta (TN.conjIdx x j₁) a) (R.conj (TN.theta j₂ a)))) := by
      funext a
      rw [← finSum_mul_right]
      congr 1; funext x
      congr 1
      dsimp only [extZeroN]
      rw [conjN_mem G N x a]
      exact TN.conj_eq x j₁ a
    rw [hf, finSum_swap]
    congr 1; funext x
    exact TN.ortho (TN.conjIdx x j₁) j₂
  have hnot_all : ¬ ∀ x : Fin G.n, decide (TN.conjIdx x j₁ = j₂) = false := by
    intro hall
    apply hway1
    rw [hway2]
    apply finSum_zero
    intro x
    have hne : TN.conjIdx x j₁ ≠ j₂ := of_decide_eq_false (hall x)
    simp only [hne, ↓reduceIte]
  rcases exists_fin_of_not_forall (fun x : Fin G.n => decide (TN.conjIdx x j₁ = j₂)) hnot_all with ⟨g, hg⟩
  exact ⟨g, of_decide_eq_true hg⟩

/-! ### Part 3: Equivalence of Definition #1 and Sum-of-Unipotents Definition #2 -/

private lemma part3_def1_iff_def2sum (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (TG : IrrTable G R) (TN : NormalIrrTable G N R) (C : ResIndCompat G N R TG TN)
    (U : Fin TN.r → Prop) (hU : IsGInvariant G N R TN U) (i : Fin TG.r) :
    IsUnipotentDef1 C U i ↔ IsUnipotentDef2Sum C U i := by
  constructor
  · rintro ⟨j₁, hj₁U, hj₁pos⟩
    refine ⟨⟨j₁, hj₁pos⟩, fun j₂ hj₂pos => ?_⟩
    rcases part2c_clifford_orbit G N R TG TN C i j₁ j₂ hj₁pos hj₂pos with ⟨g, rfl⟩
    exact hU g j₁ hj₁U
  · rintro ⟨⟨j, hjpos⟩, hall⟩
    exact ⟨j, hall j hjpos, hjpos⟩

/-! ### Part 4: Exact Criterion for Strict Definition #2 -/

private lemma part4_strict_criterion (G : FinGroup) (N : NormalSubgroup G) (R : CharRing)
    (TG : IrrTable G R) (TN : NormalIrrTable G N R) (C : ResIndCompat G N R TG TN)
    (U : Fin TN.r → Prop) (i : Fin TG.r) :
    IsUnipotentDef2Strict TG TN U i ↔
      ∃ j : Fin TN.r, U j ∧ C.resMult i j = 1 ∧ ∀ g : Fin G.n, TN.conjIdx g j = j := by
  constructor
  · rintro ⟨j, hjU, hres⟩
    have hmult : ∀ k : Fin TN.r, C.resMult i k = if j = k then 1 else 0 := by
      intro k
      have h1 := scaledInnerN_resFunc G N R TG TN C i k
      have h2 : scaledInnerN G N R (resFunc G N R (TG.chi i)) (TN.theta k) =
          scaledInnerN G N R (TN.theta j) (TN.theta k) := by
        dsimp only [scaledInnerN]; congr 1; funext a; rw [hres a]
      rw [h2, TN.ortho j k] at h1
      by_cases hjk : j = k
      · simp only [hjk, ↓reduceIte] at h1 ⊢
        have h1' : R.mul (natCast R N.m) (natCast R (C.resMult i k)) = R.mul (natCast R N.m) (natCast R 1) := by
          rw [R.mul_comm, ← h1, natCast, natCast, R.zero_add, mul_one]
        exact natCast_inj R (natCast_cancel R N.pos h1')
      · simp only [hjk, ↓reduceIte] at h1 ⊢
        have h1' : R.mul (natCast R N.m) (natCast R (C.resMult i k)) = R.mul (natCast R N.m) (natCast R 0) := by
          rw [R.mul_comm, ← h1, natCast, mul_zero]
        exact natCast_inj R (natCast_cancel R N.pos h1')
    have hj1 : C.resMult i j = 1 := by rw [hmult j]; simp only [↓reduceIte]
    refine ⟨j, hjU, hj1, fun g => ?_⟩
    have hcg : C.resMult i (TN.conjIdx g j) = 1 := by
      rw [part2b_conj_mult G N R TG TN C i g j, hj1]
    rw [hmult (TN.conjIdx g j)] at hcg
    by_cases heq : j = TN.conjIdx g j
    · exact heq.symm
    · simp only [heq, ↓reduceIte] at hcg; exact Nat.noConfusion hcg
  · rintro ⟨j, hjU, hj1, hinv⟩
    refine ⟨j, hjU, fun a => ?_⟩
    rw [C.res_decomp i a]
    rw [finSum_single R j _ (fun k hne => by
      have hk0 : C.resMult i k = 0 := by
        cases hm : C.resMult i k with
        | zero => rfl
        | succ m =>
          exfalso
          rcases part2c_clifford_orbit G N R TG TN C i j k (by omega) (by omega) with ⟨g, hg⟩
          rw [hinv g] at hg
          exact hne hg.symm
      rw [hk0, natCast, zero_mul])]
    rw [hj1, natCast, natCast, R.zero_add, R.one_mul]

/-! ### Parts 5, 6, 7: Concrete `D_8` Realizations -/

private lemma part5_d8_v4 :
    let U_V4 : Fin 4 → Prop := fun j => 2 ≤ j.val
    let V : Fin 5 := ⟨4, by decide⟩
    IsGInvariant D8 N_V4 intCharRing T_V4 U_V4 ∧
    IsUnipotentDef1 compat_V4 U_V4 V ∧
    IsUnipotentDef2Sum compat_V4 U_V4 V ∧
    ¬ IsUnipotentDef2Strict T_D8 T_V4 U_V4 V := by
  intro U_V4 V
  have hinv : IsGInvariant D8 N_V4 intCharRing T_V4 U_V4 := by
    intro g j hj
    dsimp only [T_V4, v4ConjIdx, U_V4] at hj ⊢
    split
    · exact hj
    · split
      · decide
      · split
        · decide
        · exact hj
  have hdef1 : IsUnipotentDef1 compat_V4 U_V4 V :=
    ⟨⟨2, by decide⟩, by decide, by decide⟩
  have hdef2sum : IsUnipotentDef2Sum compat_V4 U_V4 V :=
    (part3_def1_iff_def2sum D8 N_V4 intCharRing T_D8 T_V4 compat_V4 U_V4 hinv V).mp hdef1
  have hnotstrict : ¬ IsUnipotentDef2Strict T_D8 T_V4 U_V4 V := by
    rw [part4_strict_criterion D8 N_V4 intCharRing T_D8 T_V4 compat_V4 U_V4 V]
    rintro ⟨j, hjU, _, hjinv⟩
    have h1 := hjinv ⟨1, by decide⟩
    match j with
    | ⟨0, _⟩ => exact (by decide : ¬ 2 ≤ 0) hjU
    | ⟨1, _⟩ => exact (by decide : ¬ 2 ≤ 1) hjU
    | ⟨2, _⟩ => cases h1
    | ⟨3, _⟩ => cases h1
  exact ⟨hinv, hdef1, hdef2sum, hnotstrict⟩

private lemma part6_d8_z2 :
    let U_Z2 : Fin 2 → Prop := fun j => j.val = 1
    let V : Fin 5 := ⟨4, by decide⟩
    (∀ g j, U_Z2 j → T_Z2.conjIdx g j = j) ∧
    IsUnipotentDef1 compat_Z2 U_Z2 V ∧
    ¬ IsUnipotentDef2Strict T_D8 T_Z2 U_Z2 V := by
  intro U_Z2 V
  refine ⟨fun _ _ _ => rfl, ⟨⟨1, by decide⟩, rfl, by decide⟩, ?_⟩
  rw [part4_strict_criterion D8 N_Z2 intCharRing T_D8 T_Z2 compat_Z2 U_Z2 V]
  rintro ⟨j, hjU, hj1, _⟩
  match j with
  | ⟨0, _⟩ => exact Nat.noConfusion hjU
  | ⟨1, _⟩ => exact (by decide : (2 : Nat) ≠ 1) hj1

private lemma part7_d8_v4_inv :
    let U_V4_inv : Fin 4 → Prop := fun j => j.val < 2
    ∀ i : Fin 5,
      IsUnipotentDef1 compat_V4 U_V4_inv i ↔ IsUnipotentDef2Strict T_D8 T_V4 U_V4_inv i := by
  intro U_V4_inv i
  rw [part4_strict_criterion D8 N_V4 intCharRing T_D8 T_V4 compat_V4 U_V4_inv i]
  constructor
  · rintro ⟨j, hjU, hjpos⟩
    refine ⟨j, hjU, ?_, ?_⟩
    · have hdec : ∀ (i : Fin 5) (j : Fin 4), j.val < 2 → 0 < compat_V4.resMult i j → compat_V4.resMult i j = 1 := by
        decide
      exact hdec i j hjU hjpos
    · intro g
      have hdec : ∀ (g : Fin 8) (j : Fin 4), j.val < 2 → T_V4.conjIdx g j = j := by
        decide
      exact hdec g j hjU
  · rintro ⟨j, hjU, hj1, _⟩
    exact ⟨j, hjU, by omega⟩

end OMA.P_mo_251484

theorem OMA.solution : type_of% @OMA.S_mo_251484.main :=
  ⟨OMA.P_mo_251484.part1_dl_equivariance,
   fun G N R TG TN C =>
     ⟨OMA.P_mo_251484.part2a_frobenius G N R TG TN C,
      OMA.P_mo_251484.part2b_conj_mult G N R TG TN C,
      OMA.P_mo_251484.part2c_clifford_orbit G N R TG TN C⟩,
   OMA.P_mo_251484.part3_def1_iff_def2sum,
   OMA.P_mo_251484.part4_strict_criterion,
   OMA.P_mo_251484.part5_d8_v4,
   OMA.P_mo_251484.part6_d8_z2,
   OMA.P_mo_251484.part7_d8_v4_inv⟩

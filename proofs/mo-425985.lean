import OMAStatements.S_mo_425985
import Mathlib.Tactic

open OMA.S_mo_425985

theorem W30_add_zero (G : AbGrp) (x : G.carrier) : G.add x G.zero = x := by
  rw [G.add_comm]; exact G.zero_add x

theorem W30_neg_add (G : AbGrp) (x : G.carrier) : G.add (G.neg x) x = G.zero := by
  rw [G.add_comm]; exact G.add_neg_cancel x

theorem W30_eq_of_sub (G : AbGrp) (x y : G.carrier) (h : G.add x (G.neg y) = G.zero) :
    x = y := by
  calc x = G.add x G.zero := (W30_add_zero G x).symm
    _ = G.add x (G.add (G.neg y) y) := by rw [W30_neg_add]
    _ = G.add (G.add x (G.neg y)) y := (G.add_assoc _ _ _).symm
    _ = y := by rw [h, G.zero_add]

theorem W30_hom_zero (G H : AbGrp) (f : G.carrier → H.carrier)
    (hf : ∀ x y, f (G.add x y) = H.add (f x) (f y)) : f G.zero = H.zero := by
  have h0 := hf G.zero G.zero
  rw [G.zero_add] at h0
  have := congrArg (fun t => H.add t (H.neg (f G.zero))) h0
  rw [H.add_neg_cancel, H.add_assoc, H.add_neg_cancel, W30_add_zero] at this
  exact this.symm

theorem W30_neg_zero (G : AbGrp) : G.neg G.zero = G.zero := by
  have := G.add_neg_cancel G.zero
  rw [G.zero_add] at this
  exact this

theorem W30_d_zero (M : MixedComplex) (n : ℤ) : M.d n (M.obj n).zero = (M.obj (n - 1)).zero :=
  W30_hom_zero _ _ (M.d n) (M.d_add n)

theorem W30_B_zero (M : MixedComplex) (n : ℤ) : M.B n (M.obj n).zero = (M.obj (n + 1)).zero :=
  W30_hom_zero _ _ (M.B n) (M.B_add n)

theorem W30_mc_mc (M : MixedComplex) {a b c : ℤ} (h1 : a = b) (h2 : b = c)
    (x : (M.obj a).carrier) : mCast M h2 (mCast M h1 x) = mCast M (h1.trans h2) x := by
  subst h1 h2; rfl

theorem W30_mc_self (M : MixedComplex) {a : ℤ} (h : a = a) (x : (M.obj a).carrier) :
    mCast M h x = x := rfl

theorem W30_mc_zero (M : MixedComplex) {a b : ℤ} (h : a = b) :
    mCast M h (M.obj a).zero = (M.obj b).zero := by
  subst h; rfl

theorem W30_mc_add (M : MixedComplex) {a b : ℤ} (h : a = b) (x y : (M.obj a).carrier) :
    mCast M h ((M.obj a).add x y) = (M.obj b).add (mCast M h x) (mCast M h y) := by
  subst h; rfl

theorem W30_mc_neg (M : MixedComplex) {a b : ℤ} (h : a = b) (x : (M.obj a).carrier) :
    mCast M h ((M.obj a).neg x) = (M.obj b).neg (mCast M h x) := by
  subst h; rfl

theorem W30_d_mc (M : MixedComplex) {a b : ℤ} (h : a = b) (x : (M.obj a).carrier) :
    M.d b (mCast M h x) = mCast M (by rw [h]) (M.d a x) := by
  subst h; rfl

theorem W30_B_mc (M : MixedComplex) {a b : ℤ} (h : a = b) (x : (M.obj a).carrier) :
    M.B b (mCast M h x) = mCast M (by rw [h]) (M.B a x) := by
  subst h; rfl

theorem W30_mc_inj (M : MixedComplex) {a b : ℤ} (h : a = b) (x y : (M.obj a).carrier)
    (hxy : mCast M h x = mCast M h y) : x = y := by
  subst h; exact hxy

theorem W30_mc_eq_zero (M : MixedComplex) {a b : ℤ} (h : a = b) (x : (M.obj a).carrier)
    (hx : mCast M h x = (M.obj b).zero) : x = (M.obj a).zero := by
  subst h; exact hx

theorem W30_dB (M : MixedComplex) {a b : ℤ} (t : a = b) (E1 : a + 1 - 1 = b) (E2 : a - 1 + 1 = b)
    (y : (M.obj a).carrier) :
    (M.obj b).add (mCast M E1 (M.d (a + 1) (M.B a y))) (mCast M E2 (M.B (a - 1) (M.d a y))) =
      (M.obj b).zero := by
  subst t
  exact M.dB_anticomm a y

theorem W30_part1 (M : MixedComplex) (n : ℤ) (x : TateChain M n) :
    tateDiff M (n - 1) (tateDiff M n x) = tateZero M ((n - 1) - 1) := by
  funext k
  simp only [tateDiff, tateZero, M.d_add, M.B_add, W30_d_mc, W30_B_mc, M.d_sq, M.B_sq,
    W30_mc_zero, W30_mc_mc, AbGrp.zero_add, W30_add_zero, W30_mc_add]
  exact W30_dB M (by ring) _ _ (x (k - 1))

theorem W30_part2a (M : MixedComplex) (hM : HasTrivialAction M) (n p : ℤ) (x : TateChain M n)
    (hx : IsSpecCycle M n p 1 x) :
    ∃ (x' : TateChain M n),
      InFilt M n p x' ∧
      InFilt M n (p + 1) (tateAdd M n x (tateNeg M n x')) ∧
      tateDiff M n x' = tateZero M (n - 1) ∧
      (∀ r : Int, IsSpecCycle M n p r x') := by
  have hB : ∀ (m : ℤ) (y : (M.obj m).carrier), M.B m y = (M.obj (m + 1)).zero := hM
  obtain ⟨hx1, hx2⟩ := hx
  have hdp : M.d (n + 2 * p) (x p) = (M.obj (n + 2 * p - 1)).zero := by
    have h := hx2 p (by omega)
    simp only [tateDiff, hB, W30_mc_zero, W30_add_zero, AbGrp.zero_add] at h
    exact W30_mc_eq_zero M _ _ h
  let x' : TateChain M n := fun k => if k = p then x k else (M.obj (n + 2 * k)).zero
  have hD : tateDiff M n x' = tateZero M (n - 1) := by
    funext k
    simp only [tateDiff, tateZero, hB, W30_mc_zero, W30_add_zero, AbGrp.zero_add]
    by_cases hk : k = p
    · subst hk
      simp only [x', if_pos rfl]
      rw [hdp, W30_mc_zero]
    · simp only [x', if_neg hk]
      rw [W30_d_zero, W30_mc_zero]
  refine ⟨x', ?_, ?_, hD, ?_⟩
  · intro k hk
    simp only [x', if_neg (show k ≠ p by omega)]
  · intro k hk
    simp only [tateAdd, tateNeg, x']
    by_cases hkp : k = p
    · subst hkp; rw [if_pos rfl, AbGrp.add_neg_cancel]
    · rw [if_neg hkp, hx1 k (by omega), W30_neg_zero, AbGrp.zero_add]
  · intro r
    refine ⟨?_, ?_⟩
    · intro k hk; simp only [x', if_neg (show k ≠ p by omega)]
    · intro k _; rw [hD]; rfl

def W30single (M : MixedComplex) (n k : ℤ) (z : (M.obj (n + 2 * k)).carrier) : TateChain M n :=
  fun j => if h : j = k then mCast M (by rw [h]) z else (M.obj (n + 2 * j)).zero

theorem W30_single_self (M : MixedComplex) (n k : ℤ) (z : (M.obj (n + 2 * k)).carrier) :
    W30single M n k z k = z := by
  simp only [W30single, dif_pos rfl]
  rfl

theorem W30_single_ne (M : MixedComplex) (n k j : ℤ) (z : (M.obj (n + 2 * k)).carrier)
    (h : j ≠ k) : W30single M n k z j = (M.obj (n + 2 * j)).zero := by
  simp only [W30single, dif_neg h]

theorem W30_part2b (M : MixedComplex) (hM : HasTrivialAction M) (n k : ℤ) :
    ∃ (π : TateHomology M n → ChainHomology M (n + 2 * k))
      (ι : ChainHomology M (n + 2 * k) → TateHomology M n),
      (∀ c : ChainHomology M (n + 2 * k), π (ι c) = c) ∧
      (∀ (j : Int) (c : ChainHomology M (n + 2 * k)),
        j ≠ k →
        ∃ (πj : TateHomology M n → ChainHomology M (n + 2 * j)),
          πj (ι c) = chainHomZero M (n + 2 * j)) := by
  have hB : ∀ (m : ℤ) (y : (M.obj m).carrier), M.B m y = (M.obj (m + 1)).zero := hM
  -- cycles of the Tate complex for single chains
  have hcyc : ∀ (m : ℤ) (z : ChainCycle M (m + 2 * k)),
      tateDiff M m (W30single M m k z.1) = tateZero M (m - 1) := by
    intro m z
    funext j
    simp only [tateDiff, tateZero, hB, W30_mc_zero, W30_add_zero, AbGrp.zero_add]
    by_cases hj : j = k
    · subst hj
      rw [W30_single_self, z.2, W30_mc_zero]
    · rw [W30_single_ne M m k j z.1 hj, W30_d_zero, W30_mc_zero]
  let ι : ChainHomology M (n + 2 * k) → TateHomology M n :=
    Quot.lift (fun z => Quot.mk _ ⟨W30single M n k z.1, hcyc n z⟩) (by
      intro z z' hzz'
      apply Quot.sound
      obtain ⟨b, hb⟩ := hzz'
      refine ⟨W30single M (n + 1) k (mCast M (by ring) b), ?_⟩
      funext j
      simp only [tateDiff, tateAdd, tateNeg, hB, W30_mc_zero, W30_add_zero, AbGrp.zero_add, W30_mc_mc]
      by_cases hj : j = k
      · subst hj
        rw [W30_single_self, W30_single_self, W30_single_self, W30_d_mc, W30_mc_mc, ← hb]
      · rw [W30_single_ne M _ k j _ hj, W30_single_ne M _ k j _ hj, W30_single_ne M _ k j _ hj,
          W30_d_zero, W30_mc_zero, AbGrp.add_neg_cancel])
  have hcyc2 : ∀ x : TateCycle M n, M.d (n + 2 * k) (x.1 k) = (M.obj (n + 2 * k - 1)).zero := by
    intro x
    have h := congrFun x.2 k
    simp only [tateDiff, tateZero, hB, W30_mc_zero, W30_add_zero, AbGrp.zero_add] at h
    exact W30_mc_eq_zero M _ _ h
  let π : TateHomology M n → ChainHomology M (n + 2 * k) :=
    Quot.lift (fun x => Quot.mk _ ⟨x.1 k, hcyc2 x⟩) (by
      intro x y hxy
      apply Quot.sound
      obtain ⟨b, hb⟩ := hxy
      have hk := congrFun hb k
      simp only [tateDiff, tateAdd, tateNeg, hB, W30_mc_zero, W30_add_zero, AbGrp.zero_add, W30_mc_mc] at hk
      refine ⟨mCast M (by ring) (b k), ?_⟩
      simp only [W30_d_mc, W30_mc_mc]
      exact hk)
  refine ⟨π, ι, ?_, ?_⟩
  · intro c
    induction c using Quot.ind with
    | mk z =>
      show Quot.mk _ ⟨W30single M n k z.1 k, _⟩ = Quot.mk _ z
      congr 1
      exact Subtype.ext (W30_single_self M n k z.1)
  · intro j c _
    exact ⟨fun _ => chainHomZero M (n + 2 * j), rfl⟩

theorem W30_em_d (A : AbGrp) (n : ℤ) (y : ((emMixed A).obj n).carrier) :
    (emMixed A).d n y = ((emMixed A).obj (n - 1)).zero := rfl

theorem W30_em_B (A : AbGrp) (n : ℤ) (y : ((emMixed A).obj n).carrier) :
    (emMixed A).B n y = ((emMixed A).obj (n + 1)).zero := rfl

theorem W30_emD (A : AbGrp) (n : ℤ) (x : TateChain (emMixed A) n) :
    tateDiff (emMixed A) n x = tateZero (emMixed A) (n - 1) := by
  funext k
  simp only [tateDiff, tateZero, W30_em_d, W30_em_B, W30_mc_zero, AbGrp.zero_add]

theorem W30_emU (A : AbGrp) (m : ℤ) (hm : m ≠ 0) (u v : ((emMixed A).obj m).carrier) :
    u = v := by
  revert u v
  show ∀ u v : (emObj A m).carrier, u = v
  unfold emObj
  rw [if_neg hm]
  intro u v
  rfl

theorem W30_emcar (A : AbGrp) (m : ℤ) (hm : m = 0) :
    ((emMixed A).obj m).carrier = A.carrier := by
  subst hm
  show (emObj A 0).carrier = A.carrier
  unfold emObj
  rw [if_pos rfl]

theorem W30_part3a (A : AbGrp) (k i0 : ℤ) (hi : 2 * k + 2 * i0 = 0) :
    ∃ (toA : TateHomology (emMixed A) (2 * k) → A.carrier)
      (ofA : A.carrier → TateHomology (emMixed A) (2 * k)),
      (∀ a : A.carrier, toA (ofA a) = a) ∧
      (∀ c : TateHomology (emMixed A) (2 * k), ofA (toA c) = c) := by
  have e := W30_emcar A _ hi
  let toA : TateHomology (emMixed A) (2 * k) → A.carrier :=
    Quot.lift (fun x => cast e (x.1 i0)) (by
      intro x y hxy
      obtain ⟨b, hb⟩ := hxy
      have h := congrFun hb i0
      simp only [W30_emD, tateZero, W30_mc_zero, tateAdd, tateNeg] at h
      show cast e (x.1 i0) = cast e (y.1 i0)
      rw [W30_eq_of_sub _ _ _ h.symm])
  let ofA : A.carrier → TateHomology (emMixed A) (2 * k) := fun a =>
    Quot.mk _ ⟨W30single (emMixed A) (2 * k) i0 (cast e.symm a), W30_emD A _ _⟩
  refine ⟨toA, ofA, ?_, ?_⟩
  · intro a
    show cast e (W30single (emMixed A) (2 * k) i0 (cast e.symm a) i0) = a
    rw [W30_single_self, cast_cast, cast_eq]
  · intro c
    induction c using Quot.ind with
    | mk x =>
      show Quot.mk _ ⟨W30single (emMixed A) (2 * k) i0 (cast e.symm (cast e (x.1 i0))), _⟩ =
        Quot.mk _ x
      congr 1
      apply Subtype.ext
      funext j
      dsimp only
      by_cases hj : j = i0
      · subst hj
        rw [W30_single_self, cast_cast, cast_eq]
      · rw [W30_single_ne _ _ _ _ _ hj]
        exact W30_emU A _ (by omega) _ _

theorem W30_part3b (A : AbGrp) (k : ℤ) (c : TateHomology (emMixed A) (2 * k + 1)) :
    c = tateHomZero (emMixed A) (2 * k + 1) := by
  induction c using Quot.ind with
  | mk x =>
    unfold tateHomZero
    congr 1
    apply Subtype.ext
    funext j
    exact W30_emU A _ (by omega) _ _

def W30Z : AbGrp where
  carrier := ℤ
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_comm := add_comm
  add_assoc := add_assoc
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel

def W30obj : ℤ → AbGrp := fun _ => W30Z

theorem W30_cast_obj {a b : ℤ} (h : a = b) (x : ℤ) :
    (@Eq.rec ℤ a (fun z _ => (W30obj z).carrier) x b h) = x := by
  subst h; rfl

def W30B (n : ℤ) (x : ℤ) : ℤ := if n % 2 = 0 then x else 0

theorem W30B_add (n x y : ℤ) : W30B n (x + y) = W30B n x + W30B n y := by
  unfold W30B; split_ifs <;> simp

theorem W30B_sq (n x : ℤ) : W30B (n + 1) (W30B n x) = 0 := by
  unfold W30B; split_ifs <;> omega

theorem W30_dB0 (n : ℤ) : (0 : ℤ) + W30B (n - 1) 0 = 0 := by
  unfold W30B; split_ifs <;> rfl

def W30C : MixedComplex where
  obj := W30obj
  d := fun _ _ => (0 : ℤ)
  d_add := fun _ _ _ => (add_zero (0 : ℤ)).symm
  d_sq := fun _ _ => rfl
  B := fun n x => W30B n x
  B_add := fun n x y => W30B_add n x y
  B_sq := fun n x => W30B_sq n x
  dB_anticomm := fun n x => by
    have e1 := W30_cast_obj (Int.add_sub_cancel n 1) 0
    have e2 := W30_cast_obj (Int.sub_add_cancel n 1) (W30B (n - 1) 0)
    rw [e1, e2]
    exact W30_dB0 n

def W30v {m : ℤ} (y : (W30C.obj m).carrier) : ℤ := y

theorem W30_mcC {a b : ℤ} (h : a = b) (x : (W30C.obj a).carrier) : mCast W30C h x = x := by
  subst h; rfl

theorem W30_DC (m : ℤ) (y : TateChain W30C m) (k : ℤ) :
    tateDiff W30C m y k = W30C.B (m + 2 * (k - 1)) (y (k - 1)) := by
  simp only [tateDiff, W30_mcC]
  exact zero_add (W30v (W30C.B (m + 2 * (k - 1)) (y (k - 1))))

theorem W30_DC' (m : ℤ) (y : ℤ → ℤ) (k : ℤ) :
    tateDiff W30C m y k = W30B (m + 2 * (k - 1)) (y (k - 1)) := by
  simp only [tateDiff, W30_mcC]
  exact zero_add (W30B (m + 2 * (k - 1)) (y (k - 1)))

theorem W30_part4 : ∃ (M : MixedComplex),
      ¬ HasTrivialAction M ∧
      (∃ c : ChainHomology M 0, c ≠ chainHomZero M 0) ∧
      (∀ (n : Int) (c : TateHomology M n), c = tateHomZero M n) := by
  refine ⟨W30C, ?_, ?_, ?_⟩
  · intro h
    have := h 0 (1 : ℤ)
    revert this
    show ¬ (W30B 0 1 = 0)
    decide
  · have f_wd : ∀ a b : ChainCycle W30C 0, ChainHomRel W30C 0 a b → W30v a.1 = W30v b.1 := by
      rintro a b ⟨β, hβ⟩
      rw [W30_mcC] at hβ
      have : (0 : ℤ) = W30v a.1 + -W30v b.1 := hβ
      linarith
    refine ⟨Quot.mk _ ⟨(1 : ℤ), rfl⟩, ?_⟩
    intro h
    have := congrArg (Quot.lift (fun z : ChainCycle W30C 0 => W30v z.1) f_wd) h
    change (1 : ℤ) = 0 at this
    exact absurd this one_ne_zero
  · intro n c
    induction c using Quot.ind with
    | mk x =>
      apply Quot.sound
      let X : ℤ → ℤ := fun j => x.1 j
      rcases Int.emod_two_eq_zero_or_one n with hn | hn
      · have hx0 : ∀ j, X j = 0 := by
          intro j
          have h := congrFun x.2 (j + 1)
          have h2 : (n + 2 * (j + 1 - 1)) % 2 = 0 := by omega
          rw [W30_DC] at h
          have h' : W30B (n + 2 * (j + 1 - 1)) (X (j + 1 - 1)) = 0 := h
          unfold W30B at h'
          rw [if_pos h2, show j + 1 - 1 = j by ring] at h'
          exact h'
        refine ⟨fun _ => (0 : ℤ), ?_⟩
        funext k
        rw [W30_mcC, W30_DC']
        show W30B (n + 1 + 2 * (k - 1)) 0 = X k + -0
        rw [hx0 k]
        unfold W30B
        split_ifs <;> simp
      · refine ⟨fun j => X (j + 1), ?_⟩
        funext k
        rw [W30_mcC, W30_DC']
        have h2 : (n + 1 + 2 * (k - 1)) % 2 = 0 := by omega
        show W30B (n + 1 + 2 * (k - 1)) (X (k - 1 + 1)) = X k + -0
        unfold W30B
        rw [if_pos h2, sub_add_cancel, neg_zero, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_425985.main := by
  refine ⟨W30_part1, fun M hM => ⟨fun n p x hx => W30_part2a M hM n p x hx,
    fun n k => W30_part2b M hM n k⟩, fun A k => ⟨W30_part3a A k (-k) (by ring),
    fun c => W30_part3b A k c⟩, W30_part4⟩

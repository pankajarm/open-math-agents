import OMAStatements.S_mo_282027

namespace OMA.P_mo_282027

open OMA.S_mo_282027

/-! ### Basic Ring Lemmas for `CharZeroDomain` -/

private lemma add_right_neg (K : CharZeroDomain) (a : K.carrier) :
    K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

private lemma add_left_cancel (K : CharZeroDomain) {a b c : K.carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h1
  exact h1

private lemma add_right_cancel (K : CharZeroDomain) {a b c : K.carrier}
    (h : K.add a c = K.add b c) : a = b := by
  rw [K.add_comm a c, K.add_comm b c] at h
  exact add_left_cancel K h

private lemma zero_mul (K : CharZeroDomain) (a : K.carrier) :
    K.mul K.zero a = K.zero := by
  have h := K.right_distrib K.zero K.zero a
  rw [K.zero_add] at h
  have h2 : K.add (K.mul K.zero a) K.zero = K.add (K.mul K.zero a) (K.mul K.zero a) := by
    rw [K.add_zero]; exact h
  exact (add_left_cancel K h2).symm

private lemma mul_zero (K : CharZeroDomain) (a : K.carrier) :
    K.mul a K.zero = K.zero := by
  rw [K.mul_comm]; exact zero_mul K a

private lemma neg_mul (K : CharZeroDomain) (a b : K.carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  have h : K.add (K.mul (K.neg a) b) (K.mul a b) = K.zero := by
    rw [← K.right_distrib, K.add_left_neg, zero_mul]
  have h2 : K.add (K.mul (K.neg a) b) (K.mul a b) = K.add (K.neg (K.mul a b)) (K.mul a b) := by
    rw [h, K.add_left_neg]
  exact add_right_cancel K h2

private lemma mul_neg (K : CharZeroDomain) (a b : K.carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  rw [K.mul_comm, neg_mul, K.mul_comm]

private lemma neg_neg (K : CharZeroDomain) (a : K.carrier) :
    K.neg (K.neg a) = a := by
  have h : K.add (K.neg (K.neg a)) (K.neg a) = K.add a (K.neg a) := by
    rw [K.add_left_neg, add_right_neg]
  exact add_right_cancel K h

private lemma sub_eq_zero_iff (K : CharZeroDomain) (a b : K.carrier) :
    K.add a (K.neg b) = K.zero ↔ a = b := by
  constructor
  · intro h
    have h2 : K.add a (K.neg b) = K.add b (K.neg b) := by rw [h, add_right_neg]
    exact add_right_cancel K h2
  · intro h; subst h; exact add_right_neg K a

private lemma add_eq_zero_iff (K : CharZeroDomain) (a b : K.carrier) :
    K.add a b = K.zero ↔ a = K.neg b := by
  constructor
  · intro h
    have h2 : K.add a b = K.add (K.neg b) b := by rw [h, K.add_left_neg]
    exact add_right_cancel K h2
  · intro h; subst h; exact K.add_left_neg b

private lemma mul_ne_zero (K : CharZeroDomain) {a b : K.carrier}
    (ha : a ≠ K.zero) (hb : b ≠ K.zero) : K.mul a b ≠ K.zero := by
  intro h
  rcases K.mul_eq_zero a b h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

/-! ### Finite Sum Lemmas (`finSum`) -/

private lemma finSum_zero (K : CharZeroDomain) {n : Nat} (f : Fin n → K.carrier)
    (hf : ∀ i, f i = K.zero) : finSum K f = K.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => hf i.castSucc), hf (Fin.last m), K.zero_add]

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

private lemma finSum_extract (K : CharZeroDomain) :
    ∀ {n : Nat} (f : Fin (n + 1) → K.carrier) (k : Fin (n + 1)),
      finSum K f = K.add (f k) (finSum K (fun i : Fin n => f (mySuccAbove k i)))
  | 0, f, k => by
    have hk : k = Fin.last 0 := Fin.ext (by omega)
    subst hk
    simp only [finSum, K.zero_add, K.add_zero]
  | m + 1, f, k => by
    by_cases hlast : k = Fin.last (m + 1)
    · subst hlast
      rw [finSum, K.add_comm]
      congr 1
      have hfun : (fun i : Fin (m + 1) => f (mySuccAbove (Fin.last (m + 1)) i)) =
          (fun i : Fin (m + 1) => f i.castSucc) := by
        funext i
        congr 1
        apply Fin.ext
        have hi : i.val < m + 1 := i.isLt
        simp only [mySuccAbove, Fin.last, Fin.castSucc, hi, ↓reduceDIte]
        rfl
      rw [hfun]
    · have hklt : k.val < m + 1 := by
        have := k.isLt
        have : k.val ≠ m + 1 := fun h => hlast (Fin.ext h)
        omega
      let k' : Fin (m + 1) := ⟨k.val, hklt⟩
      have hk_eq : k = k'.castSucc := Fin.ext rfl
      have ih := finSum_extract K (fun i : Fin (m + 1) => f i.castSucc) k'
      rw [finSum, ih, K.add_assoc, ← hk_eq]
      congr 1
      rw [finSum]
      have hlast_eq : f (mySuccAbove k (Fin.last m)) = f (Fin.last (m + 1)) := by
        congr 1
        apply Fin.ext
        simp only [mySuccAbove, Fin.last]
        split <;> simp only <;> omega
      have hcast_eq : (fun i : Fin m => f (mySuccAbove k i.castSucc)) =
          (fun i : Fin m => f (mySuccAbove k' i).castSucc) := by
        funext i
        congr 1
        apply Fin.ext
        simp only [mySuccAbove, Fin.castSucc, k']
        split <;> split <;> simp only [Fin.val_castAdd] at * <;> omega
      rw [hcast_eq, hlast_eq]

private lemma finSum_perm (K : CharZeroDomain) :
    ∀ {n : Nat} (f : Fin n → K.carrier) (σ : Fin n → Fin n),
      (∀ y, ∃ x, σ x = y) → (∀ x y, σ x = σ y → x = y) →
      finSum K (fun i => f (σ i)) = finSum K f
  | 0, _, _, _, _ => rfl
  | m + 1, f, σ, hbij, hinj => by
    let k := σ (Fin.last m)
    rw [finSum_extract K f k]
    simp only [finSum]
    rw [K.add_comm]
    congr 1
    have hne : ∀ i : Fin m, σ i.castSucc ≠ k := by
      intro i h
      have := hinj i.castSucc (Fin.last m) h
      have hlt : i.castSucc.val < (Fin.last m).val := i.isLt
      rw [this] at hlt
      exact Nat.lt_irrefl _ hlt
    let τ : Fin m → Fin m := fun i =>
      if h : (σ i.castSucc).val < k.val then
        ⟨(σ i.castSucc).val, by omega⟩
      else
        ⟨(σ i.castSucc).val - 1, by
          have h1 := (σ i.castSucc).isLt
          have h2 : (σ i.castSucc).val ≠ k.val := fun heq => hne i (Fin.ext heq)
          omega⟩
    have hτ_spec : ∀ i : Fin m, mySuccAbove k (τ i) = σ i.castSucc := by
      intro i
      apply Fin.ext
      simp only [mySuccAbove, τ]
      by_cases h : (σ i.castSucc).val < k.val
      · simp only [h, ↓reduceDIte]
      · simp only [h, ↓reduceDIte]
        have h2 : (σ i.castSucc).val ≠ k.val := fun heq => hne i (Fin.ext heq)
        have hnotlt : ¬ (σ i.castSucc).val - 1 < k.val := by omega
        simp only [hnotlt, ↓reduceDIte]
        omega
    have hτ_inj : ∀ i j : Fin m, τ i = τ j → i = j := by
      intro i j hij
      have h1 : σ i.castSucc = σ j.castSucc := by rw [← hτ_spec i, ← hτ_spec j, hij]
      have h2 := hinj i.castSucc j.castSucc h1
      exact Fin.ext (show i.val = j.val from congrArg (Fin.val : Fin (m + 1) → Nat) h2)
    have hτ_surj : ∀ j : Fin m, ∃ i : Fin m, τ i = j := by
      intro j
      rcases hbij (mySuccAbove k j) with ⟨x, hx⟩
      have hxne : x ≠ Fin.last m := by
        intro h
        subst h
        exact (mySuccAbove_ne k j) hx.symm
      have hxlt : x.val < m := by
        have := x.isLt
        have : x.val ≠ m := fun h => hxne (Fin.ext h)
        omega
      refine ⟨⟨x.val, hxlt⟩, ?_⟩
      have hx_eq : (⟨x.val, hxlt⟩ : Fin m).castSucc = x := Fin.ext rfl
      have h1 : mySuccAbove k (τ ⟨x.val, hxlt⟩) = mySuccAbove k j := by
        rw [hτ_spec, hx_eq, hx]
      exact mySuccAbove_inj k h1
    have hfun : (fun i : Fin m => f (σ i.castSucc)) =
        (fun i : Fin m => (fun j : Fin m => f (mySuccAbove k j)) (τ i)) := by
      funext i
      dsimp only
      rw [hτ_spec]
    rw [hfun]
    exact finSum_perm K (fun j : Fin m => f (mySuccAbove k j)) τ hτ_surj hτ_inj

/-! ### Part 1: Reynolds Averaging Produces `W`-Invariant Polynomials -/

private lemma evalPoly_finPolySum (K : CharZeroDomain) {d : Nat} :
    ∀ {n : Nat} (f : Fin n → PolyExpr K d) (x : Fin d → K.carrier),
      evalPoly K (finPolySum K f) x = finSum K (fun i => evalPoly K (f i) x)
  | 0, _, _ => rfl
  | _ + 1, f, x => by
    simp only [finPolySum, evalPoly, finSum]
    rw [evalPoly_finPolySum K (fun i => f i.castSucc) x]

private lemma evalPoly_polyPullback (K : CharZeroDomain) {d : Nat}
    (M : Fin d → Fin d → K.carrier) (p : PolyExpr K d) (x : Fin d → K.carrier) :
    evalPoly K (polyPullback K M p) x = evalPoly K p (linAct K M x) := by
  induction p with
  | const c => rfl
  | coord i =>
    simp only [polyPullback, evalPoly, linAct]
    rw [evalPoly_finPolySum]
    rfl
  | add p q ihp ihq =>
    simp only [polyPullback, evalPoly]
    rw [ihp, ihq]
  | neg p ihp =>
    simp only [polyPullback, evalPoly]
    rw [ihp]
  | mul p q ihp ihq =>
    simp only [polyPullback, evalPoly]
    rw [ihp, ihq]

private lemma part1_reynolds_invariant (K : CharZeroDomain) (d : Nat)
    (A : FinWeylAction K d) (p : PolyExpr K d) :
    IsWeylInvariant A (reynoldsPoly A p) := by
  intro w x
  simp only [reynoldsPoly, evalPoly_finPolySum, evalPoly_polyPullback, weylAct]
  have hfun : (fun v : Fin A.order => evalPoly K p (linAct K (A.mat v) (linAct K (A.mat w) x))) =
      (fun v : Fin A.order => evalPoly K p (linAct K (A.mat (A.mul v w)) x)) := by
    funext v
    rw [A.act_mul]
  rw [hfun]
  exact finSum_perm K (fun v => evalPoly K p (linAct K (A.mat v) x)) (fun v => A.mul v w)
    (fun y => ⟨A.mul y (A.inv w), by rw [A.mul_assoc, A.inv_mul, A.mul_one]⟩)
    (fun v1 v2 h => by
      have h1 := congrArg (fun z => A.mul z (A.inv w)) h
      simp only [A.mul_assoc, A.mul_inv, A.mul_one] at h1
      exact h1)

/-! ### Part 2: Weyl-Orbit Separation by Invariant Polynomials -/

private lemma finSum_const_indicator (K : CharZeroDomain) :
    ∀ {n : Nat} (P : Fin n → Prop) [DecidablePred P] (c : K.carrier) (f : Fin n → K.carrier),
      (∀ i, P i → f i = c) → (∀ i, ¬ P i → f i = K.zero) →
      ∃ m : Nat, finSum K f = K.mul (ringNatCast K.zero K.one K.add m) c ∧
        (∀ i, P i → 0 < m)
  | 0, _, _, _, _, _, _ => ⟨0, by simp only [finSum, ringNatCast, zero_mul], fun i => Fin.elim0 i⟩
  | n + 1, P, _, c, f, hT, hF => by
    rcases finSum_const_indicator K (fun i : Fin n => P i.castSucc) c (fun i => f i.castSucc)
      (fun i hi => hT i.castSucc hi) (fun i hi => hF i.castSucc hi) with ⟨m, hm, hpos⟩
    by_cases hlast : P (Fin.last n)
    · refine ⟨m + 1, ?_, fun _ _ => Nat.zero_lt_succ m⟩
      simp only [finSum, ringNatCast]
      rw [hm, hT (Fin.last n) hlast, K.right_distrib, K.one_mul]
    · refine ⟨m, ?_, fun i hi => ?_⟩
      · simp only [finSum]
        rw [hm, hF (Fin.last n) hlast, K.add_zero]
      · by_cases heq : i = Fin.last n
        · subst heq; exact (hlast hi).elim
        · have hlt : i.val < n := by
            have := i.isLt; have : i.val ≠ n := fun h => heq (Fin.ext h); omega
          have hi_eq : (⟨i.val, hlt⟩ : Fin n).castSucc = i := Fin.ext rfl
          exact hpos ⟨i.val, hlt⟩ (hi_eq.symm ▸ hi)

private def listProdPoly (K : CharZeroDomain) {d : Nat} : List (PolyExpr K d) → PolyExpr K d
  | [] => .const K.one
  | p :: ps => .mul p (listProdPoly K ps)

private lemma evalPoly_listProdPoly_ne_zero (K : CharZeroDomain) {d : Nat}
    (ps : List (PolyExpr K d)) (x : Fin d → K.carrier)
    (h : ∀ p ∈ ps, evalPoly K p x ≠ K.zero) :
    evalPoly K (listProdPoly K ps) x ≠ K.zero := by
  induction ps with
  | nil => exact K.one_ne_zero
  | cons p ps ih =>
    simp only [listProdPoly, evalPoly]
    exact mul_ne_zero K (h p (List.Mem.head _)) (ih (fun q hq => h q (List.Mem.tail _ hq)))

private lemma evalPoly_listProdPoly_eq_zero (K : CharZeroDomain) {d : Nat}
    (ps : List (PolyExpr K d)) (y : Fin d → K.carrier)
    (p : PolyExpr K d) (hp : p ∈ ps) (h0 : evalPoly K p y = K.zero) :
    evalPoly K (listProdPoly K ps) y = K.zero := by
  induction ps with
  | nil => cases hp
  | cons q qs ih =>
    simp only [listProdPoly, evalPoly]
    cases hp with
    | head => rw [h0, zero_mul]
    | tail _ hmem => rw [ih hmem, mul_zero]

private lemma exists_sep_poly_point (K : CharZeroDomain) {d : Nat}
    (x z : Fin d → K.carrier) (hne : x ≠ z) :
    ∃ p : PolyExpr K d, evalPoly K p x ≠ K.zero ∧ evalPoly K p z = K.zero := by
  have hex : ∃ i : Fin d, x i ≠ z i := by
    apply Classical.byContradiction
    intro hall
    apply hne
    funext i
    apply Classical.byContradiction
    intro hne_i
    exact hall ⟨i, hne_i⟩
  rcases hex with ⟨i, hi⟩
  refine ⟨.add (.coord i) (.neg (.const (z i))), ?_, ?_⟩
  · simp only [evalPoly]
    intro h0
    exact hi ((sub_eq_zero_iff K (x i) (z i)).mp h0)
  · simp only [evalPoly]
    exact add_right_neg K (z i)

private lemma exists_sep_poly_list (K : CharZeroDomain) {d : Nat}
    (x : Fin d → K.carrier) (zs : List (Fin d → K.carrier))
    (hne : ∀ z ∈ zs, x ≠ z) :
    ∃ q : PolyExpr K d, evalPoly K q x ≠ K.zero ∧ ∀ z ∈ zs, evalPoly K q z = K.zero := by
  induction zs with
  | nil =>
    exact ⟨.const K.one, K.one_ne_zero, fun _ h => nomatch h⟩
  | cons z zs ih =>
    rcases exists_sep_poly_point K x z (hne z (List.Mem.head _)) with ⟨p, hpx, hpz⟩
    rcases ih (fun w hw => hne w (List.Mem.tail _ hw)) with ⟨q, hqx, hqz⟩
    refine ⟨.mul p q, ?_, fun w hw => ?_⟩
    · simp only [evalPoly]; exact mul_ne_zero K hpx hqx
    · simp only [evalPoly]
      cases hw with
      | head => rw [hpz, zero_mul]
      | tail _ hmem => rw [hqz w hmem, mul_zero]

private lemma part2_orbit_separation (K : CharZeroDomain) (d : Nat)
    (A : FinWeylAction K d) (x y : Fin d → K.carrier) :
    (∀ p : PolyExpr K d, IsWeylInvariant A p → evalPoly K p x = evalPoly K p y) ↔
      WeylOrbitRel A x y := by
  classical
  constructor
  · intro hall
    apply Classical.byContradiction
    intro hnot
    let allW : List (Fin A.order) := List.finRange A.order
    let zsX : List (Fin d → K.carrier) :=
      (allW.map (fun w => weylAct A w x)).filter (fun z => decide (x ≠ z))
    let zsY : List (Fin d → K.carrier) :=
      allW.map (fun w => weylAct A w y)
    let zs : List (Fin d → K.carrier) := zsX ++ zsY
    have hne_zs : ∀ z ∈ zs, x ≠ z := by
      intro z hz
      rcases List.mem_append.mp hz with hzX | hzY
      · have hdec := (List.mem_filter.mp hzX).2
        exact of_decide_eq_true hdec
      · rcases List.mem_map.mp hzY with ⟨w, _, rfl⟩
        intro heq
        apply hnot
        refine ⟨A.inv w, ?_⟩
        rw [heq]
        simp only [weylAct]
        rw [← A.act_mul, A.inv_mul, A.act_one]
    rcases exists_sep_poly_list K x zs hne_zs with ⟨q, hqx, hqz⟩
    have heq_rey := hall (reynoldsPoly A q) (part1_reynolds_invariant K d A q)
    have hy0 : evalPoly K (reynoldsPoly A q) y = K.zero := by
      simp only [reynoldsPoly, evalPoly_finPolySum, evalPoly_polyPullback]
      apply finSum_zero
      intro w
      apply hqz (weylAct A w y)
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨w, List.mem_finRange w, rfl⟩
    have hx_ne : evalPoly K (reynoldsPoly A q) x ≠ K.zero := by
      simp only [reynoldsPoly, evalPoly_finPolySum, evalPoly_polyPullback]
      rcases finSum_const_indicator K (fun w : Fin A.order => weylAct A w x = x)
        (evalPoly K q x) (fun w => evalPoly K q (weylAct A w x))
        (fun w hw => by rw [hw])
        (fun w hw => by
          apply hqz (weylAct A w x)
          apply List.mem_append_left
          exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨w, List.mem_finRange w, rfl⟩,
            decide_eq_true (fun h => hw h.symm)⟩) with ⟨m, hm, hpos⟩
      change (finSum K fun w => evalPoly K q (weylAct A w x)) ≠ K.zero
      rw [hm]
      have hm_pos : 0 < m := hpos A.one (A.act_one x)
      exact mul_ne_zero K (K.natCast_ne_zero m hm_pos) hqx
    exact hx_ne (heq_rey.trans hy0)
  · rintro ⟨w, rfl⟩ p hinv
    exact (hinv w x).symm

/-! ### Part 3: Explicit Harish-Chandra Parametrization `a_C^* / W ≃ G_hat^sph` -/

private lemma part3_spherical_bijection (K : CharZeroDomain) (d : Nat)
    (A : FinWeylAction K d) (S : SphericalSystem K d A) :
    (∃ e : WeylQuot A → S.SphDual,
      IsBijective e ∧ ∀ x : Fin d → K.carrier, e (Quot.mk (WeylOrbitRel A) x) = S.sphRep x) ∧
    (∀ x y : Fin d → K.carrier, S.sphRep x = S.sphRep y ↔ WeylOrbitRel A x y) := by
  have hiff : ∀ x y : Fin d → K.carrier, S.sphRep x = S.sphRep y ↔ WeylOrbitRel A x y := by
    intro x y
    constructor
    · intro hrep
      rw [← part2_orbit_separation K d A x y]
      intro p hinv
      rcases S.hcImg_surj p hinv with ⟨δ, hδ⟩
      rw [← hδ x, ← hδ y, ← S.hcChar_sphRep x δ, ← S.hcChar_sphRep y δ, hrep]
    · intro horb
      apply S.hcChar_inj
      funext δ
      rw [S.hcChar_sphRep x δ, S.hcChar_sphRep y δ]
      exact (part2_orbit_separation K d A x y).mpr horb (S.hcImg δ) (S.hcImg_inv δ)
  refine ⟨⟨Quot.lift S.sphRep (fun x y h => (hiff x y).mpr h), ⟨?_, ?_⟩, fun _ => rfl⟩, hiff⟩
  · intro q1 q2
    induction q1 using Quot.ind with
    | _ x =>
      induction q2 using Quot.ind with
      | _ y =>
        intro heq
        exact Quot.sound ((hiff x y).mp heq)
  · intro π
    rcases S.subrep_surj π with ⟨x, hx⟩
    refine ⟨Quot.mk (WeylOrbitRel A) x, ?_⟩
    apply S.hcChar_inj
    funext δ
    rw [S.hcChar_sphRep x δ, hx δ]

/-! ### Part 4: Explicit Rank-1 `SL_2(ℝ)` Casimir Parametrization -/

private lemma sl2_act_zero (K : CharZeroDomain) (x : Fin 1 → K.carrier) :
    weylAct (sl2WeylAction K) ⟨0, Nat.zero_lt_succ 1⟩ x ⟨0, Nat.zero_lt_succ 0⟩ =
      x ⟨0, Nat.zero_lt_succ 0⟩ := by
  change K.add K.zero (K.mul K.one (x ⟨0, Nat.zero_lt_succ 0⟩)) = x ⟨0, Nat.zero_lt_succ 0⟩
  rw [K.zero_add, K.one_mul]

private lemma sl2_act_one (K : CharZeroDomain) (x : Fin 1 → K.carrier) :
    weylAct (sl2WeylAction K) ⟨1, Nat.lt_succ_self 1⟩ x ⟨0, Nat.zero_lt_succ 0⟩ =
      K.neg (x ⟨0, Nat.zero_lt_succ 0⟩) := by
  change K.add K.zero (K.mul (K.neg K.one) (x ⟨0, Nat.zero_lt_succ 0⟩)) =
    K.neg (x ⟨0, Nat.zero_lt_succ 0⟩)
  rw [K.zero_add, neg_mul, K.one_mul]

private lemma part4_sl2_casimir (K : CharZeroDomain) (ρ : K.carrier) :
    IsWeylInvariant (sl2WeylAction K) (sl2CasimirPoly K ρ) ∧
    (∀ x y : Fin 1 → K.carrier,
      evalPoly K (sl2CasimirPoly K ρ) x = evalPoly K (sl2CasimirPoly K ρ) y ↔
        WeylOrbitRel (sl2WeylAction K) x y) := by
  have hinv : IsWeylInvariant (sl2WeylAction K) (sl2CasimirPoly K ρ) := by
    intro w x
    match w with
    | ⟨0, _⟩ =>
      simp only [sl2CasimirPoly, evalPoly, sl2_act_zero]
    | ⟨1, _⟩ =>
      simp only [sl2CasimirPoly, evalPoly, sl2_act_one]
      rw [neg_mul, mul_neg, neg_neg]
  refine ⟨hinv, fun x y => ?_⟩
  constructor
  · intro heq
    simp only [sl2CasimirPoly, evalPoly] at heq
    have hsq : K.mul (x ⟨0, Nat.zero_lt_succ 0⟩) (x ⟨0, Nat.zero_lt_succ 0⟩) =
        K.mul (y ⟨0, Nat.zero_lt_succ 0⟩) (y ⟨0, Nat.zero_lt_succ 0⟩) :=
      add_right_cancel K heq
    let a := x ⟨0, Nat.zero_lt_succ 0⟩
    let b := y ⟨0, Nat.zero_lt_succ 0⟩
    have hprod : K.mul (K.add a (K.neg b)) (K.add a b) = K.zero := by
      rw [K.right_distrib, K.left_distrib, K.left_distrib, neg_mul, neg_mul]
      rw [K.mul_comm b a]
      -- (a*a + a*b) + (-(a*b) + -(b*b)) = a*a - b*b = 0
      rw [K.add_assoc (K.mul a a) (K.mul a b), ← K.add_assoc (K.mul a b) (K.neg (K.mul a b)),
        add_right_neg, K.zero_add, hsq, add_right_neg]
    rcases K.mul_eq_zero _ _ hprod with h1 | h2
    · have hab : a = b := (sub_eq_zero_iff K a b).mp h1
      refine ⟨⟨0, Nat.zero_lt_succ 1⟩, ?_⟩
      funext i
      match i with
      | ⟨0, _⟩ => rw [sl2_act_zero]; exact hab
    · have hab : a = K.neg b := (add_eq_zero_iff K a b).mp h2
      refine ⟨⟨1, Nat.lt_succ_self 1⟩, ?_⟩
      funext i
      match i with
      | ⟨0, _⟩ => rw [sl2_act_one]; change K.neg a = b; rw [hab, neg_neg]
  · rintro ⟨w, rfl⟩
    exact (hinv w x).symm

end OMA.P_mo_282027

theorem OMA.solution : type_of% @OMA.S_mo_282027.main :=
  ⟨OMA.P_mo_282027.part1_reynolds_invariant,
   OMA.P_mo_282027.part2_orbit_separation,
   OMA.P_mo_282027.part3_spherical_bijection,
   OMA.P_mo_282027.part4_sl2_casimir⟩

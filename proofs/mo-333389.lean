import OMAStatements.S_mo_333389

namespace OMA.S_mo_333389_Proof

open OMA.S_mo_333389

private lemma part1 (G H : Grp) (Q X : Type) (P : QuotientProj G H Q) (f : X → Q) :
    ((∃ f_lift : X → G.carrier, ∀ x : X, P.pi (f_lift x) = f x) ↔
      Nonempty (∀ x : X, { g : G.carrier // P.pi g = f x })) ∧
    (∀ f1 f2 : X → G.carrier,
      (∀ x : X, P.pi (f1 x) = f x) →
      (∀ x : X, P.pi (f2 x) = f x) →
      ∀ x : X, ∃ h : H.carrier, G.mul (f1 x) (P.incl h) = f2 x ∧
        ∀ h' : H.carrier, G.mul (f1 x) (P.incl h') = f2 x → h' = h) := by
  constructor
  · constructor
    · rintro ⟨f_lift, hf⟩
      exact ⟨fun x => ⟨f_lift x, hf x⟩⟩
    · rintro ⟨s⟩
      exact ⟨fun x => (s x).1, fun x => (s x).2⟩
  · intro f1 f2 hf1 hf2 x
    have hpi : P.pi (f1 x) = P.pi (f2 x) := by rw [hf1 x, hf2 x]
    rcases (P.pi_eq_iff (f1 x) (f2 x)).1 hpi with ⟨h, hh⟩
    refine ⟨h, hh, fun h' hh' => ?_⟩
    have heq : G.mul (f1 x) (P.incl h') = G.mul (f1 x) (P.incl h) := by rw [hh', hh]
    have hcan := congrArg (fun z => G.mul (G.inv (f1 x)) z) heq
    rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul, G.one_mul] at hcan
    exact P.incl_inj h' h hcan

private lemma part2 (A B C : PointedSet) (E : ExactPointedSeq A B C)
    (hA : ∀ a : A.carrier, a = A.pt) (hC : ∀ c : C.carrier, c = C.pt)
    (b : B.carrier) : b = B.pt := by
  rcases E.exact b (hC (E.q b)) with ⟨a, ha⟩
  rw [← ha, hA a, E.iota_pt]

private lemma finSum_eq_zero (D : IntDomain) (f : Nat → D.carrier) :
    ∀ n : Nat, (∀ i : Nat, i < n → f i = D.zero) → finSum D f n = D.zero
  | 0, _ => rfl
  | n + 1, h => by
    simp only [finSum]
    rw [finSum_eq_zero D f n (fun i hi => h i (by omega)), h n (by omega), D.zero_add]

private lemma finSum_single (D : IntDomain) (f : Nat → D.carrier) (k : Nat) :
    ∀ n : Nat, k < n → (∀ i : Nat, i < n → i ≠ k → f i = D.zero) → finSum D f n = f k
  | 0, hk, _ => by omega
  | n + 1, hk, h => by
    simp only [finSum]
    by_cases hkn : k = n
    · subst hkn
      rw [finSum_eq_zero D f k (fun i hi => h i (by omega) (by omega)), D.zero_add]
    · rw [finSum_single D f k n (by omega) (fun i hi hne => h i (by omega) hne),
          h n (by omega) (fun heq => hkn heq.symm), D.add_zero]

private lemma exists_max_nonzero (D : IntDomain) (p : Poly D) (h0 : p.coeff 0 ≠ D.zero) :
    ∃ d : Nat, p.coeff d ≠ D.zero ∧ ∀ i : Nat, d < i → p.coeff i = D.zero := by
  suffices h : ∀ B : Nat, (∀ i : Nat, B < i → p.coeff i = D.zero) →
      ∃ d : Nat, p.coeff d ≠ D.zero ∧ ∀ i : Nat, d < i → p.coeff i = D.zero from
    h p.bound p.coeff_gt
  intro B
  induction B with
  | zero =>
    intro hB
    exact ⟨0, h0, hB⟩
  | succ m ih =>
    intro hB
    cases D.decZero (p.coeff (m + 1)) with
    | isTrue hz =>
      apply ih
      intro i hi
      by_cases him : i = m + 1
      · subst him; exact hz
      · exact hB i (by omega)
    | isFalse hnz =>
      exact ⟨m + 1, hnz, hB⟩

private lemma polyMul_coeff_zero (D : IntDomain) (p q : Poly D) :
    (polyMul D p q).coeff 0 = D.mul (p.coeff 0) (q.coeff 0) := by
  simp only [polyMul, finSum, D.zero_add, Nat.sub_zero]

private lemma part3 (D : IntDomain) (u : Poly D) (hu : IsPolyUnit D u) :
    u.coeff 0 ≠ D.zero ∧ ∀ i : Nat, 0 < i → u.coeff i = D.zero := by
  rcases hu with ⟨v, huv⟩
  have h00 : D.mul (u.coeff 0) (v.coeff 0) = D.one := by
    have h := huv 0
    rw [polyMul_coeff_zero] at h
    exact h
  have hu0 : u.coeff 0 ≠ D.zero := by
    intro h
    rw [h, D.zero_mul] at h00
    exact D.one_ne_zero h00.symm
  have hv0 : v.coeff 0 ≠ D.zero := by
    intro h
    rw [h, D.mul_zero] at h00
    exact D.one_ne_zero h00.symm
  refine ⟨hu0, ?_⟩
  rcases exists_max_nonzero D u hu0 with ⟨du, hdu_nz, hdu_gt⟩
  rcases exists_max_nonzero D v hv0 with ⟨dv, hdv_nz, hdv_gt⟩
  have hdu0 : du = 0 := by
    by_cases hne : du = 0
    · exact hne
    · exfalso
      have hpos : 0 < du + dv := by omega
      have hcoeff : (polyMul D u v).coeff (du + dv) = D.mul (u.coeff du) (v.coeff dv) := by
        simp only [polyMul]
        have hsingle := finSum_single D
          (fun i => D.mul (u.coeff i) (v.coeff (du + dv - i))) du (du + dv + 1) (by omega)
          (fun i _ hine => by
            by_cases hlt : du < i
            · rw [hdu_gt i hlt, D.zero_mul]
            · rw [hdv_gt (du + dv - i) (by omega), D.mul_zero])
        rw [hsingle, show du + dv - du = dv by omega]
      have hzero : (polyMul D u v).coeff (du + dv) = D.zero := by
        have h := huv (du + dv)
        rw [h]
        simp only [polyConst]
        cases hdd : du + dv with
        | zero => omega
        | succ _ => rfl
      rw [hcoeff] at hzero
      rcases D.mul_eq_zero _ _ hzero with h1 | h2
      · exact hdu_nz h1
      · exact hdv_nz h2
  intro i hi
  exact hdu_gt i (by omega)

private lemma polyMul_const (D : IntDomain) (a b : D.carrier) :
    PolyEq (polyMul D (polyConst D a) (polyConst D b)) (polyConst D (D.mul a b)) := by
  intro i
  cases i with
  | zero =>
    rw [polyMul_coeff_zero]
    rfl
  | succ m =>
    simp only [polyMul, polyConst]
    apply finSum_eq_zero
    intro j _
    cases j with
    | zero =>
      simp only [Nat.sub_zero, D.mul_zero]
    | succ _ =>
      simp only [D.zero_mul]

private lemma polyMul_congr (D : IntDomain) {p1 p2 q1 q2 : Poly D}
    (hp : PolyEq p1 p2) (hq : PolyEq q1 q2) :
    PolyEq (polyMul D p1 q1) (polyMul D p2 q2) := by
  intro k
  simp only [polyMul]
  have hfun : (fun i => D.mul (p1.coeff i) (q1.coeff (k - i))) =
      (fun i => D.mul (p2.coeff i) (q2.coeff (k - i))) := by
    funext i
    rw [hp i, hq (k - i)]
  rw [hfun]

private lemma polyPow_const (D : IntDomain) (r : D.carrier) :
    ∀ n : Nat, PolyEq (polyPow D (polyConst D r) n) (polyConst D (domPow D r n))
  | 0 => fun _ => rfl
  | n + 1 => by
    intro i
    simp only [polyPow, domPow]
    have h1 := polyMul_congr D (p1 := polyConst D r) (p2 := polyConst D r)
      (fun _ => rfl) (polyPow_const D r n) i
    have h2 := polyMul_const D r (domPow D r n) i
    exact h1.trans h2

private lemma part4 (D : IntDomain) (n : Nat)
    (hinv : ∀ c : D.carrier, c ≠ D.zero → ∃ inv_c : D.carrier, D.mul c inv_c = D.one)
    (hroot : ∀ c : D.carrier, c ≠ D.zero → ∃ r : D.carrier, domPow D r n = c)
    (u : Poly D) (hu : IsPolyUnit D u) :
    ∃ w : Poly D, IsPolyUnit D w ∧ PolyEq (polyPow D w n) u := by
  rcases part3 D u hu with ⟨hu0, hu_gt⟩
  rcases hroot (u.coeff 0) hu0 with ⟨r, hr⟩
  cases n with
  | zero =>
    refine ⟨polyConst D D.one, ⟨polyConst D D.one, ?_⟩, ?_⟩
    · intro i
      have h := polyMul_const D D.one D.one i
      rw [D.one_mul] at h
      exact h
    · intro i
      cases i with
      | zero => exact hr
      | succ m => exact (hu_gt (m + 1) (by omega)).symm
  | succ m =>
    have hr0 : r ≠ D.zero := by
      intro h
      simp only [domPow] at hr
      rw [h, D.zero_mul] at hr
      exact hu0 hr.symm
    rcases hinv r hr0 with ⟨inv_r, hinv_r⟩
    refine ⟨polyConst D r, ⟨polyConst D inv_r, ?_⟩, ?_⟩
    · intro i
      have h := polyMul_const D r inv_r i
      rw [hinv_r] at h
      exact h
    · intro i
      have h1 := polyPow_const D r (m + 1) i
      rw [h1, hr]
      cases i with
      | zero => rfl
      | succ k => exact (hu_gt (k + 1) (by omega)).symm

private lemma deg_grpPow (L : Grp) (degL : GradedUnitGrp L) (v : L.carrier) :
    ∀ n : Nat, degL.deg (grpPow L v n) = (n : Int) * degL.deg v
  | 0 => by simp [grpPow, degL.deg_one]
  | n + 1 => by
    simp only [grpPow, degL.deg_mul, deg_grpPow L degL v n]
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul, Int.add_comm]

private lemma part5 (L : Grp) (degL : GradedUnitGrp L) (t : L.carrier)
    (ht : degL.deg t = 1) (n : Nat) (hn : 2 ≤ n) :
    ¬ ∃ v : L.carrier, grpPow L v n = t := by
  rintro ⟨v, hv⟩
  have h1 : (n : Int) * degL.deg v = 1 := by
    rw [← deg_grpPow L degL v n, hv, ht]
  have hdv : degL.deg v ≤ -1 ∨ degL.deg v = 0 ∨ 1 ≤ degL.deg v := by omega
  rcases hdv with hneg | hzero | hpos
  · have : (n : Int) * degL.deg v ≤ (n : Int) * (-1) :=
      Int.mul_le_mul_of_nonneg_left hneg (by omega)
    omega
  · rw [hzero, Int.mul_zero] at h1
    omega
  · have : (n : Int) * 1 ≤ (n : Int) * degL.deg v :=
      Int.mul_le_mul_of_nonneg_left hpos (by omega)
    omega

end OMA.S_mo_333389_Proof

theorem OMA.solution : type_of% @OMA.S_mo_333389.main :=
  ⟨OMA.S_mo_333389_Proof.part1,
   OMA.S_mo_333389_Proof.part2,
   OMA.S_mo_333389_Proof.part3,
   OMA.S_mo_333389_Proof.part4,
   OMA.S_mo_333389_Proof.part5⟩

import OMAStatements.S_mo_346027

namespace OMA.S_mo_346027.Proof

open OMA.S_mo_346027

/-! ## Section 1: Basic FinField algebra -/

private instance (F : FinField) : Std.Associative F.add := ⟨F.add_assoc⟩
private instance (F : FinField) : Std.Commutative F.add := ⟨F.add_comm⟩
private instance (F : FinField) : Std.Associative F.mul := ⟨F.mul_assoc⟩
private instance (F : FinField) : Std.Commutative F.mul := ⟨F.mul_comm⟩

private theorem add_zero (F : FinField) (a : F.Carrier) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem add_right_neg (F : FinField) (a : F.Carrier) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private theorem add_left_cancel (F : FinField) {a b c : F.Carrier}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

private theorem neg_eq_of_add_eq_zero (F : FinField) {a b : F.Carrier}
    (h : F.add a b = F.zero) : b = F.neg a := by
  apply add_left_cancel F (a := a)
  rw [h, add_right_neg]

private theorem neg_zero (F : FinField) : F.neg F.zero = F.zero :=
  (neg_eq_of_add_eq_zero F (F.zero_add F.zero)).symm

private theorem neg_neg (F : FinField) (a : F.Carrier) : F.neg (F.neg a) = a :=
  (neg_eq_of_add_eq_zero F (F.add_left_neg a)).symm

private theorem neg_add (F : FinField) (a b : F.Carrier) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  symm; apply neg_eq_of_add_eq_zero F
  calc F.add (F.add a b) (F.add (F.neg a) (F.neg b))
      = F.add (F.add a (F.neg a)) (F.add b (F.neg b)) := by ac_rfl
    _ = F.zero := by rw [add_right_neg, add_right_neg, F.zero_add]

private theorem mul_one (F : FinField) (a : F.Carrier) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem right_distrib (F : FinField) (a b c : F.Carrier) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem mul_zero (F : FinField) (a : F.Carrier) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, add_zero]
  exact add_left_cancel F h

private theorem zero_mul (F : FinField) (a : F.Carrier) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero]

private theorem mul_neg (F : FinField) (a b : F.Carrier) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply neg_eq_of_add_eq_zero F
  rw [← F.left_distrib, add_right_neg, mul_zero]

private theorem neg_mul (F : FinField) (a b : F.Carrier) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]

private theorem inv_mul_cancel (F : FinField) (a : F.Carrier) (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

private theorem mul_eq_zero_iff (F : FinField) {a b : F.Carrier} :
    F.mul a b = F.zero ↔ a = F.zero ∨ b = F.zero := by
  constructor
  · intro h
    cases F.decEq a F.zero with
    | isTrue ha => exact Or.inl ha
    | isFalse ha =>
      right
      have h1 := congrArg (F.mul (F.inv a)) h
      rw [← F.mul_assoc, inv_mul_cancel F a ha, F.one_mul, mul_zero] at h1
      exact h1
  · rintro (rfl | rfl)
    · exact zero_mul F b
    · exact mul_zero F a

private theorem mul_ne_zero (F : FinField) {a b : F.Carrier}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  intro h
  rcases (mul_eq_zero_iff F).mp h with h1 | h2
  · exact ha h1
  · exact hb h2

private theorem inv_ne_zero (F : FinField) {a : F.Carrier} (ha : a ≠ F.zero) :
    F.inv a ≠ F.zero := by
  intro h
  have h1 := F.mul_inv_cancel a ha
  rw [h, mul_zero] at h1
  exact F.zero_ne_one h1

private theorem mul_left_cancel (F : FinField) {a b c : F.Carrier}
    (ha : a ≠ F.zero) (h : F.mul a b = F.mul a c) : b = c := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel F a ha, F.one_mul, F.one_mul] at h1
  exact h1

private theorem q_ge_two (F : FinField) : 2 ≤ q F := by
  have h0 : F.zero ∈ F.elems := F.elems_complete F.zero
  have h1 : F.one ∈ F.elems := F.elems_complete F.one
  cases h : F.elems with
  | nil => rw [h] at h0; cases h0
  | cons x xs =>
    cases xs with
    | nil =>
      rw [h] at h0 h1
      have hx0 : F.zero = x := List.mem_singleton.mp h0
      have hx1 : F.one = x := List.mem_singleton.mp h1
      exact absurd (hx0.trans hx1.symm) F.zero_ne_one
    | cons y ys =>
      simp only [q, h, List.length]; omega

/-! ## Section 2: GL2 group laws and homogeneous coordinates for P1 -/

private theorem gl2_ext (F : FinField) {g h : GL2 F}
    (ha : g.a = h.a) (hb : g.b = h.b) (hc : g.c = h.c) (hd : g.d = h.d) : g = h := by
  cases g; cases h; simp only at ha hb hc hd; subst ha; subst hb; subst hc; subst hd; rfl

private theorem gl2_mul_inv (F : FinField) (g : GL2 F) :
    gl2Mul F g (gl2Inv F g) = gl2One F := by
  let δ := det2 F g.a g.b g.c g.d
  let δi := F.inv δ
  have hδ : F.mul δi δ = F.one := inv_mul_cancel F δ g.det_ne_zero
  apply gl2_ext
  · change F.add (F.mul g.a (F.mul δi g.d)) (F.mul g.b (F.mul δi (F.neg g.c))) = F.one
    have t1 : F.mul g.a (F.mul δi g.d) = F.mul δi (F.mul g.a g.d) := by ac_rfl
    have t2 : F.mul g.b (F.mul δi (F.neg g.c)) = F.mul δi (F.neg (F.mul g.b g.c)) := by
      rw [mul_neg, mul_neg, mul_neg]; congr 1; ac_rfl
    rw [t1, t2, ← F.left_distrib]; exact hδ
  · change F.add (F.mul g.a (F.mul δi (F.neg g.b))) (F.mul g.b (F.mul δi g.a)) = F.zero
    have t1 : F.mul g.a (F.mul δi (F.neg g.b)) = F.neg (F.mul g.b (F.mul δi g.a)) := by
      rw [mul_neg, mul_neg]; congr 1; ac_rfl
    rw [t1, F.add_left_neg]
  · change F.add (F.mul g.c (F.mul δi g.d)) (F.mul g.d (F.mul δi (F.neg g.c))) = F.zero
    have t2 : F.mul g.d (F.mul δi (F.neg g.c)) = F.neg (F.mul g.c (F.mul δi g.d)) := by
      rw [mul_neg, mul_neg]; congr 1; ac_rfl
    rw [t2, add_right_neg]
  · change F.add (F.mul g.c (F.mul δi (F.neg g.b))) (F.mul g.d (F.mul δi g.a)) = F.one
    have t1 : F.mul g.c (F.mul δi (F.neg g.b)) = F.mul δi (F.neg (F.mul g.b g.c)) := by
      rw [mul_neg, mul_neg, mul_neg]; congr 1; ac_rfl
    have t2 : F.mul g.d (F.mul δi g.a) = F.mul δi (F.mul g.a g.d) := by ac_rfl
    rw [t1, t2, F.add_comm, ← F.left_distrib]; exact hδ

private theorem gl2_inv_mul (F : FinField) (g : GL2 F) :
    gl2Mul F (gl2Inv F g) g = gl2One F := by
  let δ := det2 F g.a g.b g.c g.d
  let δi := F.inv δ
  have hδ : F.mul δi δ = F.one := inv_mul_cancel F δ g.det_ne_zero
  apply gl2_ext
  · change F.add (F.mul (F.mul δi g.d) g.a) (F.mul (F.mul δi (F.neg g.b)) g.c) = F.one
    have t1 : F.mul (F.mul δi g.d) g.a = F.mul δi (F.mul g.a g.d) := by ac_rfl
    have t2 : F.mul (F.mul δi (F.neg g.b)) g.c = F.mul δi (F.neg (F.mul g.b g.c)) := by
      rw [mul_neg, neg_mul, mul_neg]; congr 1; ac_rfl
    rw [t1, t2, ← F.left_distrib]; exact hδ
  · change F.add (F.mul (F.mul δi g.d) g.b) (F.mul (F.mul δi (F.neg g.b)) g.d) = F.zero
    have t2 : F.mul (F.mul δi (F.neg g.b)) g.d = F.neg (F.mul (F.mul δi g.d) g.b) := by
      rw [mul_neg, neg_mul]; congr 1; ac_rfl
    rw [t2, add_right_neg]
  · change F.add (F.mul (F.mul δi (F.neg g.c)) g.a) (F.mul (F.mul δi g.a) g.c) = F.zero
    have t1 : F.mul (F.mul δi (F.neg g.c)) g.a = F.neg (F.mul (F.mul δi g.a) g.c) := by
      rw [mul_neg, neg_mul]; congr 1; ac_rfl
    rw [t1, F.add_left_neg]
  · change F.add (F.mul (F.mul δi (F.neg g.c)) g.b) (F.mul (F.mul δi g.a) g.d) = F.one
    have t1 : F.mul (F.mul δi (F.neg g.c)) g.b = F.mul δi (F.neg (F.mul g.b g.c)) := by
      rw [mul_neg, neg_mul, mul_neg]; congr 1; ac_rfl
    have t2 : F.mul (F.mul δi g.a) g.d = F.mul δi (F.mul g.a g.d) := by ac_rfl
    rw [t1, t2, F.add_comm, ← F.left_distrib]; exact hδ

private def toVec (F : FinField) : P1 F → F.Carrier × F.Carrier
  | P1.inf => (F.one, F.zero)
  | P1.pt u => (u, F.one)

private def ofVec (F : FinField) (v : F.Carrier × F.Carrier) : P1 F :=
  match F.decEq v.2 F.zero with
  | isTrue _ => P1.inf
  | isFalse _ => P1.pt (F.mul v.1 (F.inv v.2))

private def matVec (F : FinField) (g : GL2 F) (v : F.Carrier × F.Carrier) : F.Carrier × F.Carrier :=
  (F.add (F.mul g.a v.1) (F.mul g.b v.2), F.add (F.mul g.c v.1) (F.mul g.d v.2))

private theorem gl2ActP1_eq_ofVec (F : FinField) (g : GL2 F) (L : P1 F) :
    gl2ActP1 F g L = ofVec F (matVec F g (toVec F L)) := by
  cases L with
  | inf =>
    dsimp only [gl2ActP1, ofVec, matVec, toVec]
    rw [mul_one F, mul_zero F, add_zero F, mul_one F, mul_zero F, add_zero F]
    cases F.decEq g.c F.zero <;> rfl
  | pt u =>
    dsimp only [gl2ActP1, ofVec, matVec, toVec]
    rw [mul_one F, mul_one F]
    cases F.decEq (F.add (F.mul g.c u) g.d) F.zero <;> rfl

private theorem ofVec_smul (F : FinField) {c : F.Carrier} (hc : c ≠ F.zero) (v : F.Carrier × F.Carrier) :
    ofVec F (F.mul c v.1, F.mul c v.2) = ofVec F v := by
  simp only [ofVec]
  cases F.decEq v.2 F.zero with
  | isTrue hv =>
    have hcv : F.mul c v.2 = F.zero := by rw [hv, mul_zero]
    cases F.decEq (F.mul c v.2) F.zero with
    | isTrue _ => rfl
    | isFalse hne => exact absurd hcv hne
  | isFalse hv =>
    have hcv : F.mul c v.2 ≠ F.zero := mul_ne_zero F hc hv
    cases F.decEq (F.mul c v.2) F.zero with
    | isTrue heq => exact absurd heq hcv
    | isFalse _ =>
      dsimp only
      congr 1
      have hinv : F.inv (F.mul c v.2) = F.mul (F.inv c) (F.inv v.2) := by
        apply mul_left_cancel F hcv
        rw [F.mul_inv_cancel _ hcv]
        symm
        calc F.mul (F.mul c v.2) (F.mul (F.inv c) (F.inv v.2))
            = F.mul (F.mul c (F.inv c)) (F.mul v.2 (F.inv v.2)) := by ac_rfl
          _ = F.one := by rw [F.mul_inv_cancel c hc, F.mul_inv_cancel v.2 hv, F.one_mul]
      rw [hinv]
      calc F.mul (F.mul c v.1) (F.mul (F.inv c) (F.inv v.2))
          = F.mul (F.mul c (F.inv c)) (F.mul v.1 (F.inv v.2)) := by ac_rfl
        _ = F.mul v.1 (F.inv v.2) := by rw [F.mul_inv_cancel c hc, F.one_mul]

private theorem matVec_smul (F : FinField) (g : GL2 F) (c : F.Carrier) (v : F.Carrier × F.Carrier) :
    matVec F g (F.mul c v.1, F.mul c v.2) = (F.mul c (matVec F g v).1, F.mul c (matVec F g v).2) := by
  simp only [matVec, F.left_distrib]
  apply Prod.ext
  · congr 1 <;> ac_rfl
  · congr 1 <;> ac_rfl

private theorem matVec_mul (F : FinField) (g h : GL2 F) (v : F.Carrier × F.Carrier) :
    matVec F (gl2Mul F g h) v = matVec F g (matVec F h v) := by
  simp only [matVec, gl2Mul, F.left_distrib, right_distrib]
  apply Prod.ext
  · have h1 : F.mul (F.mul g.a h.a) v.1 = F.mul g.a (F.mul h.a v.1) := by ac_rfl
    have h2 : F.mul (F.mul g.b h.c) v.1 = F.mul g.b (F.mul h.c v.1) := by ac_rfl
    have h3 : F.mul (F.mul g.a h.b) v.2 = F.mul g.a (F.mul h.b v.2) := by ac_rfl
    have h4 : F.mul (F.mul g.b h.d) v.2 = F.mul g.b (F.mul h.d v.2) := by ac_rfl
    rw [h1, h2, h3, h4]; ac_rfl
  · have h1 : F.mul (F.mul g.c h.a) v.1 = F.mul g.c (F.mul h.a v.1) := by ac_rfl
    have h2 : F.mul (F.mul g.d h.c) v.1 = F.mul g.d (F.mul h.c v.1) := by ac_rfl
    have h3 : F.mul (F.mul g.c h.b) v.2 = F.mul g.c (F.mul h.b v.2) := by ac_rfl
    have h4 : F.mul (F.mul g.d h.d) v.2 = F.mul g.d (F.mul h.d v.2) := by ac_rfl
    rw [h1, h2, h3, h4]; ac_rfl

private theorem matVec_ne_zero (F : FinField) (g : GL2 F) {v : F.Carrier × F.Carrier}
    (hv : v.1 ≠ F.zero ∨ v.2 ≠ F.zero) :
    (matVec F g v).1 ≠ F.zero ∨ (matVec F g v).2 ≠ F.zero := by
  have h1 : matVec F (gl2Inv F g) (matVec F g v) = v := by
    rw [← matVec_mul, gl2_inv_mul]
    simp only [matVec, gl2One, F.one_mul, zero_mul, add_zero, F.zero_add]
  by_cases h : (matVec F g v).1 = F.zero ∧ (matVec F g v).2 = F.zero
  · exfalso
    have h0 : matVec F g v = (F.zero, F.zero) := Prod.ext h.1 h.2
    rw [h0] at h1
    simp only [matVec, mul_zero, F.zero_add] at h1
    rcases hv with hv1 | hv2
    · exact hv1 (congrArg Prod.fst h1).symm
    · exact hv2 (congrArg Prod.snd h1).symm
  · cases F.decEq (matVec F g v).1 F.zero with
    | isFalse hne => exact Or.inl hne
    | isTrue heq =>
      right; intro h2; exact h ⟨heq, h2⟩

private theorem toVec_ofVec_smul (F : FinField) {v : F.Carrier × F.Carrier}
    (hv : v.1 ≠ F.zero ∨ v.2 ≠ F.zero) :
    ∃ c : F.Carrier, c ≠ F.zero ∧ toVec F (ofVec F v) = (F.mul c v.1, F.mul c v.2) := by
  simp only [ofVec]
  cases F.decEq v.2 F.zero with
  | isTrue hv2 =>
    have hv1 : v.1 ≠ F.zero := by
      rcases hv with h1 | h2
      · exact h1
      · exact absurd hv2 h2
    refine ⟨F.inv v.1, inv_ne_zero F hv1, ?_⟩
    simp only [toVec, hv2, mul_zero, inv_mul_cancel F v.1 hv1]
  | isFalse hv2 =>
    refine ⟨F.inv v.2, inv_ne_zero F hv2, ?_⟩
    simp only [toVec, inv_mul_cancel F v.2 hv2]
    congr 1; exact F.mul_comm _ _

private theorem gl2ActP1_one (F : FinField) (L : P1 F) : gl2ActP1 F (gl2One F) L = L := by
  cases L with
  | inf =>
    simp only [gl2ActP1, gl2One]
    cases F.decEq F.zero F.zero with
    | isTrue _ => rfl
    | isFalse h => exact absurd rfl h
  | pt u =>
    dsimp only [gl2ActP1, gl2One]
    rw [F.one_mul, zero_mul F, add_zero F, F.zero_add]
    cases F.decEq F.one F.zero with
    | isTrue h => exact absurd h.symm F.zero_ne_one
    | isFalse _ =>
      have hinv1 : F.inv F.one = F.one := by
        have h := F.mul_inv_cancel F.one (fun h => F.zero_ne_one h.symm)
        rw [F.one_mul] at h; exact h
      rw [hinv1, mul_one]

private theorem gl2ActP1_mul (F : FinField) (g h : GL2 F) (L : P1 F) :
    gl2ActP1 F (gl2Mul F g h) L = gl2ActP1 F g (gl2ActP1 F h L) := by
  rw [gl2ActP1_eq_ofVec, gl2ActP1_eq_ofVec, gl2ActP1_eq_ofVec, matVec_mul]
  have hL : (toVec F L).1 ≠ F.zero ∨ (toVec F L).2 ≠ F.zero := by
    cases L with
    | inf => exact Or.inl (fun h => F.zero_ne_one h.symm)
    | pt _ => exact Or.inr (fun h => F.zero_ne_one h.symm)
  have hhv := matVec_ne_zero F h hL
  obtain ⟨c, hc, hto⟩ := toVec_ofVec_smul F hhv
  rw [hto, matVec_smul, ofVec_smul F hc]

private theorem gl2ActP1_inv_left (F : FinField) (g : GL2 F) (L : P1 F) :
    gl2ActP1 F (gl2Inv F g) (gl2ActP1 F g L) = L := by
  rw [← gl2ActP1_mul, gl2_inv_mul, gl2ActP1_one]

private theorem gl2ActP1_inv_right (F : FinField) (g : GL2 F) (L : P1 F) :
    gl2ActP1 F g (gl2ActP1 F (gl2Inv F g) L) = L := by
  rw [← gl2ActP1_mul, gl2_mul_inv, gl2ActP1_one]

/-! ## Section 3: List counting and bijection helpers -/

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp only [List.foldl, Int.add_zero]
  | cons a as ih =>
    simp only [List.foldl]
    rw [ih (init + f a), ih (0 + f a), Int.zero_add, Int.add_assoc]

private theorem foldl_add_congr {α : Type} (l : List α) {f g : α → Int}
    (h : ∀ x, x ∈ l → f x = g x) :
    l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl]
    rw [foldl_add_shift as f, foldl_add_shift as g, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem foldl_add_add {α : Type} (l : List α) (f g : α → Int) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
    l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl]
    rw [foldl_add_shift as (fun x => f x + g x), foldl_add_shift as f, foldl_add_shift as g, ih]
    omega

private theorem foldl_add_sub {α : Type} (l : List α) (f g : α → Int) :
    l.foldl (fun acc x => acc + (f x - g x)) 0 =
    l.foldl (fun acc x => acc + f x) 0 - l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl]
    rw [foldl_add_shift as (fun x => f x - g x), foldl_add_shift as f, foldl_add_shift as g, ih]
    omega

private theorem foldl_add_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    l.foldl (fun acc x => acc + c * f x) 0 = c * l.foldl (fun acc x => acc + f x) 0 := by
  induction l with
  | nil => simp only [List.foldl, Int.mul_zero]
  | cons a as ih =>
    simp only [List.foldl]
    rw [foldl_add_shift as (fun x => c * f x), foldl_add_shift as f, ih, Int.zero_add, Int.zero_add, Int.mul_add]

private theorem foldl_add_const {α : Type} (l : List α) (c : Int) :
    l.foldl (fun acc _ => acc + c) 0 = Int.ofNat l.length * c := by
  induction l with
  | nil => simp only [List.foldl, List.length]; exact (Int.zero_mul c).symm
  | cons a as ih =>
    simp only [List.foldl, List.length]
    rw [foldl_add_shift as (fun _ => c), ih, Int.zero_add]
    change c + Int.ofNat as.length * c = (Int.ofNat as.length + 1) * c
    rw [Int.add_mul, Int.one_mul, Int.add_comm]

private theorem foldl_add_filter_eq {α : Type} (l : List α) (p : α → Bool) :
    l.foldl (fun acc x => acc + if p x then (1 : Int) else 0) 0 = Int.ofNat (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl, List.filter]
    rw [foldl_add_shift as (fun x => if p x then (1 : Int) else 0), ih, Int.zero_add]
    cases p a with
    | false => simp only [Bool.false_eq_true, if_false, Int.zero_add]
    | true =>
      simp only [if_true, List.length_cons, Int.ofNat_eq_natCast]
      omega

private theorem foldl_add_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    l1.foldl (fun acc x => acc + l2.foldl (fun acc2 y => acc2 + f x y) 0) 0 =
    l2.foldl (fun acc2 y => acc2 + l1.foldl (fun acc x => acc + f x y) 0) 0 := by
  induction l1 with
  | nil =>
    simp only [List.foldl]
    symm
    have h0 := foldl_add_const l2 0
    rw [Int.mul_zero] at h0
    exact h0
  | cons a as ih =>
    simp only [List.foldl]
    rw [foldl_add_shift as, Int.zero_add, ih]
    symm
    rw [foldl_add_congr l2 (g := fun y => f a y + as.foldl (fun acc x => acc + f x y) 0)]
    · rw [foldl_add_add]
    · intro y _; rw [foldl_add_shift as (fun x => f x y), Int.zero_add]

private theorem foldl_add_erase {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (x : α) (hx : x ∈ l) (f : α → Int) :
    l.foldl (fun acc y => acc + f y) 0 = f x + (l.erase x).foldl (fun acc y => acc + f y) 0 := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.foldl]
    rw [foldl_add_shift as f, Int.zero_add]
    by_cases hax : a = x
    · subst hax
      simp only [List.erase_cons_head]
    · rw [List.erase_cons_tail (by simp [hax])]
      simp only [List.foldl]
      rw [foldl_add_shift (as.erase x) f, Int.zero_add]
      have hx' : x ∈ as := by
        cases hx with
        | head => exact absurd rfl hax
        | tail _ h => exact h
      rw [ih hnd' hx']
      omega

private theorem foldl_add_perm_bij {α β : Type} [DecidableEq α] [DecidableEq β]
    (l1 : List α) (l2 : List β) (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (e : α → β) (eInv : β → α)
    (hl : ∀ x, x ∈ l1 → e x ∈ l2 ∧ eInv (e x) = x)
    (hr : ∀ y, y ∈ l2 → eInv y ∈ l1 ∧ e (eInv y) = y)
    (f : β → Int) :
    l1.foldl (fun acc x => acc + f (e x)) 0 = l2.foldl (fun acc y => acc + f y) 0 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b bs =>
      have h := (hr b List.mem_cons_self).1
      cases h
  | cons a as ih =>
    have ⟨hna, hnd1'⟩ := List.nodup_cons.mp hnd1
    have hea : e a ∈ l2 := (hl a List.mem_cons_self).1
    simp only [List.foldl]
    rw [foldl_add_shift as (fun x => f (e x)), Int.zero_add]
    rw [foldl_add_erase l2 hnd2 (e a) hea f]
    congr 1
    apply ih (l2.erase (e a)) hnd1' (hnd2.erase (e a))
    · intro x hx
      have ⟨hmem, hinv⟩ := hl x (List.mem_cons_of_mem a hx)
      have hne : e x ≠ e a := by
        intro heq
        have := congrArg eInv heq
        rw [hinv, (hl a List.mem_cons_self).2] at this
        exact hna (this ▸ hx)
      exact ⟨(List.mem_erase_of_ne hne).mpr hmem, hinv⟩
    · intro y hy
      have hne : y ≠ e a := fun heq => by
        subst heq
        exact List.Nodup.not_mem_erase hnd2 hy
      have hmem := List.mem_of_mem_erase hy
      have ⟨hmem1, hinv⟩ := hr y hmem
      cases hmem1 with
      | head => exact absurd hinv.symm hne
      | tail _ hx => exact ⟨hx, hinv⟩

private theorem p1Elems_nodup (F : FinField) : (p1Elems F).Nodup := by
  simp only [p1Elems]
  rw [List.nodup_cons]
  constructor
  · intro h
    obtain ⟨u, _, hu⟩ := List.mem_map.mp h
    cases hu
  · exact F.elems_nodup.map (f := P1.pt) (fun _ _ h heq => h (P1.pt.inj heq))

private theorem p1Elems_complete (F : FinField) (L : P1 F) : L ∈ p1Elems F := by
  simp only [p1Elems]
  cases L with
  | inf => exact List.mem_cons_self
  | pt u => exact List.mem_cons_of_mem P1.inf (List.mem_map.mpr ⟨u, F.elems_complete u, rfl⟩)

private theorem p1Elems_length (F : FinField) : (p1Elems F).length = q F + 1 := by
  simp only [p1Elems, List.length, List.length_map, q]

private theorem p1Sum_bij (F : FinField) (g : GL2 F) (φ : P1 F → Int) :
    p1Sum F (fun L => φ (gl2ActP1 F g L)) = p1Sum F φ := by
  letI : DecidableEq (P1 F) := p1DecEq F
  exact foldl_add_perm_bij (p1Elems F) (p1Elems F) (p1Elems_nodup F) (p1Elems_nodup F)
    (gl2ActP1 F g) (gl2ActP1 F (gl2Inv F g))
    (fun L _ => ⟨p1Elems_complete F _, gl2ActP1_inv_left F g L⟩)
    (fun L _ => ⟨p1Elems_complete F _, gl2ActP1_inv_right F g L⟩) φ

/-! ## Section 4: GL2 enumeration, order, and 2-transitivity (Part 1) -/

private theorem gl2Elems_complete (F : FinField) (g : GL2 F) : g ∈ gl2Elems F := by
  simp only [gl2Elems, List.mem_flatMap, List.mem_filterMap]
  refine ⟨g.a, F.elems_complete g.a, g.b, F.elems_complete g.b, g.c, F.elems_complete g.c, g.d, F.elems_complete g.d, ?_⟩
  cases F.decEq (det2 F g.a g.b g.c g.d) F.zero with
  | isTrue h => exact absurd h g.det_ne_zero
  | isFalse hne => rfl

private theorem nodup_flatMap {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a, a ∈ l → (f a).Nodup)
    (hdisj : ∀ a1 a2, a1 ∈ l → a2 ∈ l → a1 ≠ a2 → ∀ y, y ∈ f a1 → y ∉ f a2) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ⟨hna, hl'⟩ := List.nodup_cons.mp hl
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨hf a List.mem_cons_self, ih hl' (fun x hx => hf x (List.mem_cons_of_mem a hx))
      (fun x1 x2 h1 h2 hne => hdisj x1 x2 (List.mem_cons_of_mem a h1) (List.mem_cons_of_mem a h2) hne), ?_⟩
    intro y1 hy1 y2 hy2 heq
    subst heq
    obtain ⟨x, hx, hyx⟩ := List.mem_flatMap.mp hy2
    have hax : a ≠ x := fun heq => hna (heq ▸ hx)
    exact hdisj a x List.mem_cons_self (List.mem_cons_of_mem a hx) hax y1 hy1 hyx

private theorem nodup_filterMap_inj {α β : Type} {l : List α} {f : α → Option β}
    (hl : l.Nodup) (hinj : ∀ a1 a2 y, f a1 = some y → f a2 = some y → a1 = a2) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ⟨hna, hl'⟩ := List.nodup_cons.mp hl
    simp only [List.filterMap_cons]
    cases hf : f a with
    | none => exact ih hl'
    | some y =>
      rw [List.nodup_cons]
      refine ⟨?_, ih hl'⟩
      intro hy
      obtain ⟨x, hx, hfx⟩ := List.mem_filterMap.mp hy
      have hax := hinj a x y hf hfx
      exact hna (hax ▸ hx)

private theorem gl2Elems_nodup (F : FinField) : (gl2Elems F).Nodup := by
  apply nodup_flatMap F.elems_nodup
  · intro a _
    apply nodup_flatMap F.elems_nodup
    · intro b _
      apply nodup_flatMap F.elems_nodup
      · intro c _
        apply nodup_filterMap_inj F.elems_nodup
        intro d1 d2 g h1 h2
        cases hdet1 : F.decEq (det2 F a b c d1) F.zero with
        | isTrue _ => rw [hdet1] at h1; cases h1
        | isFalse _ =>
          rw [hdet1] at h1
          cases hdet2 : F.decEq (det2 F a b c d2) F.zero with
          | isTrue _ => rw [hdet2] at h2; cases h2
          | isFalse _ =>
            rw [hdet2] at h2
            injection h1 with hg1; injection h2 with hg2
            exact congrArg GL2.d (hg1.trans hg2.symm)
      · intro c1 c2 _ _ hne g hg1 hg2
        obtain ⟨d1, _, hd1⟩ := List.mem_filterMap.mp hg1
        obtain ⟨d2, _, hd2⟩ := List.mem_filterMap.mp hg2
        cases hdet1 : F.decEq (det2 F a b c1 d1) F.zero with
        | isTrue _ => rw [hdet1] at hd1; cases hd1
        | isFalse _ =>
          rw [hdet1] at hd1
          cases hdet2 : F.decEq (det2 F a b c2 d2) F.zero with
          | isTrue _ => rw [hdet2] at hd2; cases hd2
          | isFalse _ =>
            rw [hdet2] at hd2
            injection hd1 with hg1'; injection hd2 with hg2'
            exact hne (congrArg GL2.c (hg1'.trans hg2'.symm))
    · intro b1 b2 _ _ hne g hg1 hg2
      obtain ⟨c1, _, hc1⟩ := List.mem_flatMap.mp hg1
      obtain ⟨c2, _, hc2⟩ := List.mem_flatMap.mp hg2
      obtain ⟨d1, _, hd1⟩ := List.mem_filterMap.mp hc1
      obtain ⟨d2, _, hd2⟩ := List.mem_filterMap.mp hc2
      cases hdet1 : F.decEq (det2 F a b1 c1 d1) F.zero with
      | isTrue _ => rw [hdet1] at hd1; cases hd1
      | isFalse _ =>
        rw [hdet1] at hd1
        cases hdet2 : F.decEq (det2 F a b2 c2 d2) F.zero with
        | isTrue _ => rw [hdet2] at hd2; cases hd2
        | isFalse _ =>
          rw [hdet2] at hd2
          injection hd1 with hg1'; injection hd2 with hg2'
          exact hne (congrArg GL2.b (hg1'.trans hg2'.symm))
  · intro a1 a2 _ _ hne g hg1 hg2
    obtain ⟨b1, _, hb1⟩ := List.mem_flatMap.mp hg1
    obtain ⟨b2, _, hb2⟩ := List.mem_flatMap.mp hg2
    obtain ⟨c1, _, hc1⟩ := List.mem_flatMap.mp hb1
    obtain ⟨c2, _, hc2⟩ := List.mem_flatMap.mp hb2
    obtain ⟨d1, _, hd1⟩ := List.mem_filterMap.mp hc1
    obtain ⟨d2, _, hd2⟩ := List.mem_filterMap.mp hc2
    cases hdet1 : F.decEq (det2 F a1 b1 c1 d1) F.zero with
    | isTrue _ => rw [hdet1] at hd1; cases hd1
    | isFalse _ =>
      rw [hdet1] at hd1
      cases hdet2 : F.decEq (det2 F a2 b2 c2 d2) F.zero with
      | isTrue _ => rw [hdet2] at hd2; cases hd2
      | isFalse _ =>
        rw [hdet2] at hd2
        injection hd1 with hg1'; injection hd2 with hg2'
        exact hne (congrArg GL2.a (hg1'.trans hg2'.symm))

private theorem length_flatMap_eq_foldl {α β : Type} (l : List α) (f : α → List β) :
    Int.ofNat (l.flatMap f).length = l.foldl (fun acc x => acc + Int.ofNat (f x).length) 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.foldl]
    rw [foldl_add_shift as (fun x => Int.ofNat (f x).length), Int.zero_add, ← ih]
    simp only [Int.ofNat_eq_natCast]; omega

private theorem lusztigFiberCount_eq_foldl (F : FinField) (w : WeylElt) (g : GL2 F) :
    lusztigFiberCount F w g =
    (p1Elems F).foldl (fun acc L => acc + if (inRelPosDec F w L (gl2ActP1 F g L)).decide then (1 : Int) else 0) 0 := by
  simp only [lusztigFiberCount]
  rw [← foldl_add_filter_eq]
  apply foldl_add_congr; intro L _
  cases inRelPosDec F w L (gl2ActP1 F g L) <;> rfl

private theorem decEq_decide_pos {p : Prop} {d : Decidable p} (h : p) :
    @decide p d = true := by
  cases d with
  | isTrue _ => rfl
  | isFalse hne => exact absurd h hne

private theorem decEq_decide_neg {p : Prop} {d : Decidable p} (h : ¬p) :
    @decide p d = false := by
  cases d with
  | isTrue heq => exact absurd heq h
  | isFalse _ => rfl

private theorem count_ne_one (F : FinField) (x0 : F.Carrier) :
    F.elems.foldl (fun acc x => acc + if F.decEq x x0 |>.decide then (0 : Int) else 1) 0 =
    Int.ofNat (q F) - 1 := by
  letI : DecidableEq F.Carrier := F.decEq
  rw [foldl_add_erase F.elems F.elems_nodup x0 (F.elems_complete x0)]
  have h0 : (if (F.decEq x0 x0).decide then (0 : Int) else 1) = 0 := by
    cases h : F.decEq x0 x0 with
    | isTrue _ => rfl
    | isFalse hne => exact absurd rfl hne
  rw [h0, Int.zero_add]
  have h1 : (F.elems.erase x0).foldl (fun acc x => acc + if (F.decEq x x0).decide then (0 : Int) else 1) 0 =
      (F.elems.erase x0).foldl (fun acc _ => acc + (1 : Int)) 0 := by
    apply foldl_add_congr
    intro x hx
    have hne : x ≠ x0 := fun heq => List.Nodup.not_mem_erase F.elems_nodup (heq ▸ hx)
    cases h : F.decEq x x0 with
    | isTrue heq => exact absurd heq hne
    | isFalse _ => rfl
  rw [h1, foldl_add_const, Int.mul_one]
  have hlen : (F.elems.erase x0).length + 1 = F.elems.length := by
    rw [List.length_erase_of_mem (F.elems_complete x0)]
    have := q_ge_two F
    simp only [q] at this
    omega
  simp only [q, Int.ofNat_eq_natCast]; omega

private theorem filterMap_det_length (F : FinField) (a b c : F.Carrier) :
    Int.ofNat (F.elems.filterMap (fun d =>
      match F.decEq (det2 F a b c d) F.zero with
      | isTrue _ => none
      | isFalse hne => some (⟨a, b, c, d, hne⟩ : GL2 F))).length =
    if (F.decEq a F.zero).decide then
      if (F.decEq b F.zero).decide then 0
      else if (F.decEq c F.zero).decide then 0
      else Int.ofNat (q F)
    else Int.ofNat (q F) - 1 := by
  have hlen : ∀ (l : List F.Carrier),
      Int.ofNat (l.filterMap (fun d =>
        match F.decEq (det2 F a b c d) F.zero with
        | isTrue _ => none
        | isFalse hne => some (⟨a, b, c, d, hne⟩ : GL2 F))).length =
      l.foldl (fun acc d => acc + if (F.decEq (det2 F a b c d) F.zero).decide then (0 : Int) else 1) 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.filterMap_cons, List.foldl]
      rw [foldl_add_shift ds, Int.zero_add, ← ih]
      cases h : F.decEq (det2 F a b c d) F.zero with
      | isTrue ht => simp only [decEq_decide_pos ht, if_true, Int.zero_add]
      | isFalse hne =>
        simp only [List.length_cons, decEq_decide_neg hne, Bool.false_eq_true, if_false, Int.ofNat_eq_natCast]
        omega
  rw [hlen]
  cases ha : F.decEq a F.zero with
  | isTrue ha0 =>
    subst ha0
    simp only [decEq_decide_pos rfl, decide_true, if_true]
    cases hb : F.decEq b F.zero with
    | isTrue hb0 =>
      subst hb0
      simp only [decEq_decide_pos rfl, decide_true, if_true]
      have h0 : F.elems.foldl (fun acc d => acc + if (F.decEq (det2 F F.zero F.zero c d) F.zero).decide then (0 : Int) else 1) 0 =
          F.elems.foldl (fun acc _ => acc + (0 : Int)) 0 := by
        apply foldl_add_congr; intro d _
        have hd : det2 F F.zero F.zero c d = F.zero := by
          simp only [det2]; rw [zero_mul F, zero_mul F, neg_zero F, F.zero_add]
        simp only [decEq_decide_pos hd, if_true]
      rw [h0, foldl_add_const, Int.mul_zero]
    | isFalse hb0 =>
      simp only [decEq_decide_neg hb0, Bool.false_eq_true, if_false]
      cases hc : F.decEq c F.zero with
      | isTrue hc0 =>
        subst hc0
        simp only [decEq_decide_pos rfl, decide_true, if_true]
        have h0 : F.elems.foldl (fun acc d => acc + if (F.decEq (det2 F F.zero b F.zero d) F.zero).decide then (0 : Int) else 1) 0 =
            F.elems.foldl (fun acc _ => acc + (0 : Int)) 0 := by
          apply foldl_add_congr; intro d _
          have hd : det2 F F.zero b F.zero d = F.zero := by
            simp only [det2]; rw [zero_mul F, mul_zero F, neg_zero F, F.zero_add]
          simp only [decEq_decide_pos hd, if_true]
        rw [h0, foldl_add_const, Int.mul_zero]
      | isFalse hc0 =>
        simp only [decEq_decide_neg hc0, Bool.false_eq_true, if_false]
        have h1 : F.elems.foldl (fun acc d => acc + if (F.decEq (det2 F F.zero b c d) F.zero).decide then (0 : Int) else 1) 0 =
            F.elems.foldl (fun acc _ => acc + (1 : Int)) 0 := by
          apply foldl_add_congr; intro d _
          have hd : det2 F F.zero b c d ≠ F.zero := by
            simp only [det2, zero_mul, F.zero_add]
            intro hneg
            have hbc : F.mul b c = F.zero := by
              have := congrArg F.neg hneg; rw [neg_neg, neg_zero] at this; exact this
            exact mul_ne_zero F hb0 hc0 hbc
          simp only [decEq_decide_neg hd, Bool.false_eq_true, if_false]
        rw [h1, foldl_add_const, Int.mul_one]; rfl
  | isFalse ha0 =>
    simp only [decEq_decide_neg ha0, Bool.false_eq_true, if_false]
    let d0 := F.mul (F.inv a) (F.mul b c)
    have heq_iff : ∀ d, det2 F a b c d = F.zero ↔ d = d0 := by
      intro d
      constructor
      · intro hd
        have h1 := neg_eq_of_add_eq_zero F (by rw [F.add_comm]; exact hd)
        rw [neg_neg] at h1
        have h2 := congrArg (F.mul (F.inv a)) h1
        rw [← F.mul_assoc, inv_mul_cancel F a ha0, F.one_mul] at h2
        exact h2
      · intro hd
        subst hd
        simp only [det2, d0, ← F.mul_assoc, F.mul_inv_cancel a ha0, F.one_mul, add_right_neg]
    have hcongr : F.elems.foldl (fun acc d => acc + if (F.decEq (det2 F a b c d) F.zero).decide then (0 : Int) else 1) 0 =
        F.elems.foldl (fun acc d => acc + if (F.decEq d d0).decide then (0 : Int) else 1) 0 := by
      apply foldl_add_congr; intro d _
      by_cases hd : d = d0
      · have hdet := (heq_iff d).mpr hd
        simp only [decEq_decide_pos hd, decEq_decide_pos hdet, if_true]
      · have hdet : det2 F a b c d ≠ F.zero := fun h => hd ((heq_iff d).mp h)
        simp only [decEq_decide_neg hd, decEq_decide_neg hdet, Bool.false_eq_true, if_false]
    rw [hcongr, count_ne_one]

private theorem filterMap_det_length_any (F : FinField) (a b c : F.Carrier)
    (f : F.Carrier → Option (GL2 F))
    (hf : ∀ d, f d = match F.decEq (det2 F a b c d) F.zero with | isTrue _ => none | isFalse hne => some (⟨a, b, c, d, hne⟩ : GL2 F)) :
    Int.ofNat (F.elems.filterMap f).length =
    if (F.decEq a F.zero).decide then
      if (F.decEq b F.zero).decide then 0
      else if (F.decEq c F.zero).decide then 0
      else Int.ofNat (q F)
    else Int.ofNat (q F) - 1 := by
  have heq : f = fun d => match F.decEq (det2 F a b c d) F.zero with | isTrue _ => none | isFalse hne => some (⟨a, b, c, d, hne⟩ : GL2 F) := funext hf
  rw [heq]; exact filterMap_det_length F a b c

private theorem gl2Order_eq (F : FinField) :
    gl2Order F = Int.ofNat (q F) * (Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1) * (Int.ofNat (q F) + 1) := by
  simp only [gl2Order, gl2Elems]
  rw [length_flatMap_eq_foldl]
  rw [foldl_add_congr F.elems (g := fun a =>
      if (F.decEq a F.zero).decide then
        (Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1) * Int.ofNat (q F)
      else Int.ofNat (q F) * Int.ofNat (q F) * (Int.ofNat (q F) - 1)) (fun a _ => by
    rw [length_flatMap_eq_foldl]
    rw [foldl_add_congr F.elems (g := fun b =>
        if (F.decEq a F.zero).decide then
          if (F.decEq b F.zero).decide then 0
          else (Int.ofNat (q F) - 1) * Int.ofNat (q F)
        else Int.ofNat (q F) * (Int.ofNat (q F) - 1)) (fun b _ => by
      rw [length_flatMap_eq_foldl]
      rw [foldl_add_congr F.elems (g := fun c =>
        if (F.decEq a F.zero).decide then
          if (F.decEq b F.zero).decide then 0
          else if (F.decEq c F.zero).decide then 0
          else Int.ofNat (q F)
        else Int.ofNat (q F) - 1) (fun c _ => filterMap_det_length_any F a b c _ (fun d => by cases F.decEq (det2 F a b c d) F.zero <;> rfl))]
      cases ha : F.decEq a F.zero with
      | isTrue ha0 =>
        simp only [decEq_decide_pos ha0, if_true]
        cases hb : F.decEq b F.zero with
        | isTrue hb0 =>
          simp only [decEq_decide_pos hb0, if_true, foldl_add_const, Int.mul_zero]
        | isFalse hb0 =>
          simp only [decEq_decide_neg hb0, Bool.false_eq_true, if_false]
          have hmul : F.elems.foldl (fun acc c => acc + if (F.decEq c F.zero).decide then (0 : Int) else Int.ofNat (q F)) 0 =
              F.elems.foldl (fun acc c => acc + Int.ofNat (q F) * (if (F.decEq c F.zero).decide then (0 : Int) else 1)) 0 := by
            apply foldl_add_congr; intro c _
            by_cases hc : c = F.zero
            · simp only [decEq_decide_pos hc, if_true, Int.mul_zero]
            · simp only [decEq_decide_neg hc, Bool.false_eq_true, if_false, Int.mul_one]
          rw [hmul, foldl_add_mul_left, count_ne_one, Int.mul_comm]
      | isFalse ha0 =>
        simp only [decEq_decide_neg ha0, Bool.false_eq_true, if_false, foldl_add_const]; rfl)]
    cases ha : F.decEq a F.zero with
    | isTrue ha0 =>
      simp only [decEq_decide_pos ha0, if_true]
      have hmul : F.elems.foldl (fun acc b => acc + if (F.decEq b F.zero).decide then (0 : Int) else (Int.ofNat (q F) - 1) * Int.ofNat (q F)) 0 =
          F.elems.foldl (fun acc b => acc + ((Int.ofNat (q F) - 1) * Int.ofNat (q F)) * (if (F.decEq b F.zero).decide then (0 : Int) else 1)) 0 := by
        apply foldl_add_congr; intro b _
        by_cases hb : b = F.zero
        · simp only [decEq_decide_pos hb, if_true, Int.mul_zero]
        · simp only [decEq_decide_neg hb, Bool.false_eq_true, if_false, Int.mul_one]
      rw [hmul, foldl_add_mul_left, count_ne_one]
      ac_rfl
    | isFalse ha0 =>
      simp only [decEq_decide_neg ha0, Bool.false_eq_true, if_false, foldl_add_const]
      change Int.ofNat (q F) * (Int.ofNat (q F) * (Int.ofNat (q F) - 1)) = _
      rw [Int.mul_assoc])]
  letI : DecidableEq F.Carrier := F.decEq
  rw [foldl_add_erase F.elems F.elems_nodup F.zero (F.elems_complete F.zero)]
  simp only [decEq_decide_pos rfl, decide_true, if_true]
  have hrest : (F.elems.erase F.zero).foldl (fun acc a =>
      acc + if (F.decEq a F.zero).decide then (Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1) * Int.ofNat (q F)
        else Int.ofNat (q F) * Int.ofNat (q F) * (Int.ofNat (q F) - 1)) 0 =
      (F.elems.erase F.zero).foldl (fun acc _ => acc + Int.ofNat (q F) * Int.ofNat (q F) * (Int.ofNat (q F) - 1)) 0 := by
    apply foldl_add_congr; intro a ha
    have hne : a ≠ F.zero := fun heq => List.Nodup.not_mem_erase F.elems_nodup (heq ▸ ha)
    simp only [decEq_decide_neg hne, Bool.false_eq_true, if_false]
  rw [hrest, foldl_add_const]
  have hlen : Int.ofNat (F.elems.erase F.zero).length = Int.ofNat (q F) - 1 := by
    have h := List.length_erase_of_mem (F.elems_complete F.zero)
    have h2 := q_ge_two F
    simp only [q, Int.ofNat_eq_natCast] at h2 ⊢
    omega
  rw [hlen]
  generalize Int.ofNat (q F) = Q
  have hL : (Q - 1) * (Q - 1) * Q + (Q - 1) * (Q * Q * (Q - 1)) =
      (Q * (Q - 1) * (Q - 1)) * (1 + Q) := by
    rw [Int.mul_add, Int.mul_one]
    congr 1 <;> ac_rfl
  rw [hL, Int.add_comm 1 Q]

private theorem gl2_two_trans_from_std (F : FinField) {L1 L2 : P1 F} (hne : L1 ≠ L2) :
    ∃ g : GL2 F, gl2ActP1 F g P1.inf = L1 ∧ gl2ActP1 F g (P1.pt F.zero) = L2 := by
  let v1 := toVec F L1
  let v2 := toVec F L2
  have hdet : det2 F v1.1 v2.1 v1.2 v2.2 ≠ F.zero := by
    cases L1 with
    | inf =>
      cases L2 with
      | inf => exact absurd rfl hne
      | pt u2 =>
        simp only [v1, v2, toVec, det2, F.one_mul, mul_zero, neg_zero, add_zero]
        exact fun h => F.zero_ne_one h.symm
    | pt u1 =>
      cases L2 with
      | inf =>
        simp only [v1, v2, toVec, det2, mul_zero, F.one_mul, F.zero_add]
        intro h
        have h1 := congrArg F.neg h
        rw [neg_neg, neg_zero] at h1
        exact F.zero_ne_one h1.symm
      | pt u2 =>
        simp only [v1, v2, toVec, det2, mul_one]
        intro h
        have h1 := neg_eq_of_add_eq_zero F h
        have h2 := congrArg F.neg h1
        rw [neg_neg, neg_neg] at h2
        exact hne (congrArg P1.pt h2.symm)
  let g : GL2 F := ⟨v1.1, v2.1, v1.2, v2.2, hdet⟩
  refine ⟨g, ?_, ?_⟩
  · rw [gl2ActP1_eq_ofVec]
    simp only [matVec, toVec, g, mul_one, mul_zero, add_zero]
    cases L1 with
    | inf => simp only [v1, toVec, ofVec]; cases F.decEq F.zero F.zero with | isTrue _ => rfl | isFalse h => exact absurd rfl h
    | pt u1 =>
      simp only [v1, toVec, ofVec]
      cases F.decEq F.one F.zero with
      | isTrue h => exact absurd h.symm F.zero_ne_one
      | isFalse _ =>
        have hinv1 : F.inv F.one = F.one := by have h := F.mul_inv_cancel F.one (fun h => F.zero_ne_one h.symm); rw [F.one_mul] at h; exact h
        rw [hinv1, mul_one]
  · rw [gl2ActP1_eq_ofVec]
    simp only [matVec, toVec, g, mul_one, mul_zero, F.zero_add]
    cases L2 with
    | inf => simp only [v2, toVec, ofVec]; cases F.decEq F.zero F.zero with | isTrue _ => rfl | isFalse h => exact absurd rfl h
    | pt u2 =>
      simp only [v2, toVec, ofVec]
      cases F.decEq F.one F.zero with
      | isTrue h => exact absurd h.symm F.zero_ne_one
      | isFalse _ =>
        have hinv1 : F.inv F.one = F.one := by have h := F.mul_inv_cancel F.one (fun h => F.zero_ne_one h.symm); rw [F.one_mul] at h; exact h
        rw [hinv1, mul_one]

private theorem part1 (F : FinField) :
    (∀ L : P1 F, gl2ActP1 F (gl2One F) L = L) ∧
    (∀ g h : GL2 F, ∀ L : P1 F, gl2ActP1 F (gl2Mul F g h) L = gl2ActP1 F g (gl2ActP1 F h L)) ∧
    ((gl2Elems F).Nodup ∧ (∀ g : GL2 F, g ∈ gl2Elems F) ∧
      gl2Order F = Int.ofNat (q F) * (Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1) * (Int.ofNat (q F) + 1)) ∧
    (∀ L1 L2 : P1 F, ∃ g : GL2 F, gl2ActP1 F g L1 = L2) ∧
    (∀ L1 L2 M1 M2 : P1 F, inRelPos F WeylElt.s L1 L2 → inRelPos F WeylElt.s M1 M2 →
      ∃ g : GL2 F, gl2ActP1 F g L1 = M1 ∧ gl2ActP1 F g L2 = M2) := by
  have h2t : ∀ L1 L2 M1 M2 : P1 F, L1 ≠ L2 → M1 ≠ M2 →
      ∃ g : GL2 F, gl2ActP1 F g L1 = M1 ∧ gl2ActP1 F g L2 = M2 := by
    intro L1 L2 M1 M2 hL hM
    obtain ⟨gL, hL1, hL2⟩ := gl2_two_trans_from_std F hL
    obtain ⟨gM, hM1, hM2⟩ := gl2_two_trans_from_std F hM
    refine ⟨gl2Mul F gM (gl2Inv F gL), ?_, ?_⟩
    · rw [gl2ActP1_mul, ← hL1, gl2ActP1_inv_left, hM1]
    · rw [gl2ActP1_mul, ← hL2, gl2ActP1_inv_left, hM2]
  refine ⟨gl2ActP1_one F, gl2ActP1_mul F, ⟨gl2Elems_nodup F, gl2Elems_complete F, gl2Order_eq F⟩, ?_, h2t⟩
  intro L1 L2
  have hne1 : ∃ L1', L1 ≠ L1' := by
    cases L1 with
    | inf => exact ⟨P1.pt F.zero, by intro h; cases h⟩
    | pt _ => exact ⟨P1.inf, by intro h; cases h⟩
  have hne2 : ∃ L2', L2 ≠ L2' := by
    cases L2 with
    | inf => exact ⟨P1.pt F.zero, by intro h; cases h⟩
    | pt _ => exact ⟨P1.inf, by intro h; cases h⟩
  obtain ⟨L1', h1⟩ := hne1
  obtain ⟨L2', h2⟩ := hne2
  obtain ⟨g, hg1, _⟩ := h2t L1 L1' L2 L2' h1 h2
  exact ⟨g, hg1⟩

/-! ## Section 5: Part 2 — Steinberg representation and basis trace -/

private theorem part2 (F : FinField) :
    (∀ (g : GL2 F) (φ : SteinbergSpace F), p1Sum F (gl2ActFun F g φ.1) = 0) ∧
    (∀ u : F.Carrier, p1Sum F (steinbergBasis F u) = 0) ∧
    (∀ g : GL2 F, steinbergTrace F g = chiSt F g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g φ
    exact (p1Sum_bij F (gl2Inv F g) φ.1).trans φ.2
  · intro u
    simp only [p1Sum, p1Elems, List.foldl]
    rw [foldl_add_shift (F.elems.map P1.pt), Int.zero_add]
    have hinf : steinbergBasis F u P1.inf = -1 := by
      simp only [steinbergBasis]
      cases p1DecEq F P1.inf (P1.pt u) with
      | isTrue h => cases h
      | isFalse _ =>
        cases p1DecEq F P1.inf P1.inf with
        | isTrue _ => rfl
        | isFalse h => exact absurd rfl h
    rw [hinf]
    have hmap : ∀ (l : List F.Carrier),
        (l.map P1.pt).foldl (fun acc L => acc + steinbergBasis F u L) 0 =
        l.foldl (fun acc v => acc + steinbergBasis F u (P1.pt v)) 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons a as ih =>
        simp only [List.map, List.foldl]
        rw [foldl_add_shift (as.map P1.pt), foldl_add_shift as, ih]
    rw [hmap]
    letI : DecidableEq F.Carrier := F.decEq
    rw [foldl_add_erase F.elems F.elems_nodup u (F.elems_complete u)]
    have hu : steinbergBasis F u (P1.pt u) = 1 := by
      simp only [steinbergBasis]
      cases p1DecEq F (P1.pt u) (P1.pt u) with
      | isFalse h => exact absurd rfl h
      | isTrue _ =>
        cases p1DecEq F (P1.pt u) P1.inf with
        | isTrue h => cases h
        | isFalse _ => rfl
    have hrest : (F.elems.erase u).foldl (fun acc v => acc + steinbergBasis F u (P1.pt v)) 0 = 0 := by
      rw [foldl_add_congr (F.elems.erase u) (g := fun _ => 0)]
      · rw [foldl_add_const, Int.mul_zero]
      · intro v hv
        have hne : v ≠ u := fun heq => List.Nodup.not_mem_erase F.elems_nodup (heq ▸ hv)
        simp only [steinbergBasis]
        cases p1DecEq F (P1.pt v) (P1.pt u) with
        | isTrue h => injection h with hvu; exact absurd hvu hne
        | isFalse _ =>
          cases p1DecEq F (P1.pt v) P1.inf with
          | isTrue h => cases h
          | isFalse _ => rfl
    rw [hu, hrest]; omega
  · intro g
    simp only [steinbergTrace, gl2ActFun, steinbergBasis]
    rw [foldl_add_sub]
    have hsum1 : F.elems.foldl (fun acc u => acc + if (p1DecEq F (gl2ActP1 F (gl2Inv F g) (P1.pt u)) (P1.pt u)).decide then (1 : Int) else 0) 0 =
        (F.elems.map P1.pt).foldl (fun acc L => acc + if (inRelPosDec F WeylElt.id L (gl2ActP1 F g L)).decide then (1 : Int) else 0) 0 := by
      have hmap : ∀ (l : List F.Carrier),
          (l.map P1.pt).foldl (fun acc L => acc + if (inRelPosDec F WeylElt.id L (gl2ActP1 F g L)).decide then (1 : Int) else 0) 0 =
          l.foldl (fun acc u => acc + if (inRelPosDec F WeylElt.id (P1.pt u) (gl2ActP1 F g (P1.pt u))).decide then (1 : Int) else 0) 0 := by
        intro l; induction l with
        | nil => rfl
        | cons a as ih =>
          simp only [List.map, List.foldl]
          rw [foldl_add_shift (as.map P1.pt), foldl_add_shift as, ih]
      rw [hmap]
      apply foldl_add_congr; intro u _
      have hiff : gl2ActP1 F (gl2Inv F g) (P1.pt u) = P1.pt u ↔ P1.pt u = gl2ActP1 F g (P1.pt u) := by
        constructor
        · intro h
          calc P1.pt u = gl2ActP1 F g (gl2ActP1 F (gl2Inv F g) (P1.pt u)) := (gl2ActP1_inv_right F g _).symm
            _ = gl2ActP1 F g (P1.pt u) := by rw [h]
        · intro h
          calc gl2ActP1 F (gl2Inv F g) (P1.pt u) = gl2ActP1 F (gl2Inv F g) (gl2ActP1 F g (P1.pt u)) := by rw [← h]
            _ = P1.pt u := gl2ActP1_inv_left F g _
      by_cases ht : gl2ActP1 F (gl2Inv F g) (P1.pt u) = P1.pt u
      · have ht' : inRelPos F WeylElt.id (P1.pt u) (gl2ActP1 F g (P1.pt u)) := hiff.mp ht
        simp only [decEq_decide_pos ht, decEq_decide_pos ht', if_true]
      · have hf' : ¬ inRelPos F WeylElt.id (P1.pt u) (gl2ActP1 F g (P1.pt u)) := fun h => ht (hiff.mpr h)
        simp only [decEq_decide_neg ht, decEq_decide_neg hf', Bool.false_eq_true, if_false]
    have hsum2 : F.elems.foldl (fun acc u => acc + if (p1DecEq F (gl2ActP1 F (gl2Inv F g) (P1.pt u)) P1.inf).decide then (1 : Int) else 0) 0 =
        1 - (if (inRelPosDec F WeylElt.id P1.inf (gl2ActP1 F g P1.inf)).decide then (1 : Int) else 0) := by
      have hginf_cases : gl2ActP1 F g P1.inf = P1.inf ∨ ∃ u0, gl2ActP1 F g P1.inf = P1.pt u0 := by
        cases gl2ActP1 F g P1.inf with
        | inf => exact Or.inl rfl
        | pt u0 => exact Or.inr ⟨u0, rfl⟩
      rcases hginf_cases with hginf | ⟨u0, hginf⟩
      · have h0 : F.elems.foldl (fun acc u => acc + if (p1DecEq F (gl2ActP1 F (gl2Inv F g) (P1.pt u)) P1.inf).decide then (1 : Int) else 0) 0 = 0 := by
          rw [foldl_add_congr F.elems (g := fun _ => 0)]
          · rw [foldl_add_const, Int.mul_zero]
          · intro u _
            have hne : gl2ActP1 F (gl2Inv F g) (P1.pt u) ≠ P1.inf := by
              intro h
              have h1 := congrArg (gl2ActP1 F g) h
              rw [gl2ActP1_inv_right, hginf] at h1
              cases h1
            simp only [decEq_decide_neg hne, Bool.false_eq_true, if_false]
        have hinf : inRelPos F WeylElt.id P1.inf (gl2ActP1 F g P1.inf) := hginf.symm
        rw [h0]
        simp only [decEq_decide_pos hinf, if_true]; rfl
      · letI : DecidableEq F.Carrier := F.decEq
        rw [foldl_add_erase F.elems F.elems_nodup u0 (F.elems_complete u0)]
        have hu0 : (if (p1DecEq F (gl2ActP1 F (gl2Inv F g) (P1.pt u0)) P1.inf).decide then (1 : Int) else 0) = 1 := by
          have h : gl2ActP1 F (gl2Inv F g) (P1.pt u0) = P1.inf := by
            rw [← hginf, gl2ActP1_inv_left]
          simp only [decEq_decide_pos h, if_true]
        have hrest : (F.elems.erase u0).foldl (fun acc u => acc + if (p1DecEq F (gl2ActP1 F (gl2Inv F g) (P1.pt u)) P1.inf).decide then (1 : Int) else 0) 0 = 0 := by
          rw [foldl_add_congr (F.elems.erase u0) (g := fun _ => 0)]
          · rw [foldl_add_const, Int.mul_zero]
          · intro u hu
            have hne : u ≠ u0 := fun heq => List.Nodup.not_mem_erase F.elems_nodup (heq ▸ hu)
            have hne2 : gl2ActP1 F (gl2Inv F g) (P1.pt u) ≠ P1.inf := by
              intro h
              have h1 := congrArg (gl2ActP1 F g) h
              rw [gl2ActP1_inv_right, hginf] at h1
              exact hne (P1.pt.inj h1)
            simp only [decEq_decide_neg hne2, Bool.false_eq_true, if_false]
        have hne_inf : ¬ inRelPos F WeylElt.id P1.inf (gl2ActP1 F g P1.inf) := by
          intro h; rw [hginf] at h; cases h
        rw [hu0, hrest]
        simp only [decEq_decide_neg hne_inf, Bool.false_eq_true, if_false]; rfl
    apply Eq.trans (b := F.elems.foldl (fun acc u => acc + if (p1DecEq F (gl2ActP1 F (gl2Inv F g) (P1.pt u)) (P1.pt u)).decide then (1 : Int) else 0) 0 -
        F.elems.foldl (fun acc u => acc + if (p1DecEq F (gl2ActP1 F (gl2Inv F g) (P1.pt u)) P1.inf).decide then (1 : Int) else 0) 0)
    · congr 1
      · apply foldl_add_congr; intro u _; cases p1DecEq F (gl2ActP1 F (gl2Inv F g) (P1.pt u)) (P1.pt u) <;> rfl
      · apply foldl_add_congr; intro u _; cases p1DecEq F (gl2ActP1 F (gl2Inv F g) (P1.pt u)) P1.inf <;> rfl
    rw [hsum1, hsum2]
    simp only [chiSt]
    rw [lusztigFiberCount_eq_foldl]
    simp only [p1Elems, List.foldl]
    rw [foldl_add_shift (F.elems.map P1.pt) _ (0 + if (inRelPosDec F WeylElt.id P1.inf (gl2ActP1 F g P1.inf)).decide then (1 : Int) else 0), Int.zero_add]
    omega

/-! ## Section 6: Part 3 — Function-sheaf correspondence and class functions -/

private theorem part3 (F : FinField) :
    (∀ g : GL2 F, lusztigFiberCount F WeylElt.id g = chiTriv F g + chiSt F g) ∧
    (∀ g : GL2 F, lusztigFiberCount F WeylElt.s g = Int.ofNat (q F) * chiTriv F g - chiSt F g) ∧
    (∀ g : GL2 F, lusztigFiberCount F WeylElt.id g + lusztigFiberCount F WeylElt.s g =
      (Int.ofNat (q F) + 1) * chiTriv F g) ∧
    (∀ (w : WeylElt) (h g : GL2 F),
      lusztigFiberCount F w (gl2Conj F h g) = lusztigFiberCount F w g) ∧
    (∀ h g : GL2 F, chiSt F (gl2Conj F h g) = chiSt F g) := by
  have h1 : ∀ g, lusztigFiberCount F WeylElt.id g = chiTriv F g + chiSt F g := by
    intro g; simp only [chiTriv, chiSt]; omega
  have hsum : ∀ g, lusztigFiberCount F WeylElt.id g + lusztigFiberCount F WeylElt.s g =
      (Int.ofNat (q F) + 1) * chiTriv F g := by
    intro g
    simp only [chiTriv, Int.mul_one]
    rw [lusztigFiberCount_eq_foldl, lusztigFiberCount_eq_foldl, ← foldl_add_add]
    have hconst : (p1Elems F).foldl (fun acc L => acc +
        ((if (inRelPosDec F WeylElt.id L (gl2ActP1 F g L)).decide then (1 : Int) else 0) +
         (if (inRelPosDec F WeylElt.s L (gl2ActP1 F g L)).decide then (1 : Int) else 0))) 0 =
        (p1Elems F).foldl (fun acc _ => acc + (1 : Int)) 0 := by
      apply foldl_add_congr; intro L _
      by_cases h : L = gl2ActP1 F g L
      · have h1 : inRelPos F WeylElt.id L (gl2ActP1 F g L) := h
        have h2 : ¬ inRelPos F WeylElt.s L (gl2ActP1 F g L) := fun hn => hn h
        simp only [decEq_decide_pos h1, decEq_decide_neg h2, Bool.false_eq_true, if_true, if_false]; rfl
      · have h1 : ¬ inRelPos F WeylElt.id L (gl2ActP1 F g L) := h
        have h2 : inRelPos F WeylElt.s L (gl2ActP1 F g L) := h
        simp only [decEq_decide_neg h1, decEq_decide_pos h2, Bool.false_eq_true, if_true, if_false]; rfl
    rw [hconst, foldl_add_const, p1Elems_length, Int.mul_one]
    simp only [Int.ofNat_eq_natCast]; omega
  have h2 : ∀ g, lusztigFiberCount F WeylElt.s g = Int.ofNat (q F) * chiTriv F g - chiSt F g := by
    intro g
    have hs := hsum g
    have hi := h1 g
    simp only [chiTriv] at hs hi ⊢
    omega
  have hconj : ∀ (w : WeylElt) (h g : GL2 F),
      lusztigFiberCount F w (gl2Conj F h g) = lusztigFiberCount F w g := by
    intro w h g
    rw [lusztigFiberCount_eq_foldl, lusztigFiberCount_eq_foldl]
    change p1Sum F (fun L => if (inRelPosDec F w L (gl2ActP1 F (gl2Conj F h g) L)).decide then (1 : Int) else 0) =
      p1Sum F (fun L => if (inRelPosDec F w L (gl2ActP1 F g L)).decide then (1 : Int) else 0)
    rw [← p1Sum_bij F h]
    apply foldl_add_congr; intro L _
    have hact : gl2ActP1 F (gl2Conj F h g) (gl2ActP1 F h L) = gl2ActP1 F h (gl2ActP1 F g L) := by
      simp only [gl2Conj]
      rw [gl2ActP1_mul, gl2ActP1_mul, gl2ActP1_inv_left]
    rw [hact]
    have hiff : inRelPos F w (gl2ActP1 F h L) (gl2ActP1 F h (gl2ActP1 F g L)) ↔ inRelPos F w L (gl2ActP1 F g L) := by
      cases w with
      | id =>
        simp only [inRelPos]
        constructor
        · intro heq; have := congrArg (gl2ActP1 F (gl2Inv F h)) heq; rw [gl2ActP1_inv_left, gl2ActP1_inv_left] at this; exact this
        · intro heq; exact congrArg (gl2ActP1 F h) heq
      | s =>
        simp only [inRelPos]
        constructor
        · intro hne heq; exact hne (congrArg (gl2ActP1 F h) heq)
        · intro hne heq; apply hne
          have := congrArg (gl2ActP1 F (gl2Inv F h)) heq; rw [gl2ActP1_inv_left, gl2ActP1_inv_left] at this; exact this
    by_cases h' : inRelPos F w L (gl2ActP1 F g L)
    · simp only [decEq_decide_pos (hiff.mpr h'), decEq_decide_pos h', if_true]
    · simp only [decEq_decide_neg (fun hx => h' (hiff.mp hx)), decEq_decide_neg h', Bool.false_eq_true, if_false]
  refine ⟨h1, h2, hsum, hconj, fun h g => ?_⟩
  simp only [chiSt, hconj WeylElt.id h g]

/-! ## Section 7: Part 4 — Four conjugacy class types -/

private theorem charPoly_two_roots_unique (F : FinField) (g : GL2 F) {r1 r2 : F.Carrier}
    (hr1 : charPolyEval F g r1 = F.zero) (hr2 : charPolyEval F g r2 = F.zero) (hne : r1 ≠ r2) :
    ∀ x, charPolyEval F g x = F.zero → x = r1 ∨ x = r2 := by
  intro x hx
  -- (x - r1)(x - r2) = x^2 - (r1 + r2)x + r1*r2
  -- First show r1 + r2 = a + d from hr1 - hr2 = 0:
  have hsum : F.add r1 r2 = F.add g.a g.d := by
    have hdiff : F.add (charPolyEval F g r1) (F.neg (charPolyEval F g r2)) = F.zero := by
      rw [hr1, hr2, neg_zero, F.zero_add]
    simp only [charPolyEval, neg_add, neg_neg] at hdiff
    have h1 : F.add (F.add (F.mul r1 r1) (F.neg (F.mul r2 r2)))
        (F.neg (F.mul (F.add g.a g.d) (F.add r1 (F.neg r2)))) = F.zero := by
      rw [F.left_distrib, mul_neg, neg_add, neg_neg]
      calc F.add (F.add (F.mul r1 r1) (F.neg (F.mul r2 r2)))
              (F.add (F.neg (F.mul (F.add g.a g.d) r1)) (F.mul (F.add g.a g.d) r2))
          = F.add (F.add (F.add (F.mul r1 r1) (F.neg (F.mul (F.add g.a g.d) r1))) (det2 F g.a g.b g.c g.d))
              (F.add (F.add (F.neg (F.mul r2 r2)) (F.mul (F.add g.a g.d) r2)) (F.neg (det2 F g.a g.b g.c g.d))) := by
            have hdet : F.add (det2 F g.a g.b g.c g.d) (F.neg (det2 F g.a g.b g.c g.d)) = F.zero := add_right_neg F _
            calc _ = F.add (F.add (F.add (F.mul r1 r1) (F.neg (F.mul r2 r2)))
                      (F.add (F.neg (F.mul (F.add g.a g.d) r1)) (F.mul (F.add g.a g.d) r2))) F.zero := (add_zero F _).symm
              _ = F.add (F.add (F.add (F.mul r1 r1) (F.neg (F.mul r2 r2)))
                      (F.add (F.neg (F.mul (F.add g.a g.d) r1)) (F.mul (F.add g.a g.d) r2)))
                    (F.add (det2 F g.a g.b g.c g.d) (F.neg (det2 F g.a g.b g.c g.d))) := by rw [hdet]
              _ = _ := by ac_rfl
        _ = F.zero := hdiff
    have hfac : F.add (F.mul r1 r1) (F.neg (F.mul r2 r2)) =
        F.mul (F.add r1 r2) (F.add r1 (F.neg r2)) := by
      rw [F.left_distrib, right_distrib, right_distrib, mul_neg, mul_neg]
      have hc : F.add (F.mul r2 r1) (F.neg (F.mul r1 r2)) = F.zero := by
        rw [F.mul_comm r2 r1, add_right_neg]
      calc F.add (F.mul r1 r1) (F.neg (F.mul r2 r2))
          = F.add (F.add (F.mul r1 r1) (F.neg (F.mul r2 r2))) F.zero := (add_zero F _).symm
        _ = F.add (F.add (F.mul r1 r1) (F.neg (F.mul r2 r2))) (F.add (F.mul r2 r1) (F.neg (F.mul r1 r2))) := by rw [hc]
        _ = _ := by ac_rfl
    rw [hfac, ← neg_mul, ← right_distrib] at h1
    have hsub_ne : F.add r1 (F.neg r2) ≠ F.zero := by
      intro h0
      have := neg_eq_of_add_eq_zero F h0
      have h2 := congrArg F.neg this
      rw [neg_neg, neg_neg] at h2
      exact hne h2.symm
    rcases (mul_eq_zero_iff F).mp h1 with hzero | hzero
    · have := neg_eq_of_add_eq_zero F hzero
      have h2 := congrArg F.neg this
      rw [neg_neg, neg_neg] at h2
      exact h2.symm
    · exact absurd hzero hsub_ne
  -- Now x^2 - (r1 + r2)x + det = 0 and r1^2 - (r1 + r2)r1 + det = 0 => (x - r1)(x - r2) = 0
  have hprod : F.mul (F.add x (F.neg r1)) (F.add x (F.neg r2)) = F.zero := by
    have hdiff : F.add (charPolyEval F g x) (F.neg (charPolyEval F g r1)) = F.zero := by
      rw [hx, hr1, neg_zero, F.zero_add]
    simp only [charPolyEval, ← hsum, neg_add, neg_neg] at hdiff
    rw [F.left_distrib, right_distrib, right_distrib, mul_neg, mul_neg, neg_mul, neg_mul, neg_neg]
    calc F.add (F.add (F.mul x x) (F.neg (F.mul r1 x))) (F.add (F.neg (F.mul x r2)) (F.mul r1 r2))
        = F.add (F.add (F.add (F.mul x x) (F.neg (F.mul (F.add r1 r2) x))) (det2 F g.a g.b g.c g.d))
            (F.add (F.add (F.neg (F.mul r1 r1)) (F.mul (F.add r1 r2) r1)) (F.neg (det2 F g.a g.b g.c g.d))) := by
          rw [right_distrib, right_distrib, neg_add]
          have hd : F.add (det2 F g.a g.b g.c g.d) (F.neg (det2 F g.a g.b g.c g.d)) = F.zero := add_right_neg F _
          have hr : F.add (F.neg (F.mul r1 r1)) (F.mul r1 r1) = F.zero := F.add_left_neg _
          have hm1 : F.mul x r2 = F.mul r2 x := F.mul_comm _ _
          have hm2 : F.mul r2 r1 = F.mul r1 r2 := F.mul_comm _ _
          rw [hm1, hm2]
          calc _ = F.add (F.add (F.add (F.mul x x) (F.neg (F.mul r1 x))) (F.add (F.neg (F.mul r2 x)) (F.mul r1 r2)))
                    (F.add F.zero F.zero) := by rw [F.zero_add, add_zero]
            _ = F.add (F.add (F.add (F.mul x x) (F.neg (F.mul r1 x))) (F.add (F.neg (F.mul r2 x)) (F.mul r1 r2)))
                  (F.add (F.add (det2 F g.a g.b g.c g.d) (F.neg (det2 F g.a g.b g.c g.d)))
                    (F.add (F.neg (F.mul r1 r1)) (F.mul r1 r1))) := by rw [hd, hr]
            _ = _ := by ac_rfl
      _ = F.zero := hdiff
  rcases (mul_eq_zero_iff F).mp hprod with h1 | h2
  · left
    have := neg_eq_of_add_eq_zero F h1
    have h' := congrArg F.neg this
    rw [neg_neg, neg_neg] at h'
    exact h'.symm
  · right
    have := neg_eq_of_add_eq_zero F h2
    have h' := congrArg F.neg this
    rw [neg_neg, neg_neg] at h'
    exact h'.symm

private theorem fix_iff_eigen (F : FinField) (g : GL2 F) (L : P1 F) :
    gl2ActP1 F g L = L ↔
    ∃ lam : F.Carrier, (matVec F g (toVec F L)) = (F.mul lam (toVec F L).1, F.mul lam (toVec F L).2) := by
  cases L with
  | inf =>
    simp only [gl2ActP1, matVec, toVec, mul_one, mul_zero, add_zero]
    constructor
    · intro h
      cases hc : F.decEq g.c F.zero with
      | isTrue hc0 =>
        refine ⟨g.a, Prod.ext ?_ ?_⟩
        · rfl
        · exact hc0
      | isFalse hc0 =>
        rw [hc] at h; cases h
    · rintro ⟨lam, h⟩
      have hc0 : g.c = F.zero := by
        have h2 := congrArg Prod.snd h
        simp only [mul_zero] at h2
        exact h2
      cases hc : F.decEq g.c F.zero with
      | isTrue _ => rfl
      | isFalse hne => exact absurd hc0 hne
  | pt u =>
    simp only [gl2ActP1, matVec, toVec, mul_one]
    constructor
    · intro h
      cases hden : F.decEq (F.add (F.mul g.c u) g.d) F.zero with
      | isTrue _ => rw [hden] at h; cases h
      | isFalse hne =>
        rw [hden] at h
        injection h with hu
        refine ⟨F.add (F.mul g.c u) g.d, Prod.ext ?_ ?_⟩
        · have h1 := congrArg (F.mul (F.add (F.mul g.c u) g.d)) hu
          rw [F.mul_comm (F.add (F.mul g.c u) g.d) (F.mul _ _), F.mul_assoc,
            inv_mul_cancel F _ hne, mul_one] at h1
          exact h1
        · exact rfl
    · rintro ⟨lam, h⟩
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [mul_one] at h2
      have hlam_ne : lam ≠ F.zero := by
        intro h0
        rw [h0, zero_mul F] at h1
        rw [h0] at h2
        have hnv := matVec_ne_zero F g (v := (u, F.one)) (Or.inr (fun h => F.zero_ne_one h.symm))
        simp only [matVec, mul_one] at hnv
        rcases hnv with hnv1 | hnv2
        · exact hnv1 h1
        · exact hnv2 h2
      rw [h2]
      cases hden : F.decEq lam F.zero with
      | isTrue h0 => exact absurd h0 hlam_ne
      | isFalse _ =>
        dsimp only
        congr 1
        dsimp only at h1
        rw [h1, F.mul_comm lam u, F.mul_assoc, F.mul_inv_cancel lam hlam_ne, mul_one]

private theorem eigen_is_charPoly_root (F : FinField) (g : GL2 F) {L : P1 F} {lam : F.Carrier}
    (heig : matVec F g (toVec F L) = (F.mul lam (toVec F L).1, F.mul lam (toVec F L).2)) :
    charPolyEval F g lam = F.zero := by
  have h1 := congrArg Prod.fst heig
  have h2 := congrArg Prod.snd heig
  simp only [matVec] at h1 h2
  -- (a - lam) x + b y = 0, c x + (d - lam) y = 0, with (x, y) ≠ (0, 0)
  -- So det = (a - lam)(d - lam) - b c = charPolyEval F g lam = 0!
  let x := (toVec F L).1
  let y := (toVec F L).2
  have hxy : x ≠ F.zero ∨ y ≠ F.zero := by
    cases L with
    | inf => exact Or.inl (fun h => F.zero_ne_one h.symm)
    | pt _ => exact Or.inr (fun h => F.zero_ne_one h.symm)
  have e1 : F.add (F.mul (F.add g.a (F.neg lam)) x) (F.mul g.b y) = F.zero := by
    rw [right_distrib, neg_mul]
    calc F.add (F.add (F.mul g.a x) (F.neg (F.mul lam x))) (F.mul g.b y)
        = F.add (F.add (F.mul g.a x) (F.mul g.b y)) (F.neg (F.mul lam x)) := by ac_rfl
      _ = F.zero := by rw [h1, add_right_neg]
  have e2 : F.add (F.mul g.c x) (F.mul (F.add g.d (F.neg lam)) y) = F.zero := by
    rw [right_distrib, neg_mul]
    calc F.add (F.mul g.c x) (F.add (F.mul g.d y) (F.neg (F.mul lam y)))
        = F.add (F.add (F.mul g.c x) (F.mul g.d y)) (F.neg (F.mul lam y)) := by ac_rfl
      _ = F.zero := by rw [h2, add_right_neg]
  have hcp : charPolyEval F g lam =
      F.add (F.mul (F.add g.a (F.neg lam)) (F.add g.d (F.neg lam))) (F.neg (F.mul g.b g.c)) := by
    simp only [charPolyEval, det2, F.left_distrib, right_distrib, mul_neg, neg_mul, neg_neg, neg_add]
    ac_rfl
  rw [hcp]
  rcases hxy with hx | hy
  · -- Multiply e1 by (d - lam) and subtract b * e2
    have hmul : F.mul (F.add (F.mul (F.add g.a (F.neg lam)) (F.add g.d (F.neg lam))) (F.neg (F.mul g.b g.c))) x = F.zero := by
      have hsub := congrArg (fun t => F.add (F.mul (F.add g.d (F.neg lam)) t) (F.neg (F.mul g.b (F.add (F.mul g.c x) (F.mul (F.add g.d (F.neg lam)) y))))) e1
      have hsub_rhs : F.add (F.mul (F.add g.d (F.neg lam)) F.zero) (F.neg (F.mul g.b (F.add (F.mul g.c x) (F.mul (F.add g.d (F.neg lam)) y)))) = F.zero := by
        rw [e2, mul_zero F, mul_zero F, neg_zero F, F.zero_add]
      rw [hsub_rhs, F.left_distrib, F.left_distrib, neg_add] at hsub
      rw [right_distrib, neg_mul]
      have hc : F.add (F.mul (F.add g.d (F.neg lam)) (F.mul g.b y))
          (F.neg (F.mul g.b (F.mul (F.add g.d (F.neg lam)) y))) = F.zero := by
        have : F.mul (F.add g.d (F.neg lam)) (F.mul g.b y) = F.mul g.b (F.mul (F.add g.d (F.neg lam)) y) := by ac_rfl
        rw [this, add_right_neg]
      calc F.add (F.mul (F.mul (F.add g.a (F.neg lam)) (F.add g.d (F.neg lam))) x) (F.neg (F.mul (F.mul g.b g.c) x))
          = F.add (F.add (F.mul (F.mul (F.add g.a (F.neg lam)) (F.add g.d (F.neg lam))) x) (F.neg (F.mul (F.mul g.b g.c) x))) F.zero := (add_zero F _).symm
        _ = F.add (F.add (F.mul (F.mul (F.add g.a (F.neg lam)) (F.add g.d (F.neg lam))) x) (F.neg (F.mul (F.mul g.b g.c) x)))
              (F.add (F.mul (F.add g.d (F.neg lam)) (F.mul g.b y)) (F.neg (F.mul g.b (F.mul (F.add g.d (F.neg lam)) y)))) := by rw [hc]
        _ = F.add (F.add (F.mul (F.add g.d (F.neg lam)) (F.mul (F.add g.a (F.neg lam)) x))
              (F.mul (F.add g.d (F.neg lam)) (F.mul g.b y)))
              (F.add (F.neg (F.mul g.b (F.mul g.c x))) (F.neg (F.mul g.b (F.mul (F.add g.d (F.neg lam)) y)))) := by
            have t1 : F.mul (F.mul (F.add g.a (F.neg lam)) (F.add g.d (F.neg lam))) x =
                F.mul (F.add g.d (F.neg lam)) (F.mul (F.add g.a (F.neg lam)) x) := by ac_rfl
            have t2 : F.mul (F.mul g.b g.c) x = F.mul g.b (F.mul g.c x) := by ac_rfl
            rw [t1, t2]; ac_rfl
        _ = F.zero := hsub
    rcases (mul_eq_zero_iff F).mp hmul with h0 | h0
    · exact h0
    · exact absurd h0 hx
  · -- Multiply e2 by (a - lam) and subtract c * e1
    have hmul : F.mul (F.add (F.mul (F.add g.a (F.neg lam)) (F.add g.d (F.neg lam))) (F.neg (F.mul g.b g.c))) y = F.zero := by
      have hsub := congrArg (fun t => F.add (F.mul (F.add g.a (F.neg lam)) t) (F.neg (F.mul g.c (F.add (F.mul (F.add g.a (F.neg lam)) x) (F.mul g.b y))))) e2
      have hsub_rhs : F.add (F.mul (F.add g.a (F.neg lam)) F.zero) (F.neg (F.mul g.c (F.add (F.mul (F.add g.a (F.neg lam)) x) (F.mul g.b y)))) = F.zero := by
        rw [e1, mul_zero F, mul_zero F, neg_zero F, F.zero_add]
      rw [hsub_rhs, F.left_distrib, F.left_distrib, neg_add] at hsub
      rw [right_distrib, neg_mul]
      have hc : F.add (F.mul (F.add g.a (F.neg lam)) (F.mul g.c x))
          (F.neg (F.mul g.c (F.mul (F.add g.a (F.neg lam)) x))) = F.zero := by
        have : F.mul (F.add g.a (F.neg lam)) (F.mul g.c x) = F.mul g.c (F.mul (F.add g.a (F.neg lam)) x) := by ac_rfl
        rw [this, add_right_neg]
      calc F.add (F.mul (F.mul (F.add g.a (F.neg lam)) (F.add g.d (F.neg lam))) y) (F.neg (F.mul (F.mul g.b g.c) y))
          = F.add (F.add (F.mul (F.mul (F.add g.a (F.neg lam)) (F.add g.d (F.neg lam))) y) (F.neg (F.mul (F.mul g.b g.c) y))) F.zero := (add_zero F _).symm
        _ = F.add (F.add (F.mul (F.mul (F.add g.a (F.neg lam)) (F.add g.d (F.neg lam))) y) (F.neg (F.mul (F.mul g.b g.c) y)))
              (F.add (F.mul (F.add g.a (F.neg lam)) (F.mul g.c x)) (F.neg (F.mul g.c (F.mul (F.add g.a (F.neg lam)) x)))) := by rw [hc]
        _ = F.add (F.add (F.mul (F.add g.a (F.neg lam)) (F.mul g.c x))
              (F.mul (F.add g.a (F.neg lam)) (F.mul (F.add g.d (F.neg lam)) y)))
              (F.add (F.neg (F.mul g.c (F.mul (F.add g.a (F.neg lam)) x))) (F.neg (F.mul g.c (F.mul g.b y)))) := by
            have t1 : F.mul (F.mul (F.add g.a (F.neg lam)) (F.add g.d (F.neg lam))) y =
                F.mul (F.add g.a (F.neg lam)) (F.mul (F.add g.d (F.neg lam)) y) := by ac_rfl
            have t2 : F.mul (F.mul g.b g.c) y = F.mul g.c (F.mul g.b y) := by ac_rfl
            rw [t1, t2]; ac_rfl
        _ = F.zero := hsub
    rcases (mul_eq_zero_iff F).mp hmul with h0 | h0
    · exact h0
    · exact absurd h0 hy

private theorem nonscalar_unique_eigenline (F : FinField) (g : GL2 F) (hns : ¬ isScalar F g)
    {lam : F.Carrier} (hroot : charPolyEval F g lam = F.zero) :
    ∃ L0 : P1 F, (matVec F g (toVec F L0) = (F.mul lam (toVec F L0).1, F.mul lam (toVec F L0).2)) ∧
      ∀ L : P1 F, matVec F g (toVec F L) = (F.mul lam (toVec F L).1, F.mul lam (toVec F L).2) → L = L0 := by
  have hcp : F.add (F.mul (F.add g.a (F.neg lam)) (F.add g.d (F.neg lam))) (F.neg (F.mul g.b g.c)) = F.zero := by
    rw [← hroot]
    simp only [charPolyEval, det2, F.left_distrib, right_distrib, mul_neg, neg_mul, neg_neg, neg_add]
    ac_rfl
  -- Since g is not scalar, at least one of (g.a - lam, g.b, g.c, g.d - lam) is nonzero!
  cases hc : F.decEq g.c F.zero with
  | isFalse hc0 =>
    -- c ≠ 0: unique line is pt ((lam - d) / c)
    let u0 := F.mul (F.add lam (F.neg g.d)) (F.inv g.c)
    refine ⟨P1.pt u0, ?_, ?_⟩
    · simp only [matVec, toVec, mul_one]
      have h2 : F.add (F.mul g.c u0) g.d = lam := by
        simp only [u0]
        rw [F.mul_comm (F.add lam (F.neg g.d)), ← F.mul_assoc, F.mul_inv_cancel g.c hc0, F.one_mul,
          F.add_assoc, F.add_left_neg, add_zero]
      refine Prod.ext ?_ h2
      -- g.a * u0 + g.b = lam * u0 <=> (g.a - lam) * (lam - g.d) / c + g.b = 0
      apply mul_left_cancel F hc0
      rw [F.left_distrib]
      have hcu0 : F.mul g.c u0 = F.add lam (F.neg g.d) := by
        simp only [u0]; rw [F.mul_comm (F.add lam (F.neg g.d)), ← F.mul_assoc, F.mul_inv_cancel g.c hc0, F.one_mul]
      have t1 : F.mul g.c (F.mul g.a u0) = F.mul g.a (F.mul g.c u0) := by ac_rfl
      have t2 : F.mul g.c (F.mul lam u0) = F.mul lam (F.mul g.c u0) := by ac_rfl
      rw [t1, t2, hcu0]
      have hdiff : F.add (F.add (F.mul g.a (F.add lam (F.neg g.d))) (F.mul g.c g.b))
          (F.neg (F.mul lam (F.add lam (F.neg g.d)))) = F.zero := by
        have h' : F.add (F.mul (F.add g.a (F.neg lam)) (F.add lam (F.neg g.d))) (F.mul g.c g.b) = F.zero := by
          have hneg_eq : F.add lam (F.neg g.d) = F.neg (F.add g.d (F.neg lam)) := by
            rw [neg_add, neg_neg, F.add_comm]
          rw [hneg_eq, mul_neg, F.mul_comm g.c g.b]
          have := congrArg F.neg hcp
          rw [neg_add, neg_neg, neg_zero] at this
          exact this
        rw [right_distrib, neg_mul] at h'
        calc F.add (F.add (F.mul g.a (F.add lam (F.neg g.d))) (F.mul g.c g.b))
                (F.neg (F.mul lam (F.add lam (F.neg g.d))))
            = F.add (F.add (F.mul g.a (F.add lam (F.neg g.d))) (F.neg (F.mul lam (F.add lam (F.neg g.d)))))
                (F.mul g.c g.b) := by ac_rfl
          _ = F.zero := h'
      have := neg_eq_of_add_eq_zero F hdiff
      have h3 := congrArg F.neg this
      rw [neg_neg, neg_neg] at h3
      exact h3.symm
    · intro L hL
      cases L with
      | inf =>
        have h2 := congrArg Prod.snd hL
        simp only [matVec, toVec, mul_one, mul_zero, add_zero] at h2
        exact absurd h2 hc0
      | pt u =>
        have h2 := congrArg Prod.snd hL
        simp only [matVec, toVec, mul_one] at h2
        congr 1
        apply mul_left_cancel F hc0
        have hcu0 : F.mul g.c u0 = F.add lam (F.neg g.d) := by
          simp only [u0]; rw [F.mul_comm (F.add lam (F.neg g.d)), ← F.mul_assoc, F.mul_inv_cancel g.c hc0, F.one_mul]
        rw [hcu0]
        apply add_left_cancel F (a := g.d)
        rw [F.add_comm g.d (F.mul g.c u), h2, F.add_comm g.d, F.add_assoc, F.add_left_neg, add_zero]
  | isTrue hc0 =>
    -- c = 0: then (a - lam)(d - lam) = 0!
    rw [hc0, mul_zero, neg_zero, add_zero] at hcp
    cases hb : F.decEq g.b F.zero with
    | isFalse hb0 =>
      -- c = 0, b ≠ 0
      cases ha : F.decEq (F.add g.a (F.neg lam)) F.zero with
      | isTrue ha0 =>
        -- a = lam: unique line is inf! (If pt u is fixed: lam*u + b = lam*u => b = 0, contradiction!)
        have halam : g.a = lam := by
          have := neg_eq_of_add_eq_zero F ha0
          have h2 := congrArg F.neg this; rw [neg_neg, neg_neg] at h2; exact h2.symm
        refine ⟨P1.inf, ?_, ?_⟩
        · simp only [matVec, toVec, hc0, halam, mul_one, mul_zero, add_zero]
        · intro L hL
          cases L with
          | inf => rfl
          | pt u =>
            have h1 := congrArg Prod.fst hL
            simp only [matVec, toVec, halam, mul_one] at h1
            have hbzero : g.b = F.zero := add_left_cancel F (a := F.mul lam u) (by rw [h1, add_zero])
            exact absurd hbzero hb0
      | isFalse ha0 =>
        -- a ≠ lam, so d = lam! Unique line is pt (-b / (a - lam))
        have hdlam : g.d = lam := by
          rcases (mul_eq_zero_iff F).mp hcp with h0 | h0
          · exact absurd h0 ha0
          · have := neg_eq_of_add_eq_zero F h0
            have h2 := congrArg F.neg this; rw [neg_neg, neg_neg] at h2; exact h2.symm
        let u0 := F.mul (F.neg g.b) (F.inv (F.add g.a (F.neg lam)))
        refine ⟨P1.pt u0, ?_, ?_⟩
        · simp only [matVec, toVec, hc0, hdlam, mul_one, zero_mul, F.zero_add]
          refine Prod.ext ?_ rfl
          have h1 : F.mul (F.add g.a (F.neg lam)) u0 = F.neg g.b := by
            simp only [u0]
            rw [F.mul_comm (F.neg g.b), ← F.mul_assoc, F.mul_inv_cancel _ ha0, F.one_mul]
          rw [right_distrib, neg_mul] at h1
          have h2 := congrArg (F.add (F.mul lam u0)) h1
          rw [F.add_comm (F.mul lam u0) (F.add _ _), F.add_assoc, F.add_left_neg, add_zero] at h2
          have h3 := congrArg (F.add g.b) h2
          rw [F.add_comm g.b (F.mul g.a u0), F.add_comm g.b (F.add _ _), F.add_assoc, F.add_left_neg, add_zero] at h3
          exact h3
        · intro L hL
          cases L with
          | inf =>
            have h1 := congrArg Prod.fst hL
            simp only [matVec, toVec, mul_one, mul_zero, add_zero] at h1
            apply absurd _ ha0
            rw [h1, add_right_neg]
          | pt u =>
            have h1 := congrArg Prod.fst hL
            simp only [matVec, toVec, mul_one] at h1
            congr 1
            apply mul_left_cancel F ha0
            have hu0 : F.mul (F.add g.a (F.neg lam)) u0 = F.neg g.b := by
              simp only [u0]
              rw [F.mul_comm (F.neg g.b), ← F.mul_assoc, F.mul_inv_cancel _ ha0, F.one_mul]
            rw [hu0, right_distrib, neg_mul]
            apply neg_eq_of_add_eq_zero F
            calc F.add g.b (F.add (F.mul g.a u) (F.neg (F.mul lam u)))
                = F.add (F.add (F.mul g.a u) g.b) (F.neg (F.mul lam u)) := by ac_rfl
              _ = F.zero := by rw [h1, add_right_neg]
    | isTrue hb0 =>
      -- c = 0, b = 0, and ¬ isScalar => a ≠ d!
      have had : g.a ≠ g.d := fun heq => hns ⟨hb0, hc0, heq⟩
      rcases (mul_eq_zero_iff F).mp hcp with ha0 | hd0
      · have halam : g.a = lam := by
          have := neg_eq_of_add_eq_zero F ha0
          have h2 := congrArg F.neg this; rw [neg_neg, neg_neg] at h2; exact h2.symm
        refine ⟨P1.inf, ?_, ?_⟩
        · simp only [matVec, toVec, hc0, halam, mul_one, mul_zero, add_zero]
        · intro L hL
          cases L with
          | inf => rfl
          | pt u =>
            have h2 := congrArg Prod.snd hL
            simp only [matVec, toVec, hc0, mul_one, zero_mul, F.zero_add] at h2
            exact absurd (halam.trans h2.symm) had
      · have hdlam : g.d = lam := by
          have := neg_eq_of_add_eq_zero F hd0
          have h2 := congrArg F.neg this; rw [neg_neg, neg_neg] at h2; exact h2.symm
        refine ⟨P1.pt F.zero, ?_, ?_⟩
        · simp only [matVec, toVec, hb0, hc0, hdlam, mul_one, mul_zero, add_zero, F.zero_add]
        · intro L hL
          cases L with
          | inf =>
            have h1 := congrArg Prod.fst hL
            simp only [matVec, toVec, mul_one, mul_zero, add_zero] at h1
            exact absurd (h1.trans hdlam.symm) had
          | pt u =>
            have h1 := congrArg Prod.fst hL
            simp only [matVec, toVec, hb0, mul_one, add_zero] at h1
            congr 1
            have hsub : F.mul (F.add g.a (F.neg g.d)) u = F.zero := by
              rw [right_distrib, neg_mul, hdlam, h1, add_right_neg]
            have had_ne : F.add g.a (F.neg g.d) ≠ F.zero := by
              intro h0
              have := neg_eq_of_add_eq_zero F h0
              have h2 := congrArg F.neg this; rw [neg_neg, neg_neg] at h2
              exact had h2.symm
            rcases (mul_eq_zero_iff F).mp hsub with h0 | h0
            · exact absurd h0 had_ne
            · exact h0

private theorem part4 (F : FinField) :
    (∀ g : GL2 F, isScalar F g ∨ isUnipotentType F g ∨ isSplitRegSS F g ∨ isEllipticRegSS F g) ∧
    (∀ g : GL2 F, isScalar F g → lusztigFiberCount F WeylElt.s g = 0 ∧ chiSt F g = Int.ofNat (q F)) ∧
    (∀ g : GL2 F, isUnipotentType F g → lusztigFiberCount F WeylElt.s g = Int.ofNat (q F) ∧ chiSt F g = 0) ∧
    (∀ g : GL2 F, isSplitRegSS F g → lusztigFiberCount F WeylElt.s g = Int.ofNat (q F) - 1 ∧ chiSt F g = 1) ∧
    (∀ g : GL2 F, isEllipticRegSS F g → lusztigFiberCount F WeylElt.s g = Int.ofNat (q F) + 1 ∧ chiSt F g = -1) := by
  have hts := (part3 F).2.1
  have hfrom_st : ∀ g (k : Int), chiSt F g = k → lusztigFiberCount F WeylElt.s g = Int.ofNat (q F) - k ∧ chiSt F g = k := by
    intro g k hk
    refine ⟨?_, hk⟩
    rw [hts g, hk]; simp only [chiTriv, Int.mul_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Exhaustiveness
    intro g
    by_cases hsc : isScalar F g
    · exact Or.inl hsc
    · by_cases hroot : ∃ lam, charPolyEval F g lam = F.zero
      · obtain ⟨lam1, hlam1⟩ := hroot
        by_cases hroot2 : ∃ lam2, lam2 ≠ lam1 ∧ charPolyEval F g lam2 = F.zero
        · obtain ⟨lam2, hne, hlam2⟩ := hroot2
          exact Or.inr (Or.inr (Or.inl ⟨lam1, lam2, hne.symm, hlam1, hlam2⟩))
        · refine Or.inr (Or.inl ⟨hsc, lam1, hlam1, fun mu hmu => ?_⟩)
          cases F.decEq mu lam1 with
          | isTrue h => exact h
          | isFalse hne => exact absurd ⟨mu, hne, hmu⟩ hroot2
      · exact Or.inr (Or.inr (Or.inr (fun lam hlam => hroot ⟨lam, hlam⟩)))
  · -- Scalar
    intro g ⟨hb0, hc0, had⟩
    have hfix : ∀ L : P1 F, gl2ActP1 F g L = L := by
      intro L
      rw [fix_iff_eigen]
      refine ⟨g.a, ?_⟩
      simp only [matVec, hb0, hc0, ← had, mul_zero, zero_mul, add_zero, F.zero_add]
    have hst : chiSt F g = Int.ofNat (q F) := by
      simp only [chiSt, lusztigFiberCount]
      rw [← foldl_add_filter_eq]
      rw [foldl_add_congr (p1Elems F) (g := fun _ => 1)]
      · rw [foldl_add_const, p1Elems_length, Int.mul_one]; simp only [Int.ofNat_eq_natCast]; omega
      · intro L _
        cases inRelPosDec F WeylElt.id L (gl2ActP1 F g L) with
        | isTrue _ => rfl
        | isFalse hf => exact absurd (hfix L).symm hf
    have ⟨h1, h2⟩ := hfrom_st g (Int.ofNat (q F)) hst
    exact ⟨by omega, h2⟩
  · -- Unipotent
    intro g ⟨hns, lam, hlam, huniq⟩
    obtain ⟨L0, hL0eig, hL0uniq⟩ := nonscalar_unique_eigenline F g hns hlam
    have hfix_iff : ∀ L : P1 F, gl2ActP1 F g L = L ↔ L = L0 := by
      intro L
      rw [fix_iff_eigen]
      constructor
      · rintro ⟨mu, hmu⟩
        have hmu_eq : mu = lam := huniq mu (eigen_is_charPoly_root F g hmu)
        subst hmu_eq
        exact hL0uniq L hmu
      · intro h; subst h; exact ⟨lam, hL0eig⟩
    have hst : chiSt F g = 0 := by
      simp only [chiSt]
      rw [lusztigFiberCount_eq_foldl]
      letI : DecidableEq (P1 F) := p1DecEq F
      rw [foldl_add_erase (p1Elems F) (p1Elems_nodup F) L0 (p1Elems_complete F L0)]
      have h0 : (if (inRelPosDec F WeylElt.id L0 (gl2ActP1 F g L0)).decide then (1 : Int) else 0) = 1 := by
        have ht : inRelPos F WeylElt.id L0 (gl2ActP1 F g L0) := ((hfix_iff L0).mpr rfl).symm
        simp only [decEq_decide_pos ht, if_true]
      have hrest : ((p1Elems F).erase L0).foldl (fun acc L => acc +
          if (inRelPosDec F WeylElt.id L (gl2ActP1 F g L)).decide then (1 : Int) else 0) 0 = 0 := by
        rw [foldl_add_congr ((p1Elems F).erase L0) (g := fun _ => 0)]
        · rw [foldl_add_const, Int.mul_zero]
        · intro L hL
          have hne : L ≠ L0 := fun heq => List.Nodup.not_mem_erase (p1Elems_nodup F) (heq ▸ hL)
          have hf : ¬ inRelPos F WeylElt.id L (gl2ActP1 F g L) := fun ht => hne ((hfix_iff L).mp ht.symm)
          simp only [decEq_decide_neg hf, Bool.false_eq_true, if_false]
      rw [h0, hrest]; omega
    have ⟨h1, h2⟩ := hfrom_st g 0 hst
    exact ⟨by omega, h2⟩
  · -- Split regular semisimple
    intro g ⟨lam1, lam2, hne, hlam1, hlam2⟩
    have hns : ¬ isScalar F g := by
      rintro ⟨hb0, hc0, had⟩
      have hroot : ∀ r, charPolyEval F g r = F.zero → r = g.a := by
        intro r hr
        have hsq : F.mul (F.add r (F.neg g.a)) (F.add r (F.neg g.a)) = F.zero := by
          rw [← hr]
          simp only [charPolyEval, det2, hb0, hc0, ← had, mul_zero, neg_zero, add_zero,
            F.left_distrib, right_distrib, mul_neg, neg_mul, neg_neg, neg_add]
          ac_rfl
        rcases (mul_eq_zero_iff F).mp hsq with h0 | h0
        · have := neg_eq_of_add_eq_zero F h0; have h2 := congrArg F.neg this; rw [neg_neg, neg_neg] at h2; exact h2.symm
        · have := neg_eq_of_add_eq_zero F h0; have h2 := congrArg F.neg this; rw [neg_neg, neg_neg] at h2; exact h2.symm
      exact hne ((hroot lam1 hlam1).trans (hroot lam2 hlam2).symm)
    obtain ⟨L1, hL1eig, hL1uniq⟩ := nonscalar_unique_eigenline F g hns hlam1
    obtain ⟨L2, hL2eig, hL2uniq⟩ := nonscalar_unique_eigenline F g hns hlam2
    have hL12 : L1 ≠ L2 := by
      intro heq; subst heq
      have h := hL1eig.symm.trans hL2eig
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      have hsub1 : F.mul (F.add lam1 (F.neg lam2)) (toVec F L1).1 = F.zero := by
        rw [right_distrib, neg_mul, h1, add_right_neg]
      have hsub2 : F.mul (F.add lam1 (F.neg lam2)) (toVec F L1).2 = F.zero := by
        rw [right_distrib, neg_mul, h2, add_right_neg]
      have hne_sub : F.add lam1 (F.neg lam2) ≠ F.zero := by
        intro h0; have := neg_eq_of_add_eq_zero F h0; have h' := congrArg F.neg this; rw [neg_neg, neg_neg] at h'; exact hne h'.symm
      cases L1 with
      | inf =>
        simp only [toVec, mul_one] at hsub1
        exact hne_sub hsub1
      | pt _ =>
        simp only [toVec, mul_one] at hsub2
        exact hne_sub hsub2
    have hfix_iff : ∀ L : P1 F, gl2ActP1 F g L = L ↔ L = L1 ∨ L = L2 := by
      intro L
      rw [fix_iff_eigen]
      constructor
      · rintro ⟨mu, hmu⟩
        rcases charPoly_two_roots_unique F g hlam1 hlam2 hne mu (eigen_is_charPoly_root F g hmu) with rfl | rfl
        · exact Or.inl (hL1uniq L hmu)
        · exact Or.inr (hL2uniq L hmu)
      · rintro (rfl | rfl)
        · exact ⟨lam1, hL1eig⟩
        · exact ⟨lam2, hL2eig⟩
    have hst : chiSt F g = 1 := by
      simp only [chiSt]
      rw [lusztigFiberCount_eq_foldl]
      letI : DecidableEq (P1 F) := p1DecEq F
      rw [foldl_add_erase (p1Elems F) (p1Elems_nodup F) L1 (p1Elems_complete F L1)]
      have hL2mem : L2 ∈ (p1Elems F).erase L1 :=
        (List.mem_erase_of_ne hL12.symm).mpr (p1Elems_complete F L2)
      rw [foldl_add_erase ((p1Elems F).erase L1) ((p1Elems_nodup F).erase L1) L2 hL2mem]
      have h1 : (if (inRelPosDec F WeylElt.id L1 (gl2ActP1 F g L1)).decide then (1 : Int) else 0) = 1 := by
        have ht : inRelPos F WeylElt.id L1 (gl2ActP1 F g L1) := ((hfix_iff L1).mpr (Or.inl rfl)).symm
        simp only [decEq_decide_pos ht, if_true]
      have h2 : (if (inRelPosDec F WeylElt.id L2 (gl2ActP1 F g L2)).decide then (1 : Int) else 0) = 1 := by
        have ht : inRelPos F WeylElt.id L2 (gl2ActP1 F g L2) := ((hfix_iff L2).mpr (Or.inr rfl)).symm
        simp only [decEq_decide_pos ht, if_true]
      have hrest : (((p1Elems F).erase L1).erase L2).foldl (fun acc L => acc +
          if (inRelPosDec F WeylElt.id L (gl2ActP1 F g L)).decide then (1 : Int) else 0) 0 = 0 := by
        rw [foldl_add_congr (((p1Elems F).erase L1).erase L2) (g := fun _ => 0)]
        · rw [foldl_add_const, Int.mul_zero]
        · intro L hL
          have hne2 : L ≠ L2 := fun heq => List.Nodup.not_mem_erase ((p1Elems_nodup F).erase L1) (heq ▸ hL)
          have hne1 : L ≠ L1 := fun heq => List.Nodup.not_mem_erase (p1Elems_nodup F) (heq ▸ List.mem_of_mem_erase hL)
          have hf : ¬ inRelPos F WeylElt.id L (gl2ActP1 F g L) := fun ht => by
            rcases (hfix_iff L).mp ht.symm with rfl | rfl
            · exact hne1 rfl
            · exact hne2 rfl
          simp only [decEq_decide_neg hf, Bool.false_eq_true, if_false]
      rw [h1, h2, hrest]; omega
    exact hfrom_st g 1 hst
  · -- Elliptic regular semisimple
    intro g hell
    have hst : chiSt F g = -1 := by
      simp only [chiSt, lusztigFiberCount]
      rw [← foldl_add_filter_eq]
      rw [foldl_add_congr (p1Elems F) (g := fun _ => 0)]
      · rw [foldl_add_const, Int.mul_zero]; omega
      · intro L _
        cases inRelPosDec F WeylElt.id L (gl2ActP1 F g L) with
        | isFalse _ => rfl
        | isTrue ht =>
          obtain ⟨lam, hlam⟩ := (fix_iff_eigen F g L).mp ht.symm
          exact absurd (eigen_is_charPoly_root F g hlam) (hell lam)
    have ⟨h1, h2⟩ := hfrom_st g (-1) hst
    exact ⟨by omega, h2⟩

/-! ## Section 8: Parts 5 & 6 — Schur orthogonality and Deligne-Lusztig -/

private theorem stab_inf_count (F : FinField) :
    (gl2Elems F).foldl (fun acc g => acc + if (p1DecEq F P1.inf (gl2ActP1 F g P1.inf)).decide then (1 : Int) else 0) 0 =
    Int.ofNat (q F) * (Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1) := by
  have hfix : ∀ g : GL2 F, (P1.inf = gl2ActP1 F g P1.inf) ↔ g.c = F.zero := by
    intro g
    simp only [gl2ActP1]
    cases hc : F.decEq g.c F.zero with
    | isTrue hc0 => exact ⟨fun _ => hc0, fun _ => rfl⟩
    | isFalse hc0 => exact ⟨fun h => (by cases h), fun h => absurd h hc0⟩
  -- Count g ∈ gl2Elems F with g.c = 0:
  have hfold_flatMap : ∀ {α β : Type} (l : List α) (f : α → List β) (w : β → Int),
      (l.flatMap f).foldl (fun acc y => acc + w y) 0 =
      l.foldl (fun acc x => acc + (f x).foldl (fun acc2 y => acc2 + w y) 0) 0 := by
    intro α β l f w
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.flatMap_cons, List.foldl_append, List.foldl]
      rw [foldl_add_shift (as.flatMap f) w, ih]
      symm
      rw [foldl_add_shift as (fun x => (f x).foldl (fun acc2 y => acc2 + w y) 0), Int.zero_add]
  simp only [gl2Elems]
  rw [hfold_flatMap]
  rw [foldl_add_congr F.elems (g := fun a => if (F.decEq a F.zero).decide then 0 else Int.ofNat (q F) * (Int.ofNat (q F) - 1)) (fun a _ => by
    rw [hfold_flatMap]
    rw [foldl_add_congr F.elems (g := fun _ => if (F.decEq a F.zero).decide then 0 else Int.ofNat (q F) - 1) (fun b _ => by
      rw [hfold_flatMap]
      letI : DecidableEq F.Carrier := F.decEq
      rw [foldl_add_erase F.elems F.elems_nodup F.zero (F.elems_complete F.zero)]
      rw [foldl_add_congr (F.elems.erase F.zero) (g := fun _ => 0) (fun c hc => by
        have hc0 : c ≠ F.zero := fun heq => List.Nodup.not_mem_erase F.elems_nodup (heq ▸ hc)
        rw [foldl_add_congr _ (g := fun _ => 0)]
        · rw [foldl_add_const, Int.mul_zero]
        · intro g hg
          obtain ⟨d, _, hd⟩ := List.mem_filterMap.mp hg
          cases hdet : F.decEq (det2 F a b c d) F.zero with
          | isTrue _ => rw [hdet] at hd; cases hd
          | isFalse _ =>
            rw [hdet] at hd
            injection hd with hgeq
            have hgc : g.c = c := (congrArg GL2.c hgeq).symm
            have hf : P1.inf ≠ gl2ActP1 F g P1.inf := fun ht => (hgc ▸ hc0) ((hfix g).mp ht)
            simp only [decEq_decide_neg hf, Bool.false_eq_true, if_false])]
      rw [foldl_add_const, Int.mul_zero, Int.add_zero]
      rw [foldl_add_congr _ (g := fun _ => (1 : Int)) (fun g hg => by
        obtain ⟨d, _, hd⟩ := List.mem_filterMap.mp hg
        cases hdet : F.decEq (det2 F a b F.zero d) F.zero with
        | isTrue _ => rw [hdet] at hd; cases hd
        | isFalse _ =>
          rw [hdet] at hd
          injection hd with hgeq
          have hgc : g.c = F.zero := (congrArg GL2.c hgeq).symm
          have ht : P1.inf = gl2ActP1 F g P1.inf := (hfix g).mpr hgc
          simp only [decEq_decide_pos ht, if_true])]
      rw [foldl_add_const, Int.mul_one]
      rw [filterMap_det_length_any F a b F.zero _ (fun d => by cases F.decEq (det2 F a b F.zero d) F.zero <;> rfl)]
      cases ha0 : F.decEq a F.zero with
      | isTrue ha0' =>
        simp only [decEq_decide_pos ha0', decide_true, if_true]
        by_cases hb0 : b = F.zero
        · simp only [decEq_decide_pos hb0, if_true]
        · simp only [decEq_decide_neg hb0, Bool.false_eq_true, if_false]
      | isFalse ha0' => simp only [decEq_decide_neg ha0', Bool.false_eq_true, if_false])]
    rw [foldl_add_const]
    cases ha0 : F.decEq a F.zero with
    | isTrue ha0' => simp only [decEq_decide_pos ha0', if_true, Int.mul_zero]
    | isFalse ha0' => simp only [decEq_decide_neg ha0', Bool.false_eq_true, if_false]; rfl)]
  have hmul : F.elems.foldl (fun acc a => acc + if (F.decEq a F.zero).decide then (0 : Int) else Int.ofNat (q F) * (Int.ofNat (q F) - 1)) 0 =
      F.elems.foldl (fun acc a => acc + (Int.ofNat (q F) * (Int.ofNat (q F) - 1)) * (if (F.decEq a F.zero).decide then (0 : Int) else 1)) 0 := by
    apply foldl_add_congr; intro a _
    by_cases ha0 : a = F.zero
    · simp only [decEq_decide_pos ha0, if_true, Int.mul_zero]
    · simp only [decEq_decide_neg ha0, Bool.false_eq_true, if_false, Int.mul_one]
  rw [hmul, foldl_add_mul_left, count_ne_one]

private theorem stab_inf_zero_count (F : FinField) :
    (gl2Elems F).foldl (fun acc g => acc +
      (if (p1DecEq F P1.inf (gl2ActP1 F g P1.inf)).decide then (1 : Int) else 0) *
      (if (p1DecEq F (P1.pt F.zero) (gl2ActP1 F g (P1.pt F.zero))).decide then (1 : Int) else 0)) 0 =
    (Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1) := by
  have hfix : ∀ g : GL2 F, (P1.inf = gl2ActP1 F g P1.inf ∧ P1.pt F.zero = gl2ActP1 F g (P1.pt F.zero)) ↔
      (g.b = F.zero ∧ g.c = F.zero) := by
    intro g
    constructor
    · rintro ⟨h1, h2⟩
      have hc0 : g.c = F.zero := by
        simp only [gl2ActP1] at h1
        cases hc : F.decEq g.c F.zero with
        | isTrue h => exact h
        | isFalse _ => rw [hc] at h1; cases h1
      have hb0 : g.b = F.zero := by
        dsimp only [gl2ActP1] at h2
        rw [hc0, mul_zero F, F.zero_add] at h2
        cases hd : F.decEq g.d F.zero with
        | isTrue _ => rw [hd] at h2; cases h2
        | isFalse hd0 =>
          rw [hd] at h2
          injection h2 with h2'
          have h3 := congrArg (F.mul g.d) h2'.symm
          rw [mul_zero F, F.mul_comm g.d, F.mul_assoc, inv_mul_cancel F g.d hd0, mul_one F] at h3
          rw [mul_zero F, F.zero_add] at h3
          exact h3
      exact ⟨hb0, hc0⟩
    · rintro ⟨hb0, hc0⟩
      have hd0 : g.d ≠ F.zero := by
        intro hd; apply g.det_ne_zero
        simp only [det2, hb0, hc0, hd, mul_zero F, neg_zero F, F.zero_add]
      constructor
      · dsimp only [gl2ActP1]
        cases F.decEq g.c F.zero with | isTrue _ => rfl | isFalse h => exact absurd hc0 h
      · dsimp only [gl2ActP1]; rw [hb0, hc0, mul_zero F, mul_zero F, F.zero_add, F.zero_add]
        cases F.decEq g.d F.zero with
        | isTrue h => exact absurd h hd0
        | isFalse _ => rw [zero_mul F]
  have hfold_flatMap : ∀ {α β : Type} (l : List α) (f : α → List β) (w : β → Int),
      (l.flatMap f).foldl (fun acc y => acc + w y) 0 =
      l.foldl (fun acc x => acc + (f x).foldl (fun acc2 y => acc2 + w y) 0) 0 := by
    intro α β l f w
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.flatMap_cons, List.foldl_append, List.foldl]
      rw [foldl_add_shift (as.flatMap f) w, ih]
      symm
      rw [foldl_add_shift as (fun x => (f x).foldl (fun acc2 y => acc2 + w y) 0), Int.zero_add]
  let w : GL2 F → Int := fun g =>
    (if (p1DecEq F P1.inf (gl2ActP1 F g P1.inf)).decide then (1 : Int) else 0) *
    (if (p1DecEq F (P1.pt F.zero) (gl2ActP1 F g (P1.pt F.zero))).decide then (1 : Int) else 0)
  have hw_pos : ∀ g : GL2 F, g.b = F.zero ∧ g.c = F.zero → w g = 1 := by
    intro g hbc
    have ⟨h1, h2⟩ := (hfix g).mpr hbc
    simp only [w, decEq_decide_pos h1, decEq_decide_pos h2, if_true]; rfl
  have hw_neg : ∀ g : GL2 F, ¬(g.b = F.zero ∧ g.c = F.zero) → w g = 0 := by
    intro g hbc
    simp only [w]
    by_cases h1 : P1.inf = gl2ActP1 F g P1.inf
    · have h2 : P1.pt F.zero ≠ gl2ActP1 F g (P1.pt F.zero) := fun h2 => hbc ((hfix g).mp ⟨h1, h2⟩)
      simp only [decEq_decide_pos h1, decEq_decide_neg h2, Bool.false_eq_true, if_true, if_false, Int.mul_zero]
    · simp only [decEq_decide_neg h1, Bool.false_eq_true, if_false, Int.zero_mul]
  change (gl2Elems F).foldl (fun acc g => acc + w g) 0 = _
  simp only [gl2Elems]
  rw [hfold_flatMap]
  rw [foldl_add_congr F.elems (g := fun a => if (F.decEq a F.zero).decide then 0 else Int.ofNat (q F) - 1) (fun a _ => by
    rw [hfold_flatMap]
    letI : DecidableEq F.Carrier := F.decEq
    rw [foldl_add_erase F.elems F.elems_nodup F.zero (F.elems_complete F.zero)]
    rw [foldl_add_congr (F.elems.erase F.zero) (g := fun _ => 0) (fun b hb => by
      have hb0 : b ≠ F.zero := fun heq => List.Nodup.not_mem_erase F.elems_nodup (heq ▸ hb)
      rw [foldl_add_congr _ (g := fun _ => 0)]
      · rw [foldl_add_const, Int.mul_zero]
      · intro g hg
        obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hg
        obtain ⟨d, _, hd⟩ := List.mem_filterMap.mp hc
        cases hdet : F.decEq (det2 F a b c d) F.zero with
        | isTrue _ => rw [hdet] at hd; cases hd
        | isFalse _ =>
          rw [hdet] at hd
          injection hd with hgeq
          have hgb : g.b = b := (congrArg GL2.b hgeq).symm
          exact hw_neg g (fun h => hb0 (hgb ▸ h.1)))]
    rw [foldl_add_const, Int.mul_zero, Int.add_zero, hfold_flatMap]
    rw [foldl_add_erase F.elems F.elems_nodup F.zero (F.elems_complete F.zero)]
    rw [foldl_add_congr (F.elems.erase F.zero) (g := fun _ => 0) (fun c hc => by
        have hc0 : c ≠ F.zero := fun heq => List.Nodup.not_mem_erase F.elems_nodup (heq ▸ hc)
        rw [foldl_add_congr _ (g := fun _ => 0)]
        · rw [foldl_add_const, Int.mul_zero]
        · intro g hg
          obtain ⟨d, _, hd⟩ := List.mem_filterMap.mp hg
          cases hdet : F.decEq (det2 F a F.zero c d) F.zero with
          | isTrue _ => rw [hdet] at hd; cases hd
          | isFalse _ =>
            rw [hdet] at hd
            injection hd with hgeq
            have hgc : g.c = c := (congrArg GL2.c hgeq).symm
            exact hw_neg g (fun h => hc0 (hgc ▸ h.2)))]
    rw [foldl_add_const, Int.mul_zero, Int.add_zero]
    rw [foldl_add_congr _ (g := fun _ => (1 : Int)) (fun g hg => by
      obtain ⟨d, _, hd⟩ := List.mem_filterMap.mp hg
      cases hdet : F.decEq (det2 F a F.zero F.zero d) F.zero with
      | isTrue _ => rw [hdet] at hd; cases hd
      | isFalse _ =>
        rw [hdet] at hd
        injection hd with hgeq
        have hgb : g.b = F.zero := (congrArg GL2.b hgeq).symm
        have hgc : g.c = F.zero := (congrArg GL2.c hgeq).symm
        exact hw_pos g ⟨hgb, hgc⟩)]
    rw [foldl_add_const, Int.mul_one]
    rw [filterMap_det_length_any F a F.zero F.zero _ (fun d => by cases F.decEq (det2 F a F.zero F.zero d) F.zero <;> rfl)]
    cases ha0 : F.decEq a F.zero with
    | isTrue ha0' => simp only [decEq_decide_pos ha0', decide_true, if_true]
    | isFalse ha0' => simp only [decEq_decide_neg ha0', Bool.false_eq_true, if_false])]
  have hmul : F.elems.foldl (fun acc a => acc + if (F.decEq a F.zero).decide then (0 : Int) else Int.ofNat (q F) - 1) 0 =
      F.elems.foldl (fun acc a => acc + (Int.ofNat (q F) - 1) * (if (F.decEq a F.zero).decide then (0 : Int) else 1)) 0 := by
    apply foldl_add_congr; intro a _
    by_cases ha0 : a = F.zero
    · simp only [decEq_decide_pos ha0, if_true, Int.mul_zero]
    · simp only [decEq_decide_neg ha0, Bool.false_eq_true, if_false, Int.mul_one]
  rw [hmul, foldl_add_mul_left, count_ne_one]

private def gl2_decEq (F : FinField) : DecidableEq (GL2 F) := fun g h =>
  match F.decEq g.a h.a, F.decEq g.b h.b, F.decEq g.c h.c, F.decEq g.d h.d with
  | isTrue ha, isTrue hb, isTrue hc, isTrue hd => isTrue (gl2_ext F ha hb hc hd)
  | isFalse ha, _, _, _ => isFalse (fun h => ha (congrArg GL2.a h))
  | _, isFalse hb, _, _ => isFalse (fun h => hb (congrArg GL2.b h))
  | _, _, isFalse hc, _ => isFalse (fun h => hc (congrArg GL2.c h))
  | _, _, _, isFalse hd => isFalse (fun h => hd (congrArg GL2.d h))

private theorem gl2Sum_conj (F : FinField) (h : GL2 F) (f : GL2 F → Int) :
    (gl2Elems F).foldl (fun acc g => acc + f (gl2Conj F h g)) 0 =
    (gl2Elems F).foldl (fun acc g => acc + f g) 0 := by
  letI : DecidableEq (GL2 F) := gl2_decEq F
  have hmul_assoc : ∀ x y z : GL2 F, gl2Mul F (gl2Mul F x y) z = gl2Mul F x (gl2Mul F y z) := by
    intro x y z
    apply gl2_ext <;> (simp only [gl2Mul, F.left_distrib, right_distrib]; ac_rfl)
  have hmul_one : ∀ x : GL2 F, gl2Mul F x (gl2One F) = x := fun x =>
    gl2_ext F (by simp only [gl2Mul, gl2One, mul_one, mul_zero, add_zero])
      (by simp only [gl2Mul, gl2One, mul_one, mul_zero, F.zero_add])
      (by simp only [gl2Mul, gl2One, mul_one, mul_zero, add_zero])
      (by simp only [gl2Mul, gl2One, mul_one, mul_zero, F.zero_add])
  have hone_mul : ∀ x : GL2 F, gl2Mul F (gl2One F) x = x := fun x =>
    gl2_ext F (by simp only [gl2Mul, gl2One, F.one_mul, zero_mul, add_zero])
      (by simp only [gl2Mul, gl2One, F.one_mul, zero_mul, add_zero])
      (by simp only [gl2Mul, gl2One, F.one_mul, zero_mul, F.zero_add])
      (by simp only [gl2Mul, gl2One, F.one_mul, zero_mul, F.zero_add])
  have hinv_inv : gl2Inv F (gl2Inv F h) = h := by
    calc gl2Inv F (gl2Inv F h) = gl2Mul F (gl2Inv F (gl2Inv F h)) (gl2One F) := (hmul_one _).symm
      _ = gl2Mul F (gl2Inv F (gl2Inv F h)) (gl2Mul F (gl2Inv F h) h) := by rw [gl2_inv_mul]
      _ = gl2Mul F (gl2Mul F (gl2Inv F (gl2Inv F h)) (gl2Inv F h)) h := (hmul_assoc _ _ _).symm
      _ = h := by rw [gl2_inv_mul, hone_mul]
  exact foldl_add_perm_bij (gl2Elems F) (gl2Elems F) (gl2Elems_nodup F) (gl2Elems_nodup F)
    (gl2Conj F h) (gl2Conj F (gl2Inv F h))
    (fun g _ => ⟨gl2Elems_complete F _, by
      simp only [gl2Conj]
      calc gl2Mul F (gl2Mul F (gl2Inv F h) (gl2Mul F (gl2Mul F h g) (gl2Inv F h))) (gl2Inv F (gl2Inv F h))
          = gl2Mul F (gl2Mul F (gl2Mul F (gl2Inv F h) h) g) (gl2Mul F (gl2Inv F h) h) := by
            rw [hinv_inv, hmul_assoc, hmul_assoc, hmul_assoc, ← hmul_assoc (gl2Inv F h) h, ← hmul_assoc (gl2Mul F (gl2Inv F h) h) g]
        _ = g := by rw [gl2_inv_mul, hone_mul, hmul_one]⟩)
    (fun g _ => ⟨gl2Elems_complete F _, by
      simp only [gl2Conj]
      calc gl2Mul F (gl2Mul F h (gl2Mul F (gl2Mul F (gl2Inv F h) g) (gl2Inv F (gl2Inv F h)))) (gl2Inv F h)
          = gl2Mul F (gl2Mul F (gl2Mul F h (gl2Inv F h)) g) (gl2Mul F h (gl2Inv F h)) := by
            rw [hinv_inv, hmul_assoc, hmul_assoc, hmul_assoc, ← hmul_assoc h (gl2Inv F h), ← hmul_assoc (gl2Mul F h (gl2Inv F h)) g]
        _ = g := by rw [gl2_mul_inv, hone_mul, hmul_one]⟩) f

private theorem sum_fix_eq_order (F : FinField) :
    (gl2Elems F).foldl (fun acc g => acc + lusztigFiberCount F WeylElt.id g) 0 = gl2Order F := by
  have h1 : ∀ g, lusztigFiberCount F WeylElt.id g =
      (p1Elems F).foldl (fun acc L => acc + if (p1DecEq F L (gl2ActP1 F g L)).decide then (1 : Int) else 0) 0 := by
    intro g; rw [lusztigFiberCount_eq_foldl]; rfl
  rw [foldl_add_congr (gl2Elems F) (fun g _ => h1 g), foldl_add_swap]
  have hL : ∀ L, L ∈ p1Elems F →
      (gl2Elems F).foldl (fun acc g => acc + if (p1DecEq F L (gl2ActP1 F g L)).decide then (1 : Int) else 0) 0 =
      Int.ofNat (q F) * (Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1) := by
    intro L _
    obtain ⟨h, hh⟩ := (part1 F).2.2.2.1 P1.inf L
    rw [← gl2Sum_conj F h]
    have hcongr : ∀ g, g ∈ gl2Elems F →
        (if (p1DecEq F L (gl2ActP1 F (gl2Conj F h g) L)).decide then (1 : Int) else 0) =
        (if (p1DecEq F P1.inf (gl2ActP1 F g P1.inf)).decide then (1 : Int) else 0) := by
      intro g _
      have hact : gl2ActP1 F (gl2Conj F h g) L = gl2ActP1 F h (gl2ActP1 F g P1.inf) := by
        simp only [gl2Conj]; rw [gl2ActP1_mul, gl2ActP1_mul, ← hh, gl2ActP1_inv_left]
      have hiff : L = gl2ActP1 F (gl2Conj F h g) L ↔ P1.inf = gl2ActP1 F g P1.inf := by
        rw [hact, ← hh]
        constructor
        · intro heq; have := congrArg (gl2ActP1 F (gl2Inv F h)) heq; rw [gl2ActP1_inv_left, gl2ActP1_inv_left] at this; exact this
        · intro heq; exact congrArg (gl2ActP1 F h) heq
      by_cases ht : P1.inf = gl2ActP1 F g P1.inf
      · simp only [decEq_decide_pos (hiff.mpr ht), decEq_decide_pos ht, if_true]
      · simp only [decEq_decide_neg (fun hx => ht (hiff.mp hx)), decEq_decide_neg ht, Bool.false_eq_true, if_false]
    rw [foldl_add_congr (gl2Elems F) hcongr, stab_inf_count]
  rw [foldl_add_congr (p1Elems F) hL, foldl_add_const, p1Elems_length, gl2Order_eq]
  have hq1 : Int.ofNat (q F + 1) = Int.ofNat (q F) + 1 := by simp only [Int.ofNat_eq_natCast]; omega
  rw [hq1]
  ac_rfl

private theorem sum_fix_sq_eq_two_order (F : FinField) :
    (gl2Elems F).foldl (fun acc g => acc + lusztigFiberCount F WeylElt.id g * lusztigFiberCount F WeylElt.id g) 0 =
    2 * gl2Order F := by
  let ind : P1 F → GL2 F → Int := fun L g =>
    if (p1DecEq F L (gl2ActP1 F g L)).decide then (1 : Int) else 0
  have h1 : ∀ g, lusztigFiberCount F WeylElt.id g * lusztigFiberCount F WeylElt.id g =
      (p1Elems F).foldl (fun acc1 L1 => acc1 + (p1Elems F).foldl (fun acc2 L2 => acc2 + ind L1 g * ind L2 g) 0) 0 := by
    intro g
    have hfix : lusztigFiberCount F WeylElt.id g = (p1Elems F).foldl (fun acc L => acc + ind L g) 0 := by
      rw [lusztigFiberCount_eq_foldl]; rfl
    rw [hfix]
    have hstep : ∀ L1, (p1Elems F).foldl (fun acc2 L2 => acc2 + ind L1 g * ind L2 g) 0 =
        ind L1 g * (p1Elems F).foldl (fun acc2 L2 => acc2 + ind L2 g) 0 :=
      fun L1 => foldl_add_mul_left (p1Elems F) (ind L1 g) (fun L2 => ind L2 g)
    rw [foldl_add_congr (p1Elems F) (fun L1 _ => hstep L1)]
    have hcomm : (p1Elems F).foldl (fun acc1 L1 => acc1 + ind L1 g * (p1Elems F).foldl (fun acc2 L2 => acc2 + ind L2 g) 0) 0 =
        (p1Elems F).foldl (fun acc1 L1 => acc1 + (p1Elems F).foldl (fun acc2 L2 => acc2 + ind L2 g) 0 * ind L1 g) 0 :=
      foldl_add_congr (p1Elems F) (fun L1 _ => Int.mul_comm _ _)
    rw [hcomm, foldl_add_mul_left]
  rw [foldl_add_congr (gl2Elems F) (fun g _ => h1 g), foldl_add_swap]
  have hL1 : ∀ L1, L1 ∈ p1Elems F →
      (gl2Elems F).foldl (fun acc g => acc + (p1Elems F).foldl (fun acc2 L2 => acc2 + ind L1 g * ind L2 g) 0) 0 =
      Int.ofNat (q F) * (Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1) +
      Int.ofNat (q F) * ((Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1)) := by
    intro L1 _
    rw [foldl_add_swap]
    letI : DecidableEq (P1 F) := p1DecEq F
    rw [foldl_add_erase (p1Elems F) (p1Elems_nodup F) L1 (p1Elems_complete F L1)]
    congr 1
    · -- L2 = L1: ind L1 g * ind L1 g = ind L1 g
      have hsq : ∀ g, ind L1 g * ind L1 g = ind L1 g := by
        intro g; simp only [ind]
        cases p1DecEq F L1 (gl2ActP1 F g L1) <;> rfl
      rw [foldl_add_congr (gl2Elems F) (fun g _ => hsq g)]
      obtain ⟨h, hh⟩ := (part1 F).2.2.2.1 P1.inf L1
      rw [← gl2Sum_conj F h]
      have hcongr : ∀ g, g ∈ gl2Elems F → ind L1 (gl2Conj F h g) = ind P1.inf g := by
        intro g _
        simp only [ind]
        have hact : gl2ActP1 F (gl2Conj F h g) L1 = gl2ActP1 F h (gl2ActP1 F g P1.inf) := by
          simp only [gl2Conj]; rw [gl2ActP1_mul, gl2ActP1_mul, ← hh, gl2ActP1_inv_left]
        have hiff : L1 = gl2ActP1 F (gl2Conj F h g) L1 ↔ P1.inf = gl2ActP1 F g P1.inf := by
          rw [hact, ← hh]; constructor
          · intro heq; have := congrArg (gl2ActP1 F (gl2Inv F h)) heq; rw [gl2ActP1_inv_left, gl2ActP1_inv_left] at this; exact this
          · intro heq; exact congrArg (gl2ActP1 F h) heq
        cases p1DecEq F L1 (gl2ActP1 F (gl2Conj F h g) L1) with
        | isTrue ht => cases p1DecEq F P1.inf (gl2ActP1 F g P1.inf) with | isTrue _ => rfl | isFalse hf => exact absurd (hiff.mp ht) hf
        | isFalse hf => cases p1DecEq F P1.inf (gl2ActP1 F g P1.inf) with | isTrue ht => exact absurd (hiff.mpr ht) hf | isFalse _ => rfl
      rw [foldl_add_congr (gl2Elems F) hcongr, stab_inf_count]
    · -- L2 ≠ L1: each of the q choices has stabilizer of size (q-1)^2
      have hL2 : ∀ L2, L2 ∈ (p1Elems F).erase L1 →
          (gl2Elems F).foldl (fun acc g => acc + ind L1 g * ind L2 g) 0 =
          (Int.ofNat (q F) - 1) * (Int.ofNat (q F) - 1) := by
        intro L2 hL2mem
        have hne : L1 ≠ L2 := fun heq => List.Nodup.not_mem_erase (p1Elems_nodup F) (heq ▸ hL2mem)
        obtain ⟨h, hh1, hh2⟩ := gl2_two_trans_from_std F hne
        rw [← gl2Sum_conj F h]
        have hcongr : ∀ g, g ∈ gl2Elems F →
            ind L1 (gl2Conj F h g) * ind L2 (gl2Conj F h g) = ind P1.inf g * ind (P1.pt F.zero) g := by
          intro g _
          have hpair : ∀ (A B : P1 F), gl2ActP1 F h A = B → ind B (gl2Conj F h g) = ind A g := by
            intro A B hAB
            simp only [ind]
            have hact : gl2ActP1 F (gl2Conj F h g) B = gl2ActP1 F h (gl2ActP1 F g A) := by
              simp only [gl2Conj]; rw [gl2ActP1_mul, gl2ActP1_mul, ← hAB, gl2ActP1_inv_left]
            have hiff : B = gl2ActP1 F (gl2Conj F h g) B ↔ A = gl2ActP1 F g A := by
              rw [hact, ← hAB]; constructor
              · intro heq; have := congrArg (gl2ActP1 F (gl2Inv F h)) heq; rw [gl2ActP1_inv_left, gl2ActP1_inv_left] at this; exact this
              · intro heq; exact congrArg (gl2ActP1 F h) heq
            cases p1DecEq F B (gl2ActP1 F (gl2Conj F h g) B) with
            | isTrue ht => cases p1DecEq F A (gl2ActP1 F g A) with | isTrue _ => rfl | isFalse hf => exact absurd (hiff.mp ht) hf
            | isFalse hf => cases p1DecEq F A (gl2ActP1 F g A) with | isTrue ht => exact absurd (hiff.mpr ht) hf | isFalse _ => rfl
          rw [hpair P1.inf L1 hh1, hpair (P1.pt F.zero) L2 hh2]
        rw [foldl_add_congr (gl2Elems F) hcongr, stab_inf_zero_count]
      rw [foldl_add_congr ((p1Elems F).erase L1) hL2, foldl_add_const]
      have hlen : Int.ofNat ((p1Elems F).erase L1).length = Int.ofNat (q F) := by
        rw [List.length_erase_of_mem (p1Elems_complete F L1), p1Elems_length]
        simp only [Int.ofNat_eq_natCast]; omega
      rw [hlen]
  rw [foldl_add_congr (p1Elems F) hL1, foldl_add_const, p1Elems_length, gl2Order_eq]
  have hq1 : Int.ofNat (q F + 1) = Int.ofNat (q F) + 1 := by simp only [Int.ofNat_eq_natCast]; omega
  rw [hq1]
  generalize Int.ofNat (q F) = Q
  have h2 : (Q + 1) * (Q * (Q - 1) * (Q - 1) + Q * ((Q - 1) * (Q - 1))) =
      2 * (Q * (Q - 1) * (Q - 1) * (Q + 1)) := by
    have hadd : Q * (Q - 1) * (Q - 1) + Q * ((Q - 1) * (Q - 1)) = 2 * (Q * (Q - 1) * (Q - 1)) := by
      have : Q * ((Q - 1) * (Q - 1)) = Q * (Q - 1) * (Q - 1) := by ac_rfl
      rw [this]; omega
    rw [hadd]; ac_rfl
  exact h2

private theorem classInner_triv_triv (F : FinField) :
    classInner F (chiTriv F) (chiTriv F) = gl2Order F := by
  simp only [classInner, chiTriv, Int.mul_one, foldl_add_const, gl2Order]

private theorem classInner_triv_st (F : FinField) :
    classInner F (chiTriv F) (chiSt F) = 0 := by
  simp only [classInner, chiTriv, Int.one_mul, chiSt]
  rw [foldl_add_sub, sum_fix_eq_order, foldl_add_const, Int.mul_one]
  simp only [gl2Order]; omega

private theorem classInner_st_st (F : FinField) :
    classInner F (chiSt F) (chiSt F) = gl2Order F := by
  simp only [classInner, chiSt]
  have h1 : ∀ g, (lusztigFiberCount F WeylElt.id g - 1) * (lusztigFiberCount F WeylElt.id g - 1) =
      lusztigFiberCount F WeylElt.id g * lusztigFiberCount F WeylElt.id g -
      (2 * lusztigFiberCount F WeylElt.id g - 1) := by
    intro g; generalize lusztigFiberCount F WeylElt.id g = x
    have h : (x - 1) * (x - 1) = x * x - 2 * x + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
    omega
  rw [foldl_add_congr (gl2Elems F) (fun g _ => h1 g), foldl_add_sub, foldl_add_sub,
    sum_fix_sq_eq_two_order, foldl_add_mul_left, sum_fix_eq_order, foldl_add_const, Int.mul_one]
  change 2 * gl2Order F - (2 * gl2Order F - gl2Order F) = gl2Order F
  omega

private theorem gl2Order_pos (F : FinField) : 0 < gl2Order F := by
  rw [gl2Order_eq]
  have hq : 2 ≤ Int.ofNat (q F) := by have := q_ge_two F; simp only [Int.ofNat_eq_natCast]; omega
  have h1 : 0 < Int.ofNat (q F) := by omega
  have h2 : 0 < Int.ofNat (q F) - 1 := by omega
  have h3 : 0 < Int.ofNat (q F) + 1 := by omega
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos h1 h2) h2) h3

private theorem part5 (F : FinField) :
    classInner F (chiTriv F) (chiTriv F) = gl2Order F ∧
    classInner F (chiTriv F) (chiSt F) = 0 ∧
    classInner F (chiSt F) (chiSt F) = gl2Order F ∧
    classInner F (lusztigFiberCount F WeylElt.s) (chiTriv F) = Int.ofNat (q F) * gl2Order F ∧
    classInner F (lusztigFiberCount F WeylElt.s) (chiSt F) = - gl2Order F ∧
    classInner F (lusztigFiberCount F WeylElt.s) (lusztigFiberCount F WeylElt.s) =
      (Int.ofNat (q F) * Int.ofNat (q F) + 1) * gl2Order F ∧
    (∀ c1 c2 : Int,
      (∀ g : GL2 F, lusztigFiberCount F WeylElt.s g = c1 * chiTriv F g + c2 * chiSt F g) →
      c1 = Int.ofNat (q F) ∧ c2 = -1) := by
  have htt := classInner_triv_triv F
  have hts := classInner_triv_st F
  have hss := classInner_st_st F
  have hys := (part3 F).2.1
  have htt' : (gl2Elems F).foldl (fun acc g => acc + chiTriv F g * chiTriv F g) 0 = gl2Order F := htt
  have hts' : (gl2Elems F).foldl (fun acc g => acc + chiTriv F g * chiSt F g) 0 = 0 := hts
  have hss' : (gl2Elems F).foldl (fun acc g => acc + chiSt F g * chiSt F g) 0 = gl2Order F := hss
  have hys_triv : classInner F (lusztigFiberCount F WeylElt.s) (chiTriv F) = Int.ofNat (q F) * gl2Order F := by
    simp only [classInner]
    rw [foldl_add_congr (gl2Elems F) (fun g _ => by rw [hys g, Int.sub_mul, Int.mul_assoc])]
    rw [foldl_add_sub, foldl_add_mul_left]
    have hst_triv : (gl2Elems F).foldl (fun acc g => acc + chiSt F g * chiTriv F g) 0 = 0 := by
      rw [foldl_add_congr (gl2Elems F) (fun g _ => Int.mul_comm _ _)]; exact hts'
    rw [htt', hst_triv]; omega
  have hys_st : classInner F (lusztigFiberCount F WeylElt.s) (chiSt F) = - gl2Order F := by
    simp only [classInner]
    rw [foldl_add_congr (gl2Elems F) (fun g _ => by rw [hys g, Int.sub_mul, Int.mul_assoc])]
    rw [foldl_add_sub, foldl_add_mul_left, hts', hss', Int.mul_zero]; omega
  have hys_ys : classInner F (lusztigFiberCount F WeylElt.s) (lusztigFiberCount F WeylElt.s) =
      (Int.ofNat (q F) * Int.ofNat (q F) + 1) * gl2Order F := by
    simp only [classInner]
    have hst_triv : (gl2Elems F).foldl (fun acc g => acc + chiSt F g * chiTriv F g) 0 = 0 := by
      rw [foldl_add_congr (gl2Elems F) (fun g _ => Int.mul_comm _ _)]; exact hts'
    have hmul_ys : ∀ g, lusztigFiberCount F WeylElt.s g * lusztigFiberCount F WeylElt.s g =
        (Int.ofNat (q F) * Int.ofNat (q F)) * (chiTriv F g * chiTriv F g) -
        Int.ofNat (q F) * (chiTriv F g * chiSt F g) -
        (Int.ofNat (q F) * (chiSt F g * chiTriv F g) - chiSt F g * chiSt F g) := by
      intro g
      rw [hys g, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have t1 : (Int.ofNat (q F) * chiTriv F g) * (Int.ofNat (q F) * chiTriv F g) =
          (Int.ofNat (q F) * Int.ofNat (q F)) * (chiTriv F g * chiTriv F g) := by ac_rfl
      have t2 : (Int.ofNat (q F) * chiTriv F g) * chiSt F g =
          Int.ofNat (q F) * (chiTriv F g * chiSt F g) := by ac_rfl
      have t3 : chiSt F g * (Int.ofNat (q F) * chiTriv F g) =
          Int.ofNat (q F) * (chiSt F g * chiTriv F g) := by ac_rfl
      rw [t1, t2, t3]
    rw [foldl_add_congr (gl2Elems F) (fun g _ => hmul_ys g)]
    rw [foldl_add_sub, foldl_add_sub, foldl_add_sub, foldl_add_mul_left, foldl_add_mul_left, foldl_add_mul_left]
    rw [htt', hts', hst_triv, hss', Int.mul_zero, Int.add_mul, Int.one_mul]; omega
  refine ⟨htt, hts, hss, hys_triv, hys_st, hys_ys, fun c1 c2 hc => ?_⟩
  have hpos : gl2Order F ≠ 0 := Int.ne_of_gt (gl2Order_pos F)
  have hc1 : c1 * gl2Order F = Int.ofNat (q F) * gl2Order F := by
    rw [← hys_triv]
    simp only [classInner]
    rw [foldl_add_congr (gl2Elems F) (fun g _ => by rw [hc g, Int.add_mul, Int.mul_assoc, Int.mul_assoc])]
    rw [foldl_add_add, foldl_add_mul_left, foldl_add_mul_left, htt']
    have hst_triv : (gl2Elems F).foldl (fun acc g => acc + chiSt F g * chiTriv F g) 0 = 0 := by
      rw [foldl_add_congr (gl2Elems F) (fun g _ => Int.mul_comm _ _)]; exact hts'
    rw [hst_triv, Int.mul_zero, Int.add_zero]
  have hc2 : c2 * gl2Order F = (-1) * gl2Order F := by
    have h1 : c2 * gl2Order F = - gl2Order F := by
      rw [← hys_st]
      simp only [classInner]
      rw [foldl_add_congr (gl2Elems F) (fun g _ => by rw [hc g, Int.add_mul, Int.mul_assoc, Int.mul_assoc])]
      rw [foldl_add_add, foldl_add_mul_left, foldl_add_mul_left, hts', hss', Int.mul_zero, Int.zero_add]
    rw [h1]; omega
  exact ⟨Int.eq_of_mul_eq_mul_right hpos hc1, Int.eq_of_mul_eq_mul_right hpos hc2⟩

private theorem part6 (F : FinField) :
    (∀ g : GL2 F, lusztigFiberCount F WeylElt.s g =
      (Int.ofNat (q F) - 1) * chiTriv F g + dlElliptic F g) ∧
    classInner F (dlSplit F) (dlSplit F) = 2 * gl2Order F ∧
    classInner F (dlElliptic F) (dlElliptic F) = 2 * gl2Order F ∧
    classInner F (dlSplit F) (dlElliptic F) = 0 := by
  have htt : (gl2Elems F).foldl (fun acc g => acc + chiTriv F g * chiTriv F g) 0 = gl2Order F := classInner_triv_triv F
  have hts : (gl2Elems F).foldl (fun acc g => acc + chiTriv F g * chiSt F g) 0 = 0 := classInner_triv_st F
  have hss : (gl2Elems F).foldl (fun acc g => acc + chiSt F g * chiSt F g) 0 = gl2Order F := classInner_st_st F
  have hst_triv : (gl2Elems F).foldl (fun acc g => acc + chiSt F g * chiTriv F g) 0 = 0 := by
    rw [foldl_add_congr (gl2Elems F) (fun g _ => Int.mul_comm _ _)]; exact hts
  refine ⟨fun g => ?_, ?_, ?_, ?_⟩
  · rw [(part3 F).2.1 g]; simp only [dlElliptic, chiTriv]; omega
  · simp only [classInner, dlSplit]
    rw [foldl_add_congr (gl2Elems F) (fun g _ => by rw [Int.add_mul, Int.mul_add, Int.mul_add])]
    rw [foldl_add_add, foldl_add_add, foldl_add_add, htt, hts, hst_triv, hss]; omega
  · simp only [classInner, dlElliptic]
    rw [foldl_add_congr (gl2Elems F) (fun g _ => by rw [Int.sub_mul, Int.mul_sub, Int.mul_sub])]
    rw [foldl_add_sub, foldl_add_sub, foldl_add_sub, htt, hts, hst_triv, hss]; omega
  · simp only [classInner, dlSplit, dlElliptic]
    rw [foldl_add_congr (gl2Elems F) (fun g _ => by rw [Int.add_mul, Int.mul_sub, Int.mul_sub])]
    rw [foldl_add_add, foldl_add_sub, foldl_add_sub, htt, hts, hst_triv, hss]; omega

end OMA.S_mo_346027.Proof

theorem OMA.solution : type_of% @OMA.S_mo_346027.main :=
  fun F =>
    ⟨OMA.S_mo_346027.Proof.part1 F,
     OMA.S_mo_346027.Proof.part2 F,
     OMA.S_mo_346027.Proof.part3 F,
     OMA.S_mo_346027.Proof.part4 F,
     OMA.S_mo_346027.Proof.part5 F,
     OMA.S_mo_346027.Proof.part6 F⟩

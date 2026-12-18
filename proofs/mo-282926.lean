import OMAStatements.S_mo_282926
import Mathlib.Tactic

namespace OMA.S_mo_282926

/-! ### Part 1: Quasiconvex subgroups in abstract Cayley graphs -/

private lemma grp_inv_one {G : Type} (M : GroupData G) : M.inv M.one = M.one := by
  have h := M.mul_inv_cancel M.one
  rwa [M.one_mul] at h

private lemma grp_inv_inv {G : Type} (M : GroupData G) (a : G) : M.inv (M.inv a) = a := by
  have h1 : M.mul (M.inv (M.inv a)) (M.mul (M.inv a) a) = M.inv (M.inv a) := by
    rw [M.inv_mul_cancel, M.mul_one]
  rw [← M.mul_assoc, M.inv_mul_cancel, M.one_mul] at h1
  exact h1.symm

private lemma grp_inv_mul {G : Type} (M : GroupData G) (a b : G) :
    M.inv (M.mul a b) = M.mul (M.inv b) (M.inv a) := by
  have h1 : M.mul (M.inv (M.mul a b)) (M.mul (M.mul a b) (M.mul (M.inv b) (M.inv a))) =
      M.inv (M.mul a b) := by
    have h2 : M.mul (M.mul a b) (M.mul (M.inv b) (M.inv a)) = M.one := by
      rw [M.mul_assoc, ← M.mul_assoc b, M.mul_inv_cancel, M.one_mul, M.mul_inv_cancel]
    rw [h2, M.mul_one]
  rw [← M.mul_assoc, M.inv_mul_cancel, M.one_mul] at h1
  exact h1.symm

private lemma grp_mul_inv_left_cancel {G : Type} (M : GroupData G) (g u v : G) :
    M.mul (M.inv (M.mul g u)) (M.mul g v) = M.mul (M.inv u) v := by
  rw [grp_inv_mul, M.mul_assoc, ← M.mul_assoc (M.inv g) g v, M.inv_mul_cancel, M.one_mul]

private lemma isPath_map_mul {G : Type} (M : GroupData G) (S : G → Prop) (g : G) :
    ∀ p, IsPath G M S p → IsPath G M S (p.map (M.mul g))
  | [], h => h
  | [_], _ => trivial
  | u :: v :: rest, ⟨hstep, hrest⟩ => by
    refine ⟨?_, isPath_map_mul M S g (v :: rest) hrest⟩
    rwa [grp_mul_inv_left_cancel]

private lemma pathBetween_map_mul {G : Type} (M : GroupData G) (S : G → Prop) (g x y : G)
    {p : List G} (hp : PathBetween G M S x y p) :
    PathBetween G M S (M.mul g x) (M.mul g y) (p.map (M.mul g)) := by
  refine ⟨isPath_map_mul M S g p hp.1, ?_, ?_⟩
  · rw [List.head?_map, hp.2.1]; rfl
  · rw [List.getLast?_map, hp.2.2]; rfl

private lemma distLe_map_mul {G : Type} (M : GroupData G) (S : G → Prop) (g x y : G) (n : Nat)
    (h : DistLe G M S x y n) : DistLe G M S (M.mul g x) (M.mul g y) n := by
  rcases h with ⟨p, hp, hlen⟩
  refine ⟨p.map (M.mul g), pathBetween_map_mul M S g x y hp, ?_⟩
  simpa using hlen

private lemma distLe_mono {G : Type} (M : GroupData G) (S : G → Prop) {x y : G} {m n : Nat}
    (h : DistLe G M S x y m) (hmn : m ≤ n) : DistLe G M S x y n := by
  rcases h with ⟨p, hp, hlen⟩
  exact ⟨p, hp, le_trans hlen hmn⟩

private lemma distLe_refl {G : Type} (M : GroupData G) (S : G → Prop) (x : G) (n : Nat) :
    DistLe G M S x x n :=
  ⟨[x], ⟨trivial, rfl, rfl⟩, by simp⟩

private lemma isPath_append {G : Type} (M : GroupData G) (S : G → Prop) :
    ∀ p q, IsPath G M S p → IsPath G M S q →
      (∃ y, p.getLast? = some y ∧ q.head? = some y) →
      IsPath G M S (p ++ q.tail)
  | [], _, hp, _, _ => False.elim hp
  | [x], [], _, hq, _ => False.elim hq
  | [x], y :: rest, _, hq, ⟨z, hz1, hz2⟩ => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hz1
    simp only [List.head?_cons, Option.some.injEq] at hz2
    subst hz1; subst hz2
    exact hq
  | u :: v :: rest, q, ⟨hstep, hrest⟩, hq, ⟨z, hz1, hz2⟩ => by
    have hlast : (v :: rest).getLast? = some z := by simpa using hz1
    have hrec := isPath_append M S (v :: rest) q hrest hq ⟨z, hlast, hz2⟩
    exact ⟨hstep, hrec⟩

private lemma pathBetween_append {G : Type} (M : GroupData G) (S : G → Prop)
    {x y z : G} {p q : List G}
    (hp : PathBetween G M S x y p) (hq : PathBetween G M S y z q) :
    PathBetween G M S x z (p ++ q.tail) := by
  refine ⟨isPath_append M S p q hp.1 hq.1 ⟨y, hp.2.2, hq.2.1⟩, ?_, ?_⟩
  · cases p with
    | nil => exact False.elim hp.1
    | cons a as => simpa using hp.2.1
  · cases q with
    | nil => exact False.elim hq.1
    | cons b bs =>
      cases bs with
      | nil =>
        have hby : b = y := Option.some.inj hq.2.1
        have hbz : b = z := by simpa using hq.2.2
        subst hby; subst hbz
        simpa using hp.2.2
      | cons c cs =>
        have hne : (c :: cs) ≠ [] := List.cons_ne_nil c cs
        rw [List.tail_cons, List.getLast?_append_of_ne_nil p hne]
        simpa using hq.2.2

private lemma distLe_trans {G : Type} (M : GroupData G) (S : G → Prop)
    {x y z : G} {m n : Nat}
    (h1 : DistLe G M S x y m) (h2 : DistLe G M S y z n) :
    DistLe G M S x z (m + n) := by
  rcases h1 with ⟨p, hp, hlen1⟩
  rcases h2 with ⟨q, hq, hlen2⟩
  refine ⟨p ++ q.tail, pathBetween_append M S hp hq, ?_⟩
  have hp_pos : 1 ≤ p.length := by cases p with | nil => exact False.elim hp.1 | cons _ _ => simp
  have hq_pos : 1 ≤ q.length := by cases q with | nil => exact False.elim hq.1 | cons _ _ => simp
  simp only [List.length_append, List.length_tail]
  omega

private lemma isPath_reverse {G : Type} (M : GroupData G) (S : G → Prop)
    (hSym : ∀ s, S s → S (M.inv s)) :
    ∀ p, IsPath G M S p → IsPath G M S p.reverse
  | [], h => False.elim h
  | [_], _ => trivial
  | u :: v :: rest, ⟨hstep, hrest⟩ => by
    have hrev := isPath_reverse M S hSym (v :: rest) hrest
    have hinv : S (M.mul (M.inv v) u) := by
      have := hSym _ hstep
      rwa [grp_inv_mul, grp_inv_inv] at this
    have h2 : IsPath G M S [v, u] := ⟨hinv, trivial⟩
    have hlast : (v :: rest).reverse.getLast? = some v := by
      rw [List.getLast?_reverse]; rfl
    have happ := isPath_append M S (v :: rest).reverse [v, u] hrev h2 ⟨v, hlast, rfl⟩
    simpa [List.reverse_cons] using happ

private lemma distLe_symm {G : Type} (M : GroupData G) (S : G → Prop)
    (hSym : ∀ s, S s → S (M.inv s)) {x y : G} {n : Nat}
    (h : DistLe G M S x y n) : DistLe G M S y x n := by
  rcases h with ⟨p, hp, hlen⟩
  refine ⟨p.reverse, ⟨isPath_reverse M S hSym p hp.1, ?_, ?_⟩, ?_⟩
  · rw [List.head?_reverse]; exact hp.2.2
  · rw [List.getLast?_reverse]; exact hp.2.1
  · simpa using hlen

private lemma isGeodesic_map_mul {G : Type} (M : GroupData G) (S : G → Prop) (g x y : G)
    {p : List G} (hp : IsGeodesic G M S x y p) :
    IsGeodesic G M S (M.mul g x) (M.mul g y) (p.map (M.mul g)) := by
  refine ⟨pathBetween_map_mul M S g x y hp.1, fun q hq => ?_⟩
  have hq' := pathBetween_map_mul M S (M.inv g) (M.mul g x) (M.mul g y) hq
  rw [← M.mul_assoc, M.inv_mul_cancel, M.one_mul,
    ← M.mul_assoc, M.inv_mul_cancel, M.one_mul] at hq'
  have hle := hp.2 (q.map (M.mul (M.inv g))) hq'
  simpa using hle

private lemma part1_a {G : Type} (M : GroupData G) (S H : G → Prop) (k : Nat)
    (hSym : ∀ s, S s → S (M.inv s)) (hH : IsSubgroup G M H)
    (hQC : IsQuasiconvex G M S H k) :
    let T : G → Prop := fun h => H h ∧ DistLe G M S M.one h (2 * k + 1)
    ∀ h p, H h → IsGeodesic G M S M.one h p → DistLe G M T M.one h (p.length - 1) := by
  intro T h p hHh hgeo
  have hnear : ∀ v ∈ p, ∃ w, H w ∧ DistLe G M S v w k :=
    hQC M.one h p hH.1 hHh hgeo
  have hbuild : ∀ (q : List G) (x : G), H x →
      IsPath G M S q → q.getLast? = some h →
      (∀ v ∈ q, ∃ w, H w ∧ DistLe G M S v w k) →
      (∀ u, q.head? = some u → DistLe G M S u x k) →
      2 ≤ q.length →
      DistLe G M T x h (q.length - 1) := by
    intro q
    induction q with
    | nil => intro x _ _ _ _ _ hlen; simp at hlen
    | cons u rest ih =>
      intro x hx hq hlast hqnear hux hlen
      cases rest with
      | nil => simp at hlen
      | cons v rest' =>
        rcases hq with ⟨huv, hrest⟩
        have hstep1 : DistLe G M S u v 1 := ⟨[u, v], ⟨⟨huv, trivial⟩, rfl, rfl⟩, by simp⟩
        have hxu : DistLe G M S x u k := distLe_symm M S hSym (hux u rfl)
        cases rest' with
        | nil =>
          have hvh : v = h := by simpa using hlast
          subst v
          have hxh : DistLe G M S x h (2 * k + 1) :=
            distLe_mono M S (distLe_trans M S hxu hstep1) (by omega)
          have hT : T (M.mul (M.inv x) h) := by
            refine ⟨hH.2.1 (M.inv x) h (hH.2.2 x hx) hHh, ?_⟩
            have := distLe_map_mul M S (M.inv x) x h (2 * k + 1) hxh
            rwa [M.inv_mul_cancel] at this
          exact ⟨[x, h], ⟨⟨hT, trivial⟩, rfl, rfl⟩, by simp⟩
        | cons w rest'' =>
          have hv_mem : v ∈ u :: v :: w :: rest'' := by simp
          rcases hqnear v hv_mem with ⟨y, hHy, hvy⟩
          have hxy : DistLe G M S x y (2 * k + 1) := by
            have := distLe_trans M S (distLe_trans M S hxu hstep1) hvy
            exact distLe_mono M S this (by omega)
          have hT : T (M.mul (M.inv x) y) := by
            refine ⟨hH.2.1 (M.inv x) y (hH.2.2 x hx) hHy, ?_⟩
            have := distLe_map_mul M S (M.inv x) x y (2 * k + 1) hxy
            rwa [M.inv_mul_cancel] at this
          have hstepT : DistLe G M T x y 1 := ⟨[x, y], ⟨⟨hT, trivial⟩, rfl, rfl⟩, by simp⟩
          have hrest_last : (v :: w :: rest'').getLast? = some h := by simpa using hlast
          have hrest_near : ∀ z ∈ v :: w :: rest'', ∃ a, H a ∧ DistLe G M S z a k :=
            fun z hz => hqnear z (List.mem_cons_of_mem u hz)
          have hih := ih y hHy hrest hrest_last hrest_near
            (fun u' hu' => by
              simp only [List.head?_cons, Option.some.injEq] at hu'
              subst hu'; exact hvy)
            (by simp)
          have hcomb := distLe_trans M T hstepT hih
          exact distLe_mono M T hcomb (by simp; omega)
  cases p with
  | nil => exact False.elim hgeo.1.1
  | cons u rest =>
    cases rest with
    | nil =>
      have hu1 : u = M.one := by simpa using hgeo.1.2.1
      have huh : u = h := by simpa using hgeo.1.2.2
      subst hu1; subst huh
      exact distLe_refl M T M.one 0
    | cons v rest' =>
      exact hbuild (u :: v :: rest') M.one hH.1 hgeo.1.1 hgeo.1.2.2 hnear
        (fun u' hu' => by
          have hu1 : u' = M.one := by
            rw [hgeo.1.2.1] at hu'; exact Option.some.inj hu'.symm
          subst hu1; exact distLe_refl M S M.one k)
        (by simp)

private lemma part1_b {G : Type} (M : GroupData G) (S H : G → Prop) (k : Nat) :
    let T : G → Prop := fun h => H h ∧ DistLe G M S M.one h (2 * k + 1)
    ∀ h m, DistLe G M T M.one h m → DistLe G M S M.one h ((2 * k + 1) * m) := by
  intro T h m ⟨q, hq, hlen⟩
  have hwalk : ∀ p x y, PathBetween G M T x y p →
      DistLe G M S x y ((2 * k + 1) * (p.length - 1)) := by
    intro p
    induction p with
    | nil => intro x y hp; exact False.elim hp.1
    | cons u rest ih =>
      intro x y hp
      have hux : u = x := by simpa using hp.2.1
      subst hux
      cases rest with
      | nil =>
        have huy : u = y := by simpa using hp.2.2
        subst huy
        exact distLe_refl M S u 0
      | cons v rest' =>
        rcases hp.1 with ⟨huvT, hrest⟩
        have huvS : DistLe G M S u v (2 * k + 1) := by
          have := distLe_map_mul M S u M.one (M.mul (M.inv u) v) (2 * k + 1) huvT.2
          rwa [M.mul_one, ← M.mul_assoc, M.mul_inv_cancel, M.one_mul] at this
        have hih := ih v y ⟨hrest, rfl, by simpa using hp.2.2⟩
        have hcomb := distLe_trans M S huvS hih
        exact distLe_mono M S hcomb (by simp; ring_nf; omega)
  exact distLe_mono M S (hwalk q M.one h hq) (Nat.mul_le_mul_left (2 * k + 1) hlen)

private lemma part1_c {G : Type} (M : GroupData G) (S H : G → Prop) (k : Nat)
    (hQC : IsQuasiconvex G M S H k) (g : G) :
    IsQuasiconvex G M S (fun x => H (M.mul (M.inv g) x)) k := by
  intro x y p hx hy hgeo v hv
  have hgeo' := isGeodesic_map_mul M S (M.inv g) x y hgeo
  have hv' : M.mul (M.inv g) v ∈ p.map (M.mul (M.inv g)) := List.mem_map_of_mem hv
  rcases hQC (M.mul (M.inv g) x) (M.mul (M.inv g) y) (p.map (M.mul (M.inv g))) hx hy hgeo'
    (M.mul (M.inv g) v) hv' with ⟨h, hHh, hdist⟩
  refine ⟨M.mul g h, ?_, ?_⟩
  · dsimp only
    rwa [← M.mul_assoc, M.inv_mul_cancel, M.one_mul]
  · have := distLe_map_mul M S g (M.mul (M.inv g) v) h k hdist
    rwa [← M.mul_assoc, M.mul_inv_cancel, M.one_mul] at this

/-! ### Part 2: Free group `F2 = <a, b>` and subgroup `<a>` -/

private lemma invLetter_invLetter (x : Letter) : invLetter (invLetter x) = x := by
  cases x <;> rfl

private lemma invLetter_ne_self (x : Letter) : invLetter x ≠ x := by
  cases x <;> decide

private lemma isReduced_tail {x : Letter} {w : List Letter}
    (h : isReduced (x :: w) = true) : isReduced w = true := by
  cases w with
  | nil => rfl
  | cons y rest =>
    simp only [isReduced, Bool.and_eq_true] at h
    exact h.2

private lemma isReduced_consRed (x : Letter) :
    ∀ w, isReduced w = true → isReduced (consRed x w) = true
  | [], _ => rfl
  | y :: rest, hw => by
    simp only [consRed]
    split
    · exact isReduced_tail hw
    · rename_i hne
      simp only [isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨by simpa using hne, hw⟩

private lemma isReduced_mulWord :
    ∀ u v, isReduced v = true → isReduced (mulWord u v) = true
  | [], _, hv => hv
  | x :: u, v, hv => isReduced_consRed x (mulWord u v) (isReduced_mulWord u v hv)

private lemma isReduced_invWord : ∀ u, isReduced (invWord u) = true
  | [] => rfl
  | x :: u => isReduced_mulWord (invWord u) [invLetter x] rfl

private lemma consRed_invLetter_consRed (x : Letter) :
    ∀ w, isReduced w = true → consRed (invLetter x) (consRed x w) = w
  | [], _ => by cases x <;> rfl
  | y :: rest, hw => by
    simp only [consRed]
    by_cases hxy : x = invLetter y
    · subst hxy
      simp only [beq_self_eq_true, ↓reduceIte, invLetter_invLetter]
      cases rest with
      | nil => rfl
      | cons z rest' =>
        simp only [isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
        simp only [consRed, beq_iff_eq, hw.1, ↓reduceIte]
    · have hne : (x == invLetter y) = false := beq_false_of_ne hxy
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte, consRed, invLetter_invLetter, beq_self_eq_true]

private lemma mulWord_consRed (x : Letter) :
    ∀ v w, isReduced v = true → isReduced w = true →
      mulWord (consRed x v) w = consRed x (mulWord v w)
  | [], w, _, _ => rfl
  | y :: rest, w, hv, hw => by
    simp only [consRed]
    by_cases hxy : x = invLetter y
    · subst hxy
      simp only [beq_self_eq_true, ↓reduceIte, mulWord]
      exact (consRed_invLetter_consRed y (mulWord rest w) (isReduced_mulWord rest w hw)).symm
    · have hne : (x == invLetter y) = false := beq_false_of_ne hxy
      rw [hne]
      rfl

private lemma mulWord_assoc :
    ∀ u v w, isReduced v = true → isReduced w = true →
      mulWord (mulWord u v) w = mulWord u (mulWord v w)
  | [], _, _, _, _ => rfl
  | x :: u, v, w, hv, hw => by
    simp only [mulWord]
    rw [mulWord_consRed x (mulWord u v) w (isReduced_mulWord u v hv) hw,
      mulWord_assoc u v w hv hw]

private lemma mulWord_nil_right : ∀ u, isReduced u = true → mulWord u [] = u
  | [], _ => rfl
  | [x], _ => rfl
  | x :: y :: rest, hu => by
    have htail := isReduced_tail hu
    have hrec := mulWord_nil_right (y :: rest) htail
    change consRed x (mulWord (y :: rest) []) = x :: y :: rest
    rw [hrec]
    simp only [isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq] at hu
    simp [consRed, hu.1]

private lemma mulWord_invWord_left : ∀ u, isReduced u = true → mulWord (invWord u) u = []
  | [], _ => rfl
  | x :: u, hu => by
    have htail := isReduced_tail hu
    simp only [invWord]
    rw [mulWord_assoc (invWord u) [invLetter x] (x :: u) rfl hu]
    have hcancel : mulWord [invLetter x] (x :: u) = u := by
      simp only [mulWord, consRed, invLetter_invLetter, beq_self_eq_true, ↓reduceIte]
    rw [hcancel, mulWord_invWord_left u htail]

private lemma mulWord_invWord_right : ∀ u, isReduced u = true → mulWord u (invWord u) = []
  | [], _ => rfl
  | x :: u, hu => by
    have htail := isReduced_tail hu
    simp only [invWord, mulWord]
    rw [← mulWord_assoc u (invWord u) [invLetter x] (isReduced_invWord u) rfl,
      mulWord_invWord_right u htail]
    simp [mulWord, consRed, invLetter_invLetter]

private def f2Group : GroupData F2 := {
  one := ⟨[], rfl⟩
  mul := fun u v => ⟨mulWord u.val v.val, isReduced_mulWord u.val v.val v.property⟩
  inv := fun u => ⟨invWord u.val, isReduced_invWord u.val⟩
  mul_assoc := fun a b c => Subtype.ext (mulWord_assoc a.val b.val c.val b.property c.property)
  one_mul := fun _ => Subtype.ext rfl
  mul_one := fun a => Subtype.ext (mulWord_nil_right a.val a.property)
  inv_mul_cancel := fun a => Subtype.ext (mulWord_invWord_left a.val a.property)
  mul_inv_cancel := fun a => Subtype.ext (mulWord_invWord_right a.val a.property)
}

/-! ### Word metric and `lcp` (longest common initial segment) on `F2` -/

private lemma consRed_length_le (x : Letter) (w : List Letter) :
    (consRed x w).length ≤ w.length + 1 := by
  cases w with
  | nil => simp [consRed]
  | cons y rest =>
    simp only [consRed]
    split <;> simp <;> omega

private lemma mulWord_length_le : ∀ u v, (mulWord u v).length ≤ u.length + v.length
  | [], v => by simp [mulWord]
  | x :: u, v => by
    simp only [mulWord, List.length_cons]
    have h1 := consRed_length_le x (mulWord u v)
    have h2 := mulWord_length_le u v
    omega

private lemma f2Dist_iff_distLe (u v : F2) (n : Nat) :
    DistLe F2 f2Group f2Gen u v n ↔ f2Dist u v ≤ n := by
  constructor
  · rintro ⟨p, hp, hlen⟩
    have hwalk : ∀ q x y, PathBetween F2 f2Group f2Gen x y q → f2Dist x y ≤ q.length - 1 := by
      intro q
      induction q with
      | nil => intro x y hq; exact False.elim hq.1
      | cons a rest ih =>
        intro x y hq
        have hax : a = x := by simpa using hq.2.1
        subst hax
        cases rest with
        | nil =>
          have hay : a = y := by simpa using hq.2.2
          subst hay
          simp only [f2Dist, mulWord_invWord_left a.val a.property, List.length_nil]
          omega
        | cons b rest' =>
          rcases hq.1 with ⟨hab, hrest⟩
          have h1 : f2Dist a b = 1 := by
            change (f2Group.mul (f2Group.inv a) b).val.length = 1
            rcases hab with h | h | h | h <;> rw [h] <;> rfl
          have h2 := ih b y ⟨hrest, rfl, by simpa using hq.2.2⟩
          have htri : f2Dist a y ≤ f2Dist a b + f2Dist b y := by
            have hprod : f2Group.mul (f2Group.inv a) y =
                f2Group.mul (f2Group.mul (f2Group.inv a) b) (f2Group.mul (f2Group.inv b) y) := by
              rw [f2Group.mul_assoc, ← f2Group.mul_assoc b, f2Group.mul_inv_cancel, f2Group.one_mul]
            have hval := congr_arg Subtype.val hprod
            simp only [f2Dist]
            change (f2Group.mul (f2Group.inv a) y).val.length ≤ _
            rw [hval]
            exact mulWord_length_le _ _
          simp only [List.length_cons] at h2 ⊢
          omega
    exact le_trans (hwalk p u v hp) hlen
  · intro hle
    have hfrom_one : ∀ w : F2, DistLe F2 f2Group f2Gen f2Group.one w w.val.length := by
      intro ⟨w, hw⟩
      induction w with
      | nil => exact distLe_refl f2Group f2Gen f2Group.one 0
      | cons x rest ih =>
        have hrest : isReduced rest = true := isReduced_tail hw
        have h1 := ih hrest
        let gx : F2 := ⟨[x], rfl⟩
        have hgx_gen : f2Gen gx := by
          cases x <;> simp [f2Gen, gx]
        have hstep : DistLe F2 f2Group f2Gen f2Group.one gx 1 := by
          refine ⟨[f2Group.one, gx], ⟨⟨?_, trivial⟩, rfl, rfl⟩, by simp⟩
          have : f2Group.mul (f2Group.inv f2Group.one) gx = gx := by
            rw [grp_inv_one, f2Group.one_mul]
          rwa [this]
        have htrans := distLe_map_mul f2Group f2Gen gx f2Group.one ⟨rest, hrest⟩ rest.length h1
        rw [f2Group.mul_one] at htrans
        have hmul_eq : f2Group.mul gx ⟨rest, hrest⟩ = ⟨x :: rest, hw⟩ := by
          apply Subtype.ext
          change consRed x rest = x :: rest
          cases rest with
          | nil => rfl
          | cons y rest' =>
            simp only [isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
            simp [consRed, hw.1]
        rw [hmul_eq] at htrans
        have hcomb := distLe_trans f2Group f2Gen hstep htrans
        exact distLe_mono f2Group f2Gen hcomb (by simp; omega)
    have hd := hfrom_one (f2Group.mul (f2Group.inv u) v)
    have htr := distLe_map_mul f2Group f2Gen u f2Group.one (f2Group.mul (f2Group.inv u) v)
      (f2Dist u v) hd
    rw [f2Group.mul_one, ← f2Group.mul_assoc, f2Group.mul_inv_cancel, f2Group.one_mul] at htr
    exact distLe_mono f2Group f2Gen htr hle

private def lcp : List Letter → List Letter → Nat
  | x :: u, y :: v => if x = y then lcp u v + 1 else 0
  | _, _ => 0

private lemma lcp_le_left : ∀ u v, lcp u v ≤ u.length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | x :: u, y :: v => by
    simp only [lcp, List.length_cons]
    split
    · have := lcp_le_left u v; omega
    · omega

private lemma lcp_le_right : ∀ u v, lcp u v ≤ v.length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | x :: u, y :: v => by
    simp only [lcp, List.length_cons]
    split
    · have := lcp_le_right u v; omega
    · omega

private lemma lcp_comm : ∀ u v, lcp u v = lcp v u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: u, y :: v => by
    simp only [lcp]
    by_cases h : x = y
    · subst h; simp [lcp_comm u v]
    · have h' : y ≠ x := fun hyx => h hyx.symm
      simp [h, h']

private lemma lcp_ultra : ∀ u v w, min (lcp u v) (lcp v w) ≤ lcp u w
  | [], _, _ => by simp [lcp]
  | _ :: _, [], _ => by simp [lcp]
  | _ :: _, _ :: _, [] => by simp [lcp]
  | x :: u, y :: v, z :: w => by
    simp only [lcp]
    by_cases hxy : x = y
    · subst hxy
      by_cases hyz : x = z
      · subst hyz
        simp only [↓reduceIte]
        have := lcp_ultra u v w
        omega
      · simp [hyz]
    · simp [hxy]

private lemma invWord_length : ∀ u, isReduced u = true → (invWord u).length = u.length := by
  intro u hu
  have h1 : ∀ w, isReduced w = true →
      (w = [] ∨ ∃ a rest, w = a :: rest) → True := fun _ _ _ => trivial
  -- Prove by induction on u, showing invWord u = (u.map invLetter).reverse
  have hrev : ∀ w, isReduced w = true → invWord w = (w.map invLetter).reverse := by
    intro w
    induction w with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro hw
      have htail := isReduced_tail hw
      simp only [invWord, ih htail, List.map_cons, List.reverse_cons]
      -- mulWord ((rest.map invLetter).reverse) [invLetter x] = (rest.map invLetter).reverse ++ [invLetter x]
      have happ : ∀ (l : List Letter) (c : Letter),
          isReduced (l ++ [c]) = true → mulWord l [c] = l ++ [c] := by
        intro l c
        induction l with
        | nil => intro _; rfl
        | cons a as ihl =>
          intro hred
          simp only [List.cons_append] at hred ⊢
          have htail' := isReduced_tail hred
          simp only [mulWord, ihl htail', consRed]
          cases as with
          | nil =>
            simp only [List.nil_append, isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq] at hred
            simp [hred.1]
          | cons b bs =>
            simp only [List.cons_append, isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq] at hred
            simp [hred.1]
      apply happ
      -- isReduced ((rest.map invLetter).reverse ++ [invLetter x]) = true
      have hred_rev : ∀ l, isReduced l = true → isReduced (l.map invLetter).reverse = true := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a as ihl =>
          intro hl
          have hred_app : ∀ (p : List Letter) (c : Letter),
              isReduced p = true →
              (∀ b, p.getLast? = some b → b ≠ invLetter c) →
              isReduced (p ++ [c]) = true := by
            intro p c
            induction p with
            | nil => intro _ _; rfl
            | cons d ds ihp =>
              intro hp hlast
              cases ds with
              | nil =>
                simp only [List.getLast?_singleton, Option.some.injEq] at hlast
                simp only [List.cons_append, List.nil_append, isReduced,
                  bne_iff_ne, ne_eq, Bool.and_true]
                exact hlast d rfl
              | cons e es =>
                simp only [List.cons_append, isReduced, Bool.and_eq_true] at hp ⊢
                refine ⟨hp.1, ihp hp.2 (fun c2 hc2 => hlast c2 (by simpa using hc2))⟩
          simp only [List.map_cons, List.reverse_cons]
          apply hred_app _ _ (ihl (isReduced_tail hl))
          intro c2 hc2
          cases as with
          | nil => simp at hc2
          | cons d ds =>
            simp only [List.map_cons, List.reverse_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_singleton, Option.some.injEq] at hc2
            subst hc2
            simp only [isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq] at hl
            rw [invLetter_invLetter]
            intro hda
            exact hl.1 hda.symm
      have := hred_rev (x :: rest) hw
      simpa [List.map_cons, List.reverse_cons] using this
  rw [hrev u hu]
  simp

private lemma mulWord_append_of_reduced :
    ∀ u v, isReduced (u ++ v) = true → mulWord u v = u ++ v
  | [], _, _ => rfl
  | x :: u, v, huv => by
    simp only [List.cons_append] at huv ⊢
    have htail := isReduced_tail huv
    simp only [mulWord, mulWord_append_of_reduced u v htail, consRed]
    cases h : u ++ v with
    | nil => rfl
    | cons y rest =>
      rw [h] at huv
      simp only [isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq] at huv
      simp [huv.1]

private lemma isReduced_append {u v : List Letter}
    (hu : isReduced u = true) (hv : isReduced v = true)
    (hjoin : ∀ c1 c2, u.getLast? = some c1 → v.head? = some c2 → c1 ≠ invLetter c2) :
    isReduced (u ++ v) = true := by
  induction u with
  | nil => simpa using hv
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases v with
      | nil => rfl
      | cons y ys =>
        simp only [List.cons_append, List.nil_append, isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq]
        exact ⟨hjoin x y rfl rfl, hv⟩
    | cons y ys =>
      simp only [List.cons_append, isReduced, Bool.and_eq_true] at hu ⊢
      exact ⟨hu.1, ih hu.2 (fun c1 c2 ha hb => hjoin c1 c2 (by simpa using ha) hb)⟩

private lemma invWord_getLast?_eq {x : Letter} {u : List Letter}
    (h : isReduced (x :: u) = true) : (invWord (x :: u)).getLast? = some (invLetter x) := by
  have h2 : ∀ w, isReduced w = true → invWord w = (w.map invLetter).reverse := by
    intro w
    induction w with
    | nil => intro _; rfl
    | cons c1 cs ih =>
      intro hw
      have htail := isReduced_tail hw
      simp only [invWord, ih htail, List.map_cons, List.reverse_cons]
      apply mulWord_append_of_reduced
      have hred_rev : isReduced (cs.map invLetter).reverse = true := by
        rw [← ih htail]; exact isReduced_invWord cs
      apply isReduced_append hred_rev rfl
      intro c d hc hd
      simp only [List.head?_cons, Option.some.injEq] at hd
      subst hd
      cases cs with
      | nil => simp at hc
      | cons c2 cs' =>
        simp only [List.map_cons, List.reverse_cons,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton, Option.some.injEq] at hc
        subst hc
        simp only [isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
        rw [invLetter_invLetter]
        intro hba
        exact hw.1 hba.symm
  rw [h2 (x :: u) h]
  simp [List.map_cons, List.reverse_cons]

private lemma mulWord_invWord_length :
    ∀ u v, isReduced u = true → isReduced v = true →
      (mulWord (invWord u) v).length = u.length + v.length - 2 * lcp u v
  | [], v, _, _ => by simp [invWord, mulWord, lcp]
  | x :: u, [], hu, _ => by
    simp only [lcp, List.length_nil, Nat.mul_zero, Nat.sub_zero, Nat.add_zero]
    rw [mulWord_nil_right (invWord (x :: u)) (isReduced_invWord _), invWord_length (x :: u) hu]
  | x :: u, y :: v, hu, hv => by
    by_cases hxy : x = y
    · subst hxy
      have htail_u := isReduced_tail hu
      have htail_v := isReduced_tail hv
      have hstep : mulWord (invWord (x :: u)) (x :: v) = mulWord (invWord u) v := by
        simp only [invWord]
        rw [mulWord_assoc (invWord u) [invLetter x] (x :: v) rfl hv]
        simp [mulWord, consRed]
      rw [hstep, mulWord_invWord_length u v htail_u htail_v]
      simp only [lcp, ↓reduceIte, List.length_cons]
      have h1 := lcp_le_left u v
      have h2 := lcp_le_right u v
      omega
    · have hred : isReduced (invWord (x :: u) ++ (y :: v)) = true := by
        apply isReduced_append (isReduced_invWord (x :: u)) hv
        intro c1 c2 ha hb
        rw [invWord_getLast?_eq hu, Option.some.injEq] at ha
        simp only [List.head?_cons, Option.some.injEq] at hb
        subst ha; subst hb
        intro hinv
        apply hxy
        have := congr_arg invLetter hinv
        rwa [invLetter_invLetter, invLetter_invLetter] at this
      rw [mulWord_append_of_reduced (invWord (x :: u)) (y :: v) hred,
        List.length_append, invWord_length (x :: u) hu]
      simp [lcp, hxy]

private lemma f2_four_point (x y z w : F2) :
    f2Dist x y + f2Dist z w ≤ max (f2Dist x z + f2Dist y w) (f2Dist x w + f2Dist y z) := by
  simp only [f2Dist, mulWord_invWord_length x.val y.val x.property y.property,
    mulWord_invWord_length z.val w.val z.property w.property,
    mulWord_invWord_length x.val z.val x.property z.property,
    mulWord_invWord_length y.val w.val y.property w.property,
    mulWord_invWord_length x.val w.val x.property w.property,
    mulWord_invWord_length y.val z.val y.property z.property]
  have h1 := lcp_ultra x.val z.val y.val
  have h2 := lcp_ultra x.val w.val y.val
  have h3 := lcp_ultra z.val x.val w.val
  have h4 := lcp_ultra z.val y.val w.val
  rw [lcp_comm z.val y.val] at h1
  rw [lcp_comm w.val y.val] at h2
  rw [lcp_comm z.val x.val] at h3
  rw [lcp_comm z.val y.val] at h4
  have hl_xy := lcp_le_left x.val y.val
  have hr_xy := lcp_le_right x.val y.val
  have hl_zw := lcp_le_left z.val w.val
  have hr_zw := lcp_le_right z.val w.val
  have hl_xz := lcp_le_left x.val z.val
  have hr_xz := lcp_le_right x.val z.val
  have hl_yw := lcp_le_left y.val w.val
  have hr_yw := lcp_le_right y.val w.val
  have hl_xw := lcp_le_left x.val w.val
  have hr_xw := lcp_le_right x.val w.val
  have hl_yz := lcp_le_left y.val z.val
  have hr_yz := lcp_le_right y.val z.val
  omega

/-! ### Subgroup `<a>`: subgroup, 0-quasiconvex, abelian, codim-1 -/

private lemma aSubgroup_consRed {x : Letter} {w : List Letter}
    (hx : x = .a ∨ x = .aInv) (hw : ∀ c ∈ w, c = .a ∨ c = .aInv) :
    ∀ c ∈ consRed x w, c = .a ∨ c = .aInv := by
  cases w with
  | nil => intro c hc; simp only [consRed, List.mem_singleton] at hc; rwa [hc]
  | cons y rest =>
    simp only [consRed]
    split
    · intro c hc; exact hw c (List.mem_cons_of_mem y hc)
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hrest
      · exact hx
      · exact hw c hrest

private lemma aSubgroup_mulWord :
    ∀ u v, (∀ c ∈ u, c = .a ∨ c = .aInv) → (∀ c ∈ v, c = .a ∨ c = .aInv) →
      ∀ c ∈ mulWord u v, c = .a ∨ c = .aInv
  | [], _, _, hv => hv
  | x :: u, v, hu, hv =>
    aSubgroup_consRed (hu x (List.mem_cons_self ..))
      (aSubgroup_mulWord u v (fun c hc => hu c (List.mem_cons_of_mem x hc)) hv)

private lemma aSubgroup_invWord :
    ∀ u, (∀ c ∈ u, c = .a ∨ c = .aInv) → ∀ c ∈ invWord u, c = .a ∨ c = .aInv
  | [], _ => fun _ hc => by simp [invWord] at hc
  | x :: u, hu => by
    refine aSubgroup_mulWord (invWord u) [invLetter x]
      (aSubgroup_invWord u (fun c hc => hu c (List.mem_cons_of_mem x hc))) ?_
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    rcases hu x (List.mem_cons_self ..) with rfl | rfl <;> simp [invLetter]

private lemma aSubgroup_isSubgroup : IsSubgroup F2 f2Group aSubgroup :=
  ⟨fun _ hc => by simp [f2Group] at hc,
   fun a b ha hb => aSubgroup_mulWord a.val b.val ha hb,
   fun a ha => aSubgroup_invWord a.val ha⟩

private lemma mem_of_lcp_eq_length :
    ∀ v x, lcp v x = v.length → ∀ c ∈ v, c ∈ x
  | [], _, _, _, hc => by simp at hc
  | _ :: _, [], h, _, _ => by simp [lcp] at h
  | c1 :: v, c2 :: x, h, c, hc => by
    simp only [lcp, List.length_cons] at h
    split at h
    · rename_i hab
      subst hab
      rcases List.mem_cons.mp hc with rfl | hcv
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem c1 (mem_of_lcp_eq_length v x (by omega) c hcv)
    · omega

private lemma split_path_at_mem {G : Type} (M : GroupData G) (S : G → Prop) :
    ∀ p x y v, PathBetween G M S x y p → v ∈ p →
      ∃ p₁ p₂, PathBetween G M S x v p₁ ∧ PathBetween G M S v y p₂ ∧
        (p₁.length - 1) + (p₂.length - 1) = p.length - 1
  | [], _, _, _, hp, _ => False.elim hp.1
  | [a], x, y, v, hp, hv => by
    have hax : a = x := by simpa using hp.2.1
    have hay : a = y := by simpa using hp.2.2
    have hva : v = a := List.mem_singleton.mp hv
    subst hax; subst hay; subst hva
    exact ⟨[v], [v], hp, hp, by simp⟩
  | a :: b :: rest, x, y, v, hp, hv => by
    have hax : a = x := by simpa using hp.2.1
    subst hax
    rcases List.mem_cons.mp hv with rfl | hvb
    · exact ⟨[v], v :: b :: rest, ⟨trivial, rfl, rfl⟩, hp, by simp⟩
    · rcases hp.1 with ⟨hab, hrest⟩
      have hlast : (b :: rest).getLast? = some y := by simpa using hp.2.2
      rcases split_path_at_mem M S (b :: rest) b y v ⟨hrest, rfl, hlast⟩ hvb with
        ⟨p₁, p₂, hp₁, hp₂, hlen⟩
      have hstep : PathBetween G M S a b [a, b] := ⟨⟨hab, trivial⟩, rfl, rfl⟩
      have hp₁' := pathBetween_append M S hstep hp₁
      refine ⟨[a, b] ++ p₁.tail, p₂, hp₁', hp₂, ?_⟩
      have hp₁_pos : 1 ≤ p₁.length := by cases p₁ with | nil => exact False.elim hp₁.1 | cons _ _ => simp
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_tail] at hlen ⊢
      omega

private lemma aSubgroup_quasiconvex : IsQuasiconvex F2 f2Group f2Gen aSubgroup 0 := by
  intro x y p hx hy hgeo v hv
  refine ⟨v, ?_, distLe_refl f2Group f2Gen v 0⟩
  rcases split_path_at_mem f2Group f2Gen p x y v hgeo.1 hv with ⟨p₁, p₂, hp₁, hp₂, hlen⟩
  have hdxv : f2Dist x v ≤ p₁.length - 1 :=
    (f2Dist_iff_distLe x v (p₁.length - 1)).mp ⟨p₁, hp₁, le_refl _⟩
  have hdvy : f2Dist v y ≤ p₂.length - 1 :=
    (f2Dist_iff_distLe v y (p₂.length - 1)).mp ⟨p₂, hp₂, le_refl _⟩
  have hdxy_ge : p.length - 1 ≤ f2Dist x y := by
    rcases (f2Dist_iff_distLe x y (f2Dist x y)).mpr (le_refl _) with ⟨q, hq, hqlen⟩
    have hle := hgeo.2 q hq
    omega
  have hsum : f2Dist x v + f2Dist v y ≤ f2Dist x y := by omega
  simp only [f2Dist, mulWord_invWord_length x.val v.val x.property v.property,
    mulWord_invWord_length v.val y.val v.property y.property,
    mulWord_invWord_length x.val y.val x.property y.property] at hsum
  have hult := lcp_ultra x.val v.val y.val
  have hl_xv := lcp_le_left x.val v.val
  have hr_xv := lcp_le_right x.val v.val
  have hl_vy := lcp_le_left v.val y.val
  have hr_vy := lcp_le_right v.val y.val
  have hl_xy := lcp_le_left x.val y.val
  have hr_xy := lcp_le_right x.val y.val
  have hmax : lcp x.val v.val = v.val.length ∨ lcp v.val y.val = v.val.length := by omega
  rcases hmax with h1 | h2
  · rw [lcp_comm] at h1
    exact fun c hc => hx c (mem_of_lcp_eq_length v.val x.val h1 c hc)
  · exact fun c hc => hy c (mem_of_lcp_eq_length v.val y.val h2 c hc)

/-! ### `aDeg` and abelianness of `<a>` -/

private def aDeg : List Letter → Int
  | [] => 0
  | .a :: rest => aDeg rest + 1
  | .aInv :: rest => aDeg rest - 1
  | .b :: rest => aDeg rest
  | .bInv :: rest => aDeg rest

private lemma aDeg_consRed (x : Letter) :
    ∀ w, aDeg (consRed x w) = aDeg [x] + aDeg w
  | [] => by cases x <;> simp [consRed, aDeg]
  | y :: rest => by
    cases x <;> cases y <;> simp [consRed, invLetter, aDeg] <;> omega

private lemma aDeg_mulWord : ∀ u v, aDeg (mulWord u v) = aDeg u + aDeg v
  | [], v => by simp [mulWord, aDeg]
  | x :: u, v => by
    simp only [mulWord, aDeg_consRed, aDeg_mulWord u v]
    cases x <;> simp [aDeg] <;> omega

private lemma aSubgroup_all_a_or_aInv :
    ∀ w, isReduced w = true → (∀ c ∈ w, c = .a ∨ c = .aInv) →
      (∀ c ∈ w, c = .a) ∨ (∀ c ∈ w, c = .aInv)
  | [], _, _ => Or.inl (fun _ hc => by simp at hc)
  | [x], _, hw => by
    rcases hw x (List.mem_cons_self ..) with rfl | rfl
    · exact Or.inl (fun c hc => by simp at hc; exact hc)
    · exact Or.inr (fun c hc => by simp at hc; exact hc)
  | x :: y :: rest, hw_red, hw => by
    have htail := isReduced_tail hw_red
    have hrest := aSubgroup_all_a_or_aInv (y :: rest) htail
      (fun c hc => hw c (List.mem_cons_of_mem x hc))
    simp only [isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq] at hw_red
    rcases hw x (List.mem_cons_self ..) with rfl | rfl
    · rcases hrest with ha | haInv
      · exact Or.inl (fun c hc => by
          rcases List.mem_cons.mp hc with rfl | h'
          · rfl
          · exact ha c h')
      · exfalso
        have hy := haInv y (List.mem_cons_self ..)
        subst hy
        exact hw_red.1 rfl
    · rcases hrest with ha | haInv
      · exfalso
        have hy := ha y (List.mem_cons_self ..)
        subst hy
        exact hw_red.1 rfl
      · exact Or.inr (fun c hc => by
          rcases List.mem_cons.mp hc with rfl | h'
          · rfl
          · exact haInv c h')

private lemma eq_replicate_of_all_eq {α : Type} {a : α} :
    ∀ l : List α, (∀ c ∈ l, c = a) → l = List.replicate l.length a
  | [], _ => rfl
  | x :: rest, h => by
    have hx : x = a := h x (List.mem_cons_self ..)
    subst hx
    simp only [List.length_cons, List.replicate_succ]
    congr 1
    exact eq_replicate_of_all_eq rest (fun c hc => h c (List.mem_cons_of_mem x hc))

private lemma aDeg_replicate_a (n : Nat) : aDeg (List.replicate n .a) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, aDeg, ih]

private lemma aDeg_replicate_aInv (n : Nat) : aDeg (List.replicate n .aInv) = -(n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, aDeg, ih]; omega

private lemma aSubgroup_eq_of_aDeg_eq {x y : F2} (hx : aSubgroup x) (hy : aSubgroup y)
    (hdeg : aDeg x.val = aDeg y.val) : x = y := by
  apply Subtype.ext
  rcases aSubgroup_all_a_or_aInv x.val x.property hx with hx1 | hx2 <;>
  rcases aSubgroup_all_a_or_aInv y.val y.property hy with hy1 | hy2
  · have hxr := eq_replicate_of_all_eq x.val hx1
    have hyr := eq_replicate_of_all_eq y.val hy1
    rw [hxr, hyr, aDeg_replicate_a, aDeg_replicate_a] at hdeg
    have hlen : x.val.length = y.val.length := by omega
    rw [hxr, hyr, hlen]
  · have hxr := eq_replicate_of_all_eq x.val hx1
    have hyr := eq_replicate_of_all_eq y.val hy2
    rw [hxr, hyr, aDeg_replicate_a, aDeg_replicate_aInv] at hdeg
    have hx0 : x.val.length = 0 := by omega
    have hy0 : y.val.length = 0 := by omega
    rw [hxr, hyr, hx0, hy0]; rfl
  · have hxr := eq_replicate_of_all_eq x.val hx2
    have hyr := eq_replicate_of_all_eq y.val hy1
    rw [hxr, hyr, aDeg_replicate_aInv, aDeg_replicate_a] at hdeg
    have hx0 : x.val.length = 0 := by omega
    have hy0 : y.val.length = 0 := by omega
    rw [hxr, hyr, hx0, hy0]; rfl
  · have hxr := eq_replicate_of_all_eq x.val hx2
    have hyr := eq_replicate_of_all_eq y.val hy2
    rw [hxr, hyr, aDeg_replicate_aInv, aDeg_replicate_aInv] at hdeg
    have hlen : x.val.length = y.val.length := by omega
    rw [hxr, hyr, hlen]

private lemma aSubgroup_abelian (x y : F2) (hx : aSubgroup x) (hy : aSubgroup y) :
    f2Group.mul x y = f2Group.mul y x := by
  apply aSubgroup_eq_of_aDeg_eq (aSubgroup_isSubgroup.2.1 x y hx hy)
    (aSubgroup_isSubgroup.2.1 y x hy hx)
  change aDeg (mulWord x.val y.val) = aDeg (mulWord y.val x.val)
  rw [aDeg_mulWord, aDeg_mulWord, add_comm]

/-! ### `IsCodimOne F2 f2Group f2Gen aSubgroup` -/

private def firstNonA : List Letter → Option Letter
  | [] => none
  | .a :: rest => firstNonA rest
  | .aInv :: rest => firstNonA rest
  | .b :: _ => some .b
  | .bInv :: _ => some .bInv

private lemma firstNonA_none_iff : ∀ w, firstNonA w = none ↔ (∀ c ∈ w, c = .a ∨ c = .aInv)
  | [] => by simp [firstNonA]
  | .a :: rest => by simp [firstNonA, firstNonA_none_iff rest]
  | .aInv :: rest => by simp [firstNonA, firstNonA_none_iff rest]
  | .b :: rest => by
    simp only [firstNonA, reduceCtorEq, false_iff, not_forall]
    exact ⟨.b, List.mem_cons_self .., by decide⟩
  | .bInv :: rest => by
    simp only [firstNonA, reduceCtorEq, false_iff, not_forall]
    exact ⟨.bInv, List.mem_cons_self .., by decide⟩

private lemma firstNonA_append_of_aSubgroup :
    ∀ u v, (∀ c ∈ u, c = .a ∨ c = .aInv) → firstNonA (u ++ v) = firstNonA v
  | [], _, _ => rfl
  | x :: u, v, hu => by
    rcases hu x (List.mem_cons_self ..) with rfl | rfl <;>
    exact firstNonA_append_of_aSubgroup u v (fun c hc => hu c (List.mem_cons_of_mem _ hc))

private lemma firstNonA_mulWord_single (c : Letter) :
    ∀ u, isReduced u = true → firstNonA u = some .b → firstNonA (mulWord u [c]) ≠ some .bInv
  | [], _, h => by simp [firstNonA] at h
  | [x], _, h => by
    cases x <;> simp [firstNonA] at h
    cases c <;> simp [mulWord, consRed, invLetter, firstNonA]
  | x :: y :: rest, hu, h => by
    have htail := isReduced_tail hu
    have hstep : mulWord (x :: y :: rest) [c] = consRed x (mulWord (y :: rest) [c]) := rfl
    rw [hstep]
    cases x with
    | a =>
      simp only [firstNonA] at h
      have hih := firstNonA_mulWord_single c (y :: rest) htail h
      cases hmw : mulWord (y :: rest) [c] with
      | nil => simp [consRed, firstNonA]
      | cons z zs =>
        rw [hmw] at hih
        simp only [consRed]
        split
        · -- a cancels with z = aInv, so firstNonA (z :: zs) = firstNonA zs
          rename_i haz
          have hz : z = .aInv := by cases z <;> simp [invLetter] at haz <;> rfl
          subst hz
          simpa [firstNonA] using hih
        · simpa [firstNonA] using hih
    | aInv =>
      simp only [firstNonA] at h
      have hih := firstNonA_mulWord_single c (y :: rest) htail h
      cases hmw : mulWord (y :: rest) [c] with
      | nil => simp [consRed, firstNonA]
      | cons z zs =>
        rw [hmw] at hih
        simp only [consRed]
        split
        · rename_i haz
          have hz : z = .a := by cases z <;> simp [invLetter] at haz <;> rfl
          subst hz
          simpa [firstNonA] using hih
        · simpa [firstNonA] using hih
    | b =>
      cases hmw : mulWord (y :: rest) [c] with
      | nil => simp [consRed, firstNonA]
      | cons z zs =>
        simp only [consRed]
        split
        · -- b cancelled with z = bInv! Can mulWord (y :: rest) [c] start with bInv?
          -- Since isReduced (b :: y :: rest), y ≠ bInv.
          -- And mulWord (y :: rest) [c] starts with y (unless y cancelled, in which case rest = [], c = invLetter y, so mulWord = [])!
          -- Wait: if y :: rest = [y] and c = invLetter y, mulWord = [] ≠ z :: zs.
          -- If rest ≠ [], mulWord (y :: rest) [c] = consRed y (mulWord rest [c]).
          -- Since isReduced (y :: rest), y can only cancel if mulWord rest [c] starts with invLetter y,
          -- which by induction can't happen unless rest = [invLetter y]? No, isReduced (y :: rest)!
          -- Even simpler: mulWord (b :: y :: rest) [c] has length ≥ 1 and starts with b!
          exfalso
          have hno_cancel : ∀ (w : List Letter), isReduced (.b :: w) = true → w ≠ [] →
              (mulWord w [c]).head? ≠ some .bInv := by
            intro w hw hne
            -- Wait: if w = [y] and c = invLetter y, mulWord [y] [c] = [] whose head? = none ≠ some .bInv.
            -- If w = y :: z' :: rest', mulWord w [c] has head y (if rest' doesn't cancel y).
            -- Actually, mulWord w [c] ONLY modifies the LAST element of w!
            have hlast_mod : ∀ (l : List Letter), isReduced l = true →
                ∃ pref, (l = pref ++ [invLetter c] ∧ mulWord l [c] = pref) ∨
                        (mulWord l [c] = l ++ [c]) := by
              intro l
              induction l with
              | nil => intro _; exact ⟨[], Or.inr rfl⟩
              | cons d ds ihl =>
                intro hl
                cases ds with
                | nil =>
                  by_cases hdc : d = invLetter c
                  · subst hdc
                    exact ⟨[], Or.inl ⟨rfl, by cases c <;> rfl⟩⟩
                  · refine ⟨[d], Or.inr ?_⟩
                    simp [mulWord, consRed, hdc]
                | cons e es =>
                  have htail' := isReduced_tail hl
                  rcases ihl htail' with ⟨pref, ⟨heq, hmw'⟩ | hmw'⟩
                  · refine ⟨d :: pref, Or.inl ⟨by rw [heq]; rfl, ?_⟩⟩
                    change consRed d (mulWord (e :: es) [c]) = d :: pref
                    rw [hmw']
                    -- consRed d pref = d :: pref because isReduced (d :: pref ++ [invLetter c])
                    have hred_dp : isReduced (d :: pref) = true := by
                      rw [heq] at hl
                      cases pref with
                      | nil => rfl
                      | cons p0 ps =>
                        simp only [List.cons_append, isReduced, Bool.and_eq_true] at hl ⊢
                        refine ⟨hl.1, ?_⟩
                        clear * - htail' heq
                        rw [heq] at htail'
                        have hsub : ∀ p q, isReduced (p ++ q) = true → isReduced p = true := by
                          intro p q
                          induction p with
                          | nil => intro _; rfl
                          | cons c1 cs ihp =>
                            intro h
                            cases cs with
                            | nil => rfl
                            | cons c2 cs' =>
                              simp only [List.cons_append, isReduced, Bool.and_eq_true] at h ⊢
                              exact ⟨h.1, ihp h.2⟩
                        exact hsub (p0 :: ps) [invLetter c] htail'
                    cases pref with
                    | nil => rfl
                    | cons p0 ps =>
                      simp only [isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq] at hred_dp
                      simp [consRed, hred_dp.1]
                  · refine ⟨d :: e :: es, Or.inr ?_⟩
                    change consRed d (mulWord (e :: es) [c]) = (d :: e :: es) ++ [c]
                    rw [hmw']
                    simp only [isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq] at hl
                    simp [consRed, hl.1]
            rcases hlast_mod w (isReduced_tail hw) with ⟨pref, ⟨heq, hmw'⟩ | hmw'⟩
            · rw [hmw']
              cases pref with
              | nil => simp
              | cons p0 ps =>
                rw [heq] at hw
                simp only [List.cons_append, isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
                simp only [List.head?_cons]
                intro hp0
                have hp0' := Option.some.inj hp0
                subst hp0'; exact hw.1 rfl
            · rw [hmw']
              cases w with
              | nil => exact absurd rfl hne
              | cons w0 ws =>
                simp only [isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
                simp only [List.cons_append, List.head?_cons]
                intro hw0
                have hw0' := Option.some.inj hw0
                subst hw0'; exact hw.1 rfl
          rename_i hbz
          have hz : z = .bInv := by cases z <;> simp [invLetter] at hbz <;> rfl
          subst hz
          exact hno_cancel (y :: rest) hu (List.cons_ne_nil y rest) (by rw [hmw]; rfl)
        · simp [firstNonA]
    | bInv => simp [firstNonA] at h

private lemma isReduced_replicate (c : Letter) (n : Nat) :
    isReduced (List.replicate n c) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [List.replicate_succ, isReduced, Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨(invLetter_ne_self c).symm, ih⟩

private lemma mulWord_replicate_eq (c : Letter) (m n : Nat) :
    mulWord (List.replicate m c) (List.replicate n c) = List.replicate (m + n) c := by
  have hred : isReduced (List.replicate m c ++ List.replicate n c) = true := by
    rw [← List.replicate_add]; exact isReduced_replicate c (m + n)
  rw [mulWord_append_of_reduced _ _ hred, ← List.replicate_add]

private lemma invWord_replicate (c : Letter) (n : Nat) :
    invWord (List.replicate n c) = List.replicate n (invLetter c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, invWord, ih]
    exact mulWord_replicate_eq (invLetter c) n 1

private lemma f2_aSubgroup_codimOne : IsCodimOne F2 f2Group f2Gen aSubgroup := by
  let f₁ : Nat → F2 := fun i => ⟨List.replicate (i + 1) .b, isReduced_replicate .b (i + 1)⟩
  let f₂ : Nat → F2 := fun i => ⟨List.replicate (i + 1) .bInv, isReduced_replicate .bInv (i + 1)⟩
  have hcoset_iff : ∀ g : F2, InCosetSet F2 f2Group aSubgroup [f2Group.one] g ↔ aSubgroup g := by
    intro g
    simp only [InCosetSet, List.mem_singleton, exists_eq_left, grp_inv_one, f2Group.mul_one]
  refine ⟨[f2Group.one], f₁, f₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h
    rw [hcoset_iff] at h
    have := h .b (by simp [f₁])
    simp at this
  · intro i h
    rw [hcoset_iff] at h
    have := h .bInv (by simp [f₂])
    simp at this
  · intro i j hij h
    have hlen : (f2Group.mul (f₁ i) (f2Group.inv (f₁ j))).val.length ≠ 0 := by
      intro h0
      have heq : f2Group.mul (f₁ i) (f2Group.inv (f₁ j)) = f2Group.one :=
        Subtype.ext (List.eq_nil_of_length_eq_zero h0)
      have hfij : f₁ i = f₁ j := by
        have := congr_arg (fun z => f2Group.mul z (f₁ j)) heq
        rwa [f2Group.mul_assoc, f2Group.inv_mul_cancel, f2Group.mul_one, f2Group.one_mul] at this
      have hlen_eq := congr_arg (fun z : F2 => z.val.length) hfij
      simp [f₁] at hlen_eq
      exact hij hlen_eq
    have hall_b : ∀ c ∈ (f2Group.mul (f₁ i) (f2Group.inv (f₁ j))).val, c = .b ∨ c = .bInv := by
      have hsub : ∀ u v, (∀ c ∈ u, c = .b ∨ c = .bInv) → (∀ c ∈ v, c = .b ∨ c = .bInv) →
          ∀ c ∈ mulWord u v, c = .b ∨ c = .bInv := by
        intro u v
        induction u with
        | nil => intro _ hv; exact hv
        | cons x us ih =>
          intro hu hv
          have hrest := ih (fun c hc => hu c (List.mem_cons_of_mem x hc)) hv
          cases hmw : mulWord us v with
          | nil =>
            intro c hc; simp [mulWord, hmw, consRed] at hc; rw [hc]; exact hu x (List.mem_cons_self ..)
          | cons y ys =>
            rw [hmw] at hrest
            intro c hc
            simp only [mulWord, hmw, consRed] at hc
            split at hc
            · exact hrest c (List.mem_cons_of_mem y hc)
            · rcases List.mem_cons.mp hc with hcx | h'
              · rw [hcx]; exact hu x (List.mem_cons_self ..)
              · exact hrest c h'
      apply hsub
      · intro c hc; simp [f₁] at hc; left; exact hc
      · intro c hc; change c ∈ invWord (List.replicate (j + 1) .b) at hc
        rw [invWord_replicate] at hc; simp [invLetter] at hc; right; exact hc
    cases hw : (f2Group.mul (f₁ i) (f2Group.inv (f₁ j))).val with
    | nil => exact hlen (by simp [hw])
    | cons c cs =>
      have h1 := h c (by rw [hw]; exact List.mem_cons_self ..)
      have h2 := hall_b c (by rw [hw]; exact List.mem_cons_self ..)
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> simp at h2
  · intro i j hij h
    have hlen : (f2Group.mul (f₂ i) (f2Group.inv (f₂ j))).val.length ≠ 0 := by
      intro h0
      have heq : f2Group.mul (f₂ i) (f2Group.inv (f₂ j)) = f2Group.one :=
        Subtype.ext (List.eq_nil_of_length_eq_zero h0)
      have hfij : f₂ i = f₂ j := by
        have := congr_arg (fun z => f2Group.mul z (f₂ j)) heq
        rwa [f2Group.mul_assoc, f2Group.inv_mul_cancel, f2Group.mul_one, f2Group.one_mul] at this
      have hlen_eq := congr_arg (fun z : F2 => z.val.length) hfij
      simp [f₂] at hlen_eq
      exact hij hlen_eq
    have hall_b : ∀ c ∈ (f2Group.mul (f₂ i) (f2Group.inv (f₂ j))).val, c = .b ∨ c = .bInv := by
      have hsub : ∀ u v, (∀ c ∈ u, c = .b ∨ c = .bInv) → (∀ c ∈ v, c = .b ∨ c = .bInv) →
          ∀ c ∈ mulWord u v, c = .b ∨ c = .bInv := by
        intro u v
        induction u with
        | nil => intro _ hv; exact hv
        | cons x us ih =>
          intro hu hv
          have hrest := ih (fun c hc => hu c (List.mem_cons_of_mem x hc)) hv
          cases hmw : mulWord us v with
          | nil =>
            intro c hc; simp [mulWord, hmw, consRed] at hc; rw [hc]; exact hu x (List.mem_cons_self ..)
          | cons y ys =>
            rw [hmw] at hrest
            intro c hc
            simp only [mulWord, hmw, consRed] at hc
            split at hc
            · exact hrest c (List.mem_cons_of_mem y hc)
            · rcases List.mem_cons.mp hc with hcx | h'
              · rw [hcx]; exact hu x (List.mem_cons_self ..)
              · exact hrest c h'
      apply hsub
      · intro c hc; simp [f₂] at hc; right; exact hc
      · intro c hc; change c ∈ invWord (List.replicate (j + 1) .bInv) at hc
        rw [invWord_replicate] at hc; simp [invLetter] at hc; left; exact hc
    cases hw : (f2Group.mul (f₂ i) (f2Group.inv (f₂ j))).val with
    | nil => exact hlen (by simp [hw])
    | cons c cs =>
      have h1 := h c (by rw [hw]; exact List.mem_cons_self ..)
      have h2 := hall_b c (by rw [hw]; exact List.mem_cons_self ..)
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> simp at h2
  · intro i
    refine ⟨[f₁ i, f₁ (i + 1)], ⟨⟨?_, trivial⟩, rfl, rfl⟩, ?_⟩
    · have hstep : f2Group.mul (f2Group.inv (f₁ i)) (f₁ (i + 1)) = ⟨[.b], rfl⟩ := by
        have h1 : f2Group.mul (f₁ i) ⟨[.b], rfl⟩ = f₁ (i + 1) := by
          apply Subtype.ext
          exact mulWord_replicate_eq .b (i + 1) 1
        have := congr_arg (f2Group.mul (f2Group.inv (f₁ i))) h1
        rw [← f2Group.mul_assoc, f2Group.inv_mul_cancel, f2Group.one_mul] at this
        exact this.symm
      rw [hstep]; simp [f2Gen]
    · intro v hv
      rw [hcoset_iff]
      rcases List.mem_cons.mp hv with rfl | hv'
      · intro h; have := h .b (by simp [f₁]); simp at this
      · rw [List.mem_singleton.mp hv']
        intro h; have := h .b (by simp [f₁]); simp at this
  · intro i
    refine ⟨[f₂ i, f₂ (i + 1)], ⟨⟨?_, trivial⟩, rfl, rfl⟩, ?_⟩
    · have hstep : f2Group.mul (f2Group.inv (f₂ i)) (f₂ (i + 1)) = ⟨[.bInv], rfl⟩ := by
        have h1 : f2Group.mul (f₂ i) ⟨[.bInv], rfl⟩ = f₂ (i + 1) := by
          apply Subtype.ext
          exact mulWord_replicate_eq .bInv (i + 1) 1
        have := congr_arg (f2Group.mul (f2Group.inv (f₂ i))) h1
        rw [← f2Group.mul_assoc, f2Group.inv_mul_cancel, f2Group.one_mul] at this
        exact this.symm
      rw [hstep]; simp [f2Gen]
    · intro v hv
      rw [hcoset_iff]
      rcases List.mem_cons.mp hv with rfl | hv'
      · intro h; have := h .bInv (by simp [f₂]); simp at this
      · rw [List.mem_singleton.mp hv']
        intro h; have := h .bInv (by simp [f₂]); simp at this
  · intro x y p hx hy hp
    -- firstNonA x.val = some .b and firstNonA y.val = some .bInv
    have hfx : firstNonA x.val = some .b := by
      let h := f2Group.mul x (f2Group.inv (f₁ 0))
      have hx_eq : x = f2Group.mul h (f₁ 0) := by
        dsimp only [h]
        rw [f2Group.mul_assoc, f2Group.inv_mul_cancel, f2Group.mul_one]
      have hred : isReduced (h.val ++ [.b]) = true := by
        apply isReduced_append h.property rfl
        intro a b ha hb
        simp only [List.head?_cons, Option.some.injEq] at hb
        subst hb
        have hamem : a ∈ h.val := List.mem_of_getLast? ha
        rcases hx a hamem with rfl | rfl <;> decide
      have hval : x.val = h.val ++ [.b] := by
        rw [hx_eq]
        exact mulWord_append_of_reduced h.val [.b] hred
      rw [hval, firstNonA_append_of_aSubgroup h.val [.b] hx]
      rfl
    have hfy : firstNonA y.val = some .bInv := by
      let h := f2Group.mul y (f2Group.inv (f₂ 0))
      have hy_eq : y = f2Group.mul h (f₂ 0) := by
        dsimp only [h]
        rw [f2Group.mul_assoc, f2Group.inv_mul_cancel, f2Group.mul_one]
      have hred : isReduced (h.val ++ [.bInv]) = true := by
        apply isReduced_append h.property rfl
        intro a b ha hb
        simp only [List.head?_cons, Option.some.injEq] at hb
        subst hb
        have hamem : a ∈ h.val := List.mem_of_getLast? ha
        rcases hy a hamem with rfl | rfl <;> decide
      have hval : y.val = h.val ++ [.bInv] := by
        rw [hy_eq]
        exact mulWord_append_of_reduced h.val [.bInv] hred
      rw [hval, firstNonA_append_of_aSubgroup h.val [.bInv] hy]
      rfl
    -- Walk along p from x (firstNonA = some .b) to y (firstNonA = some .bInv)
    have hwalk : ∀ q u w, PathBetween F2 f2Group f2Gen u w q →
        firstNonA u.val = some .b → firstNonA w.val = some .bInv →
        ∃ v ∈ q, firstNonA v.val = none := by
      intro q
      induction q with
      | nil => intro _ _ hq; exact False.elim hq.1
      | cons a rest ih =>
        intro u w hq hfu hfw
        have hau : a = u := by simpa using hq.2.1
        subst hau
        cases rest with
        | nil =>
          have haw : a = w := by simpa using hq.2.2
          subst haw
          rw [hfu] at hfw; simp at hfw
        | cons b rest' =>
          rcases hq.1 with ⟨hab, hrest⟩
          have hb_ne : firstNonA b.val ≠ some .bInv := by
            have hbe : b = f2Group.mul a (f2Group.mul (f2Group.inv a) b) := by
              rw [← f2Group.mul_assoc, f2Group.mul_inv_cancel, f2Group.one_mul]
            rcases hab with hc | hc | hc | hc
            · have hbval : b.val = mulWord a.val [.a] := by rw [hbe]; change mulWord a.val _ = _; rw [hc]
              rw [hbval]; exact firstNonA_mulWord_single .a a.val a.property hfu
            · have hbval : b.val = mulWord a.val [.aInv] := by rw [hbe]; change mulWord a.val _ = _; rw [hc]
              rw [hbval]; exact firstNonA_mulWord_single .aInv a.val a.property hfu
            · have hbval : b.val = mulWord a.val [.b] := by rw [hbe]; change mulWord a.val _ = _; rw [hc]
              rw [hbval]; exact firstNonA_mulWord_single .b a.val a.property hfu
            · have hbval : b.val = mulWord a.val [.bInv] := by rw [hbe]; change mulWord a.val _ = _; rw [hc]
              rw [hbval]; exact firstNonA_mulWord_single .bInv a.val a.property hfu
          cases hfb : firstNonA b.val with
          | none => exact ⟨b, by simp, hfb⟩
          | some c =>
            cases c with
            | a =>
              exfalso
              have : ∀ l, firstNonA l ≠ some .a := by
                intro l; induction l with
                | nil => simp [firstNonA]
                | cons d ds ihd => cases d <;> simp [firstNonA, ihd]
              exact this b.val hfb
            | aInv =>
              exfalso
              have : ∀ l, firstNonA l ≠ some .aInv := by
                intro l; induction l with
                | nil => simp [firstNonA]
                | cons d ds ihd => cases d <;> simp [firstNonA, ihd]
              exact this b.val hfb
            | b =>
              rcases ih b w ⟨hrest, rfl, by simpa using hq.2.2⟩ hfb hfw with ⟨v, hv, hfv⟩
              exact ⟨v, List.mem_cons_of_mem a hv, hfv⟩
            | bInv => exact absurd hfb hb_ne
    rcases hwalk p x y hp hfx hfy with ⟨v, hv, hfv⟩
    exact ⟨v, hv, (hcoset_iff v).mpr ((firstNonA_none_iff v.val).mp hfv)⟩

/-! ### `IsCodimOne F2 f2Group aGen (fun x => x = f2Group.one)` -/

private lemma f2_aGen_codimOne : IsCodimOne F2 f2Group aGen (fun x => x = f2Group.one) := by
  let f₁ : Nat → F2 := fun i => ⟨List.replicate (i + 1) .a, isReduced_replicate .a (i + 1)⟩
  let f₂ : Nat → F2 := fun i => ⟨List.replicate (i + 1) .aInv, isReduced_replicate .aInv (i + 1)⟩
  have hcoset_iff : ∀ g : F2,
      InCosetSet F2 f2Group (fun x => x = f2Group.one) [f2Group.one] g ↔ g = f2Group.one := by
    intro g
    simp only [InCosetSet, List.mem_singleton, exists_eq_left, grp_inv_one, f2Group.mul_one]
  refine ⟨[f2Group.one], f₁, f₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h
    rw [hcoset_iff] at h
    have := congr_arg (fun z : F2 => z.val.length) h
    simp [f₁, f2Group] at this
  · intro i h
    rw [hcoset_iff] at h
    have := congr_arg (fun z : F2 => z.val.length) h
    simp [f₂, f2Group] at this
  · intro i j hij h
    have hfij : f₁ i = f₁ j := by
      have := congr_arg (fun z => f2Group.mul z (f₁ j)) h
      rwa [f2Group.mul_assoc, f2Group.inv_mul_cancel, f2Group.mul_one, f2Group.one_mul] at this
    have := congr_arg (fun z : F2 => z.val.length) hfij
    simp [f₁] at this
    exact hij this
  · intro i j hij h
    have hfij : f₂ i = f₂ j := by
      have := congr_arg (fun z => f2Group.mul z (f₂ j)) h
      rwa [f2Group.mul_assoc, f2Group.inv_mul_cancel, f2Group.mul_one, f2Group.one_mul] at this
    have := congr_arg (fun z : F2 => z.val.length) hfij
    simp [f₂] at this
    exact hij this
  · intro i
    refine ⟨[f₁ i, f₁ (i + 1)], ⟨⟨?_, trivial⟩, rfl, rfl⟩, ?_⟩
    · have hstep : f2Group.mul (f2Group.inv (f₁ i)) (f₁ (i + 1)) = ⟨[.a], rfl⟩ := by
        have h1 : f2Group.mul (f₁ i) ⟨[.a], rfl⟩ = f₁ (i + 1) := by
          apply Subtype.ext; exact mulWord_replicate_eq .a (i + 1) 1
        have := congr_arg (f2Group.mul (f2Group.inv (f₁ i))) h1
        rw [← f2Group.mul_assoc, f2Group.inv_mul_cancel, f2Group.one_mul] at this
        exact this.symm
      rw [hstep]; simp [aGen]
    · intro v hv
      rw [hcoset_iff]
      rcases List.mem_cons.mp hv with rfl | hv'
      · intro h; have := congr_arg (fun z : F2 => z.val.length) h; simp [f₁, f2Group] at this
      · rw [List.mem_singleton.mp hv']
        intro h; have := congr_arg (fun z : F2 => z.val.length) h; simp [f₁, f2Group] at this
  · intro i
    refine ⟨[f₂ i, f₂ (i + 1)], ⟨⟨?_, trivial⟩, rfl, rfl⟩, ?_⟩
    · have hstep : f2Group.mul (f2Group.inv (f₂ i)) (f₂ (i + 1)) = ⟨[.aInv], rfl⟩ := by
        have h1 : f2Group.mul (f₂ i) ⟨[.aInv], rfl⟩ = f₂ (i + 1) := by
          apply Subtype.ext; exact mulWord_replicate_eq .aInv (i + 1) 1
        have := congr_arg (f2Group.mul (f2Group.inv (f₂ i))) h1
        rw [← f2Group.mul_assoc, f2Group.inv_mul_cancel, f2Group.one_mul] at this
        exact this.symm
      rw [hstep]; simp [aGen]
    · intro v hv
      rw [hcoset_iff]
      rcases List.mem_cons.mp hv with rfl | hv'
      · intro h; have := congr_arg (fun z : F2 => z.val.length) h; simp [f₂, f2Group] at this
      · rw [List.mem_singleton.mp hv']
        intro h; have := congr_arg (fun z : F2 => z.val.length) h; simp [f₂, f2Group] at this
  · intro x y p hx hy hp
    have hxf : x = f₁ 0 := by
      have := congr_arg (fun z => f2Group.mul z (f₁ 0)) hx
      rwa [f2Group.mul_assoc, f2Group.inv_mul_cancel, f2Group.mul_one, f2Group.one_mul] at this
    have hyf : y = f₂ 0 := by
      have := congr_arg (fun z => f2Group.mul z (f₂ 0)) hy
      rwa [f2Group.mul_assoc, f2Group.inv_mul_cancel, f2Group.mul_one, f2Group.one_mul] at this
    subst hxf; subst hyf
    have hwalk : ∀ q u w, PathBetween F2 f2Group aGen u w q →
        aSubgroup u → 0 < aDeg u.val → aDeg w.val < 0 →
        ∃ v ∈ q, v = f2Group.one := by
      intro q
      induction q with
      | nil => intro _ _ hq; exact False.elim hq.1
      | cons a rest ih =>
        intro u w hq hau hdu hdw
        have haeq : a = u := by simpa using hq.2.1
        subst haeq
        cases rest with
        | nil =>
          have haw : a = w := by simpa using hq.2.2
          subst haw; omega
        | cons b rest' =>
          rcases hq.1 with ⟨hab, hrest⟩
          have hbe : b = f2Group.mul a (f2Group.mul (f2Group.inv a) b) := by
            rw [← f2Group.mul_assoc, f2Group.mul_inv_cancel, f2Group.one_mul]
          have hba : aSubgroup b := by
            rw [hbe]
            apply aSubgroup_isSubgroup.2.1 a _ hau
            rcases hab with hc | hc
            · intro c hcm; rw [hc] at hcm; simp at hcm; left; exact hcm
            · intro c hcm; rw [hc] at hcm; simp at hcm; right; exact hcm
          have hdb : aDeg b.val = aDeg a.val + 1 ∨ aDeg b.val = aDeg a.val - 1 := by
            have hdeg_b : aDeg b.val = aDeg a.val + aDeg (f2Group.mul (f2Group.inv a) b).val := by
              conv_lhs => rw [hbe]
              exact aDeg_mulWord _ _
            rcases hab with hc | hc <;> rw [hdeg_b, hc]
            · left; simp [aDeg]
            · right; simp [aDeg]; omega
          by_cases hb0 : aDeg b.val = 0
          · refine ⟨b, by simp, ?_⟩
            exact aSubgroup_eq_of_aDeg_eq hba aSubgroup_isSubgroup.1 (by simp [f2Group, aDeg, hb0])
          · have hbpos : 0 < aDeg b.val := by omega
            rcases ih b w ⟨hrest, rfl, by simpa using hq.2.2⟩ hba hbpos hdw with ⟨v, hv, hv1⟩
            exact ⟨v, List.mem_cons_of_mem a hv, hv1⟩
    rcases hwalk p (f₁ 0) (f₂ 0) hp (fun c hc => by simp [f₁] at hc; left; exact hc)
      (by simp [f₁, aDeg]) (by simp [f₂, aDeg]) with ⟨v, hv, hv1⟩
    exact ⟨v, hv, (hcoset_iff v).mpr hv1⟩

end OMA.S_mo_282926

theorem OMA.solution : type_of% @OMA.S_mo_282926.main :=
  ⟨fun _ M S H k hSym hH hQC =>
    ⟨OMA.S_mo_282926.part1_a M S H k hSym hH hQC,
     OMA.S_mo_282926.part1_b M S H k,
     OMA.S_mo_282926.part1_c M S H k hQC⟩,
   ⟨OMA.S_mo_282926.f2Group, rfl, fun _ _ => rfl, fun _ => rfl,
    OMA.S_mo_282926.f2Dist_iff_distLe,
    OMA.S_mo_282926.f2_four_point,
    OMA.S_mo_282926.aSubgroup_isSubgroup,
    OMA.S_mo_282926.aSubgroup_quasiconvex,
    OMA.S_mo_282926.f2_aSubgroup_codimOne,
    OMA.S_mo_282926.aSubgroup_abelian,
    OMA.S_mo_282926.f2_aGen_codimOne⟩⟩

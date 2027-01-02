import OMAStatements.S_mo_161032_c2
import Mathlib

namespace W4_mo_161032

open OMA.S_mo_161032_c2

theorem good_dir {T : Type} {R : T → T → Prop} (h : GoodFrame R) (d : Bool) :
    (∀ t, ∃ u, Dir R d t u) ∧ (∀ t u w, Dir R d t u → Dir R d u w → Dir R d t w) ∧
    (∀ t u w, Dir R d t u → Dir R d t w → ∃ x, Dir R d u x ∧ Dir R d w x) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases d
  · simp only [Dir, Bool.false_eq_true, if_false]
    exact ⟨h2, fun t u w a b => h3 w u t b a, h5⟩
  · simp only [Dir, if_true]
    exact ⟨h1, h3, h4⟩

theorem dir_not {T : Type} {R : T → T → Prop} {d : Bool} {t u : T} (h : Dir R d t u) :
    Dir R (!d) u t := by
  cases d <;> simpa [Dir] using h

theorem sound {a : Fm} (h : Pr a) (T : Type) (R : T → T → Prop) (hR : GoodFrame R)
    (v : ℕ → T → Prop) : ∀ t, Sat R v t a := by
  induction h with
  | k a b => intro t x _; exact x
  | s a b c => intro t x y z; exact x z (y z)
  | dne a => intro t x; exact Classical.byContradiction fun h => x h
  | dist d a b => intro t x y u hu; exact x u hu (y u hu)
  | conv d a => intro t x u hu y; exact y t (dir_not hu) x
  | ser d a =>
    intro t x y
    obtain ⟨u, hu⟩ := (good_dir hR d).1 t
    exact y u hu (x u hu)
  | four d a => intro t x u hu w hw; exact x w ((good_dir hR d).2.1 t u w hu hw)
  | dir d a =>
    intro t x w hw y
    apply x
    intro u hu z
    obtain ⟨q, h1, h2⟩ := (good_dir hR d).2.2 t u w hu hw
    exact y q h2 (z q h1)
  | mp a b _ _ ih1 ih2 => intro t; exact ih1 t (ih2 t)
  | nec d a _ ih => intro t u _; exact ih u

/-- derivability from a set, without necessitation of the hypotheses -/
inductive Der (S : Set Fm) : Fm → Prop
  | thm (a : Fm) : Pr a → Der S a
  | hyp (a : Fm) : a ∈ S → Der S a
  | mp (a b : Fm) : Der S (.imp a b) → Der S a → Der S b

theorem mono {S S' : Set Fm} (h : S ⊆ S') {a : Fm} (x : Der S a) : Der S' a := by
  induction x with
  | thm a h => exact .thm a h
  | hyp a h' => exact .hyp a (h h')
  | mp a b _ _ i1 i2 => exact .mp a b i1 i2

theorem idd (S : Set Fm) (a : Fm) : Der S (.imp a a) :=
  .mp _ _ (.mp _ _ (.thm _ (.s a (.imp a a) a)) (.thm _ (.k _ _))) (.thm _ (.k a a))

theorem ded {S : Set Fm} {a b : Fm} (h : Der (insert a S) b) : Der S (.imp a b) := by
  induction h with
  | thm b h => exact .mp _ _ (.thm _ (.k _ _)) (.thm _ h)
  | hyp b h =>
    rcases h with h | h
    · rw [h]; exact idd S a
    · exact .mp _ _ (.thm _ (.k _ _)) (.hyp _ h)
  | mp b c _ _ i1 i2 => exact .mp _ _ (.mp _ _ (.thm _ (.s _ _ _)) i1) i2

theorem top {S : Set Fm} {a : Fm} : Der (insert a S) a := .hyp _ (Set.mem_insert _ _)

theorem wk {S : Set Fm} {a b : Fm} (h : Der S b) : Der (insert a S) b := mono (Set.subset_insert _ _) h

theorem pr_of {a : Fm} (h : Der ∅ a) : Pr a := by
  induction h with
  | thm a h => exact h
  | hyp a h => exact absurd h (Set.notMem_empty _)
  | mp a b _ _ i1 i2 => exact .mp a b i1 i2

/-- maximal consistent sets -/
def MC (S : Set Fm) : Prop := ¬ Der S .bot ∧ ∀ a, a ∈ S ∨ neg a ∈ S

theorem MC.closed {S : Set Fm} (h : MC S) {a : Fm} (x : Der S a) : a ∈ S := by
  rcases h.2 a with h' | h'
  · exact h'
  · exact absurd (.mp _ _ (.hyp _ h') x) h.1

theorem MC.neg_iff {S : Set Fm} (h : MC S) (a : Fm) : neg a ∈ S ↔ a ∉ S := by
  constructor
  · intro x y; exact h.1 (.mp _ _ (.hyp _ x) (.hyp _ y))
  · intro x; exact (h.2 a).resolve_left x

theorem MC.imp_iff {S : Set Fm} (h : MC S) (a b : Fm) : .imp a b ∈ S ↔ (a ∈ S → b ∈ S) := by
  constructor
  · intro x y; exact h.closed (.mp _ _ (.hyp _ x) (.hyp _ y))
  · intro x
    by_cases y : a ∈ S
    · exact h.closed (.mp _ _ (.thm _ (.k _ _)) (.hyp _ (x y)))
    · have z := (h.neg_iff a).mpr y
      apply h.closed
      apply ded
      refine .mp _ _ (.thm _ (.dne _)) ?_
      apply ded
      exact .mp _ _ (.hyp _ (Or.inr (Or.inr z))) (wk top)

theorem MC.thm' {S : Set Fm} (h : MC S) {a : Fm} (x : Pr a) : a ∈ S := h.closed (.thm _ x)

theorem chain_der {c : Set (Set Fm)} (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) {a : Fm}
    (h : Der (⋃₀ c) a) : ∃ S ∈ c, Der S a := by
  induction h with
  | thm a h => obtain ⟨S, hS⟩ := hne; exact ⟨S, hS, .thm a h⟩
  | hyp a h => obtain ⟨S, hS, h'⟩ := h; exact ⟨S, hS, .hyp a h'⟩
  | mp a b _ _ i1 i2 =>
    obtain ⟨S, hS, h1⟩ := i1
    obtain ⟨U, hU, h2⟩ := i2
    rcases hc.total hS hU with h | h
    · exact ⟨U, hU, .mp _ _ (mono h h1) h2⟩
    · exact ⟨S, hS, .mp _ _ h1 (mono h h2)⟩

theorem linden {S : Set Fm} (hS : ¬ Der S .bot) : ∃ U, S ⊆ U ∧ MC U := by
  obtain ⟨U, hSU, hU⟩ := zorn_subset_nonempty {U : Set Fm | ¬ Der U .bot}
    (fun c hc hch hne => ⟨⋃₀ c, fun h => by
      obtain ⟨W, hW, h'⟩ := chain_der hch hne h
      exact hc hW h', fun W hW => Set.subset_sUnion_of_mem hW⟩) S hS
  refine ⟨U, hSU, hU.prop, fun a => ?_⟩
  by_contra h
  push Not at h
  have h1 : Der (insert a U) .bot := by
    by_contra h'
    exact h.1 (hU.le_of_ge h' (Set.subset_insert _ _) (Set.mem_insert _ _))
  have h2 : Der (insert (neg a) U) .bot := by
    by_contra h'
    exact h.2 (hU.le_of_ge h' (Set.subset_insert _ _) (Set.mem_insert _ _))
  exact hU.prop (.mp _ _ (ded h2) (ded h1))

/-- the formulas boxed in S -/
def un (d : Bool) (S : Set Fm) : Set Fm := {a | .box d a ∈ S}

theorem un_closed {d : Bool} {S : Set Fm} (h : MC S) {a : Fm} (x : Der (un d S) a) :
    .box d a ∈ S := by
  induction x with
  | thm a h' => exact h.thm' (.nec d a h')
  | hyp a h' => exact h'
  | mp a b _ _ i1 i2 =>
    exact h.closed (.mp _ _ (.mp _ _ (.thm _ (.dist d a b)) (.hyp _ i1)) (.hyp _ i2))

theorem un_conv {d : Bool} {S U : Set Fm} (hS : MC S) (hU : MC U) (h : un d S ⊆ U) :
    un (!d) U ⊆ S := by
  intro b hb
  by_contra hn
  have h1 := (hS.neg_iff b).mpr hn
  have h2 : .box d (dia (!d) (neg b)) ∈ S := (hS.imp_iff _ _).mp (hS.thm' (.conv d (neg b))) h1
  have h3 : dia (!d) (neg b) ∈ U := h h2
  refine (hU.neg_iff _).mp h3 (un_closed hU ?_)
  apply ded
  exact .mp _ _ top (wk (.hyp _ hb))

/-- worlds of the canonical model -/
def W : Type := {S : Set Fm // MC S}

def CR (x y : W) : Prop := un true x.1 ⊆ y.1

theorem cr_dir (d : Bool) (x y : W) : Dir CR d x y ↔ un d x.1 ⊆ y.1 := by
  cases d
  · simp only [Dir, Bool.false_eq_true, if_false]
    exact ⟨fun h => un_conv (d := true) y.2 x.2 h, fun h => un_conv (d := false) x.2 y.2 h⟩
  · simp [Dir, CR]

theorem exist {d : Bool} (x : W) {a : Fm} (h : .box d a ∉ x.1) :
    ∃ y : W, Dir CR d x y ∧ a ∉ y.1 := by
  have hc : ¬ Der (insert (neg a) (un d x.1)) .bot := by
    intro h'
    exact h (un_closed x.2 (.mp _ _ (.thm _ (.dne a)) (ded h')))
  obtain ⟨U, hU, hM⟩ := linden hc
  refine ⟨⟨U, hM⟩, (cr_dir d _ _).mpr ((Set.subset_insert _ _).trans hU), ?_⟩
  exact (hM.neg_iff a).mp (hU (Set.mem_insert _ _))

theorem truth (a : Fm) : ∀ x : W, Sat CR (fun n y => .atom n ∈ y.1) x a ↔ a ∈ x.1 := by
  induction a with
  | atom n => intro x; exact Iff.rfl
  | bot => intro x; exact ⟨fun h => h.elim, fun h => x.2.1 (.hyp _ h)⟩
  | imp a b i1 i2 =>
    intro x
    rw [x.2.imp_iff, ← i1, ← i2]; exact Iff.rfl
  | box d a ih =>
    intro x
    constructor
    · intro h
      by_contra hn
      obtain ⟨y, h1, h2⟩ := exist x hn
      exact h2 ((ih y).mp (h y h1))
    · intro h y hy
      exact (ih y).mpr ((cr_dir d x y).mp hy h)

theorem ser_can (d : Bool) (x : W) : ∃ y, Dir CR d x y := by
  have : Fm.box d .bot ∉ x.1 := by
    intro h
    have h1 := (x.2.imp_iff _ _).mp (x.2.thm' (.ser d .bot)) h
    exact (x.2.neg_iff _).mp h1 (un_closed x.2 (idd _ _))
  obtain ⟨y, hy, _⟩ := exist x this
  exact ⟨y, hy⟩

theorem split {d : Bool} {S U : Set Fm} (hS : MC S) (hU : MC U) {c : Fm}
    (h : Der (un d S ∪ un d U) c) : ∃ b, .box d b ∈ U ∧ .box d (.imp b c) ∈ S := by
  have htop : Fm.box d (neg .bot) ∈ U := un_closed hU (idd _ _)
  induction h with
  | thm c h => exact ⟨_, htop, un_closed hS (.mp _ _ (.thm _ (.k _ _)) (.thm _ h))⟩
  | hyp c h =>
    rcases h with h | h
    · exact ⟨_, htop, un_closed hS (.mp _ _ (.thm _ (.k _ _)) (.hyp _ h))⟩
    · exact ⟨c, h, un_closed hS (idd _ _)⟩
  | mp a b _ _ i1 i2 =>
    obtain ⟨p, hp, hp'⟩ := i1
    obtain ⟨q, hq, hq'⟩ := i2
    refine ⟨neg (.imp p (neg q)), un_closed hU ?_, un_closed hS ?_⟩
    · apply ded
      exact .mp _ _ (.mp _ _ top (wk (.hyp _ hp))) (wk (.hyp _ hq))
    · apply ded
      -- from the conjunction of p and q derive p and q, then b
      have hP : Der (insert (neg (.imp p (neg q))) (un d S)) p := by
        refine .mp _ _ (.thm _ (.dne _)) (ded ?_)
        refine .mp _ _ (wk top) (ded ?_)
        refine .mp _ _ (.thm _ (.dne _)) (ded ?_)
        exact .mp _ _ (wk (wk top)) (wk top)
      have hQ : Der (insert (neg (.imp p (neg q))) (un d S)) q := by
        refine .mp _ _ (.thm _ (.dne _)) (ded ?_)
        refine .mp _ _ (wk top) (ded ?_)
        exact wk top
      exact .mp _ _ (.mp _ _ (wk (.hyp _ hp')) hP) (.mp _ _ (wk (.hyp _ hq')) hQ)

theorem conf_can (d : Bool) (x y z : W) (hy : Dir CR d x y) (hz : Dir CR d x z) :
    ∃ w, Dir CR d y w ∧ Dir CR d z w := by
  have hc : ¬ Der (un d y.1 ∪ un d z.1) .bot := by
    intro h
    obtain ⟨b, h1, h2⟩ := split y.2 z.2 h
    rw [cr_dir] at hy hz
    have h3 : dia d (.box d (neg b)) ∈ x.1 := by
      refine (x.2.neg_iff _).mpr fun h => ?_
      exact (y.2.neg_iff _).mp (hy h) h2
    have h4 := (x.2.imp_iff _ _).mp (x.2.thm' (.dir d (neg b))) h3
    have h5 : dia d (neg b) ∈ z.1 := hz h4
    refine (z.2.neg_iff _).mp h5 (un_closed z.2 (ded ?_))
    exact .mp _ _ top (wk (.hyp _ h1))
  obtain ⟨U, hU, hM⟩ := linden hc
  exact ⟨⟨U, hM⟩, (cr_dir d _ _).mpr (Set.subset_union_left.trans hU),
    (cr_dir d _ _).mpr (Set.subset_union_right.trans hU)⟩

theorem good_can : GoodFrame CR := by
  refine ⟨fun x => ?_, fun x => ?_, ?_, ?_, ?_⟩
  · simpa [Dir] using ser_can true x
  · simpa [Dir] using ser_can false x
  · intro x y z h1 h2 a ha
    exact h2 (h1 ((x.2.imp_iff _ _).mp (x.2.thm' (.four true a)) ha))
  · intro x y z h1 h2
    simpa [Dir] using conf_can true x y z (by simpa [Dir] using h1) (by simpa [Dir] using h2)
  · intro x y z h1 h2
    simpa [Dir] using conf_can false x y z (by simpa [Dir] using h1) (by simpa [Dir] using h2)

theorem complete {a : Fm} (h : ∀ x : W, a ∈ x.1) : Pr a := by
  by_contra hn
  have hc : ¬ Der (insert (neg a) ∅) .bot := by
    intro h'
    exact hn (pr_of (.mp _ _ (.thm _ (.dne a)) (ded h')))
  obtain ⟨U, hU, hM⟩ := linden hc
  exact (hM.neg_iff a).mp (hU (Set.mem_insert _ _)) (h ⟨U, hM⟩)

end W4_mo_161032


namespace W4_mo_161032q

open OMA.S_mo_161032_c2

deriving instance Encodable for QFm

def lft (f : ℕ → ℕ) : ℕ → ℕ := cons 0 (fun n => f n + 1)

theorem ren_all (f) (a : QFm) : ren f (.all a) = .all (ren (lft f) a) := rfl

theorem ren_ren (a : QFm) : ∀ f g : ℕ → ℕ, ren g (ren f a) = ren (fun n => g (f n)) a := by
  induction a with
  | rel p l => intro f g; simp [ren]
  | bot => intro f g; rfl
  | imp a b i1 i2 => intro f g; simp only [ren, i1, i2]
  | box d a i => intro f g; simp only [ren, i]
  | all a i =>
    intro f g
    simp only [ren_all, i]
    congr 2
    funext n; cases n <;> rfl

theorem ren_id (a : QFm) : ∀ f : ℕ → ℕ, (∀ n, f n = n) → ren f a = a := by
  induction a with
  | rel p l => intro f h; simp [ren, show f = id from funext h]
  | bot => intro f h; rfl
  | imp a b i1 i2 => intro f h; simp only [ren, i1 f h, i2 f h]
  | box d a i => intro f h; simp only [ren, i f h]
  | all a i =>
    intro f h
    rw [ren_all, i]
    intro n; cases n with
    | zero => rfl
    | succ n => simp [lft, cons, h]

theorem up_inst (a : QFm) (x : ℕ) : ren (cons x id) (ren Nat.succ a) = a := by
  rw [ren_ren]; exact ren_id a _ fun n => rfl

def Bd : QFm → ℕ → Prop
  | .rel _ l, N => ∀ n ∈ l, n < N
  | .bot, _ => True
  | .imp a b, N => Bd a N ∧ Bd b N
  | .box _ a, N => Bd a N
  | .all a, N => Bd a (N + 1)

theorem bd_mono (a : QFm) : ∀ N M, N ≤ M → Bd a N → Bd a M := by
  induction a with
  | rel p l => intro N M h x n hn; exact (x n hn).trans_le h
  | bot => intro N M _ _; trivial
  | imp a b i1 i2 => intro N M h x; exact ⟨i1 N M h x.1, i2 N M h x.2⟩
  | box d a i => intro N M h x; exact i N M h x
  | all a i => intro N M h x; exact i (N + 1) (M + 1) (by omega) x

theorem bd_ex (a : QFm) : ∃ N, Bd a N := by
  induction a with
  | rel p l =>
    refine ⟨l.sum + 1, fun n hn => ?_⟩
    have := List.single_le_sum (fun _ _ => Nat.zero_le _) n hn
    omega
  | bot => exact ⟨0, trivial⟩
  | imp a b i1 i2 =>
    obtain ⟨N, h⟩ := i1
    obtain ⟨M, h'⟩ := i2
    exact ⟨max N M, bd_mono a _ _ (le_max_left _ _) h, bd_mono b _ _ (le_max_right _ _) h'⟩
  | box d a i => exact i
  | all a i =>
    obtain ⟨N, h⟩ := i
    exact ⟨N, bd_mono a _ _ (Nat.le_succ N) h⟩

theorem ren_congr (a : QFm) : ∀ N (f g : ℕ → ℕ), Bd a N → (∀ n < N, f n = g n) →
    ren f a = ren g a := by
  induction a with
  | rel p l =>
    intro N f g h x
    simp only [ren]
    congr 1
    exact List.map_congr_left fun n hn => x n (h n hn)
  | bot => intro N f g _ _; rfl
  | imp a b i1 i2 => intro N f g h x; simp only [ren, i1 N f g h.1 x, i2 N f g h.2 x]
  | box d a i => intro N f g h x; simp only [ren, i N f g h x]
  | all a i =>
    intro N f g h x
    rw [ren_all, ren_all, i (N + 1) (lft f) (lft g) h]
    intro n hn
    cases n with
    | zero => rfl
    | succ n => simp only [lft, cons]; rw [x n (by omega)]

theorem pr_ren {a : QFm} (h : QPr a) : ∀ f : ℕ → ℕ, QPr (ren f a) := by
  induction h with
  | k a b => intro f; exact .k _ _
  | s a b c => intro f; exact .s _ _ _
  | dne a => intro f; exact .dne _
  | dist d a b => intro f; exact .dist d _ _
  | conv d a => intro f; exact .conv d _
  | ser d a => intro f; exact .ser d _
  | four d a => intro f; exact .four d _
  | inst a x =>
    intro f
    have := QPr.inst (ren (lft f) a) (f x)
    rw [ren_ren] at this
    change QPr (.imp (.all (ren (lft f) a)) (ren f (ren (cons x id) a)))
    rw [ren_ren]
    convert this using 3
    funext n; cases n <;> rfl
  | barcan d a => intro f; exact .barcan d _
  | mp a b _ _ i1 i2 => intro f; exact .mp _ _ (i1 f) (i2 f)
  | nec d a _ i => intro f; exact .nec d _ (i f)
  | gen a b _ i =>
    intro f
    refine .gen _ _ ?_
    have := i (lft f)
    change QPr (.imp (ren (lft f) (ren Nat.succ a)) (ren (lft f) b)) at this
    rw [ren_ren] at this
    rw [ren_ren]
    exact this

theorem sat_ren {T D : Type} (R : T → T → Prop) (v : ℕ → List D → T → Prop) (a : QFm) :
    ∀ (f : ℕ → ℕ) (e : ℕ → D) (t : T), QSat R v e t (ren f a) ↔ QSat R v (fun n => e (f n)) t a := by
  induction a with
  | rel p l => intro f e t; simp [ren, QSat, Function.comp_def]
  | bot => intro f e t; exact Iff.rfl
  | imp a b i1 i2 => intro f e t; simp only [ren, QSat, i1, i2]
  | box d a i => intro f e t; simp only [ren, QSat, i]
  | all a i =>
    intro f e t
    simp only [ren, QSat, i]
    refine forall_congr' fun x => ?_
    have : (fun n => cons x e (cons 0 (fun n => f n + 1) n)) = cons x (fun n => e (f n)) := by
      funext n; cases n <;> rfl
    rw [this]

theorem sound {a : QFm} (h : QPr a) (T D : Type) (R : T → T → Prop) (h1 : ∀ t, ∃ u, R t u)
    (h2 : ∀ t, ∃ u, R u t) (h3 : ∀ t u w, R t u → R u w → R t w)
    (v : ℕ → List D → T → Prop) : ∀ (e : ℕ → D) (t : T), QSat R v e t a := by
  have hs : ∀ d t, ∃ u, Dir R d t u := by
    intro d t; cases d
    · simpa [Dir] using h2 t
    · simpa [Dir] using h1 t
  have ht : ∀ d t u w, Dir R d t u → Dir R d u w → Dir R d t w := by
    intro d t u w; cases d
    · simpa [Dir] using fun a b => h3 w u t b a
    · simpa [Dir] using h3 t u w
  induction h with
  | k a b => intro e t x _; exact x
  | s a b c => intro e t x y z; exact x z (y z)
  | dne a => intro e t x; exact Classical.byContradiction fun h => x h
  | dist d a b => intro e t x y u hu; exact x u hu (y u hu)
  | conv d a => intro e t x u hu y; exact y t (W4_mo_161032.dir_not hu) x
  | ser d a =>
    intro e t x y
    obtain ⟨u, hu⟩ := hs d t
    exact y u hu (x u hu)
  | four d a => intro e t x u hu w hw; exact x w (ht d t u w hu hw)
  | inst a x =>
    intro e t h
    rw [sat_ren]
    have := h (e x)
    convert this using 1
    funext n; cases n <;> rfl
  | barcan d a => intro e t h u hu x; exact h x u hu
  | mp a b _ _ ih1 ih2 => intro e t; exact ih1 e t (ih2 e t)
  | nec d a _ ih => intro e t u _; exact ih e u
  | gen a b _ ih =>
    intro e t h x
    apply ih (cons x e) t
    rw [sat_ren]
    exact h

/-- derivability from a set, without necessitation of the hypotheses -/
inductive Der (S : Set QFm) : QFm → Prop
  | thm (a : QFm) : QPr a → Der S a
  | hyp (a : QFm) : a ∈ S → Der S a
  | mp (a b : QFm) : Der S (.imp a b) → Der S a → Der S b

theorem mono {S S' : Set QFm} (h : S ⊆ S') {a : QFm} (x : Der S a) : Der S' a := by
  induction x with
  | thm a h => exact .thm a h
  | hyp a h' => exact .hyp a (h h')
  | mp a b _ _ i1 i2 => exact .mp a b i1 i2

theorem idd (S : Set QFm) (a : QFm) : Der S (.imp a a) :=
  .mp _ _ (.mp _ _ (.thm _ (.s a (.imp a a) a)) (.thm _ (.k _ _))) (.thm _ (.k a a))

theorem ded {S : Set QFm} {a b : QFm} (h : Der (insert a S) b) : Der S (.imp a b) := by
  induction h with
  | thm b h => exact .mp _ _ (.thm _ (.k _ _)) (.thm _ h)
  | hyp b h =>
    rcases h with h | h
    · rw [h]; exact idd S a
    · exact .mp _ _ (.thm _ (.k _ _)) (.hyp _ h)
  | mp b c _ _ i1 i2 => exact .mp _ _ (.mp _ _ (.thm _ (.s _ _ _)) i1) i2

theorem top {S : Set QFm} {a : QFm} : Der (insert a S) a := .hyp _ (Set.mem_insert _ _)

theorem wk {S : Set QFm} {a b : QFm} (h : Der S b) : Der (insert a S) b := mono (Set.subset_insert _ _) h

theorem pr_of {a : QFm} (h : Der ∅ a) : QPr a := by
  induction h with
  | thm a h => exact h
  | hyp a h => exact absurd h (Set.notMem_empty _)
  | mp a b _ _ i1 i2 => exact .mp a b i1 i2

/-- maximal consistent sets -/
def MC (S : Set QFm) : Prop := ¬ Der S .bot ∧ ∀ a, a ∈ S ∨ qneg a ∈ S

theorem MC.closed {S : Set QFm} (h : MC S) {a : QFm} (x : Der S a) : a ∈ S := by
  rcases h.2 a with h' | h'
  · exact h'
  · exact absurd (.mp _ _ (.hyp _ h') x) h.1

theorem MC.neg_iff {S : Set QFm} (h : MC S) (a : QFm) : qneg a ∈ S ↔ a ∉ S := by
  constructor
  · intro x y; exact h.1 (.mp _ _ (.hyp _ x) (.hyp _ y))
  · intro x; exact (h.2 a).resolve_left x

theorem MC.imp_iff {S : Set QFm} (h : MC S) (a b : QFm) : .imp a b ∈ S ↔ (a ∈ S → b ∈ S) := by
  constructor
  · intro x y; exact h.closed (.mp _ _ (.hyp _ x) (.hyp _ y))
  · intro x
    by_cases y : a ∈ S
    · exact h.closed (.mp _ _ (.thm _ (.k _ _)) (.hyp _ (x y)))
    · have z := (h.neg_iff a).mpr y
      apply h.closed
      apply ded
      refine .mp _ _ (.thm _ (.dne _)) ?_
      apply ded
      exact .mp _ _ (.hyp _ (Or.inr (Or.inr z))) (wk top)

theorem MC.thm' {S : Set QFm} (h : MC S) {a : QFm} (x : QPr a) : a ∈ S := h.closed (.thm _ x)

theorem chain_der {c : Set (Set QFm)} (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) {a : QFm}
    (h : Der (⋃₀ c) a) : ∃ S ∈ c, Der S a := by
  induction h with
  | thm a h => obtain ⟨S, hS⟩ := hne; exact ⟨S, hS, .thm a h⟩
  | hyp a h => obtain ⟨S, hS, h'⟩ := h; exact ⟨S, hS, .hyp a h'⟩
  | mp a b _ _ i1 i2 =>
    obtain ⟨S, hS, h1⟩ := i1
    obtain ⟨U, hU, h2⟩ := i2
    rcases hc.total hS hU with h | h
    · exact ⟨U, hU, .mp _ _ (mono h h1) h2⟩
    · exact ⟨S, hS, .mp _ _ h1 (mono h h2)⟩

theorem linden {S : Set QFm} (hS : ¬ Der S .bot) : ∃ U, S ⊆ U ∧ MC U := by
  obtain ⟨U, hSU, hU⟩ := zorn_subset_nonempty {U : Set QFm | ¬ Der U .bot}
    (fun c hc hch hne => ⟨⋃₀ c, fun h => by
      obtain ⟨W, hW, h'⟩ := chain_der hch hne h
      exact hc hW h', fun W hW => Set.subset_sUnion_of_mem hW⟩) S hS
  refine ⟨U, hSU, hU.prop, fun a => ?_⟩
  by_contra h
  push Not at h
  have h1 : Der (insert a U) .bot := by
    by_contra h'
    exact h.1 (hU.le_of_ge h' (Set.subset_insert _ _) (Set.mem_insert _ _))
  have h2 : Der (insert (qneg a) U) .bot := by
    by_contra h'
    exact h.2 (hU.le_of_ge h' (Set.subset_insert _ _) (Set.mem_insert _ _))
  exact hU.prop (.mp _ _ (ded h2) (ded h1))

/-- the formulas boxed in S -/
def un (d : Bool) (S : Set QFm) : Set QFm := {a | .box d a ∈ S}

theorem un_closed {d : Bool} {S : Set QFm} (h : MC S) {a : QFm} (x : Der (un d S) a) :
    .box d a ∈ S := by
  induction x with
  | thm a h' => exact h.thm' (.nec d a h')
  | hyp a h' => exact h'
  | mp a b _ _ i1 i2 =>
    exact h.closed (.mp _ _ (.mp _ _ (.thm _ (.dist d a b)) (.hyp _ i1)) (.hyp _ i2))

theorem un_conv {d : Bool} {S U : Set QFm} (hS : MC S) (hU : MC U) (h : un d S ⊆ U) :
    un (!d) U ⊆ S := by
  intro b hb
  by_contra hn
  have h1 := (hS.neg_iff b).mpr hn
  have h2 : .box d (qdia (!d) (qneg b)) ∈ S := (hS.imp_iff _ _).mp (hS.thm' (.conv d (qneg b))) h1
  have h3 : qdia (!d) (qneg b) ∈ U := h h2
  refine (hU.neg_iff _).mp h3 (un_closed hU ?_)
  apply ded
  exact .mp _ _ top (wk (.hyp _ hb))


/-- instances -/
abbrev sub (b : QFm) (n : ℕ) : QFm := ren (cons n id) b

def Om (S : Set QFm) : Prop := ∀ b, (∀ n, sub b n ∈ S) → .all b ∈ S

/-- the formula used in the Barcan step -/
def cf (g b : QFm) : QFm := .imp (ren Nat.succ g) (qneg (.imp b (ren Nat.succ (.all b))))

theorem cf_sub (g b : QFm) (n : ℕ) :
    sub (cf g b) n = .imp g (qneg (.imp (sub b n) (.all b))) := by
  change QFm.imp (ren _ (ren Nat.succ g)) (.imp (.imp (ren _ b) (ren _ (ren Nat.succ (.all b)))) .bot) = _
  rw [up_inst, up_inst]; rfl

theorem notimp {S : Set QFm} {p q : QFm} (h : Der S (qneg (.imp p q))) : Der S p ∧ Der S (qneg q) := by
  constructor
  · refine .mp _ _ (.thm _ (.dne _)) (ded ?_)
    refine .mp _ _ (wk h) (ded ?_)
    refine .mp _ _ (.thm _ (.dne _)) (ded ?_)
    exact .mp _ _ (wk (wk top)) (wk top)
  · refine ded (.mp _ _ (wk h) (ded ?_))
    exact wk top

def conj (g h : QFm) : QFm := qneg (.imp g (qneg h))

theorem conj_out {S : Set QFm} {g h : QFm} (x : Der S (conj g h)) : Der S g ∧ Der S h := by
  obtain ⟨h1, h2⟩ := notimp x
  exact ⟨h1, .mp _ _ (.thm _ (.dne _)) h2⟩

theorem conj_in {S : Set QFm} {g h : QFm} (x : Der S g) (y : Der S h) : Der S (conj g h) := by
  apply ded
  exact .mp _ _ (.mp _ _ top (wk x)) (wk y)

/-- if all c holds then g is refutable -/
theorem key (g b : QFm) : QPr (.imp (.all (cf g b)) (qneg g)) := by
  have h1 : QPr (.imp (conj g (.all (cf g b))) (.all b)) := by
    refine .gen _ _ (pr_of (ded ?_))
    have h2 : Der (insert (ren Nat.succ (conj g (.all (cf g b)))) ∅)
        (conj (ren Nat.succ g) (ren Nat.succ (.all (cf g b)))) := top
    obtain ⟨h3, h4⟩ := conj_out h2
    have h5 : QPr (.imp (ren Nat.succ (.all (cf g b))) (cf g b)) := by
      have := QPr.inst (ren (lft Nat.succ) (cf g b)) 0
      have e : ren (cons 0 id) (ren (lft Nat.succ) (cf g b)) = cf g b := by
        rw [ren_ren]; exact ren_id _ _ (fun n => by cases n <;> rfl)
      rw [e] at this
      exact this
    exact (notimp (.mp _ _ (.mp _ _ (.thm _ h5) h4) h3)).1
  refine pr_of (ded (ded ?_))
  have hg : Der (insert g (insert (.all (cf g b)) ∅)) g := top
  have ha : Der (insert g (insert (.all (cf g b)) ∅)) (.all (cf g b)) := wk top
  have h6 := Der.mp _ _ (.thm _ h1) (conj_in hg ha)
  have h7 := QPr.inst (cf g b) 0
  rw [show ren (cons 0 id) (cf g b) = _ from cf_sub g b 0] at h7
  exact .mp _ _ (notimp (.mp _ _ (.mp _ _ (.thm _ h7) ha) hg)).2 h6

/-- the property that allows the construction of witnesses over B -/
def Adm (B : Set QFm) : Prop :=
  ∀ g b, (∀ n, Der B (.imp g (qneg (.imp (sub b n) (.all b))))) → Der B (qneg g)

theorem adm_empty : Adm ∅ := by
  intro g b h
  obtain ⟨N1, h1⟩ := bd_ex g
  obtain ⟨N2, h2⟩ := bd_ex (.all b)
  have h1' := bd_mono g _ (max N1 N2) (le_max_left _ _) h1
  have h2' := bd_mono (.all b) _ (max N1 N2) (le_max_right _ _) h2
  generalize max N1 N2 = N at h1' h2'
  have h3 := pr_ren (pr_of (h N)) (fun n => if n = N then 0 else n + 1)
  have e1 : ren (fun n => if n = N then 0 else n + 1) g = ren Nat.succ g :=
    ren_congr g N _ _ h1' fun n hn => by simp [hn.ne]
  have e2 : ren (fun n => if n = N then 0 else n + 1) (.all b) = ren Nat.succ (.all b) :=
    ren_congr (.all b) N _ _ h2' fun n hn => by simp [hn.ne]
  have e3 : ren (fun n => if n = N then 0 else n + 1) (sub b N) = b := by
    rw [ren_ren]
    have : b = ren id b := (ren_id b _ fun n => rfl).symm
    conv_rhs => rw [this]
    refine ren_congr b (N + 1) _ _ h2' fun n hn => ?_
    cases n with
    | zero => simp [cons]
    | succ n => simp [cons, show n ≠ N by omega]
  have h4 : QPr (cf g b) := by
    change QPr (.imp (ren _ g) (.imp (.imp (ren _ (sub b N)) (ren _ (.all b))) .bot)) at h3
    rw [e1, e2, e3] at h3
    exact h3
  have h5 : QPr (.all (cf g b)) :=
    .mp _ _ (.gen (.imp .bot .bot) _ (.mp _ _ (.k _ _) h4)) (pr_of (idd ∅ .bot))
  exact .thm _ (.mp _ _ (key g b) h5)

theorem adm_un {d : Bool} {S : Set QFm} (hS : MC S) (hO : Om S) : Adm (un d S) := by
  intro g b h
  have h1 : .all (.box d (cf g b)) ∈ S := hO _ fun n => by
    change QFm.box d (sub (cf g b) n) ∈ S
    rw [cf_sub]; exact un_closed hS (h n)
  have h2 := (hS.imp_iff _ _).mp (hS.thm' (.barcan d (cf g b))) h1
  exact .mp _ _ (.thm _ (key g b)) (.hyp _ h2)

theorem step {B : Set QFm} (hB : Adm B) (g : {g : QFm // ¬ Der B (qneg g)}) (b : QFm) :
    ∃ g' : {g : QFm // ¬ Der B (qneg g)}, QPr (.imp g'.1 g.1) ∧
      ∃ n, QPr (.imp g'.1 (.imp (sub b n) (.all b))) := by
  by_contra hn
  push Not at hn
  apply g.2
  apply hB g.1 b
  intro n
  by_contra h
  have hc : ¬ Der B (qneg (conj g.1 (.imp (sub b n) (.all b)))) := by
    intro h'
    exact h (.mp _ _ (.thm _ (.dne _)) h')
  exact hn ⟨_, hc⟩ (pr_of (ded (conj_out top).1)) n (pr_of (ded (conj_out top).2))

theorem extend {B : Set QFm} (hB : Adm B) {g : QFm} (hg : ¬ Der B (qneg g)) :
    ∃ U, B ⊆ U ∧ g ∈ U ∧ MC U ∧ Om U := by
  choose F h1 h2 using step hB
  let nx : ℕ → {g : QFm // ¬ Der B (qneg g)} → {g : QFm // ¬ Der B (qneg g)} :=
    fun n x => match (Encodable.decode n : Option QFm) with
      | none => x
      | some b => F x b
  let G : ℕ → {g : QFm // ¬ Der B (qneg g)} := fun n => Nat.rec ⟨g, hg⟩ nx n
  have hG : ∀ n, G (n + 1) = nx n (G n) := fun n => rfl
  have hst : ∀ n, QPr (.imp (G (n + 1)).1 (G n).1) := by
    intro n
    rw [hG]
    change QPr (.imp (match (Encodable.decode n : Option QFm) with
      | none => G n
      | some b => F (G n) b).1 _)
    cases (Encodable.decode n : Option QFm) with
    | none => exact pr_of (idd _ _)
    | some b => exact h1 _ _
  have hle : ∀ n k, QPr (.imp (G (n + k)).1 (G n).1) := by
    intro n k
    induction k with
    | zero => exact pr_of (idd _ _)
    | succ k ih =>
      exact pr_of (ded (.mp _ _ (.thm _ ih) (.mp _ _ (.thm _ (hst (n + k))) top)))
  have hcomp : ∀ a, Der (B ∪ Set.range fun n => (G n).1) a → ∃ n, Der B (.imp (G n).1 a) := by
    intro a h
    induction h with
    | thm a h => exact ⟨0, ded (.thm _ h)⟩
    | hyp a h =>
      rcases h with h | ⟨n, rfl⟩
      · exact ⟨0, ded (wk (.hyp _ h))⟩
      · exact ⟨n, idd _ _⟩
    | mp a b _ _ i1 i2 =>
      obtain ⟨n, hn⟩ := i1
      obtain ⟨m, hm⟩ := i2
      refine ⟨n + m, ded ?_⟩
      have e1 : Der (insert (G (n + m)).1 B) (G n).1 := .mp _ _ (.thm _ (hle n m)) top
      have e2 : Der (insert (G (n + m)).1 B) (G m).1 := by
        have := hle m n
        rw [add_comm] at this
        exact .mp _ _ (.thm _ this) top
      exact .mp _ _ (.mp _ _ (wk hn) e1) (.mp _ _ (wk hm) e2)
  obtain ⟨U, hU, hM⟩ := linden (S := B ∪ Set.range fun n => (G n).1) (fun h => by
    obtain ⟨n, hn⟩ := hcomp _ h
    exact (G n).2 hn)
  refine ⟨U, Set.subset_union_left.trans hU, hU (Or.inr ⟨0, rfl⟩), hM, fun b hb => ?_⟩
  obtain ⟨m, hm⟩ := h2 (G (Encodable.encode b)) b
  have e : G (Encodable.encode b + 1) = F (G (Encodable.encode b)) b := by
    rw [hG]
    change (match (Encodable.decode (Encodable.encode b) : Option QFm) with
      | none => G (Encodable.encode b)
      | some b' => F (G (Encodable.encode b)) b') = _
    rw [Encodable.encodek]
  rw [← e] at hm
  have hmem : (G (Encodable.encode b + 1)).1 ∈ U := hU (Or.inr ⟨Encodable.encode b + 1, rfl⟩)
  exact (hM.imp_iff _ _).mp ((hM.imp_iff _ _).mp (hM.thm' hm) hmem) (hb m)

def W : Type := {S : Set QFm // MC S ∧ Om S}

def CR (x y : W) : Prop := un true x.1 ⊆ y.1

theorem cr_dir (d : Bool) (x y : W) : Dir CR d x y ↔ un d x.1 ⊆ y.1 := by
  cases d
  · simp only [Dir, Bool.false_eq_true, if_false]
    exact ⟨fun h => un_conv (d := true) y.2.1 x.2.1 h, fun h => un_conv (d := false) x.2.1 y.2.1 h⟩
  · simp [Dir, CR]

theorem exist {d : Bool} (x : W) {a : QFm} (h : .box d a ∉ x.1) :
    ∃ y : W, Dir CR d x y ∧ a ∉ y.1 := by
  have hc : ¬ Der (un d x.1) (qneg (qneg a)) := by
    intro h'
    exact h (un_closed x.2.1 (.mp _ _ (.thm _ (.dne a)) h'))
  obtain ⟨U, hU, hg, hM, hO⟩ := extend (adm_un x.2.1 x.2.2) hc
  exact ⟨⟨U, hM, hO⟩, (cr_dir d _ _).mpr hU, (hM.neg_iff a).mp hg⟩

theorem truth (a : QFm) : ∀ (e : ℕ → ℕ) (x : W),
    QSat CR (fun p l (y : W) => .rel p l ∈ y.1) e x a ↔ ren e a ∈ x.1 := by
  induction a with
  | rel p l => intro e x; exact Iff.rfl
  | bot => intro e x; exact ⟨fun h => h.elim, fun h => x.2.1.1 (.hyp _ h)⟩
  | imp a b i1 i2 =>
    intro e x
    change _ ↔ QFm.imp (ren e a) (ren e b) ∈ x.1
    rw [x.2.1.imp_iff, ← i1, ← i2]; exact Iff.rfl
  | box d a ih =>
    intro e x
    change _ ↔ QFm.box d (ren e a) ∈ x.1
    constructor
    · intro h
      by_contra hn
      obtain ⟨y, h1, h2⟩ := exist x hn
      exact h2 ((ih e y).mp (h y h1))
    · intro h y hy
      exact (ih e y).mpr ((cr_dir d x y).mp hy h)
  | all a ih =>
    intro e x
    have hs : ∀ n, sub (ren (lft e) a) n = ren (cons n e) a := by
      intro n
      change ren _ (ren _ a) = _
      rw [ren_ren]
      congr 1
      funext m; cases m <;> rfl
    change (∀ n : ℕ, QSat CR _ (cons n e) x a) ↔ QFm.all (ren (lft e) a) ∈ x.1
    constructor
    · intro h
      apply x.2.2
      intro n
      rw [hs]; exact (ih _ x).mp (h n)
    · intro h n
      rw [ih, ← hs]
      exact (x.2.1.imp_iff _ _).mp (x.2.1.thm' (.inst _ n)) h

theorem ser_can (d : Bool) (x : W) : ∃ y, Dir CR d x y := by
  have : QFm.box d .bot ∉ x.1 := by
    intro h
    have h1 := (x.2.1.imp_iff _ _).mp (x.2.1.thm' (.ser d .bot)) h
    exact (x.2.1.neg_iff _).mp h1 (un_closed x.2.1 (idd _ _))
  obtain ⟨y, hy, _⟩ := exist x this
  exact ⟨y, hy⟩

theorem complete {a : QFm} (h : ∀ x : W, a ∈ x.1) : QPr a := by
  by_contra hn
  have hc : ¬ Der ∅ (qneg (qneg a)) := by
    intro h'
    exact hn (pr_of (.mp _ _ (.thm _ (.dne a)) h'))
  obtain ⟨U, _, hg, hM, hO⟩ := extend adm_empty hc
  exact (hM.neg_iff a).mp hg (h ⟨U, hM, hO⟩)

end W4_mo_161032q

theorem OMA.solution : type_of% @OMA.S_mo_161032_c2.main := by
  refine ⟨fun a => ⟨?_, ?_⟩, fun a => ⟨?_, ?_⟩⟩
  · intro h T R hR v t
    exact W4_mo_161032.sound h T R hR v t
  · intro h
    exact W4_mo_161032.complete fun x =>
      (W4_mo_161032.truth a x).mp (h _ _ W4_mo_161032.good_can _ x)
  · intro h T D R h1 h2 h3 v e t
    exact W4_mo_161032q.sound h T D R h1 h2 h3 v e t
  · intro h
    refine W4_mo_161032q.complete fun x => ?_
    have := (W4_mo_161032q.truth a id x).mp (h _ _ W4_mo_161032q.CR
      (fun x => by simpa [OMA.S_mo_161032_c2.Dir] using W4_mo_161032q.ser_can true x)
      (fun x => by simpa [OMA.S_mo_161032_c2.Dir] using W4_mo_161032q.ser_can false x)
      (fun x y z h1 h2 a ha => h2 (h1 ((x.2.1.imp_iff _ _).mp
        (x.2.1.thm' (.four true a)) ha))) _ _ x)
    rwa [W4_mo_161032q.ren_id a id fun n => rfl] at this

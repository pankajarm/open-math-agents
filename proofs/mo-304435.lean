import OMAStatements.S_mo_304435
import Mathlib

open FirstOrder FirstOrder.Language Cardinal

namespace OMA_H_S

inductive Rel : ℕ → Type
  | U : ℕ → Rel 1
  | P : Rel 1
  | R : ℕ → Rel 2
  | F : ℕ → Rel 3

def L : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

def U (k : ℕ) : L.Relations 1 := Rel.U k
def P : L.Relations 1 := Rel.P
def R (k : ℕ) : L.Relations 2 := Rel.R k
def F (k : ℕ) : L.Relations 3 := Rel.F k

def v {m : ℕ} (i : Fin m) : L.Term (Empty ⊕ Fin m) := Term.var (Sum.inr i)

def tot (k : ℕ) : L.Sentence :=
  ((((U (k+1)).boundedFormula₁ (v 0)).imp (((U (k+1)).boundedFormula₁ (v 1)).imp
    ((R k).boundedFormula₂ (v 0) (v 1) ⊔ (Term.bdEqual (v 0) (v 1) ⊔ (R k).boundedFormula₂ (v 1) (v 0))))) :
    L.BoundedFormula Empty 2).all.all

def ex (k : ℕ) : L.Sentence :=
  ((((U (k+1)).boundedFormula₁ (v 0)).imp (((U (k+1)).boundedFormula₁ (v 1)).imp
    (((R k).boundedFormula₂ (v 1) (v 0)).imp
      (((U k).boundedFormula₁ (v 2) ⊓ (F k).boundedFormula ![v 0, v 1, v 2]).ex)))) :
    L.BoundedFormula Empty 2).all.all

def injs (k : ℕ) : L.Sentence :=
  ((((F k).boundedFormula ![v 0, v 1, v 3]).imp (((F k).boundedFormula ![v 0, v 2, v 3]).imp
    (Term.bdEqual (v 1) (v 2))) : L.BoundedFormula Empty 4)).all.all.all.all

def extl (k : ℕ) : L.Sentence :=
  ((((U (k+1)).boundedFormula₁ (v 0)).imp (((U (k+1)).boundedFormula₁ (v 1)).imp
    (((((U k).boundedFormula₁ (v 2)).imp (((R k).boundedFormula₂ (v 2) (v 0)).iff
        ((R k).boundedFormula₂ (v 2) (v 1)))).all).imp (Term.bdEqual (v 0) (v 1))))) :
    L.BoundedFormula Empty 2).all.all

def pdef (n : ℕ) : L.Sentence :=
  (((P.boundedFormula₁ (v 0)).iff ((U n).boundedFormula₁ (v 0))) : L.BoundedFormula Empty 1).all

def chain (l : ℕ → L.Sentence) : ℕ → L.Sentence
  | 0 => pdef 0 ⊔ ∼(pdef 0)
  | k+1 => chain l k ⊓ l k

def σ (n : ℕ) : L.Sentence := chain (fun k => tot k ⊓ (ex k ⊓ injs k)) n ⊓ pdef n
def β (n : ℕ) : L.Sentence := chain extl n ⊓ pdef n

lemma chain_real (A : Type) [L.Structure A] (l : ℕ → L.Sentence) (n : ℕ) :
    A ⊨ chain l n ↔ ∀ k < n, A ⊨ l k := by
  induction n with
  | zero =>
    simp only [chain, Sentence.Realize, Formula.realize_sup, Formula.realize_not]
    simp [em]
  | succ n ih =>
    have : A ⊨ chain l (n+1) ↔ A ⊨ chain l n ∧ A ⊨ l n := by
      simp only [chain, Sentence.Realize, Formula.realize_inf]
    rw [this, ih, Nat.forall_lt_succ_right]

variable (A : Type) [L.Structure A]

def u (k : ℕ) (a : A) : Prop := Structure.RelMap (U k) ![a]
def p (a : A) : Prop := Structure.RelMap P ![a]
def r (k : ℕ) (a b : A) : Prop := Structure.RelMap (R k) ![a, b]
def f (k : ℕ) (a b c : A) : Prop := Structure.RelMap (F k) ![a, b, c]

lemma vec3 (a b c : A) (w : Fin 3 → L.Term (Empty ⊕ Fin 4)) : True := trivial

lemma tot_real (k) : A ⊨ tot k ↔ ∀ a b, u A (k+1) a → u A (k+1) b → r A k a b ∨ a = b ∨ r A k b a := by
  simp [tot, Sentence.Realize, Formula.Realize, u, r, v, Fin.snoc]

lemma ex_real (k) : A ⊨ ex k ↔ ∀ a b, u A (k+1) a → u A (k+1) b → r A k b a → ∃ c, u A k c ∧ f A k a b c := by
  have e : ∀ x y z : A, (fun i => Term.realize (Sum.elim (default : Empty → A) (Fin.snoc (Fin.snoc (Fin.snoc default x) y) z))
      ((![v 0, v 1, v 2] : Fin 3 → L.Term (Empty ⊕ Fin 3)) i)) = ![x, y, z] := by
    intro x y z; funext i; fin_cases i <;> simp [v, Fin.snoc]
  simp [ex, Sentence.Realize, Formula.Realize, u, r, f, v, Fin.snoc, BoundedFormula.realize_rel]
  refine forall_congr' fun a => forall_congr' fun b => imp_congr_right fun _ => imp_congr_right fun _ =>
    imp_congr_right fun _ => exists_congr fun c => and_congr_right fun _ => ?_
  apply iff_of_eq; congr 1; funext i; fin_cases i <;> rfl

lemma injs_real (k) : A ⊨ injs k ↔ ∀ a b b' c, f A k a b c → f A k a b' c → b = b' := by
  simp [injs, Sentence.Realize, Formula.Realize, f, v, Fin.snoc, BoundedFormula.realize_rel]
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun b' => forall_congr' fun c => ?_
  refine imp_congr (iff_of_eq ?_) (imp_congr (iff_of_eq ?_) Iff.rfl)
  · congr 1; funext i; fin_cases i <;> rfl
  · congr 1; funext i; fin_cases i <;> rfl

lemma extl_real (k) : A ⊨ extl k ↔ ∀ a b, u A (k+1) a → u A (k+1) b → (∀ x, u A k x → (r A k x a ↔ r A k x b)) → a = b := by
  simp [extl, Sentence.Realize, Formula.Realize, u, r, v, Fin.snoc]

lemma pdef_real (n) : A ⊨ pdef n ↔ ∀ a, p A a ↔ u A n a := by
  simp [pdef, Sentence.Realize, Formula.Realize, u, p, v, Fin.snoc]

lemma and_real (a b : L.Sentence) : A ⊨ a ⊓ b ↔ A ⊨ a ∧ A ⊨ b := by
  simp only [Sentence.Realize, Formula.realize_inf]

lemma pcard (n) (h : A ⊨ pdef n) : #{a : A // p A a} = #{a : A // u A n a} :=
  Cardinal.mk_congr (Equiv.subtypeEquivRight ((pdef_real A n).1 h))

lemma boundS (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) (n) (h : A ⊨ σ n) (h0 : #{a : A // u A 0 a} = κ) :
    #{a : A // p A a} ≤ Order.succ^[n] κ := by
  rw [σ, and_real, chain_real] at h
  rw [pcard A n h.2]
  have : ∀ k ≤ n, #{a : A // u A k a} ≤ Order.succ^[k] κ := by
    intro k
    induction k with
    | zero => intro _; exact h0.le
    | succ k ih =>
      intro hk
      have hl := h.1 k (by omega)
      rw [and_real, and_real, tot_real, ex_real, injs_real] at hl
      obtain ⟨ht, he, hi⟩ := hl
      have ih := ih (by omega)
      set μ := Order.succ^[k] κ with hμ
      have hμi : ℵ₀ ≤ μ := le_trans hκ ((Function.id_le_iterate_of_id_le Order.le_succ k) κ)
      rw [Function.iterate_succ_apply', ← hμ]
      have pred : ∀ a, u A (k+1) a → #{b : A | u A (k+1) b ∧ r A k b a} ≤ μ := by
        intro a ha
        refine le_trans ?_ ih
        have g : ∀ b : {b : A | u A (k+1) b ∧ r A k b a}, ∃ c, u A k c ∧ f A k a b.1 c :=
          fun b => he a b.1 ha b.2.1 b.2.2
        choose g hg1 hg2 using g
        refine Cardinal.mk_le_of_injective (f := fun b => (⟨g b, hg1 b⟩ : {a : A // u A k a})) ?_
        intro b b' hbb
        have e : g b = g b' := congrArg Subtype.val hbb
        exact Subtype.ext (hi a b.1 b'.1 (g b) (hg2 b) (e ▸ hg2 b'))
      by_contra hc
      have hc : Order.succ μ < #{a : A | u A (k+1) a} := not_le.1 hc
      obtain ⟨S, hS, hSc⟩ := Cardinal.le_mk_iff_exists_subset.1 hc.le
      let D : Set A := S ∪ ⋃ a ∈ S, {b : A | u A (k+1) b ∧ r A k b a}
      have hμs : ℵ₀ ≤ Order.succ μ := le_trans hμi (Order.le_succ _)
      have hD : #D ≤ Order.succ μ := by
        refine le_trans (mk_union_le _ _) (add_le_of_le hμs hSc.le ?_)
        refine le_trans (mk_biUnion_le _ _) ?_
        refine mul_le_of_le hμs hSc.le (ciSup_le' fun a => ?_)
        exact le_trans (pred a.1 (hS a.2)) (Order.le_succ _)
      have : ¬ {a : A | u A (k+1) a} ⊆ D := fun hsub => absurd (le_trans (mk_le_mk_of_subset hsub) hD) (not_le.2 hc)
      obtain ⟨z, hz, hzD⟩ := Set.not_subset.1 this
      have sub : S ⊆ {b : A | u A (k+1) b ∧ r A k b z} := by
        intro y hy
        refine ⟨hS hy, ?_⟩
        rcases ht y z (hS hy) hz with h | h | h
        · exact h
        · exact absurd (Or.inl (h ▸ hy)) hzD
        · have : z ∈ D := by
            refine Or.inr ?_
            simp only [Set.mem_iUnion]
            exact ⟨y, hy, hz, h⟩
          exact absurd this hzD
      have := le_trans (mk_le_mk_of_subset sub) (pred z hz)
      rw [hSc] at this
      exact absurd this (not_le.2 (Order.lt_succ μ))
  exact this n le_rfl

lemma boundB (κ : Cardinal.{0}) (n) (h : A ⊨ β n) (h0 : #{a : A // u A 0 a} = κ) :
    #{a : A // p A a} ≤ (fun μ : Cardinal.{0} => 2 ^ μ)^[n] κ := by
  rw [β, and_real, chain_real] at h
  rw [pcard A n h.2]
  have : ∀ k ≤ n, #{a : A // u A k a} ≤ (fun μ : Cardinal.{0} => 2 ^ μ)^[k] κ := by
    intro k
    induction k with
    | zero => intro _; exact h0.le
    | succ k ih =>
      intro hk
      have hl := h.1 k (by omega)
      rw [extl_real] at hl
      rw [Function.iterate_succ_apply']
      refine le_trans ?_ (power_le_power_left two_ne_zero (ih (by omega)))
      rw [← mk_set]
      refine Cardinal.mk_le_of_injective (f := fun a : {a : A // u A (k+1) a} =>
        ({x : {a : A // u A k a} | r A k x.1 a.1} : Set _)) ?_
      intro a b hab
      apply Subtype.ext
      refine hl a.1 b.1 a.2 b.2 fun x hx => ?_
      exact Set.ext_iff.1 hab ⟨x, hx⟩
  exact this n le_rfl

lemma level (n : ℕ) (T : ℕ → Type) (k : ℕ) (hk : k < n+1) :
    #{a : Σ i : Fin (n+1), T i.val // a.1.val = k} = #(T k) := by
  symm
  refine Cardinal.mk_congr (Equiv.ofBijective (fun x => ⟨⟨⟨k, hk⟩, x⟩, rfl⟩) ⟨?_, ?_⟩)
  · intro x y h
    have := congrArg Subtype.val h
    simpa using this
  · rintro ⟨⟨⟨i, hi⟩, x⟩, h⟩
    dsimp at h
    subst h
    exact ⟨x, rfl⟩

def TS (κ : Cardinal.{0}) : ℕ → Type
  | 0 => κ.out
  | k+1 => (Order.succ #(TS κ k)).ord.ToType

def TB (κ : Cardinal.{0}) : ℕ → Type
  | 0 => κ.out
  | k+1 => Set (TB κ k)

lemma cS (κ : Cardinal.{0}) (k) : #(TS κ k) = Order.succ^[k] κ := by
  induction k with
  | zero => exact mk_out κ
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    show #((Order.succ #(TS κ k)).ord.ToType) = _
    rw [mk_toType, card_ord]

lemma cB (κ : Cardinal.{0}) (k) : #(TB κ k) = (fun μ : Cardinal.{0} => 2 ^ μ)^[k] κ := by
  induction k with
  | zero => exact mk_out κ
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    show #(Set (TB κ k)) = _
    rw [mk_set, ih]

lemma modS (κ : Cardinal.{0}) (n) : Order.succ^[n] κ ∈ OMA.S_mo_304435.Sizes P (U 0) (σ n) κ := by
  classical
  have emb : ∀ k (b : (Order.succ #(TS κ k)).ord.ToType), Nonempty (Set.Iio b ↪ TS κ k) := by
    intro k b
    have := Cardinal.mk_Iio_ord_toType b
    exact (Cardinal.le_def _ _).1 (Order.lt_succ_iff.1 this)
  let g := fun k b => Classical.choice (emb k b)
  let A := Σ i : Fin (n+1), TS κ i.val
  let lv : ∀ k (h : k < n+1), TS κ k → A := fun k h x => ⟨⟨k, h⟩, x⟩
  letI S : L.Structure A :=
    { funMap := fun h => Empty.elim h
      RelMap := fun {m} s => match m, s with
        | _, Rel.U k => fun w => (w 0).1.val = k
        | _, Rel.P => fun w => (w 0).1.val = n
        | _, Rel.R k => fun w => ∃ (h : k+1 < n+1) (x y : (Order.succ #(TS κ k)).ord.ToType),
            w 0 = lv (k+1) h x ∧ w 1 = lv (k+1) h y ∧ x < y
        | _, Rel.F k => fun w => ∃ (h : k+1 < n+1) (b a : (Order.succ #(TS κ k)).ord.ToType) (hab : a < b),
            w 0 = lv (k+1) h b ∧ w 1 = lv (k+1) h a ∧ w 2 = lv k (by omega) (g k b ⟨a, hab⟩) }
  have hu : ∀ k (a : A), u A k a ↔ a.1.val = k := fun k a => Iff.rfl
  have hp : ∀ (a : A), p A a ↔ a.1.val = n := fun a => Iff.rfl
  have hr : ∀ k (a b : A), r A k a b ↔ ∃ (h : k+1 < n+1) (x y : (Order.succ #(TS κ k)).ord.ToType),
      a = lv (k+1) h x ∧ b = lv (k+1) h y ∧ x < y := fun k a b => Iff.rfl
  have hf : ∀ k (c d e : A), f A k c d e ↔ ∃ (h : k+1 < n+1) (b a : (Order.succ #(TS κ k)).ord.ToType) (hab : a < b),
      c = lv (k+1) h b ∧ d = lv (k+1) h a ∧ e = lv k (by omega) (g k b ⟨a, hab⟩) := fun k c d e => Iff.rfl
  have inj : ∀ k h, Function.Injective (lv k h) := by
    intro k h x y e; exact eq_of_heq (Sigma.mk.inj e).2
  have rep : ∀ k (a : A), a.1.val = k+1 → ∃ (h : k+1 < n+1) (x : (Order.succ #(TS κ k)).ord.ToType), a = lv (k+1) h x := by
    rintro k ⟨⟨i, hi⟩, x⟩ h
    dsimp at h
    subst h
    exact ⟨hi, x, rfl⟩
  refine ⟨A, S, ?_, ?_, ?_⟩
  · rw [σ, and_real, chain_real, pdef_real]
    refine ⟨fun k hk => ?_, fun a => Iff.rfl⟩
    rw [and_real, and_real, tot_real, ex_real, injs_real]
    refine ⟨?_, ?_, ?_⟩
    · intro a b ha hb
      obtain ⟨h, x, rfl⟩ := rep k a ha
      obtain ⟨_, y, rfl⟩ := rep k b hb
      rcases lt_trichotomy x y with l | l | l
      · exact Or.inl ((hr _ _ _).2 ⟨h, x, y, rfl, rfl, l⟩)
      · exact Or.inr (Or.inl (by rw [l]))
      · exact Or.inr (Or.inr ((hr _ _ _).2 ⟨h, y, x, rfl, rfl, l⟩))
    · intro a b _ _ hba
      obtain ⟨h, x, y, e1, e2, l⟩ := (hr _ _ _).1 hba
      exact ⟨lv k (by omega) (g k y ⟨x, l⟩), rfl, (hf _ _ _ _).2 ⟨h, y, x, l, e2, e1, rfl⟩⟩
    · intro a b b' c h1 h2
      obtain ⟨h, y, x, l, e1, e2, e3⟩ := (hf _ _ _ _).1 h1
      obtain ⟨_, y', x', l', e1', e2', e3'⟩ := (hf _ _ _ _).1 h2
      have : y = y' := inj _ _ (e1.symm.trans e1')
      subst this
      have := (g k y).injective (inj _ _ (e3.symm.trans e3'))
      have : x = x' := congrArg Subtype.val this
      rw [e2, e2', this]
  · exact (level n (TS κ) 0 (by omega)).trans (mk_out κ)
  · exact (level n (TS κ) n (by omega)).trans (cS κ n)

lemma modB (κ : Cardinal.{0}) (n) : (fun μ : Cardinal.{0} => 2 ^ μ)^[n] κ ∈ OMA.S_mo_304435.Sizes P (U 0) (β n) κ := by
  let A := Σ i : Fin (n+1), TB κ i.val
  let lv : ∀ k (h : k < n+1), TB κ k → A := fun k h x => ⟨⟨k, h⟩, x⟩
  letI S : L.Structure A :=
    { funMap := fun h => Empty.elim h
      RelMap := fun {m} s => match m, s with
        | _, Rel.U k => fun w => (w 0).1.val = k
        | _, Rel.P => fun w => (w 0).1.val = n
        | _, Rel.R k => fun w => ∃ (h : k+1 < n+1) (x : TB κ k) (y : Set (TB κ k)),
            w 0 = lv k (by omega) x ∧ w 1 = lv (k+1) h y ∧ x ∈ y
        | _, Rel.F _ => fun _ => False }
  have hr : ∀ k (a b : A), r A k a b ↔ ∃ (h : k+1 < n+1) (x : TB κ k) (y : Set (TB κ k)),
      a = lv k (by omega) x ∧ b = lv (k+1) h y ∧ x ∈ y := fun k a b => Iff.rfl
  have inj : ∀ k h, Function.Injective (lv k h) := by
    intro k h x y e; exact eq_of_heq (Sigma.mk.inj e).2
  have rep : ∀ k (a : A), a.1.val = k+1 → ∃ (h : k+1 < n+1) (x : Set (TB κ k)), a = lv (k+1) h x := by
    rintro k ⟨⟨i, hi⟩, x⟩ h
    dsimp at h
    subst h
    exact ⟨hi, x, rfl⟩
  refine ⟨A, S, ?_, ?_, ?_⟩
  · rw [β, and_real, chain_real, pdef_real]
    refine ⟨fun k hk => ?_, fun a => Iff.rfl⟩
    rw [extl_real]
    intro a b ha hb hab
    obtain ⟨h, x, rfl⟩ := rep k a ha
    obtain ⟨_, y, rfl⟩ := rep k b hb
    have key : ∀ (z : TB κ k) (s : Set (TB κ k)), r A k (lv k (by omega) z) (lv (k+1) h s) ↔ z ∈ s := by
      intro z s
      rw [hr]
      constructor
      · rintro ⟨_, z', s', e1, e2, m⟩
        rw [inj _ _ e1, inj _ _ e2]; exact m
      · intro m; exact ⟨h, z, s, rfl, rfl, m⟩
    have : x = y := by
      ext z
      rw [← key z x, ← key z y]
      exact hab _ rfl
    rw [this]
  · exact (level n (TB κ) 0 (by omega)).trans (mk_out κ)
  · exact (level n (TB κ) n (by omega)).trans (cB κ n)

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_304435.main := by
  have hS : ∀ n κ, ℵ₀ ≤ κ → IsGreatest (OMA.S_mo_304435.Sizes OMA_H_S.P (OMA_H_S.U 0) (OMA_H_S.σ n) κ) (Order.succ^[n] κ) := by
    intro n κ hκ
    refine ⟨OMA_H_S.modS κ n, ?_⟩
    rintro μ ⟨A, i, h, h0, rfl⟩
    exact OMA_H_S.boundS A κ hκ n h h0
  have hB : ∀ n κ, ℵ₀ ≤ κ → IsGreatest (OMA.S_mo_304435.Sizes OMA_H_S.P (OMA_H_S.U 0) (OMA_H_S.β n) κ) ((fun μ : Cardinal.{0} => 2 ^ μ)^[n] κ) := by
    intro n κ _
    refine ⟨OMA_H_S.modB κ n, ?_⟩
    rintro μ ⟨A, i, h, h0, rfl⟩
    exact OMA_H_S.boundB A κ n h h0
  have m1 : ∀ κ : Cardinal.{0}, StrictMono (fun n => Order.succ^[n] κ) := fun κ =>
    strictMono_nat_of_lt_succ fun n => by
      simp only [Function.iterate_succ_apply']; exact Order.lt_succ _
  have m2 : ∀ κ : Cardinal.{0}, StrictMono (fun n => (fun μ : Cardinal.{0} => 2 ^ μ)^[n] κ) := fun κ =>
    strictMono_nat_of_lt_succ fun n => by
      simp only [Function.iterate_succ_apply']; exact cantor _
  have le : ∀ k (μ : Cardinal.{0}), Order.succ^[k] μ ≤ (fun μ : Cardinal.{0} => 2 ^ μ)^[k] μ := by
    intro k μ
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact le_trans (Order.succ_le_succ ih) (Order.succ_le_of_lt (cantor _))
  refine ⟨OMA_H_S.L, OMA_H_S.P, OMA_H_S.U 0, OMA_H_S.σ, OMA_H_S.β, hS, hB, ?_, ?_, ?_⟩
  · intro m n
    constructor
    · intro h
      have := h ℵ₀ le_rfl
      rw [OMA.S_mo_304435.twoCard, OMA.S_mo_304435.twoCard, (hS m _ le_rfl).csSup_eq, (hS n _ le_rfl).csSup_eq] at this
      exact (m1 ℵ₀).injective this
    · rintro rfl κ _; rfl
  · intro m n
    constructor
    · intro h
      have := h ℵ₀ le_rfl
      rw [OMA.S_mo_304435.twoCard, OMA.S_mo_304435.twoCard, (hB m _ le_rfl).csSup_eq, (hB n _ le_rfl).csSup_eq] at this
      exact (m2 ℵ₀).injective this
    · rintro rfl κ _; rfl
  · intro n hn
    have e : OMA.S_mo_304435.SameFunction OMA_H_S.P (OMA_H_S.U 0) (OMA_H_S.σ n) (OMA_H_S.β n) ↔
        ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → Order.succ^[n] κ = (fun μ : Cardinal.{0} => 2 ^ μ)^[n] κ := by
      refine forall_congr' fun κ => imp_congr_right fun hκ => ?_
      rw [OMA.S_mo_304435.twoCard, OMA.S_mo_304435.twoCard, (hS n _ hκ).csSup_eq, (hB n _ hκ).csSup_eq]
    rw [e]
    constructor
    · intro h κ hκ
      refine le_antisymm (not_lt.1 fun hc => ?_) (Order.succ_le_of_lt (cantor _))
      obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
      have sm : StrictMono (Order.succ : Cardinal.{0} → Cardinal.{0}) := Order.succ_strictMono
      have h1 := sm.iterate k hc
      have h2 := le k (2 ^ κ)
      have h3 := h κ hκ
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h3
      exact absurd (lt_of_lt_of_le h1 h2) (by rw [← h3]; exact lt_irrefl _)
    · intro h κ hκ
      clear hn e
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [Function.iterate_succ_apply']
        have ih' : Order.succ^[n] κ = (fun μ : Cardinal.{0} => 2 ^ μ)^[n] κ := ih
        rw [← ih']
        exact (h _ (le_trans hκ ((Function.id_le_iterate_of_id_le Order.le_succ n) κ))).symm

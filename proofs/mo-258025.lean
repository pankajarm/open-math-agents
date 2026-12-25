import OMAStatements.S_mo_258025
import Mathlib

namespace OMA_H_S
open OMA.S_mo_258025 FirstOrder Language Ordinal

variable {α : Type} {n : ℕ}

def m (t u : setLang.Term (α ⊕ Fin n)) : setLang.BoundedFormula α n :=
  Relations.boundedFormula₂ (L := setLang) MemSymb.mem t u

@[simp] theorem realize_m {X : Set ZFSet.{0}} (t u : setLang.Term (α ⊕ Fin n)) (v : α → X) (xs : Fin n → X) :
    (m t u).Realize v xs ↔ (t.realize (Sum.elim v xs)).1 ∈ (u.realize (Sum.elim v xs)).1 := by
  simp only [m, BoundedFormula.realize_rel₂]
  rfl

def P (X : Set ZFSet.{0}) (p x y : X) : Prop :=
  (∀ w : X, w.1 ∈ p.1 → (∀ z : X, z.1 ∈ w.1 ↔ z = x) ∨ (∀ z : X, z.1 ∈ w.1 ↔ z = x ∨ z = y)) ∧
  (∃ w : X, w.1 ∈ p.1 ∧ ∀ z : X, z.1 ∈ w.1 ↔ z = x) ∧
  (∃ w : X, w.1 ∈ p.1 ∧ ∀ z : X, z.1 ∈ w.1 ↔ z = x ∨ z = y)

theorem P_iff {X : Set ZFSet.{0}} (hX : TransClass X) (p x y : X) : P X p x y ↔ p.1 = ZFSet.pair x.1 y.1 := by
  have S : ∀ w : X, (∀ z : X, z.1 ∈ w.1 ↔ z = x) ↔ w.1 = {x.1} := by
    intro w
    constructor
    · intro h
      ext z
      rw [ZFSet.mem_singleton]
      constructor
      · intro hz
        exact congrArg Subtype.val ((h ⟨z, hX _ w.2 _ hz⟩).1 hz)
      · rintro rfl
        exact (h x).2 rfl
    · intro h z
      rw [h, ZFSet.mem_singleton, Subtype.ext_iff]
  have D : ∀ w : X, (∀ z : X, z.1 ∈ w.1 ↔ z = x ∨ z = y) ↔ w.1 = {x.1, y.1} := by
    intro w
    constructor
    · intro h
      ext z
      rw [ZFSet.mem_pair]
      constructor
      · intro hz
        rcases (h ⟨z, hX _ w.2 _ hz⟩).1 hz with e | e
        · exact Or.inl (congrArg Subtype.val e)
        · exact Or.inr (congrArg Subtype.val e)
      · rintro (rfl | rfl)
        · exact (h x).2 (Or.inl rfl)
        · exact (h y).2 (Or.inr rfl)
    · intro h z
      rw [h, ZFSet.mem_pair, Subtype.ext_iff, Subtype.ext_iff]
  unfold P
  simp only [S, D]
  have hp : ∀ w, w ∈ ZFSet.pair x.1 y.1 ↔ w = {x.1} ∨ w = {x.1, y.1} := by
    intro w
    simp [ZFSet.pair]
  constructor
  · rintro ⟨h1, ⟨a, ha, ea⟩, ⟨b, hb, eb⟩⟩
    ext w
    rw [hp]
    constructor
    · intro hw
      exact h1 ⟨w, hX _ p.2 _ hw⟩ hw
    · rintro (rfl | rfl)
      · rwa [ea] at ha
      · rwa [eb] at hb
  · intro e
    have a1 : ({x.1} : ZFSet) ∈ p.1 := by rw [e, hp]; exact Or.inl rfl
    have a2 : ({x.1, y.1} : ZFSet) ∈ p.1 := by rw [e, hp]; exact Or.inr rfl
    refine ⟨fun w hw => ?_, ⟨⟨_, hX _ p.2 _ a1⟩, a1, rfl⟩, ⟨⟨_, hX _ p.2 _ a2⟩, a2, rfl⟩⟩
    rw [e, hp] at hw
    exact hw

abbrev V (k : Fin n) : setLang.Term (α ⊕ Fin n) := Term.var (Sum.inr k)
abbrev F (a : α) : setLang.Term (α ⊕ Fin n) := Term.var (Sum.inl a)

def sg (w x z : Fin n) : setLang.BoundedFormula α (n) := (m (V z) (V w)).iff (Term.bdEqual (V z) (V x))

def pf (p x y : setLang.Term (α ⊕ Fin 0)) : setLang.Formula α := ⊤

def pairF : setLang.Formula (Fin 3) :=
  (∀' ((m (V 0) (F 0)) ⟹ ((∀' ((m (V 1) (V 0)).iff (Term.bdEqual (V 1) (F 1)))) ⊔
      (∀' ((m (V 1) (V 0)).iff (Term.bdEqual (V 1) (F 1) ⊔ Term.bdEqual (V 1) (F 2))))))) ⊓
  ((∃' ((m (V 0) (F 0)) ⊓ (∀' ((m (V 1) (V 0)).iff (Term.bdEqual (V 1) (F 1)))))) ⊓
  (∃' ((m (V 0) (F 0)) ⊓ (∀' ((m (V 1) (V 0)).iff (Term.bdEqual (V 1) (F 1) ⊔ Term.bdEqual (V 1) (F 2)))))))

theorem pairF_iff {X : Set ZFSet.{0}} (v : Fin 3 → X) : pairF.Realize v ↔ P X (v 0) (v 1) (v 2) := by
  simp [pairF, P, Formula.Realize, Fin.snoc]

def funF : setLang.Formula (Fin 1) :=
  ∀' ∀' ∀' ∀' ∀' ((m (V 3) (F 0)) ⟹ (BoundedFormula.relabel (![Sum.inr 3, Sum.inr 0, Sum.inr 1] : Fin 3 → Fin 1 ⊕ Fin 5) (pairF : setLang.BoundedFormula (Fin 3) 0)) ⟹
    (m (V 4) (F 0)) ⟹ (BoundedFormula.relabel (![Sum.inr 4, Sum.inr 0, Sum.inr 2] : Fin 3 → Fin 1 ⊕ Fin 5) (pairF : setLang.BoundedFormula (Fin 3) 0)) ⟹ Term.bdEqual (V 1) (V 2))

def Fun (X : Set ZFSet.{0}) (f : X) : Prop :=
  ∀ x y y' p q : X, p.1 ∈ f.1 → P X p x y → q.1 ∈ f.1 → P X q x y' → y = y'

theorem funF_iff {X : Set ZFSet.{0}} (v : Fin 1 → X) : funF.Realize v ↔ Fun X (v 0) := by
  have key : ∀ (g : Fin 3 → Fin 1 ⊕ Fin 5) (xs : Fin 5 → X),
      (BoundedFormula.relabel g (pairF : setLang.BoundedFormula (Fin 3) 0) : setLang.BoundedFormula (Fin 1) 5).Realize v xs ↔
        P X (Sum.elim v xs (g 0)) (Sum.elim v xs (g 1)) (Sum.elim v xs (g 2)) := by
    intro g xs
    rw [BoundedFormula.realize_relabel]
    have : (xs ∘ Fin.natAdd 5 : Fin 0 → X) = default := Subsingleton.elim _ _
    rw [this]
    have h2 : (xs ∘ Fin.castAdd 0 : Fin 5 → X) = xs := by
      funext i; rfl
    rw [h2]
    exact pairF_iff _
  unfold funF Fun Formula.Realize
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp]
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun y' => forall_congr' fun p => forall_congr' fun q => ?_
  erw [key, key]
  simp [Fin.snoc, BoundedFormula.Realize]

def trF : setLang.Formula (Fin 1) := ∀' ((m (V 0) (F 0)) ⟹ ∀' ((m (V 1) (V 0)) ⟹ (m (V 1) (F 0))))

theorem trF_iff {X : Set ZFSet.{0}} (v : Fin 1 → X) : trF.Realize v ↔
    ∀ y : X, y.1 ∈ (v 0).1 → ∀ z : X, z.1 ∈ y.1 → z.1 ∈ (v 0).1 := by
  simp [trF, Formula.Realize, Fin.snoc]

theorem rk (a b : Ordinal.{0}) : (ZFSet.pair a.toZFSet b.toZFSet).rank = Order.succ (Order.succ (max a b)) := by
  have e : ∀ x y : Ordinal.{0}, max (Order.succ x) (Order.succ y) = Order.succ (max x y) :=
    fun x y => (Order.succ_mono.map_max).symm
  simp only [ZFSet.pair, ZFSet.rank_pair, ZFSet.rank_singleton, Ordinal.rank_toZFSet, e, max_self]
  rw [max_eq_right]
  exact le_max_left a b

theorem step (N : Set ZFSet.{0}) (hN : TransClass N) (K : EmbClass N) (d : Ordinal.{0})
    (hd : Order.IsSuccLimit d) (f : N) (hf : IsFun N d f) (k : Ordinal.{0}) (hk : k < d)
    (hs : StrongFor N K d f k) : Witness N K f k := by
  have big : ∀ a b : Ordinal.{0}, a < d → b < d → ∃ n < d, a < n ∧ b < n ∧
      (ZFSet.pair a.toZFSet b.toZFSet).rank < n := by
    intro a b ha hb
    refine ⟨Order.succ (Order.succ (Order.succ (max a b))),
      hd.succ_lt (hd.succ_lt (hd.succ_lt (max_lt ha hb))), ?_, ?_, ?_⟩
    · exact (le_max_left a b).trans_lt ((Order.lt_succ _).trans ((Order.lt_succ _).trans (Order.lt_succ _)))
    · exact (le_max_right a b).trans_lt ((Order.lt_succ _).trans ((Order.lt_succ _).trans (Order.lt_succ _)))
    · rw [rk]; exact Order.lt_succ _
  have mem : ∀ a b : Ordinal.{0}, ZFSet.pair a.toZFSet b.toZFSet ∈ f.1 → a < d ∧ b < d := by
    intro a b h
    obtain ⟨a', ha, b', hb, e⟩ := hf.1 _ h
    obtain ⟨e1, e2⟩ := ZFSet.pair_inj.1 e
    rw [Ordinal.toZFSet_injective e1, Ordinal.toZFSet_injective e2]
    exact ⟨ha, hb⟩
  have inN : ∀ a b : Ordinal.{0}, ZFSet.pair a.toZFSet b.toZFSet ∈ f.1 →
      ZFSet.pair a.toZFSet b.toZFSet ∈ N ∧ a.toZFSet ∈ N ∧ b.toZFSet ∈ N := by
    intro a b h
    have h1 := hN _ f.2 _ h
    have h2 : ({a.toZFSet, b.toZFSet} : ZFSet) ∈ N := hN _ h1 _ (by simp [ZFSet.pair])
    exact ⟨h1, hN _ h2 _ (by simp), hN _ h2 _ (by simp)⟩
  have funN : Fun N f := by
    intro x y y' p q hp hP hq hQ
    rw [P_iff hN] at hP hQ
    rw [hP] at hp
    rw [hQ] at hq
    obtain ⟨a, ha, b, _, e⟩ := hf.1 _ hp
    obtain ⟨a', _, b', _, e'⟩ := hf.1 _ hq
    obtain ⟨e1, e2⟩ := ZFSet.pair_inj.1 e
    obtain ⟨e3, e4⟩ := ZFSet.pair_inj.1 e'
    have : a' = a := Ordinal.toZFSet_injective (e3.symm.trans e1)
    subst this
    rw [e1, e2] at hp
    rw [e3, e4] at hq
    have := (hf.2 a' ha).unique hp hq
    exact Subtype.ext (by rw [e2, e4, this])
  have funM : ∀ (M : Set ZFSet.{0}) (j : N ↪ₑ[setLang] M), Fun M (j f) := by
    intro M j
    have h := (j.map_formula funF (fun _ => f)).2 ((funF_iff _).2 funN)
    exact (funF_iff _).1 h
  have uniq : ∀ (M : Set ZFSet.{0}) (j : N ↪ₑ[setLang] M), TransClass M → ∀ x y y' : ZFSet,
      ZFSet.pair x y ∈ (j f).1 → ZFSet.pair x y' ∈ (j f).1 → y = y' := by
    intro M j hM x y y' h h'
    have q : ∀ x y : ZFSet, ZFSet.pair x y ∈ (j f).1 → ZFSet.pair x y ∈ M ∧ x ∈ M ∧ y ∈ M := by
      intro x y h
      have h1 := hM _ (j f).2 _ h
      have h2 : ({x, y} : ZFSet) ∈ M := hM _ h1 _ (by simp [ZFSet.pair])
      exact ⟨h1, hM _ h2 _ (by simp), hM _ h2 _ (by simp)⟩
    obtain ⟨p1, px, py⟩ := q _ _ h
    obtain ⟨p2, _, py'⟩ := q _ _ h'
    have := funM M j ⟨x, px⟩ ⟨y, py⟩ ⟨y', py'⟩ ⟨_, p1⟩ ⟨_, p2⟩ h ((P_iff hM _ _ _).2 rfl) h'
      ((P_iff hM _ _ _).2 rfl)
    exact congrArg Subtype.val this
  refine ⟨?_, ?_⟩
  · intro a hak b hab
    obtain ⟨ha, hb⟩ := mem a b hab
    obtain ⟨n, hn, _, hbn, hr⟩ := big a b ha hb
    obtain ⟨M, j, _, hM, hc, ⟨hkN, hjk⟩, hA, _⟩ := hs n hn
    obtain ⟨hpN, haN, hbN⟩ := inN a b hab
    have h1 : ZFSet.pair a.toZFSet b.toZFSet ∈ (j f).1 := (hA _ hr).2 hab
    have hP : P N ⟨_, hpN⟩ ⟨_, haN⟩ ⟨_, hbN⟩ := (P_iff hN _ _ _).2 rfl
    have hP' : P M (j ⟨_, hpN⟩) (j ⟨_, haN⟩) (j ⟨_, hbN⟩) := by
      have e : ∀ v : Fin 3 → N, pairF.Realize (j ∘ v) ↔ pairF.Realize v := fun v => j.map_formula pairF v
      have := (e ![⟨_, hpN⟩, ⟨_, haN⟩, ⟨_, hbN⟩]).2 ((pairF_iff _).2 hP)
      exact (pairF_iff _).1 this
    rw [P_iff hM] at hP'
    have h2 : (j ⟨_, hpN⟩).1 ∈ (j f).1 := by
      have := (j.map_rel MemSymb.mem ![⟨_, hpN⟩, f]).2 hab
      exact this
    rw [hP', hc.2 a hak haN] at h2
    have hjb : (j ⟨_, hbN⟩).1 = b.toZFSet := uniq M j hM _ _ _ h2 h1
    have tk : trF.Realize (fun _ : Fin 1 => (⟨_, hkN⟩ : N)) := by
      rw [trF_iff]
      intro y hy z hz
      change z.1 ∈ k.toZFSet
      change y.1 ∈ k.toZFSet at hy
      obtain ⟨c, hc, ec⟩ := Ordinal.mem_toZFSet_iff.1 hy
      rw [← ec] at hz
      obtain ⟨g, hg, eg⟩ := Ordinal.mem_toZFSet_iff.1 hz
      exact Ordinal.mem_toZFSet_iff.2 ⟨g, hg.trans hc, eg⟩
    have tk' := (trF_iff _).1 ((j.map_formula trF _).2 tk)
    have hnM : n.toZFSet ∈ M := hM _ (j ⟨_, hkN⟩).2 _ hjk
    have hbn' : b.toZFSet ∈ n.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.2 hbn
    have h3 : (j ⟨_, hbN⟩).1 ∈ (j ⟨_, hkN⟩).1 := by
      rw [hjb]
      exact tk' ⟨_, hnM⟩ hjk ⟨_, hM _ hnM _ hbn'⟩ hbn'
    have h4 : b.toZFSet ∈ k.toZFSet :=
      (j.map_rel MemSymb.mem ![⟨_, hbN⟩, ⟨_, hkN⟩]).1 h3
    exact Ordinal.toZFSet_mem_toZFSet_iff.1 h4
  · obtain ⟨c, hc, _⟩ := hf.2 k hk
    obtain ⟨_, hcd⟩ := mem k c hc
    obtain ⟨n, hn, _, hcn, hr⟩ := big k c hk hcd
    obtain ⟨M, j, hK, hM, hcr, _, hA, hV⟩ := hs n hn
    have h1 : ZFSet.pair k.toZFSet c.toZFSet ∈ (j f).1 := (hA _ hr).2 hc
    refine ⟨M, j, hK, hM, hcr, c, fun y => ⟨fun h => uniq M j hM _ _ _ h h1, fun h => h ▸ h1⟩, ?_⟩
    intro x hx hxr
    exact hV x hx (hxr.trans hcn)

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_258025.main := by
  intro N hN K d hd
  refine ⟨fun f hf k hk hs => OMA_H_S.step N hN K d hd f hf k hk hs, fun hW f hf => ?_⟩
  have : ∀ x ∈ f.1, x.rank < d := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hf.1 x hx
    rw [OMA_H_S.rk]
    exact hd.succ_lt (hd.succ_lt (max_lt ha hb))
  obtain ⟨k, hk, hs⟩ := hW f this
  exact ⟨k, hk, OMA_H_S.step N hN K d hd f hf k hk hs⟩

import OMAStatements.S_mo_268813
import Mathlib

namespace OMA_H_S
open FirstOrder ZFSet OMA.S_mo_268813 Language

variable {α β : Ordinal.{0}}

theorem down (a : Lev α) {z : ZFSet.{0}} (h : z ∈ a.1) : z ∈ vonNeumann α :=
  (isTransitive_vonNeumann α).mem_trans h a.2

def m {k n : ℕ} (x y : Language.graph.Term (Fin k ⊕ Fin n)) : Language.graph.BoundedFormula (Fin k) n :=
  Language.adj.boundedFormula₂ x y

theorem rm {k n : ℕ} (x y : Language.graph.Term (Fin k ⊕ Fin n)) (v : Fin k → Lev α) (xs : Fin n → Lev α) :
    (m x y).Realize v xs ↔ (x.realize (Sum.elim v xs)).1 ∈ (y.realize (Sum.elim v xs)).1 := by
  unfold m
  rw [BoundedFormula.realize_rel₂]
  rfl

def fsub : Language.graph.Formula (Fin 2) :=
  ∀' (m (&0) (Term.var (Sum.inl 0)) ⟹ m (&0) (Term.var (Sum.inl 1)))

theorem rsub (a b : Lev α) : fsub.Realize ![a, b] ↔ a.1 ⊆ b.1 := by
  unfold fsub Formula.Realize
  simp [rm, Fin.snoc]
  constructor
  · intro h z hz
    exact h ⟨z, down a hz⟩ hz
  · intro h z hz
    exact h hz

theorem jsub (j : Lev α ↪ₑ[Language.graph] Lev β) (a b : Lev α) : (j a).1 ⊆ (j b).1 ↔ a.1 ⊆ b.1 := by
  have h := j.map_formula fsub ![a, b]
  have e : (j ∘ ![a, b]) = ![j a, j b] := by
    funext i; fin_cases i <;> rfl
  rw [e, rsub, rsub] at h
  exact h

def fup : Language.graph.Formula (Fin 3) :=
  ∀' (m (&0) (Term.var (Sum.inl 2)) ⇔
    ((&0 =' Term.var (Sum.inl 0)) ⊔ (&0 =' Term.var (Sum.inl 1))))

theorem rup (a b c : Lev α) : fup.Realize ![a, b, c] ↔ c.1 = {a.1, b.1} := by
  unfold fup Formula.Realize
  simp [rm, Fin.snoc]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_pair]
    constructor
    · intro hz
      rcases (h ⟨z, down c hz⟩).1 hz with e | e
      · exact Or.inl (congrArg Subtype.val e)
      · exact Or.inr (congrArg Subtype.val e)
    · rintro (e | e)
      · rw [e]; exact (h a).2 (Or.inl rfl)
      · rw [e]; exact (h b).2 (Or.inr rfl)
  · intro h z
    rw [h, ZFSet.mem_pair]
    exact or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm

theorem jup (j : Lev α ↪ₑ[Language.graph] Lev β) (a b c : Lev α) (h : c.1 = {a.1, b.1}) :
    (j c).1 = {(j a).1, (j b).1} := by
  have h' := j.map_formula fup ![a, b, c]
  have e : (j ∘ ![a, b, c]) = ![j a, j b, j c] := by
    funext i; fin_cases i <;> rfl
  rw [e, rup, rup] at h'
  exact h'.2 h

theorem jsing (j : Lev α ↪ₑ[Language.graph] Lev β) (a c : Lev α) (h : c.1 = {a.1}) :
    (j c).1 = {(j a).1} := by
  have := jup j a a c (by rw [h]; simp)
  rw [this]; simp

theorem jpair (j : Lev α ↪ₑ[Language.graph] Lev β) (a b c : Lev α) (h : c.1 = ZFSet.pair a.1 b.1) :
    (j c).1 = ZFSet.pair (j a).1 (j b).1 := by
  have h1 : ({a.1} : ZFSet) ∈ c.1 := by rw [h]; simp [ZFSet.pair]
  have h2 : ({a.1, b.1} : ZFSet) ∈ c.1 := by rw [h]; simp [ZFSet.pair]
  let s : Lev α := ⟨{a.1}, down c h1⟩
  let d : Lev α := ⟨{a.1, b.1}, down c h2⟩
  have := jup j s d c h
  rw [this, jsing j a s rfl, jup j a b d rfl]
  rfl

theorem jmem (j : Lev α ↪ₑ[Language.graph] Lev β) (a b : Lev α) (h : a.1 ∈ b.1) : (j a).1 ∈ (j b).1 := by
  have := (j.toEmbedding.map_rel Language.adj ![a, b]).2 h
  exact this

def funq : Language.graph.Formula (Fin 2) :=
  ∀' ∀' (m (&0) (Term.var (Sum.inl 0)) ⟹ (m (Term.var (Sum.inl 1)) (&0) ⟹
    (m (&1) (Term.var (Sum.inl 0)) ⟹ (m (Term.var (Sum.inl 1)) (&1) ⟹ (&0 =' &1)))))

theorem rq (B s : Lev α) : funq.Realize ![B, s] ↔
    ∀ p q, p ∈ B.1 → s.1 ∈ p → q ∈ B.1 → s.1 ∈ q → p = q := by
  unfold funq Formula.Realize
  simp [rm, Fin.snoc]
  constructor
  · intro h p q hp hs hq hs'
    exact congrArg Subtype.val (h ⟨p, down B hp⟩ ⟨q, down B hq⟩ hp hs hq hs')
  · intro h p q hp hs hq hs'
    exact Subtype.ext (h _ _ hp hs hq hs')

theorem juniq (j : Lev α ↪ₑ[Language.graph] Lev β) (B s : Lev α)
    (h : ∀ p q, p ∈ B.1 → s.1 ∈ p → q ∈ B.1 → s.1 ∈ q → p = q) :
    ∀ p q, p ∈ (j B).1 → (j s).1 ∈ p → q ∈ (j B).1 → (j s).1 ∈ q → p = q := by
  have h' := j.map_formula funq ![B, s]
  have e : (j ∘ ![B, s]) = ![j B, j s] := by
    funext i; fin_cases i <;> rfl
  rw [e, rq, rq] at h'
  exact h'.2 h

theorem fixV (j : Lev α ↪ₑ[Language.graph] Lev β) (l κ : Ordinal.{0}) (f : ZFSet.{0})
    (hc : IsCut l j f) (hf : IsExtMap l f) (hk : IsCrit f κ) (hκ : κ < l) (hl : l < α)
    (x : Lev α) (hx : x.1 ∈ vonNeumann κ) : (j x).1 = x.1 := by
  have fix : ∀ y : Lev α, y.1 ∈ vonNeumann κ → (j y).1 ∩ vonNeumann l = y.1 := by
    intro y hy
    have hyl : y.1 ∈ vonNeumann (l + 1) :=
      vonNeumann_subset_of_le (le_of_lt (lt_of_lt_of_le hκ (le_of_lt (lt_add_one l)))) hy
    have hsub : y.1 ⊆ vonNeumann l := by
      rw [mem_vonNeumann] at hy
      exact subset_vonNeumann.2 (le_of_lt (hy.trans hκ))
    exact (hf.1.2 _ hyl).unique (hc y hsub) (hk.1 _ hy)
  have hr : x.1.rank < κ := mem_vonNeumann.1 hx
  have hV : vonNeumann x.1.rank ∈ vonNeumann κ := by
    rw [mem_vonNeumann, rank_vonNeumann]; exact hr
  have hVα : vonNeumann x.1.rank ∈ vonNeumann α := by
    rw [mem_vonNeumann, rank_vonNeumann]; exact hr.trans (hκ.trans hl)
  let V : Lev α := ⟨_, hVα⟩
  have hfix := fix V hV
  have htr : ∀ y ∈ (j V).1, y ⊆ (j V).1 := by
    intro y hy
    let y' : Lev β := ⟨y, down (j V) hy⟩
    have h : fsub.Realize ![V, V] := (rsub V V).2 (subset_refl _)
    have key : ∀ v : Lev α, (∀ z ∈ v.1, z ⊆ v.1) → ∀ w : Lev β, w.1 ∈ (j v).1 → w.1 ⊆ (j v).1 := by
      intro v hv w hw
      let φ : Language.graph.Formula (Fin 1) :=
        ∀' (m (&0) (Term.var (Sum.inl 0)) ⟹ ∀' (m (&1) (&0) ⟹ m (&1) (Term.var (Sum.inl 0))))
      have rφ : ∀ (γ : Ordinal.{0}) (u : Lev γ), φ.Realize ![u] ↔ ∀ z ∈ u.1, z ⊆ u.1 := by
        intro γ u
        unfold φ Formula.Realize
        simp [rm, Fin.snoc]
        constructor
        · intro h z hz t ht
          have hz' := down u hz
          exact h ⟨z, hz'⟩ hz ⟨t, down (⟨z, hz'⟩ : Lev γ) ht⟩ ht
        · intro h z hz t ht
          exact h _ hz ht
      have h' := j.map_formula φ ![v]
      have e : (j ∘ ![v]) = ![j v] := by
        funext i; fin_cases i; rfl
      rw [e, rφ, rφ] at h'
      exact h'.2 hv w.1 hw
    exact key V (fun z hz => (isTransitive_vonNeumann _).subset_of_mem hz) y' hy
  have hsubl : (j V).1 ⊆ vonNeumann l := by
    by_contra hn
    have hne : ∃ y, y ∈ (j V).1 ∧ y ∉ vonNeumann l := by
      by_contra h
      exact hn (fun y hy => by_contra fun h' => h ⟨y, hy, h'⟩)
    have : ∀ y : ZFSet.{0}, y ∈ (j V).1 → y ∈ vonNeumann l := by
      intro y
      induction y using ZFSet.inductionOn with
      | _ y ih =>
        intro hy
        have : y ⊆ vonNeumann x.1.rank := by
          intro z hz
          have h1 := ih z hz (htr y hy hz)
          have h2 : z ∈ (j V).1 ∩ vonNeumann l := ZFSet.mem_inter.2 ⟨htr y hy hz, h1⟩
          rw [hfix] at h2
          exact h2
        rw [mem_vonNeumann]
        exact lt_of_le_of_lt (subset_vonNeumann.1 this) (hr.trans hκ)
    obtain ⟨y, hy, h⟩ := hne
    exact h (this y hy)
  have hxV : x.1 ⊆ V.1 := subset_vonNeumann.2 le_rfl
  have h1 : (j x).1 ⊆ vonNeumann l := fun z hz => hsubl ((jsub j x V).2 hxV hz)
  have h2 := fix x hx
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    rw [← h2]; exact ZFSet.mem_inter.2 ⟨hz, h1 hz⟩
  · intro hz
    rw [← h2] at hz; exact (ZFSet.mem_inter.1 hz).1

end OMA_H_S

open FirstOrder ZFSet OMA.S_mo_268813 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_268813.main := by
  intro n f κ l h
  have one : PhiTwo n f l → ∀ i j, i < j → ∀ A ⊆ vonNeumann (κ i), ∀ B, pair A B ∈ f i →
      pair B B ∈ f j := by
    intro h2 i j hij A hA B hAB
    let α := max (l + 1) ((f i).rank + 1)
    have hl : l < α := lt_of_lt_of_le (lt_add_one l) (le_max_left _ _)
    have hF : f i ∈ vonNeumann α := by
      rw [mem_vonNeumann]; exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    obtain ⟨β, k, hk⟩ := (h.ext j).2 α hl
    let F : Lev α := ⟨f i, hF⟩
    have hp : pair A B ∈ F.1 := hAB
    let P : Lev α := ⟨pair A B, down F hp⟩
    have hd : ({A, B} : ZFSet) ∈ P.1 := by simp [P, ZFSet.pair]
    let D : Lev α := ⟨{A, B}, down P hd⟩
    have hAm : A ∈ D.1 := by simp [D]
    have hBm : B ∈ D.1 := by simp [D]
    let a : Lev α := ⟨A, down D hAm⟩
    let b : Lev α := ⟨B, down D hBm⟩
    have hAκ : A ∈ vonNeumann (κ j) := by
      rw [mem_vonNeumann]
      exact lt_of_le_of_lt (subset_vonNeumann.1 hA) (h.mono hij)
    have ha : (k a).1 = A := fixV k l (κ j) (f j) hk (h.ext j) (h.crit j) (h.lt j) hl a hAκ
    have hPk := jmem k P F hp
    rw [jpair k a b P rfl, ha] at hPk
    have h3 := h2 i j hij α β k hl hk F rfl A (hA.trans (vonNeumann_subset_of_le (h.lt i).le)) _ hPk
    have hpr := (h.ext i).1.1 hAB
    rw [ZFSet.pair_mem_prod] at hpr
    have hBl : B ⊆ vonNeumann l := by
      have := hpr.2
      rw [mem_vonNeumann, ← Order.succ_eq_add_one, Order.lt_succ_iff] at this
      exact subset_vonNeumann.2 this
    have h4 : (k b).1 ∩ vonNeumann l = B := ((h.ext i).1.2 A hpr.1).unique h3 hAB
    have h5 := hk b hBl
    rw [h4] at h5
    exact h5
  refine ⟨one, ?_, ?_⟩
  · intro i j hij ⟨ℓ, hℓ, B, hB, huniq⟩ h2
    have hBB := one h2 i j hij ℓ hℓ B hB
    let α := max (l + 1) ((f j).rank + 1)
    have hl : l < α := lt_of_lt_of_le (lt_add_one l) (le_max_left _ _)
    obtain ⟨β, k, hk⟩ := (h.ext j).2 α hl
    have hpr := (h.ext j).1.1 hBB
    rw [ZFSet.pair_mem_prod] at hpr
    have hBl : B ⊆ vonNeumann l := by
      have := hpr.2
      rw [mem_vonNeumann, ← Order.succ_eq_add_one, Order.lt_succ_iff] at this
      exact subset_vonNeumann.2 this
    have hBα : B ∈ vonNeumann α := by
      rw [mem_vonNeumann]
      exact lt_of_le_of_lt (subset_vonNeumann.1 hBl) hl
    let b : Lev α := ⟨B, hBα⟩
    have hfixB : (k b).1 ∩ vonNeumann l = B :=
      ((h.ext j).1.2 B hpr.1).unique (hk b hBl) hBB
    have hp0 : pair (κ i).toZFSet (κ j).toZFSet ∈ B ∧ {(κ i).toZFSet} ∈ pair (κ i).toZFSet (κ j).toZFSet :=
      (huniq _).2 rfl
    let P : Lev α := ⟨_, down b hp0.1⟩
    let s : Lev α := ⟨_, down P hp0.2⟩
    have hci : (κ i).toZFSet ∈ s.1 := by simp [s]
    let ci : Lev α := ⟨_, down s hci⟩
    have hd : ({(κ i).toZFSet, (κ j).toZFSet} : ZFSet) ∈ P.1 := by simp [P, ZFSet.pair]
    let D : Lev α := ⟨_, down P hd⟩
    have hcj : (κ j).toZFSet ∈ D.1 := by simp [D]
    let cj : Lev α := ⟨_, down D hcj⟩
    have hiκ : ci.1 ∈ vonNeumann (κ j) := by
      rw [mem_vonNeumann]
      simp only [ci, Ordinal.rank_toZFSet]
      exact h.mono hij
    have hci' : (k ci).1 = ci.1 :=
      fixV k l (κ j) (f j) hk (h.ext j) (h.crit j) (h.lt j) hl ci hiκ
    have hs : (k s).1 = s.1 := by
      rw [jsing k ci s rfl, hci']
    have m1 : P.1 ∈ (k b).1 := by
      have : P.1 ∈ (k b).1 ∩ vonNeumann l := by rw [hfixB]; exact hp0.1
      exact (ZFSet.mem_inter.1 this).1
    have m2 := jmem k P b hp0.1
    have e2 : (k P).1 = pair ci.1 (k cj).1 := by
      rw [jpair k ci cj P rfl, hci']
    have hu : ∀ p q, p ∈ b.1 → s.1 ∈ p → q ∈ b.1 → s.1 ∈ q → p = q := by
      intro p q hp hsp hq hsq
      rw [(huniq p).1 ⟨hp, hsp⟩, (huniq q).1 ⟨hq, hsq⟩]
    have hsP : s.1 ∈ (k P).1 := by
      rw [e2]; simp [s, ci, ZFSet.pair]
    have := juniq k b s hu (k P).1 P.1 m2 (by rw [hs]; exact hsP) m1 (by rw [hs]; exact hp0.2)
    rw [e2] at this
    have e3 : (k cj).1 = (κ j).toZFSet := (ZFSet.pair_inj.1 this).2
    have hsubj : (κ j).toZFSet ⊆ vonNeumann l := by
      apply subset_vonNeumann.2
      rw [Ordinal.rank_toZFSet]; exact (h.lt j).le
    have h6 := hk cj hsubj
    rw [e3] at h6
    have e4 : (κ j).toZFSet ∩ vonNeumann l = (κ j).toZFSet := by
      apply ZFSet.ext
      intro z
      rw [ZFSet.mem_inter]
      exact ⟨fun h => h.1, fun h => ⟨h, hsubj h⟩⟩
    rw [e4] at h6
    exact (h.crit j).2 h6
  · intro hn i j hij
    have h1 := i.2
    have h2 := j.2
    have h3 : i.1 < j.1 := hij
    omega

import OMAStatements.S_mo_489366
import Mathlib
namespace OMA_H_S
open OMA.S_mo_489366 FirstOrder Cardinal Ordinal

abbrev H := {x : ZFSet.{0} // HereditarilyCountable x}
abbrev Code := Set (ℕ × ℕ) × Set ℕ × ℕ

lemma hcode : ∃ h : H → Code, Function.Injective h := by
  classical
  have key : ∀ x : H, ∃ c : Code, ∃ t : ZFSet.{0}, t.IsTransitive ∧ ∃ (hx : x.1 ∈ t) (e : {y | y ∈ t} → ℕ),
      Function.Injective e ∧ c.1 = {q | ∃ a b : {y | y ∈ t}, a.1 ∈ b.1 ∧ e a = q.1 ∧ e b = q.2} ∧
      c.2.1 = Set.range e ∧ c.2.2 = e ⟨x.1, hx⟩ := by
    intro x
    obtain ⟨t, ht, hx, hc⟩ := x.2
    have := hc.to_subtype
    obtain ⟨e, he⟩ := Countable.exists_injective_nat {y | y ∈ t}
    exact ⟨⟨_, _, _⟩, t, ht, hx, e, he, rfl, rfl, rfl⟩
  choose h hh using key
  refine ⟨h, fun x x' hxx => ?_⟩
  obtain ⟨t, ht, hx, e, he, h1, h2, h3⟩ := hh x
  obtain ⟨t', ht', hx', e', he', h1', h2', h3'⟩ := hh x'
  rw [hxx] at h1 h2 h3
  have R := h1.symm.trans h1'
  have main : ∀ a : ZFSet.{0}, ∀ (ha : a ∈ t) (a' : ZFSet.{0}) (ha' : a' ∈ t'), e ⟨a, ha⟩ = e' ⟨a', ha'⟩ → a = a' := by
    intro a
    induction a using ZFSet.inductionOn with
    | _ a ih =>
      intro ha a' ha' heq
      ext b
      constructor
      · intro hb
        have hbt : b ∈ t := ht.mem_trans hb ha
        have : (e ⟨b, hbt⟩, e ⟨a, ha⟩) ∈ {q : ℕ × ℕ | ∃ a b : {y | y ∈ t}, a.1 ∈ b.1 ∧ e a = q.1 ∧ e b = q.2} :=
          ⟨⟨b, hbt⟩, ⟨a, ha⟩, hb, rfl, rfl⟩
        rw [R] at this
        obtain ⟨u, v, huv, hu, hv⟩ := this
        have : v = ⟨a', ha'⟩ := he' (hv.trans heq)
        subst this
        have := ih b hb hbt u.1 u.2 hu.symm
        rw [this]; exact huv
      · intro hb
        have hbt : b ∈ t' := ht'.mem_trans hb ha'
        have : (e' ⟨b, hbt⟩, e' ⟨a', ha'⟩) ∈ {q : ℕ × ℕ | ∃ a b : {y | y ∈ t'}, a.1 ∈ b.1 ∧ e' a = q.1 ∧ e' b = q.2} :=
          ⟨⟨b, hbt⟩, ⟨a', ha'⟩, hb, rfl, rfl⟩
        rw [← R] at this
        obtain ⟨u, v, huv, hu, hv⟩ := this
        have : v = ⟨a, ha⟩ := he (hv.trans heq.symm)
        subst this
        have := ih u.1 huv u.2 b hbt hu
        rw [← this]; exact huv
  exact Subtype.ext (main x.1 hx x'.1 hx' (h3.symm.trans h3'))

instance : Countable (Σ i, setLang.Relations i) := by
  have : Function.Injective (fun s : Σ i, setLang.Relations i => s.1) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    cases a; cases b; rfl
  exact this.countable
instance : Countable (Σ i, setLang.Functions i) := by
  have : IsEmpty (Σ i, setLang.Functions i) := ⟨fun s => Empty.elim s.2⟩
  infer_instance

instance : Countable setLang.Symbols :=
  inferInstanceAs (Countable ((Σ i, setLang.Functions i) ⊕ (Σ i, setLang.Relations i)))

lemma fcount (α : Type) [Countable α] : Countable (setLang.Formula α) := by
  exact (sigma_mk_injective (i := 0) (β := fun n => setLang.BoundedFormula α n)).countable

lemma trans_LR (x y : ZFSet.{0}) (hx : x ∈ LR) (hy : y ∈ x) : y ∈ LR := by
  obtain ⟨a, ha⟩ := hx
  rw [Level] at ha
  rcases ha with ha | ⟨b, _, hb⟩
  · refine ⟨0, ?_⟩
    rw [Level]
    exact Or.inl ((ZFSet.isTransitive_vonNeumann _).mem_trans hy ha)
  · obtain ⟨n, φ, p, h⟩ := hb
    obtain ⟨hyb, _⟩ := (h y).1 hy
    exact ⟨b, hyb⟩

lemma hcpair (a b : Ordinal.{0}) (ha : a < ω_ 1) (hb : b < ω_ 1) :
    HereditarilyCountable (ZFSet.pair a.toZFSet b.toZFSet) := by
  set o := Order.succ (max a b) with ho
  have ho1 : o < ω_ 1 := (isSuccLimit_omega 1).succ_lt (max_lt ha hb)
  have hao : a.toZFSet ∈ o.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.2 (Order.lt_succ_of_le (le_max_left _ _))
  have hbo : b.toZFSet ∈ o.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.2 (Order.lt_succ_of_le (le_max_right _ _))
  have ht : o.toZFSet.IsTransitive := (ZFSet.isOrdinal_toZFSet o).isTransitive
  have hc : {y | y ∈ o.toZFSet}.Countable := by
    have h1 : (Set.Iio o).Countable := by
      rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0, ← Order.lt_succ_iff, Cardinal.succ_aleph0, ← Cardinal.lt_ord, Cardinal.ord_aleph]
      exact ho1
    refine (h1.image Ordinal.toZFSet).mono fun y hy => ?_
    obtain ⟨c, hc, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hy
    exact ⟨c, hc, rfl⟩
  refine ⟨insert (ZFSet.pair a.toZFSet b.toZFSet) (insert {a.toZFSet} (insert {a.toZFSet, b.toZFSet} o.toZFSet)), ?_, ?_, ?_⟩
  · intro y hy z hz
    simp only [ZFSet.mem_insert_iff] at hy ⊢
    rcases hy with rfl | rfl | rfl | hy
    · simp only [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · rw [ZFSet.mem_singleton] at hz; subst hz; exact Or.inr (Or.inr (Or.inr hao))
    · rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr hao))
      · exact Or.inr (Or.inr (Or.inr hbo))
    · exact Or.inr (Or.inr (Or.inr (ht.mem_trans hz hy)))
  · exact ZFSet.mem_insert _ _
  · refine (((hc.insert {a.toZFSet, b.toZFSet}).insert {a.toZFSet}).insert (ZFSet.pair a.toZFSet b.toZFSet)).mono fun y hy => ?_
    simpa only [Set.mem_insert_iff, Set.mem_setOf_eq, ZFSet.mem_insert_iff] using hy

lemma diag (hs : SharpOfReals) (hch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ f : Set.Iio (ω_ 1 : Ordinal.{0}) → Ordinal.{0}, (∀ a, f a < ω_ 1) ∧
      ∀ g ∈ LR, IsFun g → ∃ b, ∀ a ∈ Agree f g, a ≤ b := by
  classical
  obtain ⟨I, _, hind, hdef⟩ := hs
  obtain ⟨h, hh⟩ := hcode
  have enc : ∀ m n : ℕ, ∃ e : setLang.Formula (Fin (m+1) ⊕ Fin n) → ℕ, Function.Injective e := by
    intro m n
    have := fcount (Fin (m+1) ⊕ Fin n)
    exact Countable.exists_injective_nat _
  choose e he using enc
  have hcard : #(List Code) = 𝔠 := by
    have : #Code = 𝔠 := by
      simp [Code, Cardinal.mk_prod, Cardinal.two_power_aleph0, Cardinal.continuum_mul_self, Cardinal.continuum_mul_aleph0]
    rw [Cardinal.mk_list_eq_mk, this]
  have hT : #(ℕ × ℕ × ℕ × List Code) = ℵ₁ := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, hcard, Cardinal.mk_nat, Cardinal.aleph0_mul_continuum]
    exact hch
  have hj : ∃ j : ℕ × ℕ × ℕ × List Code → Set.Iio (ω_ 1 : Ordinal.{0}), Function.Injective j := by
    have : Cardinal.lift.{1} #(ℕ × ℕ × ℕ × List Code) ≤ Cardinal.lift.{0} #(Set.Iio (ω_ 1 : Ordinal.{0})) := by
      rw [hT, Cardinal.mk_Iio_ordinal, Ordinal.card_omega]
      simp
    obtain ⟨j⟩ := Cardinal.lift_mk_le'.1 this
    exact ⟨j, j.injective⟩
  obtain ⟨j, hj⟩ := hj
  let D := Σ m : ℕ, Σ n : ℕ, setLang.Formula (Fin (m+1) ⊕ Fin n) × (Fin m → H)
  let c : D → ℕ × ℕ × ℕ × List Code := fun d => (d.1, d.2.1, e d.1 d.2.1 d.2.2.1, List.ofFn fun k => h (d.2.2.2 k))
  have hc : Function.Injective c := by
    rintro ⟨m, n, φ, p⟩ ⟨m', n', φ', p'⟩ hq
    simp only [c, Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl, h1, h2⟩ := hq
    have := he _ _ h1
    subst this
    have : p = p' := funext fun k => hh (congrFun (List.ofFn_injective h2) k)
    subst this
    rfl
  let P : ZFSet.{0} → D → Prop := fun g d =>
    ∃ (p : Fin d.1 → LR) (i : Fin d.2.1 → LR) (a : Fin d.2.1 → Ordinal.{0}), (∀ k, (p k).1 = (d.2.2.2 k).1) ∧
      StrictMono a ∧ (∀ k, a k ∈ I ∧ (i k).1 = (a k).toZFSet) ∧
      ∀ z : LR, z.1 ∈ g ↔ d.2.2.1.Realize (Sum.elim (Fin.cons z p) i)
  have hP : ∀ g ∈ LR, ∃ d, P g d := by
    intro g hg
    obtain ⟨m, n, φ, p, i, a, hp, ha, hi, hz⟩ := hdef g hg
    exact ⟨⟨m, n, φ, fun k => ⟨(p k).1, hp k⟩⟩, p, i, a, fun _ => rfl, ha, hi, hz⟩
  have agree : ∀ g g' d, g ∈ LR → P g d → P g' d → ∀ x y : Ordinal.{0}, x < ω_ 1 → y < ω_ 1 →
      ZFSet.pair x.toZFSet y.toZFSet ∈ g → ZFSet.pair x.toZFSet y.toZFSet ∈ g' := by
    rintro g g' ⟨m, n, φ, q⟩ hg ⟨p, i, a, hp, ha, hi, hz⟩ ⟨p', i', a', hp', ha', hi', hz'⟩ x y hx hy hm
    have : p = p' := funext fun k => Subtype.ext ((hp k).trans (hp' k).symm)
    subst this
    let z : LR := ⟨_, trans_LR g _ hg hm⟩
    have hzc : ∀ k, HereditarilyCountable ((Fin.cons z p : Fin (m+1) → LR) k).1 := by
      intro k
      refine Fin.cases ?_ (fun k => ?_) k
      · simpa [z] using hcpair x y hx hy
      · rw [Fin.cons_succ, hp k]; exact (q k).2
    exact (hz' z).2 ((hind (m+1) n φ (Fin.cons z p) i i' a a' hzc ha hi ha' hi').1 ((hz z).1 hm))
  let S : Set.Iio (ω_ 1 : Ordinal.{0}) → Set Ordinal.{0} := fun x =>
    {y | y < ω_ 1 ∧ ∃ g ∈ LR, IsFun g ∧ ∃ d, P g d ∧ j (c d) < x ∧ ZFSet.pair x.1.toZFSet y.toZFSet ∈ g}
  have Sc : ∀ x, (S x).Countable := by
    intro x
    have hI : (Set.Iio x).Countable := by
      have h1 : (Set.Iio x.1).Countable := by
        rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0, ← Order.lt_succ_iff, Cardinal.succ_aleph0, ← Cardinal.lt_ord, Cardinal.ord_aleph]
        exact x.2
      exact h1.preimage Subtype.val_injective
    have key : ∀ y : S x, ∃ g ∈ LR, IsFun g ∧ ∃ d, P g d ∧ j (c d) < x ∧ ZFSet.pair x.1.toZFSet y.1.toZFSet ∈ g :=
      fun y => y.2.2
    choose g hg hf d hd hlt hm using key
    have := hI.to_subtype
    have inj : Function.Injective (fun y : S x => (⟨j (c (d y)), hlt y⟩ : Set.Iio x)) := by
      intro y y' hq
      have : d y = d y' := hc (hj (Subtype.ext_iff.1 hq))
      have h2 := agree (g y') (g y) (d y) (hg y') (this ▸ hd y') (hd y) x.1 y'.1 x.2 y'.2.1 (hm y')
      exact Subtype.ext (Ordinal.toZFSet_injective (hf y _ _ _ (hm y) h2))
    exact Set.countable_coe_iff.1 inj.countable
  have bd : ∀ x, ∃ u < (ω_ 1 : Ordinal.{0}), ∀ y ∈ S x, y < u := by
    intro x
    have := (Sc x).to_subtype
    refine ⟨⨆ y : S x, Order.succ y.1, ?_, fun y hy => ?_⟩
    · refine Ordinal.lift_iSup_lt_of_lt_cof.{0, 1} ?_ fun y : S x => (isSuccLimit_omega 1).succ_lt y.2.1
      rw [← Ordinal.lift_cof, ← Cardinal.ord_aleph, Cardinal.isRegular_aleph_one.cof_ord]
      simp
    · exact lt_of_lt_of_le (Order.lt_succ y) (Ordinal.le_iSup (fun y : S x => Order.succ y.1) ⟨y, hy⟩)
  choose f hf hfb using bd
  refine ⟨f, hf, fun g hg hfun => ?_⟩
  obtain ⟨d, hd⟩ := hP g hg
  refine ⟨j (c d), fun x hx => ?_⟩
  by_contra hlt
  exact lt_irrefl _ (hfb x (f x) ⟨hf x, g, hg, hfun, d, hd, not_le.1 hlt, hx⟩)

end OMA_H_S

open OMA.S_mo_489366 Cardinal Ordinal in
theorem OMA.solution : type_of% @OMA.S_mo_489366.main := by
  intro hs
  have p1 : LRCovering → (ℵ_ 2 : Cardinal.{0}) ≤ 𝔠 := by
    intro cov
    by_contra hlt
    have hch : (𝔠 : Cardinal.{0}) = ℵ₁ := by
      refine le_antisymm ?_ Cardinal.aleph_one_le_continuum
      rw [not_le, show (2 : Ordinal) = Order.succ 1 from one_add_one_eq_two.symm.trans (Order.succ_eq_add_one 1).symm, Cardinal.aleph_succ, Order.lt_succ_iff] at hlt
      exact hlt
    obtain ⟨f, hf, hg⟩ := OMA_H_S.diag hs hch
    have huniv : IsStationary (Set.univ : Set (Set.Iio (ω_ 1 : Ordinal.{0}))) := by
      intro t ht
      have : Nonempty (Set.Iio (ω_ 1 : Ordinal.{0})) := ⟨⟨0, omega_pos 1⟩⟩
      rw [Set.univ_inter]
      exact ht.isCofinal.nonempty
    obtain ⟨g, hgl, hfun, hst⟩ := cov Set.univ huniv f (fun a _ => (hf a).trans (omega_lt_omega.2 one_lt_two))
    obtain ⟨b, hb⟩ := hg g hgl hfun
    have hclub : IsClub (Set.Ioi b) := by
      refine ⟨?_, fun x => ?_⟩
      · intro d hd hne _ u hu
        obtain ⟨y, hy⟩ := hne
        exact lt_of_lt_of_le (hd hy) (hu.1 hy)
      · have hs1 : Order.succ (max x.1 b.1) < ω_ 1 := (isSuccLimit_omega 1).succ_lt (max_lt x.2 b.2)
        refine ⟨⟨_, hs1⟩, ?_, ?_⟩
        · change b.1 < Order.succ (max x.1 b.1)
          exact (le_max_right x.1 b.1).trans_lt (Order.lt_succ (max x.1 b.1))
        · change x.1 ≤ Order.succ (max x.1 b.1)
          exact (le_max_left x.1 b.1).trans (Order.le_succ (max x.1 b.1))
    obtain ⟨a, ⟨_, ha⟩, hab⟩ := hst hclub
    exact absurd (hb a ha) (not_le.2 hab)
  refine ⟨p1, OMA_H_S.diag hs, ?_⟩
  rintro ⟨A, hA⟩ cov
  have h2 := p1 cov
  have hω : (ω : Ordinal.{0}) < ω_ 1 := by
    rw [← omega_zero]; exact omega_lt_omega.2 zero_lt_one
  let ι : ℕ → Set.Iio (ω_ 1 : Ordinal.{0}) := fun n => ⟨n, (nat_lt_omega0 n).trans hω⟩
  have key : ∀ X : Set ℕ, ∃ a : Set.Iio (ω_ 1 : Ordinal.{0}), ∀ n, n ∈ X ↔ ι n ∈ A a := by
    intro X
    have hclub : IsClub (Set.Ioi (⟨ω, hω⟩ : Set.Iio (ω_ 1 : Ordinal.{0}))) := by
      refine ⟨?_, fun x => ?_⟩
      · intro d hd hne _ u hu
        obtain ⟨y, hy⟩ := hne
        exact lt_of_lt_of_le (hd hy) (hu.1 hy)
      · have hs1 : Order.succ (max x.1 ω) < ω_ 1 := (isSuccLimit_omega 1).succ_lt (max_lt x.2 hω)
        refine ⟨⟨_, hs1⟩, ?_, ?_⟩
        · change ω < Order.succ (max x.1 ω)
          exact (le_max_right x.1 ω).trans_lt (Order.lt_succ (max x.1 ω))
        · change x.1 ≤ Order.succ (max x.1 ω)
          exact (le_max_left x.1 ω).trans (Order.le_succ (max x.1 ω))
    obtain ⟨a, ha, hlt⟩ := hA (ι '' X) hclub
    refine ⟨a, fun n => ?_⟩
    have hn : ι n < a := lt_trans (Subtype.coe_lt_coe.1 (nat_lt_omega0 n)) hlt
    have hinj : Function.Injective ι := fun x y hxy => Nat.cast_injective (Subtype.ext_iff.1 hxy)
    have := Set.ext_iff.1 ha (ι n)
    simpa [hn, hinj.mem_set_image] using this
  choose k hk using key
  have kinj : Function.Injective k := by
    intro X Y h
    ext n
    rw [hk X n, hk Y n, h]
  have := Cardinal.lift_mk_le_lift_mk_of_injective kinj
  rw [Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0, Cardinal.mk_Iio_ordinal, Ordinal.card_omega] at this
  simp at this
  have h3 : (ℵ_ 2 : Cardinal.{1}) ≤ ℵ_ 1 := le_trans (by simpa using Cardinal.lift_le.{1}.2 h2) this
  exact absurd h3 (not_le.2 (Cardinal.aleph_lt_aleph.2 one_lt_two))

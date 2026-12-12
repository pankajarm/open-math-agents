import OMAStatements.S_mo_168885
import Mathlib
-- Credit: @pankajarm

open Equiv Finset

namespace OMA.S_mo_168885

lemma iterAgree {α : Type*} (σ ρ : Perm α) (s : Set α) (hs : ∀ x ∈ s, σ x ∈ s)
    (hag : ∀ x ∈ s, σ x = ρ x) : ∀ k : ℕ, ∀ x ∈ s, (σ ^ k) x = (ρ ^ k) x ∧ (σ ^ k) x ∈ s := by
  intro k
  induction k with
  | zero => intro x hx; simp [hx]
  | succ k ih =>
    intro x hx
    obtain ⟨h1, h2⟩ := ih x hx
    rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ← h1]
    exact ⟨hag _ h2, hs _ h2⟩

lemma sameCycleTransfer {α : Type*} [Finite α] (σ ρ : Perm α) (s : Set α)
    (hs : ∀ x ∈ s, σ x ∈ s) (hag : ∀ x ∈ s, σ x = ρ x) {x y : α} (hx : x ∈ s)
    (h : σ.SameCycle x y) : ρ.SameCycle x y ∧ y ∈ s := by
  obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
  obtain ⟨h1, h2⟩ := iterAgree σ ρ s hs hag i x hx
  refine ⟨⟨(i : ℤ), ?_⟩, hi ▸ h2⟩
  rw [zpow_natCast, ← h1, hi]

lemma fixInv {α : Type*} (τ : Perm α) (c : Set α) (h : ∀ x ∉ c, τ x = x) (x : α) :
    τ x ∈ c ↔ x ∈ c := by
  constructor
  · intro hx
    by_contra hn
    rw [h x hn] at hx
    exact hn hx
  · intro hx
    by_contra hn
    have := h _ hn
    rw [τ.injective this] at hn
    exact hn hx

open Classical in
lemma cycAll {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    #(univ.filter (fun g : Perm α => ∀ x, g.SameCycle a x)) = (Fintype.card α - 1).factorial := by
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  rcases Nat.lt_or_ge (Fintype.card α) 2 with hlt | hge
  · have h1 : Fintype.card α = 1 := by omega
    have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp h1.le
    have : univ.filter (fun g : Perm α => ∀ x, g.SameCycle a x) = {1} := by
      ext g
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro _; exact Subsingleton.elim _ _
      · intro _ x; rw [Subsingleton.elim x a]
    rw [this, h1]; simp
  · have heq : univ.filter (fun g : Perm α => ∀ x, g.SameCycle a x) =
        univ.filter (fun g : Perm α => g.cycleType = {Fintype.card α}) := by
      ext g
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hall
        obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega) a
        have ha : g a ≠ a := by
          intro hga
          obtain ⟨i, hi⟩ := hall y
          rw [Perm.zpow_apply_eq_self_of_apply_eq_self hga] at hi
          exact hy hi.symm
        have hcyc : g.IsCycle := ⟨a, ha, fun y _ => hall y⟩
        have hsupp : g.support = univ := by
          apply eq_univ_of_forall
          intro y
          rw [Perm.mem_support]
          intro hgy
          exact ha (((hall y).apply_eq_self_iff).mpr hgy)
        rw [hcyc.cycleType, hsupp, card_univ]
      · intro hct x
        have hcyc : g.IsCycle := by
          rw [← Perm.card_cycleType_eq_one, hct]; simp
        have hsum := Perm.sum_cycleType g
        rw [hct] at hsum
        simp only [Multiset.sum_singleton] at hsum
        have hsupp : g.support = univ := eq_univ_of_card _ hsum.symm
        have hma : a ∈ g.support := hsupp ▸ mem_univ a
        have hmx : x ∈ g.support := hsupp ▸ mem_univ x
        exact hcyc.sameCycle (Perm.mem_support.mp hma) (Perm.mem_support.mp hmx)
    rw [heq, Perm.card_of_cycleType_singleton hge le_rfl, Nat.choose_self, mul_one]

open Classical in
lemma subsetCount_eq {n : ℕ} (d : ℕ) (t : Finset (Fin n)) (ht : t.Nonempty) :
    subsetCount d t = t.powerset.sum fun c =>
      if t.min' ht ∈ c ∧ (↑c : Set (Fin n)).Pairwise (LabelSeparated d) then
        Nat.factorial (c.card - 1) * subsetCount d (t \ c) else 0 := by
  rw [subsetCount, WellFounded.fix_eq, dif_pos ht]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> rfl

lemma subsetCount_empty {n : ℕ} (d : ℕ) : subsetCount d (∅ : Finset (Fin n)) = 1 := by
  rw [subsetCount, WellFounded.fix_eq, dif_neg (by simp)]

def Reg {n : ℕ} (d : ℕ) (σ : Perm (Fin n)) : Prop :=
  ∀ x y : Fin n, x ≠ y → σ.SameCycle x y → LabelSeparated d x y

open Classical in
noncomputable def PP {n : ℕ} (d : ℕ) (t : Finset (Fin n)) : Finset (Perm (Fin n)) :=
  univ.filter (fun σ => (∀ x ∉ t, σ x = x) ∧ Reg d σ)

open Classical in
noncomputable def Cyc {n : ℕ} (m : Fin n) (c : Finset (Fin n)) : Finset (Perm (Fin n)) :=
  univ.filter (fun τ => (∀ x ∉ c, τ x = x) ∧ ∀ x ∈ c, τ.SameCycle m x)

open Classical in
noncomputable def cyc {n : ℕ} (t : Finset (Fin n)) (m : Fin n) (σ : Perm (Fin n)) :
    Finset (Fin n) :=
  t.filter (fun x => σ.SameCycle m x)

open Classical in
lemma card_Cyc {n : ℕ} (m : Fin n) (c : Finset (Fin n)) (hm : m ∈ c) :
    #(Cyc m c) = (c.card - 1).factorial := by
  have : Cyc m c = (univ.filter (fun g : Perm {x // x ∈ c} => ∀ x, g.SameCycle ⟨m, hm⟩ x)).map
      ⟨Perm.ofSubtype, Perm.ofSubtype_injective⟩ := by
    ext τ
    simp only [Cyc, mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hfix, hsc⟩
      have h1 : ∀ x, τ x ∈ c ↔ x ∈ c := fixInv τ (↑c) hfix
      refine ⟨τ.subtypePerm h1, ?_, Perm.ofSubtype_subtypePerm h1 ?_⟩
      · intro x; exact (Perm.sameCycle_subtypePerm).mpr (hsc x x.2)
      · intro x hx; by_contra hn; exact hx (hfix x hn)
    · rintro ⟨g, hg, rfl⟩
      refine ⟨fun x hx => Perm.ofSubtype_apply_of_not_mem g hx, fun x hx => ?_⟩
      have := (hg ⟨x, hx⟩)
      rw [← Perm.subtypePerm_ofSubtype g] at this
      exact Perm.sameCycle_subtypePerm.mp this
  rw [this, card_map, cycAll, Fintype.card_coe]

lemma prodApply {n : ℕ} (c : Finset (Fin n)) (τ ρ : Perm (Fin n)) (hτ : ∀ x ∉ c, τ x = x)
    (hρ : ∀ x ∈ c, ρ x = x) (x : Fin n) : (τ * ρ) x = if x ∈ c then τ x else ρ x := by
  rw [Perm.mul_apply]
  split_ifs with hx
  · rw [hρ x hx]
  · apply hτ
    intro hc
    have h2 : ρ x ∈ (↑c : Set (Fin n))ᶜ :=
      (fixInv ρ (↑c)ᶜ (fun y hy => hρ y (by simpa using hy)) x).mpr (by simpa using hx)
    exact h2 (by simpa using hc)

lemma fixedSC {α : Type*} {σ : Perm α} {x y : α} (hx : σ x = x) (h : σ.SameCycle x y) : x = y := by
  obtain ⟨i, hi⟩ := h
  rw [Perm.zpow_apply_eq_self_of_apply_eq_self hx] at hi
  exact hi

open Classical in
lemma fiber_eq {n : ℕ} (d : ℕ) (t c : Finset (Fin n)) (m : Fin n) (hm : m ∈ c) (hct : c ⊆ t)
    (hsep : (↑c : Set (Fin n)).Pairwise (LabelSeparated d)) :
    (PP d t).filter (fun σ => cyc t m σ = c) =
      (Cyc m c ×ˢ PP d (t \ c)).image (fun p => p.1 * p.2) := by
  ext σ
  simp only [mem_filter, mem_image, mem_product, PP, Cyc, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨⟨hfix, hreg⟩, hcyc⟩
    have hiff : ∀ x, σ.SameCycle m x ↔ x ∈ c := by
      intro x
      constructor
      · intro h
        by_cases hxt : x ∈ t
        · rw [← hcyc]; exact mem_filter.mpr ⟨hxt, h⟩
        · exfalso
          have hxm := fixedSC (hfix x hxt) h.symm
          exact hxt (hxm ▸ hct hm)
      · intro hx
        have : x ∈ cyc t m σ := by rw [hcyc]; exact hx
        exact (mem_filter.mp this).2
    set τ := σ.cycleOf m with hτdef
    have hτ : ∀ x, τ x = if x ∈ c then σ x else x := by
      intro x; rw [hτdef, Perm.cycleOf_apply]; simp only [hiff]
    have hσc : ∀ x, σ x ∈ c ↔ x ∈ c := by
      intro x; rw [← hiff, ← hiff]; exact Perm.sameCycle_apply_right
    have hρ : ∀ x, (τ⁻¹ * σ) x = if x ∈ c then x else σ x := by
      intro x
      rw [Perm.mul_apply]
      split_ifs with hx
      · rw [Perm.inv_eq_iff_eq, hτ, if_pos hx]
      · rw [Perm.inv_eq_iff_eq, hτ, if_neg (fun h => hx ((hσc x).mp h))]
    refine ⟨τ, τ⁻¹ * σ, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, mul_inv_cancel_left τ σ⟩
    · intro x hx; rw [hτ, if_neg hx]
    · intro x hx
      exact (sameCycleTransfer σ τ ↑c (fun y hy => (hσc y).mpr hy)
        (fun y hy => by rw [hτ, if_pos (show y ∈ c from hy)]) hm ((hiff x).mpr hx)).1
    · intro x hx
      rw [hρ]
      split_ifs with hxc
      · rfl
      · have : x ∉ t := by
          intro hxt; exact hx (mem_sdiff.mpr ⟨hxt, hxc⟩)
        exact hfix x this
    · intro x y hxy hsc
      by_cases hxc : x ∈ c
      · exact absurd (fixedSC (by rw [hρ, if_pos hxc]) hsc) hxy
      · have := sameCycleTransfer (τ⁻¹ * σ) σ (↑c)ᶜ
          (fun z hz => by
            have hz' : z ∉ c := by simpa using hz
            rw [hρ, if_neg hz']
            simpa [hσc] using hz')
          (fun z hz => by
            have hz' : z ∉ c := by simpa using hz
            rw [hρ, if_neg hz'])
          (show x ∈ (↑c : Set (Fin n))ᶜ by simpa using hxc) hsc
        exact hreg x y hxy this.1
  · rintro ⟨τ, ρ, ⟨⟨hτf, hτc⟩, ⟨hρf, hρreg⟩⟩, rfl⟩
    have hρc : ∀ x ∈ c, ρ x = x := fun x hx => hρf x (fun h => (mem_sdiff.mp h).2 hx)
    have hap := prodApply c τ ρ hτf hρc
    have hτinv := fixInv τ ↑c hτf
    have hρinv : ∀ x, ρ x ∈ c ↔ x ∈ c := by
      intro x
      have := fixInv ρ (↑c)ᶜ (fun y hy => hρc y (by simpa using hy)) x
      simp only [Set.mem_compl_iff, Finset.mem_coe] at this
      exact not_iff_not.mp this
    have hσc : ∀ x, (τ * ρ) x ∈ c ↔ x ∈ c := by
      intro x; rw [hap]; split_ifs
      · exact hτinv x
      · exact hρinv x
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      have hxc : x ∉ c := fun h => hx (hct h)
      rw [hap, if_neg hxc]
      exact hρf x (fun h => hx (mem_sdiff.mp h).1)
    · intro x y hxy hsc
      by_cases hxc : x ∈ c
      · obtain ⟨_, hyc⟩ := sameCycleTransfer (τ * ρ) τ ↑c (fun z hz => (hσc z).mpr hz)
          (fun z hz => by rw [hap, if_pos (show z ∈ c from hz)]) hxc hsc
        exact hsep hxc hyc hxy
      · obtain ⟨h1, _⟩ := sameCycleTransfer (τ * ρ) ρ (↑c)ᶜ
          (fun z hz => by
            have hz' : z ∉ c := by simpa using hz
            exact (show (τ * ρ) z ∉ c from fun h => hz' ((hσc z).mp h)))
          (fun z hz => by
            have hz' : z ∉ c := by simpa using hz
            rw [hap, if_neg hz'])
          (show x ∈ (↑c : Set (Fin n))ᶜ by simpa using hxc) hsc
        exact hρreg x y hxy h1
    · ext x
      simp only [cyc, mem_filter]
      constructor
      · rintro ⟨_, h⟩
        exact (sameCycleTransfer (τ * ρ) τ ↑c (fun z hz => (hσc z).mpr hz)
          (fun z hz => by rw [hap, if_pos (show z ∈ c from hz)]) hm h).2
      · intro hx
        refine ⟨hct hx, ?_⟩
        exact (sameCycleTransfer τ (τ * ρ) ↑c (fun z hz => (hτinv z).mpr hz)
          (fun z hz => by rw [hap, if_pos (show z ∈ c from hz)]) hm (hτc x hx)).1

open Classical in
lemma injOn_mul {n : ℕ} (d : ℕ) (t c : Finset (Fin n)) (m : Fin n) :
    Set.InjOn (fun p : Perm (Fin n) × Perm (Fin n) => p.1 * p.2)
      ↑(Cyc m c ×ˢ PP d (t \ c)) := by
  rintro ⟨τ, ρ⟩ hp ⟨τ', ρ'⟩ hp' heq
  simp only [coe_product, Set.mem_prod, mem_coe, Cyc, PP, mem_filter, mem_univ, true_and] at hp hp'
  simp only at heq
  have hρc : ∀ x ∈ c, ρ x = x := fun x hx => hp.2.1 x (fun h => (mem_sdiff.mp h).2 hx)
  have hρc' : ∀ x ∈ c, ρ' x = x := fun x hx => hp'.2.1 x (fun h => (mem_sdiff.mp h).2 hx)
  have hττ : τ = τ' := by
    ext x
    by_cases hx : x ∈ c
    · have := congrArg (fun g : Perm (Fin n) => g x) heq
      rw [prodApply c τ ρ hp.1.1 hρc, prodApply c τ' ρ' hp'.1.1 hρc', if_pos hx, if_pos hx] at this
      rw [this]
    · rw [hp.1.1 x hx, hp'.1.1 x hx]
  subst hττ
  have : ρ = ρ' := mul_left_cancel heq
  rw [this]

open Classical in
lemma PP_empty {n : ℕ} (d : ℕ) : PP d (∅ : Finset (Fin n)) = {1} := by
  ext σ
  simp only [PP, mem_filter, mem_univ, true_and, mem_singleton, notMem_empty, not_false_eq_true,
    forall_const]
  constructor
  · rintro ⟨h, _⟩; ext x; simp [h x]
  · rintro rfl
    refine ⟨fun x => rfl, fun x y hxy h => absurd (Perm.sameCycle_one.mp h) hxy⟩

open Classical in
lemma countPP {n : ℕ} (d : ℕ) : ∀ k, ∀ t : Finset (Fin n), t.card = k →
    #(PP d t) = subsetCount d t := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro t hk
  rcases t.eq_empty_or_nonempty with rfl | ht
  · rw [PP_empty, subsetCount_empty]; rfl
  set m := t.min' ht with hmdef
  have hmt : m ∈ t := min'_mem t ht
  rw [subsetCount_eq d t ht, card_eq_sum_card_fiberwise (f := cyc t m) (t := t.powerset)
    (fun σ _ => by simp only [mem_coe, mem_powerset]; exact filter_subset _ _)]
  refine sum_congr rfl fun c hc => ?_
  have hct : c ⊆ t := mem_powerset.mp hc
  split_ifs with hgood
  · rw [← hmdef] at hgood
    rw [fiber_eq d t c m hgood.1 hct hgood.2, card_image_of_injOn (injOn_mul d t c m),
      card_product, card_Cyc m c hgood.1]
    congr 1
    refine IH _ ?_ (t \ c) rfl
    rw [← hk]
    exact card_lt_card ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hmt)).2 hgood.1⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro σ hσ heq
    apply hgood
    rw [← hmdef, ← heq]
    simp only [PP, mem_filter, mem_univ, true_and] at hσ
    refine ⟨mem_filter.mpr ⟨hmt, Perm.SameCycle.refl _ _⟩, ?_⟩
    intro x hx y hy hxy
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    exact hσ.2 x y hxy (hx'.symm.trans hy')

theorem sol168885 : Claim := by
  intro n d _
  classical
  rw [← countPP d _ (univ : Finset (Fin n)) rfl, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext σ
  simp [PP, Reg]

end OMA.S_mo_168885

theorem OMA.solution : type_of% @OMA.S_mo_168885.main := OMA.S_mo_168885.sol168885

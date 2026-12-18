import OMAStatements.S_mo_293378
import Mathlib.Data.Finset.Max
import Mathlib.Order.WellFoundedSet

namespace OMA.P_mo_293378

open SimpleGraph Cardinal Classical

/-! ### Part 1: Uncountable clique obstruction -/

lemma part1 (V : Type 0) (G : SimpleGraph V) (κ : Type 0) (ι : κ ↪ V)
    (hκ : ℵ₀ < #κ) (hclique : ∀ a b, a ≠ b → G.Adj (ι a) (ι b)) :
    IsEmpty (G.Coloring ℕ) ∧
    ∃ p : κ → OMA.S_mo_293378.finitePartialColorings G,
      ∀ a b, a ≠ b →
        ¬ ∃ r : OMA.S_mo_293378.finitePartialColorings G,
            (∀ v n, (p a).1 v = some n → r.1 v = some n) ∧
            (∀ v n, (p b).1 v = some n → r.1 v = some n) := by
  constructor
  · refine ⟨fun c => ?_⟩
    have hinj : Function.Injective (fun a => c (ι a)) := by
      intro a b hab
      by_contra hne
      exact c.valid (hclique a b hne) hab
    have hle : #κ ≤ #ℕ := Cardinal.mk_le_of_injective hinj
    rw [Cardinal.mk_nat] at hle
    exact not_lt_of_ge hle hκ
  · refine ⟨fun a => ⟨fun v => if v = ι a then some 0 else none, ?_, ?_⟩, ?_⟩
    · apply (Set.finite_singleton (ι a)).subset
      intro v hv
      simp only [Set.mem_setOf_eq] at hv
      by_contra hne
      rw [Set.mem_singleton_iff] at hne
      simp [hne] at hv
    · intro u v n huv hu
      by_cases hu' : u = ι a
      · have hv' : v ≠ ι a := by
          intro hv; rw [hu', hv] at huv; exact G.loopless.irrefl _ huv
        simp [hv']
      · simp [hu'] at hu
    · intro a b hab ⟨r, hra, hrb⟩
      have ha : r.1 (ι a) = some 0 := hra (ι a) 0 (by simp)
      have hb : r.1 (ι b) = some 0 := hrb (ι b) 0 (by simp)
      exact r.2.2 (ι a) (ι b) 0 (hclique a b hab) ha hb

/-! ### Part 2: Generic countable coloring via finite partial colorings -/

lemma part2 (V : Type 0) (G : SimpleGraph V) :
    (∀ (p : OMA.S_mo_293378.finitePartialColorings G) (v : V),
      ∃ q : OMA.S_mo_293378.finitePartialColorings G,
        (∀ u n, p.1 u = some n → q.1 u = some n) ∧ (q.1 v).isSome) ∧
    (∀ H : Set (OMA.S_mo_293378.finitePartialColorings G),
      (∀ p ∈ H, ∀ q ∈ H,
        ∃ r ∈ H,
          (∀ u n, p.1 u = some n → r.1 u = some n) ∧
          (∀ u n, q.1 u = some n → r.1 u = some n)) →
      (∀ v : V, ∃ p ∈ H, (p.1 v).isSome) →
      Nonempty (G.Coloring ℕ)) := by
  constructor
  · intro p v
    by_cases hv : (p.1 v).isSome
    · exact ⟨p, fun _ _ h => h, hv⟩
    · have hfin : Set.Finite { u | (p.1 u).isSome } := p.2.1
      let S : Finset V := hfin.toFinset
      let used : Finset ℕ := S.image (fun u => (p.1 u).getD 0)
      let m : ℕ := used.sup id + 1
      have hm_not : ∀ u, p.1 u ≠ some m := by
        intro u hu
        have huS : u ∈ S := hfin.mem_toFinset.mpr (by simp [hu])
        have hm_used : m ∈ used := Finset.mem_image.mpr ⟨u, huS, by simp [hu]⟩
        have hle : m ≤ used.sup id := Finset.le_sup (f := id) hm_used
        omega
      refine ⟨⟨fun u => if u = v then some m else p.1 u, ?_, ?_⟩, ?_, by simp⟩
      · apply (hfin.union (Set.finite_singleton v)).subset
        intro u hu
        simp only [Set.mem_setOf_eq] at hu
        by_cases huv : u = v
        · exact Or.inr huv
        · simp [huv] at hu
          exact Or.inl hu
      · intro u w n huw hu
        by_cases huv : u = v
        · subst huv
          have hwv : w ≠ u := fun h => G.loopless.irrefl u (h ▸ huw)
          simp only [ite_true, Option.some.injEq] at hu
          subst hu
          simp [hwv, hm_not w]
        · simp only [huv, ite_false] at hu
          by_cases hwv : w = v
          · subst hwv
            simp only [ite_true, ne_eq, Option.some.injEq]
            intro hnm
            exact hm_not u (hnm ▸ hu)
          · simp only [hwv, ite_false]
            exact p.2.2 u w n huw hu
      · intro u n hu
        have huv : u ≠ v := by
          intro h
          subst h
          simp [hu] at hv
        simp [huv, hu]
  · intro H hdir hcov
    let c : V → ℕ := fun v => ((Classical.choose (hcov v)).1 v).getD 0
    have hc : ∀ v, (Classical.choose (hcov v)).1 v = some (c v) := by
      intro v
      have hsome : ((Classical.choose (hcov v)).1 v).isSome := (Classical.choose_spec (hcov v)).2
      rcases Option.isSome_iff_exists.mp hsome with ⟨n, hn⟩
      simp [c, hn]
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    intro u v huv heq
    have huH : Classical.choose (hcov u) ∈ H := (Classical.choose_spec (hcov u)).1
    have hvH : Classical.choose (hcov v) ∈ H := (Classical.choose_spec (hcov v)).1
    rcases hdir _ huH _ hvH with ⟨r, _, hru, hrv⟩
    have h1 : r.1 u = some (c u) := hru u (c u) (hc u)
    have h2 : r.1 v = some (c u) := heq ▸ hrv v (c v) (hc v)
    exact r.2.2 u v (c u) huv h1 h2

/-! ### Part 3: Erdős–Hajnal shift graph `Sh₂(I)` -/

lemma shiftGraph_cliqueFree (I : Type 0) [LinearOrder I] :
    (OMA.S_mo_293378.shiftGraph I).CliqueFree 3 := by
  intro s hs
  rcases Finset.card_eq_three.mp hs.2 with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have h12 : (OMA.S_mo_293378.shiftGraph I).Adj x y :=
    hs.1 (by simp) (by simp) hxy
  have h13 : (OMA.S_mo_293378.shiftGraph I).Adj x z :=
    hs.1 (by simp) (by simp) hxz
  have h23 : (OMA.S_mo_293378.shiftGraph I).Adj y z :=
    hs.1 (by simp) (by simp) hyz
  have htri : ∀ a b c : { p : I × I // p.1 < p.2 },
      a.1.2 = b.1.1 → b.1.2 = c.1.1 →
      ¬ (OMA.S_mo_293378.shiftGraph I).Adj a c := by
    intro a b c hab hbc hac
    rcases hac with h | h
    · exact ne_of_lt b.2 (hab.symm.trans h |>.trans hbc.symm)
    · have h1 : a.1.1 < c.1.2 := lt_trans a.2 (hab ▸ lt_trans b.2 (hbc ▸ c.2))
      exact ne_of_lt h1 h.symm
  rcases h12 with h12 | h12 <;> rcases h23 with h23 | h23 <;> rcases h13 with h13 | h13
  · exact htri x y z h12 h23 (Or.inl h13)
  · exact htri x y z h12 h23 (Or.inr h13)
  · exact ne_of_lt z.2 (h23 ▸ h12 ▸ h13.symm)
  · exact htri z x y h13 h12 (Or.inl h23)
  · exact htri y x z h12 h13 (Or.inl h23)
  · exact ne_of_lt z.2 ((h23.symm.trans h12).trans h13.symm)
  · exact htri z y x h23 h12 (Or.inr h13)
  · exact htri z y x h23 h12 (Or.inl h13)

lemma shiftGraph_colorable_iff (I : Type 0) [LinearOrder I] :
    Nonempty ((OMA.S_mo_293378.shiftGraph I).Coloring ℕ) ↔ #I ≤ Cardinal.continuum := by
  constructor
  · rintro ⟨c⟩
    let φ : I → Set ℕ := fun a => { n | ∃ b : I, ∃ h : a < b, c ⟨(a, b), h⟩ = n }
    have hinj : Function.Injective φ := by
      intro a b hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exfalso
        let n := c ⟨(a, b), hlt⟩
        have hna : n ∈ φ a := ⟨b, hlt, rfl⟩
        have hnb : n ∈ φ b := hab ▸ hna
        rcases hnb with ⟨d, hbd, hcd⟩
        exact c.valid (show (OMA.S_mo_293378.shiftGraph I).Adj ⟨(a, b), hlt⟩ ⟨(b, d), hbd⟩ from Or.inl rfl)
          hcd.symm
      · rfl
      · exfalso
        let n := c ⟨(b, a), hgt⟩
        have hnb : n ∈ φ b := ⟨a, hgt, rfl⟩
        have hna : n ∈ φ a := hab.symm ▸ hnb
        rcases hna with ⟨d, had, hcd⟩
        exact c.valid (show (OMA.S_mo_293378.shiftGraph I).Adj ⟨(b, a), hgt⟩ ⟨(a, d), had⟩ from Or.inl rfl)
          hcd.symm
    have hle := Cardinal.mk_le_of_injective hinj
    rwa [Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0] at hle
  · intro hle
    have hcard : #(ℕ → Bool) = Cardinal.continuum := by
      simp [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.two_power_aleph0]
    rw [← hcard] at hle
    rcases (Cardinal.le_def I (ℕ → Bool)).mp hle with ⟨f⟩
    have hf : Function.Injective f := f.injective
    have hex : ∀ x : { p : I × I // p.1 < p.2 }, ∃ k : ℕ, f x.1.1 k ≠ f x.1.2 k := by
      intro x
      by_contra hall
      push Not at hall
      exact ne_of_lt x.2 (hf (funext hall))
    let c : { p : I × I // p.1 < p.2 } → ℕ := fun x =>
      let k := Nat.find (hex x)
      2 * k + if f x.1.1 k then 1 else 0
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    intro x y hxy hceq
    set kx := Nat.find (hex x)
    set ky := Nat.find (hex y)
    have hkx : f x.1.1 kx ≠ f x.1.2 kx := Nat.find_spec (hex x)
    have hky : f y.1.1 ky ≠ f y.1.2 ky := Nat.find_spec (hex y)
    have hk_eq : kx = ky ∧ f x.1.1 kx = f y.1.1 ky := by
      simp only [c] at hceq
      change 2 * kx + (if f x.1.1 kx = true then 1 else 0) =
        2 * ky + (if f y.1.1 ky = true then 1 else 0) at hceq
      cases hx : f x.1.1 kx <;> cases hy : f y.1.1 ky <;>
        simp [hx, hy] at hceq ⊢ <;> omega
    rcases hxy with h | h
    · rw [h, hk_eq.1] at hkx
      exact hkx (hk_eq.1 ▸ hk_eq.2)
    · rw [h, ← hk_eq.1] at hky
      exact hky (hk_eq.1.symm ▸ hk_eq.2.symm)

/-! ### Part 4: Existence of triangle-free uncountably chromatic graph -/

lemma part4 :
    ∃ (I : Type 0) (_ : LinearOrder I),
      (OMA.S_mo_293378.shiftGraph I).CliqueFree 3 ∧
      IsEmpty ((OMA.S_mo_293378.shiftGraph I).Coloring ℕ) := by
  let I : Type 0 := Set (Set ℕ)
  letI : LinearOrder I := linearOrderOfSTO WellOrderingRel
  refine ⟨I, inferInstance, shiftGraph_cliqueFree I, ?_⟩
  rw [← not_nonempty_iff, shiftGraph_colorable_iff I]
  have hcard : #I = 2 ^ Cardinal.continuum := by
    change #(Set (Set ℕ)) = 2 ^ Cardinal.continuum
    rw [Cardinal.mk_set, Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0]
  rw [hcard]
  exact not_le_of_gt (Cardinal.cantor Cardinal.continuum)

end OMA.P_mo_293378

theorem OMA.solution : type_of% @OMA.S_mo_293378.main :=
  ⟨OMA.P_mo_293378.part1,
   OMA.P_mo_293378.part2,
   fun I _ => ⟨OMA.P_mo_293378.shiftGraph_cliqueFree I, OMA.P_mo_293378.shiftGraph_colorable_iff I⟩,
   OMA.P_mo_293378.part4⟩

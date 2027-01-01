import OMAStatements.S_arxiv_2607_22196_c2
import Mathlib

namespace RrtW
open OMA.S_arxiv_2607_22196_c2

variable {q : ℕ}

abbrev mv (s : Equiv.Perm (Atom q)) (S : Finset (Atom q)) : Finset (Atom q) := S.map s.toEmbedding

lemma mem_mv {s : Equiv.Perm (Atom q)} {S : Finset (Atom q)} {a : Atom q} : a ∈ mv s S ↔ s.symm a ∈ S := by
  simp [mv, Finset.mem_map_equiv]

lemma mem_sw {x y : Atom q} {S : Finset (Atom q)} {a : Atom q} :
    a ∈ mv (Equiv.swap x y) S ↔ Equiv.swap x y a ∈ S := by
  rw [mem_mv, Equiv.symm_swap]

lemma fix_swap (E : Finset (Atom q)) (i : ℕ) (hi : i ∉ E.image Prod.fst) (x y : Fin q) :
    Fixes E (Equiv.swap (i, x) (i, y)) := by
  constructor
  · intro a
    by_cases h1 : a = (i, x)
    · subst h1; simp
    by_cases h2 : a = (i, y)
    · subst h2; simp
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · intro a ha
    have : a.1 ≠ i := by rintro rfl; exact hi (Finset.mem_image_of_mem _ ha)
    apply Equiv.swap_apply_of_ne_of_ne <;> (rintro rfl; exact this rfl)

lemma sw_id {x y : Atom q} {S : Finset (Atom q)} (h : x ∈ S ↔ y ∈ S) : mv (Equiv.swap x y) S = S := by
  ext a
  rw [mem_sw]
  by_cases h1 : a = x
  · subst h1; simp [h]
  by_cases h2 : a = y
  · subst h2; simp [h]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma mv_mul (s t : Equiv.Perm (Atom q)) (S : Finset (Atom q)) : mv (s * t) S = mv s (mv t S) := by
  ext a; simp only [mem_mv]; rfl

lemma pos (m k : ℕ) (hm : 1 ≤ m) (hq : 2 * m < q) (hk : k < q) : RRT q m k := by
  classical
  rintro C c ⟨E, hE⟩ hb
  refine ⟨{a | a.1 ∉ E.image Prod.fst}, ?_, ⟨∅, fun s hs a => by change a.1 ∉ _ ↔ (s a).1 ∉ _; rw [hs.1 a]⟩, ?_⟩
  · have h0 : 0 < q := by omega
    have : ((fun n : ℕ => ((n, ⟨0, h0⟩) : Atom q)) '' {n | n ∉ E.image Prod.fst}).Infinite := by
      apply Set.Infinite.image
      · intro a _ b _ h; exact (Prod.ext_iff.1 h).1
      · exact (E.image Prod.fst).finite_toSet.infinite_compl
    refine this.mono ?_
    rintro _ ⟨n, hn, rfl⟩; exact hn
  intro S T hS hT hSY hTY hST
  by_contra hne
  obtain ⟨⟨i, z⟩, hzS, hzT⟩ : ∃ a ∈ S, a ∉ T := by
    by_contra h; push Not at h
    exact hne (Finset.eq_of_subset_of_card_le h (by omega))
  have hi : i ∉ E.image Prod.fst := hSY hzS
  obtain ⟨w, hw⟩ : ∃ w : Fin q, (i, w) ∉ S ∪ T := by
    by_contra h; push Not at h
    have h1 : (Finset.univ.image fun w : Fin q => ((i, w) : Atom q)) ⊆ S ∪ T := by
      intro a ha; obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 ha; exact h w
    have h2 := Finset.card_le_card h1
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.1 h).2)] at h2
    have h3 := Finset.card_union_le S T
    simp at h2; omega
  have hwS : (i, w) ∉ S := fun h => hw (Finset.mem_union_left _ h)
  have hwT : (i, w) ∉ T := fun h => hw (Finset.mem_union_right _ h)
  -- permutations preserving the color class of `S`
  let Inv : Equiv.Perm (Atom q) → Prop := fun s => ∀ U : Finset (Atom q), U.card = m → c U = c S → c (mv s U) = c S
  have mk : ∀ x y : Fin q, ∀ V : Finset (Atom q), V.card = m → c V = c S → ((i, x) ∈ V ↔ (i, y) ∈ V) →
      Inv (Equiv.swap (i, x) (i, y)) := by
    intro x y V hV hc h U hU hcU
    have := (hE _ (fix_swap E i hi x y) U V hU hV).1 (hcU.trans hc.symm)
    rw [show V.map (Equiv.swap (i, x) (i, y)).toEmbedding = V from sw_id h] at this
    exact this.trans hc
  have conj : ∀ x y u : Fin q, x ≠ y → x ≠ u → y ≠ u → Inv (Equiv.swap (i, u) (i, x)) → Inv (Equiv.swap (i, u) (i, y)) →
      Inv (Equiv.swap (i, x) (i, y)) := by
    intro x y u h1 h2 h3 a b U hU hcU
    have e : Equiv.swap ((i, x) : Atom q) (i, y) =
        Equiv.swap (i, u) (i, x) * (Equiv.swap (i, u) (i, y) * Equiv.swap (i, u) (i, x)) := by
      have n1 : ((i, x) : Atom q) ≠ (i, y) := by simpa using h1
      have n2 : ((i, x) : Atom q) ≠ (i, u) := by simpa using h2
      have n3 : ((i, y) : Atom q) ≠ (i, u) := by simpa using h3
      generalize ((i, x) : Atom q) = X at *
      generalize ((i, y) : Atom q) = Y at *
      generalize ((i, u) : Atom q) = W at *
      ext1 a
      simp only [Equiv.Perm.mul_apply]
      by_cases a1 : a = X
      · subst a1; simp [Equiv.swap_apply_of_ne_of_ne, n1.symm, n3]
      by_cases a2 : a = Y
      · subst a2; simp [Equiv.swap_apply_of_ne_of_ne, n1.symm, n3]
      by_cases a3 : a = W
      · subst a3; simp [Equiv.swap_apply_of_ne_of_ne, n1, n2, n2.symm, n3.symm]
      simp [Equiv.swap_apply_of_ne_of_ne, a1, a2, a3]
    rw [e, mv_mul, mv_mul]
    have c1 := a U hU hcU
    have c2 := b _ (by simp [mv, hU]) c1
    exact a _ (by simp [mv, hU]) c2
  have hwz : w ≠ z := by rintro rfl; exact hwS hzS
  have Iz : ∀ y, Inv (Equiv.swap (i, z) (i, y)) := by
    intro y
    by_cases h1 : (i, y) ∈ S
    · exact mk z y S hS rfl (by simp [hzS, h1])
    by_cases h2 : (i, y) ∈ T
    · exact conj z y w (by rintro rfl; exact h1 hzS) hwz.symm (by rintro rfl; exact hwS |>.elim (by exact absurd h2 hwT))
        (mk w z T hT hST.symm (by simp [hwT, hzT])) (mk w y S hS rfl (by simp [hwS, h1]))
    · exact mk z y T hT hST.symm (by simp [hzT, h2])
  have Iw : ∀ y, Inv (Equiv.swap (i, w) (i, y)) := by
    intro y
    by_cases h1 : (i, y) ∈ S
    · by_cases h2 : (i, y) ∈ T
      · exact conj w y z (by rintro rfl; exact hwS h1) hwz (by rintro rfl; exact hzT h2)
          (mk z w T hT hST.symm (by simp [hwT, hzT])) (mk z y S hS rfl (by simp [hzS, h1]))
      · exact mk w y T hT hST.symm (by simp [hwT, h2])
    · exact mk w y S hS rfl (by simp [hwS, h1])
  let f : Fin q → Finset (Atom q) := fun y =>
    if (i, y) ∈ S ∨ y = w then mv (Equiv.swap (i, w) (i, y)) S else mv (Equiv.swap (i, z) (i, y)) S
  have hf : Set.range f ⊆ {T : Finset (Atom q) | T.card = m ∧ c T = c S} := by
    rintro _ ⟨y, rfl⟩
    simp only [f]
    split_ifs
    · exact ⟨by simp [mv, hS], Iw y S hS rfl⟩
    · exact ⟨by simp [mv, hS], Iz y S hS rfl⟩
  -- how `f y` meets the block
  have f1 : ∀ y x, (i, y) ∈ S → (i, x) ∈ S → ((i, x) ∈ f y ↔ x ≠ y) := by
    intro y x hy hx
    have hxw : x ≠ w := by rintro rfl; exact hwS hx
    simp only [f, hy, true_or, if_true, mem_sw]
    by_cases h : x = y
    · subst h; simp [hwS]
    · rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hxw) (by simpa using h)]; simp [hx, h]
  have f2 : ∀ y, ((i, w) ∈ f y ↔ (i, y) ∈ S) := by
    intro y
    by_cases hy : (i, y) ∈ S
    · simp [f, hy, mem_sw]
    · by_cases hyw : y = w
      · subst hyw; simp [f, mem_sw, hwS]
      · simp only [f, hy, hyw, or_false, if_false, mem_sw]
        rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hwz) (by simpa using Ne.symm hyw)]; simp [hwS]
  have f3 : ∀ y x, (i, y) ∉ S → (i, x) ∉ S → x ≠ w → ((i, x) ∈ f y ↔ x = y) := by
    intro y x hy hx hxw
    have hxz : x ≠ z := by rintro rfl; exact hx hzS
    by_cases hyw : y = w
    · subst hyw; simp [f, mem_sw, hx, hxw]
    · simp only [f, hy, hyw, or_false, if_false, mem_sw]
      by_cases h : x = y
      · subst h; simp [hzS]
      · rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hxz) (by simpa using h)]; simp [hx, h]
  have inj : Function.Injective f := by
    intro y x h
    have a := f2 y; have b := f2 x
    rw [h] at a
    by_cases hy : (i, y) ∈ S
    · have hx : (i, x) ∈ S := b.1 (a.2 hy)
      by_contra hc
      have := (f1 x y hx hy).2 hc
      rw [← h] at this
      exact (f1 y y hy hy).1 this rfl
    · have hx : (i, x) ∉ S := fun hx => hy (a.1 (b.2 hx))
      by_cases hyw : y = w
      · by_cases hxw : x = w
        · rw [hyw, hxw]
        · have := (f3 x x hx hx hxw).2 rfl
          rw [← h] at this
          exact ((f3 y x hy hx hxw).1 this).symm
      · have := (f3 y y hy hy hyw).2 rfl
        rw [h] at this
        exact (f3 x y hx hy hyw).1 this
  have h1 := (Set.encard_le_encard hf).trans (hb S hS)
  replace h1 := inj.encard_range.trans h1
  simp at h1
  omega

/-- number of the last block met -/
def top (S : Finset (Atom q)) : ℕ := S.sup Prod.fst

lemma top_mv {s : Equiv.Perm (Atom q)} (hs : ∀ a, (s a).1 = a.1) (S : Finset (Atom q)) : top (mv s S) = top S := by
  simp only [top, mv, Finset.sup_map]
  exact Finset.sup_congr rfl fun a _ => hs a

def col (S : Finset (Atom q)) : Finset (Atom q) × ℕ × Bool :=
  if (S.filter fun a => a.1 = top S).card = 1 then (S.filter fun a => a.1 ≠ top S, top S, true) else (S, 0, false)

lemma col_mv {s : Equiv.Perm (Atom q)} (hs : ∀ a, (s a).1 = a.1) (S : Finset (Atom q)) :
    col (mv s S) = (mv s (col S).1, (col S).2) := by
  have h1 : (mv s S).filter (fun a => a.1 = top S) = mv s (S.filter fun a => a.1 = top S) := by
    simp only [mv, Finset.filter_map]; congr 1; ext a; simp [hs]
  have h2 : (mv s S).filter (fun a => a.1 ≠ top S) = mv s (S.filter fun a => a.1 ≠ top S) := by
    simp only [mv, Finset.filter_map]; congr 1; ext a; simp [hs]
  unfold col
  rw [top_mv hs, h1, h2, Finset.card_map]
  split_ifs <;> rfl

lemma neg (m k : ℕ) (hm : 1 ≤ m) (hq : 2 * m < q) (hk : q ≤ k) : ¬ RRT q m k := by
  classical
  intro H
  obtain ⟨Y, hY, ⟨E, hE⟩, hp⟩ := H _ (col (q := q)) ⟨∅, fun s hs S T _ _ => by
      rw [show S.map s.toEmbedding = mv s S from rfl, show T.map s.toEmbedding = mv s T from rfl, col_mv hs.1, col_mv hs.1]
      constructor
      · intro h; rw [h]
      · intro h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        exact Prod.ext (Finset.map_injective _ h1) h2⟩ (by
    intro S hS
    have hsub : {T : Finset (Atom q) | T.card = m ∧ col T = col S} ⊆
        if (S.filter fun a => a.1 = top S).card = 1 then
          Set.range fun j : Fin q => insert ((top S, j) : Atom q) (S.filter fun a => a.1 ≠ top S) else {S} := by
      rintro T ⟨_, hT⟩
      unfold col at hT
      split_ifs at hT ⊢ with h1 h2 h2
      · simp only [Prod.mk.injEq, and_true] at hT
        obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h2
        have ha' : a ∈ T.filter fun a => a.1 = top T := by rw [ha]; simp
        refine ⟨a.2, ?_⟩
        dsimp only
        rw [← hT.1, ← hT.2, ← (Finset.mem_filter.1 ha').2]
        ext b
        have hb : b ∈ T.filter (fun a => a.1 = top T) ↔ b = a := by rw [ha]; simp
        rw [Finset.mem_filter] at hb
        rw [Finset.mem_insert, Finset.mem_filter, (Finset.mem_filter.1 ha').2]
        have hh : ((top T, a.2) : Atom q) = a := Prod.ext (Finset.mem_filter.1 ha').2.symm rfl
        rw [hh]
        tauto
      · simp at hT
      · simp at hT
      · simpa using hT
    refine (Set.encard_le_encard hsub).trans ?_
    split_ifs
    · rw [← Set.image_univ]
      refine (Set.encard_image_le _ _).trans ?_
      simpa [Set.encard_univ] using hk
    · rw [Set.encard_singleton]
      exact_mod_cast (by omega : 1 ≤ k))
  -- two whole blocks inside `Y`
  have hinf : ((Prod.fst '' Y) \ ↑(E.image Prod.fst)).Infinite := by
    refine Set.Infinite.diff ?_ (Finset.finite_toSet _)
    intro hfin
    refine hY ((hfin.prod (Set.finite_univ (α := Fin q))).subset ?_)
    intro a ha; exact ⟨⟨a, ha, rfl⟩, trivial⟩
  have whole : ∀ i ∈ (Prod.fst '' Y) \ ↑(E.image Prod.fst), ∀ x : Fin q, (i, x) ∈ Y := by
    rintro _ ⟨⟨⟨i, y⟩, hy, rfl⟩, hi⟩ x
    have := (hE _ (fix_swap E i (by simpa using hi) y x) (i, y)).1 hy
    simpa using this
  obtain ⟨i, hi⟩ := hinf.nonempty
  obtain ⟨j, hj, hij⟩ := hinf.exists_gt i
  let X : Finset (Atom q) := (Finset.univ.filter fun x : Fin q => (x : ℕ) < m - 1).image fun x => (i, x)
  have hX : X.card = m - 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.1 h).2)]
    rw [Fin.card_filter_val_lt]; omega
  have hX1 : ∀ a ∈ X, a.1 = i := by
    intro a ha; obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 ha; rfl
  have hXj : ∀ x : Fin q, (j, x) ∉ X := fun x h => by have := hX1 _ h; simp at this; omega
  have hc : ∀ x : Fin q, col (insert (j, x) X) = (X, j, true) := by
    intro x
    have t : top (insert ((j, x) : Atom q) X) = j := by
      unfold top
      rw [Finset.sup_insert]
      apply sup_eq_left.2
      exact Finset.sup_le fun a ha => by rw [hX1 a ha]; exact hij.le
    have e1 : (insert ((j, x) : Atom q) X).filter (fun a => a.1 = j) = {(j, x)} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact h
        · have := hX1 a h; omega
      · rintro rfl; simp
    have e2 : (insert ((j, x) : Atom q) X).filter (fun a => a.1 ≠ j) = X := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h | h, h'⟩
        · subst h; exact absurd rfl h'
        · exact h
      · intro h; exact ⟨Or.inr h, by rw [hX1 a h]; omega⟩
    unfold col
    rw [t, e1, e2]; simp
  have hs : ∀ x : Fin q, (↑(insert ((j, x) : Atom q) X) : Set (Atom q)) ⊆ Y := by
    intro x a ha
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 ha) with h | h
    · subst h; exact whole j hj x
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 h; exact whole i hi y
  have hcard : ∀ x : Fin q, (insert ((j, x) : Atom q) X).card = m := by
    intro x; rw [Finset.card_insert_of_notMem (hXj x), hX]; omega
  have := hp _ _ (hcard ⟨0, by omega⟩) (hcard ⟨1, by omega⟩) (hs _) (hs _) ((hc _).trans (hc _).symm)
  have h2 : ((j, ⟨0, by omega⟩) : Atom q) ∈ insert ((j, ⟨1, by omega⟩) : Atom q) X := by
    rw [← this]; exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.1 h2 with h | h
  · simp at h
  · exact hXj _ h

end RrtW

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_22196_c2.main := by
  intro m q hm hq k
  constructor
  · intro h; by_contra hk; exact RrtW.neg m k hm hq (by omega) h
  · exact RrtW.pos m k hm hq

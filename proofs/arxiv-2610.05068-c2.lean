import OMAStatements.S_arxiv_2610_05068_c2
import Mathlib

namespace W28d
open OMA.S_arxiv_2610_05068_c2
open scoped Classical

/-- Reversal or a front backbite. -/
def Step {V : Type} (G : SimpleGraph V) (w w' : List V) : Prop := w' = w.reverse ∨ Backbite G w w'

abbrev Reach {V : Type} (G : SimpleGraph V) := Relation.ReflTransGen (Step G)

section
variable {V : Type} {G : SimpleGraph V}

lemma bb_symm {w w' : List V} (hc : w.IsChain G.Adj) (h : Backbite G w w') : Backbite G w' w := by
  obtain ⟨x, y, a, c, ha, hxy, rfl, rfl⟩ := h
  obtain ⟨a', z, rfl⟩ := List.eq_nil_or_concat a |>.resolve_left ha
  have hzy : G.Adj z y := by
    have := (List.isChain_append.1 hc).2.2 z (by simp [List.getLast?_cons]) y (by simp)
    exact this
  exact ⟨z, y, a'.reverse ++ [x], c, by simp, hzy, by simp, by simp⟩

lemma chain_rev {w : List V} (h : w.IsChain G.Adj) : w.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]
  exact h.imp (fun _ _ h => h.symm)

lemma bb_chain {w w' : List V} (hc : w.IsChain G.Adj) (h : Backbite G w w') : w'.IsChain G.Adj := by
  obtain ⟨x, y, a, c, ha, hxy, rfl, rfl⟩ := h
  have h1 := List.isChain_append.1 hc
  have h2 : (a.reverse ++ [x]).IsChain G.Adj := by
    have := chain_rev h1.1
    simpa using this
  have h3 : ((a.reverse ++ [x]) ++ y :: c).IsChain G.Adj := by
    refine List.isChain_append.2 ⟨h2, h1.2.1, ?_⟩
    intro p hp q hq
    simp at hp hq
    subst hp hq
    exact hxy
  simpa using h3

lemma bb_perm {w w' : List V} (h : Backbite G w w') : w'.Perm w := by
  obtain ⟨x, y, a, c, ha, hxy, rfl, rfl⟩ := h
  have h1 : (a.reverse ++ x :: y :: c).Perm (a ++ x :: y :: c) := (List.reverse_perm a).append_right _
  exact h1.trans List.perm_middle

variable [Fintype V]

lemma ham_rev {w : List V} (h : IsHamPath G w) : IsHamPath G w.reverse :=
  ⟨List.nodup_reverse.2 h.1, by simpa using h.2.1, chain_rev h.2.2⟩

lemma ham_step {w w' : List V} (h : IsHamPath G w) (hs : Step G w w') : IsHamPath G w' := by
  rcases hs with rfl | hs
  · exact ham_rev h
  · have hp := bb_perm hs
    exact ⟨hp.nodup_iff.2 h.1, hp.length_eq.trans h.2.1, bb_chain h.2.2 hs⟩

lemma ham_reach {w w' : List V} (h : IsHamPath G w) (hs : Reach G w w') : IsHamPath G w' := by
  induction hs with
  | refl => exact h
  | tail _ h2 ih => exact ham_step ih h2

lemma reach_symm {w w' : List V} (h : IsHamPath G w) (hs : Reach G w w') : Reach G w' w := by
  induction hs with
  | refl => exact Relation.ReflTransGen.refl
  | tail h1 h2 ih =>
    refine Relation.ReflTransGen.head ?_ ih
    rcases h2 with rfl | h2
    · exact Or.inl (by simp)
    · exact Or.inr (bb_symm (ham_reach h h1).2.2 h2)

lemma move_of_reach {w w' : List V} (hs : Reach G w w') :
    Relation.ReflTransGen (Move G) w w' ∨ Relation.ReflTransGen (Move G) w w'.reverse := by
  induction hs with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | tail h1 h2 ih =>
    rcases h2 with rfl | h2
    · rw [List.reverse_reverse]; exact ih.symm
    · left
      rename_i p q
      rcases ih with ih | ih
      · exact ih.tail ⟨p, by simp, q, by simp, h2⟩
      · exact ih.tail ⟨p, by simp, q, by simp, h2⟩

lemma mem_ham {w : List V} (h : IsHamPath G w) (x : V) : x ∈ w := by
  have h1 : w.toFinset = Finset.univ := by
    rw [← Finset.card_eq_iff_eq_univ, List.toFinset_card_of_nodup h.1, h.2.1]
  have := Finset.mem_univ x
  rw [← h1] at this
  simpa using this

end

/-! ### Bad edges -/
section
variable {V : Type} (f : V → ℕ)

def P (x y : V) : Prop := f x ≤ f y + 2 ∧ f y ≤ f x + 2

noncomputable def b (x y : V) : ℕ := if P f x y then 0 else 1

noncomputable def bad : List V → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: l => b f x y + bad (y :: l)

lemma b_symm (x y : V) : b f x y = b f y x := by
  have h : P f x y = P f y x := propext and_comm
  unfold b; simp only [h]

lemma bad_mid (A : List V) (x y : V) (C : List V) :
    bad f (A ++ x :: y :: C) = bad f (A ++ [x]) + b f x y + bad f (y :: C) := by
  induction A with
  | nil => simp [bad]
  | cons a A ih =>
    cases A with
    | nil => simp [bad]; ring
    | cons a' A => simp only [List.cons_append, bad] at ih ⊢; rw [ih]; ring

lemma bad_rev (w : List V) : bad f w.reverse = bad f w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases w with
    | nil => rfl
    | cons y w =>
      have : (x :: y :: w).reverse = w.reverse ++ y :: x :: [] := by simp
      rw [this, bad_mid]
      have h2 : w.reverse ++ [y] = (y :: w).reverse := by simp
      rw [h2, ih, b_symm]
      simp [bad]; ring

lemma bad_bb {x y z : V} {a c : List V} :
    bad f ((a ++ [z]).reverse ++ x :: y :: c) + b f z y = bad f (x :: (a ++ [z]) ++ y :: c) + b f x y := by
  have e1 : x :: (a ++ [z]) ++ y :: c = (x :: a) ++ z :: y :: c := by simp
  have e2 : (a ++ [z]).reverse ++ [x] = (x :: a ++ [z]).reverse := by simp
  rw [e1, bad_mid, bad_mid, e2, bad_rev]
  ring

lemma exists_bad {w : List V} (h : 0 < bad f w) :
    ∃ A x y C, w = A ++ x :: y :: C ∧ b f x y = 1 := by
  induction w with
  | nil => simp [bad] at h
  | cons x w ih =>
    cases w with
    | nil => simp [bad] at h
    | cons y w =>
      by_cases hb : b f x y = 1
      · exact ⟨[], x, y, w, rfl, hb⟩
      · have h0 : b f x y = 0 := by unfold b at hb ⊢; split_ifs at hb ⊢ <;> simp_all
        rw [bad, h0, zero_add] at h
        obtain ⟨A, p, q, C, e, hpq⟩ := ih h
        exact ⟨x :: A, p, q, C, by rw [e]; rfl, hpq⟩

lemma chain_good {w : List V} (h : bad f w = 0) : w.IsChain (P f) := by
  induction w with
  | nil => exact List.IsChain.nil
  | cons x w ih =>
    cases w with
    | nil => exact List.IsChain.singleton _
    | cons y w =>
      rw [bad] at h
      have h1 : b f x y = 0 := by omega
      refine List.isChain_cons_cons.2 ⟨?_, ih (by omega)⟩
      unfold b at h1
      by_contra hc
      simp [hc] at h1

end

/-! ### Uniqueness of the final path -/

lemma uniq : ∀ (k : ℕ) (L M : List ℕ), L.Perm (List.range (k + 2)) → M.Perm (List.range (k + 2)) →
    L.IsChain (fun x y => x ≤ y + 2 ∧ y ≤ x + 2) → M.IsChain (fun x y => x ≤ y + 2 ∧ y ≤ x + 2) →
    L.head? = some (k + 1) → M.head? = some (k + 1) → L.getLast? = some k → M.getLast? = some k →
    L = M := by
  have key : ∀ (k : ℕ) (L : List ℕ), L.Perm (List.range (k + 2)) →
      L.IsChain (fun x y => x ≤ y + 2 ∧ y ≤ x + 2) → L.head? = some (k + 1) → L.getLast? = some k →
      ∃ L', L = (k + 1) :: L' ∧ L'.Perm (List.range (k + 1)) ∧
        L'.reverse.IsChain (fun x y => x ≤ y + 2 ∧ y ≤ x + 2) ∧ L'.reverse.head? = some k ∧
        (1 ≤ k → L'.reverse.getLast? = some (k - 1)) := by
    intro k L hp hc hh hl
    obtain ⟨L', rfl⟩ : ∃ L', L = (k + 1) :: L' := by
      cases L with
      | nil => simp at hh
      | cons a L => simp at hh; exact ⟨L, by rw [hh]⟩
    have hp' : L'.Perm (List.range (k + 1)) := by
      rw [List.range_succ] at hp
      have h2 := hp.trans (List.perm_append_singleton (k + 1) (List.range (k + 1)))
      exact (List.perm_cons _).1 h2
    have hne : L' ≠ [] := by
      rintro rfl
      have := hp'.length_eq
      simp at this
    have hlast : L'.getLast? = some k := by
      cases L' with
      | nil => exact absurd rfl hne
      | cons a T => simpa [List.getLast?_cons_cons] using hl
    refine ⟨L', rfl, hp', ?_, by simpa using hlast, fun hk => ?_⟩
    · rw [List.isChain_reverse]
      exact (List.isChain_of_isChain_cons hc).imp (fun _ _ h => ⟨h.2, h.1⟩)
    · rw [List.getLast?_reverse]
      cases L' with
      | nil => exact absurd rfl hne
      | cons a T =>
        have h1 := (List.isChain_cons_cons.1 hc).1
        have h2 : a < k + 1 := by
          have := hp'.subset (List.mem_cons_self (a := a) (l := T))
          simpa using this
        have h3 : a ≠ k := by
          rintro rfl
          cases T with
          | nil => have := hp'.length_eq; simp at this; omega
          | cons c T =>
            have hnd := hp'.nodup_iff.2 List.nodup_range
            rw [List.getLast?_cons_cons] at hlast
            exact (List.nodup_cons.1 hnd).1 (List.mem_of_getLast? hlast)
        simp
        omega
  intro k
  induction k with
  | zero =>
    intro L M hL hM cL cM h1 h2 h3 h4
    obtain ⟨L', rfl, p1, -, -, -⟩ := key 0 L hL cL h1 h3
    obtain ⟨M', rfl, p2, -, -, -⟩ := key 0 M hM cM h2 h4
    have e : List.range (0 + 1) = [0] := rfl
    rw [e, List.perm_singleton] at p1 p2
    rw [p1, p2]
  | succ k ih =>
    intro L M hL hM cL cM h1 h2 h3 h4
    obtain ⟨L', rfl, p1, q1, r1, s1⟩ := key (k + 1) L hL cL h1 h3
    obtain ⟨M', rfl, p2, q2, r2, s2⟩ := key (k + 1) M hM cM h2 h4
    have := ih L'.reverse M'.reverse ((List.reverse_perm _).trans p1) ((List.reverse_perm _).trans p2)
      q1 q2 r1 r2 (s1 (by omega)) (s2 (by omega))
    rw [List.reverse_inj.1 this]

section
variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- Rotating a closed path. -/
lemma rotate (Y : List V) : ∀ X : List V, X ≠ [] → 3 ≤ (X ++ Y).length → (X ++ Y).IsChain G.Adj →
    (∀ p ∈ (X ++ Y).getLast?, ∀ q ∈ (X ++ Y).head?, G.Adj p q) → Reach G (X ++ Y) (Y ++ X) := by
  induction Y using List.reverseRecOn with
  | nil => intro X _ _ _ _; simpa using Relation.ReflTransGen.refl
  | append_singleton Y l ih =>
    intro X hX h3 hc hcl
    obtain ⟨h, X', rfl⟩ := List.exists_cons_of_ne_nil hX
    have hadj : G.Adj l h := hcl l (by rw [← List.append_assoc, List.getLast?_append]; simp) h (by simp)
    have s1 : Backbite G (h :: X' ++ (Y ++ [l])) ((X' ++ Y).reverse ++ h :: l :: []) := by
      refine ⟨h, l, X' ++ Y, [], ?_, hadj.symm, by simp, rfl⟩
      intro h0
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h0
      simp at h3
    have s2 : ((X' ++ Y).reverse ++ h :: l :: []).reverse = (l :: h :: X') ++ Y := by simp
    have r1 : Reach G (h :: X' ++ (Y ++ [l])) ((l :: h :: X') ++ Y) := by
      have t1 : Step G (h :: X' ++ (Y ++ [l])) ((X' ++ Y).reverse ++ h :: l :: []) := Or.inr s1
      have t2 : Step G ((X' ++ Y).reverse ++ h :: l :: []) ((l :: h :: X') ++ Y) := Or.inl s2.symm
      exact (Relation.ReflTransGen.single t1).tail t2
    have hc' : (h :: X' ++ Y).IsChain G.Adj ∧ (∀ p ∈ (h :: X' ++ Y).getLast?, G.Adj p l) := by
      rw [← List.append_assoc] at hc
      have := List.isChain_append.1 hc
      exact ⟨this.1, fun p hp => this.2.2 p hp l (by simp)⟩
    have r2 := ih (l :: h :: X') (by simp) (by simp at h3 ⊢; omega)
      (by
        change (l :: h :: (X' ++ Y)).IsChain G.Adj
        exact List.isChain_cons_cons.2 ⟨hadj, hc'.1⟩)
      (by
        intro p hp q hq
        simp at hq
        subst hq
        apply hc'.2
        have e : (l :: h :: X') ++ Y = l :: h :: (X' ++ Y) := rfl
        rw [e, List.getLast?_cons_cons] at hp
        exact hp)
    have e : Y ++ [l] ++ h :: X' = Y ++ l :: h :: X' := by simp
    rw [e]
    exact r1.trans r2

variable {f : V → ℕ} {n : ℕ}

/-- Lemma 3.1 of the paper: one advancing step at the front. -/
lemma advance (hf : Function.Injective f) (hs : ∀ i < n, ∃ x, f x = i)
    (hA : ∀ x y, x ≠ y → P f x y → G.Adj x y) {x : V} {T : List V} (hw : IsHamPath G (x :: T))
    (hx : f x + 2 < n) :
    ∃ x' T', Reach G (x :: T) (x' :: T') ∧ (x' :: T').getLast? = (x :: T).getLast? ∧
      (bad f (x' :: T') < bad f (x :: T) ∨ (bad f (x' :: T') = bad f (x :: T) ∧ f x < f x')) := by
  obtain ⟨u, hu⟩ := hs (f x + 1) (by omega)
  obtain ⟨v, hv⟩ := hs (f x + 2) hx
  have hxu : x ≠ u := by rintro rfl; omega
  have hxv : x ≠ v := by rintro rfl; omega
  have huv : u ≠ v := by rintro rfl; omega
  have hxT : x ∉ T := (List.nodup_cons.1 hw.1).1
  -- one backbite with partner `y`, preceded by `z`
  have one : ∀ y a z c, T = (a ++ [z]) ++ y :: c → x ≠ y → P f x y →
      Reach G (x :: T) (z :: (a.reverse ++ x :: y :: c)) ∧
      (z :: (a.reverse ++ x :: y :: c)).getLast? = (x :: T).getLast? ∧
      bad f (z :: (a.reverse ++ x :: y :: c)) + b f z y = bad f (x :: T) := by
    intro y a z c hT hxy hP
    have e : z :: (a.reverse ++ x :: y :: c) = (a ++ [z]).reverse ++ x :: y :: c := by simp
    have e' : x :: T = x :: (a ++ [z]) ++ y :: c := by rw [hT]; rfl
    refine ⟨Relation.ReflTransGen.single (Or.inr ⟨x, y, a ++ [z], c, by simp, hA _ _ hxy hP, e', e⟩), ?_, ?_⟩
    · rw [e, e']
      simp [List.getLast?_append, List.getLast?_cons]
    · rw [e, e', bad_bb]
      simp [b, hP]
  have hnd := hw.1
  have bval : ∀ p q, b f p q = 0 ∧ P f p q ∨ b f p q = 1 := by
    intro p q; unfold b; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have hPv : P f x v := ⟨by omega, by omega⟩
  have hPu : P f x u := ⟨by omega, by omega⟩
  obtain ⟨A, C, hT⟩ := List.append_of_mem ((List.mem_cons.1 (mem_ham hw v)).resolve_left hxv.symm)
  rcases List.eq_nil_or_concat A with rfl | ⟨a, z, rfl⟩
  · -- `v` is the second vertex
    have huT : u ∈ C := by
      have := (List.mem_cons.1 (mem_ham hw u)).resolve_left hxu.symm
      rw [hT] at this
      simpa [huv] using this
    obtain ⟨B, D, hC⟩ := List.append_of_mem huT
    rcases List.eq_nil_or_concat B with rfl | ⟨B, z, rfl⟩
    · obtain ⟨r, l, hb⟩ := one u [] v D (by rw [hT, hC]; rfl) hxu hPu
      have : b f v u = 0 := by unfold b P; rw [if_pos]; omega
      exact ⟨_, _, r, l, Or.inr ⟨by omega, by omega⟩⟩
    · obtain ⟨r, l, hb⟩ := one u (v :: B) z D (by rw [hT, hC]; simp) hxu hPu
      rcases bval z u with ⟨h0, hP⟩ | h1
      · by_cases hz : f x < f z
        · exact ⟨_, _, r, l, Or.inr ⟨by omega, hz⟩⟩
        have hzx : z ≠ x := by
          rintro rfl
          exact hxT (by rw [hT, hC]; simp)
        have hzx' : f z ≠ f x := fun h => hzx (hf h)
        unfold P at hP
        have hPz : P f z x := ⟨by omega, by omega⟩
        -- second backbite, with partner `x`
        have e0 : z :: ((v :: B).reverse ++ x :: u :: D) = z :: (B.reverse ++ [v]) ++ x :: (u :: D) := by
          simp
        have e1 : v :: (B ++ z :: x :: u :: D) = (B.reverse ++ [v]).reverse ++ z :: x :: (u :: D) := by
          simp
        have s2 : Backbite G (z :: ((v :: B).reverse ++ x :: u :: D)) (v :: (B ++ z :: x :: u :: D)) :=
          ⟨z, x, B.reverse ++ [v], u :: D, by simp, hA _ _ hzx hPz, e0, e1⟩
        refine ⟨v, B ++ z :: x :: u :: D, r.tail (Or.inr s2), ?_, Or.inr ⟨?_, by omega⟩⟩
        · rw [← l]
          simp [List.getLast?_append, List.getLast?_cons]
        · have hb2 := bad_bb f (x := z) (y := x) (z := v) (a := B.reverse) (c := u :: D)
          rw [← e1, ← e0] at hb2
          have h3 : b f v x = 0 := by rw [b_symm]; simp [b, hPv]
          have h4 : b f z x = 0 := by simp [b, hPz]
          omega
      · exact ⟨_, _, r, l, Or.inl (by omega)⟩
  · obtain ⟨r, l, hb⟩ := one v a z C (by simpa using hT) hxv hPv
    rcases bval z v with ⟨h0, hP⟩ | h1
    · have hzx : z ≠ x := by
        rintro rfl
        exact hxT (by rw [hT]; simp)
      have hzx' : f z ≠ f x := fun h => hzx (hf h)
      unfold P at hP
      exact ⟨_, _, r, l, Or.inr ⟨by omega, by omega⟩⟩
    · exact ⟨_, _, r, l, Or.inl (by omega)⟩

/-- Every Hamiltonian path reaches one without bad edges whose ends are the last two vertices. -/
lemma finish (hf : Function.Injective f) (hlt : ∀ x, f x < n) (hs : ∀ i < n, ∃ x, f x = i)
    (hA : ∀ x y, x ≠ y → P f x y → G.Adj x y) (hn : 3 ≤ n) (hcard : Fintype.card V = n) :
    ∀ (N D : ℕ) (x : V) (M : List V) (l : V), IsHamPath G (x :: (M ++ [l])) →
      bad f (x :: (M ++ [l])) = N → (n - f x) + (n - f l) = D →
      ∃ t, Reach G (x :: (M ++ [l])) t ∧ bad f t = 0 ∧ t.head?.map f = some (n - 1) ∧
        t.getLast?.map f = some (n - 2) := by
  have shape : ∀ w : List V, IsHamPath G w → ∃ x M l, w = x :: (M ++ [l]) := by
    intro w hw
    have h := hw.2.1
    rw [hcard] at h
    cases w with
    | nil => simp at h; omega
    | cons x w =>
      rcases List.eq_nil_or_concat w with rfl | ⟨M, l, rfl⟩
      · simp at h; omega
      · exact ⟨x, M, l, by simp⟩
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ihD =>
  intro x M l hw hN hD
  -- a step at the front
  have front : ∀ (x : V) (M : List V) (l : V), IsHamPath G (x :: (M ++ [l])) →
      bad f (x :: (M ++ [l])) = N → (n - f x) + (n - f l) = D → f x + 2 < n →
      ∃ t, Reach G (x :: (M ++ [l])) t ∧ bad f t = 0 ∧ t.head?.map f = some (n - 1) ∧
        t.getLast?.map f = some (n - 2) := by
    intro x M l hw hN hD hx
    obtain ⟨x', T', r, hl, hb⟩ := advance hf hs hA hw hx
    have hw' := ham_reach hw r
    obtain ⟨y, M', l', e⟩ := shape _ hw'
    have el : l' = l := by
      rw [e] at hl
      have e1 : (y :: (M' ++ [l'])).getLast? = some l' := by
        rw [← List.cons_append, List.getLast?_append]; simp
      have e2 : (x :: (M ++ [l])).getLast? = some l := by
        rw [← List.cons_append, List.getLast?_append]; simp
      rw [e1, e2] at hl
      exact Option.some.inj hl
    have ex : y = x' := by injection e with h _; exact h.symm
    subst el ex
    rw [e] at r hb hw'
    have h1 := hlt y
    have h2 := hlt l'
    rcases hb with hb | ⟨hb, hlt'⟩
    · obtain ⟨t, rt, ht⟩ := ihN _ (hN ▸ hb) _ y M' l' hw' rfl rfl
      exact ⟨t, r.trans rt, ht⟩
    · obtain ⟨t, rt, ht⟩ := ihD ((n - f y) + (n - f l')) (by omega) y M' l' hw' (by omega) rfl
      exact ⟨t, r.trans rt, ht⟩
  have hrev : (x :: (M ++ [l])).reverse = l :: (M.reverse ++ [x]) := by simp
  have rrev : Reach G (x :: (M ++ [l])) (l :: (M.reverse ++ [x])) :=
    Relation.ReflTransGen.single (Or.inl hrev.symm)
  have hx := hlt x
  have hl := hlt l
  by_cases c1 : f x + 2 < n
  · exact front x M l hw hN hD c1
  by_cases c2 : f l + 2 < n
  · obtain ⟨t, rt, ht⟩ := front l M.reverse x (ham_reach hw rrev)
      (by rw [← hrev, bad_rev]; exact hN) (by omega) c2
    exact ⟨t, rrev.trans rt, ht⟩
  have hxl : x ≠ l := by
    rintro rfl
    exact (List.nodup_cons.1 hw.1).1 (by simp)
  have hxl' : f x ≠ f l := fun h => hxl (hf h)
  have hlast : (x :: (M ++ [l])).getLast? = some l := by
    rw [← List.cons_append, List.getLast?_append]; simp
  have hlast' : (l :: (M.reverse ++ [x])).getLast? = some x := by
    rw [← List.cons_append, List.getLast?_append]; simp
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · by_cases c3 : f x = n - 1
    · refine ⟨_, Relation.ReflTransGen.refl, by omega, by simp [c3], ?_⟩
      rw [hlast]; simp; omega
    · refine ⟨_, rrev, by rw [← hrev, bad_rev]; omega, by simp; omega, ?_⟩
      rw [hlast']; simp; omega
  · -- close the cycle and delete a bad edge
    obtain ⟨A, p, q, C, e, hpq⟩ := exists_bad f (w := x :: (M ++ [l])) (by omega)
    have e' : x :: (M ++ [l]) = (A ++ [p]) ++ (q :: C) := by rw [e]; simp
    have hlen : 3 ≤ ((A ++ [p]) ++ (q :: C)).length := by
      rw [← e', hw.2.1, hcard]; exact hn
    have hPlx : P f l x := ⟨by omega, by omega⟩
    have r := rotate (G := G) (q :: C) (A ++ [p]) (by simp) hlen (e' ▸ hw.2.2) (by
      rw [← e', hlast]
      intro a ha c hc
      simp at ha hc
      subst ha hc
      exact hA _ _ hxl.symm hPlx)
    rw [← e'] at r
    have hw' := ham_reach hw r
    have hsmall : bad f (q :: C ++ (A ++ [p])) < N := by
      rw [← hN, e, bad_mid, hpq]
      have hq : ∃ C', q :: C = C' ++ [l] := by
        rcases List.eq_nil_or_concat (q :: C) with h | ⟨C', z, h⟩
        · simp at h
        · refine ⟨C', ?_⟩
          rw [e', h] at hlast
          have : z = l := by simpa [← List.append_assoc] using hlast
          rw [h, this]; simp
      have ha : ∃ A', A ++ [p] = x :: A' := by
        cases A with
        | nil => simp at e; exact ⟨[], by simp [e.1]⟩
        | cons a A => simp at e; exact ⟨A ++ [p], by simp [e.1]⟩
      obtain ⟨C', hC'⟩ := hq
      obtain ⟨A', hA'⟩ := ha
      rw [hA', hC']
      have : C' ++ [l] ++ x :: A' = C' ++ l :: x :: A' := by simp
      rw [this, bad_mid]
      have h5 : b f l x = 0 := by simp [b, hPlx]
      omega
    obtain ⟨y, M', l', e2⟩ := shape _ hw'
    rw [e2] at r hw' hsmall
    obtain ⟨t, rt, ht⟩ := ihN _ hsmall _ y M' l' hw' rfl rfl
    exact ⟨t, r.trans rt, ht⟩

end

lemma perm_range {V : Type} [Fintype V] {G : SimpleGraph V} {f : V → ℕ} {n : ℕ}
    (hf : Function.Injective f) (hlt : ∀ x, f x < n) (hs : ∀ i < n, ∃ x, f x = i)
    {w : List V} (hw : IsHamPath G w) : (w.map f).Perm (List.range n) := by
  rw [List.perm_ext_iff_of_nodup (hw.1.map hf) List.nodup_range]
  intro i
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x, _, rfl⟩; exact hlt x
  · intro hi
    obtain ⟨x, hx⟩ := hs i hi
    exact ⟨x, mem_ham hw x, hx⟩

end W28d

open W28d OMA.S_arxiv_2610_05068_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_05068_c2.main := by
  intro V _ G n v hv w w' hw hw'
  have hcard : Fintype.card V = n := by simpa using (Fintype.card_congr v).symm
  set f : V → ℕ := fun x => (v.symm x : ℕ) with hfd
  have hf : Function.Injective f := fun x y h => v.symm.injective (Fin.ext h)
  have hlt : ∀ x, f x < n := fun x => (v.symm x).2
  have hs : ∀ i < n, ∃ x, f x = i := fun i hi => ⟨v ⟨i, hi⟩, by simp [hfd]⟩
  have hA : ∀ x y, x ≠ y → P f x y → G.Adj x y := by
    intro x y hxy hP
    have hne : f x ≠ f y := fun h => hxy (hf h)
    rcases lt_or_gt_of_ne hne with h | h
    · have := hv (v.symm x) (v.symm y) h hP.2
      simpa using this
    · have := hv (v.symm y) (v.symm x) h hP.1
      simpa using this.symm
  apply move_of_reach
  by_cases hn : 3 ≤ n
  · have go : ∀ w, IsHamPath G w → ∃ t, Reach G w t ∧ bad f t = 0 ∧ t.head?.map f = some (n - 1) ∧
        t.getLast?.map f = some (n - 2) := by
      intro w hw
      have h := hw.2.1
      rw [hcard] at h
      cases w with
      | nil => simp at h; omega
      | cons x w =>
        rcases List.eq_nil_or_concat w with rfl | ⟨M, l, rfl⟩
        · simp at h; omega
        · simp only [List.concat_eq_append] at hw ⊢
          exact finish hf hlt hs hA hn hcard _ _ x M l hw rfl rfl
    obtain ⟨t, r, h1, h2, h3⟩ := go w hw
    obtain ⟨t', r', h1', h2', h3'⟩ := go w' hw'
    have ht := ham_reach hw r
    have ht' := ham_reach hw' r'
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have e : t.map f = t'.map f := by
      refine uniq k _ _ (perm_range hf hlt hs ht) (perm_range hf hlt hs ht') ?_ ?_ ?_ ?_ ?_ ?_
      · rw [List.isChain_map]; exact chain_good f h1
      · rw [List.isChain_map]; exact chain_good f h1'
      · rw [List.head?_map, h2]; rfl
      · rw [List.head?_map, h2']; rfl
      · rw [List.getLast?_map, h3]; rfl
      · rw [List.getLast?_map, h3']; rfl
    have e' : t = t' := List.map_injective_iff.2 hf e
    subst e'
    exact r.trans (reach_symm hw' r')
  · have l1 := hw.2.1
    have l2 := hw'.2.1
    rw [hcard] at l1 l2
    have hmem := mem_ham hw
    match w, w', l1, l2 with
    | [], [], _, _ => exact Relation.ReflTransGen.refl
    | [a], [c], _, _ =>
      have : c = a := by simpa using hmem c
      rw [this]
    | [a, a'], [c, c'], _, _ =>
      have h1 := hmem c
      have h2 := hmem c'
      have h3 := hw'.1
      simp at h1 h2 h3
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl h3
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single (Or.inl (by simp))
      · exact absurd rfl h3
    | [], _ :: _, h1, h2 => simp at h1 h2; omega
    | _ :: _, [], h1, h2 => simp at h1 h2; omega
    | [_], _ :: _ :: _, h1, h2 => simp at h1 h2; omega
    | _ :: _ :: _, [_], h1, h2 => simp at h1 h2; omega
    | _ :: _ :: _ :: _, _, h1, h2 => simp at h1; omega
    | _, _ :: _ :: _ :: _, h1, h2 => simp at h2; omega

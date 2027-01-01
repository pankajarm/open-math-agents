import OMAStatements.S_opg_complexity_of_the_h_factor_problem_c2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic

open OMA.S_opg_complexity_of_the_h_factor_problem_c2

variable {V : Type} {G : V → V → Prop}

-- Old vertices, hubs and leaves have weights 0, 2 and -3. Every
-- five-cycle has nonnegative weight. A balanced cycle through an
-- old vertex must then have an old successor at that vertex.
private abbrev compat (a b : Fin 3) : Prop := (a = 2 → b = 1) ∧ (b = 2 → a = 1)
private def wt (a : Fin 3) : ℤ := if a = 0 then 0 else if a = 1 then 2 else -3
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
private theorem local5 :
    ∀ (a b c d e : Fin 3), compat a b → compat b c → compat c d →
    compat d e → compat e a →
    let s := wt a + wt b + wt c + wt d + wt e
    0 ≤ s ∧ (s = 0 → a = 0 → b = 0) := by
  unfold compat
  dsimp only
  decide +kernel

private def hue : Pad V → Fin 3
  | .inl _ => 0
  | .inr (_,i) => if i = 0 ∨ i = 2 then 2 else 1

private theorem compatible {x y : Pad V} (h : dense G x y) :
    compat (hue x) (hue y) := by
  cases x with
  | inl u =>
    cases y with
    | inl v => simp [compat, hue]
    | inr b =>
      change hub b.2 at h
      simp [compat, hue, h.1, h.2]
  | inr a =>
    cases y with
    | inl v =>
      change hub a.2 at h
      simp [compat, hue, h.1, h.2]
    | inr b =>
      change a ≠ b ∧ (hub a.2 ∨ hub b.2) at h
      rcases h.2 with j | j
      · simp [compat, hue, j.1, j.2]
      · simp [compat, hue, j.1, j.2]

private theorem balance [Fintype V] :
    (∑ x : Pad V, wt (hue x)) = 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h : (∑ j : Fin 5, wt (if j = 0 ∨ j = 2 then 2 else 1)) = 0 :=
    by decide +kernel
  have ho : wt 0 = 0 := by decide
  simp only [hue, ho, h, Finset.sum_const_zero, add_zero]

private theorem recover [Fintype V] (H : Factor (dense G)) : Factor G := by
  obtain ⟨f, edge, period⟩ := H
  let e : Pad V ≃ Pad V := {
    toFun := f
    invFun := fun x => f (f (f (f x)))
    left_inv := period
    right_inv := period }
  let w := fun x : Pad V => wt (hue x)
  let s := fun x => w x + w (f x) + w (f (f x)) + w (f (f (f x))) + w (f (f (f (f x))))
  have loc (x : Pad V) : 0 ≤ s x ∧ (s x = 0 → hue x = 0 → hue (f x) = 0) := by
    have last := edge (f (f (f (f x))))
    rw [period] at last
    exact local5 _ _ _ _ _ (compatible (edge x)) (compatible (edge (f x)))
      (compatible (edge (f (f x)))) (compatible (edge (f (f (f x))))) (compatible last)
  have inv (k : Pad V → ℤ) : (∑ x, k (f x)) = ∑ x, k x := e.sum_comp k
  have total : (∑ x, s x) = 0 := by
    have h0 : (∑ x, w x) = 0 := balance
    have h1 : (∑ x, w (f x)) = 0 := (inv w).trans h0
    have h2 : (∑ x, w (f (f x))) = 0 := (inv (fun x => w (f x))).trans h1
    have h3 : (∑ x, w (f (f (f x)))) = 0 := (inv (fun x => w (f (f x)))).trans h2
    have h4 : (∑ x, w (f (f (f (f x))))) = 0 :=
      (inv (fun x => w (f (f (f x))))).trans h3
    simp only [s, Finset.sum_add_distrib, h0, h1, h2, h3, h4, add_zero]
  have zero (x : Pad V) : s x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (loc i).1)).mp total x (Finset.mem_univ x)
  have stable (u : V) : ∃ v, f (.inl u) = .inl v := by
    have h := (loc (.inl u)).2 (zero _) rfl
    cases hf : f (.inl u) with
    | inl v => exact ⟨v,rfl⟩
    | inr a =>
      rw [hf] at h
      simp only [hue] at h
      split at h <;> contradiction
  choose g hg using stable
  refine ⟨g, ?_, ?_⟩
  · intro x
    have h := edge (.inl x)
    rw [hg] at h
    exact h
  · intro x
    have h := period (.inl x)
    simp only [hg, Sum.inl.injEq] at h
    exact h

private def rot (i : Fin 5) : Fin 5 := i + 1

private theorem extendFactor (H : Factor G) : Factor (dense G) := by
  obtain ⟨f, edge, period⟩ := H
  have step : ∀ i, i ≠ rot i ∧ (hub i ∨ hub (rot i)) := by
    unfold hub
    decide +kernel
  have five : ∀ i, rot (rot (rot (rot (rot i)))) = i := by decide +kernel
  refine ⟨Sum.map f (fun a => (a.1, rot a.2)), ?_, ?_⟩
  · rintro (x|⟨v,i⟩)
    · exact edge x
    · exact ⟨fun h => (step i).1 (congrArg Prod.snd h), (step i).2⟩
  · rintro (x|⟨v,i⟩) <;> simp [period, five]

private theorem nbr (x : Pad V) :
    ∃ j : V × Bool → Pad V, Function.Injective j ∧ ∀ y, dense G x (j y) := by
  let aux (a b : Fin 5) (p : V × Bool) : Pad V := .inr (p.1, if p.2 then a else b)
  have inj (a b : Fin 5) (h : a ≠ b) : Function.Injective (aux a b) := by
    rintro ⟨v, _ | _⟩ ⟨u, _ | _⟩ <;> simp [aux, h, Ne.symm h]
  cases x with
  | inl v =>
    refine ⟨aux 1 3, inj 1 3 (by decide), ?_⟩
    rintro ⟨u,_|_⟩ <;> simp [aux, dense, hub]
  | inr x =>
    by_cases h : hub x.2
    · refine ⟨aux 0 2, inj 0 2 (by decide), ?_⟩
      rintro ⟨u,_|_⟩
      · exact ⟨fun eq => h.2 (congrArg Prod.snd eq), Or.inl h⟩
      · exact ⟨fun eq => h.1 (congrArg Prod.snd eq), Or.inl h⟩
    · refine ⟨aux 1 3, inj 1 3 (by decide), ?_⟩
      rintro ⟨u,_|_⟩
      · exact ⟨fun eq => h (eq.symm ▸ (by change hub (3 : Fin 5); unfold hub; decide)), Or.inr (by change hub (3 : Fin 5); unfold hub; decide)⟩
      · exact ⟨fun eq => h (eq.symm ▸ (by change hub (1 : Fin 5); unfold hub; decide)), Or.inr (by change hub (1 : Fin 5); unfold hub; decide)⟩

theorem OMA.solution : type_of% @OMA.S_opg_complexity_of_the_h_factor_problem_c2.main := by
  intro V _ G hg
  refine ⟨?_, ?_, fun x => nbr x, recover, extendFactor⟩
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  · constructor
    · rintro (x|x)
      · exact hg.1 x
      · exact fun h => h.1 rfl
    · rintro (x|x) (y|y) h
      · exact hg.2 x y h
      · exact h
      · exact h
      · exact ⟨Ne.symm h.1, h.2.symm⟩

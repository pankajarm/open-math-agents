import OMAStatements.S_mo_488172
import Mathlib

open OMA.S_mo_488172.CelticTransfer in
theorem OMA.W262.pairs_len {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (l : List α), l.length < k → (pairingsAux k l).length = matchingCount l.length := by
  intro k
  induction k with
  | zero => intro l h; omega
  | succ k ih =>
    intro l hl
    cases l with
    | nil => simp [pairingsAux, matchingCount]
    | cons a xs =>
      simp only [pairingsAux, List.length_flatMap, List.length_map, List.length_cons]
      have : List.map (fun b => (pairingsAux k (xs.erase b)).length) xs =
          List.map (fun _ => matchingCount (xs.length - 1)) xs := by
        apply List.map_congr_left
        intro b hb
        rw [ih _ (by rw [List.length_erase_of_mem hb]; simp at hl; omega),
          List.length_erase_of_mem hb]
      rw [this, List.map_const', List.sum_replicate, smul_eq_mul]
      rcases xs.length with _ | m
      · simp [matchingCount]
      · simp [matchingCount]

open OMA.S_mo_488172.CelticTransfer in
theorem OMA.W262.pairings_len {α : Type*} [DecidableEq α] (l : List α) :
    (pairings l).length = matchingCount l.length :=
  OMA.W262.pairs_len _ _ (Nat.lt_succ_self _)

open OMA.S_mo_488172.CelticTransfer Polynomial in
theorem OMA.W262.coeff_eq {α : Type} [DecidableEq α] (b : Finset α) (γ : α → α) :
    ∀ (ts : List (List α)) (w : α → α) (g : ℕ),
    (transfer b γ ts w).coeff g = ((configurations ts).filter (fun ps => score b γ w ps = g)).length := by
  intro ts
  induction ts with
  | nil =>
    intro w g
    have hs : score b γ w [] = boundaryCount b γ w := rfl
    simp only [transfer, configurations, Polynomial.coeff_X_pow, List.filter_cons, List.filter_nil, hs]
    by_cases h : g = boundaryCount b γ w
    · subst h; simp
    · rw [if_neg h, if_neg (fun h' => h (of_decide_eq_true h').symm)]; rfl
  | cons t ts ih =>
    intro w g
    simp only [transfer, configurations, Polynomial.coeff_list_sum_map, coeff_X_pow_mul',
      ← List.countP_eq_length_filter, List.countP_flatMap]
    congr 1
    apply List.map_congr_left
    intro p _
    have hs : ∀ ps, score b γ w (p :: ps) = (install w p).1 + score b γ (install w p).2 ps :=
      fun _ => rfl
    simp only [Function.comp_def, List.countP_map, hs]
    split_ifs with h
    · rw [ih, ← List.countP_eq_length_filter]
      apply List.countP_congr
      intro ps _
      simp only [decide_eq_true_eq]
      omega
    · symm
      rw [List.countP_eq_zero]
      intro ps _
      simp only [decide_eq_true_eq]
      omega

open OMA.S_mo_488172.CelticTransfer in
theorem OMA.W262.len_eq {α : Type} [DecidableEq α] :
    ∀ (ts : List (List α)),
    (configurations ts).length = (ts.map (fun t => matchingCount t.length)).prod := by
  intro ts
  induction ts with
  | nil => simp [configurations]
  | cons t ts ih =>
    simp only [configurations, List.length_flatMap, List.length_map, ih, List.map_const',
      List.sum_replicate, smul_eq_mul, OMA.W262.pairings_len, List.map_cons, List.prod_cons]

open OMA.S_mo_488172.CelticTransfer Polynomial in
theorem OMA.W262.eval_eq {α : Type} [DecidableEq α] (b : Finset α) (γ : α → α) :
    ∀ (ts : List (List α)) (w : α → α),
    (transfer b γ ts w).eval 1 = (ts.map (fun t => matchingCount t.length)).prod := by
  intro ts
  induction ts with
  | nil => intro w; simp [transfer]
  | cons t ts ih =>
    intro w
    simp only [transfer, Polynomial.eval_listSum, List.map_map, Function.comp_def, eval_mul,
      eval_pow, eval_X, one_pow, one_mul, ih, List.map_const', List.sum_replicate, smul_eq_mul,
      OMA.W262.pairings_len, List.map_cons, List.prod_cons]

open OMA.S_mo_488172.CelticTransfer in
theorem OMA.W262.tiles_prod (n : ℕ) :
    ((OMA.S_mo_488172.CelticSquare.tiles n).map (fun t => matchingCount t.length)).prod = 3^(n*n) := by
  rw [List.prod_eq_pow_card _ 3]
  · simp [OMA.S_mo_488172.CelticSquare.tiles, List.length_flatten, List.map_ofFn, Function.comp_def]
  · intro x hx
    simp [OMA.S_mo_488172.CelticSquare.tiles, OMA.S_mo_488172.CelticSquare.tile] at hx
    obtain ⟨_, _, _, rfl⟩ := hx
    rfl

theorem OMA.W262.sum_ite_card {T : Type*} [Fintype T] (p : T → Prop) [DecidablePred p] :
    (∑ t, if p t then 1 else 0 : ℕ) = Nat.card {t // p t} := by
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

open OMA.S_mo_488172.CelticColors in
theorem OMA.W262.ext_card {B C Q : Type*} [Finite C] [Finite Q] (f : B → C) (c : B → Q)
    (h : agrees f c) : Nat.card (Extension f c) = Nat.card Q ^ Nat.card {z : C // z ∉ Set.range f} := by
  classical
  have e : Extension f c ≃ ({z : C // z ∉ Set.range f} → Q) :=
    { toFun := fun g z => g.1 z.1
      invFun := fun g => ⟨fun z => if hz : z ∈ Set.range f then c hz.choose else g ⟨z, hz⟩, by
        intro b
        have hb : f b ∈ Set.range f := ⟨b, rfl⟩
        dsimp only
        rw [dif_pos hb]
        exact h _ _ hb.choose_spec⟩
      left_inv := by
        intro g
        apply Subtype.ext
        funext z
        by_cases hz : z ∈ Set.range f
        · simp only [dif_pos hz]
          rw [← g.2 hz.choose, hz.choose_spec]
        · simp only [dif_neg hz]
      right_inv := by
        intro g
        funext z
        simp only [dif_neg z.2] }
  rw [Nat.card_congr e, Nat.card_fun]

open OMA.S_mo_488172.CelticColors in
theorem OMA.W262.ext_card0 {B C Q : Type*} (f : B → C) (c : B → Q)
    (h : ¬ agrees f c) : Nat.card (Extension f c) = 0 := by
  have : IsEmpty (Extension f c) := by
    constructor
    intro g
    apply h
    intro i j hij
    rw [← g.2 i, ← g.2 j, hij]
  exact Nat.card_of_isEmpty

open OMA.S_mo_488172.CelticColors in
theorem OMA.W262.color_card {V E B Q : Type} {P : V → Type} (edge : (v : V) → P v → E) (bd : B → E)
    (c : B → Q) (s : Routing P) :
    Nat.card {χ : FixedColor bd c // ∀ v, localOK edge χ.val v (s v)} =
      Nat.card (Extension (component edge s ∘ bd) c) := by
  apply Nat.card_congr
  exact
    { toFun := fun χ => ⟨Quotient.lift χ.1.1 (by
          intro a b hab
          induction hab with
          | rel x y hxy =>
            obtain ⟨v, i, rfl, rfl⟩ := hxy
            exact χ.2 v i
          | refl => rfl
          | symm x y _ ih => exact ih.symm
          | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2), fun b => χ.1.2 b⟩
      invFun := fun g => ⟨⟨g.1 ∘ component edge s, fun b => g.2 b⟩, by
          intro v i
          show g.1 (component edge s _) = g.1 (component edge s _)
          exact congrArg g.1 (Quotient.sound (Relation.EqvGen.rel _ _ ⟨v, i, rfl, rfl⟩))⟩
      left_inv := by intro χ; rfl
      right_inv := by
        intro g
        apply Subtype.ext
        funext z
        induction z using Quotient.ind
        rfl }

open OMA.S_mo_488172.CelticColors in
theorem OMA.W262.prod_card {V E Q : Type} {P : V → Type} [Fintype V] [∀ v, Fintype (P v)]
    (edge : (v : V) → P v → E) (χ : E → Q) [Fintype (Routing P)]
    [DecidablePred (fun s : Routing P => ∀ v, localOK edge χ v (s v))] :
    (∏ v, Nat.card (LocalMatch edge χ v)) =
      ∑ s : Routing P, if (∀ v, localOK edge χ v (s v)) then 1 else 0 := by
  rw [OMA.W262.sum_ite_card, ← Nat.card_pi]
  exact (Nat.card_congr (Equiv.subtypePiEquivPi (p := fun v m => localOK edge χ v m))).symm

open OMA.S_mo_488172.CelticTransfer OMA.S_mo_488172.CelticColors in
open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_488172.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n g
    rw [OMA.W262.len_eq, OMA.W262.tiles_prod]
    unfold OMA.S_mo_488172.CelticSquare.distribution
    rw [OMA.W262.coeff_eq]
    push_cast
    rfl
  · intro n
    unfold OMA.S_mo_488172.CelticSquare.distribution
    rw [OMA.W262.eval_eq, OMA.W262.tiles_prod]
  · intro α _ b γ w ts g
    exact ⟨OMA.W262.coeff_eq b γ ts w g, OMA.W262.len_eq ts⟩
  · intro V E B Q P _ _ _ _ edge bd c
    calc (∑ χ : FixedColor bd c, ∏ v, Nat.card (LocalMatch edge χ.val v))
        = ∑ χ : FixedColor bd c, ∑ s : Routing P,
            (if ∀ v, localOK edge χ.val v (s v) then 1 else 0) :=
          Finset.sum_congr rfl (fun χ _ => OMA.W262.prod_card edge χ.val)
      _ = ∑ s : Routing P, ∑ χ : FixedColor bd c,
            (if ∀ v, localOK edge χ.val v (s v) then 1 else 0) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [OMA.W262.sum_ite_card (fun χ : FixedColor bd c => ∀ v, localOK edge χ.val v (s v)),
            OMA.W262.color_card]
          split_ifs with h
          · exact OMA.W262.ext_card _ _ h
          · exact OMA.W262.ext_card0 _ _ h

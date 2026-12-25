import OMAStatements.S_e_incr_topo
import Mathlib

namespace OMA_H_S
open OMA.S_e_incr_topo
open Relation

lemma acyc_of_topo {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n) (h : IsTopoOrder G ord) :
    IsAcyclic G := by
  intro u hu
  have key : ∀ a b, TransGen G a b → (ord a : ℕ) < ord b := by
    intro a b hab
    induction hab with
    | single h1 => exact h.2 _ _ h1
    | tail _ h1 ih => exact lt_trans ih (h.2 _ _ h1)
  exact lt_irrefl _ (key u u hu)

lemma add_split {n : ℕ} (G : DiGraph n) (u v a b : Fin n) (h : TransGen (addEdge G u v) a b) :
    TransGen G a b ∨ (ReflTransGen G a u ∧ ReflTransGen G v b) := by
  induction h with
  | single h1 =>
    rcases h1 with h1 | ⟨rfl, rfl⟩
    · exact Or.inl (.single h1)
    · exact Or.inr ⟨.refl, .refl⟩
  | tail _ h1 ih =>
    rcases h1 with h1 | ⟨rfl, rfl⟩
    · rcases ih with ih | ⟨i1, i2⟩
      · exact Or.inl (ih.tail h1)
      · exact Or.inr ⟨i1, i2.tail h1⟩
    · rcases ih with ih | ⟨i1, _⟩
      · exact Or.inr ⟨ih.to_reflTransGen, .refl⟩
      · exact Or.inr ⟨i1, .refl⟩

lemma acyc_add {n : ℕ} (G : DiGraph n) (u v : Fin n) (hG : IsAcyclic G) :
    IsAcyclic (addEdge G u v) ↔ ¬ Reachable G v u := by
  constructor
  · intro h hr
    have mono : ∀ a b, ReflTransGen G a b → ReflTransGen (addEdge G u v) a b :=
      fun a b hab => by
        induction hab with
        | refl => exact .refl
        | tail _ h1 ih => exact ih.tail (Or.inl h1)
    exact h u (TransGen.head' (Or.inr ⟨rfl, rfl⟩) (mono _ _ hr))
  · intro hr x hx
    rcases add_split G u v x x hx with h | ⟨h1, h2⟩
    · exact hG x h
    · exact hr (h2.trans h1)

lemma upd {n : ℕ} (G : DiGraph n) (ord : Fin n → Fin n) (u v : Fin n)
    (ht : IsTopoOrder G ord) (hr : ¬ Reachable G v u) :
      IsTopoOrder (addEdge G u v) (mnrUpdate G ord u v) ∧
      ((ord u : ℕ) < ord v →
        mnrUpdate G ord u v = ord ∧ mnrStepCost G ord u v = 0) ∧
      ((ord v : ℕ) ≤ ord u →
        (∀ w : Fin n, ((ord w : ℕ) < ord v ∨ (ord u : ℕ) < ord w) →
          mnrUpdate G ord u v w = ord w) ∧
        (∀ w : Fin n, (ord v : ℕ) ≤ ord w → (ord w : ℕ) ≤ ord u → ¬ Reachable G v w →
          (mnrUpdate G ord u v w : ℕ) ≤ ord w) ∧
        (∀ w : Fin n, (ord v : ℕ) ≤ ord w → (ord w : ℕ) ≤ ord u → Reachable G v w →
          (ord w : ℕ) ≤ mnrUpdate G ord u v w) ∧
        mnrStepCost G ord u v ≤ (ord u : ℕ) - (ord v : ℕ) + 1 ∧
        mnrStepCost G ord u v ≤ n) := by
  classical
  have hinj := ht.1.1
  have hne : u ≠ v := fun h => hr (h ▸ ReflTransGen.refl)
  have card_n : ∀ s : Finset (Fin n), s.card ≤ n := fun s => by
    simpa using s.card_le_univ
  have h1 : (ord u : ℕ) < ord v → mnrUpdate G ord u v = ord ∧ mnrStepCost G ord u v = 0 := by
    intro h
    have e : mnrUpdate G ord u v = ord := by
      unfold mnrUpdate; rw [if_pos h]
    refine ⟨e, ?_⟩
    unfold mnrStepCost
    simp [e]
  by_cases hlt : (ord u : ℕ) < ord v
  · refine ⟨?_, h1, fun h => by omega⟩
    rw [(h1 hlt).1]
    refine ⟨ht.1, ?_⟩
    rintro a b (h | ⟨rfl, rfl⟩)
    · exact ht.2 _ _ h
    · exact hlt
  have hvu : (ord v : ℕ) ≤ ord u := by omega
  -- order facts
  have irr : ∀ x, ¬ mnrLt G ord u v x x := by
    intro x h; unfold mnrLt at h; omega
  have tr : ∀ x y z, mnrLt G ord u v x y → mnrLt G ord u v y z → mnrLt G ord u v x z := by
    intro x y z a b; unfold mnrLt at *; omega
  have tot : ∀ x y, x ≠ y → mnrLt G ord u v x y ∨ mnrLt G ord u v y x := by
    intro x y h
    have : (ord x : ℕ) ≠ ord y := fun e => h (hinj (Fin.ext e))
    unfold mnrLt; omega
  have rk : ∀ w, mnrRank G ord u v w = (Finset.univ.filter (fun z => mnrLt G ord u v z w)).card := by
    intro w; unfold mnrRank; congr
  have rlt : ∀ w, mnrRank G ord u v w < n := by
    intro w
    rw [rk]
    have : (Finset.univ.filter (fun z => mnrLt G ord u v z w)).card < (Finset.univ : Finset (Fin n)).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨w, Finset.mem_univ _, by simp [irr]⟩
    simpa using this
  have val : ∀ w, (mnrUpdate G ord u v w : ℕ) = mnrRank G ord u v w := by
    intro w
    unfold mnrUpdate; rw [if_neg hlt]
    simp [rlt w]
  have mono : ∀ x y, mnrLt G ord u v x y → mnrRank G ord u v x < mnrRank G ord u v y := by
    intro x y h
    rw [rk, rk]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨x, by simp [h], by simp [irr]⟩
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact tr _ _ _ hz h
  have bij : Function.Bijective (mnrUpdate G ord u v) := by
    apply Finite.injective_iff_bijective.1
    intro x y h
    by_contra hxy
    have h' := congrArg Fin.val h
    rw [val, val] at h'
    rcases tot x y hxy with c | c
    · exact absurd (mono _ _ c) (by omega)
    · exact absurd (mono _ _ c) (by omega)
  have ordcard : ∀ w, (Finset.univ.filter (fun z => (ord z : ℕ) < ord w)).card = ord w := by
    intro w
    have : (Finset.univ.filter (fun z => (ord z : ℕ) < ord w)).image ord = Finset.Iio (ord w) := by
      ext a
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro ha
        obtain ⟨z, rfl⟩ := ht.1.2 a
        exact ⟨z, ha, rfl⟩
    rw [← Finset.card_image_of_injective _ hinj, this, Fin.card_Iio]
  have b0 : ∀ w, (ord w : ℕ) < ord v → mnrBlock G ord u v w = 0 := by
    intro w h; unfold mnrBlock; rw [if_pos h]
  have b3 : ∀ w, (ord u : ℕ) < ord w → mnrBlock G ord u v w = 3 := by
    intro w h; unfold mnrBlock; rw [if_neg (by omega), if_pos h]
  have b2 : ∀ w, (ord v : ℕ) ≤ ord w → (ord w : ℕ) ≤ ord u → Reachable G v w →
      mnrBlock G ord u v w = 2 := by
    intro w a b c; unfold mnrBlock; rw [if_neg (by omega), if_neg (by omega), if_pos c]
  have b1 : ∀ w, (ord v : ℕ) ≤ ord w → (ord w : ℕ) ≤ ord u → ¬ Reachable G v w →
      mnrBlock G ord u v w = 1 := by
    intro w a b c; unfold mnrBlock; rw [if_neg (by omega), if_neg (by omega), if_neg c]
  have cls : ∀ w,
      ((ord w : ℕ) < ord v ∧ mnrBlock G ord u v w = 0) ∨
      ((ord u : ℕ) < ord w ∧ mnrBlock G ord u v w = 3) ∨
      ((ord v : ℕ) ≤ ord w ∧ (ord w : ℕ) ≤ ord u ∧ Reachable G v w ∧ mnrBlock G ord u v w = 2) ∨
      ((ord v : ℕ) ≤ ord w ∧ (ord w : ℕ) ≤ ord u ∧ ¬ Reachable G v w ∧ mnrBlock G ord u v w = 1) := by
    intro w
    by_cases a : (ord w : ℕ) < ord v
    · exact Or.inl ⟨a, b0 w a⟩
    by_cases b : (ord u : ℕ) < ord w
    · exact Or.inr (Or.inl ⟨b, b3 w b⟩)
    by_cases c : Reachable G v w
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, c, b2 w (by omega) (by omega) c⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, c, b1 w (by omega) (by omega) c⟩))
  have fix : ∀ w : Fin n, ((ord w : ℕ) < ord v ∨ (ord u : ℕ) < ord w) →
          mnrUpdate G ord u v w = ord w := by
    intro w hw
    apply Fin.ext
    rw [val, rk, ← ordcard w]
    congr 1
    apply Finset.filter_congr
    intro z _
    unfold mnrLt
    rcases cls z with c | c | c | c <;> rcases cls w with d | d | d | d <;> omega
  have left : ∀ w : Fin n, (ord v : ℕ) ≤ ord w → (ord w : ℕ) ≤ ord u → ¬ Reachable G v w →
          (mnrUpdate G ord u v w : ℕ) ≤ ord w := by
    intro w a b c
    rw [val, rk]
    conv_rhs => rw [← ordcard w]
    apply Finset.card_le_card
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    unfold mnrLt at hz
    have := b1 w a b c
    rcases cls z with c | c | c | c <;> omega
  have right : ∀ w : Fin n, (ord v : ℕ) ≤ ord w → (ord w : ℕ) ≤ ord u → Reachable G v w →
          (ord w : ℕ) ≤ mnrUpdate G ord u v w := by
    intro w a b c
    rw [val, rk]
    conv_lhs => rw [← ordcard w]
    apply Finset.card_le_card
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    unfold mnrLt
    have := b2 w a b c
    rcases cls z with c | c | c | c <;> omega
  have cost : mnrStepCost G ord u v ≤ (ord u : ℕ) - (ord v : ℕ) + 1 := by
    unfold mnrStepCost
    have : (Finset.univ.filter (fun w => mnrUpdate G ord u v w ≠ ord w)).image ord
        ⊆ Finset.Icc (ord v) (ord u) := by
      intro a ha
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨w, hw, rfl⟩ := ha
      rw [Finset.mem_Icc]
      by_contra hc
      apply hw
      apply fix
      rw [Fin.le_def, Fin.le_def] at hc
      omega
    have h := Finset.card_le_card this
    rw [Finset.card_image_of_injective _ hinj, Fin.card_Icc] at h
    exact le_trans (by convert h) (by omega)
  refine ⟨⟨bij, ?_⟩, h1, fun _ => ⟨fix, left, right, cost, ?_⟩⟩
  swap
  · unfold mnrStepCost; exact card_n _
  intro a b hab
  rw [val, val]
  apply mono
  unfold mnrLt
  rcases hab with h | ⟨rfl, rfl⟩
  · have := ht.2 _ _ h
    have rr : Reachable G v a → Reachable G v b := fun x => x.tail h
    rcases cls a with c | c | c | c <;> rcases cls b with d | d | d | d <;>
      first
      | omega
      | exact absurd (rr c.2.2.1) d.2.2.1
  · have x := b1 a hvu le_rfl hr
    have y := b2 b le_rfl hvu ReflTransGen.refl
    omega

lemma goe_mono {n : ℕ} (σ : List (Fin n × Fin n)) : ∀ (G : DiGraph n) x y, G x y → graphOfEdges G σ x y := by
  induction σ with
  | nil => intro G x y h; exact h
  | cons e es ih => intro G x y h; exact ih _ _ _ (Or.inl h)

lemma acyc_sub {n : ℕ} (G H : DiGraph n) (h : ∀ x y, G x y → H x y) (a : IsAcyclic H) : IsAcyclic G :=
  fun x hx => a x (by
    have m : ∀ a b, TransGen G a b → TransGen H a b := by
      intro a b hab
      induction hab with
      | single h1 => exact .single (h _ _ h1)
      | tail _ h1 ih => exact ih.tail (h _ _ h1)
    exact m _ _ hx)

lemma run {n : ℕ} (σ : List (Fin n × Fin n)) : ∀ (G : DiGraph n) (ord : Fin n → Fin n),
    IsTopoOrder G ord → IsAcyclic (graphOfEdges G σ) →
    IsTopoOrder (graphOfEdges G σ) (mnrRun G ord σ) ∧ mnrTotalCost G ord σ ≤ σ.length * n := by
  induction σ with
  | nil => intro G ord h _; exact ⟨h, by simp [mnrTotalCost]⟩
  | cons e es ih =>
    intro G ord ht ha
    have a1 : IsAcyclic (addEdge G e.1 e.2) := acyc_sub _ _ (goe_mono es _) ha
    have hr : ¬ Reachable G e.2 e.1 := (acyc_add G _ _ (acyc_of_topo G ord ht)).1 a1
    have u := upd G ord e.1 e.2 ht hr
    have i := ih _ _ u.1 ha
    refine ⟨i.1, ?_⟩
    have c : mnrStepCost G ord e.1 e.2 ≤ n := by
      classical
      unfold mnrStepCost
      exact le_trans (Finset.card_le_univ _) (by simp)
    simp only [mnrTotalCost, List.length_cons, Nat.add_mul, one_mul]
    have := i.2
    omega

lemma empty_acyc (n : ℕ) : IsAcyclic (emptyGraph n) := by
  intro x h
  cases h with
  | single h => exact h
  | tail _ h => exact h

lemma exists_topo {n : ℕ} (G : DiGraph n) (hG : IsAcyclic G) : ∃ ord : Fin n → Fin n, IsTopoOrder G ord := by
  classical
  let l : List (Fin n × Fin n) :=
    (Finset.univ.filter (fun p : Fin n × Fin n => G p.1 p.2)).toList
  have key : ∀ (σ : List (Fin n × Fin n)) (H : DiGraph n) x y,
      graphOfEdges H σ x y ↔ H x y ∨ (x, y) ∈ σ := by
    intro σ
    induction σ with
    | nil => intro H x y; simp [graphOfEdges]
    | cons e es ih =>
      intro H x y
      simp only [graphOfEdges, ih, addEdge, List.mem_cons, Prod.ext_iff, or_assoc]
  have eq : graphOfEdges (emptyGraph n) l = G := by
    funext x y
    apply propext
    rw [key]
    simp [emptyGraph, l]
  have h0 : IsTopoOrder (emptyGraph n) id := ⟨Function.bijective_id, fun _ _ h => h.elim⟩
  have := (run l (emptyGraph n) id h0 (eq ▸ hG)).1
  rw [eq] at this
  exact ⟨_, this⟩

lemma path_trans {n : ℕ} (G : DiGraph n) : ∀ k x, HasPathLen G (k+1) x →
    ∃ f : Fin (k+2) → Fin n, f (Fin.last _) = x ∧ ∀ i j, i < j → TransGen G (f i) (f j) := by
  intro k
  induction k with
  | zero =>
    rintro x ⟨y, h, _⟩
    refine ⟨![y, x], rfl, ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    exact .single h
  | succ k ih =>
    rintro x ⟨y, h, hp⟩
    obtain ⟨f, hf, hm⟩ := ih y hp
    refine ⟨Fin.snoc f x, by simp, ?_⟩
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast i =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rcases eq_or_lt_of_le (Fin.le_last i) with e | e
        · rw [e, hf]; exact .single h
        · have := hm _ _ e
          rw [hf] at this
          exact this.tail h
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.2 (Fin.le_last _))
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact hm _ _ (by simpa using hij)

lemma path_lt {n : ℕ} (G : DiGraph n) (hG : IsAcyclic G) (k : ℕ) (x : Fin n) (h : HasPathLen G k x) : k < n := by
  cases k with
  | zero => exact x.pos
  | succ k =>
    obtain ⟨f, _, hm⟩ := path_trans G k x h
    have : Function.Injective f := by
      intro i j e
      rcases lt_trichotomy i j with c | c | c
      · have := hm _ _ c; rw [e] at this; exact absurd this (hG _)
      · exact c
      · have := hm _ _ c; rw [e] at this; exact absurd this (hG _)
    have := Fintype.card_le_of_injective f this
    simp at this
    omega

lemma le_level {n : ℕ} (G : DiGraph n) (x : Fin n) (k : ℕ) (hk : k < n) (h : HasPathLen G k x) :
    k ≤ level G x := by
  classical
  unfold level
  exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, h⟩)

lemma level_path {n : ℕ} (G : DiGraph n) (x : Fin n) : HasPathLen G (level G x) x ∧ level G x < n := by
  classical
  unfold level
  have ne : ((Finset.range n).filter (fun k => HasPathLen G k x)).Nonempty :=
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 x.pos, trivial⟩⟩
  obtain ⟨k, hk, e⟩ := Finset.exists_mem_eq_sup _ ne id
  rw [e]
  rw [Finset.mem_filter, Finset.mem_range] at hk
  exact ⟨hk.2, hk.1⟩

lemma level_edge {n : ℕ} (G : DiGraph n) (hG : IsAcyclic G) (y x : Fin n) (h : G y x) :
    level G y < level G x := by
  have p : HasPathLen G (level G y + 1) x := ⟨y, h, (level_path G y).1⟩
  exact le_level G x _ (path_lt G hG _ _ p) p

lemma path_mono {n : ℕ} (G H : DiGraph n) (h : ∀ x y, G x y → H x y) : ∀ k x, HasPathLen G k x → HasPathLen H k x := by
  intro k
  induction k with
  | zero => intro x _; trivial
  | succ k ih => rintro x ⟨y, a, b⟩; exact ⟨y, h _ _ a, ih _ b⟩

lemma level_inj_bound {n : ℕ} (G : DiGraph n) (hG : IsAcyclic G) :
    ∑ x : Fin n, level G x ≤ n * (n - 1) / 2 := by
  classical
  obtain ⟨ord, ho⟩ := exists_topo G hG
  have b : ∀ k x, HasPathLen G k x → k ≤ ord x := by
    intro k
    induction k with
    | zero => intro x _; omega
    | succ k ih =>
      rintro x ⟨y, a, c⟩
      have := ih _ c
      have := ho.2 _ _ a
      omega
  calc ∑ x : Fin n, level G x ≤ ∑ x : Fin n, (ord x : ℕ) :=
        Finset.sum_le_sum (fun x _ => b _ _ (level_path G x).1)
    _ = ∑ i : Fin n, (i : ℕ) := Fintype.sum_bijective ord ho.1 _ _ (fun _ => rfl)
    _ = n * (n - 1) / 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]

end OMA_H_S

open OMA.S_e_incr_topo OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_e_incr_topo.main := by
  refine ⟨fun n G ord h => acyc_of_topo G ord h, fun n G u v h => acyc_add G u v h,
    fun n G ord u v h r => upd G ord u v h r, ?_, fun n G h => exists_topo G h,
    fun n G h => ⟨fun x => (level_path G x).2, fun y x a => level_edge G h y x a⟩, ?_, ?_⟩
  · intro n σ h
    exact run σ (emptyGraph n) id ⟨Function.bijective_id, fun _ _ h => h.elim⟩ h
  · intro n m G hs ha
    have sub : ∀ i j : Fin (m+1), i ≤ j → ∀ x y, G i x y → G j x y := by
      intro i j hij
      induction j using Fin.induction with
      | zero =>
        have : i = 0 := le_antisymm hij (Fin.zero_le _)
        subst this; exact fun _ _ h => h
      | succ j ih =>
        rcases eq_or_lt_of_le hij with e | e
        · subst e; exact fun _ _ h => h
        · intro x y h
          exact hs j x y (ih (Fin.le_castSucc_iff.2 e) x y h)
    have mono : ∀ t : Fin m, ∀ x : Fin n, level (G t.castSucc) x ≤ level (G t.succ) x := by
      intro t x
      exact le_level _ _ _ (level_path _ x).2 (path_mono _ _ (hs t) _ _ (level_path _ x).1)
    refine ⟨mono, ?_⟩
    have tele : ∀ (k : ℕ) (f : Fin (k+1) → ℕ), (∀ t : Fin k, f t.castSucc ≤ f t.succ) →
        ∑ t : Fin k, (f t.succ - f t.castSucc) + f 0 = f (Fin.last k) := by
      intro k
      induction k with
      | zero => intro f _; simp
      | succ k ih =>
        intro f hf
        have i := ih (fun i => f i.castSucc) (fun t => by
          have h := hf t.castSucc
          rw [Fin.succ_castSucc] at h
          exact h)
        rw [Fin.sum_univ_castSucc]
        have e : ∑ t : Fin k, (f t.castSucc.succ - f t.castSucc.castSucc)
            = ∑ t : Fin k, (f t.succ.castSucc - f t.castSucc.castSucc) :=
          Finset.sum_congr rfl (fun t _ => by rw [Fin.succ_castSucc])
        have z : f (Fin.castSucc 0) = f 0 := rfl
        have l := hf (Fin.last k)
        have q : (Fin.last k).succ = Fin.last (k+1) := Fin.succ_last k
        rw [q] at l ⊢
        rw [e]
        omega
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum (fun x _ => ?_)) (level_inj_bound _ ha)
    have := tele m (fun i => level (G i) x) (fun t => mono t x)
    omega
  · intro n
    have topo : IsTopoOrder (chainGraph n) id :=
      ⟨Function.bijective_id, fun a b h => by
        unfold chainGraph at h
        simp only [id]; omega⟩
    have ac := acyc_of_topo _ _ topo
    refine ⟨ac, ?_⟩
    have p : ∀ k, ∀ h : k < n, HasPathLen (chainGraph n) k ⟨k, h⟩ := by
      intro k
      induction k with
      | zero => intro _; trivial
      | succ k ih =>
        intro h
        exact ⟨⟨k, by omega⟩, rfl, ih (by omega)⟩
    have e : ∀ x : Fin n, level (chainGraph n) x = x := by
      intro x
      have lo := le_level (chainGraph n) x x x.2 (p x x.2)
      have hi : ∀ k y, HasPathLen (chainGraph n) k y → k ≤ (y : ℕ) := by
        intro k
        induction k with
        | zero => intro y _; omega
        | succ k ih =>
          rintro y ⟨z, a, c⟩
          have := ih _ c
          unfold chainGraph at a
          omega
      have := hi _ _ (level_path (chainGraph n) x).1
      omega
    simp only [e]
    rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]

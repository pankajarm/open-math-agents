import OMAStatements.S_arxiv_2511_02760_c2
import Mathlib

open OMA.S_arxiv_2511_02760_c2

namespace Detour

variable {V E : Type} {r s : E → V}

lemma path_append {a b : List E} {v w : V} :
    IsPath r s (a ++ b) v w ↔ ∃ x, IsPath r s a v x ∧ IsPath r s b x w := by
  induction a generalizing v with
  | nil => simp [IsPath]
  | cons e a ih =>
    simp only [List.cons_append, IsPath, ih]
    constructor
    · rintro ⟨h, x, h1, h2⟩; exact ⟨x, ⟨h, h1⟩, h2⟩
    · rintro ⟨x, ⟨h, h1⟩, h2⟩; exact ⟨h, x, h1, h2⟩

lemma seg {μ : ℕ → E} (h : ∀ i, s (μ i) = r (μ (i + 1))) (n : ℕ) :
    IsPath r s ((List.range n).map μ) (r (μ 0)) (r (μ n)) := by
  induction n with
  | zero => simp [IsPath]
  | succ n ih =>
    rw [List.range_succ, List.map_append, path_append]
    exact ⟨_, ih, rfl, h n⟩

lemma noSources_of_dd (h : DistinctDetours r s) : NoSources r := by
  intro v
  by_contra hv
  have hv' : ∀ e, r e ≠ v := fun e he => hv ⟨e, he⟩
  obtain ⟨ν, x, hx, y, -, hp, e, he, -⟩ := h.2 [] v v rfl hv' (by simp)
  simp only [List.map_nil, List.mem_singleton] at hx
  subst hx
  cases ν with
  | nil => simp at he
  | cons f ν => exact hv' f hp.1

lemma fin_vac (h : NoSources r) : ∀ (μ : List E) (v w : V), IsPath r s μ v w → (∀ e, r e ≠ w) →
    (v :: μ.map s).Nodup →
    ∃ (ν : List E), ∃ x ∈ v :: μ.map s, ∃ y ∈ v :: μ.map s, IsPath r s ν x y ∧ ∃ e ∈ ν, e ∉ μ := by
  intro μ v w _ hw
  obtain ⟨e, he⟩ := h w
  exact absurd he (hw e)

/-- A path all of whose edges lie on a simple infinite path is a segment of it. -/
lemma on_path {μ : ℕ → E} (h : ∀ i, s (μ i) = r (μ (i + 1))) (hi : Function.Injective fun i => r (μ i))
    (l : List E) (i j : ℕ) (hl : IsPath r s l (r (μ i)) (r (μ j))) (he : ∀ e ∈ l, ∃ k, e = μ k) :
    i + l.length = j ∧ l = (List.range l.length).map fun k => μ (i + k) := by
  induction l generalizing i with
  | nil => exact ⟨hi hl, rfl⟩
  | cons e l ih =>
    obtain ⟨h1, h2⟩ := hl
    obtain ⟨k, rfl⟩ := he e (by simp)
    obtain rfl : k = i := hi h1
    rw [h k] at h2
    obtain ⟨h3, h4⟩ := ih (k + 1) h2 fun e he' => he e (by simp [he'])
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    conv_lhs => rw [h4]
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply]
    congr 1; omega

/-- The path `l` with range `v` has no other parallel path. -/
def Uq (r s : E → V) (v : V) (l : List E) : Prop := ∃ w, IsPath r s l v w ∧ ∀ l', IsPath r s l' v w → l' = l

lemma Uq.left {v : V} {a b : List E} (h : Uq r s v (a ++ b)) : Uq r s v a := by
  obtain ⟨w, h1, h2⟩ := h
  obtain ⟨x, h3, h4⟩ := path_append.1 h1
  exact ⟨x, h3, fun l' hl' => List.append_cancel_right (h2 (l' ++ b) (path_append.2 ⟨x, hl', h4⟩))⟩

/-- `l` has arbitrarily long extensions without other parallel path. -/
def Long (r s : E → V) (v : V) (l : List E) : Prop := ∀ n : ℕ, ∃ m : List E, n ≤ m.length ∧ Uq r s v (l ++ m)

lemma Long.next (hf : ∀ v, {e | r e = v}.Finite) {v : V} {l : List E} (h : Long r s v l) :
    ∃ e, Long r s v (l ++ [e]) := by
  by_contra hn
  have hn' : ∀ e, ∃ n : ℕ, ∀ m : List E, n ≤ m.length → ¬ Uq r s v (l ++ [e] ++ m) := by
    intro e
    by_contra h'
    refine hn ⟨e, fun n => ?_⟩
    by_contra h''
    exact h' ⟨n, fun m hm hu => h'' ⟨m, hm, hu⟩⟩
  choose N hN using hn'
  obtain ⟨m0, -, hu0⟩ := h 0
  obtain ⟨x, hx, -⟩ := hu0.left
  obtain ⟨B, hB⟩ := ((hf x).image N).bddAbove
  obtain ⟨m, hm, hu⟩ := h (B + 1)
  cases m with
  | nil => simp at hm
  | cons e m =>
    have hu' : Uq r s v (l ++ [e] ++ m) := by simpa using hu
    refine hN e m ?_ hu'
    obtain ⟨w, hw, -⟩ := hu
    obtain ⟨y, hy, hy'⟩ := path_append.1 hw
    have hxy : y = x := by
      have key : ∀ (l : List E) (v a b : V), IsPath r s l v a → IsPath r s l v b → a = b := by
        intro l
        induction l with
        | nil => intro v a b h1 h2; exact h1.symm.trans h2
        | cons e l ih => intro v a b h1 h2; exact ih _ _ _ h1.2 h2.2
      exact key l v y x hy hx
    have h1 : N e ≤ B := hB ⟨e, hy'.1.trans hxy, rfl⟩
    simp only [List.length_cons] at hm
    omega

/-- Koenig's lemma for paths without other parallel path. -/
lemma koenig (hf : ∀ v, {e | r e = v}.Finite) {v : V} (h : Long r s v []) :
    ∃ μ : ℕ → E, ∀ n, Uq r s v ((List.range n).map μ) := by
  classical
  choose f hf' using fun l : {l // Long r s v l} => Long.next hf l.2
  let L : ℕ → {l // Long r s v l} := fun n => Nat.rec ⟨[], h⟩ (fun _ l => ⟨l.1 ++ [f l], hf' l⟩) n
  refine ⟨fun n => f (L n), fun n => ?_⟩
  have hL : ∀ n, (L n).1 = (List.range n).map fun n => f (L n) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, ← ih]
      rfl
  rw [← hL]
  obtain ⟨m, -, hm⟩ := (L n).2 0
  exact hm.left

lemma dd_long (hf : ∀ v, {e | r e = v}.Finite) (hc : NoCycles r s) (h : DistinctDetours r s) (v : V) :
    ∃ n : ℕ, ∀ μ w, IsPath r s μ v w → n ≤ μ.length → ∃ ν, IsPath r s ν v w ∧ ν ≠ μ := by
  by_contra hn
  have hlong : Long r s v [] := fun n => by
    by_contra h'
    refine hn ⟨n, fun μ w hμ hl => ?_⟩
    by_contra h''
    refine h' ⟨μ, hl, w, hμ, fun l' hl' => ?_⟩
    by_contra h3
    exact h'' ⟨l', hl', h3⟩
  obtain ⟨μ, hμ⟩ := koenig hf hlong
  have hr0 : r (μ 0) = v := by
    obtain ⟨w, h1, -⟩ := hμ 1
    exact h1.1
  have hstep : ∀ i, s (μ i) = r (μ (i + 1)) := fun i => by
    obtain ⟨w, h1, -⟩ := hμ (i + 2)
    rw [List.range_succ, List.range_succ, List.map_append, List.map_append, List.append_assoc] at h1
    obtain ⟨x, -, h2⟩ := path_append.1 h1
    exact h2.2.1.symm
  have hinj : Function.Injective fun i => r (μ i) := by
    have key : ∀ i j, i < j → r (μ i) ≠ r (μ j) := fun i j hij he => by
      have h1 := seg (r := r) (s := s) (μ := fun k => μ (i + k)) (fun k => hstep (i + k)) (j - i)
      simp only [Nat.add_zero, Nat.add_sub_cancel' hij.le] at h1
      rw [← he] at h1
      have h2 := congrArg List.length (hc _ _ h1)
      simp only [List.length_map, List.length_range, List.length_nil] at h2
      omega
    intro i j hij
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd hij (key i j h1)
    · exact h1
    · exact absurd hij.symm (key j i h1)
  obtain ⟨ν, i, j, hν, e, he, hek⟩ := h.1 μ hstep hinj
  have h1 : IsPath r s ((List.range i).map μ ++ ν) v (r (μ j)) :=
    path_append.2 ⟨_, hr0 ▸ seg hstep i, hν⟩
  obtain ⟨w, h2, h3⟩ := hμ (j + 1)
  have h4 : Uq r s v ((List.range j).map μ) := hμ j
  obtain ⟨w', h5, h6⟩ := h4
  have h7 : IsPath r s ((List.range j).map μ) v (r (μ j)) := hr0 ▸ seg hstep j
  have key : ∀ (l : List E) (v a b : V), IsPath r s l v a → IsPath r s l v b → a = b := by
    intro l
    induction l with
    | nil => intro v a b h1 h2; exact h1.symm.trans h2
    | cons e l ih => intro v a b h1 h2; exact ih _ _ _ h1.2 h2.2
  obtain rfl := key _ _ _ _ h5 h7
  have h8 := h6 _ h1
  have h9 : e ∈ (List.range j).map μ := by rw [← h8]; exact List.mem_append_right _ he
  obtain ⟨k, -, hk⟩ := List.mem_map.1 h9
  exact hek k hk.symm

lemma long_dd (hs : NoSources r)
    (h : ∀ v, ∃ n : ℕ, ∀ μ w, IsPath r s μ v w → n ≤ μ.length → ∃ ν, IsPath r s ν v w ∧ ν ≠ μ) :
    DistinctDetours r s := by
  refine ⟨fun μ hμ hi => ?_, fin_vac hs⟩
  obtain ⟨n, hn⟩ := h (r (μ 0))
  obtain ⟨ν, hν, hne⟩ := hn _ _ (seg hμ n) (by simp)
  refine ⟨ν, 0, n, hν, ?_⟩
  by_contra hcon
  have hall : ∀ e ∈ ν, ∃ k, e = μ k := fun e he => by
    by_contra h'
    exact hcon ⟨e, he, fun k hk => h' ⟨k, hk⟩⟩
  obtain ⟨h1, h2⟩ := on_path hμ hi ν 0 n hν hall
  rw [Nat.zero_add] at h1
  simp only [Nat.zero_add, h1] at h2
  exact hne h2

end Detour

open Detour in
theorem OMA.solution : type_of% @OMA.S_arxiv_2511_02760_c2.main := by
  intro V E r s hf
  refine ⟨fun hV => ⟨noSources_of_dd, fun hs => ⟨fun μ _ hi => ?_, fin_vac hs⟩⟩, fun hc =>
    ⟨fun h => ⟨noSources_of_dd h, dd_long hf hc h⟩, fun h => long_dd h.1 h.2⟩⟩
  exact absurd hi (not_injective_infinite_finite _)

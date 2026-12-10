import OMAStatements.S_mo_309644
import Mathlib

namespace OMA.P309644

open OMA.S_mo_309644

theorem stage_succ {α : Type} (step : Set (Set α) → Set (Set α)) (j : ℕ) :
    stage step (j + 1) = stage step j ∪ step (stage step j) := rfl

theorem stage_mono {α : Type} (step : Set (Set α) → Set (Set α)) {j k : ℕ} (h : j ≤ k) :
    stage step j ⊆ stage step k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [stage_succ]; exact Set.subset_union_left)

theorem stage_stab {α : Type} (step : Set (Set α) → Set (Set α)) (j : ℕ)
    (h : stage step (j + 1) = stage step j) : ∀ k, j ≤ k → stage step k = stage step j := by
  intro k hk
  induction hk with
  | refl => rfl
  | step _ ih => rw [stage_succ, ih, ← stage_succ, h]

theorem closed_union {α : Type} {n : ℕ} (f : (Fin n → Set α) → Set α) :
    outputs f (⋃ j, stage (outputs f) j) ⊆ ⋃ j, stage (outputs f) j := by
  rintro v ⟨z, hz, rfl⟩
  have hz' : ∀ i, ∃ j, z i ∈ stage (outputs f) j := fun i => Set.mem_iUnion.mp (hz i)
  choose J hJ using hz'
  let M := Finset.univ.sup J
  refine Set.mem_iUnion.mpr ⟨M + 1, ?_⟩
  rw [stage_succ]
  right
  refine ⟨z, fun i => stage_mono _ (Finset.le_sup (Finset.mem_univ i)) (hJ i), rfl⟩

theorem part1 : ∀ (α : Type) (n : ℕ) (f : (Fin n → Set α) → Set α),
      terminates (outputs f) ↔
        Infinite α ∨ stage (outputs f) (Nat.card α + 1) =
          stage (outputs f) (Nat.card α) := by
  intro α n f
  constructor
  · rintro (⟨_, j, hj, h⟩ | ⟨hinf, _⟩)
    · right
      rw [stage_stab _ j h _ (by omega), stage_stab _ j h _ hj]
    · exact Or.inl hinf
  · intro h
    rcases finite_or_infinite α with hfin | hinf
    · rcases h with h | h
      · exact absurd h (not_infinite_iff_finite.mpr hfin)
      · exact Or.inl ⟨hfin, Nat.card α, le_rfl, h⟩
    · exact Or.inr ⟨hinf, closed_union f⟩

theorem outputs_one {α : Type} (H : Set α → Set α) (S : Set (Set α)) :
    outputs (fun z : Fin 1 → Set α => H (z 0)) S = H '' S := by
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z 0, hz 0, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨fun _ => s, fun _ => hs, rfl⟩

theorem part3 : ¬ ∀ α : Type, Cardinal.mk (obtainable α) = Cardinal.mk α := by
  intro h
  have h1 : Cardinal.mk (obtainable Unit) ≤ 1 := by
    rw [h Unit]
    exact Cardinal.le_one_iff_subsingleton.mpr inferInstance
  have hs := Cardinal.le_one_iff_subsingleton.mp h1
  let f : (Fin 1 → Set Unit) → Set Unit := fun _ => ∅
  have hseed : ({()} : Set Unit) ∈ seed Unit := ⟨(), rfl⟩
  have hE : (∅ : Set Unit) ∈ stage (outputs f) 1 := by
    rw [stage_succ]
    right
    exact ⟨fun _ => {()}, fun _ => hseed, rfl⟩
  have hterm : terminates (outputs f) := by
    left
    refine ⟨inferInstance, 1, by simp, ?_⟩
    rw [stage_succ]
    apply Set.union_eq_left.mpr
    rintro v ⟨z, _, rfl⟩
    exact hE
  have m1 : ({()} : Set Unit) ∈ obtainable Unit := ⟨1, f, hterm, 0, hseed⟩
  have m2 : (∅ : Set Unit) ∈ obtainable Unit := ⟨1, f, hterm, 1, hE⟩
  have := congrArg Subtype.val (hs.elim (⟨_, m1⟩ : obtainable Unit) ⟨_, m2⟩)
  exact Set.singleton_ne_empty () this

end OMA.P309644

namespace OMA.P309644

open OMA.S_mo_309644

def A : ℕ → Set (Fin 3)
  | 0 => {0}
  | 1 => ∅
  | 2 => Set.univ
  | 3 => {0, 1}
  | _ => {1, 2}

theorem A_inj : ∀ a b : ℕ, a ≤ 4 → b ≤ 4 → A a = A b → a = b := by
  intro a b ha hb h
  have h' := Set.ext_iff.mp h
  interval_cases a <;> interval_cases b <;> first
    | rfl
    | (exfalso; have h0 := h' 0; have h1 := h' 1; have h2 := h' 2; simp [A] at h0 h1 h2)

theorem A_nonseed : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → A k ∉ seed (Fin 3) := by
  rintro k hk1 hk4 ⟨a, ha⟩
  have h' := Set.ext_iff.mp ha
  have h0 := h' 0
  have h1 := h' 1
  have h2 := h' 2
  interval_cases k <;> fin_cases a <;> simp [A] at h0 h1 h2

end OMA.P309644

namespace OMA.P309644

open OMA.S_mo_309644

open Classical in
noncomputable def FF (s : Set (Fin 3)) : Set (Fin 3) :=
  if s = A 0 then A 1 else if s = A 2 then A 3 else A 0

open Classical in
noncomputable def GG (s : Set (Fin 3)) : Set (Fin 3) :=
  if s = A 1 then A 2 else if s = A 3 then A 4 else A 0

noncomputable def ff : (Fin 1 → Set (Fin 3)) → Set (Fin 3) := fun z => FF (z 0)
noncomputable def gg : (Fin 1 → Set (Fin 3)) → Set (Fin 3) := fun z => GG (z 0)

theorem A0_seed : A 0 ∈ seed (Fin 3) := ⟨0, rfl⟩

theorem ne_of_idx {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) (h : a ≠ b) : A a ≠ A b :=
  fun e => h (A_inj a b ha hb e)

theorem FF_cases (t : Set (Fin 3)) :
    (t = A 0 ∧ FF t = A 1) ∨ (t = A 2 ∧ FF t = A 3) ∨ FF t = A 0 := by
  unfold FF
  split_ifs with h1 h2
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr (Or.inl ⟨h2, rfl⟩)
  · exact Or.inr (Or.inr rfl)

theorem GG_cases (t : Set (Fin 3)) :
    (t = A 1 ∧ GG t = A 2) ∨ (t = A 3 ∧ GG t = A 4) ∨ GG t = A 0 := by
  unfold GG
  split_ifs with h1 h2
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr (Or.inl ⟨h2, rfl⟩)
  · exact Or.inr (Or.inr rfl)

theorem joint_eq (S : Set (Set (Fin 3))) : joint ff gg S = FF '' S ∪ GG '' S := by
  unfold joint ff gg
  rw [outputs_one, outputs_one]

theorem inv : ∀ j, ∀ s ∈ stage (joint ff gg) j,
    s ∈ seed (Fin 3) ∨ ∃ k, 1 ≤ k ∧ k ≤ j ∧ k ≤ 4 ∧ s = A k := by
  intro j
  induction j with
  | zero => intro s hs; exact Or.inl hs
  | succ j ih =>
    intro s hs
    rw [stage_succ, joint_eq] at hs
    rcases hs with hs | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · rcases ih s hs with h | ⟨k, h1, h2, h3, h4⟩
      · exact Or.inl h
      · exact Or.inr ⟨k, h1, by omega, h3, h4⟩
    · rcases FF_cases t with ⟨_, e⟩ | ⟨et, e⟩ | e
      · exact Or.inr ⟨1, le_rfl, by omega, by omega, e⟩
      · rcases ih t ht with h | ⟨k, h1, h2, h3, h4⟩
        · exact absurd (et ▸ h) (A_nonseed 2 (by omega) (by omega))
        · have := A_inj k 2 h3 (by omega) (h4.symm.trans et)
          exact Or.inr ⟨3, by omega, by omega, by omega, e⟩
      · exact Or.inl (e ▸ A0_seed)
    · rcases GG_cases t with ⟨et, e⟩ | ⟨et, e⟩ | e
      · rcases ih t ht with h | ⟨k, h1, h2, h3, h4⟩
        · exact absurd (et ▸ h) (A_nonseed 1 (by omega) (by omega))
        · have := A_inj k 1 h3 (by omega) (h4.symm.trans et)
          exact Or.inr ⟨2, by omega, by omega, by omega, e⟩
      · rcases ih t ht with h | ⟨k, h1, h2, h3, h4⟩
        · exact absurd (et ▸ h) (A_nonseed 3 (by omega) (by omega))
        · have := A_inj k 3 h3 (by omega) (h4.symm.trans et)
          exact Or.inr ⟨4, by omega, by omega, by omega, e⟩
      · exact Or.inl (e ▸ A0_seed)

theorem FF0 : FF (A 0) = A 1 := by simp [FF]
theorem FF2 : FF (A 2) = A 3 := by
  unfold FF; rw [if_neg (ne_of_idx (by omega) (by omega) (by omega)), if_pos rfl]
theorem GG1 : GG (A 1) = A 2 := by simp [GG]
theorem GG3 : GG (A 3) = A 4 := by
  unfold GG; rw [if_neg (ne_of_idx (by omega) (by omega) (by omega)), if_pos rfl]

theorem mem : ∀ k, k ≤ 4 → A k ∈ stage (joint ff gg) k := by
  have m0 : A 0 ∈ stage (joint ff gg) 0 := A0_seed
  have m1 : A 1 ∈ stage (joint ff gg) 1 := by
    rw [stage_succ, joint_eq]; exact Or.inr (Or.inl ⟨_, m0, FF0⟩)
  have m2 : A 2 ∈ stage (joint ff gg) 2 := by
    rw [stage_succ, joint_eq]; exact Or.inr (Or.inr ⟨_, m1, GG1⟩)
  have m3 : A 3 ∈ stage (joint ff gg) 3 := by
    rw [stage_succ, joint_eq]; exact Or.inr (Or.inl ⟨_, m2, FF2⟩)
  have m4 : A 4 ∈ stage (joint ff gg) 4 := by
    rw [stage_succ, joint_eq]; exact Or.inr (Or.inr ⟨_, m3, GG3⟩)
  intro k hk
  interval_cases k
  · exact m0
  · exact m1
  · exact m2
  · exact m3
  · exact m4

theorem not_term : ¬ terminates (joint ff gg) := by
  rintro (⟨_, j, hj, h⟩ | ⟨hinf, _⟩)
  · simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hj
    have hm := mem (j + 1) (by omega)
    rw [h] at hm
    rcases inv j _ hm with h1 | ⟨k, h1, h2, h3, h4⟩
    · exact A_nonseed (j + 1) (by omega) (by omega) h1
    · have := A_inj (j + 1) k (by omega) h3 h4
      omega
  · exact (not_infinite_iff_finite.mpr inferInstance) hinf

theorem term_f : terminates (outputs ff) := by
  left
  refine ⟨inferInstance, 1, by simp, ?_⟩
  rw [stage_succ (j := 1)]
  apply Set.union_eq_left.mpr
  unfold ff
  rw [outputs_one]
  have hs1 : stage (outputs (fun z : Fin 1 → Set (Fin 3) => FF (z 0))) 1 = seed (Fin 3) ∪ FF '' seed (Fin 3) := by
    rw [stage_succ, outputs_one]; rfl
  rw [hs1]
  have hA1 : A 1 ∈ seed (Fin 3) ∪ FF '' seed (Fin 3) := Or.inr ⟨_, A0_seed, FF0⟩
  have hA0 : A 0 ∈ seed (Fin 3) ∪ FF '' seed (Fin 3) := Or.inl A0_seed
  rintro _ ⟨t, ht, rfl⟩
  have hne : t ≠ A 2 := by
    rintro rfl
    rcases ht with h | ⟨t', ht', e⟩
    · exact A_nonseed 2 (by omega) (by omega) h
    · rcases FF_cases t' with ⟨_, e'⟩ | ⟨et, _⟩ | e'
      · exact ne_of_idx (by omega) (by omega) (by omega) (e'.symm.trans e)
      · exact A_nonseed 2 (by omega) (by omega) (et ▸ ht')
      · exact ne_of_idx (by omega) (by omega) (by omega) (e'.symm.trans e)
  rcases FF_cases t with ⟨_, e⟩ | ⟨et, _⟩ | e
  · rw [e]; exact hA1
  · exact absurd et hne
  · rw [e]; exact hA0

theorem term_g : terminates (outputs gg) := by
  left
  refine ⟨inferInstance, 0, by simp, ?_⟩
  rw [stage_succ (j := 0)]
  apply Set.union_eq_left.mpr
  unfold gg
  rw [outputs_one]
  rintro _ ⟨t, ht, rfl⟩
  rcases GG_cases t with ⟨et, _⟩ | ⟨et, _⟩ | e
  · exact absurd (et ▸ ht) (A_nonseed 1 (by omega) (by omega))
  · exact absurd (et ▸ ht) (A_nonseed 3 (by omega) (by omega))
  · rw [e]; exact A0_seed

theorem part2 : ¬ ∀ (α : Type) (n m : ℕ) (f : (Fin n → Set α) → Set α)
      (g : (Fin m → Set α) → Set α),
      terminates (outputs f) → terminates (outputs g) → terminates (joint f g) :=
  fun h => not_term (h (Fin 3) 1 1 ff gg term_f term_g)

end OMA.P309644

theorem OMA.solution : type_of% @OMA.S_mo_309644.main :=
  ⟨OMA.P309644.part1, OMA.P309644.part2, OMA.P309644.part3⟩

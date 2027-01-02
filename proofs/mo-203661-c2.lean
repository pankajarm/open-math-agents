import OMAStatements.S_mo_203661_c2

open OMA.S_mo_203661_c2
namespace LineResolution

variable {K : Type} [Field K] {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

private def clip (K : Type) [Field K] (V : ℕ → Type) [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] (b : ℕ) : (∀ i, V i) →ₗ[K] (∀ i, V i) :=
  LinearMap.pi fun i => if i < b then LinearMap.proj i else 0

private theorem freeLift (K : Type) [Field K] (V : ℕ → Type) [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] (r : ℕ) : Lifts K V r := by
  intro Y Z _ _ _ _ g h p q hp hpg hq
  choose l hl using fun i => Module.projective_lifting_property (p i) (q i) (hp i)
  have hl' (i : ℕ) (x : ∀ i, V i) : p i (l i x) = q i x :=
    DFunLike.congr_fun (hl i) x
  let s : ∀ i, (∀ l, V l) →ₗ[K] Y i := fun i =>
    Nat.rec (motive := fun j => (∀ l, V l) →ₗ[K] Y j) (l 0)
      (fun j u => ((g j).comp u).comp (clip K V (j+r)) +
        (l (j+1)).comp (LinearMap.id - clip K V (j+r))) i
  have hs (i : ℕ) (x : ∀ i, V i) :
      s (i+1) x = g i (s i (clip K V (i+r) x)) + l (i+1) (x - clip K V (i+r) x) := rfl
  refine ⟨s, ?_, ?_⟩
  · intro i
    induction i with
    | zero => exact fun x _ => hl' 0 x
    | succ i ih =>
      intro x _
      have hc : Cut V (i+r) (clip K V (i+r) x) := by
        intro j hj
        simp [clip, Nat.not_lt.mpr hj]
      rw [hs, map_add, hpg, ih _ hc, ← hq _ _ hc, hl', map_sub, add_sub_cancel]
  · intro i x hx
    have hc : clip K V (i+r) x = x := by
      funext j
      by_cases hj : j < i+r
      · simp [clip, hj]
      · simp [clip, hj, hx j (Nat.le_of_not_lt hj)]
    rw [hs, hc, sub_self, map_zero, add_zero]

variable (f : ∀ i, V i →ₗ[K] V (i+1))

private theorem left (x : ∀ i, V i) (j : ℕ) : aug f j (relation f x) = x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change x (j+1) - f j (x j) + f j (aug f j (relation f x)) = x (j+1)
    rw [ih, sub_add_cancel]

private theorem right (x : ∀ i, V i) : relation f (fun i => aug f i x) = x := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change x (i+1) + f i (aug f i x) - f i (aug f i x) = x (i+1)
    rw [add_sub_cancel_right]

private theorem last (x : ∀ i, V i) (j : ℕ) (hx : ∀ i, i < j → x i = 0) :
    aug f j x = x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change x (j+1) + f j (aug f j x) = x (j+1)
    rw [ih (fun i hi => hx i (by omega)), hx j (by omega), map_zero, add_zero]

end LineResolution
open LineResolution

theorem OMA.solution : type_of% @OMA.S_mo_203661_c2.main := by
  intro K _ V _ _ f
  refine ⟨freeLift _ _ _, freeLift _ _ _, ?_, ?_⟩
  · intro x y h
    funext j
    rw [← left f x j, ← left f y j, h]
  intro j
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy i hi
    cases i with
    | zero => omega
    | succ i =>
      change y (i+1) - f i (y i) = 0
      rw [hy (i+1) (by omega), hy i (by omega), map_zero, sub_zero]
  · intro x hx
    change x (j+1) + f j (aug f j x) = _
    rw [hx (j+1) le_rfl, zero_add]
  · intro v
    refine ⟨Pi.single j v, ?_, ?_⟩
    · intro i hi
      exact Pi.single_eq_of_ne (by omega) v
    · rw [last, Pi.single_eq_same]
      intro i hi
      exact Pi.single_eq_of_ne (by omega) v
  · intro x hx
    constructor
    · intro h
      refine ⟨fun i => aug f i x, ?_, right f x⟩
      intro i hi
      change aug f i x = 0
      induction i, hi using Nat.le_induction with
      | base => exact h
      | succ i hi ih =>
        change x (i+1) + f i (aug f i x) = 0
        rw [hx (i+1) (by omega), ih, map_zero, add_zero]
    · rintro ⟨y, hy, rfl⟩
      rw [left, hy j le_rfl]

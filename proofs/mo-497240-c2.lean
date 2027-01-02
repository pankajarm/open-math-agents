import OMAStatements.S_mo_497240_c2
import Mathlib.Algebra.Field.ZMod

open OMA.S_mo_497240_c2

private theorem tail_eq {p k : ℕ} (c : ZMod p) (f g : ℕ → ZMod p)
    (h : ∀ n ≥ k, f n - c * f (n+1) = g n - c * g (n+1))
    (ev : ∃ N, ∀ n ≥ N, f n = g n) : f k = g k := by
  obtain ⟨N, hN⟩ := ev
  have step (m i : ℕ) (hi : k ≤ i) (hmi : N ≤ i + m) : f i = g i := by
    induction m generalizing i with
    | zero => exact hN i (by omega)
    | succ m ih =>
      have e := h i hi
      rw [ih (i+1) (by omega) (by omega)] at e
      exact sub_left_inj.mp e
  exact step N k le_rfl (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_497240_c2.main := by
  intro p hp ℓ
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    constructor
    · intro n
      obtain ⟨A, ha⟩ := hx.1 n
      obtain ⟨B, hb⟩ := hx.1 (n+1)
      exact ⟨max A B, fun j hj => by
        simp [D, ha j (by omega), hb j (by omega)]⟩
    · intro j
      obtain ⟨A, ha⟩ := hx.2 j
      exact ⟨A, fun n hn => by simp [D, ha n hn, ha (n+1) (by omega)]⟩
  · intro x y hx hy h
    funext n j
    apply tail_eq (k := n) (ℓ : ZMod p) (fun i => x i j) (fun i => y i j)
    · exact fun i _ => congrFun (congrFun h i) j
    · obtain ⟨A, ha⟩ := hx.2 j
      obtain ⟨B, hb⟩ := hy.2 j
      exact ⟨max A B, fun i hi => (ha i (by omega)).trans (hb i (by omega)).symm⟩
  · rw [← ZMod.natCast_eq_zero_iff]
    constructor
    · intro h
      by_contra hc
      let y : Seq p := fun n j => if n = j then 1 else 0
      have hy : Null y := by
        constructor
        · exact fun n => ⟨n+1, fun j hj => if_neg (by omega)⟩
        · exact fun j => ⟨j+1, fun n hn => if_neg (by omega)⟩
      obtain ⟨x, hx, he⟩ := h y hy
      obtain ⟨j, hj⟩ := hx.1 0
      have eqn (n : ℕ) : x n j - ℓ * x (n+1) j = y n j :=
        congrFun (congrFun he n) j
      have van (i : ℕ) (hi : i ≤ j) : x i j = 0 := by
        induction i with
        | zero => exact hj j le_rfl
        | succ i ih =>
          have e := eqn i
          rw [ih (by omega), show y i j = 0 from if_neg (by omega)] at e
          exact (mul_eq_zero.mp (sub_eq_zero.mp e).symm).resolve_left hc
      have after : x (j+1) j = 0 := by
        apply tail_eq (k := j+1) (ℓ : ZMod p) (fun n => x n j) (fun _ => 0)
        · intro n hn
          simpa [y, show n ≠ j by omega] using eqn n
        · exact hx.2 j
      have e := eqn j
      simp [van j le_rfl, after, y] at e
    · exact fun hc y hy => ⟨y, hy, by funext i j; simp [D, hc]⟩

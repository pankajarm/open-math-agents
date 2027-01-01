import OMAStatements.S_mse_229733_c2
import Mathlib.Init

open OMA.S_mse_229733_c2

private theorem peak (P : Int → Prop) (N : Nat) (h0 : P 0) :
    ∃ q : Int, 0 ≤ q ∧ q ≤ N ∧ P q ∧ ∀ k : Int, k ≤ N → P k → k ≤ q := by
  induction N with
  | zero => exact ⟨0,by omega,by omega,h0,fun _ h _ => h⟩
  | succ n ih =>
    by_cases h : P ((n: Int)+1)
    · exact ⟨(n:Int)+1,by omega,by omega,h,fun _ hk _ => by omega⟩
    obtain ⟨q,hq,hqn,hp,hm⟩ := ih
    refine ⟨q,hq,by omega,hp,?_⟩
    intro k hk pk
    have ne : k ≠ (n:Int)+1 := fun e => h (e ▸ pk)
    exact hm k (by omega) pk

theorem OMA.solution : type_of% @OMA.S_mse_229733_c2.main := by
  intro B place flip own other n empty area sw he W
  have hem : margin own other empty = 0 := by
    have h := (sw empty).1
    rw [he] at h
    unfold margin
    omega
  have mono : ∀ m s i j, i ≤ j → W m s j → W m s i := by
    intro m
    induction m with
    | zero => intro s i j hij h; exact Int.le_trans hij h
    | succ m ih =>
      intro s i j hij h
      simp only [W,secure] at h ⊢
      rcases h with ⟨t,ht,hw⟩ | ⟨hb,hp⟩
      · exact Or.inl ⟨t,ht,fun u => hw (ih t _ _ (by omega) u)⟩
      exact Or.inr ⟨Int.le_trans hij hb,fun t ht => ih t _ _ hij (hp t ht)⟩
  let M : Int := ((n*n : Nat) : Int)
  have bounded : ∀ m s, W m s (-M) ∧ ∀ j, W m s j → j ≤ M := by
    have scores (s : B) : -M ≤ margin own other s ∧ margin own other s ≤ M := by
      obtain ⟨hs,hk,hl⟩ := area s
      unfold margin
      have hm : M = ((n*n : Nat) : Int) := rfl
      omega
    intro m
    induction m with
    | zero => exact fun s => ⟨(scores s).1,fun _ h => Int.le_trans h (scores s).2⟩
    | succ m ih =>
      intro s
      simp only [W,secure]
      refine ⟨Or.inr ⟨(scores s).1,fun t _ => (ih t).1⟩,?_⟩
      rintro j (⟨t,_,h⟩|⟨h,_⟩)
      · apply Classical.byContradiction
        intro hj
        exact h (mono m t _ _ (by omega) (ih t).1)
      exact Int.le_trans h (scores s).2
  have draw : ∀ m, W m empty 0 := by
    intro m
    cases m with
    | zero => simpa [W,secure,hem]
    | succ m =>
      simp only [W,secure,hem,he]
      by_cases h : ∀ t, place empty t → W m t 0
      · exact Or.inr ⟨Int.le_refl _,h⟩
      left
      apply Classical.byContradiction
      intro hno
      apply h
      intro t ht
      apply Classical.byContradiction
      intro h0
      exact hno ⟨t,ht,fun u => h0 (mono m t _ _ (by omega) u)⟩
  constructor
  · intro m
    obtain ⟨q,q0,qn,hq,hmax⟩ := peak (W m empty) (n*n) (draw m)
    have test : ∀ k, W m empty k ↔ k ≤ q := by
      intro k
      refine ⟨fun h => hmax k ?_ h, fun h => mono m empty k q h hq⟩
      exact (bounded m empty).2 k h
    exact ⟨q,q0,qn,test,fun j => by rw [test]; omega⟩
  · intro m k hk
    simp only [W,secure,hem]
    exact ⟨fun h => h.resolve_right (fun t => by have := t.1; omega),Or.inl⟩

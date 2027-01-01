import OMAStatements.S_oeis_a131388_c2
import Mathlib.Init

open OMA.S_oeis_a131388_c2

private theorem least (P : Nat → Prop) (n : Nat) (h : P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : ∃ i, i < n ∧ P i
    · obtain ⟨i,hi,hp⟩ := he
      exact ih i hi hp
    · exact ⟨n,h,fun i hi => Nat.le_of_not_gt (fun hlt => he ⟨i,hlt,hi⟩)⟩

private theorem bound (xs : List Int) : ∃ b : Int, ∀ x ∈ xs, x ≤ b := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons a xs ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨max a b,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with h|h
    · omega
    · have := hb x h
      omega

private theorem possible (s : State) : ∃ h, chosen s h := by
  by_cases he : ∃ k, down s k
  · obtain ⟨k,hk⟩ := he
    have hk' := hk.2.1
    obtain ⟨n,hn,hmin⟩ := least (fun i => down s (-(i:Int))) k.natAbs
      (by simpa only [show -(k.natAbs:Int) = k by omega] using hk)
    refine ⟨-(n:Int),Or.inl ⟨hn,fun y hy => ?_⟩⟩
    have hy' := hy.2.1
    have := hmin y.natAbs (by simpa only [show -(y.natAbs:Int) = y by omega] using hy)
    omega
  · obtain ⟨a,ha⟩ := bound s.positions
    obtain ⟨b,hb⟩ := bound s.deltas
    let t := a.natAbs + b.natAbs + s.x.natAbs + 1
    have ht : up s t := by
      unfold t
      refine ⟨by omega,fun h => ?_,fun h => ?_⟩
      · have := hb _ h
        omega
      · have := ha _ h
        omega
    obtain ⟨n,hn,hmin⟩ := least (fun i => up s i) t ht
    refine ⟨n,Or.inr ⟨he,hn,fun y hy => ?_⟩⟩
    have hy' := hy.1
    have := hmin y.natAbs (by simpa only [show (y.natAbs:Int) = y by omega] using hy)
    omega

private theorem single (s : State) (h k : Int) (hh : chosen s h) (hk : chosen s k) :
    h = k := by
  rcases hh with ⟨hd,hm⟩ | ⟨he,hu,hm⟩ <;>
    rcases hk with ⟨kd,km⟩ | ⟨ke,ku,km⟩
  · exact Int.le_antisymm (km h hd) (hm k kd)
  · exact False.elim (ke ⟨h,hd⟩)
  · exact False.elim (he ⟨k,kd⟩)
  · exact Int.le_antisymm (hm k ku) (km h hu)

theorem OMA.solution : type_of% @OMA.S_oeis_a131388_c2.main := by
  intro a d
  let u := Nat.rec (motive := fun _ => State) ⟨a,d,[a],[d]⟩
    (fun _ s => advance s (Classical.choose (possible s)))
  have hu : follows a d u := ⟨rfl, fun n => ⟨_,Classical.choose_spec (possible (u n)),rfl⟩⟩
  refine ⟨u,hu,?_,?_,?_⟩
  · intro v hv
    funext n
    induction n with
    | zero => exact hv.1.trans hu.1.symm
    | succ n ih =>
      obtain ⟨h,hh,eh⟩ := hv.2 n
      obtain ⟨k,hk,ek⟩ := hu.2 n
      rw [ih] at hh eh
      rw [eh,ek,single _ h k hh hk]
  · intro n
    have hpos : ∀ t, 0 ≤ (u t).x ∧ (0 < t → 0 < (u t).x) := by
      intro t
      induction t with
      | zero => rw [hu.1]; simp
      | succ t ih =>
        obtain ⟨h,hh,eh⟩ := hu.2 t
        rw [eh]
        change 0 ≤ (u t).x+h ∧ (0 < t+1 → 0 < (u t).x+h)
        rcases hh with ⟨⟨h',_⟩,_⟩ | ⟨_,⟨h',_⟩,_⟩ <;> omega
    exact (hpos (n+1)).2 (by omega)
  · have hist : ∀ j i, i ≤ j →
        (u i).x ∈ (u j).positions ∧ (u i).d ∈ (u j).deltas := by
      intro j
      induction j with
      | zero =>
        intro i hi
        rw [show i = 0 by omega,hu.1]
        simp
      | succ j ih =>
        intro i hi
        obtain ⟨h,_,eh⟩ := hu.2 j
        by_cases e : i = j+1
        · rw [e,eh]
          simp [advance]
        · obtain ⟨hx,hd⟩ := ih i (by omega)
          rw [eh]
          exact ⟨List.mem_cons_of_mem _ hx,List.mem_cons_of_mem _ hd⟩
    intro i j hij
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨hx,hd⟩ := hist j i (by omega)
      obtain ⟨h,hh,eh⟩ := hu.2 j
      have hf : fresh (u j) h := hh.elim (fun e => e.1.2.2) (fun e => e.2.1.2)
      rw [eh]
      change (u i).x ≠ (u j).x + h ∧ (u i).d ≠ h
      exact ⟨fun e => hf.2 (e ▸ hx),fun e => hf.1 (e ▸ hd)⟩

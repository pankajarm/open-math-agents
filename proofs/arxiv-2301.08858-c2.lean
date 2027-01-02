import OMAStatements.S_arxiv_2301_08858_c2
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open OMA.S_arxiv_2301_08858_c2

private theorem kills {n : ℕ} {W K A : Type} [AddCommGroup K] [AddCommGroup A]
    (r : W → (Fin (n+1) → Bool) → K) (f : K →+ A) :
    orderAtMost r f ↔ filtration r ≤ f.ker := by
  have h (w : W) : f (alt (r w)) = alt (fun b => f (r w b)) := by
    simp only [alt, map_sum, map_zsmul]
  unfold filtration
  rw [AddSubgroup.closure_le]
  constructor
  · intro hf z hz
    obtain ⟨w, rfl⟩ := hz
    change f (alt (r w)) = 0
    rw [h]
    exact hf w
  · intro hf w
    rw [← h]
    exact hf (Set.mem_range_self w)

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_08858_c2.main := by
  intro n W K T _ _ r e P he htype hmultiple
  have hF := (kills r e).mp htype
  constructor
  · intro universal p _ _ x hx _
    let q := QuotientAddGroup.mk' (filtration r)
    have hq : orderAtMost r q := by
      rw [kills]
      change filtration r ≤ (QuotientAddGroup.mk' (filtration r)).ker
      rw [QuotientAddGroup.ker_mk']
    obtain ⟨g, hg, _⟩ := universal _ q hq
    have eq : q x = 0 := by rw [← hg, hx, map_zero]
    exact (QuotientAddGroup.eq_zero_iff x).mp eq
  intro primeTest A _ f hf
  have ker (x : K) (hx : e x = 0) : x ∈ filtration r := by
    obtain ⟨m, hm, hmem, hs⟩ := hmultiple x hx
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases h : m = 1
      · simpa [h, one_nsmul] using hmem
      obtain ⟨p, hp, ⟨k, hk⟩⟩ := Nat.exists_prime_and_dvd h
      have hpP := hs p hp ⟨k, hk⟩
      have hk0 : 0 < k := Nat.pos_of_ne_zero (by intro z; rw [hk, z, Nat.mul_zero] at hm; omega)
      have hlt : k < m := by
        rw [hk]
        simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hk0
      rw [hk, Nat.mul_comm p k, mul_nsmul] at hmem
      have hkmem := primeTest p hpP hp (k • x) (by rw [map_nsmul, hx, nsmul_zero]) hmem
      apply ih k hlt hk0 hkmem
      intro a ha had
      exact hs a ha (had.trans ⟨p, hk.trans (Nat.mul_comm p k)⟩)
  have kerEq : e.ker = filtration r := le_antisymm (fun {_} h => ker _ h) hF
  have same (x y : K) (hxy : e x = e y) : f x = f y := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (kills r f).mp hf
    rw [← kerEq]
    change e (x-y) = 0
    rw [map_sub, hxy, sub_self]
  choose s hs using he
  let g : T →+ A := {
    toFun := fun t => f (s t)
    map_zero' := by
      rw [← map_zero f]
      apply same
      rw [hs, map_zero]
    map_add' := by
      intro a b
      rw [← map_add f]
      apply same
      rw [hs, map_add, hs, hs] }
  have hg (x : K) : g (e x) = f x := same _ _ (hs (e x))
  refine ⟨g, hg, ?_⟩
  intro l hl
  apply AddMonoidHom.ext
  intro t
  rw [← hs t]
  exact (hl _).trans (hg _).symm

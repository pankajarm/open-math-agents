import OMAStatements.S_mo_435668_c2
import Mathlib.SetTheory.Cardinal.Basic

open OMA.S_mo_435668_c2 Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_435668_c2.main := by
  intro K S hk sq prod small reg
  have h1 : 1 < #K := lt_trans Cardinal.one_lt_aleph0 hk
  have iffK : (#K ^< #K = #K) ↔ ∀ b < #K, (2 : Cardinal.{0}) ^ b ≤ #K := by
    constructor
    · intro h b hb
      exact (power_le_power_right (two_le_iff_one_lt.mpr h1)).trans
        ((le_powerlt (#K) hb).trans h.le)
    · intro h
      refine le_antisymm (powerlt_le.mpr ?_) ?_
      · intro b hb
        let X := b.out
        have bx : #X = b := mk_out b
        let e : (Σ i : K, X → S i) → X → K := fun u x => (u.2 x).1
        have sur : Function.Surjective e := by
          intro f
          obtain ⟨i,hi⟩ := reg X (by rw [bx]; exact hb) f
          exact ⟨⟨i,fun x => ⟨f x,hi x⟩⟩,rfl⟩
        calc
          _ = #(X → K) := by simp [bx]
          _ ≤ #(Σ i : K, X → S i) := mk_le_of_surjective sur
          _ = sum (fun i => #(X → S i)) := mk_sigma _
          _ ≤ sum (fun _ : K => #K) := by
            refine Cardinal.sum_le_sum _ _ (fun i => ?_)
            simp only [mk_arrow,lift_id,bx]
            calc
              _ ≤ ((2 : Cardinal.{0}) ^ #(S i)) ^ b :=
                power_le_power_right (cantor _).le
              _ = (2 : Cardinal.{0}) ^ (#(S i) * b) := power_mul.symm
              _ ≤ #K := h _ (prod _ _ (small i) hb)
          _ = #K := by rw [sum_const',sq]
      · simpa only [power_one] using (le_powerlt (#K) h1)
  have necessary (P) (hp : profile (#K) P) : #K ^< #K = #K := by
    obtain ⟨base,low,ma,mono⟩ := hp
    apply iffK.mpr
    intro b hb
    refine (low b hb).trans ?_
    rcases le_total b aleph0 with le|ge
    · exact (mono le).trans base.le
    · exact (ma b hb ge).le
  refine ⟨iffK,necessary,?_⟩
  rintro b hb lt ⟨P,hp⟩
  exact lt.not_ge (iffK.mp (necessary P hp) b hb)

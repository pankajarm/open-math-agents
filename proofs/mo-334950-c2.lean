import OMAStatements.S_mo_334950_c2
import Mathlib

namespace P334950
open OMA.S_mo_334950_c2

variable {E : Type} [NormedAddCommGroup E]

theorem ico {F : ℚ → E} {c : ℚ} (hc : 0 < c) (hF : Function.Periodic F c) {s : E}
    (h : HasSum (fun t : Set.Ico (0 : ℚ) c => F t) s) (u : ℚ) :
    HasSum (fun t : Set.Ico u (u + c) => F t) s ∧ HasSum (fun t : Set.Ioc u (u + c) => F t) s := by
  have : Fact (0 < c) := ⟨hc⟩
  have hq : HasSum hF.lift s := by
    have h' : HasSum (fun t : Set.Ico (0 : ℚ) (0 + c) => F t) s := by rwa [zero_add]
    rw [← (QuotientAddGroup.equivIcoMod hc 0).symm.hasSum_iff]
    exact h'
  constructor
  · rw [← (QuotientAddGroup.equivIcoMod hc u).symm.hasSum_iff] at hq
    exact hq
  · rw [← (QuotientAddGroup.equivIocMod hc u).symm.hasSum_iff] at hq
    exact hq

theorem many {F : ℚ → E} {c : ℚ} (hc : 0 < c) (hF : Function.Periodic F c) {s : E}
    (h : HasSum (fun t : Set.Ico (0 : ℚ) c => F t) s) (u : ℚ) (m : ℕ) :
    HasSum (fun t : Set.Ico u (u + m * c) => F t) (m • s) := by
  induction m with
  | zero =>
    have : IsEmpty (Set.Ico u (u + (0 : ℕ) * c)) := by simp
    rw [zero_smul]
    exact hasSum_empty
  | succ m ih =>
    have hm : 0 ≤ (m : ℚ) * c := by positivity
    have e : Set.Ico u (u + (m + 1 : ℕ) * c) =
        Set.Ico u (u + m * c) ∪ Set.Ico (u + m * c) (u + m * c + c) := by
      rw [Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)]
      congr 1
      push_cast
      ring
    have hd : Disjoint (Set.Ico u (u + m * c)) (Set.Ico (u + m * c) (u + m * c + c)) :=
      Set.Ico_disjoint_Ico_same
    rw [e, add_smul, one_smul]
    exact HasSum.add_disjoint hd ih (ico hc hF h _).1

/-- Affine change of variables with positive slope. -/
theorem affine {F : ℚ → E} (hF : Function.Periodic F 1) {s : E}
    (h : HasSum (fun t : Set.Ico (0 : ℚ) 1 => F t) s) (a : ℕ) (ha : 0 < a) (b d : ℚ) (hd : 0 < d) :
    HasSum (fun t : Set.Ico (0 : ℚ) d => F ((a * t + b) / d)) (a • s) := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hm := many one_pos hF h (b / d) a
  let e : Set.Ico (0 : ℚ) d ≃ Set.Ico (b / d) (b / d + a * 1) :=
    { toFun := fun t => ⟨(a * t + b) / d, by
        obtain ⟨t, h0, h1⟩ := t
        have e1 : (a * t + b) / d = b / d + a * (t / d) := by field_simp; ring
        have h2 : t / d < 1 := (div_lt_one hd).mpr h1
        have h3 : 0 ≤ t / d := div_nonneg h0 hd.le
        change (a * t + b) / d ∈ _
        rw [e1]
        exact ⟨by nlinarith, by nlinarith⟩⟩
      invFun := fun x => ⟨(x * d - b) / a, by
        obtain ⟨x, h0, h1⟩ := x
        have h2 : b ≤ x * d := (div_le_iff₀ hd).mp h0
        have h3 : (x - a) * d < b := by
          rw [← lt_div_iff₀ hd]
          linarith
        refine ⟨div_nonneg (by linarith) ha'.le, ?_⟩
        rw [div_lt_iff₀ ha']
        change x * d - b < d * a
        linarith⟩
      left_inv := fun t => by
        apply Subtype.ext
        change ((a * (t : ℚ) + b) / d * d - b) / a = t
        field_simp
        ring
      right_inv := fun x => by
        apply Subtype.ext
        change (a * (((x : ℚ) * d - b) / a) + b) / d = x
        field_simp
        ring }
  exact e.hasSum_iff.mpr hm

theorem flip {F : ℚ → E} (hF : Function.Periodic F 1) {s : E}
    (h : HasSum (fun t : Set.Ico (0 : ℚ) 1 => F t) s) :
    HasSum (fun t : Set.Ico (0 : ℚ) 1 => F (-t)) s := by
  have h1 := (ico one_pos hF h (-1)).2
  let e : Set.Ico (0 : ℚ) 1 ≃ Set.Ioc (-1 : ℚ) (-1 + 1) :=
    { toFun := fun t => ⟨-t, by have := t.2.1; have := t.2.2; constructor <;> linarith⟩
      invFun := fun t => ⟨-t, by have := t.2.1; have := t.2.2; constructor <;> linarith⟩
      left_inv := fun t => Subtype.ext (neg_neg _)
      right_inv := fun t => Subtype.ext (neg_neg _) }
  exact e.hasSum_iff.mpr h1

end P334950

open OMA.S_mo_334950_c2 P334950 in
theorem OMA.solution : type_of% @OMA.S_mo_334950_c2.main := by
  refine ⟨?_, ?_⟩
  · intro N f μ hμ hf hs p
    have hp : 0 < p := Nat.pos_of_ne_zero fun h0 => by
      obtain ⟨i, -, hi⟩ := Finset.lcm_eq_zero_iff.mp h0
      exact (hμ i).ne' hi
    refine ⟨hp, fun i => ?_⟩
    obtain ⟨m, hm⟩ : μ i ∣ p := Finset.dvd_lcm (Finset.mem_univ i)
    have hq : (p : ℚ) = m * μ i := by rw [hm]; push_cast; ring
    have hμ' : (0 : ℚ) < μ i := by exact_mod_cast hμ i
    have hμr : (μ i : ℝ) ≠ 0 := by exact_mod_cast (hμ i).ne'
    have hF : Function.Periodic (fun t => ‖f i t‖ ^ 2) (μ i : ℚ) := fun t => by
      change ‖f i (t + μ i)‖ ^ 2 = _
      rw [hf i t]
    have h1 := many hμ' hF (hs i).hasSum 0 m
    rw [zero_add, ← hq] at h1
    refine ⟨?_, h1.summable, ?_⟩
    · rw [hq]
      exact (hf i).nat_mul m
    · rw [h1.tsum_eq, nsmul_eq_mul]
      congr 1
      rw [hm]
      push_cast
      field_simp
  · intro f a b d ha hd hf hs
    have hd' : (0 : ℚ) < d := by exact_mod_cast hd
    have hper : Function.Periodic (fun t : ℚ => f ((a * t + b) / d)) (d : ℚ) := by
      intro t
      have e : ((a : ℚ) * (t + d) + b) / d = (a * t + b) / d + a * 1 := by
        field_simp
        ring
      change f ((a * (t + d) + b) / d) = _
      rw [e]
      exact (hf.int_mul a) _
    have key : HasSum (fun t : Period d => f ((a * t + b) / d)) (a.natAbs • ∑' t : Period 1, f t) := by
      have hn : 0 < a.natAbs := Int.natAbs_pos.mpr ha
      rcases lt_or_gt_of_ne ha with h | h
      · have hg : Function.Periodic (fun t => f (-t)) 1 := fun t => by
          change f (-(t + 1)) = f (-t)
          rw [neg_add, ← sub_eq_add_neg]
          exact hf.sub_eq _
        have h1 := affine hg (flip hf hs.hasSum) a.natAbs hn (-b) d hd'
        have hc : ((a.natAbs : ℕ) : ℚ) = -a := by
          have : ((a.natAbs : ℕ) : ℤ) = -a := Int.ofNat_natAbs_of_nonpos h.le
          rw [← Int.cast_natCast, this, Int.cast_neg]
        rw [hc] at h1
        have e : (fun t : Period d => f ((a * t + b) / d)) =
            fun t : Period d => f (-((-(a : ℚ) * t + (-(b : ℚ))) / d)) := by
          funext t
          congr 1
          ring
        rw [e]
        exact h1
      · have h1 := affine hf hs.hasSum a.natAbs hn b d hd'
        have hc : ((a.natAbs : ℕ) : ℚ) = a := by
          have : ((a.natAbs : ℕ) : ℤ) = a := Int.natAbs_of_nonneg h.le
          rw [← Int.cast_natCast, this]
        rw [hc] at h1
        exact h1
    refine ⟨hper, key.summable, ?_⟩
    rw [key.tsum_eq, nsmul_eq_mul]
    congr 1
    rw [← Int.cast_natCast, Int.natCast_natAbs]

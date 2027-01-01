import OMAStatements.S_mo_511767_c2
import Mathlib

namespace Mo511767Aux

open OMA.S_mo_511767_c2

theorem wUp_of_le_one {t : ℝ} (h : t ≤ 1) : wUp t = 0 := by
  have : max (t - 1) 0 = 0 := max_eq_right (by linarith)
  rw [wUp, this, mul_zero]

theorem wUp_of_one_le {t : ℝ} (h : 1 ≤ t) : wUp t = 2 * (t - 1) := by
  have : max (t - 1) 0 = t - 1 := max_eq_left (by linarith)
  rw [wUp, this]

theorem wUp_two : wUp 2 = 2 := by
  rw [wUp_of_one_le (by norm_num : (1:ℝ) ≤ 2)]; norm_num

theorem continuous_wUp : Continuous wUp :=
  continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)

end Mo511767Aux

open Mo511767Aux OMA.S_mo_511767_c2

theorem OMA.solution : type_of% @OMA.S_mo_511767_c2.main := by
  refine ⟨⟨continuous_wUp, ?_, ?_⟩, ⟨by norm_num, by norm_num, ?_, ?_⟩,
    ⟨by norm_num, by norm_num, ?_, ?_⟩, ?_⟩
  · exact wUp_of_le_one (by norm_num)
  · intro s _ hs1
    rw [wUp_of_le_one hs1]; norm_num
  · -- the anticipating control keeps `wUp` inside the interval
    intro t ht0 ht2
    rcases le_total t 1 with h | h
    · rw [wUp_of_le_one h, abs_le]
      constructor <;> linarith
    · rw [wUp_of_one_le h, abs_le]
      constructor <;> linarith
  · intro s t hs hst ht
    rw [abs_le]
    constructor <;> linarith
  · -- the mirrored path with the mirrored control
    intro t ht0 ht2
    show |(-wUp t) + t / 2| ≤ 1
    rcases le_total t 1 with h | h
    · rw [wUp_of_le_one h, abs_le]
      constructor <;> linarith
    · rw [wUp_of_one_le h, abs_le]
      constructor <;> linarith
  · intro s t hs hst ht
    rw [abs_le]
    constructor <;> linarith
  · -- adaptedness forces peak force at least one
    rintro F L hF ⟨hL, -, hup, hlipup⟩ ⟨-, -, hdn, hlipdn⟩
    have hagree : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → wUp s = (fun t => -wUp t) s := by
      intro s _ hs1
      show wUp s = -wUp s
      rw [wUp_of_le_one hs1]; norm_num
    have hκ : F wUp 1 = F (fun t => -wUp t) 1 := hF wUp _ 1 (by norm_num) hagree
    have h1 : |wUp 2 + F wUp 2| ≤ 1 := hup 2 (by norm_num) le_rfl
    have h2 : |(fun t => -wUp t) 2 + F (fun t => -wUp t) 2| ≤ 1 := hdn 2 (by norm_num) le_rfl
    rw [wUp_two, abs_le] at h1
    have h2' : |(-2 : ℝ) + F (fun t => -wUp t) 2| ≤ 1 := by
      simpa [wUp_two] using h2
    rw [abs_le] at h2'
    have h3 : |F wUp 2 - F wUp 1| ≤ L * (2 - 1) :=
      hlipup 1 2 (by norm_num) (by norm_num) le_rfl
    have h4 : |F (fun t => -wUp t) 2 - F (fun t => -wUp t) 1| ≤ L * (2 - 1) :=
      hlipdn 1 2 (by norm_num) (by norm_num) le_rfl
    rw [abs_le] at h3 h4
    rw [hκ] at h3
    linarith [h1.2, h2'.1, h3.1, h4.2]

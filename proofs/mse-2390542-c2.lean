import OMAStatements.S_mse_2390542_c2
import Mathlib

namespace V4_mse2390542

theorem table (n : ℕ) (h3 : 3 ≤ n) (h : n < 200) (hodd : Odd n) :
    ∃ s t u v : ℕ, (s ^ 2 + t ^ 2).Prime ∧ (u ^ 2 + v ^ 2).Prime ∧ n = s + t ∧
        u + v = s + t + 2 ∧ |(s : ℤ) - u| + |(t : ℤ) - v| = 2 := by
  interval_cases n
  · exact ⟨1, 2, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 4, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 6, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 7, 3, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 10, 3, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 10, 4, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 14, 1, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 16, 2, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨4, 15, 5, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 20, 3, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 20, 4, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 24, 1, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 26, 2, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨4, 25, 6, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 26, 5, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨4, 29, 4, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 33, 2, 35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 36, 2, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 37, 3, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 40, 3, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 40, 4, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨4, 41, 5, 42, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 45, 2, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨10, 39, 11, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨8, 43, 8, 45, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨4, 49, 4, 51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 54, 1, 56, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 56, 2, 57, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 57, 3, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 58, 5, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 58, 7, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨9, 56, 11, 56, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 66, 2, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨4, 65, 6, 65, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨6, 65, 8, 65, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 68, 7, 68, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨29, 46, 30, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 72, 5, 74, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨4, 75, 5, 76, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨8, 73, 8, 75, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨4, 79, 4, 81, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 84, 2, 85, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 85, 2, 87, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 87, 3, 88, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 88, 4, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨4, 89, 4, 91, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 94, 2, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 95, 2, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 97, 3, 98, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 98, 3, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨18, 85, 19, 86, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨23, 82, 25, 82, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 102, 7, 102, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨10, 99, 10, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 110, 3, 110, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 110, 3, 112, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 112, 5, 112, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 116, 2, 117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 117, 3, 118, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 118, 4, 119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨4, 119, 4, 121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 124, 1, 126, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 125, 4, 125, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨4, 125, 6, 125, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨15, 116, 15, 118, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨29, 104, 31, 104, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 134, 2, 135, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨2, 135, 2, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 134, 5, 136, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 136, 5, 138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 140, 3, 142, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨11, 134, 11, 136, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 146, 2, 147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨12, 137, 13, 138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 146, 5, 148, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨8, 145, 8, 147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨11, 144, 12, 145, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨12, 145, 14, 145, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 154, 6, 155, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 160, 3, 160, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 158, 7, 158, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨23, 142, 25, 142, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨10, 157, 12, 157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨4, 165, 5, 166, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 170, 3, 170, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨10, 163, 12, 163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨6, 169, 7, 170, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨1, 176, 2, 177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨10, 169, 11, 170, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨6, 175, 8, 175, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨4, 179, 6, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨6, 179, 6, 181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨20, 167, 20, 169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨17, 172, 18, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 188, 3, 190, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨3, 190, 4, 191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨14, 181, 15, 182, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨12, 185, 14, 185, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 192, 8, 193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end V4_mse2390542

theorem OMA.solution : type_of% @OMA.S_mse_2390542_c2.main := by
  refine ⟨fun s t u v => ?_, fun a b hp hodd hlt => ?_⟩
  · constructor
    · rintro ⟨h1, h2⟩
      simp only [Prod.mk.injEq]
      rcases abs_cases ((s : ℤ) - u) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
        rcases abs_cases ((t : ℤ) - v) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> omega
    · rintro (h | h | h) <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
        refine ⟨by ring, ?_⟩ <;> push_cast <;> norm_num
  · have h3 : 3 ≤ a + b := by
      rcases hodd with ⟨k, hk⟩
      by_contra hc
      have hk0 : k = 0 := by omega
      subst hk0
      rcases Nat.add_eq_one_iff.mp hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num at hp
    exact V4_mse2390542.table (a + b) h3 hlt hodd

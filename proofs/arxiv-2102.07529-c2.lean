import OMAStatements.S_arxiv_2102_07529_c2
import Mathlib

namespace WE04B

open OMA.S_arxiv_2102_07529_c2

theorem fun2_ext {u v : Fin 2 → ℤ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  funext i; fin_cases i <;> assumption

theorem basis (u : Fin 2 → ℤ) : ∃! p : ℤ × ℤ, u = p.1 • ga + p.2 • gb := by
  refine ⟨(u 0 + u 1, -u 0), ?_, ?_⟩
  · apply fun2_ext <;> simp [ga, gb]
  · rintro ⟨p, q⟩ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [ga, gb] at h0 h1
    ext <;> simp <;> linarith

theorem kernel (t : Fin 2 → Fin 2 → ℤ) :
    merge t = 0 ↔ ∃ p q : ℤ, t = p • tens ga gb + q • tens gb ga := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [merge] at h0 h1
    refine ⟨-t 1 0, -t 0 1, ?_⟩
    funext i j
    fin_cases i <;> fin_cases j <;> simp [tens, ga, gb, h0] <;> linarith
  · rintro ⟨p, q, rfl⟩
    apply fun2_ext <;> simp [merge, tens, ga, gb] <;> ring

end WE04B

open OMA.S_arxiv_2102_07529_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2102_07529_c2.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, WE04B.basis, WE04B.kernel⟩
  · apply WE04B.fun2_ext <;> simp [mul, ga]
  · apply WE04B.fun2_ext <;> simp [mul, gb]
  · apply WE04B.fun2_ext <;> simp [mul, ga, gb]
  · funext i j; fin_cases i <;> fin_cases j <;> simp [split, tens, ga]
  · funext i j; fin_cases i <;> fin_cases j <;> simp [split, tens, gb]
  · intro u v
    apply WE04B.fun2_ext <;> simp [merge, tens, mul]

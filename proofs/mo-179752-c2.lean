import OMAStatements.S_mo_179752_c2
import Mathlib.Init

open OMA.S_mo_179752_c2

private theorem colours (a b c d e : Int)
    (h₁ : 3 ∣ (c + b - 2 * a)) (h₂ : 3 ∣ (d + c - 2 * b))
    (h₃ : 3 ∣ (e + a - 2 * c)) (h₄ : 3 ∣ (a + e - 2 * d)) :
    3 ∣ (b-a) ∧ 3 ∣ (c-a) ∧ 3 ∣ (d-a) ∧ 3 ∣ (e-a) := by
  obtain ⟨i, hi⟩ := h₁
  obtain ⟨j, hj⟩ := h₂
  obtain ⟨k, hk⟩ := h₃
  obtain ⟨l, hl⟩ := h₄
  have hb : 3 ∣ (b-a) := ⟨l - k - 4*i + 2*j + 3*(b-a), by omega⟩
  obtain ⟨u, hu⟩ := hb
  exact ⟨⟨u, hu⟩, ⟨i-u, by omega⟩, ⟨j-i+3*u, by omega⟩, ⟨k+2*(i-u), by omega⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_179752_c2.main := by
  refine ⟨by decide, ?_, ?_⟩
  · intro c h i hi hi'
    simp [fox, whitehead] at h
    obtain ⟨⟨e1,h1⟩,⟨e2,h2⟩,⟨e3,h3⟩,⟨e4,h4⟩,⟨e5,_⟩⟩ := h
    rw [← e3] at h1
    rw [e4] at h2
    rw [e5] at h3
    rw [← e1, e4] at h4
    obtain ⟨b,d,f,g⟩ := colours (c 1) (c 7) (c 5) (c 9) (c 3) h1 h2 h3 h4
    have cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
        i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (try simp only [← e1, ← e2, ← e3, e4, e5]) <;> first | assumption | omega
  · exact ⟨fun i => if i = 1 then 0 else 1, by simp [fox], by decide⟩

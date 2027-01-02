import OMAStatements.S_mo_100695_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Pi

open OMA.S_mo_100695_c2

private theorem finite_sub {f g : Coeff} (hf : finiteLaurent f) (hg : finiteLaurent g) :
    finiteLaurent (f-g) := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨n,hn⟩ := hg
  refine ⟨max m n, fun i j h => ?_⟩
  by_cases he : f i j = 0
  · have he' : g i j ≠ 0 := by
      intro he'
      exact h (by simp [he, he'])
    have := hn i j he'
    omega
  · have := hm i j he
    omega

private theorem criterion {n : ℤ} {f : Coeff} (hf : finiteLaurent f) :
    coboundary n f ↔ ∀ i j, n < i → i < 0 → n < j → j < 0 → f i j = 0 := by
  constructor
  · rintro ⟨a,b,c,d,_,_,_,_,ha,hb,hc,hd,he⟩ i j hi hi' hj hj'
    rw [he,ha i j hi',hb i j hi,hc i j hj',hd i j hj]
    simp
  · intro h
    obtain ⟨N,hN⟩ := hf
    refine ⟨fun i j => if 0 ≤ i then f i j else 0,
      fun i j => if i < 0 ∧ i ≤ n then -f i j else 0,
      fun i j => if i < 0 ∧ n < i ∧ 0 ≤ j then f i j else 0,
      fun i j => if i < 0 ∧ n < i ∧ j < 0 ∧ j ≤ n then -f i j else 0,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨N, fun i j e => hN i j (by intro hh; simp [hh] at e)⟩
    · exact ⟨N, fun i j e => hN i j (by intro hh; simp [hh] at e)⟩
    · exact ⟨N, fun i j e => hN i j (by intro hh; simp [hh] at e)⟩
    · exact ⟨N, fun i j e => hN i j (by intro hh; simp [hh] at e)⟩
    · intro i j hi; exact if_neg (by omega)
    · intro i j hi; exact if_neg (by omega)
    · intro i j hj; exact if_neg (by omega)
    · intro i j hj; exact if_neg (by omega)
    · intro i j
      by_cases hi : 0 ≤ i
      · simp [hi, not_lt.mpr hi]
      have hi' := lt_of_not_ge hi
      by_cases hn : i ≤ n
      · simp [hi, hi', hn, not_lt.mpr hn]
      have hn' := lt_of_not_ge hn
      by_cases hj : 0 ≤ j
      · simp [hi, hi', hn, hn', hj, not_lt.mpr hj]
      have hj' := lt_of_not_ge hj
      by_cases ht : j ≤ n
      · simp [hi, hi', hn, hn', hj, hj', ht]
      · simp [h i j hn' hi' (lt_of_not_ge ht) hj']

theorem OMA.solution : type_of% @OMA.S_mo_100695_c2.main := by
  intro n
  have hr : finiteLaurent residue := by
    refine ⟨1, fun i j e => ?_⟩
    have h : i = -1 ∧ j = -1 := by
      by_contra h
      exact e (if_neg h)
    omega
  have non (hn : n ≤ -2) : ¬coboundary n residue := by
    intro h
    have e := (criterion hr).mp h (-1) (-1) (by omega) (by omega) (by omega) (by omega)
    simp [residue] at e
  refine ⟨?_, ?_, ?_⟩
  · intro f g hf hg
    rw [criterion (finite_sub hf hg)]
    simp only [Pi.sub_apply, sub_eq_zero]
  · constructor
    · intro h
      by_contra hn
      exact non (by omega) (h residue hr)
    · intro hn f hf
      apply (criterion hf).mpr
      intro i j hi hi' hj hj'
      omega
  · intro hn
    refine ⟨hr, non hn, ?_⟩
    intro z
    have hf : finiteLaurent (z • residue) := by
      obtain ⟨N,hN⟩ := hr
      exact ⟨N, fun i j e => hN i j (by intro h; simp [h] at e)⟩
    rw [criterion hf]
    constructor
    · intro h
      simpa [residue] using h (-1) (-1) (by omega) (by omega) (by omega) (by omega)
    · rintro rfl
      simp

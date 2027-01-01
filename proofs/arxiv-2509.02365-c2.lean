import OMAStatements.S_arxiv_2509_02365_c2
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2509_02365_c2

variable {K : Type} [Field K] {N : ℤ} {ℓ q : K} {χ f : ℤ → K}

private lemma tr (hf : state N ℓ f) (s : ℤ) : state N ℓ (translate s f) := by
  intro k m
  unfold translate
  rw [show k + N*m + s = (k+s) + N*m by omega, hf]

private lemma cl (h : primitive N q χ) (hf : state N ℓ f) : state N ℓ (clock χ f) := by
  intro k m
  unfold clock
  rw [h.2.2.1, hf, mul_left_comm]

private lemma vanishes (h : primitive N q χ) (hf : state N ℓ f) (hz : f 0 = 0)
    {T : (ℤ → K) → (ℤ → K)} (ht : intertwines N ℓ χ T) : T f 0 = 0 := by
  let g := fun k => f k / (χ k - 1)
  have hg : state N ℓ g := by
    intro k m
    unfold g
    rw [h.2.2.1, hf, mul_div_assoc]
  have he : f = fun k => clock χ g k - 1 * g k := by
    funext k
    rw [clock, ← sub_mul]
    by_cases heq : χ k = 1
    · obtain ⟨m,rfl⟩ := h.2.2.2 k heq
      simpa [heq,hz] using hf 0 m
    unfold g
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr heq)]
  rw [he,ht.2.1 _ _ (cl h hg) hg,ht.2.2.2 g hg]
  simp [clock,h.1]

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_02365_c2.main := by
  intro K _ N ℓ q χ _ _ _ h
  constructor
  · intro f hf
    refine ⟨tr hf, cl h hf, ?_⟩
    intro k
    simp [translate,clock,h.2.1,mul_assoc]
  intro T ht
  suffices base : ∃ c : K, ∀ f, state N ℓ f → T f 0 = c * f 0 by
    obtain ⟨c,hc⟩ := base
    refine ⟨c, fun f hf k => ?_⟩
    have hx := hc _ (tr hf k)
    rw [ht.2.2.1 f hf] at hx
    simpa [translate] using hx
  by_cases hex : ∃ e, state N ℓ e ∧ e 0 ≠ 0
  · obtain ⟨e,he,hn⟩ := hex
    refine ⟨T e 0 / e 0, fun f hf => ?_⟩
    let r := f 0 / e 0
    have hg : state N ℓ (fun k => f k - r * e k) := by
      intro k m
      dsimp only
      rw [hf,he]
      ring
    have hz := vanishes h hg (by unfold r; rw [div_mul_cancel₀ _ hn, sub_self]) ht
    rw [ht.2.1 _ _ hf he] at hz
    have hh := sub_eq_zero.mp hz
    rw [hh]
    unfold r
    simp only [div_eq_mul_inv]
    ac_rfl
  refine ⟨0, fun f hf => ?_⟩
  rw [zero_mul]
  exact Classical.byContradiction fun hn => hex ⟨T f, ht.1 f hf, hn⟩

import OMAStatements.S_mo_334100_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_334100_c2

theorem OMA.solution : type_of% @OMA.S_mo_334100_c2.main := by
  intro X d a f h0 hn hs ht hf hder hop hgap
  obtain ⟨c, R, hc, hR, hgap⟩ := hgap
  let e := min (c/3) (1/2)
  have he : 0 < e := lt_min (by linarith) (by norm_num)
  obtain ⟨δ, hδ, hd⟩ := hder e he
  let r := min R δ
  have hr : 0 < r := lt_min hR hδ
  have hrδ : r ≤ δ := min_le_right _ _
  have inj : ∀ x y, d x a < r → d y a < r → f x = f y → x = y := by
    intro x y hx hy hxy
    by_contra hne
    obtain ⟨u,v,hu,hv,huv,hbig⟩ := hgap r hr (min_le_left _ _)
      ⟨x,y,hx,hy,hxy,hne⟩
    have small : ∀ z, d z a < r → d z (f z) < c/3*r := by
      intro z hz
      exact (hd z (hz.trans_le hrδ)).trans_lt
        ((mul_lt_mul_of_pos_left hz he).trans_le
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le))
    have htri := ht u (f v) v
    rw [hs (f v) v, ← huv] at htri
    have hv' := small v hv
    rw [← huv] at hv'
    linarith [small u hu, mul_pos hc hr]
  have lift : ∀ y, ∃ x, (∃ u, d u a < r ∧ f u = y) → d x a < r ∧ f x = y := by
    intro y
    by_cases h : ∃ u, d u a < r ∧ f u = y
    · obtain ⟨u,hu⟩ := h
      exact ⟨u, fun _ => hu⟩
    · exact ⟨a, fun j => (h j).elim⟩
  let g := fun y => Classical.choose (lift y)
  have hleft : ∀ x, d x a < r → g (f x) = x := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := Classical.choose_spec (lift (f x)) ⟨x,hx,rfl⟩
    exact inj _ _ h₁ hx h₂
  obtain ⟨t, hp, ht'⟩ := hop r hr
  have hright : ∀ y, d y a < t → d (g y) a < r ∧ f (g y) = y :=
    fun y hy => Classical.choose_spec (lift y) (ht' y hy)
  refine ⟨g, min r t, lt_min hr hp, ?_, ?_, fun x hx => hleft x (lt_min_iff.mp hx).1,
    fun y hy => (hright y (lt_min_iff.mp hy).2).2⟩
  · simpa only [hf] using hleft a (by rw [h0]; exact hr)
  · intro ε hε
    obtain ⟨u, hu, hsml⟩ := hder (ε/2) (by linarith)
    refine ⟨min t (u/2), lt_min hp (by linarith), ?_⟩
    intro y hy
    obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp hy
    obtain ⟨hgy, hfy⟩ := hright y hy₁
    have hhalf := (hd _ (hgy.trans_le hrδ)).trans
      (mul_le_mul_of_nonneg_right (show e ≤ 1/2 from min_le_right _ _) (hn _ _))
    rw [hfy] at hhalf
    have hb : d (g y) a ≤ 2 * d y a := by linarith [ht (g y) y a]
    have hfinal := hsml (g y) (by linarith)
    rw [hfy, hs (g y) y] at hfinal
    linarith [mul_le_mul_of_nonneg_left hb hε.le]

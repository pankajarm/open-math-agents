import OMAStatements.S_arxiv_2009_04606_c2
import Mathlib

namespace ChiW
open OMA.S_arxiv_2009_04606_c2

variable {C : Type} [Fintype C]

lemma att_of (F : Set (ColGraph C)) (r : ℕ) (hr : 0 < r) (f : Fin r → C) (h : ∀ H ∈ F, ¬ Fits f H) : Attained F r := by
  intro n
  refine ⟨SimpleGraph.turanGraph n r, fun v => f ⟨v % r, Nat.mod_lt _ hr⟩, le_rfl, ?_⟩
  rintro H hH ⟨e, _, h1, h2⟩
  refine h H hH ⟨fun v => ⟨(e v : ℕ) % r, Nat.mod_lt _ hr⟩, fun u v huv hp => ?_, h2⟩
  exact h1 u v huv (Fin.ext_iff.1 hp)

lemma of_att (F : Set (ColGraph C)) (r : ℕ) (hr : 0 < r) (h : Attained F r) : ∃ f : Fin r → C, ∀ H ∈ F, ¬ Fits f H := by
  classical
  by_contra hc
  push Not at hc
  choose H hF hfit using hc
  let N := Finset.univ.sup fun f => (H f).size
  have hN : ∀ f, (H f).size ≤ N := fun f => Finset.le_sup (f := fun f => (H f).size) (Finset.mem_univ f)
  let M := Fintype.card C * N + 1
  obtain ⟨G, c, hG, hn⟩ := h (r * M)
  -- the `j`-th vertex of class `i`
  have hlt : ∀ (i : Fin r) (j : Fin M), (i : ℕ) + r * j < r * M := by
    intro i j
    calc (i : ℕ) + r * j < r + r * j := by have := i.2; omega
      _ = r * (j + 1) := by ring
      _ ≤ r * M := Nat.mul_le_mul_left _ j.2
  let g : Fin r → Fin M → Fin (r * M) := fun i j => ⟨i + r * j, hlt i j⟩
  have gmod : ∀ i j, (g i j : ℕ) % r = i := by
    intro i j
    change ((i : ℕ) + r * j) % r = i
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
  have ginj : ∀ i, Function.Injective (g i) := by
    intro i a b hab
    have : (i : ℕ) + r * a = i + r * b := Fin.ext_iff.1 hab
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hr (by omega))
  have hp : ∀ i : Fin r, ∃ y : C, N ≤ (Finset.univ.filter fun j : Fin M => c (g i j) = y).card := by
    intro i
    have : Nonempty C := ⟨c (g i ⟨0, Nat.succ_pos _⟩)⟩
    exact Fintype.exists_le_card_fiber_of_mul_le_card (fun j : Fin M => c (g i j)) (by simp [M])
  choose f hf using hp
  have he : ∀ i : Fin r, ∃ e : Fin N → Fin M, Function.Injective e ∧ ∀ x, c (g i (e x)) = f i := by
    intro i
    obtain ⟨e⟩ : Nonempty (Fin N ↪ {j : Fin M // j ∈ Finset.univ.filter fun j : Fin M => c (g i j) = f i}) := by
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_fin, Fintype.card_coe]; exact hf i
    exact ⟨fun x => (e x).1, fun a b hab => e.injective (Subtype.ext hab), fun x => (Finset.mem_filter.1 (e x).2).2⟩
  choose e he1 he2 using he
  obtain ⟨p, hp1, hp2⟩ := hfit f
  refine hn _ (hF f) ⟨fun v => g (p v) (e (p v) (Fin.castLE (hN f) v)), ?_, ?_, ?_⟩
  · intro a b hab
    have h1 : p a = p b := by
      have := congrArg (fun x : Fin (r * M) => (x : ℕ) % r) hab
      simp only [gmod] at this
      exact Fin.ext this
    dsimp only at hab
    rw [h1] at hab
    exact Fin.castLE_injective (hN f) (he1 _ (ginj _ hab))
  · intro u v huv
    apply hG
    change (g _ _ : ℕ) % r ≠ (g _ _ : ℕ) % r
    rw [gmod, gmod]
    exact fun h => hp1 u v huv (Fin.ext h)
  · intro v
    exact (he2 _ _).trans (hp2 v)

lemma bound (F : Set (ColGraph C)) (H : C → ColGraph C) (hH : ∀ c, H c ∈ F ∧ ∀ v, (H c).col v = c) (r : ℕ)
    (f : Fin r → C) (hf : ∀ H ∈ F, ¬ Fits f H) : r ≤ ∑ c, ((H c).size - 1) := by
  classical
  have h1 : ∀ c, (Finset.univ.filter fun i => f i = c).card ≤ (H c).size - 1 := by
    intro c
    by_contra hc
    obtain ⟨e⟩ : Nonempty (Fin (H c).size ↪ {i : Fin r // i ∈ Finset.univ.filter fun i => f i = c}) := by
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_fin, Fintype.card_coe]; omega
    refine hf _ (hH c).1 ⟨fun v => (e v).1, fun u v huv hp => ?_, fun v => ?_⟩
    · exact huv.ne (e.injective (Subtype.ext hp))
    · rw [(hH c).2 v]; exact (Finset.mem_filter.1 (e v).2).2
  calc r = (Finset.univ : Finset (Fin r)).card := by simp
    _ = ∑ c, (Finset.univ.filter fun i => f i = c).card :=
        Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
    _ ≤ _ := Finset.sum_le_sum fun c _ => h1 c

lemma chi_le (F : Set (ColGraph C)) (H : C → ColGraph C) (hH : ∀ c, H c ∈ F ∧ ∀ v, (H c).col v = c) :
    chi F ≤ 1 + ∑ c, ((H c).size - 1) := by
  unfold chi
  rw [add_comm]
  gcongr
  apply sSup_le
  rintro x (rfl | ⟨r, hr, rfl, h⟩)
  · exact bot_le
  · obtain ⟨f, hf⟩ := of_att F r hr h
    exact_mod_cast bound F H hH r f hf

lemma chi_top (F : Set (ColGraph C)) (c : C) (h : ∀ H ∈ F, ∃ v, H.col v ≠ c) : chi F = ⊤ := by
  have : ∀ r : ℕ, (r : ℕ∞) ≤ chi F := by
    intro r
    have h1 : Attained F (r + 1) := att_of F (r + 1) r.succ_pos (fun _ => c) (by
      rintro H hH ⟨p, _, hp⟩
      obtain ⟨v, hv⟩ := h H hH
      exact hv (hp v).symm)
    have h2 : ((r + 1 : ℕ) : ℕ∞) ≤ sSup {x : ℕ∞ | x = 0 ∨ ∃ r : ℕ, 0 < r ∧ x = r ∧ Attained F r} :=
      le_sSup (Or.inr ⟨r + 1, r.succ_pos, rfl, h1⟩)
    refine le_trans ?_ (h2.trans le_self_add)
    exact_mod_cast r.le_succ
  exact ENat.eq_top_iff_forall_ge.2 this

end ChiW

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04606_c2.main := by
  intro C _ F
  refine ⟨fun r hr => ⟨ChiW.of_att F r hr, fun ⟨f, hf⟩ => ChiW.att_of F r hr f hf⟩, ⟨?_, ?_⟩, ChiW.chi_le F⟩
  · intro ht
    by_contra hc
    push Not at hc
    choose H hF hc using hc
    have := ChiW.chi_le F H fun c => ⟨hF c, hc c⟩
    rw [ht] at this
    exact absurd (this.trans_lt (by exact_mod_cast ENat.coe_lt_top (1 + ∑ c, ((H c).size - 1)))) (lt_irrefl _)
  · rintro ⟨c, hc⟩
    exact ChiW.chi_top F c hc

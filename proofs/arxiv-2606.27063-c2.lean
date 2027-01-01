import OMAStatements.S_arxiv_2606_27063_c2
import Mathlib

namespace P2606
open OMA.S_arxiv_2606_27063_c2 Module

variable {k : Type} [Field k] {V E : Type} {s t : E → V}

/-- The standard map whose kernel is `Hom(X, Y)` and whose cokernel is `Ext¹(X, Y)`. -/
def dl (X Y : Rep k s t) :
    (∀ v, X.space v →ₗ[k] Y.space v) →ₗ[k] (∀ e, X.space (s e) →ₗ[k] Y.space (t e)) where
  toFun f e := f (t e) ∘ₗ X.map e - Y.map e ∘ₗ f (s e)
  map_add' f g := by
    funext e; ext x; simp; abel
  map_smul' c f := by
    funext e; ext x; simp [smul_sub]

/-- The extension of `X` by `Y` given by a cocycle. -/
def extRep (X Y : Rep k s t) (c : ∀ e, X.space (s e) →ₗ[k] Y.space (t e)) : Rep k s t where
  space v := Y.space v × X.space v
  map e := LinearMap.prod (Y.map e ∘ₗ LinearMap.fst k _ _ + c e ∘ₗ LinearMap.snd k _ _)
    (X.map e ∘ₗ LinearMap.snd k _ _)

lemma dl_surj (X Y : Rep k s t) (h : ExtZero X Y) : Function.Surjective (dl X Y) := by
  intro c
  obtain ⟨r, hr⟩ := h (extRep X Y (fun e => c e))
    ⟨fun v => LinearMap.inl k _ _, fun e => LinearMap.ext fun x => Prod.ext
      (show Y.map e x = Y.map e x + c e 0 by simp) (show (0 : X.space (t e)) = X.map e 0 by simp)⟩
    ⟨fun v => LinearMap.snd k _ _, fun e => rfl⟩
    (fun v => LinearMap.inl_injective) (fun v => LinearMap.snd_surjective)
    (fun v => Function.Exact.inl_snd)
  refine ⟨fun v => LinearMap.fst k (Y.space v) (X.space v) ∘ₗ r.app v, ?_⟩
  funext e
  ext x
  have h1 := congrArg Prod.fst (LinearMap.congr_fun (r.comm e) x)
  have h2 : (r.app (s e) x).2 = x := LinearMap.congr_fun (hr (s e)) x
  have h1' : (r.app (t e) (X.map e x)).1
      = Y.map e (r.app (s e) x).1 + c e (r.app (s e) x).2 := h1
  rw [h2] at h1'
  change (r.app (t e) (X.map e x)).1 - Y.map e (r.app (s e) x).1 = c e x
  rw [h1']; abel

/-- Euler form on dimension vectors. -/
def euler [Fintype V] [Fintype E] (s t : E → V) (x y : V → ℚ) : ℚ :=
  ∑ v, x v * y v - ∑ e, x (s e) * y (t e)

noncomputable def dimv (X : Rep k s t) : V → ℚ := fun v => (finrank k (X.space v) : ℚ)

lemma ker_dim [Fintype V] [Fintype E] (X Y : Rep k s t) (h : ExtZero X Y) :
    (finrank k (LinearMap.ker (dl X Y)) : ℚ) = euler s t (dimv X) (dimv Y) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (dl X Y)
  rw [LinearMap.range_eq_top.mpr (dl_surj X Y h), finrank_top, finrank_pi_fintype,
    finrank_pi_fintype] at h1
  simp only [finrank_linearMap] at h1
  have h2 : ((∑ e, finrank k (X.space (s e)) * finrank k (Y.space (t e)) : ℕ) : ℚ)
      + finrank k (LinearMap.ker (dl X Y))
      = ((∑ v, finrank k (X.space v) * finrank k (Y.space v) : ℕ) : ℚ) := by exact_mod_cast h1
  push_cast at h2
  simp only [euler, dimv]
  linarith

lemma euler_sum [Fintype V] [Fintype E] (s t : E → V) {ι : Type} (S : Finset ι) (c : ι → ℚ)
    (x : ι → V → ℚ) (y : V → ℚ) :
    euler s t (∑ l ∈ S, c l • x l) y = ∑ l ∈ S, c l * euler s t (x l) y := by
  simp only [euler, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma ker_zero (X Y : Rep k s t) (h : ∀ f : Hom X Y, ∀ v, f.app v = 0) :
    finrank k (LinearMap.ker (dl X Y)) = 0 := by
  have : LinearMap.ker (dl X Y) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro f hf
    funext v
    exact h ⟨f, fun e => sub_eq_zero.mp (congrFun hf e)⟩ v
  rw [this, finrank_bot]

lemma ker_pos [Finite V] (X : Rep k s t) (h : ∃ v, Nontrivial (X.space v)) :
    0 < finrank k (LinearMap.ker (dl X X)) := by
  have := Fintype.ofFinite V
  obtain ⟨v, hv⟩ := h
  have hm : (fun v => LinearMap.id : ∀ v, X.space v →ₗ[k] X.space v) ∈ LinearMap.ker (dl X X) := by
    rw [LinearMap.mem_ker]; funext e; ext x; simp [dl]
  have : Nontrivial (LinearMap.ker (dl X X)) := by
    refine ⟨⟨_, hm⟩, 0, fun h0 => ?_⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : X.space v)
    have h1 := congrFun (congrArg Subtype.val h0) v
    exact hx (LinearMap.congr_fun h1 x)
  exact finrank_pos

end P2606

open P2606 OMA.S_arxiv_2606_27063_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_27063_c2.main := by
  intro k _ V E _ _ s t ι X hb hh he
  have hli : LinearIndependent ℚ (fun l => dimv (X l)) := by
    rw [linearIndependent_iff']
    intro S c hc m hm
    have h1 := euler_sum s t S c (fun l => dimv (X l)) (dimv (X m))
    rw [hc, Finset.sum_eq_single_of_mem m hm] at h1
    · have h2 : euler s t (0 : V → ℚ) (dimv (X m)) = 0 := by simp [euler]
      rw [h2, ← ker_dim _ _ (he m m)] at h1
      have h3 : (0 : ℚ) < Module.finrank k (LinearMap.ker (dl (X m) (X m))) := by
        exact_mod_cast ker_pos (X m) (hb m).1
      rcases mul_eq_zero.mp h1.symm with h | h
      · exact h
      · exact absurd h h3.ne'
    · intro l _ hl
      rw [← ker_dim _ _ (he l m), ker_zero _ _ (hh l m hl)]; simp
  have hf : Finite ι := hli.finite
  refine ⟨hf, ?_⟩
  have := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card]
  simpa using hli.fintype_card_le_finrank

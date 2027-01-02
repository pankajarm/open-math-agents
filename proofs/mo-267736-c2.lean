import OMAStatements.S_mo_267736_c2
import Mathlib

namespace P267736

open OMA.S_mo_267736_c2

variable {K A : Type} [Field K] [Ring A] [Algebra K A] {𝒜 : ℤ → Submodule K A}
  [GradedAlgebra 𝒜] {d : A →ₗ[K] A} {η : A}

lemma d_eta (h : IsCDGA 𝒜 d) (h1 : η ∈ 𝒜 1) (h0 : d η = 0) (x : A) : d (η * x) = -(η * d x) := by
  rw [h.leibniz 1 η h1 x, h0]; simp

lemma eta_sq (h2 : (2 : K) ≠ 0) (h : IsCDGA 𝒜 d) (h1 : η ∈ 𝒜 1) : η * η = 0 := by
  have h3 := h.comm 1 1 η h1 η h1
  have h4 : η * η = -(η * η) := by simpa using h3
  have h5 : (2 : K) • (η * η) = 0 := by
    rw [two_smul]; nth_rewrite 2 [h4]; exact add_neg_cancel _
  exact (smul_eq_zero.1 h5).resolve_left h2

lemma eta_mem (h1 : η ∈ 𝒜 1) {k : ℤ} {z : A} (hz : z ∈ 𝒜 (k - 1)) : η * z ∈ 𝒜 k := by
  have := SetLike.mul_mem_graded h1 hz
  rwa [show (1 : ℤ) + (k - 1) = k by ring] at this

/-- Closed series of degree `k`. -/
abbrev Cyc (𝒜 : ℤ → Submodule K A) (d : A →ₗ[K] A) (η : A) (k : ℤ) : Type :=
  {f : ℕ → A // (∀ n, f n ∈ 𝒜 k) ∧ twisted d η f = 0}

lemma cyc_zero {k : ℤ} (f : Cyc 𝒜 d η k) : d (f.1 0) = 0 := congrFun f.2.2 0
lemma cyc_succ {k : ℤ} (f : Cyc 𝒜 d η k) (n : ℕ) : d (f.1 (n + 1)) + η * f.1 n = 0 :=
  congrFun f.2.2 (n + 1)

lemma exists_step (hη : η * η = 0) (h : IsCDGA 𝒜 d) (h1 : η ∈ 𝒜 1) (h0 : d η = 0) {k : ℤ}
    (hv : AomotoVanishes 𝒜 d η k) (f : Cyc 𝒜 d η k) :
    ∃ (w z : A) (g : Cyc 𝒜 d η k), w ∈ 𝒜 (k - 1) ∧ z ∈ 𝒜 (k - 1) ∧ d w = 0 ∧
      f.1 0 = η * w + d z ∧ g.1 0 = f.1 1 - η * z ∧ ∀ n, g.1 (n + 1) = f.1 (n + 2) := by
  obtain ⟨w, hw, z, hz, hdw, hx⟩ := hv (f.1 0) (f.2.1 0) (cyc_zero f)
    ⟨-f.1 1, (𝒜 k).neg_mem (f.2.1 1), by
      rw [map_neg, neg_eq_iff_add_eq_zero]; exact cyc_succ f 0⟩
  let g : ℕ → A := fun n => match n with
    | 0 => f.1 1 - η * z
    | n + 1 => f.1 (n + 2)
  refine ⟨w, z, ⟨g, ?_, ?_⟩, hw, hz, hdw, hx, rfl, fun _ => rfl⟩
  · rintro (_ | n)
    · exact (𝒜 k).sub_mem (f.2.1 1) (eta_mem h1 hz)
    · exact f.2.1 _
  · funext n
    rcases n with _ | _ | n
    · change d (f.1 1 - η * z) = 0
      have h3 := cyc_succ f 0
      have h4 : η * f.1 0 = η * d z := by rw [hx, mul_add, ← mul_assoc, hη, zero_mul, zero_add]
      rw [map_sub, d_eta h h1 h0, sub_neg_eq_add, ← h4]; exact h3
    · change d (f.1 2) + η * (f.1 1 - η * z) = 0
      rw [mul_sub, ← mul_assoc, hη, zero_mul, sub_zero]; exact cyc_succ f 1
    · exact cyc_succ f (n + 2)

lemma exact_series (hη : η * η = 0) (h : IsCDGA 𝒜 d) (h1 : η ∈ 𝒜 1) (h0 : d η = 0) {k : ℤ}
    (hv : AomotoVanishes 𝒜 d η k) (f : Cyc 𝒜 d η k) :
    ∃ g : ℕ → A, (∀ n, g n ∈ 𝒜 (k - 1)) ∧ twisted d η g = tMul f.1 := by
  choose w z s hw hz hdw hx hs0 hs using exists_step hη h h1 h0 hv
  let F : ℕ → Cyc 𝒜 d η k := fun n => s^[n] f
  have hF : ∀ n, F (n + 1) = s (F n) := fun n => Function.iterate_succ_apply' s n f
  have shift : ∀ m i, (F m).1 (i + 1) = f.1 (m + i + 1) := by
    intro m
    induction m with
    | zero => intro i; rw [zero_add]; rfl
    | succ m ih =>
      intro i
      rw [hF, hs, ih (i + 1)]; congr 1; ring
  let g : ℕ → A := fun n => match n with
    | 0 => w (F 0)
    | n + 1 => w (F (n + 1)) + z (F n)
  refine ⟨g, ?_, ?_⟩
  · rintro (_ | n)
    · exact hw _
    · exact (𝒜 (k - 1)).add_mem (hw _) (hz _)
  · funext n
    rcases n with _ | _ | n
    · exact hdw _
    · change d (w (F 1) + z (F 0)) + η * w (F 0) = f.1 0
      rw [map_add, hdw, zero_add, add_comm, ← hx]; rfl
    · change d (w (F (n + 2)) + z (F (n + 1))) + η * (w (F (n + 1)) + z (F n)) = f.1 (n + 1)
      have e1 := hx (F (n + 1))
      have e2 : (F (n + 1)).1 0 = f.1 (n + 1) - η * z (F n) := by
        rw [hF, hs0]; congr 1; exact shift n 0
      rw [map_add, hdw, zero_add, mul_add]
      rw [e2] at e1
      rw [← add_assoc, add_comm (d _), ← e1, sub_add_cancel]

end P267736

open P267736 OMA.S_mo_267736_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_267736_c2.main := by
  intro K A _ _ _ 𝒜 _ d η h2 h h1 h0
  have hη := eta_sq h2 h h1
  refine ⟨⟨hη, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro f
    funext n
    rcases n with _ | _ | n
    · exact h.sq _
    · change d (d (f 1) + η * f 0) + η * d (f 0) = 0
      rw [map_add, h.sq, d_eta h h1 h0, zero_add, neg_add_cancel]
    · change d (d (f (n + 2)) + η * f (n + 1)) + η * (d (f (n + 1)) + η * f n) = 0
      rw [map_add, h.sq, d_eta h h1 h0, zero_add, mul_add, ← mul_assoc, hη, zero_mul, add_zero,
        neg_add_cancel]
  · intro x hx; rw [d_eta h h1 h0, hx, mul_zero, neg_zero]
  · intro z; exact ⟨-(η * z), by rw [map_neg, d_eta h h1 h0, neg_neg]⟩
  · intro k x hx hdx
    constructor
    · rintro ⟨f, hf, rfl, -, h3⟩
      refine ⟨-f 1, (𝒜 k).neg_mem (hf 1), ?_⟩
      rw [map_neg, neg_eq_iff_add_eq_zero]; exact h3
    · rintro ⟨u, hu, hdu⟩
      refine ⟨fun n => if n = 0 then x else -u, fun n => ?_, rfl, hdx, ?_⟩
      · dsimp only; split_ifs
        · exact hx
        · exact (𝒜 k).neg_mem hu
      · change d (-u) + η * x = 0
        rw [map_neg, hdu, neg_add_cancel]
  · intro k hv f hf hc
    exact exact_series hη h h1 h0 hv ⟨f, hf, hc⟩

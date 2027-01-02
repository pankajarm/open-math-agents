import OMAStatements.S_mo_433367_c2
import Mathlib

namespace P433367
open OMA.S_mo_433367_c2 Filter Topology

theorem level {ℓ : ℕ} {J : Type} [AddCommGroup J] (x : Tate ℓ J) (n : ℕ) : ℓ ^ n • x.1 n = 0 := by
  induction n with
  | zero => simpa using x.2.1
  | succ n ih => rw [pow_succ, mul_smul, x.2.2 n, ih]

theorem smul_level {ℓ : ℕ} {J : Type} [AddCommGroup J] (x : Tate ℓ J) (n : ℕ) : (ℓ ^ n • x).1 n = 0 := by
  simpa using level x n

theorem main2 {ℓ : ℕ} {J K : Type} [AddCommGroup J] [NormedField K] (f : Tate ℓ J →+ K)
    (h : 1 ≤ ‖(ℓ : K)‖) (hf : Cont f) : f = 0 := by
  ext x
  by_contra hx
  have hx' : 0 < ‖f x‖ := norm_pos_iff.2 hx
  obtain ⟨n, hn⟩ := hf _ hx'
  have := hn _ (smul_level x n)
  rw [map_nsmul, nsmul_eq_mul, Nat.cast_pow, norm_mul, norm_pow] at this
  have h1 : 1 ≤ ‖(ℓ : K)‖ ^ n := one_le_pow₀ h
  nlinarith

section
variable (ℓ : ℕ) [Fact ℓ.Prime]

abbrev Q := ℚ_[ℓ] ⧸ (PadicInt.subring ℓ).toAddSubgroup

theorem mk_zero (a : ℚ_[ℓ]) : ((a : Q ℓ) = 0) ↔ ‖a‖ ≤ 1 := by
  rw [QuotientAddGroup.eq_zero_iff]; rfl

noncomputable def seq (x : Tate ℓ (Q ℓ)) (n : ℕ) : ℚ_[ℓ] := (ℓ : ℚ_[ℓ]) ^ n * (x.1 n).out

theorem out_mk (q : Q ℓ) : ((q.out : ℚ_[ℓ]) : Q ℓ) = q := Quotient.out_eq' q

theorem step (x : Tate ℓ (Q ℓ)) (n m : ℕ) :
    ‖seq ℓ x (n + m) - seq ℓ x n‖ ≤ ‖(ℓ : ℚ_[ℓ])‖ ^ n := by
  have hz : ∀ m, ℓ ^ m • x.1 (n + m) = x.1 n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_smul, ← add_assoc, x.2.2, ih]
  have h1 : ‖(ℓ : ℚ_[ℓ]) ^ m * (x.1 (n + m)).out - (x.1 n).out‖ ≤ 1 := by
    rw [← mk_zero, QuotientAddGroup.mk_sub, out_mk]
    have : (((ℓ : ℚ_[ℓ]) ^ m * (x.1 (n + m)).out : ℚ_[ℓ]) : Q ℓ) = ℓ ^ m • x.1 (n + m) := by
      conv_rhs => rw [← out_mk ℓ (x.1 (n + m))]
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, Nat.cast_pow]
    rw [this, hz, sub_self]
  have h2 : seq ℓ x (n + m) - seq ℓ x n
      = (ℓ : ℚ_[ℓ]) ^ n * ((ℓ : ℚ_[ℓ]) ^ m * (x.1 (n + m)).out - (x.1 n).out) := by
    unfold seq; ring
  rw [h2, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) h1

theorem lt_one : ‖(ℓ : ℚ_[ℓ])‖ < 1 := Padic.norm_p_lt_one

theorem tendsto0 : Tendsto (fun n : ℕ => ‖(ℓ : ℚ_[ℓ])‖ ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (lt_one ℓ)

theorem conv (x : Tate ℓ (Q ℓ)) : ∃ a, Tendsto (seq ℓ x) atTop (𝓝 a) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (fun n => ‖(ℓ : ℚ_[ℓ])‖ ^ n) ?_ (tendsto0 ℓ))
  intro n m hnm
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [dist_comm, dist_eq_norm]
  exact step ℓ x n c

noncomputable def lim (x : Tate ℓ (Q ℓ)) : ℚ_[ℓ] := (conv ℓ x).choose
theorem lim_spec (x : Tate ℓ (Q ℓ)) : Tendsto (seq ℓ x) atTop (𝓝 (lim ℓ x)) := (conv ℓ x).choose_spec

theorem lim_near (x : Tate ℓ (Q ℓ)) (n : ℕ) : ‖lim ℓ x - seq ℓ x n‖ ≤ ‖(ℓ : ℚ_[ℓ])‖ ^ n := by
  have h := ((lim_spec ℓ x).sub_const (seq ℓ x n)).norm
  refine le_of_tendsto h (eventually_atTop.2 ⟨n, fun m hm => ?_⟩)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact step ℓ x n c

/-- any sequence of lifts has the same limit -/
theorem lim_lift (x : Tate ℓ (Q ℓ)) (a : ℕ → ℚ_[ℓ]) (ha : ∀ n, ((a n : ℚ_[ℓ]) : Q ℓ) = x.1 n) :
    Tendsto (fun n => (ℓ : ℚ_[ℓ]) ^ n * a n) atTop (𝓝 (lim ℓ x)) := by
  have h : Tendsto (fun n => (ℓ : ℚ_[ℓ]) ^ n * a n - seq ℓ x n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto0 ℓ)
    unfold seq
    rw [← mul_sub, norm_mul, norm_pow]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [← mk_zero, QuotientAddGroup.mk_sub, out_mk, ha, sub_self]
  simpa using h.add (lim_spec ℓ x)

noncomputable def f : Tate ℓ (Q ℓ) →+ ℚ_[ℓ] := AddMonoidHom.mk' (lim ℓ) fun x y => by
  refine tendsto_nhds_unique (lim_lift ℓ (x + y) (fun n => (x.1 n).out + (y.1 n).out) fun n => ?_) ?_
  · rw [QuotientAddGroup.mk_add, out_mk, out_mk]; rfl
  · simpa [mul_add, seq] using (lim_spec ℓ x).add (lim_spec ℓ y)

theorem f_cont : Cont (f ℓ) := by
  intro ε hε
  obtain ⟨n, hn⟩ := ((tendsto0 ℓ).eventually (gt_mem_nhds hε)).exists
  refine ⟨n, fun x hx => lt_of_le_of_lt ?_ hn⟩
  have h1 : ‖(x.1 n).out‖ ≤ 1 := by rw [← mk_zero, out_mk, hx]
  have h2 : ‖seq ℓ x n‖ ≤ ‖(ℓ : ℚ_[ℓ])‖ ^ n := by
    unfold seq; rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) h1
  have h3 : lim ℓ x = (lim ℓ x - seq ℓ x n) + seq ℓ x n := by ring
  change ‖lim ℓ x‖ ≤ _
  rw [h3]
  exact (Padic.nonarchimedean _ _).trans (max_le (lim_near ℓ x n) h2)

theorem f_ne : f ℓ ≠ 0 := by
  have h0 : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
  let x : Tate ℓ (Q ℓ) := ⟨fun n => (((ℓ : ℚ_[ℓ]) ^ n)⁻¹ : ℚ_[ℓ]), by
    refine ⟨(mk_zero ℓ _).2 (by simp), fun n => ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    congr 1
    field_simp; ring⟩
  intro h
  have h1 : lim ℓ x = 0 := DFunLike.congr_fun h x
  have h2 := lim_lift ℓ x (fun n => ((ℓ : ℚ_[ℓ]) ^ n)⁻¹) fun n => rfl
  have h3 : (fun n : ℕ => (ℓ : ℚ_[ℓ]) ^ n * ((ℓ : ℚ_[ℓ]) ^ n)⁻¹) = fun _ => 1 := by
    funext n; exact mul_inv_cancel₀ (pow_ne_zero _ h0)
  rw [h3, h1] at h2
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)
end

end P433367

theorem OMA.solution : type_of% @OMA.S_mo_433367_c2.main := by
  intro ℓ _
  refine ⟨?_, ?_, P433367.f ℓ, P433367.f_cont ℓ, P433367.f_ne ℓ⟩
  · intro J k Ω _ _ _ _ P h hP
    ext ω x
    obtain ⟨n, hn⟩ := hP ω
    have := hn _ (P433367.smul_level x n)
    rw [map_nsmul, nsmul_eq_mul, Nat.cast_pow] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ h)
  · intro J K Ω _ _ _ _ P h hP
    ext ω x
    exact DFunLike.congr_fun (P433367.main2 (P ω) h (hP ω)) x

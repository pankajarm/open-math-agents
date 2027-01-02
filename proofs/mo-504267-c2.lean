import OMAStatements.S_mo_504267_c2
import Mathlib

namespace DZ1

open Polynomial

/-- quadratic over a ring -/
noncomputable def quad (R : Type*) [CommRing R] (b c : ℤ) : R[X] := X ^ 2 + C (b : R) * X + C (c : R)

lemma eval_quad {R : Type*} [CommRing R] (b c : ℤ) (x : R) :
    (quad R b c).eval x = x ^ 2 + b * x + c := by simp [quad]

lemma natDegree_quad (R : Type*) [CommRing R] [Nontrivial R] (b c : ℤ) : (quad R b c).natDegree = 2 := by
  unfold quad; compute_degree!

lemma irr_iff (K : Type*) [Field K] (b c : ℤ) :
    Irreducible (quad K b c) ↔ ∀ x : K, x ^ 2 + b * x + c ≠ 0 := by
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [natDegree_quad]) (by rw [natDegree_quad]; norm_num),
    Multiset.eq_zero_iff_forall_notMem]
  have h0 : quad K b c ≠ 0 := by
    intro h; have := natDegree_quad K b c; rw [h] at this; simp at this
  refine forall_congr' fun x => ?_
  rw [mem_roots h0, IsRoot.def, eval_quad]

variable {p : ℕ} [hp : Fact p.Prime]

lemma toZMod_eq_zero_iff (z : ℤ_[p]) : PadicInt.toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

lemma root_int_of_root (b c : ℤ) (x : ℚ_[p]) (hx : x ^ 2 + b * x + c = 0) : ‖x‖ ≤ 1 := by
  by_contra h
  push Not at h
  have hb : ‖((b : ℚ_[p]))‖ ≤ 1 := Padic.norm_int_le_one b
  have hc : ‖((c : ℚ_[p]))‖ ≤ 1 := Padic.norm_int_le_one c
  have h1 : ‖(b : ℚ_[p]) * x + c‖ ≤ ‖x‖ := by
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; nlinarith [norm_nonneg x]
    · linarith
  have h2 : x ^ 2 = -((b : ℚ_[p]) * x + c) := by linear_combination hx
  have h3 : ‖x ^ 2‖ = ‖x‖ * ‖x‖ := by rw [norm_pow]; ring
  rw [h2, norm_neg] at h3
  nlinarith [norm_nonneg x]

lemma zmod_root_of_padic (b c : ℤ) (x : ℚ_[p]) (hx : x ^ 2 + b * x + c = 0) :
    ∃ r : ZMod p, r ^ 2 + b * r + c = 0 := by
  have hle := root_int_of_root b c x hx
  let y : ℤ_[p] := ⟨x, hle⟩
  have hy : y ^ 2 + b * y + c = 0 := by
    apply Subtype.ext
    simp only [y, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_intCast,
      PadicInt.coe_zero]
    exact hx
  refine ⟨PadicInt.toZMod y, ?_⟩
  have := congrArg PadicInt.toZMod hy
  simpa using this

lemma padic_root_of_zmod (b c : ℤ) (hp2 : p ≠ 2) (hd : ¬ (p : ℤ) ∣ b ^ 2 - 4 * c)
    (r : ZMod p) (hr : r ^ 2 + b * r + c = 0) :
    ∃ x : ℚ_[p], x ^ 2 + b * x + c = 0 := by
  let a : ℤ_[p] := (r.val : ℤ_[p])
  have ha : PadicInt.toZMod a = r := by simp [a]
  let F : ℤ_[p][X] := quad ℤ_[p] b c
  have hFa : F.aeval a = a ^ 2 + b * a + c := by
    simp [F, quad] <;> tauto
  have hF'a : F.derivative.aeval a = 2 * a + b := by
    simp [F, quad]; left; norm_num
  have hn1 : ‖F.aeval a‖ < 1 := by
    rw [← toZMod_eq_zero_iff, hFa]; simpa [ha] using hr
  have hdisc : ((b : ZMod p) ^ 2 - 4 * c) ≠ 0 := by
    intro h
    apply hd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact h
  have hn2 : ‖F.derivative.aeval a‖ = 1 := by
    rw [hF'a]
    have hle := PadicInt.norm_le_one (2 * a + (b : ℤ_[p]))
    refine le_antisymm hle (not_lt.mp fun hlt => ?_)
    rw [← toZMod_eq_zero_iff] at hlt
    simp only [map_add, map_mul, map_ofNat, map_intCast, ha] at hlt
    apply hdisc
    linear_combination (2 * r + b) * hlt - 4 * hr
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := F) (a := a) (by rw [hn2]; simpa using hn1)
  refine ⟨(z : ℚ_[p]), ?_⟩
  have hz' : z ^ 2 + b * z + c = 0 := by simpa [F, quad] using hz
  have := congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) hz'
  simpa using this

end DZ1

theorem OMA.solution : type_of% @OMA.S_mo_504267_c2.main := by
  intro p _ b c hp2 hd
  change Irreducible (DZ1.quad (ZMod p) b c) ↔ Irreducible (DZ1.quad ℚ_[p] b c)
  rw [DZ1.irr_iff, DZ1.irr_iff]
  constructor
  · intro h x hx
    obtain ⟨r, hr⟩ := DZ1.zmod_root_of_padic b c x hx
    exact h r hr
  · intro h r hr
    obtain ⟨x, hx⟩ := DZ1.padic_root_of_zmod b c hp2 hd r hr
    exact h x hx

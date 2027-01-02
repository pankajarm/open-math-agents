import OMAStatements.S_mo_227807_c2
import Mathlib

namespace OMA.S_mo_227807_c2
namespace P4
open Polynomial

lemma nil_sa {A : Type} [Ring A] [StarRing A] (h0 : ∀ a : A, star a * a = 0 → a = 0) :
    ∀ (n : ℕ) (x : A), star x = x → x ^ n = 0 → x = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hn
    rcases n with _ | _ | n
    · rw [pow_zero] at hn
      rw [← mul_one x, hn, mul_zero]
    · simpa using hn
    · refine ih (n + 1) (by omega) x hx (h0 _ ?_)
      rw [star_pow, hx, ← pow_add, show n + 1 + (n + 1) = n + 1 + 1 + n by ring, pow_add, hn, zero_mul]

lemma semis {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (h0 : ∀ a : A, star a * a = 0 → a = 0) : IsSemisimpleRing A := by
  have : IsArtinianRing A := IsArtinianRing.of_finite ℂ A
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
  intro x hx
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := A)
  have h1 : star x * x ∈ Ring.jacobson A := Ideal.mul_mem_left _ _ hx
  have h2 : (star x * x) ^ n = 0 := by
    have := Ideal.pow_mem_pow h1 n
    rw [hn] at this
    exact this
  exact h0 x (nil_sa h0 n _ (by simp) h2)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

lemma op0 (a : H →L[ℂ] H) (h : star a * a = 0) : a = 0 := by
  ext v
  have h1 : inner ℂ ((star a * a) v) v = inner ℂ (a v) (a v) := by
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rw [h] at h1
  simpa using h1.symm

/-- the range projection of a self-adjoint element, inside the algebra -/
lemma range_proj (B : StarSubalgebra ℂ (H →L[ℂ] H)) (d : H →L[ℂ] H) (hd : d ∈ B) (hs : star d = d) :
    ∃ e ∈ B, e * d = d ∧ e * e = e ∧ star e = e ∧ ∃ r : H →L[ℂ] H, e = d * r ∧ e = r * d := by
  have hint : IsIntegral ℂ d := Algebra.IsIntegral.isIntegral d
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly ℂ d) (minpoly.ne_zero hint) 0
  set k := rootMultiplicity 0 (minpoly ℂ d)
  rw [map_zero, sub_zero] at hq hnd
  have hq0 : q.coeff 0 ≠ 0 := fun h => hnd (X_dvd_iff.2 h)
  set w : H →L[ℂ] H := aeval d q with hw
  have h1 : d ^ k * w = 0 := by
    have := minpoly.aeval ℂ d
    rw [hq, map_mul, map_pow, aeval_X] at this
    exact this
  have hdw : d * w = 0 := by
    have hker : ∀ (n : ℕ) (u : H →L[ℂ] H), d ^ (n + 1) * u = 0 → d * u = 0 := by
      intro n
      induction n with
      | zero => intro u hu; simpa using hu
      | succ n ih =>
        intro u hu
        apply ih
        apply op0
        rw [star_mul, star_pow, hs]
        have : star u * d ^ (n + 1) * (d ^ (n + 1) * u) = star u * d ^ n * (d ^ (n + 1 + 1) * u) := by
          rw [pow_succ' d (n + 1), pow_succ d n]; simp only [mul_assoc]
        rw [this, hu, mul_zero]
    rcases hk : k with _ | n
    · rw [hk, pow_zero, one_mul] at h1; rw [h1, mul_zero]
    · rw [hk] at h1; exact hker n w h1
  have hw2 : w = d * aeval d q.divX + algebraMap ℂ _ (q.coeff 0) := by
    conv_lhs => rw [hw, ← Polynomial.X_mul_divX_add q]
    rw [map_add, map_mul, aeval_X, aeval_C]
  set r : H →L[ℂ] H := (-(q.coeff 0)⁻¹) • aeval d q.divX with hr
  have hcomm : Commute d r := by
    have : Commute d (aeval d q.divX) := by
      have := Polynomial.aeval_X (R := ℂ) d
      conv_lhs => rw [← this]
      exact (Commute.all X q.divX).map (aeval d)
    exact this.smul_right _
  have hmain : d * (d * r) = d := by
    rw [hw2, mul_add, ← Algebra.commutes, ← Algebra.smul_def] at hdw
    have h3 : d * (d * aeval d q.divX) = -(q.coeff 0 • d) := eq_neg_of_add_eq_zero_left hdw
    rw [hr, mul_smul_comm, mul_smul_comm, h3, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hq0, one_smul]
  have hrB : r ∈ B := by
    refine B.smul_mem ?_ _
    have : aeval d q.divX ∈ Algebra.adjoin ℂ {d} := Polynomial.aeval_mem_adjoin_singleton ℂ d
    exact (Algebra.adjoin_le (S := B.toSubalgebra) (by simpa using hd)) this
  have h4 : (d * r) * d = d := by rw [mul_assoc, ← hcomm.eq]; exact hmain
  have h5 : star (d * r) = d * r := by
    have h6 : d * star (d * r) = d := by
      have := congrArg star h4
      rw [star_mul, hs] at this
      exact this
    have h7 : (d * r) * star (d * r) = d * r := by
      nth_rewrite 1 [hcomm.eq]
      rw [mul_assoc, h6, ← hcomm.eq]
    rw [← h7, star_mul, star_star]
  exact ⟨d * r, B.mul_mem hd hrB, h4, by rw [← mul_assoc, h4], h5, r, rfl, hcomm.eq⟩

lemma rank_lt (e f : H →L[ℂ] H) (hfe : f * e = e) (v : H) (hv : f v = v) (hv0 : v ≠ 0) (hev : e v = 0) (hee : e * e = e) :
    Module.finrank ℂ (LinearMap.range e.toLinearMap) < Module.finrank ℂ (LinearMap.range f.toLinearMap) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne ?_ ?_
  · rintro _ ⟨u, rfl⟩
    exact ⟨e u, congrArg (fun t : H →L[ℂ] H => t u) hfe⟩
  · intro h
    have : v ∈ LinearMap.range e.toLinearMap := by rw [h]; exact ⟨v, hv⟩
    obtain ⟨u, hu⟩ := this
    apply hv0
    have h1 : e (e u) = e u := congrArg (fun t : H →L[ℂ] H => t u) hee
    change e u = v at hu
    rw [hu, hev] at h1
    exact h1.symm

lemma minimal [Nontrivial H] (B : StarSubalgebra ℂ (H →L[ℂ] H)) :
    ∃ f ∈ B, f ≠ 0 ∧ f * f = f ∧ star f = f ∧ ∀ b ∈ B, ∃ c : ℂ, f * b * f = c • f := by
  classical
  have hex : ∃ n, ∃ f ∈ B, f ≠ 0 ∧ f * f = f ∧ star f = f ∧ Module.finrank ℂ (LinearMap.range f.toLinearMap) = n :=
    ⟨_, 1, B.one_mem, one_ne_zero, one_mul _, star_one _, rfl⟩
  obtain ⟨f, hfB, hf0, hff, hfs, hn⟩ := Nat.find_spec hex
  have hmin : ∀ e ∈ B, e * e = e → star e = e →
      Module.finrank ℂ (LinearMap.range e.toLinearMap) < Module.finrank ℂ (LinearMap.range f.toLinearMap) → e = 0 := by
    intro e he h1 h2 h3
    by_contra h4
    rw [hn] at h3
    exact Nat.find_min hex h3 ⟨e, he, h4, h1, h2, rfl⟩
  have hsa : ∀ b ∈ B, star b = b → ∃ c : ℂ, f * b * f = c • f := by
    intro b hb hbs
    set c := f * b * f with hc
    have hcB : c ∈ B := B.mul_mem (B.mul_mem hfB hb) hfB
    have hcs : star c = c := by rw [hc, star_mul, star_mul, hfs, hbs, mul_assoc]
    have hfc : f * c = c := by rw [hc, ← mul_assoc, ← mul_assoc, hff]
    have hcf : c * f = c := by rw [hc, mul_assoc, hff]
    have hmaps : ∀ x ∈ LinearMap.range f.toLinearMap, c.toLinearMap x ∈ LinearMap.range f.toLinearMap :=
      fun x _ => ⟨c x, congrArg (fun t : H →L[ℂ] H => t x) hfc⟩
    obtain ⟨y, hy⟩ : ∃ y, f y ≠ 0 := by
      by_contra h; push Not at h; exact hf0 (by ext v; simpa using h v)
    have : Nontrivial (LinearMap.range f.toLinearMap) := ⟨⟨f y, ⟨y, rfl⟩⟩, 0, fun h => hy (congrArg Subtype.val h)⟩
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (c.toLinearMap.restrict hmaps)
    obtain ⟨⟨v, hvr⟩, hv⟩ := hμ.exists_hasEigenvector
    have hv1 : c v = μ • v := congrArg Subtype.val hv.apply_eq_smul
    have hv0 : v ≠ 0 := fun h => hv.2 (Subtype.ext h)
    have hfv : f v = v := by
      obtain ⟨u, rfl⟩ := hvr
      exact congrArg (fun t : H →L[ℂ] H => t u) hff
    have hμr : star μ = μ := by
      have h1 : inner ℂ (c v) v = inner ℂ v (c v) := by
        conv_lhs => rw [← hcs, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      rw [hv1, inner_smul_left, inner_smul_right] at h1
      exact mul_right_cancel₀ (inner_self_ne_zero.2 hv0) h1
    set d := c - μ • f with hd
    have hdB : d ∈ B := B.sub_mem hcB (B.smul_mem hfB _)
    have hds : star d = d := by rw [hd, star_sub, star_smul, hcs, hfs, hμr]
    have hfd : f * d = d := by rw [hd, mul_sub, mul_smul_comm, hfc, hff]
    have hdv : d v = 0 := by
      change c v - μ • f v = 0
      rw [hv1, hfv, sub_self]
    obtain ⟨e, heB, hed, hee, hes, r, h1, h2⟩ := range_proj B d hdB hds
    have he0 : e = 0 := by
      refine hmin e heB hee hes (rank_lt e f (by rw [h1, ← mul_assoc, hfd]) v hfv hv0 ?_ hee)
      rw [h2, ContinuousLinearMap.mul_apply, hdv, map_zero]
    rw [he0, zero_mul] at hed
    exact ⟨μ, (sub_eq_zero.1 hed.symm)⟩
  refine ⟨f, hfB, hf0, hff, hfs, fun b hb => ?_⟩
  have hbs : star b ∈ B := star_mem hb
  obtain ⟨c1, h1⟩ := hsa (b + star b) (B.add_mem hb hbs) (by rw [star_add, star_star, add_comm])
  obtain ⟨c2, h2⟩ := hsa (Complex.I • (b - star b)) (B.smul_mem (B.sub_mem hb hbs) _) (by
    rw [star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub])
  refine ⟨c1 / 2 - Complex.I * c2 / 2, ?_⟩
  have h3 : b = (1 / 2 : ℂ) • (b + star b) - (Complex.I / 2) • (Complex.I • (b - star b)) := by
    rw [smul_smul, show Complex.I / 2 * Complex.I = -(1 / 2) by rw [div_mul_eq_mul_div, Complex.I_mul_I]; ring]
    module
  calc f * b * f = (1 / 2 : ℂ) • (f * (b + star b) * f) - (Complex.I / 2) • (f * (Complex.I • (b - star b)) * f) := by
        conv_lhs => rw [h3]
        simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    _ = _ := by rw [h1, h2]; module

end P4
end OMA.S_mo_227807_c2

open OMA.S_mo_227807_c2.P4

theorem OMA.solution : type_of% @OMA.S_mo_227807_c2.main := by
  intro A _ _ _ _ _ τ _ _ hτ H _ _ _ _ _ _ B hcomm
  have : IsSemisimpleRing A := semis fun a h => hτ a (by rw [h, map_zero])
  obtain ⟨f, hfB, hf0, hff, hfs, hfb⟩ := minimal B
  refine ⟨f, hfB, hf0, hff, hfs, ?_⟩
  let R : Submodule Aᵐᵒᵖ H :=
    { carrier := {v | f v = v}
      zero_mem' := map_zero f
      add_mem' := by intro a b ha hb; change f (a + b) = a + b; rw [map_add, show f a = a from ha, show f b = b from hb]
      smul_mem' := by
        intro a v hv
        have := hcomm f hfB a.unop v
        rw [MulOpposite.op_unop] at this
        change f (a • v) = a • v
        rw [this, show f v = v from hv] }
  obtain ⟨y, hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra h; push Not at h; exact hf0 (by ext v; simpa using h v)
  have : Nontrivial R := ⟨⟨f y, congrArg (fun t : H →L[ℂ] H => t y) hff⟩, 0, fun h => hy (congrArg Subtype.val h)⟩
  obtain ⟨m, hm⟩ := IsSemisimpleModule.exists_simple_submodule Aᵐᵒᵖ R
  obtain ⟨I, ⟨e⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule Aᵐᵒᵖ m
  let g : m →ₗ[Aᵐᵒᵖ] H := R.subtype.comp m.subtype
  have hg : Function.Injective g := Subtype.val_injective.comp Subtype.val_injective
  let eK : m ≃ₗ[Aᵐᵒᵖ] LinearMap.range g := LinearEquiv.ofInjective g hg
  let un : Aᵐᵒᵖ →ₗ[Aᵐᵒᵖ] A :=
    { toFun := MulOpposite.unop
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfix : ∀ v ∈ LinearMap.range g, f v = v := by rintro _ ⟨x, rfl⟩; exact x.1.2
  refine ⟨LinearMap.range g, ?_, hfix, ?_, (un.comp (Submodule.subtype I)).comp (e.toLinearMap.comp eK.symm.toLinearMap), ?_⟩
  · intro h
    have := IsSimpleModule.nontrivial Aᵐᵒᵖ m
    obtain ⟨x, hx⟩ := exists_ne (0 : m)
    apply hx; apply hg
    have : g x ∈ LinearMap.range g := ⟨x, rfl⟩
    rw [h] at this
    rw [map_zero]; exact (Submodule.mem_bot _).1 this
  · intro b hb v hv
    obtain ⟨c, hc⟩ := hfb b hb
    rw [hc, ContinuousLinearMap.smul_apply, hfix v hv, ← algebraMap_smul Aᵐᵒᵖ c v]
    exact Submodule.smul_mem _ _ hv
  · exact (MulOpposite.unop_injective.comp Subtype.val_injective).comp (e.injective.comp eK.symm.injective)

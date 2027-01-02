import OMAStatements.S_mo_482067_c2
import Mathlib

namespace OMA.P_mo_482067_c2

open OMA.S_mo_482067_c2
open Matrix Polynomial

variable {E G L : Type} [Group G] [Field L] [Field E] [Algebra E L] {n : ℕ} 

/-- basis inside orbit -/
lemma orbit (T : G → Matrix (Fin n) (Fin n) L) (v : Fin n → L)
    (h : Submodule.span L (Set.range fun g => T g *ᵥ v) = ⊤) :
    ∃ a : Fin n → G, IsUnit (Matrix.of fun i j => (T (a j) *ᵥ v) i) := by
  obtain ⟨f, hf⟩ : ∃ f : Fin n → G, LinearIndependent L fun j => T (f j) *ᵥ v := by
    obtain ⟨κ, a, ha, hs, hl⟩ := exists_linearIndependent' L (fun g => T g *ᵥ v)
    rw [h] at hs
    let b := Module.Basis.mk hl hs.ge
    have : Fintype κ := FiniteDimensional.fintypeBasisIndex b
    have hc : Fintype.card κ = n := by
      rw [← Module.finrank_eq_card_basis b]; simp
    let e := (Fintype.equivFinOfCardEq hc).symm
    exact ⟨a ∘ e, hl.comp e e.injective⟩
  refine ⟨f, ?_⟩
  have := (Matrix.linearIndependent_cols_iff_isUnit (A := Matrix.of fun i j => (T (f j) *ᵥ v) i)).1 hf
  exact this

lemma core (ρ : G →* GL (Fin n) L) (hi : Irred ρ) (v w : Fin n → L) (hv : v ≠ 0) (hw : w ≠ 0)
    (ht : ∀ g, w ⬝ᵥ ((ρ g).1 *ᵥ v) ∈ (algebraMap E L).range) : DefinedOver E ρ := by
  have h1 : Submodule.span L (Set.range fun g => (ρ g).1 *ᵥ v) = ⊤ := by
    refine (hi _ ?_).resolve_left ?_
    · intro g u hu
      induction hu using Submodule.span_induction with
      | mem x hx => obtain ⟨k, rfl⟩ := hx; exact Submodule.subset_span ⟨g * k, by simp [Matrix.mulVec_mulVec]⟩
      | zero => simp
      | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact add_mem hx hy
      | smul c x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ hx
    · intro h
      have : v ∈ Submodule.span L (Set.range fun g => (ρ g).1 *ᵥ v) := Submodule.subset_span ⟨1, by simp⟩
      rw [h] at this; exact hv (by simpa using this)
  have h2 : Submodule.span L (Set.range fun g => (ρ g).1ᵀ *ᵥ w) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ, hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    obtain ⟨u, hu⟩ : ∃ u : Fin n → L, ∀ x, φ x = x ⬝ᵥ u := by
      refine ⟨fun i => φ (Pi.single i 1), fun x => ?_⟩
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [show Pi.single i (x i) = x i • (Pi.single i 1 : Fin n → L) by rw [← Pi.single_smul]; simp]
      simp
    have hu0 : ∀ g, w ⬝ᵥ ((ρ g).1 *ᵥ u) = 0 := fun g => by
      have := hk (Submodule.subset_span ⟨g, rfl⟩)
      rw [LinearMap.mem_ker, hu] at this
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; exact this
    let W : Submodule L (Fin n → L) :=
      { carrier := {x | ∀ g, w ⬝ᵥ ((ρ g).1 *ᵥ x) = 0}
        add_mem' := fun {a b} ha hb g => by rw [Matrix.mulVec_add, dotProduct_add, ha g, hb g, add_zero]
        zero_mem' := fun g => by simp
        smul_mem' := fun c x hx g => by rw [Matrix.mulVec_smul, dotProduct_smul, hx g, smul_zero] }
    rcases hi W (fun g x hx k => by
      have := hx (k * g)
      simpa [Matrix.mulVec_mulVec] using this) with h | h
    · have : u ∈ W := hu0
      rw [h] at this
      apply hφ; ext x; simp [hu, (Submodule.mem_bot L).1 this]
    · apply hw
      funext i
      have : (Pi.single i 1 : Fin n → L) ∈ W := by rw [h]; trivial
      have h3 := this 1
      rw [map_one, Units.val_one, Matrix.one_mulVec] at h3
      simpa using h3
  obtain ⟨a, ha⟩ := orbit (fun g => (ρ g).1) v h1
  obtain ⟨b, hb⟩ := orbit (fun g => (ρ g).1ᵀ) w h2
  obtain ⟨P, hP⟩ := ha
  obtain ⟨Q, hQ⟩ := hb
  choose t ht using ht
  have key : ∀ g, Q.1ᵀ * (ρ g).1 * P.1 = (Matrix.of fun i j => t (b i * g * a j)).map (algebraMap E L) := by
    intro g
    ext i j
    have : (Q.1ᵀ * (ρ g).1 * P.1) i j = (fun k => Q.1 k i) ⬝ᵥ ((ρ g).1 *ᵥ (fun k => P.1 k j)) := by
      rw [Matrix.mul_assoc]; rfl
    rw [this, hP, hQ]
    simp only [Matrix.of_apply, Matrix.map_apply]
    rw [ht, Matrix.mulVec_transpose, map_mul, map_mul, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec w]
  set N : G → Matrix (Fin n) (Fin n) E := fun g => Matrix.of fun i j => t (b i * g * a j)
  have hdet : ∀ g, IsUnit (N g).det := by
    intro g
    have h := congrArg Matrix.det (key g)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, show (N g).map (algebraMap E L) = (algebraMap E L).mapMatrix (N g) from rfl, ← RingHom.map_det] at h
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0, map_zero] at h
    have q1 := (Matrix.isUnit_iff_isUnit_det _).1 Q.isUnit
    have q2 := (Matrix.isUnit_iff_isUnit_det _).1 P.isUnit
    have q3 := (Matrix.isUnit_iff_isUnit_det _).1 (ρ g).isUnit
    exact ((q1.mul q3).mul q2).ne_zero h
  let U : G → GL (Fin n) E := fun g => Matrix.GeneralLinearGroup.mk'' (N g) (hdet g)
  let mp := Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap E L)
  have hinj : Function.Injective mp := by
    intro x y hxy
    ext i j
    apply (algebraMap E L).injective
    have := congrArg (fun z : GL (Fin n) L => z.1 i j) hxy
    exact this
  let Qt : GL (Fin n) L := Matrix.GeneralLinearGroup.mk'' Q.1ᵀ (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).1 Q.isUnit)
  have kU : ∀ g, Qt * ρ g * P = mp (U g) := fun g => Units.ext (key g)
  have hs : ∀ g, P⁻¹ * ρ g * P = mp ((U 1)⁻¹ * U g) := by
    intro g
    rw [map_mul, map_inv, ← kU, ← kU, map_one]; group
  exact ⟨P, { toFun := fun g => (U 1)⁻¹ * U g
              map_one' := by simp
              map_mul' := fun x y => hinj (by rw [map_mul mp ((U 1)⁻¹ * U x), ← hs, ← hs, ← hs, map_mul]; group) }, hs⟩

lemma core2 (ρ : G →* GL (Fin n) L) (hi : Irred ρ) (e : Matrix (Fin n) (Fin n) L) (he : e ≠ 0) (hr : e.rank ≤ 1)
    (ht : ∀ g, ((ρ g).1 * e).trace ∈ (algebraMap E L).range) : DefinedOver E ρ := by
  obtain ⟨v, w, rfl⟩ : ∃ v w : Fin n → L, e = vecMulVec v w := by
    rw [Matrix.rank, finrank_le_one_iff] at hr
    obtain ⟨v, hv⟩ := hr
    choose w hw using fun j => hv ⟨e *ᵥ Pi.single j 1, ⟨_, rfl⟩⟩
    refine ⟨v.1, w, ?_⟩
    ext i j
    have := congrFun (congrArg Subtype.val (hw j)) i
    simp at this
    rw [← this, vecMulVec_apply, mul_comm]
  refine core ρ hi v w ?_ ?_ fun g => ?_
  · rintro rfl; exact he (by ext; simp [vecMulVec_apply])
  · rintro rfl; exact he (by ext; simp [vecMulVec_apply])
  · have := ht g
    rwa [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at this

lemma tr (ρ : G →* GL (Fin n) L) (hc : CharpolyIn E ρ) (g : G) : (ρ g).1.trace ∈ (algebraMap E L).range := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Matrix.trace]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨p, hp⟩ := hc g
  rw [Matrix.trace_eq_neg_charpoly_coeff, hp]
  exact ⟨-p.coeff (Fintype.card (Fin n) - 1), by simp⟩

theorem T1 (ρ : G →* GL (Fin n) L) (hi : Irred ρ) (hc : CharpolyIn E ρ) (g : G) (l : E)
    (hl : (ρ g).1.charpoly.rootMultiplicity (algebraMap E L l) = 1) : DefinedOver E ρ := by
  obtain ⟨p, hp⟩ := hc g
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact (Matrix.charpoly_monic (ρ g).1).ne_zero (by simpa using hp)
  have hm : p.rootMultiplicity l = 1 := by
    rw [hp, ← Polynomial.eq_rootMultiplicity_map (algebraMap E L).injective] at hl; exact hl
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 l
  rw [hm, pow_one] at hq
  have hql : q.eval l ≠ 0 := fun h => hnd (Polynomial.dvd_iff_isRoot.2 h)
  have hann : ((ρ g).1 - Matrix.scalar _ (algebraMap E L l)) * aeval (ρ g).1 q = 0 := by
    have h := Matrix.aeval_self_charpoly (ρ g).1
    rw [hp, Polynomial.aeval_map_algebraMap, hq, map_mul] at h
    have e1 : aeval (ρ g).1 (X - C l) = (ρ g).1 - Matrix.scalar _ (algebraMap E L l) := by
      rw [map_sub, aeval_X, aeval_C]; rfl
    rwa [e1] at h
  have hdim : Module.finrank L (LinearMap.ker ((ρ g).1 - Matrix.scalar _ (algebraMap E L l)).mulVecLin) ≤ 1 := by
    have h1 := LinearMap.finrank_maxGenEigenspace_eq (Matrix.toLin' (ρ g).1) (algebraMap E L l)
    rw [Matrix.charpoly_toLin', hl] at h1
    rw [← h1]
    apply Submodule.finrank_mono
    intro x hx
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    rw [pow_one, LinearMap.sub_apply, sub_eq_zero]
    have hx' : ((ρ g).1 - Matrix.scalar _ (algebraMap E L l)) *ᵥ x = 0 := hx
    rw [Matrix.sub_mulVec, sub_eq_zero] at hx'
    rw [Matrix.toLin'_apply, hx']
    ext i; simp [Matrix.mulVec_diagonal, Algebra.smul_def]
  refine core2 ρ hi (aeval (ρ g).1 q) ?_ ?_ ?_
  · intro h0
    obtain ⟨x, hx0, hx⟩ : ∃ x : Fin n → L, x ≠ 0 ∧ ((ρ g).1 - Matrix.scalar _ (algebraMap E L l)) *ᵥ x = 0 := by
      apply Matrix.exists_mulVec_eq_zero_iff.2
      have : (ρ g).1.charpoly.eval (algebraMap E L l) = 0 := by
        rw [hp, hq]; simp
      rw [Matrix.eval_charpoly] at this
      rw [← neg_sub, Matrix.det_neg, this, mul_zero]
    have hev : ∀ r : E[X], aeval (ρ g).1 r *ᵥ x = algebraMap E L (r.eval l) • x := by
      intro r
      have hx' : (ρ g).1 *ᵥ x = algebraMap E L l • x := by
        rw [Matrix.sub_mulVec, sub_eq_zero] at hx
        rw [hx]; ext i; simp [Matrix.mulVec_diagonal]
      induction r using Polynomial.induction_on' with
      | add a b ha hb => simp [Matrix.add_mulVec, ha, hb, add_smul]
      | monomial k c =>
        have hk : (ρ g).1 ^ k *ᵥ x = algebraMap E L l ^ k • x := by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hx', Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
        rw [Polynomial.aeval_monomial, ← Algebra.smul_def, Matrix.smul_mulVec, hk]
        simp [Algebra.smul_def, smul_smul, mul_assoc]
        ext i; simp [Algebra.smul_def, mul_assoc]
    have := hev q
    rw [h0, Matrix.zero_mulVec] at this
    rcases smul_eq_zero.1 this.symm with h | h
    · exact hql ((algebraMap E L).injective (by simpa using h))
    · exact hx0 h
  · refine le_trans (Submodule.finrank_mono ?_) hdim
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_mulVec, hann, Matrix.zero_mulVec]
  · intro h
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, Matrix.trace_sum]
    refine Subring.sum_mem _ fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, Algebra.smul_def]
    refine Subring.mul_mem _ ⟨_, rfl⟩ ?_
    have := tr ρ hc (h * g ^ i)
    simpa using this

theorem T2 (ρ : G →* GL (Fin n) L) (hn : n ≤ 3) (hi : Irred ρ) (hc : CharpolyIn E ρ) (c : G) (h2 : (ρ c) ^ 2 = 1)
    (h1 : ρ c ≠ 1) (h1' : ρ c ≠ -1) : DefinedOver E ρ := by
  set C := (ρ c).1 with hC
  have hC2 : C * C = 1 := by
    have := congrArg Units.val h2; rw [pow_two] at this; exact this
  have a0 : 1 + C ≠ 0 := fun h => h1' (Units.ext (by rw [Units.val_neg, Units.val_one]; exact (neg_eq_of_add_eq_zero_right h).symm))
  have b0 : 1 - C ≠ 0 := fun h => h1 (Units.ext (by rw [Units.val_one]; exact (sub_eq_zero.1 h).symm))
  have hr : (1 + C).rank + (1 - C).rank ≤ n := by
    have := Matrix.rank_add_rank_le_card_of_mul_eq_zero (A := 1 + C) (B := 1 - C) (by noncomm_ring; rw [hC2]; simp)
    simpa using this
  have t1 : ∀ g, ((ρ g).1 * C).trace ∈ (algebraMap E L).range := fun g => by
    have := tr ρ hc (g * c); simpa using this
  by_cases h : (1 + C).rank ≤ 1
  · refine core2 ρ hi _ a0 h fun g => ?_
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_one]
    exact add_mem (tr ρ hc g) (t1 g)
  · refine core2 ρ hi _ b0 (by omega) fun g => ?_
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_one]
    exact sub_mem (tr ρ hc g) (t1 g)

end OMA.P_mo_482067_c2

theorem OMA.solution : type_of% @OMA.S_mo_482067_c2.main := by
  intro K _ _ _ p _ E n ρ hi hc
  exact ⟨fun ⟨g, a, h⟩ => OMA.P_mo_482067_c2.T1 ρ hi hc g a h,
    fun hn ⟨c, h2, h1, h1'⟩ => OMA.P_mo_482067_c2.T2 ρ hn hi hc c (by rw [← map_pow, h2, map_one]) h1 h1'⟩

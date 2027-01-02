import OMAStatements.S_mo_161863_c2
import Mathlib

namespace MO161863
open Filter Topology OMA.S_mo_161863_c2
open scoped ENNReal
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma memI (x : ℕ → X) (C : ℝ) (h : ∀ n, ‖x n‖ ≤ C) : Memℓp x ∞ :=
  memℓp_infty ⟨C, by rintro _ ⟨n, rfl⟩; exact h n⟩

/-- constant sequences -/
def cst (x : X) : lp (fun _ : ℕ => X) ∞ := ⟨fun _ => x, memI _ ‖x‖ fun _ => le_rfl⟩

lemma lim_ex (U : Ultrafilter ℕ) (a : ℕ → ℝ) (C : ℝ) (h : ∀ n, |a n| ≤ C) : ∃ l, Tendsto a U (𝓝 l) := by
  have hc : IsCompact (Metric.closedBall (0:ℝ) C) := isCompact_closedBall 0 C
  obtain ⟨l, -, hl⟩ := hc.ultrafilter_le_nhds (U.map a) (by
    rw [Filter.le_principal_iff]
    change a ⁻¹' Metric.closedBall (0:ℝ) C ∈ U
    exact Filter.univ_mem' fun n => by simpa using h n)
  exact ⟨l, hl⟩

lemma mk2 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (t : E → StrongDual ℝ F → ℝ) (h1 : ∀ x x' f, t (x + x') f = t x f + t x' f) (h2 : ∀ (c : ℝ) x f, t (c • x) f = c * t x f)
    (h3 : ∀ x f f', t x (f + f') = t x f + t x f') (h4 : ∀ (c : ℝ) x f, t x (c • f) = c * t x f) (C : ℝ)
    (h : ∀ x f, ‖t x f‖ ≤ C * ‖x‖ * ‖f‖) : ∃ T : E →L[ℝ] StrongDual ℝ (StrongDual ℝ F), ∀ x f, T x f = t x f := by
  let B : E →ₗ[ℝ] StrongDual ℝ F →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ t h1 h2 h3 h4
  exact ⟨LinearMap.mkContinuous₂ B C h, fun x f => rfl⟩

lemma part1 (Y : Submodule ℝ X) (U : Ultrafilter ℕ) (h : Complemented (copy Y U)) :
    ∃ T : X →L[ℝ] StrongDual ℝ (StrongDual ℝ Y), ∀ y : Y, T y = NormedSpace.inclusionInDoubleDual ℝ Y y := by
  obtain ⟨P, hP, hP'⟩ := h
  have rep : ∀ x : X, ∃ z : lp (fun _ : ℕ => X) ∞, (∀ n, z n ∈ Y) ∧ (null X U).mkQ z = P ((null X U).mkQ (cst x)) := fun x => by
    obtain ⟨z, hz, e⟩ := hP ((null X U).mkQ (cst x))
    exact ⟨z, hz, e⟩
  choose z hz hz' using rep
  let w : X → ℕ → Y := fun x n => ⟨z x n, hz x n⟩
  have sub : ∀ a b : lp (fun _ : ℕ => X) ∞, (null X U).mkQ a = (null X U).mkQ b → Tendsto (fun n => a n - b n) U (𝓝 0) := fun a b hab => by
    have := (Submodule.Quotient.eq (null X U)).1 hab
    exact this
  have bd : ∀ x n, ‖w x n‖ ≤ ‖z x‖ := fun x n => lp.norm_apply_le_norm ENNReal.top_ne_zero (z x) n
  have lim : ∀ x (f : StrongDual ℝ Y), ∃ l, Tendsto (fun n => f (w x n)) U (𝓝 l) := fun x f =>
    lim_ex U _ (‖f‖ * ‖z x‖) fun n => (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (bd x n) (norm_nonneg f))
  choose t ht using lim
  have toY : ∀ v : ℕ → Y, Tendsto (fun n => (v n : X)) U (𝓝 0) → ∀ f : StrongDual ℝ Y, Tendsto (fun n => f (v n)) U (𝓝 0) := fun v hv f => by
    have : Tendsto v U (𝓝 0) := by rw [tendsto_subtype_rng]; exact hv
    have h2 := (f.continuous.tendsto 0).comp this
    rw [map_zero] at h2
    exact h2
  have tadd : ∀ x x' f, t (x + x') f = t x f + t x' f := fun x x' f => by
    have e : (null X U).mkQ (z (x + x')) = (null X U).mkQ (z x + z x') := by
      rw [map_add, hz', hz', hz', ← map_add, ← map_add]; rfl
    have h1 := toY (fun n => w (x + x') n - (w x n + w x' n)) (sub _ _ e) f
    have h2 := h1.add ((ht x f).add (ht x' f))
    rw [zero_add] at h2
    refine tendsto_nhds_unique (ht (x + x') f) (h2.congr fun n => ?_)
    rw [map_sub, map_add]; ring
  have tsmul : ∀ (c : ℝ) x f, t (c • x) f = c * t x f := fun c x f => by
    have e : (null X U).mkQ (z (c • x)) = (null X U).mkQ (c • z x) := by
      rw [map_smul, hz', hz', ← map_smul, ← map_smul]; rfl
    have h1 := toY (fun n => w (c • x) n - c • w x n) (sub _ _ e) f
    have h2 := h1.add ((ht x f).const_mul c)
    rw [zero_add] at h2
    refine tendsto_nhds_unique (ht (c • x) f) (h2.congr fun n => ?_)
    rw [map_sub, map_smul, smul_eq_mul]; ring
  have fadd : ∀ x f f', t x (f + f') = t x f + t x f' := fun x f f' =>
    tendsto_nhds_unique (ht x (f + f')) ((ht x f).add (ht x f'))
  have fsmul : ∀ (c : ℝ) x f, t x (c • f) = c * t x f := fun c x f =>
    tendsto_nhds_unique (ht x (c • f)) ((ht x f).const_mul c)
  have bound : ∀ x f, ‖t x f‖ ≤ ‖P‖ * ‖x‖ * ‖f‖ := fun x f => by
    have nx : ‖(null X U).mkQ (cst x)‖ ≤ ‖x‖ :=
      (Submodule.Quotient.norm_mk_le _ _).trans (lp.norm_le_of_forall_le (norm_nonneg x) fun _ => le_rfl)
    have np : ‖P ((null X U).mkQ (cst x))‖ ≤ ‖P‖ * ‖x‖ :=
      (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left nx (norm_nonneg P))
    have key : ∀ ε > 0, ‖t x f‖ ≤ ‖f‖ * (‖P‖ * ‖x‖ + ε) := fun ε hε => by
      obtain ⟨v, hv, hv'⟩ := Submodule.Quotient.norm_mk_lt (P ((null X U).mkQ (cst x))) hε
      have d := sub (z x) v ((hz' x).trans hv.symm)
      have l1 : Tendsto (fun n => ‖f (w x n)‖) U (𝓝 ‖t x f‖) := (ht x f).norm
      have l2 : Tendsto (fun n => ‖f‖ * (‖v‖ + ‖z x n - v n‖)) U (𝓝 (‖f‖ * (‖v‖ + 0))) := by
        have := d.norm
        rw [norm_zero] at this
        exact (this.const_add _).const_mul _
      rw [add_zero] at l2
      refine (le_of_tendsto_of_tendsto' l1 l2 fun n => ?_).trans
        (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg f))
      refine (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg f))
      change ‖z x n‖ ≤ _
      have a1 : ‖v n‖ ≤ ‖v‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero v n
      have a2 : ‖z x n‖ ≤ ‖v n‖ + ‖z x n - v n‖ := by
        have := norm_add_le (v n) (z x n - v n); rwa [add_sub_cancel] at this
      linarith
    have lim0 : Tendsto (fun ε : ℝ => ‖f‖ * (‖P‖ * ‖x‖ + ε)) (𝓝[>] 0) (𝓝 (‖f‖ * (‖P‖ * ‖x‖ + 0))) :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).const_add _).const_mul _
    have := ge_of_tendsto lim0 (Filter.eventually_of_mem self_mem_nhdsWithin key)
    rw [add_zero] at this; linarith
  obtain ⟨T, hT⟩ := mk2 t tadd tsmul fadd fsmul ‖P‖ bound
  refine ⟨T, fun y => ?_⟩
  ext f
  refine (hT y f).trans ?_
  change t y f = f y
  have e : (null X U).mkQ (z y) = (null X U).mkQ (cst (y : X)) := by
    rw [hz']; exact hP' _ ⟨cst (y : X), fun _ => y.2, rfl⟩
  have h1 := toY (fun n => w y n - y) (sub _ _ e) f
  have h2 := h1.add_const (f y)
  rw [zero_add] at h2
  exact tendsto_nhds_unique (ht y f) (h2.congr fun n => by rw [map_sub]; ring)

lemma part2 (Y : Submodule ℝ X) (T : X →L[ℝ] StrongDual ℝ (StrongDual ℝ Y))
    (hT : ∀ y : Y, T y = NormedSpace.inclusionInDoubleDual ℝ Y y)
    (π : StrongDual ℝ (StrongDual ℝ Y) →L[ℝ] Y) (hπ : ∀ y, π (NormedSpace.inclusionInDoubleDual ℝ Y y) = y) :
    Complemented Y :=
  ⟨Y.subtypeL.comp (π.comp T), fun v => (π (T v)).2, fun y hy => by
    change ((π (T y) : Y) : X) = y
    rw [hT ⟨y, hy⟩, hπ]⟩

lemma dualProj {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (e : Y ≃L[ℝ] StrongDual ℝ Z) :
    ∃ π : StrongDual ℝ (StrongDual ℝ Y) →L[ℝ] Y, ∀ y, π (NormedSpace.inclusionInDoubleDual ℝ Y y) = y := by
  let r : Z →L[ℝ] StrongDual ℝ Y := ((ContinuousLinearMap.compL ℝ Y (StrongDual ℝ Z) ℝ).flip (e : Y →L[ℝ] StrongDual ℝ Z)).comp
    (NormedSpace.inclusionInDoubleDual ℝ Z)
  refine ⟨(e.symm : StrongDual ℝ Z →L[ℝ] Y).comp ((ContinuousLinearMap.compL ℝ Z (StrongDual ℝ Y) ℝ).flip r), fun y => ?_⟩
  change e.symm _ = y
  rw [ContinuousLinearEquiv.symm_apply_eq]
  ext z
  rfl

lemma part3 (Y : Submodule ℝ X) (U : Ultrafilter ℕ) (h : Complemented Y) : Complemented (copy Y U) := by
  obtain ⟨P, hP, hP'⟩ := h
  have b : ∀ (x : lp (fun _ : ℕ => X) ∞) n, ‖P (x n)‖ ≤ ‖P‖ * ‖x‖ := fun x n =>
    (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero x n) (norm_nonneg P))
  let M0 : lp (fun _ : ℕ => X) ∞ →ₗ[ℝ] lp (fun _ : ℕ => X) ∞ :=
    { toFun := fun x => ⟨fun n => P (x n), memI _ _ (b x)⟩
      map_add' := fun x y => by ext n; exact map_add P (x n) (y n)
      map_smul' := fun c x => by ext n; exact map_smul P c (x n) }
  let M : lp (fun _ : ℕ => X) ∞ →L[ℝ] lp (fun _ : ℕ => X) ∞ := M0.mkContinuous ‖P‖ fun x =>
    lp.norm_le_of_forall_le (by positivity) (b x)
  have hn : null X U ≤ (null X U).comap M0 := fun x hx => by
    have : Tendsto (fun n => P (x n)) U (𝓝 (P 0)) := (P.continuous.tendsto 0).comp hx
    rw [map_zero] at this
    exact this
  let Q : UltraPow X U →ₗ[ℝ] UltraPow X U := (null X U).mapQ (null X U) M0 hn
  have hQ : Continuous Q := by
    rw [(Submodule.isOpenQuotientMap_mkQ (null X U)).isQuotientMap.continuous_iff]
    exact (Submodule.isOpenQuotientMap_mkQ (null X U)).continuous.comp M.continuous
  refine ⟨⟨Q, hQ⟩, fun v => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := (null X U).mkQ_surjective v
    exact ⟨M0 x, fun n => hP _, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    change (null X U).mkQ (M0 x) = (null X U).mkQ x
    congr 1
    ext n
    exact hP' _ (hx n)

end MO161863

open MO161863 in
theorem OMA.solution : type_of% @OMA.S_mo_161863_c2.main := by
  intro X _ _ Y U
  have h2 := fun h (hπ : ∃ π : StrongDual ℝ (StrongDual ℝ Y) →L[ℝ] Y, ∀ y, π (NormedSpace.inclusionInDoubleDual ℝ Y y) = y) =>
    show OMA.S_mo_161863_c2.Complemented Y by
    obtain ⟨T, hT⟩ := part1 Y U h
    obtain ⟨π, hπ⟩ := hπ
    exact part2 Y T hT π hπ
  exact ⟨part1 Y U, h2, fun Z _ _ ⟨e⟩ => ⟨part3 Y U, fun h => h2 h (dualProj Z e)⟩⟩

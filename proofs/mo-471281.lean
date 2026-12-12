import OMAStatements.S_mo_471281
import Mathlib
-- Credit: @pankajarm
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace OMA.X471281
open OMA.S_mo_471281

section BM
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : ℝ → MeasurableSpace Ω} {m : ℕ}
  {B : ℝ → Ω → (Fin m → ℝ)}

lemma bm_meas (hU : UsualConditions μ ℱ) (hB : IsBrownianMotion μ ℱ m B) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (B t) :=
  (hB.adapted t ht).mono (hU.le t) le_rfl

lemma bm_cmeas (hU : UsualConditions μ ℱ) (hB : IsBrownianMotion μ ℱ m B) {t : ℝ} (ht : 0 ≤ t)
    (j : Fin m) : Measurable (fun ω => B t ω j) :=
  (measurable_pi_apply j).comp (bm_meas hU hB ht)

lemma bm_memLp (hU : UsualConditions μ ℱ) (hB : IsBrownianMotion μ ℱ m B) {t : ℝ} (ht : 0 ≤ t)
    (j : Fin m) : MemLp (fun ω => B t ω j) 2 μ := by
  have h := hB.integrable_increment_mul 0 t le_rfl ht j j
  simp only [hB.zero, Pi.zero_apply, sub_zero] at h
  rw [memLp_two_iff_integrable_sq (bm_cmeas hU hB ht j).aestronglyMeasurable]
  simpa [sq] using h

lemma bm_orth (hB : IsBrownianMotion μ ℱ m B) {u w : ℝ} (hu : 0 ≤ u) (huw : u ≤ w)
    (Y : Ω → ℝ) (hY : Measurable[ℱ u] Y) (hYm : Measurable Y) (k : Fin m)
    (hBw : Measurable (fun ω => B w ω k - B u ω k)) :
    ∫ ω, Y ω * (B w ω k - B u ω k) ∂μ = 0 := by
  have hind := hB.indep_increments u w hu huw
  have h1 : IndepFun Y (fun ω => B w ω k - B u ω k) μ := by
    have h2 := (indep_of_indep_of_le_right (indep_of_indep_of_le_left hind.symm hY.comap_le)
      (show MeasurableSpace.comap (fun ω => B w ω k - B u ω k) inferInstance ≤
        MeasurableSpace.comap (fun ω => B w ω - B u ω) inferInstance from by
          have : (fun ω => B w ω k - B u ω k) = (fun v : Fin m → ℝ => v k) ∘
              (fun ω => B w ω - B u ω) := rfl
          rw [this, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono (measurable_pi_apply k).comap_le))
    exact h2
  rw [h1.integral_fun_mul_eq_mul_integral hYm.aestronglyMeasurable hBw.aestronglyMeasurable]
  have := hB.mean_zero u w hu huw k
  simp [this]

end BM
end OMA.X471281
namespace OMA.X471281
open OMA.S_mo_471281 MeasureTheory ProbabilityTheory

lemma ovl_id4 {a b c e : ℝ} (hab : a ≤ b) (hce : c ≤ e) :
    max (min b e - max a c) 0 = min b e - min b c - min a e + min a c := by
  rcases le_total a c with h1 | h1 <;> rcases le_total b e with h2 | h2 <;>
  rcases le_total b c with h7 | h7 <;> rcases le_total e a with h8 | h8 <;>
  simp only [min_def, max_def] <;> split_ifs <;> linarith

lemma ovl_id {a b c e t : ℝ} (hab : a ≤ b) (hce : c ≤ e) :
    max (min (min b e) t - max a c) 0 = min (min t b) (min t e) - min (min t b) (min t c)
      - min (min t a) (min t e) + min (min t a) (min t c) := by
  rw [← ovl_id4 (min_le_min_left t hab) (min_le_min_left t hce)]
  rcases le_total t (max a c) with h | h
  · have h1 : min (min b e) t - max a c ≤ 0 := by
      have := min_le_right (min b e) t; linarith
    have hm : max (min t a) (min t c) = t := by
      rcases le_total a c with h3 | h3
      · rw [max_eq_right h3] at h
        rw [max_eq_right (min_le_min_left t h3)]; exact min_eq_left h
      · rw [max_eq_left h3] at h
        rw [max_eq_left (min_le_min_left t h3)]; exact min_eq_left h
    have h2 : min (min t b) (min t e) - max (min t a) (min t c) ≤ 0 := by
      rw [hm]; have := min_le_left (min t b) (min t e); have := min_le_left t b; linarith
    rw [max_eq_right h1, max_eq_right h2]
  · have ha : min t a = a := min_eq_right ((le_max_left a c).trans h)
    have hc : min t c = c := min_eq_right ((le_max_right a c).trans h)
    rw [ha, hc]
    have : min (min t b) (min t e) = min (min b e) t := by
      rw [min_comm t b, min_comm t e, min_min_min_comm, min_self, min_comm]
    rw [this]

end OMA.X471281
namespace OMA.X471281
open OMA.S_mo_471281 MeasureTheory ProbabilityTheory

section Iso
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : ℝ → MeasurableSpace Ω} {m d : ℕ}
  {B : ℝ → Ω → (Fin m → ℝ)}

lemma bm_int_mul (hU : UsualConditions μ ℱ) (hB : IsBrownianMotion μ ℱ m B) {s u : ℝ}
    (hs : 0 ≤ s) (hu : 0 ≤ u) (j k : Fin m) :
    Integrable (fun ω => B s ω j * B u ω k) μ :=
  (bm_memLp hU hB hs j).integrable_mul (bm_memLp hU hB hu k)

lemma bm_cov_le (hU : UsualConditions μ ℱ) (hB : IsBrownianMotion μ ℱ m B) {s u : ℝ}
    (hs : 0 ≤ s) (hsu : s ≤ u) (j k : Fin m) :
    ∫ ω, B s ω j * B u ω k ∂μ = if j = k then min s u else 0 := by
  have hu : 0 ≤ u := hs.trans hsu
  have e : (fun ω => B s ω j * B u ω k) =
      fun ω => B s ω j * B s ω k + B s ω j * (B u ω k - B s ω k) := by ext; ring
  have hY : Measurable[ℱ s] (fun ω => B s ω j) := (measurable_pi_apply j).comp (hB.adapted s hs)
  have i2 : Integrable (fun ω => B s ω j * (B u ω k - B s ω k)) μ :=
    (bm_memLp hU hB hs j).integrable_mul ((bm_memLp hU hB hu k).sub (bm_memLp hU hB hs k))
  rw [e, integral_add (bm_int_mul hU hB hs hs j k) i2,
    bm_orth hB hs hsu _ hY (bm_cmeas hU hB hs j) k
      ((bm_cmeas hU hB hu k).sub (bm_cmeas hU hB hs k))]
  have hc := hB.cov_increment 0 s le_rfl hs j k
  simp only [hB.zero, Pi.zero_apply, sub_zero] at hc
  rw [hc, min_eq_left hsu, add_zero]

lemma bm_cov (hU : UsualConditions μ ℱ) (hB : IsBrownianMotion μ ℱ m B) {s u : ℝ}
    (hs : 0 ≤ s) (hu : 0 ≤ u) (j k : Fin m) :
    ∫ ω, B s ω j * B u ω k ∂μ = if j = k then min s u else 0 := by
  rcases le_total s u with h | h
  · exact bm_cov_le hU hB hs h j k
  · have := bm_cov_le hU hB hu h k j
    simp_rw [mul_comm (B s _ j)]
    rw [this, min_comm]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]

lemma bm_pair (hU : UsualConditions μ ℱ) (hB : IsBrownianMotion μ ℱ m B) {a b c e : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hce : c ≤ e) (j k : Fin m) :
    ∫ ω, (B b ω j - B a ω j) * (B e ω k - B c ω k) ∂μ =
      if j = k then min b e - min b c - min a e + min a c else 0 := by
  have hb : 0 ≤ b := ha.trans hab
  have he : 0 ≤ e := hc.trans hce
  have ex : (fun ω => (B b ω j - B a ω j) * (B e ω k - B c ω k)) = fun ω =>
      ((B b ω j * B e ω k - B b ω j * B c ω k) - B a ω j * B e ω k) + B a ω j * B c ω k := by
    ext; ring
  have i1 : Integrable (fun ω => B b ω j * B e ω k - B b ω j * B c ω k) μ :=
    (bm_int_mul hU hB hb he j k).sub (bm_int_mul hU hB hb hc j k)
  have i2 : Integrable (fun ω => B b ω j * B e ω k - B b ω j * B c ω k - B a ω j * B e ω k) μ :=
    i1.sub (bm_int_mul hU hB ha he j k)
  rw [ex, integral_add i2 (bm_int_mul hU hB ha hc j k),
    integral_sub i1 (bm_int_mul hU hB ha he j k),
    integral_sub (bm_int_mul hU hB hb he j k) (bm_int_mul hU hB hb hc j k),
    bm_cov hU hB hb he, bm_cov hU hB hb hc, bm_cov hU hB ha he, bm_cov hU hB ha hc]
  split_ifs <;> ring

/-- One piece of an elementary integral. -/
noncomputable def vP (p : ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ) (B : ℝ → Ω → (Fin m → ℝ)) (t : ℝ)
    (ω : Ω) : Fin d → ℝ :=
  p.2.2.mulVec (B (min t p.2.1) ω - B (min t p.1) ω)

noncomputable def iS (L : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (B : ℝ → Ω → (Fin m → ℝ))
    (t : ℝ) (ω : Ω) : Fin d → ℝ :=
  (L.map fun p => vP p B t ω).sum

noncomputable def eP (p : ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ) (s : ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  if p.1 < s ∧ s ≤ p.2.1 then p.2.2 else 0

noncomputable def eV (L : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (s : ℝ) :
    Matrix (Fin d) (Fin m) ℝ :=
  (L.map fun p => eP p s).sum

def inr (v w : Fin d → ℝ) : ℝ := ∑ i, v i * w i

def fin2 (A C : Matrix (Fin d) (Fin m) ℝ) : ℝ := ∑ i, ∑ j, A i j * C i j

def Vd (L : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) : Prop := ∀ p ∈ L, 0 ≤ p.1 ∧ p.1 ≤ p.2.1

@[simp] lemma iS_nil (B : ℝ → Ω → (Fin m → ℝ)) (t : ℝ) (ω : Ω) :
    iS ([] : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) B t ω = 0 := by simp [iS]

@[simp] lemma iS_cons (p : ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ) (L) (B : ℝ → Ω → (Fin m → ℝ))
    (t : ℝ) (ω : Ω) : iS (p :: L) B t ω = vP p B t ω + iS L B t ω := by simp [iS]

@[simp] lemma eV_nil (s : ℝ) : eV ([] : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) s = 0 := by
  simp [eV]

@[simp] lemma eV_cons (p : ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ) (L) (s : ℝ) :
    eV (p :: L) s = eP p s + eV L s := by simp [eV]

lemma inr_add_left (u v w : Fin d → ℝ) : inr (u + v) w = inr u w + inr v w := by
  simp [inr, add_mul, Finset.sum_add_distrib]
lemma inr_add_right (u v w : Fin d → ℝ) : inr w (u + v) = inr w u + inr w v := by
  simp [inr, mul_add, Finset.sum_add_distrib]
@[simp] lemma inr_zero_left (w : Fin d → ℝ) : inr 0 w = 0 := by simp [inr]
@[simp] lemma inr_zero_right (w : Fin d → ℝ) : inr w 0 = 0 := by simp [inr]
lemma fin2_add_left (A A' C : Matrix (Fin d) (Fin m) ℝ) : fin2 (A + A') C = fin2 A C + fin2 A' C := by
  simp [fin2, add_mul, Finset.sum_add_distrib]
lemma fin2_add_right (A A' C : Matrix (Fin d) (Fin m) ℝ) : fin2 C (A + A') = fin2 C A + fin2 C A' := by
  simp [fin2, mul_add, Finset.sum_add_distrib]
@[simp] lemma fin2_zero_left (C : Matrix (Fin d) (Fin m) ℝ) : fin2 0 C = 0 := by simp [fin2]
@[simp] lemma fin2_zero_right (C : Matrix (Fin d) (Fin m) ℝ) : fin2 C 0 = 0 := by simp [fin2]

lemma vP_memLp (hU : UsualConditions μ ℱ) (hB : IsBrownianMotion μ ℱ m B)
    (p : ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ) (hp : 0 ≤ p.1 ∧ p.1 ≤ p.2.1) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin d) : MemLp (fun ω => vP p B t ω i) 2 μ := by
  have h1 : 0 ≤ min t p.2.1 := le_min ht (hp.1.trans hp.2)
  have h2 : 0 ≤ min t p.1 := le_min ht hp.1
  simp only [vP, Matrix.mulVec, dotProduct, Pi.sub_apply]
  exact memLp_finsetSum _ fun j _ =>
    ((bm_memLp hU hB h1 j).sub (bm_memLp hU hB h2 j)).const_mul (p.2.2 i j)

lemma iS_memLp (hU : UsualConditions μ ℱ) (hB : IsBrownianMotion μ ℱ m B)
    (L : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (hL : Vd L) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin d) : MemLp (fun ω => iS L B t ω i) 2 μ := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [iS_cons, Pi.add_apply]
    exact (vP_memLp hU hB p (hL p (by simp)) ht i).add
      (ih fun q hq => hL q (by simp [hq]))

lemma inr_integrable {f g : Ω → Fin d → ℝ} (hf : ∀ i, MemLp (fun ω => f ω i) 2 μ)
    (hg : ∀ i, MemLp (fun ω => g ω i) 2 μ) : Integrable (fun ω => inr (f ω) (g ω)) μ := by
  simp only [inr]
  exact integrable_finsetSum _ fun i _ => (hf i).integrable_mul (hg i)

end Iso
end OMA.X471281
namespace OMA.X471281
open OMA.S_mo_471281 MeasureTheory ProbabilityTheory

section Iso2
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : ℝ → MeasurableSpace Ω} {m d : ℕ}
  {B : ℝ → Ω → (Fin m → ℝ)}

def MB (f : ℝ → Matrix (Fin d) (Fin m) ℝ) : Prop :=
  ∀ i j, Measurable (fun s => f s i j) ∧ ∃ C, ∀ s, |f s i j| ≤ C

lemma bdd_intOn {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ s, |f s| ≤ C) (t : ℝ) :
    IntegrableOn f (Set.Icc 0 t) :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using hC s)

lemma fin2_intOn {A C' : ℝ → Matrix (Fin d) (Fin m) ℝ} (hA : MB A) (hC : MB C') (t : ℝ) :
    IntegrableOn (fun s => fin2 (A s) (C' s)) (Set.Icc 0 t) := by
  simp only [fin2]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  obtain ⟨h1, K1, hK1⟩ := hA i j
  obtain ⟨h2, K2, hK2⟩ := hC i j
  exact bdd_intOn (h1.mul h2) (C := K1 * K2) (fun s => by
    show |A s i j * C' s i j| ≤ _
    rw [abs_mul]; exact mul_le_mul (hK1 s) (hK2 s) (abs_nonneg _) ((abs_nonneg _).trans (hK1 s))) t

lemma eP_apply (p : ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ) (s : ℝ) (i j) :
    eP p s i j = if p.1 < s ∧ s ≤ p.2.1 then p.2.2 i j else 0 := by
  unfold eP; split_ifs <;> simp

lemma eP_MB (p : ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ) : MB (eP p) := by
  intro i j
  simp only [eP_apply]
  refine ⟨Measurable.ite (show MeasurableSet {s : ℝ | p.1 < s ∧ s ≤ p.2.1} from
    measurableSet_Ioc) measurable_const measurable_const, |p.2.2 i j|, fun s => ?_⟩
  split_ifs <;> simp

lemma MB_add {A C' : ℝ → Matrix (Fin d) (Fin m) ℝ} (hA : MB A) (hC : MB C') :
    MB (fun s => A s + C' s) := by
  intro i j
  obtain ⟨h1, K1, hK1⟩ := hA i j
  obtain ⟨h2, K2, hK2⟩ := hC i j
  refine ⟨h1.add h2, K1 + K2, fun s => ?_⟩
  simp only [Matrix.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (hK1 s) (hK2 s))

lemma eV_MB (L : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) : MB (eV L) := by
  induction L with
  | nil => intro i j; exact ⟨by simp, 0, fun s => by simp⟩
  | cons p L ih =>
    have : eV (p :: L) = fun s => eP p s + eV L s := by ext1 s; simp
    rw [this]; exact MB_add (eP_MB p) ih

lemma ss_iso (hU : UsualConditions μ ℱ) (hB : IsBrownianMotion μ ℱ m B)
    (p q : ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ) (hp : 0 ≤ p.1 ∧ p.1 ≤ p.2.1)
    (hq : 0 ≤ q.1 ∧ q.1 ≤ q.2.1) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, inr (vP p B t ω) (vP q B t ω) ∂μ = ∫ s in Set.Icc 0 t, fin2 (eP p s) (eP q s) := by
  obtain ⟨a, b, M⟩ := p
  obtain ⟨c, e, N⟩ := q
  simp only at hp hq
  have ha' : 0 ≤ min t a := le_min ht hp.1
  have hab' : min t a ≤ min t b := min_le_min_left t hp.2
  have hc' : 0 ≤ min t c := le_min ht hq.1
  have hce' : min t c ≤ min t e := min_le_min_left t hq.2
  set X := min (min t b) (min t e) - min (min t b) (min t c)
      - min (min t a) (min t e) + min (min t a) (min t c) with hX
  -- left side
  have hL : ∀ ω, inr (vP (a, b, M) B t ω) (vP (c, e, N) B t ω) =
      ∑ i, ∑ j, ∑ k, (M i j * N i k) *
        ((B (min t b) ω j - B (min t a) ω j) * (B (min t e) ω k - B (min t c) ω k)) := by
    intro ω
    simp only [inr, vP, Matrix.mulVec, dotProduct, Pi.sub_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hint : ∀ j k, Integrable (fun ω =>
      (B (min t b) ω j - B (min t a) ω j) * (B (min t e) ω k - B (min t c) ω k)) μ := by
    intro j k
    exact ((bm_memLp hU hB (ha'.trans hab') j).sub (bm_memLp hU hB ha' j)).integrable_mul
      ((bm_memLp hU hB (hc'.trans hce') k).sub (bm_memLp hU hB hc' k))
  simp_rw [hL]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => (hint j k).const_mul _]
  have hLi : ∀ i, ∫ ω, ∑ j, ∑ k, (M i j * N i k) *
        ((B (min t b) ω j - B (min t a) ω j) * (B (min t e) ω k - B (min t c) ω k)) ∂μ =
      ∑ j, ∑ k, (M i j * N i k) * (if j = k then X else 0) := by
    intro i
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (hint j k).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => (hint j k).const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, bm_pair hU hB ha' hab' hc' hce']
  simp_rw [hLi]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  -- right side
  have hR : ∀ s, fin2 (eP (a, b, M) s) (eP (c, e, N) s) =
      (Set.Ioc a b ∩ Set.Ioc c e).indicator (fun _ => fin2 M N) s := by
    intro s
    unfold eP
    by_cases h1 : a < s ∧ s ≤ b
    · by_cases h2 : c < s ∧ s ≤ e
      · rw [if_pos h1, if_pos h2, Set.indicator_of_mem (show s ∈ Set.Ioc a b ∩ Set.Ioc c e from
          ⟨h1, h2⟩)]
      · rw [if_pos h1, if_neg h2, fin2_zero_right, Set.indicator_of_notMem (fun h => h2 h.2)]
    · rw [if_neg h1, fin2_zero_left, Set.indicator_of_notMem (fun h => h1 h.1)]
  simp_rw [hR]
  have hS : MeasurableSet (Set.Ioc a b ∩ Set.Ioc c e) := measurableSet_Ioc.inter measurableSet_Ioc
  rw [integral_indicator_const _ hS, Measure.real, Measure.restrict_apply hS]
  have hset : Set.Ioc a b ∩ Set.Ioc c e ∩ Set.Icc 0 t = Set.Ioc (max a c) (min (min b e) t) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc, max_lt_iff, le_min_iff]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩; exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩, h6⟩
    · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩, h6⟩
      exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, hp.1.trans h1.le, h6⟩
  rw [hset, Real.volume_Ioc, ENNReal.toReal_ofReal', ovl_id hp.2 hq.2, ← hX, smul_eq_mul, fin2,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end Iso2
end OMA.X471281
namespace OMA.X471281
open OMA.S_mo_471281 MeasureTheory ProbabilityTheory

section Iso3
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : ℝ → MeasurableSpace Ω} {m d : ℕ}
  {B : ℝ → Ω → (Fin m → ℝ)}

lemma pL_iso (hU : UsualConditions μ ℱ) (hB : IsBrownianMotion μ ℱ m B)
    (p : ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ) (hp : 0 ≤ p.1 ∧ p.1 ≤ p.2.1)
    (L : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (hL : Vd L) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, inr (vP p B t ω) (iS L B t ω) ∂μ = ∫ s in Set.Icc 0 t, fin2 (eP p s) (eV L s) := by
  induction L with
  | nil => simp
  | cons q L ih =>
    have hq : 0 ≤ q.1 ∧ q.1 ≤ q.2.1 := hL q (by simp)
    have hL' : Vd L := fun r hr => hL r (by simp [hr])
    simp only [iS_cons, eV_cons, inr_add_right, fin2_add_right]
    rw [integral_add (inr_integrable (f := fun ω => vP p B t ω) (g := fun ω => vP q B t ω)
        (vP_memLp hU hB p hp ht) (vP_memLp hU hB q hq ht))
      (inr_integrable (f := fun ω => vP p B t ω) (g := fun ω => iS L B t ω)
        (vP_memLp hU hB p hp ht) (iS_memLp hU hB L hL' ht)),
      integral_add (fin2_intOn (eP_MB p) (eP_MB q) t) (fin2_intOn (eP_MB p) (eV_MB L) t),
      ss_iso hU hB p q hp hq ht, ih hL']

lemma LL_iso (hU : UsualConditions μ ℱ) (hB : IsBrownianMotion μ ℱ m B)
    (L1 L2 : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (hL1 : Vd L1) (hL2 : Vd L2) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ ω, inr (iS L1 B t ω) (iS L2 B t ω) ∂μ = ∫ s in Set.Icc 0 t, fin2 (eV L1 s) (eV L2 s) := by
  induction L1 with
  | nil => simp
  | cons p L ih =>
    have hp : 0 ≤ p.1 ∧ p.1 ≤ p.2.1 := hL1 p (by simp)
    have hL' : Vd L := fun r hr => hL1 r (by simp [hr])
    simp only [iS_cons, eV_cons, inr_add_left, fin2_add_left]
    rw [integral_add (inr_integrable (f := fun ω => vP p B t ω) (g := fun ω => iS L2 B t ω)
        (vP_memLp hU hB p hp ht) (iS_memLp hU hB L2 hL2 ht))
      (inr_integrable (f := fun ω => iS L B t ω) (g := fun ω => iS L2 B t ω)
        (iS_memLp hU hB L hL' ht) (iS_memLp hU hB L2 hL2 ht)),
      integral_add (fin2_intOn (eP_MB p) (eV_MB L2) t) (fin2_intOn (eV_MB L) (eV_MB L2) t),
      pL_iso hU hB p hp L2 hL2 ht, ih hL']

lemma euclidSq_eq (v : Fin d → ℝ) : euclidSq v = inr v v := by simp [euclidSq, inr, sq]
lemma frobSq_eq (A : Matrix (Fin d) (Fin m) ℝ) : frobSq A = fin2 A A := by
  simp [frobSq, fin2, sq]

theorem ito_iso (hU : UsualConditions μ ℱ) (hB : IsBrownianMotion μ ℱ m B)
    (L : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (hL : Vd L) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, euclidSq (iS L B t ω) ∂μ = ∫ s in Set.Icc 0 t, frobSq (eV L s) := by
  simp_rw [euclidSq_eq, frobSq_eq]; exact LL_iso hU hB L L hL hL ht

lemma euclidSq_integrable (hU : UsualConditions μ ℱ) (hB : IsBrownianMotion μ ℱ m B)
    (L : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (hL : Vd L) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω => euclidSq (iS L B t ω)) μ := by
  simp_rw [euclidSq_eq]
  exact inr_integrable (iS_memLp hU hB L hL ht) (iS_memLp hU hB L hL ht)

def negL (L : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) :
    List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ) := L.map fun p => (p.1, p.2.1, -p.2.2)

lemma iS_append (L1 L2 : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (B : ℝ → Ω → (Fin m → ℝ))
    (t : ℝ) (ω : Ω) : iS (L1 ++ L2) B t ω = iS L1 B t ω + iS L2 B t ω := by
  simp [iS, List.map_append, List.sum_append]

lemma eV_append (L1 L2 : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (s : ℝ) :
    eV (L1 ++ L2) s = eV L1 s + eV L2 s := by
  simp [eV, List.map_append, List.sum_append]

lemma iS_negL (L : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (B : ℝ → Ω → (Fin m → ℝ))
    (t : ℝ) (ω : Ω) : iS (negL L) B t ω = -iS L B t ω := by
  induction L with
  | nil => simp [negL]
  | cons p L ih =>
    have : negL (p :: L) = (p.1, p.2.1, -p.2.2) :: negL L := rfl
    rw [this, iS_cons, iS_cons, ih, neg_add]
    congr 1
    simp [vP, Matrix.neg_mulVec]

lemma eV_negL (L : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (s : ℝ) :
    eV (negL L) s = -eV L s := by
  induction L with
  | nil => simp [negL]
  | cons p L ih =>
    have : negL (p :: L) = (p.1, p.2.1, -p.2.2) :: negL L := rfl
    rw [this, eV_cons, eV_cons, ih, neg_add]
    congr 1
    unfold eP; split_ifs <;> simp

lemma Vd_sub {L1 L2 : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)} (h1 : Vd L1) (h2 : Vd L2) :
    Vd (L1 ++ negL L2) := by
  intro p hp
  rcases List.mem_append.1 hp with h | h
  · exact h1 p h
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
    exact h2 q hq

lemma iS_sub (L1 L2 : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (B : ℝ → Ω → (Fin m → ℝ))
    (t : ℝ) (ω : Ω) : iS (L1 ++ negL L2) B t ω = iS L1 B t ω - iS L2 B t ω := by
  rw [iS_append, iS_negL, sub_eq_add_neg]

lemma eV_sub (L1 L2 : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (s : ℝ) :
    eV (L1 ++ negL L2) s = eV L1 s - eV L2 s := by
  rw [eV_append, eV_negL, sub_eq_add_neg]

/-- orthogonality of a single increment against an `ℱ u`-measurable variable -/
lemma incr_orth (hU : UsualConditions μ ℱ) (hB : IsBrownianMotion μ ℱ m B) {u w c : ℝ}
    (hu : 0 ≤ u) (huw : u ≤ w) (hc : 0 ≤ c) (Z : Ω → ℝ) (hZ : Measurable[ℱ u] Z)
    (hZm : Measurable Z) (j : Fin m) :
    ∫ ω, Z ω * (B (min w c) ω j - B (min u c) ω j) ∂μ = 0 := by
  rcases le_total c u with h | h
  · rw [min_eq_right h, min_eq_right (h.trans huw)]; simp
  · rw [min_eq_left h]
    exact bm_orth hB hu (le_min huw h) Z hZ hZm j
      ((bm_cmeas hU hB (le_min (hu.trans huw) hc) j).sub (bm_cmeas hU hB hu j))

lemma vP_orth (hU : UsualConditions μ ℱ) (hB : IsBrownianMotion μ ℱ m B)
    (p : ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ) (hp : 0 ≤ p.1 ∧ p.1 ≤ p.2.1) {u w : ℝ}
    (hu : 0 ≤ u) (huw : u ≤ w) (Y : Ω → Fin d → ℝ) (hY : ∀ i, Measurable[ℱ u] (fun ω => Y ω i))
    (hYm : ∀ i, Measurable (fun ω => Y ω i)) (hY2 : ∀ i, MemLp (fun ω => Y ω i) 2 μ) :
    ∫ ω, inr (Y ω) (vP p B w ω - vP p B u ω) ∂μ = 0 := by
  obtain ⟨a, b, M⟩ := p
  simp only at hp
  have hb : 0 ≤ b := hp.1.trans hp.2
  have hw : 0 ≤ w := hu.trans huw
  set Z : Fin m → Ω → ℝ := fun j ω => ∑ i, Y ω i * M i j with hZdef
  have hZ : ∀ j, Measurable[ℱ u] (Z j) := fun j =>
    Finset.measurable_sum _ fun i _ => (hY i).mul_const _
  have hZm : ∀ j, Measurable (Z j) := fun j =>
    Finset.measurable_sum _ fun i _ => (hYm i).mul_const _
  have hZ2 : ∀ j, MemLp (Z j) 2 μ := fun j => by
    simp only [hZdef]
    exact memLp_finsetSum _ fun i _ => (hY2 i).mul_const _
  have hpt : ∀ ω, inr (Y ω) (vP (a, b, M) B w ω - vP (a, b, M) B u ω) =
      ∑ j, (Z j ω * (B (min w b) ω j - B (min u b) ω j) -
        Z j ω * (B (min w a) ω j - B (min u a) ω j)) := by
    intro ω
    simp only [inr, vP, Matrix.mulVec, dotProduct, Pi.sub_apply]
    calc _ = ∑ i, ∑ j, Y ω i * M i j * ((B (min w b) ω j - B (min u b) ω j) -
          (B (min w a) ω j - B (min u a) ω j)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, ∑ i, Y ω i * M i j * ((B (min w b) ω j - B (min u b) ω j) -
          (B (min w a) ω j - B (min u a) ω j)) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [hZdef]
          rw [← mul_sub, Finset.sum_mul]
  simp_rw [hpt]
  have hi : ∀ c, 0 ≤ c → ∀ j, Integrable (fun ω => Z j ω * (B (min w c) ω j - B (min u c) ω j)) μ :=
    fun c hc j => (hZ2 j).integrable_mul
      ((bm_memLp hU hB (le_min hw hc) j).sub (bm_memLp hU hB (le_min hu hc) j))
  rw [integral_finsetSum (f := fun j ω => Z j ω * (B (min w b) ω j - B (min u b) ω j) -
        Z j ω * (B (min w a) ω j - B (min u a) ω j)) _ fun j _ => (hi b hb j).sub (hi a hp.1 j)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_sub (hi b hb j) (hi a hp.1 j), incr_orth hU hB hu huw hb _ (hZ j) (hZm j),
    incr_orth hU hB hu huw hp.1 _ (hZ j) (hZm j), sub_zero]

lemma iS_orth (hU : UsualConditions μ ℱ) (hB : IsBrownianMotion μ ℱ m B)
    (L : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (hL : Vd L) {u w : ℝ}
    (hu : 0 ≤ u) (huw : u ≤ w) (Y : Ω → Fin d → ℝ) (hY : ∀ i, Measurable[ℱ u] (fun ω => Y ω i))
    (hYm : ∀ i, Measurable (fun ω => Y ω i)) (hY2 : ∀ i, MemLp (fun ω => Y ω i) 2 μ) :
    ∫ ω, inr (Y ω) (iS L B w ω - iS L B u ω) ∂μ = 0 := by
  have hw : 0 ≤ w := hu.trans huw
  induction L with
  | nil => simp
  | cons p L ih =>
    have hp : 0 ≤ p.1 ∧ p.1 ≤ p.2.1 := hL p (by simp)
    have hL' : Vd L := fun r hr => hL r (by simp [hr])
    have e : ∀ ω, iS (p :: L) B w ω - iS (p :: L) B u ω =
        (vP p B w ω - vP p B u ω) + (iS L B w ω - iS L B u ω) := by
      intro ω; simp only [iS_cons]; abel
    simp_rw [e, inr_add_right]
    rw [integral_add (inr_integrable (f := Y) (g := fun ω => vP p B w ω - vP p B u ω) hY2
        (fun i => (vP_memLp hU hB p hp hw i).sub (vP_memLp hU hB p hp hu i)))
      (inr_integrable (f := Y) (g := fun ω => iS L B w ω - iS L B u ω) hY2
        (fun i => (iS_memLp hU hB L hL' hw i).sub (iS_memLp hU hB L hL' hu i))),
      vP_orth hU hB p hp hu huw Y hY hYm hY2, ih hL', add_zero]

end Iso3
end OMA.X471281
namespace OMA.X471281
open OMA.S_mo_471281 MeasureTheory ProbabilityTheory

section Max
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : ℝ → MeasurableSpace Ω} {m d : ℕ}
  {B : ℝ → Ω → (Fin m → ℝ)}

lemma iS_adapted (hU : UsualConditions μ ℱ) (hB : IsBrownianMotion μ ℱ m B)
    (L : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (hL : Vd L) {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    Measurable[ℱ t] (fun ω => iS L B t ω i) := by
  have hc : ∀ c, 0 ≤ c → ∀ j, Measurable[ℱ t] (fun ω => B (min t c) ω j) := fun c hc j =>
    (measurable_pi_apply j).comp ((hB.adapted _ (le_min ht hc)).mono
      (hU.mono _ _ (min_le_left t c)) le_rfl)
  induction L with
  | nil => simp only [iS_nil, Pi.zero_apply]; exact measurable_const
  | cons p L ih =>
    have hp : 0 ≤ p.1 ∧ p.1 ≤ p.2.1 := hL p (by simp)
    have hL' : Vd L := fun r hr => hL r (by simp [hr])
    simp only [iS_cons, Pi.add_apply]
    refine Measurable.add ?_ (ih hL')
    simp only [vP, Matrix.mulVec, dotProduct, Pi.sub_apply]
    exact Finset.measurable_sum _ fun j _ =>
      ((hc _ (hp.1.trans hp.2) j).sub (hc _ hp.1 j)).const_mul _

lemma iS_meas (hU : UsualConditions μ ℱ) (hB : IsBrownianMotion μ ℱ m B)
    (L : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (hL : Vd L) {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    Measurable (fun ω => iS L B t ω i) :=
  (iS_adapted hU hB L hL ht i).mono (hU.le t) le_rfl

lemma iS_cont (hB : IsBrownianMotion μ ℱ m B)
    (L : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (ω : Ω) :
    Continuous (fun s => iS L B s ω) := by
  induction L with
  | nil => simp only [iS_nil]; exact continuous_const
  | cons p L ih =>
    simp only [iS_cons]
    refine Continuous.add ?_ ih
    simp only [vP]
    exact continuous_const.matrix_mulVec
      (((hB.continuous_paths ω).comp (continuous_id.min continuous_const)).sub
        ((hB.continuous_paths ω).comp (continuous_id.min continuous_const)))

lemma euclidSq_cont : Continuous (fun v : Fin d → ℝ => euclidSq v) := by
  unfold euclidSq; fun_prop

lemma euclidSq_nonneg (v : Fin d → ℝ) : 0 ≤ euclidSq v :=
  Finset.sum_nonneg fun i _ => sq_nonneg _

lemma euclidSq_expand (x y : Fin d → ℝ) :
    euclidSq y = euclidSq x + 2 * inr x (y - x) + euclidSq (y - x) := by
  simp only [euclidSq, inr, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

noncomputable def tau (T : ℝ) (n k : ℕ) : ℝ := min (k * T / 2 ^ n) T

lemma tau_nonneg {T : ℝ} (hT : 0 ≤ T) (n k : ℕ) : 0 ≤ tau T n k :=
  le_min (by positivity) hT

lemma tau_mono {T : ℝ} (hT : 0 ≤ T) (n : ℕ) : Monotone (tau T n) := by
  intro i j hij
  unfold tau
  refine min_le_min_right _ ?_
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  gcongr

lemma tau_top {T : ℝ} (n : ℕ) : tau T n (2 ^ n) = T := by
  unfold tau
  have : ((2 ^ n : ℕ) : ℝ) * T / 2 ^ n = T := by
    push_cast; field_simp
  rw [this, min_self]

noncomputable def gFilt (hU : UsualConditions μ ℱ) {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace Ω) where
  seq k := ℱ (tau T n k)
  mono' _ _ hij := hU.mono _ _ (tau_mono hT n hij)
  le' _ := hU.le _

lemma grid_submart [IsProbabilityMeasure μ] (hU : UsualConditions μ ℱ)
    (hB : IsBrownianMotion μ ℱ m B)
    (L : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (hL : Vd L) {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    Submartingale (fun k ω => euclidSq (iS L B (tau T n k) ω)) (gFilt hU hT n) μ := by
  refine submartingale_of_setIntegral_le ?_ ?_ ?_
  · intro k
    have hm : Measurable[ℱ (tau T n k)] (fun ω => euclidSq (iS L B (tau T n k) ω)) :=
      by unfold euclidSq
         exact Finset.measurable_sum _ fun i _ =>
          (iS_adapted hU hB L hL (tau_nonneg hT n k) i).pow_const 2
    exact hm.stronglyMeasurable
  · intro k
    exact euclidSq_integrable hU hB L hL (tau_nonneg hT n k)
  · intro i j hij A hA
    have hA' : MeasurableSet A := hU.le _ A hA
    set u := tau T n i
    set w := tau T n j
    have hu : 0 ≤ u := tau_nonneg hT n i
    have huw : u ≤ w := tau_mono hT n hij
    have hw : 0 ≤ w := hu.trans huw
    have e : ∀ ω, euclidSq (iS L B w ω) = euclidSq (iS L B u ω) +
        2 * inr (iS L B u ω) (iS L B w ω - iS L B u ω) + euclidSq (iS L B w ω - iS L B u ω) :=
      fun ω => euclidSq_expand _ _
    have hD2 : ∀ i, MemLp (fun ω => (iS L B w ω - iS L B u ω) i) 2 μ := fun i =>
      (iS_memLp hU hB L hL hw i).sub (iS_memLp hU hB L hL hu i)
    have i1 : Integrable (fun ω => euclidSq (iS L B u ω)) μ := euclidSq_integrable hU hB L hL hu
    have i2 : Integrable (fun ω => 2 * inr (iS L B u ω) (iS L B w ω - iS L B u ω)) μ :=
      (inr_integrable (iS_memLp hU hB L hL hu) hD2).const_mul 2
    have i3 : Integrable (fun ω => euclidSq (iS L B w ω - iS L B u ω)) μ := by
      simp_rw [euclidSq_eq]; exact inr_integrable hD2 hD2
    simp_rw [e]
    have i12 : Integrable (fun ω => euclidSq (iS L B u ω) +
        2 * inr (iS L B u ω) (iS L B w ω - iS L B u ω)) μ := i1.add i2
    rw [integral_add i12.integrableOn i3.integrableOn,
      integral_add i1.integrableOn i2.integrableOn, integral_const_mul]
    have h0 : ∫ ω in A, inr (iS L B u ω) (iS L B w ω - iS L B u ω) ∂μ = 0 := by
      rw [← integral_indicator hA']
      have : ∀ ω, A.indicator (fun ω => inr (iS L B u ω) (iS L B w ω - iS L B u ω)) ω =
          inr (A.indicator (fun ω => iS L B u ω) ω) (iS L B w ω - iS L B u ω) := by
        intro ω
        by_cases h : ω ∈ A
        · simp [Set.indicator_of_mem h]
        · simp [Set.indicator_of_notMem h]
      simp_rw [this]
      refine iS_orth hU hB L hL hu huw _ (fun i => ?_) (fun i => ?_) (fun i => ?_)
      · have : (fun ω => A.indicator (fun ω => iS L B u ω) ω i) =
            A.indicator (fun ω => iS L B u ω i) := by
          ext ω; by_cases h : ω ∈ A <;> simp [h]
        rw [this]; exact (iS_adapted hU hB L hL hu i).indicator hA
      · have : (fun ω => A.indicator (fun ω => iS L B u ω) ω i) =
            A.indicator (fun ω => iS L B u ω i) := by
          ext ω; by_cases h : ω ∈ A <;> simp [h]
        rw [this]; exact (iS_meas hU hB L hL hu i).indicator hA'
      · have : (fun ω => A.indicator (fun ω => iS L B u ω) ω i) =
            A.indicator (fun ω => iS L B u ω i) := by
          ext ω; by_cases h : ω ∈ A <;> simp [h]
        rw [this]; exact (iS_memLp hU hB L hL hu i).indicator hA'
    rw [h0, mul_zero, add_zero]
    have : 0 ≤ ∫ ω in A, euclidSq (iS L B w ω - iS L B u ω) ∂μ :=
      setIntegral_nonneg hA' fun ω _ => euclidSq_nonneg _
    linarith

lemma grid_max [IsProbabilityMeasure μ] (hU : UsualConditions μ ℱ)
    (hB : IsBrownianMotion μ ℱ m B)
    (L : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (hL : Vd L) {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (ε : NNReal) :
    (ε : ENNReal) * μ {ω | ∃ k ≤ 2 ^ n, (ε : ℝ) ≤ euclidSq (iS L B (tau T n k) ω)} ≤
      ENNReal.ofReal (∫ ω, euclidSq (iS L B T ω) ∂μ) := by
  have h := maximal_ineq (grid_submart hU hB L hL hT n)
    (fun k ω => euclidSq_nonneg _) (ε := ε) (2 ^ n)
  have hset : {ω | ∃ k ≤ 2 ^ n, (ε : ℝ) ≤ euclidSq (iS L B (tau T n k) ω)} =
      {ω | (ε : ℝ) ≤ (Finset.range (2 ^ n + 1)).sup' Finset.nonempty_range_add_one
        fun k => euclidSq (iS L B (tau T n k) ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range, Nat.lt_succ_iff]
  rw [hset]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [tau_top]
  exact setIntegral_le_integral (euclidSq_integrable hU hB L hL hT)
    (Filter.Eventually.of_forall fun ω => euclidSq_nonneg _)

end Max
end OMA.X471281
namespace OMA.X471281
open OMA.S_mo_471281 MeasureTheory ProbabilityTheory Filter Topology

section Sup
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : ℝ → MeasurableSpace Ω} {m d : ℕ}
  {B : ℝ → Ω → (Fin m → ℝ)}

def Gn (L : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (B : ℝ → Ω → (Fin m → ℝ)) (T : ℝ)
    (ε : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ k ≤ 2 ^ n, ε ≤ euclidSq (iS L B (tau T n k) ω)}

lemma tau_double (T : ℝ) (n k : ℕ) : tau T (n + 1) (2 * k) = tau T n k := by
  unfold tau; congr 1; push_cast; rw [pow_succ]; field_simp

lemma Gn_mono (L : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (B : ℝ → Ω → (Fin m → ℝ)) (T : ℝ)
    (ε : ℝ) : Monotone (Gn L B T ε) := by
  refine monotone_nat_of_le_succ fun n ω hω => ?_
  obtain ⟨k, hk, h⟩ := hω
  refine ⟨2 * k, by rw [pow_succ]; omega, ?_⟩
  rwa [tau_double]

lemma sup_max [IsProbabilityMeasure μ] (hU : UsualConditions μ ℱ)
    (hB : IsBrownianMotion μ ℱ m B)
    (L : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (hL : Vd L) {T : ℝ} (hT : 0 ≤ T)
    (ε : NNReal) :
    (ε : ENNReal) * μ (⋃ n, Gn L B T ε n) ≤ ENNReal.ofReal (∫ ω, euclidSq (iS L B T ω) ∂μ) := by
  rw [(Gn_mono L B T ε).measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun n => grid_max hU hB L hL hT n ε

lemma path_bound (hB : IsBrownianMotion μ ℱ m B)
    (L : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) {T : ℝ} (hT : 0 < T) (ε : ℝ) (ω : Ω)
    (hω : ω ∉ ⋃ n, Gn L B T ε n) : ∀ s ∈ Set.Icc 0 T, euclidSq (iS L B s ω) ≤ ε := by
  intro s0 hs0
  by_contra hlt
  push Not at hlt
  set h : ℝ → ℝ := fun s => euclidSq (iS L B s ω)
  have hc : Continuous h := euclidSq_cont.comp (iS_cont hB L ω)
  set k : ℕ → ℕ := fun n => ⌊s0 * 2 ^ n / T⌋₊
  have hk1 : ∀ n, (k n : ℝ) * T / 2 ^ n ≤ s0 := fun n => by
    have := Nat.floor_le (show 0 ≤ s0 * 2 ^ n / T by have := hs0.1; positivity)
    rw [div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ hT] at this; linarith
  have hk2 : ∀ n, s0 - T / 2 ^ n ≤ (k n : ℝ) * T / 2 ^ n := fun n => by
    have := Nat.lt_floor_add_one (s0 * 2 ^ n / T)
    rw [div_lt_iff₀ hT] at this
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hk3 : ∀ n, k n ≤ 2 ^ n := fun n => by
    apply Nat.floor_le_of_le
    rw [div_le_iff₀ hT]; push_cast
    nlinarith [hs0.2, show (0:ℝ) < 2 ^ n by positivity]
  have htau : ∀ n, tau T n (k n) = (k n : ℝ) * T / 2 ^ n := fun n =>
    min_eq_left ((hk1 n).trans hs0.2)
  have hlim : Tendsto (fun n => tau T n (k n)) atTop (𝓝 s0) := by
    simp_rw [htau]
    have h0 : Tendsto (fun n : ℕ => s0 - T / 2 ^ n) atTop (𝓝 s0) := by
      have : Tendsto (fun n : ℕ => T * (1 / 2) ^ n) atTop (𝓝 (T * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul T
      rw [mul_zero] at this
      have := tendsto_const_nhds (x := s0) |>.sub this
      rw [sub_zero] at this
      refine this.congr fun n => ?_
      simp [div_eq_mul_inv]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds hk2 hk1
  have hev := ((hc.tendsto s0).comp hlim).eventually (lt_mem_nhds hlt)
  obtain ⟨n, hn⟩ := hev.exists
  exact hω (Set.mem_iUnion.2 ⟨n, k n, hk3 n, hn.le⟩)

lemma norm_le_of_euclidSq {v : Fin d → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : euclidSq v ≤ r ^ 2) :
    ‖v‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).2 fun i => ?_
  rw [Real.norm_eq_abs]
  have : (v i) ^ 2 ≤ r ^ 2 := le_trans (Finset.single_le_sum (f := fun i => (v i) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)) h
  exact abs_le_of_sq_le_sq' this hr |> fun h => abs_le.2 h

theorem as_unif [IsProbabilityMeasure μ] (hU : UsualConditions μ ℱ)
    (hB : IsBrownianMotion μ ℱ m B) {T : ℝ} (hT : 0 < T)
    (ψ : ℕ → List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (hV : ∀ j, Vd (ψ j))
    (hsmall : ∀ j, ∫ s in Set.Icc 0 T, frobSq (eV (ψ (j + 1)) s - eV (ψ j) s) ≤ (1 / 8) ^ j) :
    ∀ᵐ ω ∂μ, ∃ G : ℝ → Fin d → ℝ, ContinuousOn G (Set.Icc 0 T) ∧
      ∀ s ∈ Set.Icc 0 T, Tendsto (fun j => iS (ψ j) B s ω) atTop (𝓝 (G s)) := by
  set D : ℕ → List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ) := fun j => ψ (j + 1) ++ negL (ψ j)
  have hDV : ∀ j, Vd (D j) := fun j => Vd_sub (hV _) (hV _)
  set ε : ℕ → NNReal := fun j => (1 / 4) ^ j
  set S : ℕ → Set Ω := fun j => ⋃ n, Gn (D j) B T (ε j) n
  have hS : ∀ j, μ (S j) ≤ ENNReal.ofReal ((1 / 2) ^ j) := by
    intro j
    have h1 := sup_max hU hB (D j) (hDV j) hT.le (ε j)
    have h2 : ∫ ω, euclidSq (iS (D j) B T ω) ∂μ ≤ (1 / 8) ^ j := by
      rw [ito_iso hU hB (D j) (hDV j) hT.le]
      simp_rw [D, eV_sub]; exact hsmall j
    have hε : (ε j : ENNReal) ≠ 0 := by simp [ε]
    have hε' : (ε j : ENNReal) ≠ ⊤ := ENNReal.coe_ne_top
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hε) (Or.inl hε')] at h1
    refine h1.trans ?_
    rw [ENNReal.div_le_iff hε hε']
    have : ((1 / 2 : ℝ) ^ j) * (ε j : ℝ) = (1 / 8) ^ j := by
      simp only [ε, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      rw [← mul_pow]; norm_num
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), this]
    exact ENNReal.ofReal_le_ofReal h2
  have hsum : ∑' j, μ (S j) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hS)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hω
  set f : ℕ → ℝ → Fin d → ℝ := fun i s => iS (ψ (J + i + 1)) B s ω - iS (ψ (J + i)) B s ω
  set u : ℕ → ℝ := fun i => (1 / 2) ^ J * (1 / 2) ^ i
  have hu : Summable u := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hfu : ∀ i s, s ∈ Set.Icc 0 T → ‖f i s‖ ≤ u i := by
    intro i s hs
    have h1 := path_bound hB (D (J + i)) hT _ ω (hJ (J + i) (by omega)) s hs
    simp only [D, iS_sub] at h1
    refine norm_le_of_euclidSq (by positivity) (h1.trans (le_of_eq ?_))
    simp only [ε, u, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [← pow_add, ← pow_mul, mul_comm, pow_mul]; norm_num
  refine ⟨fun s => iS (ψ J) B s ω + ∑' i, f i s, ?_, ?_⟩
  · exact (iS_cont hB _ ω).continuousOn.add (continuousOn_tsum
      (fun i => ((iS_cont hB _ ω).sub (iS_cont hB _ ω)).continuousOn) hu hfu)
  · intro s hs
    have hsm : Summable (fun i => f i s) := Summable.of_norm_bounded hu fun i => hfu i s hs
    have h1 := hsm.hasSum.tendsto_sum_nat
    have h2 : ∀ n, ∑ i ∈ Finset.range n, f i s = iS (ψ (J + n)) B s ω - iS (ψ J) B s ω := by
      intro n
      have := Finset.sum_range_sub (fun i => iS (ψ (J + i)) B s ω) n
      simpa [f, add_assoc] using this
    simp_rw [h2] at h1
    have h3 := (tendsto_const_nhds (x := iS (ψ J) B s ω)).add h1
    simp only [add_sub_cancel] at h3
    rw [← tendsto_add_atTop_iff_nat J]
    simpa [add_comm] using h3

end Sup
end OMA.X471281
namespace OMA.X471281
open OMA.S_mo_471281 MeasureTheory Filter Topology

section Dense
variable {d m : ℕ}

def clampT (T r : ℝ) : ℝ := max 0 (min r T)

noncomputable def conv (T : ℝ) (q : ℚ × ℚ × (Fin d → Fin m → ℚ)) :
    ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ :=
  (clampT T q.1, max (clampT T q.1) (clampT T q.2.1), Matrix.of fun i j => (q.2.2 i j : ℝ))

lemma conv_valid {T : ℝ} (hT : 0 ≤ T) (q : ℚ × ℚ × (Fin d → Fin m → ℚ)) :
    0 ≤ (conv T q).1 ∧ (conv T q).1 ≤ (conv T q).2.1 ∧ (conv T q).2.1 ≤ T := by
  simp only [conv, clampT]
  refine ⟨le_max_left _ _, le_max_left _ _, max_le (max_le hT (min_le_right _ _))
    (max_le hT (min_le_right _ _))⟩

lemma list_range_sum {M : Type*} [AddCommMonoid M] (K : ℕ) (h : ℕ → M) :
    ((List.range K).map h).sum = ∑ k ∈ Finset.range K, h k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma step_approx {T : ℝ} (hT : 0 < T) (G : ℝ → Fin d → Fin m → ℝ)
    (hG : ContinuousOn G (Set.Icc 0 T)) (η : ℝ) (hη : 0 < η) :
    ∃ l : List (ℚ × ℚ × (Fin d → Fin m → ℚ)), ∀ s ∈ Set.Ioc 0 T, ∀ i j,
      |eV (l.map (conv T)) s i j - G s i j| ≤ 2 * η := by
  obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hG) η hη
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hN' : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNpos]; rw [div_lt_iff₀ hδ] at hN; linarith
  set K := ⌈T * N⌉₊
  have hq : ∀ (k : ℕ) (i : Fin d) (j : Fin m), ∃ q : ℚ,
      |(q : ℝ) - G (clampT T (k / N)) i j| < η := by
    intro k i j
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show G (clampT T (k / N)) i j - η <
      G (clampT T (k / N)) i j + η by linarith)
    exact ⟨q, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  choose Mq hMq using hq
  refine ⟨(List.range K).map fun k : ℕ => (((k : ℚ) / N), (((k : ℚ) + 1) / N), fun i j => Mq k i j),
    fun s hs i j => ?_⟩
  set c := ⌈s * N⌉₊ with hc
  have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.2 (by
    rw [hc]; exact (Nat.ceil_pos.2 (mul_pos hs.1 hNpos)).ne')
  set k0 := c - 1
  have hk0 : (k0 : ℝ) = c - 1 := by rw [Nat.cast_sub hc1]; simp
  have hcs1 : (c : ℝ) - 1 < s * N := by have := Nat.ceil_lt_add_one (mul_pos hs.1 hNpos).le; linarith
  have hcs2 : s * N ≤ c := Nat.le_ceil _
  have hk0K : k0 < K := by
    have : c ≤ K := Nat.ceil_mono (mul_le_mul_of_nonneg_right hs.2 hNpos.le)
    omega
  have hlo : (k0 : ℝ) / N < s := by rw [div_lt_iff₀ hNpos, hk0]; linarith
  have hhi : s ≤ ((k0 : ℝ) + 1) / N := by rw [le_div_iff₀ hNpos, hk0]; linarith
  rw [List.map_map, eV, List.map_map, list_range_sum, Matrix.sum_apply]
  have hcl0 : clampT T ((k0 : ℝ) / N) = (k0 : ℝ) / N :=
    by unfold clampT; rw [min_eq_left (hlo.le.trans hs.2), max_eq_right (by positivity)]
  have hcast : ∀ k : ℕ, (((k : ℚ) / N : ℚ) : ℝ) = (k : ℝ) / N ∧
      ((((k : ℚ) + 1) / N : ℚ) : ℝ) = ((k : ℝ) + 1) / N := fun k => by
    constructor <;> push_cast <;> ring
  rw [Finset.sum_eq_single k0]
  · simp only [Function.comp_apply]
    rw [eP_apply]
    simp only [conv, (hcast k0).1, (hcast k0).2, Matrix.of_apply]
    split_ifs with hcond
    · have h1 := hMq k0 i j
      have h2 : dist (G (clampT T (k0 / N))) (G s) < η := by
        rw [hcl0]
        refine hUC _ ⟨by positivity, hlo.le.trans hs.2⟩ _ ⟨hs.1.le, hs.2⟩ ?_
        rw [Real.dist_eq, abs_lt]
        constructor
        · have : s ≤ (k0 : ℝ) / N + 1 / N := by rw [← add_div]; exact hhi
          linarith
        · linarith
      have h3 : |G (clampT T (k0 / N)) i j - G s i j| < η := by
        have := (dist_le_pi_dist (G (clampT T (k0 / N)) i) (G s i) j).trans
          (dist_le_pi_dist _ _ i)
        rw [Real.dist_eq] at this; linarith
      calc |(Mq k0 i j : ℝ) - G s i j|
          ≤ |(Mq k0 i j : ℝ) - G (clampT T (k0 / N)) i j| +
            |G (clampT T (k0 / N)) i j - G s i j| := abs_sub_le _ _ _
        _ ≤ 2 * η := by linarith
    · exfalso; apply hcond
      rw [hcl0]
      refine ⟨hlo, le_max_of_le_right ?_⟩
      unfold clampT
      exact le_max_of_le_right (le_min hhi hs.2)
  · intro k _ hk
    simp only [Function.comp_apply]
    rw [eP_apply]
    simp only [conv, (hcast k).1, (hcast k).2]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    rcases Nat.lt_or_gt_of_ne hk with hk | hk
    · have hk' : (k : ℝ) + 1 ≤ k0 := by exact_mod_cast hk
      have e2 : clampT T (((k : ℝ) + 1) / N) < s := by
        unfold clampT
        refine max_lt hs.1 ((min_le_left _ _).trans_lt ?_)
        refine lt_of_le_of_lt ?_ hlo
        exact div_le_div_of_nonneg_right hk' hNpos.le
      exact absurd h2 (not_le.2 (max_lt h1 e2))
    · have hk' : (k0 : ℝ) + 1 ≤ k := by exact_mod_cast hk
      have : s ≤ clampT T ((k : ℝ) / N) := by
        unfold clampT
        refine le_max_of_le_right (le_min (hhi.trans ?_) hs.2)
        exact div_le_div_of_nonneg_right hk' hNpos.le
      exact absurd h1 (not_lt.2 this)
  · intro h; exact absurd (Finset.mem_range.2 hk0K) h

end Dense
end OMA.X471281
namespace OMA.X471281
open OMA.S_mo_471281 MeasureTheory Filter Topology

section Dense2
variable {d m : ℕ}

lemma MB_sub {A C' : ℝ → Matrix (Fin d) (Fin m) ℝ} (hA : MB A) (hC : MB C') :
    MB (fun s => A s - C' s) := by
  intro i j
  obtain ⟨h1, K1, hK1⟩ := hA i j
  obtain ⟨h2, K2, hK2⟩ := hC i j
  refine ⟨h1.sub h2, K1 + K2, fun s => ?_⟩
  simp only [Matrix.sub_apply]
  exact (abs_sub _ _).trans (add_le_add (hK1 s) (hK2 s))

lemma frobSq_intOn {A : ℝ → Matrix (Fin d) (Fin m) ℝ} (hA : MB A) (t : ℝ) :
    IntegrableOn (fun s => frobSq (A s)) (Set.Icc 0 t) := by
  simp_rw [frobSq_eq]; exact fin2_intOn hA hA t

lemma frobSq_nonneg (A : Matrix (Fin d) (Fin m) ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

lemma frobSq_tri (A C' G : Matrix (Fin d) (Fin m) ℝ) :
    frobSq (A - C') ≤ 2 * frobSq (A - G) + 2 * frobSq (G - C') := by
  simp only [frobSq, Matrix.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
    nlinarith [sq_nonneg (A i j - 2 * G i j + C' i j)]

lemma frobSq_tri_int {A C' G : ℝ → Matrix (Fin d) (Fin m) ℝ} (hA : MB A) (hC : MB C')
    (hG : MB G) (t : ℝ) :
    ∫ s in Set.Icc 0 t, frobSq (A s - C' s) ≤
      2 * (∫ s in Set.Icc 0 t, frobSq (A s - G s)) +
        2 * (∫ s in Set.Icc 0 t, frobSq (G s - C' s)) := by
  have i1 : IntegrableOn (fun s => 2 * frobSq (A s - G s)) (Set.Icc 0 t) :=
    (frobSq_intOn (MB_sub hA hG) t).const_mul 2
  have i2 : IntegrableOn (fun s => 2 * frobSq (G s - C' s)) (Set.Icc 0 t) :=
    (frobSq_intOn (MB_sub hG hC) t).const_mul 2
  calc ∫ s in Set.Icc 0 t, frobSq (A s - C' s)
      ≤ ∫ s in Set.Icc 0 t, (2 * frobSq (A s - G s) + 2 * frobSq (G s - C' s)) :=
        setIntegral_mono_on (frobSq_intOn (MB_sub hA hC) t) (i1.add i2)
          measurableSet_Icc fun s _ => frobSq_tri _ _ _
    _ = _ := by rw [integral_add i1 i2, integral_const_mul, integral_const_mul]

lemma sq_intOn {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ} (hC : ∀ s, |h s| ≤ C) (t : ℝ) :
    IntegrableOn (fun s => h s ^ 2) (Set.Icc 0 t) :=
  bdd_intOn (hm.pow_const 2) (C := C ^ 2)
    (fun s => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC s) 2) t

theorem dense_approx {T : ℝ} (hT : 0 < T) (f : ℝ → Matrix (Fin d) (Fin m) ℝ) (hf : MB f)
    {ε : ℝ} (hε : 0 < ε) : ∃ l : List (ℚ × ℚ × (Fin d → Fin m → ℚ)),
      ∫ s in Set.Icc 0 T, frobSq (eV (l.map (conv T)) s - f s) < ε := by
  set D : ℝ := (d : ℝ) * m with hD
  have hD0 : 0 ≤ D := by positivity
  set δ' := ε / (4 * (D + 1)) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hg : ∀ i j, ∃ g : ℝ → ℝ, HasCompactSupport g ∧
      (∫ s in Set.Icc 0 T, ‖f s i j - g s‖ ^ (2 : ℝ)) ≤ δ' ∧ Continuous g ∧
      MemLp g (ENNReal.ofReal 2) (volume.restrict (Set.Icc 0 T)) := by
    intro i j
    obtain ⟨hm, C, hC⟩ := hf i j
    have hmem : MemLp (fun s => f s i j) (ENNReal.ofReal 2) (volume.restrict (Set.Icc 0 T)) :=
      MemLp.of_bound hm.aestronglyMeasurable C
        (ae_of_all _ fun s => by simpa [Real.norm_eq_abs] using hC s)
    exact hmem.exists_hasCompactSupport_integral_rpow_sub_le two_pos hδ'0
  choose g hgc hgi hgcont _ using hg
  set Gm : ℝ → Matrix (Fin d) (Fin m) ℝ := fun s => Matrix.of fun i j => g i j s
  have hGm : MB Gm := by
    intro i j
    obtain ⟨C, hC⟩ := (hgcont i j).bounded_above_of_compact_support (hgc i j)
    exact ⟨(hgcont i j).measurable, C, fun s => by simpa [Gm, Real.norm_eq_abs] using hC s⟩
  set η := min 1 (ε / (16 * (T + 1) * (D + 1))) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨l, hl⟩ := step_approx hT (fun s i j => g i j s)
    (continuous_pi fun i => continuous_pi fun j => hgcont i j).continuousOn η hη0
  refine ⟨l, ?_⟩
  set E := fun s => eV (l.map (conv T)) s
  have hE : MB E := eV_MB _
  have h1 := frobSq_tri_int hE hf hGm T
  -- bound 1
  have b1 : ∫ s in Set.Icc 0 T, frobSq (E s - Gm s) ≤ T * (D * (4 * η ^ 2)) := by
    rw [integral_Icc_eq_integral_Ioc]
    have hle : ∫ s in Set.Ioc 0 T, frobSq (E s - Gm s) ≤
        ∫ s in Set.Ioc 0 T, (D * (4 * η ^ 2)) := by
      refine setIntegral_mono_on ((frobSq_intOn (MB_sub hE hGm) T).mono_set Set.Ioc_subset_Icc_self)
        (integrableOn_const (by simp)) measurableSet_Ioc fun s hs => ?_
      have : ∀ i j, (E s - Gm s) i j ^ 2 ≤ 4 * η ^ 2 := by
        intro i j
        have := hl s hs i j
        simp only [Matrix.sub_apply, Gm, Matrix.of_apply]
        have h0 : |E s i j - g i j s| ≤ 2 * η := this
        nlinarith [abs_nonneg (E s i j - g i j s), sq_abs (E s i j - g i j s)]
      calc frobSq (E s - Gm s) ≤ ∑ i : Fin d, ∑ j : Fin m, 4 * η ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => this i j
        _ = D * (4 * η ^ 2) := by simp [hD]; ring
    refine hle.trans (le_of_eq ?_)
    rw [setIntegral_const]
    simp [Measure.real, Real.volume_Ioc, hT.le]
  -- bound 2
  have b2 : ∫ s in Set.Icc 0 T, frobSq (Gm s - f s) ≤ D * δ' := by
    have hpt : ∀ s, frobSq (Gm s - f s) = ∑ i, ∑ j, (g i j s - f s i j) ^ 2 := by
      intro s; simp [frobSq, Gm, Matrix.sub_apply]
    simp_rw [hpt]
    have hint : ∀ i j, IntegrableOn (fun s => (g i j s - f s i j) ^ 2) (Set.Icc 0 T) := by
      intro i j
      obtain ⟨h1, K1, hK1⟩ := hGm i j
      obtain ⟨h2, K2, hK2⟩ := hf i j
      exact sq_intOn (h1.sub h2) (C := K1 + K2) (fun s => (abs_sub _ _).trans
        (add_le_add (by simpa [Gm] using hK1 s) (hK2 s))) T
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    calc ∑ i, ∫ s in Set.Icc 0 T, ∑ j, (g i j s - f s i j) ^ 2
        = ∑ i : Fin d, ∑ j : Fin m, ∫ s in Set.Icc 0 T, (g i j s - f s i j) ^ 2 :=
          Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hint i j
      _ ≤ ∑ i : Fin d, ∑ j : Fin m, δ' := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          refine le_trans (le_of_eq ?_) (hgi i j)
          refine integral_congr_ae (ae_of_all _ fun s => ?_)
          simp only [Real.norm_eq_abs]
          rw [Real.rpow_two, sq_abs]; ring
      _ = D * δ' := by simp [hD]; ring
  -- combine
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η * (16 * (T + 1) * (D + 1)) ≤ ε := by
    have := min_le_right 1 (ε / (16 * (T + 1) * (D + 1)))
    rw [← hη, le_div_iff₀ (by positivity)] at this; exact this
  have c1 : 2 * (T * (D * (4 * η ^ 2))) ≤ ε / 2 := by
    have e1 : η ^ 2 ≤ η := by nlinarith
    have e2 : T * D ≤ (T + 1) * (D + 1) := by nlinarith
    have e3 : 2 * (T * (D * (4 * η ^ 2))) ≤ 8 * ((T + 1) * (D + 1)) * η := by
      have := mul_le_mul e2 e1 (sq_nonneg η) (by positivity)
      nlinarith
    nlinarith
  have c2 : 2 * (D * δ') < ε / 2 := by
    have : δ' * (4 * (D + 1)) = ε := by rw [hδ']; field_simp
    nlinarith
  exact lt_of_le_of_lt (h1.trans (add_le_add (mul_le_mul_of_nonneg_left b1 two_pos.le)
    (mul_le_mul_of_nonneg_left b2 two_pos.le))) (by linarith)

end Dense2
end OMA.X471281
namespace OMA.X471281
open OMA.S_mo_471281 MeasureTheory ProbabilityTheory Filter Topology

section Fatou
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : ℝ → MeasurableSpace Ω} {m d : ℕ}
  {B : ℝ → Ω → (Fin m → ℝ)}

lemma frobSq_sub_comm (A C' : Matrix (Fin d) (Fin m) ℝ) : frobSq (A - C') = frobSq (C' - A) := by
  simp only [frobSq, Matrix.sub_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma euclidSq_neg (v : Fin d → ℝ) : euclidSq (-v) = euclidSq v := by
  simp [euclidSq]

lemma iS_measv (hU : UsualConditions μ ℱ) (hB : IsBrownianMotion μ ℱ m B)
    (L : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (hL : Vd L) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun ω => iS L B t ω) :=
  measurable_pi_lambda _ (iS_meas hU hB L hL ht)

theorem fatou_iso [IsProbabilityMeasure μ] (hU : UsualConditions μ ℱ)
    (hB : IsBrownianMotion μ ℱ m B) {t : ℝ} (ht : 0 ≤ t)
    (g : ℝ → Matrix (Fin d) (Fin m) ℝ) (hg : MB g)
    (ψ : ℕ → List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (hψV : ∀ j, Vd (ψ j))
    (hψ : Tendsto (fun j => ∫ s in Set.Icc 0 t, frobSq (eV (ψ j) s - g s)) atTop (𝓝 0))
    (Z : Ω → Fin d → ℝ)
    (hZ : ∀ᵐ ω ∂μ, Tendsto (fun j => iS (ψ j) B t ω) atTop (𝓝 (Z ω)))
    (L : List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ)) (hL : Vd L) :
    ∫⁻ ω, ENNReal.ofReal (euclidSq (iS L B t ω - Z ω)) ∂μ ≤
      ENNReal.ofReal (2 * ∫ s in Set.Icc 0 t, frobSq (eV L s - g s)) := by
  set A := ∫ s in Set.Icc 0 t, frobSq (eV L s - g s)
  have step1 : ∫⁻ ω, ENNReal.ofReal (euclidSq (iS L B t ω - Z ω)) ∂μ =
      ∫⁻ ω, liminf (fun j => ENNReal.ofReal (euclidSq (iS L B t ω - iS (ψ j) B t ω))) atTop ∂μ := by
    refine lintegral_congr_ae (hZ.mono fun ω hω => ?_)
    have : Tendsto (fun j => ENNReal.ofReal (euclidSq (iS L B t ω - iS (ψ j) B t ω))) atTop
        (𝓝 (ENNReal.ofReal (euclidSq (iS L B t ω - Z ω)))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((euclidSq_cont.tendsto _).comp (tendsto_const_nhds.sub hω))
    exact this.liminf_eq.symm
  rw [step1]
  refine (lintegral_liminf_le (fun j => ENNReal.measurable_ofReal.comp
    (euclidSq_cont.measurable.comp ((iS_measv hU hB L hL ht).sub
      (iS_measv hU hB _ (hψV j) ht))))).trans ?_
  have step2 : ∀ j, ∫⁻ ω, ENNReal.ofReal (euclidSq (iS L B t ω - iS (ψ j) B t ω)) ∂μ =
      ENNReal.ofReal (∫ s in Set.Icc 0 t, frobSq (eV L s - eV (ψ j) s)) := by
    intro j
    have hV := Vd_sub hL (hψV j)
    simp_rw [← iS_sub L (ψ j), ← eV_sub L (ψ j)]
    rw [← ito_iso hU hB _ hV ht, ofReal_integral_eq_lintegral_ofReal
      (euclidSq_integrable hU hB _ hV ht) (ae_of_all _ fun ω => euclidSq_nonneg _)]
  refine le_trans (le_of_eq (congrArg (fun u => liminf u atTop) (funext step2))) ?_
  have hle : ∀ j, ∫ s in Set.Icc 0 t, frobSq (eV L s - eV (ψ j) s) ≤
      2 * A + 2 * ∫ s in Set.Icc 0 t, frobSq (eV (ψ j) s - g s) := by
    intro j
    have := frobSq_tri_int (eV_MB L) (eV_MB (ψ j)) hg t
    simp_rw [frobSq_sub_comm (g _) (eV (ψ j) _)] at this
    exact this
  calc liminf (fun j => ENNReal.ofReal (∫ s in Set.Icc 0 t, frobSq (eV L s - eV (ψ j) s))) atTop
      ≤ liminf (fun j => ENNReal.ofReal
          (2 * A + 2 * ∫ s in Set.Icc 0 t, frobSq (eV (ψ j) s - g s))) atTop :=
        liminf_le_liminf (Eventually.of_forall fun j => ENNReal.ofReal_le_ofReal (hle j))
    _ = ENNReal.ofReal (2 * A) := by
      have : Tendsto (fun j => ENNReal.ofReal
          (2 * A + 2 * ∫ s in Set.Icc 0 t, frobSq (eV (ψ j) s - g s))) atTop
          (𝓝 (ENNReal.ofReal (2 * A + 2 * 0))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.add (hψ.const_mul 2))
      rw [mul_zero, add_zero] at this
      exact this.liminf_eq

end Fatou
end OMA.X471281
namespace OMA.X471281
open OMA.S_mo_471281 MeasureTheory ProbabilityTheory Filter Topology

lemma pi_meas_aux {d : ℕ} {α : Type*} [MeasurableSpace α] {g : α → Fin d → ℝ}
    (h : ∀ i, Measurable fun x => g x i) : Measurable g :=
  measurable_pi_lambda _ h

set_option maxHeartbeats 1000000 in
theorem wiener_version : type_of% @OMA.S_mo_471281.main := by
  intro T hT d m σ hσm hell Ω _ μ _ ℱ hU B hB
  classical
  obtain ⟨C, hC0, hC⟩ := hell
  have hσb : ∀ t x i j, |σ t x i j| ≤ Real.sqrt C := by
    intro t x i j
    have h := (hC t x (Pi.single i 1)).2
    have e1 : ∑ k, (Pi.single i (1:ℝ) : Fin d → ℝ) k *
        ((σ t x * (σ t x).transpose).mulVec (Pi.single i 1) k) = ∑ j, (σ t x i j) ^ 2 := by
      simp [Matrix.mul_apply, sq, Pi.single_apply]
    have e2 : euclidSq (Pi.single i (1:ℝ) : Fin d → ℝ) = 1 := by
      simp [euclidSq, Pi.single_apply]
    rw [e1, e2, mul_one] at h
    exact Real.abs_le_sqrt ((Finset.single_le_sum (f := fun j => (σ t x i j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans h)
  set σx : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin m) ℝ :=
    fun x s => if hs : s ∈ Set.Icc 0 T then σ ⟨s, hs⟩ x else 0 with hσx
  have hσx_eq : ∀ x s i j, σx x s i j =
      if s ∈ Set.Icc 0 T then σ (Set.projIcc 0 T hT.le s) x i j else 0 := by
    intro x s i j
    simp only [hσx]
    split_ifs with h
    · rw [Set.projIcc_of_mem hT.le h]
    · rfl
  have hσj : ∀ i j, Measurable (fun p : (Fin d → ℝ) × ℝ => σx p.1 p.2 i j) := by
    intro i j
    simp_rw [hσx_eq]
    exact Measurable.ite (measurableSet_Icc.preimage measurable_snd)
      ((hσm i j).comp (((continuous_projIcc (h := hT.le)).measurable.comp measurable_snd).prodMk measurable_fst))
      measurable_const
  have hσMB : ∀ x, MB (σx x) := by
    intro x i j
    refine ⟨(hσj i j).comp (measurable_const.prodMk measurable_id), Real.sqrt C, fun s => ?_⟩
    rw [hσx_eq]
    split_ifs
    · exact hσb _ _ _ _
    · simp
  obtain ⟨enum, henum⟩ := exists_surjective_nat (List (ℚ × ℚ × (Fin d → Fin m → ℚ)))
  set Φ : ℕ → List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ) := fun n => (enum n).map (conv T)
  have hΦT : ∀ n, ∀ p ∈ Φ n, 0 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ T := by
    intro n p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp
    exact conv_valid hT.le q
  have hΦV : ∀ n, Vd (Φ n) := fun n p hp => ⟨(hΦT n p hp).1, (hΦT n p hp).2.1⟩
  set err : ℕ → (Fin d → ℝ) → ℝ :=
    fun n x => ∫ s in Set.Icc 0 T, frobSq (eV (Φ n) s - σx x s) with herr
  have herr_meas : ∀ n, Measurable (err n) := by
    intro n
    have hF : Measurable (fun p : (Fin d → ℝ) × ℝ => frobSq (eV (Φ n) p.2 - σx p.1 p.2)) := by
      unfold frobSq
      simp only [Matrix.sub_apply]
      exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        (((eV_MB (Φ n) i j).1.comp measurable_snd).sub (hσj i j)).pow_const 2
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Set.Icc 0 T))).measurable
  have hex : ∀ (j : ℕ) x, ∃ n, err n x < (1 / 64) ^ j / 8 := by
    intro j x
    obtain ⟨l, hl⟩ := dense_approx hT (σx x) (hσMB x) (ε := (1 / 64) ^ j / 8) (by positivity)
    obtain ⟨n, rfl⟩ := henum l
    exact ⟨n, hl⟩
  set k : ℕ → (Fin d → ℝ) → ℕ := fun j x => Nat.find (hex j x) with hkdef
  have hk : ∀ j x, err (k j x) x < (1 / 64) ^ j / 8 := fun j x => Nat.find_spec (hex j x)
  have herr_nn : ∀ n x, 0 ≤ err n x := fun n x =>
    setIntegral_nonneg measurableSet_Icc fun s _ => frobSq_nonneg _
  have hsmall : ∀ x j, ∫ s in Set.Icc 0 T, frobSq (eV (Φ (k (j + 1) x)) s - eV (Φ (k j x)) s)
      ≤ (1 / 8) ^ j := by
    intro x j
    have h1 := frobSq_tri_int (eV_MB (Φ (k (j + 1) x))) (eV_MB (Φ (k j x))) (hσMB x) T
    simp_rw [frobSq_sub_comm (σx x _) (eV (Φ (k j x)) _)] at h1
    have h2 := hk (j + 1) x
    have h3 := hk j x
    have h4 : (1 / 64 : ℝ) ^ (j + 1) ≤ (1 / 64) ^ j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j)
    have h5 : (1 / 64 : ℝ) ^ j ≤ (1 / 8) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
    have h6 : (0 : ℝ) ≤ (1 / 64) ^ j := by positivity
    refine h1.trans ?_
    change 2 * err (k (j + 1) x) x + 2 * err (k j x) x ≤ _
    linarith
  -- the approximating sequence for parameter x
  set ψ : (Fin d → ℝ) → ℕ → List (ℝ × ℝ × Matrix (Fin d) (Fin m) ℝ) :=
    fun x j => Φ (k j x) with hψdef
  have hψV : ∀ x j, Vd (ψ x j) := fun x j => hΦV _
  have hAU : ∀ x, ∀ᵐ ω ∂μ, ∃ G : ℝ → Fin d → ℝ, ContinuousOn G (Set.Icc 0 T) ∧
      ∀ s ∈ Set.Icc 0 T, Tendsto (fun j => iS (ψ x j) B s ω) atTop (𝓝 (G s)) :=
    fun x => as_unif hU hB hT (ψ x) (hψV x) (hsmall x)
  have hadapt : ∀ (t : Set.Icc (0 : ℝ) T) (x : Fin d → ℝ) (i : Fin d),
      Measurable[ℱ t.1] (fun ω => limsup (fun j => iS (ψ x j) B t.1 ω i) atTop) :=
    fun t x i => Measurable.limsup fun j => iS_adapted hU hB _ (hψV x j) t.2.1 i
  have hlimeq : ∀ x ω (G : ℝ → Fin d → ℝ) (s : ℝ),
      Tendsto (fun j => iS (ψ x j) B s ω) atTop (𝓝 (G s)) →
      (fun i => limsup (fun j => iS (ψ x j) B s ω i) atTop) = G s := by
    intro x ω G s h
    funext i
    exact ((tendsto_pi_nhds.1 h) i).limsup_eq
  refine ⟨fun t x ω => x + fun i => limsup (fun j => iS (ψ x j) B t.1 ω i) atTop, ?_, ?_, ?_, ?_⟩
  · -- joint measurability
    have hjoint : ∀ n (i : Fin d), Measurable
        (fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) × Ω => iS (Φ n) B p.1.1 p.2.2 i) := by
      intro n i
      have := measurable_uncurry_of_continuous_of_measurable
        (u := fun (t : Set.Icc (0 : ℝ) T) ω => iS (Φ n) B t.1 ω i)
        (fun ω => ((continuous_apply i).comp (iS_cont hB _ ω)).comp continuous_subtype_val)
        (fun t => iS_meas hU hB _ (hΦV n) t.2.1 i)
      exact this.comp (f := fun p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) × Ω => (p.1, p.2.2))
        (measurable_fst.prodMk measurable_snd.snd)
    refine measurable_snd.fst.add (measurable_pi_lambda _ fun i => ?_)
    refine Measurable.limsup fun j => ?_
    exact Measurable.find (f := fun n (p : Set.Icc (0 : ℝ) T × (Fin d → ℝ) × Ω) =>
        iS (Φ n) B p.1.1 p.2.2 i)
      (p := fun n p => err n p.2.1 < (1 / 64) ^ j / 8) (fun n => hjoint n i)
      (fun n => measurableSet_lt ((herr_meas n).comp measurable_snd.fst) measurable_const)
      (fun p => hex j p.2.1)
  · -- adaptedness
    intro t x
    exact measurable_const.add (@pi_meas_aux d Ω (ℱ t.1) _ (fun i => hadapt t x i))
  · -- continuity
    intro x
    filter_upwards [hAU x] with ω hω
    obtain ⟨G, hGc, hGt⟩ := hω
    have : (fun t : Set.Icc (0 : ℝ) T =>
        x + fun i => limsup (fun j => iS (ψ x j) B t.1 ω i) atTop) = fun t => x + G t.1 := by
      funext t
      rw [hlimeq x ω G t.1 (hGt t.1 t.2)]
    rw [this]
    exact continuous_const.add (hGc.comp_continuous continuous_subtype_val (fun t => t.2))
  · -- Ito integral
    intro t x
    have hZeq : (fun ω => (x + fun i => limsup (fun j => iS (ψ x j) B t.1 ω i) atTop) - x) =
        fun ω => fun i => limsup (fun j => iS (ψ x j) B t.1 ω i) atTop := by
      funext ω; simp
    rw [hZeq]
    set Z : Ω → Fin d → ℝ := fun ω => fun i => limsup (fun j => iS (ψ x j) B t.1 ω i) atTop
    have hZm : Measurable Z := measurable_pi_lambda _ fun i => (hadapt t x i).mono (hU.le _) le_rfl
    have hZ : ∀ᵐ ω ∂μ, Tendsto (fun j => iS (ψ x j) B t.1 ω) atTop (𝓝 (Z ω)) := by
      filter_upwards [hAU x] with ω hω
      obtain ⟨G, _, hGt⟩ := hω
      have h := hGt t.1 t.2
      have : Z ω = G t.1 := hlimeq x ω G t.1 h
      rw [this]; exact h
    have hψt : Tendsto (fun j => ∫ s in Set.Icc 0 t.1, frobSq (eV (ψ x j) s - σx x s))
        atTop (𝓝 0) := by
      have hup : Tendsto (fun j : ℕ => (1 / 64 : ℝ) ^ j / 8) atTop (𝓝 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 64 : ℝ)) (by norm_num)
          (by norm_num)).div_const 8
        simpa using this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun j => setIntegral_nonneg measurableSet_Icc fun s _ => frobSq_nonneg _)
        (fun j => le_trans ?_ (hk j x).le)
      exact setIntegral_mono_set (frobSq_intOn (MB_sub (eV_MB _) (hσMB x)) T)
        (ae_of_all _ fun s => frobSq_nonneg _)
        (Set.Icc_subset_Icc_right t.2.2).eventuallyLE
    have key := fun L hL => fatou_iso hU hB t.2.1 (σx x) (hσMB x) (ψ x) (hψV x) hψt Z hZ L hL
    constructor
    · have h0 := key [] (fun p hp => by simp at hp)
      simp only [iS_nil, zero_sub, eV_nil, euclidSq_neg] at h0
      refine ⟨(euclidSq_cont.measurable.comp hZm).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => euclidSq_nonneg _)).2
          (lt_of_le_of_lt h0 ENNReal.ofReal_lt_top)⟩
    · intro gn hgn
      have hupper : ∀ n, ∫ ω, euclidSq ((gn n).itoSum B t.1 ω - Z ω) ∂μ ≤
          2 * ∫ s in Set.Icc 0 t.1, frobSq ((gn n).eval s - σx x s) := by
        intro n
        have hV : Vd (gn n).pieces := fun p hp => ⟨((gn n).valid p hp).1, ((gn n).valid p hp).2.1⟩
        have hk' := key _ hV
        have hmeas : Measurable (fun ω => euclidSq ((gn n).itoSum B t.1 ω - Z ω)) :=
          euclidSq_cont.measurable.comp ((iS_measv hU hB _ hV t.2.1).sub hZm)
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => euclidSq_nonneg _)
          hmeas.aestronglyMeasurable]
        exact ENNReal.toReal_le_of_le_ofReal
          (mul_nonneg two_pos.le (setIntegral_nonneg measurableSet_Icc fun s _ => frobSq_nonneg _))
          hk'
      have hl2 : Tendsto (fun n => 2 * ∫ s in Set.Icc 0 t.1, frobSq ((gn n).eval s - σx x s))
          atTop (𝓝 0) := by
        have := hgn.const_mul 2
        rw [mul_zero] at this
        exact this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl2
        (fun n => integral_nonneg fun ω => euclidSq_nonneg _) hupper

end OMA.X471281

theorem OMA.solution : type_of% @OMA.S_mo_471281.main := OMA.X471281.wiener_version

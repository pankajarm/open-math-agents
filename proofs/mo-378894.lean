import OMAStatements.S_mo_378894
import Mathlib
namespace OMA_H_O
open Finset Matrix Topology OMA.S_mo_378894

def G {n : ℕ} (a b : Frame n) (c : ℝ) : Prop := ∀ x y : ℝ, c*(|x|+|y|) ≤ planeSum a b x y

theorem strip_min {n : ℕ} (v w : Frame n) (c : ℝ) (h : ∀ z ∈ breaks v w, c ≤ strip v w z)
    (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : c ≤ strip v w t := by
  classical
  have m0 : (0:ℝ) ∈ breaks v w := by simp [breaks]
  have m1 : (1:ℝ) ∈ breaks v w := by simp [breaks]
  have mr : ∀ i, 0 ≤ -w i/v i → -w i/v i ≤ 1 → -w i/v i ∈ breaks v w := by
    intro i a b
    unfold breaks
    simp only [mem_insert, mem_filter, mem_image, mem_univ, true_and]
    exact Or.inr (Or.inr ⟨⟨i,rfl⟩,a,b⟩)
  obtain ⟨p,hp,hpm⟩ := ((breaks v w).filter (fun z => z ≤ t)).exists_max_image id ⟨0, by simp [m0,h0]⟩
  obtain ⟨q,hq,hqm⟩ := ((breaks v w).filter (fun z => t ≤ z)).exists_min_image id ⟨1, by simp [m1,h1]⟩
  simp only [mem_filter, id] at hp hpm hq hqm
  have p0 := hpm 0 ⟨m0,h0⟩
  have q1 := hqm 1 ⟨m1,h1⟩
  rcases eq_or_lt_of_le (hp.2.trans hq.2) with e | hpq
  · have : t = p := le_antisymm (by rw [e]; exact hq.2) hp.2
    rw [this]; exact h p hp.1
  have key : ∀ i, (q-t)*|v i*p+w i| + (t-p)*|v i*q+w i| ≤ (q-p)*|v i*t+w i| := by
    intro i
    have hs : 0 ≤ (v i*p+w i)*(v i*q+w i) := by
      by_contra hn
      push_neg at hn
      have hv : v i ≠ 0 := by
        intro hv; rw [hv] at hn; nlinarith [mul_self_nonneg (w i)]
      obtain ⟨r, hr⟩ : ∃ r, r = -w i/v i := ⟨_, rfl⟩
      have hw : w i = -(r * v i) := by rw [hr]; field_simp
      have hv2 : 0 < v i^2 := by positivity
      have hh : (p-r)*(q-r) < 0 := by
        rw [hw] at hn
        by_contra hc
        push_neg at hc
        nlinarith [mul_nonneg hv2.le hc]
      have hpr : p < r := by by_contra hc; push_neg at hc; nlinarith
      have hrq : r < q := by by_contra hc; push_neg at hc; nlinarith
      have hrm := mr i (by rw [← hr]; linarith) (by rw [← hr]; linarith)
      rw [← hr] at hrm
      rcases le_total r t with h' | h'
      · linarith [hpm r ⟨hrm,h'⟩]
      · linarith [hqm r ⟨hrm,h'⟩]
    have e : (q-p)*(v i*t+w i) = (q-t)*(v i*p+w i)+(t-p)*(v i*q+w i) := by ring
    have a1 : 0 ≤ q-t := by linarith [hq.2]
    have a2 : 0 ≤ t-p := by linarith [hp.2]
    have e9 : (q-p)*|v i*t+w i| = |(q-p)*(v i*t+w i)| := by rw [abs_mul, abs_of_pos (sub_pos.2 hpq)]
    rw [e9, e]
    rcases mul_nonneg_iff.1 hs with ⟨x,y⟩ | ⟨x,y⟩
    · rw [abs_of_nonneg x, abs_of_nonneg y]; exact le_abs_self _
    · rw [abs_of_nonpos x, abs_of_nonpos y]
      refine le_trans (le_of_eq ?_) (neg_le_abs _)
      ring
  have ks : (q-t)*strip v w p + (t-p)*strip v w q ≤ (q-p)*strip v w t := by
    unfold strip
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum (fun i _ => key i)
  have b1 := mul_le_mul_of_nonneg_left (h p hp.1) (sub_nonneg.2 hq.2)
  have b2 := mul_le_mul_of_nonneg_left (h q hq.1) (sub_nonneg.2 hp.2)
  have : (q-p)*c ≤ (q-p)*strip v w t := by linarith
  exact le_of_mul_le_mul_left this (sub_pos.2 hpq)

theorem hom {n : ℕ} (a b : Frame n) (r x y : ℝ) : planeSum a b (r*x) (r*y) = |r| * planeSum a b x y := by
  unfold planeSum
  rw [mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← abs_mul]; congr 1; ring

theorem strip_eq {n : ℕ} (a b : Frame n) (s z : ℝ) :
    strip (fun i => a i-s*b i) (fun i => s*b i) z = planeSum a b z (s*(1-z)) := by
  unfold strip planeSum
  refine sum_congr rfl (fun i _ => ?_)
  congr 1; ring

theorem sgn (x : ℝ) : ∃ s : ℝ, (s = -1 ∨ s = 1) ∧ x = s*|x| := by
  rcases le_total 0 x with h | h
  · exact ⟨1, Or.inr rfl, by rw [abs_of_nonneg h]; ring⟩
  · exact ⟨-1, Or.inl rfl, by rw [abs_of_nonpos h]; ring⟩

theorem fin_G {n : ℕ} (a b : Frame n) (c : ℝ) (h : finiteFloor a b c) : G a b c := by
  intro x y
  obtain ⟨s1,h1,e1⟩ := sgn x
  obtain ⟨s2,h2,e2⟩ := sgn y
  rcases eq_or_lt_of_le (add_nonneg (abs_nonneg x) (abs_nonneg y)) with hN | hN
  · rw [← hN, mul_zero]; exact sum_nonneg (fun i _ => abs_nonneg _)
  set N := |x|+|y| with hNd
  have hz := strip_min _ _ c (h (s1*s2) (by rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> norm_num))
    (|x|/N) (by positivity) (by rw [div_le_one hN]; linarith [abs_nonneg y])
  rw [strip_eq] at hz
  have q1 : s1*s1 = 1 := by rcases h1 with rfl | rfl <;> norm_num
  have ex : x = (s1*N)*(|x|/N) := by
    field_simp; exact e1
  have ey : y = (s1*N)*(s1*s2*(1-|x|/N)) := by
    have : N*(1-|x|/N) = |y| := by field_simp; rw [hNd]; ring
    calc y = (s1*s1)*(s2*|y|) := by rw [q1, one_mul]; exact e2
      _ = _ := by rw [← this]; ring
  have : planeSum a b x y = N * planeSum a b (|x|/N) (s1*s2*(1-|x|/N)) := by
    conv_lhs => rw [ex, ey]
    rw [hom, abs_mul, abs_of_pos hN]
    rcases h1 with rfl | rfl <;> norm_num
  rw [this, mul_comm]
  exact mul_le_mul_of_nonneg_left hz hN.le

theorem br {n : ℕ} (v w : Frame n) (z : ℝ) (h : z ∈ breaks v w) :
    0 ≤ z ∧ z ≤ 1 ∧ (z = 0 ∨ z = 1 ∨ ∃ i, z = -w i/v i) := by
  classical
  unfold breaks at h
  simp only [mem_insert, mem_filter, mem_image, mem_univ, true_and] at h
  rcases h with rfl | rfl | ⟨⟨i,hi⟩,h0,h1⟩
  · norm_num
  · norm_num
  · exact ⟨h0,h1,Or.inr (Or.inr ⟨i,hi.symm⟩)⟩

theorem unit1 (s z : ℝ) (hs : s = -1 ∨ s = 1) (h0 : 0 ≤ z) (h1 : z ≤ 1) : |z|+|s*(1-z)| = 1 := by
  rw [abs_mul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h1)]
  rcases hs with rfl | rfl <;> norm_num

theorem G_fin {n : ℕ} (a b : Frame n) (c : ℝ) (h : G a b c) : finiteFloor a b c := by
  intro s hs z hz
  have hs' : s = -1 ∨ s = 1 := by simpa using hs
  obtain ⟨h0,h1,-⟩ := br _ _ z hz
  have := h z (s*(1-z))
  rw [unit1 s z hs' h0 h1, mul_one] at this
  rw [strip_eq]; exact this

theorem G_poly {n : ℕ} (a b : Frame n) (c : ℝ) : G a b c ↔ polynomialFloor a b c := by
  constructor
  · intro h
    refine ⟨by simpa using h 1 0, by simpa using h 0 1, fun j => ?_⟩
    have := h (b j) (-a j)
    rwa [abs_neg] at this
  · rintro ⟨h10,h01,hj⟩
    apply fin_G
    intro s hs z hz
    have hs' : s = -1 ∨ s = 1 := by simpa using hs
    obtain ⟨h0,h1,h2⟩ := br _ _ z hz
    rw [strip_eq]
    have z0 : c ≤ planeSum a b 0 (s*(1-0)) := by
      have := hom a b s 0 1
      have e : |s| = 1 := by rcases hs' with rfl | rfl <;> norm_num
      rw [e, one_mul, mul_zero] at this
      rw [sub_zero, this]; exact h01
    rcases h2 with rfl | rfl | ⟨i,hi⟩
    · exact z0
    · simpa using h10
    · by_cases hr : a i - s*b i = 0
      · have : z = 0 := by rw [hi]; simp [hr]
        rw [this]; exact z0
      · have ss : s*s = 1 := by rcases hs' with rfl | rfl <;> norm_num
        have e1 : z = (-s/(a i-s*b i))*b i := by rw [hi]; ring
        have e2 : s*(1-z) = (-s/(a i-s*b i))*(-a i) := by
          rw [hi]; field_simp; ring
        have u := unit1 s z hs' h0 h1
        rw [e2] at u ⊢
        rw [e1] at u ⊢
        rw [hom]
        rw [abs_mul, abs_mul, abs_neg (a i), ← mul_add] at u
        have := mul_le_mul_of_nonneg_left (hj i) (abs_nonneg (-s/(a i-s*b i)))
        calc c = c*(abs (-s/(a i-s*b i))*(abs (b i)+abs (a i))) := by rw [u, mul_one]
          _ ≤ _ := by linarith

theorem norm_G {n : ℕ} (a b : Frame n) (t : ℝ) (ht : 0 < t) : normAtMost a b t ↔ G a b t⁻¹ := by
  unfold normAtMost G
  refine forall_congr' fun x => forall_congr' fun y => ?_
  rw [inv_mul_le_iff₀ ht]

theorem norm_pos {n : ℕ} (a b : Frame n) (t : ℝ) (h : normAtMost a b t) : 0 < t := by
  have := h 1 0
  have h2 : 0 ≤ planeSum a b 1 0 := sum_nonneg (fun i _ => abs_nonneg _)
  simp only [abs_one, abs_zero, add_zero] at this
  by_contra hc
  push_neg at hc
  nlinarith

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem isoext {n : ℕ} (f g : Fin 4 → E n) (h : ∀ i j, inner ℝ (f i) (f j) = inner ℝ (g i) (g j)) :
    ∃ T : E n →ₗᵢ[ℝ] E n, ∀ i, T (f i) = g i := by
  classical
  let A := Fintype.linearCombination ℝ f
  let B := Fintype.linearCombination ℝ g
  have hn : ∀ x, ‖A x‖ = ‖B x‖ := by
    intro x
    have : inner ℝ (A x) (A x) = inner ℝ (B x) (B x) := by
      simp only [A, B, Fintype.linearCombination_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right, h]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  have hk : LinearMap.ker A ≤ LinearMap.ker B := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← norm_eq_zero, ← hn, hx, norm_zero]
  let L0 : LinearMap.range A →ₗ[ℝ] E n := (LinearMap.ker A).liftQ B hk ∘ₗ A.quotKerEquivRange.symm.toLinearMap
  have hL : ∀ x, L0 ⟨A x, x, rfl⟩ = B x := by
    intro x
    have : A.quotKerEquivRange.symm ⟨A x, x, rfl⟩ = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    change (LinearMap.ker A).liftQ B hk (A.quotKerEquivRange.symm ⟨A x, x, rfl⟩) = B x
    rw [this]; rfl
  let L : LinearMap.range A →ₗᵢ[ℝ] E n := ⟨L0, by rintro ⟨_,x,rfl⟩; rw [hL]; exact (hn x).symm⟩
  refine ⟨L.extend, fun i => ?_⟩
  have e1 : f i = A (Pi.single i 1) := by simp [A, Fintype.linearCombination_apply_single]
  have e2 : g i = B (Pi.single i 1) := by simp [B, Fintype.linearCombination_apply_single]
  rw [e1, e2, ← hL]
  exact L.extend_apply ⟨A (Pi.single i 1), _, rfl⟩

def io {n : ℕ} (a : Frame n) : E n := WithLp.toLp 2 a
theorem inn {n : ℕ} (u w : Frame n) : inner ℝ (io u) (io w) = dotProduct u w := by
  simp [io, PiLp.inner_apply, dotProduct, mul_comm]

theorem nio {n : ℕ} (u : Frame n) : ‖io u‖ = Real.sqrt (dotProduct u u) := by
  rw [norm_eq_sqrt_real_inner, inn]

theorem ofT {n : ℕ} (T : E n →ₗᵢ[ℝ] E n) : ∃ Q : Square n, Q.transpose*Q = 1 ∧
    (∀ i j, Q i j = (T (io (Pi.single j 1))).ofLp i) := by
  refine ⟨fun i j => (T (io (Pi.single j 1))).ofLp i, ?_, fun _ _ => rfl⟩
  ext i j
  have := inn (T (io (Pi.single i 1))).ofLp (T (io (Pi.single j 1))).ofLp
  have h2 : inner ℝ (T (io (Pi.single i 1))) (T (io (Pi.single j 1))) = _ := T.inner_map_map _ _
  rw [inn] at h2
  have h3 := this.symm.trans h2
  change dotProduct (T (io (Pi.single i 1))).ofLp (T (io (Pi.single j 1))).ofLp = _
  rw [h3]
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

theorem ext1 {m : ℕ} (c d a b : Frame (m+2)) (h : orthoPair c d) (h2 : orthoPair a b)
    (hr : rowBlock c d a b) : ∃ Q, Completion c d Q ∧ Q 0 = a ∧ Q 1 = b := by
  obtain ⟨c1,c2,c3⟩ := h
  obtain ⟨a1,a2,a3⟩ := h2
  obtain ⟨r1,r2,r3,r4⟩ := hr
  have c4 := (dotProduct_comm d c).trans c3
  have a4 := (dotProduct_comm b a).trans a3
  obtain ⟨T,hT⟩ := isoext ![io (Pi.single 0 1), io (Pi.single 1 1), io a, io b]
    ![io c, io d, io (Pi.single 0 1), io (Pi.single 1 1)] (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [inn, nio, c1,c2,c3,c4,a1,a2,a3,a4,r1,r2,r3,r4])
  obtain ⟨Q,hQ,hq⟩ := ofT T
  have t0 : T (io (Pi.single 0 1)) = io c := hT 0
  have t1 : T (io (Pi.single 1 1)) = io d := hT 1
  have t2 : T (io a) = io (Pi.single 0 1) := hT 2
  have t3 : T (io b) = io (Pi.single 1 1) := hT 3
  refine ⟨Q, ⟨hQ, fun i => by rw [hq, t0]; rfl, fun i => by rw [hq, t1]; rfl⟩, ?_, ?_⟩
  · ext j
    have := T.inner_map_map (io (Pi.single j 1)) (io a)
    rw [t2, inn] at this
    have h4 := (inn (T (io (Pi.single j 1))).ofLp (Pi.single 0 1)).symm.trans this
    rw [hq]; simpa using h4
  · ext j
    have := T.inner_map_map (io (Pi.single j 1)) (io b)
    rw [t3, inn] at this
    have h4 := (inn (T (io (Pi.single j 1))).ofLp (Pi.single 1 1)).symm.trans this
    rw [hq]; simpa using h4

theorem ext0 {m : ℕ} (c d : Frame (m+2)) (h : orthoPair c d) : ∃ Q, Completion c d Q := by
  obtain ⟨c1,c2,c3⟩ := h
  have c4 := (dotProduct_comm d c).trans c3
  obtain ⟨T,hT⟩ := isoext ![io (Pi.single 0 1), io (Pi.single 1 1), io (Pi.single 0 1), io (Pi.single 1 1)]
    ![io c, io d, io c, io d] (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [inn, nio, c1,c2,c3,c4])
  obtain ⟨Q,hQ,hq⟩ := ofT T
  have t0 : T (io (Pi.single 0 1)) = io c := hT 0
  have t1 : T (io (Pi.single 1 1)) = io d := hT 1
  exact ⟨Q, hQ, fun i => by rw [hq, t0]; rfl, fun i => by rw [hq, t1]; rfl⟩

theorem rows {m : ℕ} (c d : Frame (m+2)) (Q : Square (m+2)) (h : Completion c d Q) :
    orthoPair (Q 0) (Q 1) ∧ rowBlock c d (Q 0) (Q 1) := by
  obtain ⟨h1,h2,h3⟩ := h
  have hh := mul_eq_one_comm.1 h1
  refine ⟨⟨?_,?_,?_⟩, h2 0, h3 0, h2 1, h3 1⟩
  · exact (congr_fun (congr_fun hh 0) 0).trans (by simp)
  · exact (congr_fun (congr_fun hh 1) 1).trans (by simp)
  · exact (congr_fun (congr_fun hh 0) 1).trans (by simp)

def F {m : ℕ} (c d : Frame (m+2)) (v : ℝ) : Prop := ∃ Q, Completion c d Q ∧ G (Q 0) (Q 1) v

theorem ep (k : ℕ) : 0 < eps k := by unfold eps; positivity

theorem rnd (k : ℕ) (x : ℝ) (hx : |x| ≤ 1) : ∃ u : Digit k, |entry k u - x| ≤ eps k ∧ |entry k u| ≤ 1 := by
  have hK : (0:ℝ) < (k:ℝ)+1 := by positivity
  obtain ⟨x1,x2⟩ := abs_le.1 hx
  have h0 : 0 ≤ (x+1)*((k:ℝ)+1) := mul_nonneg (by linarith) hK.le
  have f1 := Nat.floor_le h0
  have f2 := Nat.lt_floor_add_one ((x+1)*((k:ℝ)+1))
  set f := ⌊(x+1)*((k:ℝ)+1)⌋₊
  have f3 : (f:ℝ) ≤ 2*((k:ℝ)+1) := by nlinarith
  have f4 : f ≤ 2*(k+1) := by exact_mod_cast f3
  refine ⟨⟨f, by omega⟩, ?_, ?_⟩
  · have : entry k ⟨f, by omega⟩ - x = ((f:ℝ)-(x+1)*((k:ℝ)+1))/((k:ℝ)+1) := by
      unfold entry; field_simp; ring
    rw [this, abs_div, abs_of_pos hK]; unfold eps
    apply div_le_div_of_nonneg_right _ hK.le
    rw [abs_le]; constructor <;> linarith
  · unfold entry
    have : (f:ℝ)/((k:ℝ)+1) ≤ 2 := by rw [div_le_iff₀ hK]; exact f3
    have : 0 ≤ (f:ℝ)/((k:ℝ)+1) := by positivity
    rw [abs_le]; constructor <;> simp only <;> linarith

theorem ent {n : ℕ} (Q : Square n) (h : Q.transpose*Q = 1) (i j : Fin n) : |Q i j| ≤ 1 := by
  have h1 : ∑ l, Q l j * Q l j = 1 := by
    simpa [Matrix.mul_apply] using congr_fun (congr_fun h j) j
  have h2 := single_le_sum (f := fun l => Q l j * Q l j) (fun l _ => mul_self_nonneg _) (mem_univ i)
  rw [h1] at h2
  exact abs_le_one_iff_mul_self_le_one.2 h2

theorem F_pass {m : ℕ} (c d : Frame (m+2)) (v : ℝ) (h : F c d v) (k : ℕ) : passes c d v k := by
  obtain ⟨Q,⟨h1,h2,h3⟩,hG⟩ := h
  have he := ent Q h1
  choose z hz hz1 using fun i j => rnd k (Q i j) (he i j)
  refine ⟨z, ?_, ?_, ?_⟩
  · intro i j
    have h4 : (if i = j then (1:ℝ) else 0) = ∑ l, Q l i * Q l j := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using (congr_fun (congr_fun h1 i) j).symm
    rw [h4]; unfold OMA.S_mo_378894.gram decode
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2*eps k) ?_).trans ?_)
    · intro l _
      have : entry k (z l i) * entry k (z l j) - Q l i * Q l j =
        (entry k (z l i) - Q l i) * entry k (z l j) + Q l i * (entry k (z l j) - Q l j) := by ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [mul_le_mul (hz l i) (hz1 l j) (abs_nonneg _) (ep k).le, mul_le_mul (he l i) (hz l j) (abs_nonneg _) zero_le_one]
    · simp; apply le_of_eq; ring
  · intro i; rw [← h2, ← h3]; exact ⟨hz i 0, hz i 1⟩
  · intro s hs t ht
    have hs' : s = -1 ∨ s = 1 := by simpa using hs
    obtain ⟨t0,t1,-⟩ := br _ _ t ht
    have u := unit1 s t hs' t0 t1
    rw [strip_eq]
    have hg := hG t (s*(1-t))
    rw [u, mul_one] at hg
    have : planeSum (Q 0) (Q 1) t (s*(1-t)) ≤ planeSum (decode k z 0) (decode k z 1) t (s*(1-t)) + (m+2:ℕ)*eps k := by
      have e : ((m+2:ℕ):ℝ)*eps k = ∑ _i : Fin (m+2), eps k := by simp
      rw [e]; unfold planeSum; rw [← sum_add_distrib]
      refine sum_le_sum (fun i _ => ?_)
      have e2 : Q 0 i*t+Q 1 i*(s*(1-t)) = (decode k z 0 i*t+decode k z 1 i*(s*(1-t))) +
        (-((entry k (z 0 i)-Q 0 i)*t) + -((entry k (z 1 i)-Q 1 i)*(s*(1-t)))) := by unfold decode; ring
      rw [e2]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans ?_))
      rw [abs_neg, abs_neg, abs_mul, abs_mul]
      have q1 := mul_le_mul_of_nonneg_right (hz 0 i) (abs_nonneg t)
      have q2 := mul_le_mul_of_nonneg_right (hz 1 i) (abs_nonneg (s*(1-t)))
      have q3 : eps k * |t| + eps k * |s*(1-t)| = eps k := by rw [← mul_add, u, mul_one]
      linarith
    linarith

theorem lim {m : ℕ} (c d : Frame (m+2)) (v : ℕ → ℝ) (V : ℝ) (hv : Filter.Tendsto v Filter.atTop (𝓝 V))
    (h : ∀ k, passes c d (v k) k) : F c d V := by
  choose z h1 h2 h3 using h
  have hb : ∀ k, (fun i j => decode k (z k) i j) ∈ Set.Icc (fun _ _ => -1 : Fin (m+2) → Fin (m+2) → ℝ) (fun _ _ => 1) := by
    intro k
    have hK : (0:ℝ) < (k:ℝ)+1 := by positivity
    have : ∀ i j, 0 ≤ ((z k i j).val:ℝ)/((k:ℝ)+1) ∧ ((z k i j).val:ℝ)/((k:ℝ)+1) ≤ 2 := by
      intro i j
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hK]
      have : (z k i j).val ≤ 2*(k+1) := by have := (z k i j).isLt; omega
      exact_mod_cast this
    constructor <;> intro i j <;> simp only [decode, entry] <;> linarith [(this i j).1, (this i j).2]
  obtain ⟨Q,-,φ,hφ,hl⟩ := isCompact_Icc.tendsto_subseq hb
  have hij : ∀ i j, Filter.Tendsto (fun k => decode (φ k) (z (φ k)) i j) Filter.atTop (𝓝 (Q i j)) :=
    fun i j => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hl i) j
  have he : Filter.Tendsto (fun k => eps (φ k)) Filter.atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have zz : ∀ x : ℝ, |x| ≤ 0 → x = 0 := fun x hx => abs_eq_zero.1 (le_antisymm hx (abs_nonneg x))
  refine ⟨Q, ⟨?_, ?_, ?_⟩, ?_⟩
  · ext i j
    have a1 : Filter.Tendsto (fun k => |OMA.S_mo_378894.gram (decode (φ k) (z (φ k))) i j - (if i=j then 1 else 0)|) Filter.atTop
        (𝓝 |(∑ l, Q l i * Q l j) - (if i=j then 1 else 0)|) :=
      ((tendsto_finset_sum _ (fun l _ => (hij l i).mul (hij l j))).sub_const _).abs
    have a2 := he.const_mul (2*((m+2:ℕ):ℝ))
    rw [mul_zero] at a2
    have := zz _ (le_of_tendsto_of_tendsto' a1 a2 (fun k => h1 (φ k) i j))
    rw [Matrix.one_apply]
    exact sub_eq_zero.1 this
  · intro i
    have := zz _ (le_of_tendsto_of_tendsto' ((hij i 0).sub_const (c i)).abs he (fun k => (h2 (φ k) i).1))
    linarith
  · intro i
    have := zz _ (le_of_tendsto_of_tendsto' ((hij i 1).sub_const (d i)).abs he (fun k => (h2 (φ k) i).2))
    linarith
  · intro x y
    have a1 : Filter.Tendsto (fun k => planeSum (decode (φ k) (z (φ k)) 0) (decode (φ k) (z (φ k)) 1) x y) Filter.atTop
        (𝓝 (planeSum (Q 0) (Q 1) x y)) :=
      tendsto_finset_sum _ (fun l _ => (((hij 0 l).mul_const x).add ((hij 1 l).mul_const y)).abs)
    have a2 := ((hv.comp hφ.tendsto_atTop).sub (he.const_mul ((m+2:ℕ):ℝ))).mul_const (|x|+|y|)
    rw [mul_zero, sub_zero] at a2
    exact le_of_tendsto_of_tendsto' a2 a1 (fun k => fin_G _ _ _ (h3 (φ k)) x y)

theorem mono {m : ℕ} (c d : Frame (m+2)) (v w : ℝ) (k : ℕ) (hvw : v ≤ w) (h : passes c d w k) : passes c d v k := by
  obtain ⟨z,h1,h2,h3⟩ := h
  exact ⟨z,h1,h2,fun s hs t ht => le_trans (by linarith) (h3 s hs t ht)⟩

theorem Fiff {m : ℕ} (c d : Frame (m+2)) (v : ℝ) : F c d v ↔ ∀ k, passes c d v k :=
  ⟨F_pass c d v, lim c d _ v tendsto_const_nhds⟩

theorem Fbd {m : ℕ} (c d : Frame (m+2)) (v : ℝ) (h : F c d v) : v ≤ (m:ℝ)+2 := by
  obtain ⟨Q,hQ,hG⟩ := h
  have h1 := hG 1 0
  have h2 : planeSum (Q 0) (Q 1) 1 0 ≤ ∑ _i : Fin (m+2), (1:ℝ) :=
    sum_le_sum (fun i _ => by simpa using ent Q hQ.1 0 i)
  simp at h1 h2
  linarith

theorem Fhalf {m : ℕ} (c d : Frame (m+2)) (h : orthoPair c d) : F c d (1/2) := by
  obtain ⟨Q,hQ⟩ := ext0 c d h
  refine ⟨Q,hQ,fun x y => ?_⟩
  obtain ⟨⟨a1,a2,a3⟩,-⟩ := rows c d Q hQ
  have h0 : 0 ≤ planeSum (Q 0) (Q 1) x y := sum_nonneg (fun i _ => abs_nonneg _)
  have h1 : ∑ i, (abs (Q 0 i*x+Q 1 i*y))*(abs (Q 0 i*x+Q 1 i*y)) ≤ planeSum (Q 0) (Q 1) x y * planeSum (Q 0) (Q 1) x y := by
    conv_rhs => rw [planeSum, sum_mul]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => (abs (Q 0 i*x+Q 1 i*y))) (fun j _ => abs_nonneg _) (mem_univ i)) (abs_nonneg _))
  have h2 : ∑ i, (abs (Q 0 i*x+Q 1 i*y))*(abs (Q 0 i*x+Q 1 i*y)) = x^2*dotProduct (Q 0) (Q 0) + y^2*dotProduct (Q 1) (Q 1) + 2*x*y*dotProduct (Q 0) (Q 1) := by
    simp only [dotProduct, mul_sum, ← sum_add_distrib, abs_mul_abs_self]
    exact sum_congr rfl (fun i _ => by ring)
  rw [h2, a1, a2, a3] at h1
  by_contra hc
  push_neg at hc
  nlinarith [sq_abs x, sq_abs y, sq_nonneg (|x|-|y|), abs_nonneg x, abs_nonneg y]

theorem Fmax {m : ℕ} (c d : Frame (m+2)) (h : orthoPair c d) : ∃ V, 0 < V ∧ F c d V ∧ ∀ v, F c d v → v ≤ V := by
  have hb : BddAbove {v | F c d v} := ⟨(m:ℝ)+2, fun v hv => Fbd c d v hv⟩
  obtain ⟨u,-,hu,hm⟩ := exists_seq_tendsto_sSup ⟨1/2, Fhalf c d h⟩ hb
  refine ⟨_, lt_of_lt_of_le (by norm_num) (le_csSup hb (Fhalf c d h)), lim c d u _ hu (fun k => F_pass c d _ (hm k) k), fun v hv => le_csSup hb hv⟩

theorem est {m : ℕ} (c d : Frame (m+2)) (V : ℝ) (hV : 0 < V) (hF : F c d V) (hm : ∀ v, F c d v → v ≤ V) :
    Filter.Tendsto (estimate c d) Filter.atTop (𝓝 V) := by
  classical
  have lo : ∀ k, V - eps k ≤ estimate c d k := by
    intro k
    have hK : (0:ℝ) < (k:ℝ)+1 := by positivity
    have f1 := Nat.floor_le (mul_nonneg hV.le hK.le)
    have f2 := Nat.lt_floor_add_one (V*((k:ℝ)+1))
    have hmem : ⌊V*((k:ℝ)+1)⌋₊ ∈ trials c d k := by
      unfold trials
      simp only [mem_insert, mem_filter, mem_range]
      refine Or.inr ⟨?_, fun l _ => mono c d _ V l (by rw [div_le_iff₀ hK]; exact f1) (F_pass c d V hF l)⟩
      have : ((⌊V*((k:ℝ)+1)⌋₊:ℕ):ℝ) ≤ (((k+1)*(m+2) : ℕ):ℝ) := by
        push_cast; nlinarith [Fbd c d V hF]
      have := Nat.cast_le.1 this
      omega
    have h3 : ((⌊V*((k:ℝ)+1)⌋₊:ℕ):ℝ) ≤ _ := Nat.cast_le.2 (le_max' _ _ hmem)
    unfold estimate eps
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hK]
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hn : ¬ F c d (V+ε) := fun hh => by linarith [hm _ hh]
  rw [Fiff] at hn
  push_neg at hn
  obtain ⟨l,hl⟩ := hn
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hε
  refine ⟨max l N, fun k hk => ?_⟩
  have k1 : l ≤ k := le_trans (le_max_left _ _) hk
  have k2 : N ≤ k := le_trans (le_max_right _ _) hk
  have e1 : eps k < ε := lt_of_le_of_lt (Nat.one_div_le_one_div k2) hN
  rw [Real.dist_eq, abs_lt]
  refine ⟨by linarith [lo k], ?_⟩
  by_contra hc
  push_neg at hc
  have hmem := (trials c d k).max'_mem ⟨0, by simp [trials]⟩
  have tr : ∀ j, j ∈ trials c d k → j = 0 ∨ (j < (k+1)*(m+2)+1 ∧ ∀ l ≤ k, passes c d ((j:ℝ)/((k:ℝ)+1)) l) := by
    intro j hj
    unfold trials at hj
    simpa only [mem_insert, mem_filter, mem_range] using hj
  rcases tr _ hmem with h0 | ⟨-,h1⟩
  · have : estimate c d k = 0 := by unfold estimate; rw [h0]; simp
    linarith
  · exact hl (mono c d _ (estimate c d k) l (by linarith) (h1 l k1))
end OMA_H_O
open OMA_H_O OMA.S_mo_378894 in
theorem OMA.solution : type_of% @OMA.S_mo_378894.main := by
  intro m c d h
  have key : ∀ t : ℝ, 0 < t → ((∃ Q, Completion c d Q ∧ normAtMost (Q 0) (Q 1) t) ↔ F c d t⁻¹) := by
    intro t ht
    exact exists_congr fun Q => and_congr_right fun _ => norm_G _ _ t ht
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    constructor
    · rintro ⟨Q,hQ,rfl,rfl⟩; exact rows c d Q hQ
    · rintro ⟨h1,h2⟩; exact ext1 c d a b h h1 h2
  · intro t ht
    rw [key t ht]
    constructor
    · rintro ⟨Q,hQ,hG⟩
      exact ⟨_,_,(rows c d Q hQ).1,(rows c d Q hQ).2,(G_poly _ _ _).1 hG⟩
    · rintro ⟨a,b,h1,h2,h3⟩
      obtain ⟨Q,hQ,rfl,rfl⟩ := ext1 c d a b h h1 h2
      exact ⟨Q,hQ,(G_poly _ _ _).2 h3⟩
  · obtain ⟨V,hV,hF,hm⟩ := Fmax c d h
    have hat : ∃ Q, Completion c d Q ∧ normAtMost (Q 0) (Q 1) V⁻¹ := (key _ (inv_pos.2 hV)).2 (by rwa [inv_inv])
    refine ⟨V⁻¹, inv_pos.2 hV, (est c d V hV hF hm).inv₀ hV.ne', hat, ?_, ?_⟩
    · intro t
      constructor
      · rintro ⟨Q,hQ,hn⟩
        have ht := norm_pos _ _ t hn
        have := hm _ ((key t ht).1 ⟨Q,hQ,hn⟩)
        exact inv_le_of_inv_le₀ ht this
      · intro ht
        have ht0 : 0 < t := lt_of_lt_of_le (inv_pos.2 hV) ht
        obtain ⟨Q,hQ,hn⟩ := hat
        exact ⟨Q,hQ,fun x y => (hn x y).trans (mul_le_mul_of_nonneg_right ht (Finset.sum_nonneg (fun i _ => abs_nonneg _)))⟩
    · intro t ht
      rw [key t ht, Fiff]

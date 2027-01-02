import OMAStatements.S_mo_360516_c2
import Mathlib

/-!
Proof of the corrected edition mo-360516-c2. `Good` are the weights, `exists_good` builds them by
induction, `key2` is the key sum, `nonsing` shows that the kernel is trivial, `sing_a` and
`sing_b` give kernel vectors in the bad characteristics, `field_case` joins them.
-/

namespace MO360516

open Matrix Finset
open Classical

variable {F : Type} [Field F]

theorem fac {n m r : ℕ} (M : Matrix (Fin n) (Fin m) F) (hM : M.rank = r) :
    ∃ (i : Matrix (Fin n) (Fin r) F) (t : Matrix (Fin r) (Fin m) F)
      (i' : Matrix (Fin r) (Fin n) F) (t' : Matrix (Fin m) (Fin r) F),
      i' * i = 1 ∧ t * t' = 1 ∧ i * t = M := by
  let R := LinearMap.range M.mulVecLin
  have hR : Module.finrank F R = r := hM
  let b : Module.Basis (Fin r) F R := Module.finBasisOfFinrankEq F R hR
  let e : R ≃ₗ[F] (Fin r → F) := b.equivFun
  let f1 : (Fin r → F) →ₗ[F] (Fin n → F) := R.subtype ∘ₗ e.symm.toLinearMap
  let f2 : (Fin m → F) →ₗ[F] (Fin r → F) := e.toLinearMap ∘ₗ M.mulVecLin.rangeRestrict
  have h1 : LinearMap.ker f1 = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y h
    exact e.symm.injective (Subtype.ext h)
  have h2 : LinearMap.range f2 = ⊤ := by
    rw [LinearMap.range_eq_top]
    exact e.surjective.comp M.mulVecLin.surjective_rangeRestrict
  obtain ⟨g1, hg1⟩ := f1.exists_leftInverse_of_injective h1
  obtain ⟨g2, hg2⟩ := f2.exists_rightInverse_of_surjective h2
  refine ⟨LinearMap.toMatrix' f1, LinearMap.toMatrix' f2, LinearMap.toMatrix' g1,
    LinearMap.toMatrix' g2, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hg1, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, hg2, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp]
    have : f1 ∘ₗ f2 = Matrix.toLin' M := by
      ext x
      simp [f1, f2]
    rw [this, LinearMap.toMatrix'_toLin']

theorem rank_le_of_mul {n m r : ℕ} (i : Matrix (Fin n) (Fin r) F) (t : Matrix (Fin r) (Fin m) F) :
    (i * t).rank ≤ r :=
  (rank_mul_le_left i t).trans (rank_le_width i)

theorem unit_of_rank {r : ℕ} {g : Matrix (Fin r) (Fin r) F} (h : g.rank = r) : IsUnit g := by
  obtain ⟨i, t, i', t', h1, h2, h3⟩ := fac g h
  have hi : IsUnit i := IsUnit.of_mul_eq_one_right i' h1
  have ht : IsUnit t := IsUnit.of_mul_eq_one t' h2
  rw [← h3]; exact hi.mul ht

theorem rank_of_unit {r : ℕ} {g : Matrix (Fin r) (Fin r) F} (h : IsUnit g) : g.rank = r := by
  rw [rank_of_isUnit g h, Fintype.card_fin]

theorem rank_lt_of_nonunit {r : ℕ} {g : Matrix (Fin r) (Fin r) F} (h : ¬ IsUnit g) :
    g.rank < r :=
  lt_of_le_of_ne (rank_le_width g) fun h' => h (unit_of_rank h')

theorem nonunit_of_rank_lt {r : ℕ} {g : Matrix (Fin r) (Fin r) F} (h : g.rank < r) :
    ¬ IsUnit g := fun h' => by rw [rank_of_unit h'] at h; exact lt_irrefl _ h

theorem rank_eq_of_right {r n : ℕ} {D : Matrix (Fin r) (Fin n) F} {D' : Matrix (Fin n) (Fin r) F}
    (h : D * D' = 1) : D.rank = r := by
  apply le_antisymm (rank_le_height D)
  calc r = (1 : Matrix (Fin r) (Fin r) F).rank := by rw [rank_one, Fintype.card_fin]
    _ = (D * D').rank := by rw [h]
    _ ≤ _ := rank_mul_le_left _ _

theorem right_of_rank {r n : ℕ} {D : Matrix (Fin r) (Fin n) F} (h : D.rank = r) :
    ∃ D' : Matrix (Fin n) (Fin r) F, D * D' = 1 := by
  obtain ⟨i, t, i', t', h1, h2, h3⟩ := fac D h
  have h4 : i * i' = 1 := mul_eq_one_comm.1 h1
  refine ⟨t' * i', ?_⟩
  rw [← h3, Matrix.mul_assoc, ← Matrix.mul_assoc t, h2, Matrix.one_mul, h4]

/-- A matrix with too small rank is fixed by left multiplication by a singular matrix. -/
theorem absorb {r m : ℕ} {E : Matrix (Fin r) (Fin m) F} (h : E.rank < r) :
    ∃ p : Matrix (Fin r) (Fin r) F, ¬ IsUnit p ∧ p * E = E := by
  generalize hr : E.rank = d at h
  obtain ⟨i, t, i', t', h1, h2, h3⟩ := fac E hr
  refine ⟨i * i', nonunit_of_rank_lt ((rank_le_of_mul i i').trans_lt h), ?_⟩
  rw [← h3, Matrix.mul_assoc, ← Matrix.mul_assoc i', h1, Matrix.one_mul]

theorem exists_entry {n r : ℕ} {X : Matrix (Fin n) (Fin r) F} (h : X ≠ 0) :
    ∃ (l : Matrix (Fin 1) (Fin n) F) (v : Matrix (Fin r) (Fin 1) F), l * X * v = 1 := by
  have : ∃ a b, X a b ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (by ext a b; exact hc a b)
  obtain ⟨a, b, hab⟩ := this
  refine ⟨Matrix.single 0 a 1, Matrix.single b 0 (X a b)⁻¹, ?_⟩
  ext x y
  fin_cases x; fin_cases y
  simp [hab]

variable [Fintype F] {K : Type*} [Field K]

/-- The weights used in the whole proof. -/
def Good {r : ℕ} (a : Matrix (Fin r) (Fin r) F → K) : Prop :=
  a 1 = 1 ∧ (∀ g, IsUnit g → g ≠ 1 → a g = 0) ∧
    ∀ p : Matrix (Fin r) (Fin r) F, ¬ IsUnit p →
      ∀ T : Matrix (Fin r) (Fin r) F → K, ∑ k, a k * T (k * p) = 0

theorem Good.kill {r m : ℕ} {a : Matrix (Fin r) (Fin r) F → K} (ha : Good a)
    {E : Matrix (Fin r) (Fin m) F} (h : E.rank < r) (T : Matrix (Fin r) (Fin m) F → K) :
    ∑ k, a k * T (k * E) = 0 := by
  obtain ⟨p, hp, hpE⟩ := absorb h
  have := ha.2.2 p hp (fun X => T (X * E))
  simpa only [Matrix.mul_assoc, hpE] using this

theorem Good.unit {r : ℕ} {a : Matrix (Fin r) (Fin r) F → K} (ha : Good a)
    {g : Matrix (Fin r) (Fin r) F} (hg : IsUnit g) : a g = if g = 1 then 1 else 0 := by
  split_ifs with h
  · rw [h, ha.1]
  · exact ha.2.1 g hg h

theorem key1 {n r : ℕ} {a : Matrix (Fin r) (Fin r) F → K} (ha : Good a)
    (i j : Matrix (Fin n) (Fin r) F) (h : Matrix (Fin r) (Fin r) F)
    (l : Matrix (Fin 1) (Fin n) F) (v : Matrix (Fin r) (Fin 1) F)
    (hl : l * i = 0) (hv : l * j * v = 1) :
    ∑ s : Matrix (Fin r) (Fin n) F, (if s * i = h then a (s * j) else 0) = 0 := by
  set w : Matrix (Fin n) (Fin n) F := 1 - j * v * l with hw
  set p : Matrix (Fin r) (Fin r) F := 1 - v * (l * j) with hp
  have hpv : p * v = 0 := by
    rw [hp, Matrix.sub_mul, Matrix.mul_assoc, hv]; simp
  have hpu : ¬ IsUnit p := by
    intro hu
    obtain ⟨p', hp'⟩ := hu.exists_left_inv
    have : v = 0 := by
      rw [← Matrix.one_mul v, ← hp', Matrix.mul_assoc, hpv, Matrix.mul_zero]
    rw [this, Matrix.mul_zero] at hv
    exact zero_ne_one hv
  have hlw : l * w = 0 := by
    rw [hw, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hv]; simp
  have hwi : w * i = i := by
    rw [hw, Matrix.sub_mul, Matrix.mul_assoc (j * v), hl]; simp
  have hww : w * w = w := by
    have : w * w = (1 - j * v * l) * w := by rw [← hw]
    rw [this, Matrix.sub_mul, Matrix.mul_assoc (j * v), hlw]
    simp
  have hjp : j * p = w * j := by
    rw [hw, hp, Matrix.mul_sub, Matrix.sub_mul]; simp [Matrix.mul_assoc]
  rw [← Finset.sum_fiberwise Finset.univ (fun s : Matrix (Fin r) (Fin n) F => s * w)]
  apply Finset.sum_eq_zero
  intro s' _
  by_cases hs : s' * w = s' ∧ s' * i = h
  · obtain ⟨hs1, hs2⟩ := hs
    have h0 := ha.2.2 p hpu (fun X => if X = s' * j then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at h0
    rw [← Finset.sum_filter] at h0
    rw [← Finset.sum_filter, Finset.filter_filter, ← h0]
    refine Finset.sum_bij' (fun s _ => s * j) (fun k _ => s' + k * v * l) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      rw [Matrix.mul_assoc, hjp, ← Matrix.mul_assoc, hs.1]
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      constructor
      · rw [Matrix.add_mul, Matrix.mul_assoc _ l, hlw, hs1]; simp
      · rw [Matrix.add_mul, Matrix.mul_assoc _ l, hl, hs2]; simp
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rw [← hs.1, hw]; simp [Matrix.mul_sub, Matrix.mul_assoc]
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [Matrix.add_mul, ← hk, hp, Matrix.mul_sub]; simp [Matrix.mul_assoc]
    · intro s hs; rfl
  · apply Finset.sum_eq_zero
    intro s hs'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs'
    rw [if_neg]
    intro h1
    apply hs
    rw [← hs', Matrix.mul_assoc, hww, Matrix.mul_assoc, hwi]
    exact ⟨rfl, h1⟩

theorem card_fiber {n r : ℕ} (i : Matrix (Fin n) (Fin r) F) (i' : Matrix (Fin r) (Fin n) F)
    (hi : i' * i = 1) (h : Matrix (Fin r) (Fin r) F) :
    (Finset.univ.filter (fun s : Matrix (Fin r) (Fin n) F => s * i = h)).card =
      Fintype.card F ^ (r * n - r * r) := by
  have hc : ∀ h : Matrix (Fin r) (Fin r) F,
      (Finset.univ.filter (fun s : Matrix (Fin r) (Fin n) F => s * i = h)).card =
      (Finset.univ.filter (fun s : Matrix (Fin r) (Fin n) F => s * i = 0)).card := by
    intro h
    refine Finset.card_bij' (fun s _ => s - h * i') (fun s _ => s + h * i') ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      rw [Matrix.sub_mul, hs, Matrix.mul_assoc, hi, Matrix.mul_one, sub_self]
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      rw [Matrix.add_mul, hs, Matrix.mul_assoc, hi, Matrix.mul_one, zero_add]
    · intro s _; simp
    · intro s _; simp
  have h1 := Finset.card_eq_sum_card_fiberwise
    (f := fun s : Matrix (Fin r) (Fin n) F => s * i) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  have hm : ∀ m k : ℕ, Fintype.card (Matrix (Fin m) (Fin k) F) = Fintype.card F ^ (m * k) := by
    intro m k
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (Fin m → Fin k → F) = _
    rw [Nat.card_eq_fintype_card, mul_comm]
    simp [pow_mul]
  rw [Finset.sum_congr rfl (fun h _ => hc h), Finset.sum_const, Finset.card_univ,
    Finset.card_univ, smul_eq_mul, hm, hm] at h1
  rw [hc]
  have hrn : r ≤ n := by
    have := rank_eq_of_right hi
    rw [← this]; exact rank_le_width i'
  have hq : 0 < Fintype.card F ^ (r * r) := pow_pos Fintype.card_pos _
  apply Nat.eq_of_mul_eq_mul_left hq
  rw [← h1, ← pow_add, Nat.add_sub_cancel' (Nat.mul_le_mul_left r hrn)]

theorem key2 {n r : ℕ} {a : Matrix (Fin r) (Fin r) F → K} (ha : Good a)
    (i j : Matrix (Fin n) (Fin r) F) (i' j' : Matrix (Fin r) (Fin n) F)
    (hi : i' * i = 1) (hj : j' * j = 1)
    (h : Matrix (Fin r) (Fin r) F) (hh : IsUnit h) :
    ∑ s : Matrix (Fin r) (Fin n) F, (if s * i = h then a (s * j) else 0) =
      if j * h = i then ((Fintype.card F : K)) ^ (r * n - r * r) else 0 := by
  by_cases hX : (1 - i * i') * j = 0
  · have hjm : j = i * (i' * j) := by
      rw [Matrix.sub_mul, sub_eq_zero, Matrix.one_mul, Matrix.mul_assoc] at hX
      exact hX
    set m := i' * j with hm
    have hmu : IsUnit m := by
      refine IsUnit.of_mul_eq_one_right (j' * i) ?_
      rw [Matrix.mul_assoc, ← hjm, hj]
    have e1 : ∀ s : Matrix (Fin r) (Fin n) F, (if s * i = h then a (s * j) else 0) =
        if s * i = h then a (h * m) else 0 := by
      intro s
      split_ifs with hs
      · rw [hjm, ← Matrix.mul_assoc, hs]
      · rfl
    rw [Finset.sum_congr rfl (fun s _ => e1 s), ← Finset.sum_filter, Finset.sum_const,
      card_fiber i i' hi h, ha.unit (hh.mul hmu)]
    have e2 : h * m = 1 ↔ j * h = i := by
      rw [hjm]
      constructor
      · intro h1
        rw [Matrix.mul_assoc, mul_eq_one_comm.1 h1, Matrix.mul_one]
      · intro h1
        have : i' * (i * m * h) = i' * i := by rw [h1]
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc, hi, Matrix.one_mul] at this
        exact mul_eq_one_comm.1 this
    simp only [e2]
    split_ifs <;> simp
  · obtain ⟨l, v, hlv⟩ := exists_entry hX
    have hl : l * (1 - i * i') * i = 0 := by
      rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_assoc i, hi]; simp
    rw [key1 ha i j h (l * (1 - i * i')) v hl (by rw [Matrix.mul_assoc l]; exact hlv), if_neg]
    intro h1
    obtain ⟨h', hh'⟩ := hh.exists_right_inv
    have : j = i * h' := by rw [← h1, Matrix.mul_assoc, hh', Matrix.mul_one]
    apply hX
    rw [this, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_assoc i, hi]; simp

theorem cyc (K : Type*) [Field K] {n r N : ℕ} (X : Matrix (Fin n) (Fin r) F) (Y : Matrix (Fin r) (Fin n) F) :
    (∑ C : Matrix (Fin n) (Fin N) F, if X * Y * C = C then (1 : K) else 0) =
      ∑ D : Matrix (Fin r) (Fin N) F, if Y * X * D = D then (1 : K) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun C _ => Y * C) (fun D _ => X * D) ?_ ?_ ?_ ?_ ?_
  · intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc X, hC]
  · intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y, hC]
  · intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
    rw [← Matrix.mul_assoc, hC]
  · intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
    rw [← Matrix.mul_assoc, hC]
  · intro _ _; rfl

/-- The number of `r` by `n` matrices of rank `r`. -/
noncomputable def surj (F : Type) [Field F] [Fintype F] (r n : ℕ) : ℕ :=
  (Finset.univ.filter (fun D : Matrix (Fin r) (Fin n) F => D.rank = r)).card

theorem phi {n r : ℕ} {a : Matrix (Fin r) (Fin r) F → K} (ha : Good a)
    (G : Matrix (Fin r) (Fin r) F) :
    (∑ k, a k * ∑ D : Matrix (Fin r) (Fin n) F, if k * G * D = D then (1 : K) else 0) =
      if G = 1 then (surj F r n : K) else 0 := by
  have h1 : ∀ D : Matrix (Fin r) (Fin n) F,
      (∑ k, a k * (if k * G * D = D then (1 : K) else 0)) =
        if G = 1 then (if D.rank = r then 1 else 0) else 0 := by
    intro D
    by_cases hr : (G * D).rank < r
    · have := ha.kill hr (fun E => if E = D then (1 : K) else 0)
      simp only [Matrix.mul_assoc]
      rw [this]
      split_ifs with h2 h3
      · rw [h2, Matrix.one_mul] at hr; omega
      · rfl
      · rfl
    · have hGD : (G * D).rank = r := le_antisymm (rank_le_height _) (not_lt.1 hr)
      have hG : IsUnit G := unit_of_rank
        (le_antisymm (rank_le_width _) (by
          calc r = (G * D).rank := hGD.symm
            _ ≤ _ := rank_mul_le_left _ _))
      have hD : D.rank = r := le_antisymm (rank_le_height _) (by
          calc r = (G * D).rank := hGD.symm
            _ ≤ _ := rank_mul_le_right _ _)
      obtain ⟨D', hD'⟩ := right_of_rank hD
      obtain ⟨G', hG'⟩ := hG.exists_left_inv
      have e : ∀ k, k * G * D = D ↔ k = G' := by
        intro k
        constructor
        · intro h
          have h2 : k * G * D * D' = D * D' := by rw [h]
          rw [Matrix.mul_assoc _ D, hD', Matrix.mul_one] at h2
          calc k = k * (G * G') := by rw [mul_eq_one_comm.1 hG', Matrix.mul_one]
            _ = G' := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
        · intro h
          rw [h, hG', Matrix.one_mul]
      simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [ha.unit (IsUnit.of_mul_eq_one G hG'), if_pos hD]
      have : G' = 1 ↔ G = 1 := by
        constructor
        · intro h; rw [h, Matrix.one_mul] at hG'; exact hG'
        · intro h; rw [h, Matrix.mul_one] at hG'; exact hG'
      simp only [this]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun D _ => h1 D)]
  split_ifs
  · rw [Finset.sum_boole]; rfl
  · simp

/-- Number of invertible matrices. -/
noncomputable def units (F : Type) [Field F] [Fintype F] (r : ℕ) : ℕ :=
  (Finset.univ.filter (fun D : Matrix (Fin r) (Fin r) F => IsUnit D)).card

/-- The averaging operator on test functions. -/
noncomputable def av {n r : ℕ} (a : Matrix (Fin r) (Fin r) F → K)
    (T : Matrix (Fin n) (Fin n) F → K) : K :=
  ∑ j : Matrix (Fin n) (Fin r) F, if (∃ j' : Matrix (Fin r) (Fin n) F, j' * j = 1) then
    ∑ s : Matrix (Fin r) (Fin n) F, ∑ k, a k * (a (s * j) * T (j * k * s)) else 0

theorem av_low {n r : ℕ} {a : Matrix (Fin r) (Fin r) F → K} (ha : Good a)
    (T : Matrix (Fin n) (Fin n) F → K) (g : Matrix (Fin n) (Fin n) F) (hg : g.rank < r) :
    av a (fun X => T (X * g)) = 0 := by
  unfold av
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hj
  · refine Finset.sum_eq_zero fun s _ => ?_
    have h1 : (s * g).rank < r := (rank_mul_le_right s g).trans_lt hg
    have := ha.kill h1 (fun E => a (s * j) * T (j * E))
    simpa only [Matrix.mul_assoc] using this
  · rfl

theorem av_rank {n r : ℕ} {a : Matrix (Fin r) (Fin r) F → K} (ha : Good a)
    (T : Matrix (Fin n) (Fin n) F → K) (g : Matrix (Fin n) (Fin n) F)
    (i : Matrix (Fin n) (Fin r) F) (t : Matrix (Fin r) (Fin n) F)
    (i' : Matrix (Fin r) (Fin n) F) (hi : i' * i = 1) (hg : i * t = g) :
    av a (fun X => T (X * g)) = ∑ m : Matrix (Fin r) (Fin r) F, if IsUnit m then
      (Fintype.card F : K) ^ (r * n - r * r) * ∑ k, a k * T (i * (m⁻¹ * k * m) * t) else 0 := by
  have h1 : ∀ j : Matrix (Fin n) (Fin r) F, (∃ j' : Matrix (Fin r) (Fin n) F, j' * j = 1) →
      (∑ s : Matrix (Fin r) (Fin n) F, ∑ k, a k * (a (s * j) * T (j * k * s * g))) =
      ∑ m : Matrix (Fin r) (Fin r) F, if IsUnit m then
        (if j * m = i then (Fintype.card F : K) ^ (r * n - r * r) else 0) *
          ∑ k, a k * T (j * k * m * t) else 0 := by
    rintro j ⟨j', hj⟩
    rw [← Finset.sum_fiberwise Finset.univ (fun s : Matrix (Fin r) (Fin n) F => s * i)]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h2 : ∀ s ∈ Finset.univ.filter (fun s : Matrix (Fin r) (Fin n) F => s * i = m),
        (∑ k, a k * (a (s * j) * T (j * k * s * g))) =
          a (s * j) * ∑ k, a k * T (j * k * m * t) := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hg, ← hs]
      simp only [Matrix.mul_assoc]
      ring
    rw [Finset.sum_congr rfl h2, ← Finset.sum_mul]
    split_ifs with hm h3
    · rw [Finset.sum_filter, key2 ha i j i' j' hi hj m hm, if_pos h3]
    · rw [Finset.sum_filter, key2 ha i j i' j' hi hj m hm, if_neg h3]
    · have := ha.2.2 m hm (fun E => T (j * E * t))
      simp only [← Matrix.mul_assoc] at this
      rw [this, mul_zero]
  have h2 : av a (fun X => T (X * g)) = ∑ j : Matrix (Fin n) (Fin r) F,
      ∑ m : Matrix (Fin r) (Fin r) F, if IsUnit m then
        (if j * m = i then (Fintype.card F : K) ^ (r * n - r * r) else 0) *
          ∑ k, a k * T (j * k * m * t) else 0 := by
    unfold av
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · exact h1 j hj
    · symm
      refine Finset.sum_eq_zero fun m _ => ?_
      split_ifs with hm h3
      · exact absurd ⟨m * i', by rw [Matrix.mul_assoc]; exact mul_eq_one_comm.1 (by
          rw [Matrix.mul_assoc, h3, hi])⟩ hj
      · simp
      · rfl
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with hm
  · have hd : IsUnit m.det := (Matrix.isUnit_iff_isUnit_det m).1 hm
    rw [Finset.sum_eq_single (i * m⁻¹)]
    · rw [if_pos (by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul m hd, Matrix.mul_one])]
      simp only [Matrix.mul_assoc]
    · intro j _ hj
      rw [if_neg, zero_mul]
      intro h
      apply hj
      rw [← h, Matrix.mul_assoc, Matrix.mul_nonsing_inv m hd, Matrix.mul_one]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp

theorem av_sum {n r : ℕ} (a : Matrix (Fin r) (Fin r) F → K)
    (T : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F → K)
    (U : Matrix (Fin n) (Fin n) F → K) :
    ∑ h, av a (T h) * U h = av a (fun X => ∑ h, T h X * U h) := by
  unfold av
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : ∃ j' : Matrix (Fin r) (Fin n) F, j' * j = 1
  · simp only [if_pos hj, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun h _ => ?_
    ring
  · simp only [if_neg hj, zero_mul, Finset.sum_const_zero]

theorem pow_ne (F : Type) [Fintype F] {r n : ℕ} (hr : r ≤ n) (h : n ≤ 1 ∨ (Fintype.card F : K) ≠ 0) :
    (Fintype.card F : K) ^ (r * n - r * r) ≠ 0 := by
  rcases h with h | h
  · have : r * n - r * r = 0 := by
      have h1 : r = 0 ∨ r = n := by omega
      rcases h1 with h1 | h1 <;> simp [h1]
    rw [this, pow_zero]; exact one_ne_zero
  · exact pow_ne_zero _ h

/-- One step of the induction: from killing rank `< r` to killing rank `≤ r`. -/
theorem step {n r : ℕ} (hr : r < n) {a : Matrix (Fin r) (Fin r) F → K} (ha : Good a)
    (hq : (Fintype.card F : K) ^ (r * n - r * r) ≠ 0) (hu : (units F r : K) ≠ 0)
    (x : Matrix (Fin n) (Fin n) F → K) (hx1 : x 1 = 1)
    (hx2 : ∀ g, IsUnit g → g ≠ 1 → x g = 0)
    (hx3 : ∀ g : Matrix (Fin n) (Fin n) F, g.rank < r →
      ∀ T : Matrix (Fin n) (Fin n) F → K, ∑ k, x k * T (k * g) = 0) :
    ∃ x' : Matrix (Fin n) (Fin n) F → K, x' 1 = 1 ∧ (∀ g, IsUnit g → g ≠ 1 → x' g = 0) ∧
      ∀ g : Matrix (Fin n) (Fin n) F, g.rank < r + 1 →
        ∀ T : Matrix (Fin n) (Fin n) F → K, ∑ k, x' k * T (k * g) = 0 := by
  set c : K := (units F r : K) * (Fintype.card F : K) ^ (r * n - r * r) with hc
  have hc0 : c ≠ 0 := mul_ne_zero hu hq
  let d : Matrix (Fin n) (Fin n) F → K := fun h =>
    ∑ y, x y * av a (fun X => if y * X = h then (1 : K) else 0)
  have hd : ∀ h, IsUnit h → d h = 0 := by
    intro h hh
    refine Finset.sum_eq_zero fun y _ => ?_
    have : av a (fun X => if y * X = h then (1 : K) else 0) = 0 := by
      unfold av
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs
      · refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun k _ => ?_
        have hne : y * (j * k * s) ≠ h := by
          intro he
          have h1 := rank_of_unit hh
          rw [← he] at h1
          have h2 := (rank_mul_le_right y (j * k * s)).trans (rank_le_of_mul (j * k) s)
          omega
        simp [hne]
      · rfl
    rw [this, mul_zero]
  refine ⟨fun h => x h - c⁻¹ * d h, ?_, ?_, ?_⟩
  · simp only [hd 1 isUnit_one, hx1, mul_zero, sub_zero]
  · intro g hg h1
    simp only [hd g hg, hx2 g hg h1, mul_zero, sub_zero]
  · intro g hg T
    have e1 : ∑ h, d h * T (h * g) = ∑ y, x y * av a (fun X => T (y * (X * g))) := by
      simp only [d, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [mul_assoc]
      rw [← Finset.mul_sum, av_sum]
      congr 2
      ext X
      simp [Matrix.mul_assoc]
    have e2 : ∑ h, (x h - c⁻¹ * d h) * T (h * g) =
        ∑ h, x h * T (h * g) - c⁻¹ * ∑ h, d h * T (h * g) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      ring
    rw [e2, e1]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hg with hlt | heq
    · rw [hx3 g hlt T]
      have : ∀ y, av a (fun X => T (y * (X * g))) = 0 := fun y =>
        av_low ha (fun Z => T (y * Z)) g hlt
      simp [this]
    · obtain ⟨i, t, i', t', hi, ht, hit⟩ := fac g heq
      have e3 : ∑ y, x y * av a (fun X => T (y * (X * g))) =
          ∑ m : Matrix (Fin r) (Fin r) F, if IsUnit m then
            (Fintype.card F : K) ^ (r * n - r * r) * ∑ h, x h * T (h * g) else 0 := by
        have : ∀ y, av a (fun X => T (y * (X * g))) = _ := fun y =>
          av_rank ha (fun Z => T (y * Z)) g i t i' hi hit
        simp only [this, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs with hm
        · have hd : IsUnit m.det := (Matrix.isUnit_iff_isUnit_det m).1 hm
          have e4 : ∀ k : Matrix (Fin r) (Fin r) F,
              a k * ∑ y, x y * T (y * (i * (m⁻¹ * k * m) * t)) =
                if k = 1 then ∑ h, x h * T (h * g) else 0 := by
            intro k
            by_cases hk : IsUnit k
            · rw [ha.unit hk]
              split_ifs with h1
              · rw [h1, Matrix.mul_one, Matrix.nonsing_inv_mul m hd, Matrix.mul_one, hit, one_mul]
              · rw [zero_mul]
            · rw [if_neg (fun h => hk (by rw [h]; exact isUnit_one)), hx3, mul_zero]
              calc (i * (m⁻¹ * k * m) * t).rank ≤ (i * (m⁻¹ * k * m)).rank := rank_mul_le_left _ _
                _ ≤ (m⁻¹ * k * m).rank := rank_mul_le_right _ _
                _ ≤ (m⁻¹ * k).rank := rank_mul_le_left _ _
                _ ≤ k.rank := rank_mul_le_right _ _
                _ < r := rank_lt_of_nonunit hk
          have e5 : ∑ k, a k * ∑ y, x y * T (y * (i * (m⁻¹ * k * m) * t)) =
              ∑ h, x h * T (h * g) := by
            rw [Finset.sum_congr rfl (fun k _ => e4 k)]; simp
          rw [← Finset.mul_sum, ← e5]
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => ?_
          ring
        · simp
      rw [e3, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc (Nat.cast _)]
      change _ - c⁻¹ * (c * _) = 0
      rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul, sub_self]

theorem exists_good (n : ℕ) (hq : n ≤ 1 ∨ (Fintype.card F : K) ≠ 0)
    (hu : ∀ r < n, (units F r : K) ≠ 0) :
    ∃ a : Matrix (Fin n) (Fin n) F → K, Good a := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have main : ∀ r ≤ n, ∃ x : Matrix (Fin n) (Fin n) F → K, x 1 = 1 ∧
        (∀ g, IsUnit g → g ≠ 1 → x g = 0) ∧
        ∀ g : Matrix (Fin n) (Fin n) F, g.rank < r →
          ∀ T : Matrix (Fin n) (Fin n) F → K, ∑ k, x k * T (k * g) = 0 := by
      intro r
      induction r with
      | zero =>
        intro _
        exact ⟨fun g => if g = 1 then 1 else 0, if_pos rfl, fun g _ h => if_neg h,
          fun g hg => absurd hg (Nat.not_lt_zero _)⟩
      | succ r ihr =>
        intro hr
        obtain ⟨x, h1, h2, h3⟩ := ihr (by omega)
        obtain ⟨a, ha⟩ := ih r (by omega) (hq.imp (fun h => by omega) id)
          (fun s hs => hu s (by omega))
        exact step (by omega) ha (pow_ne F (by omega) hq) (hu r (by omega)) x h1 h2 h3
    obtain ⟨x, h1, h2, h3⟩ := main n le_rfl
    exact ⟨x, h1, h2, fun p hp T => h3 p (rank_lt_of_nonunit hp) T⟩

/-- The entries of the matrix, as numbers of solutions, in the field `K`. -/
noncomputable def LK (K : Type*) [Field K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) : K :=
  ∑ C : Matrix (Fin n) (Fin n) F, if A * B * C = C then (1 : K) else 0

theorem weight {n r : ℕ} {a : Matrix (Fin r) (Fin r) F → K} (ha : Good a)
    (i0 : Matrix (Fin n) (Fin r) F) (s0 : Matrix (Fin r) (Fin n) F)
    (i0' : Matrix (Fin r) (Fin n) F) (s0' : Matrix (Fin n) (Fin r) F)
    (hi0 : i0' * i0 = 1) (hs0 : s0 * s0' = 1)
    (B : Matrix (Fin n) (Fin n) F) (hB : B.rank ≤ r) :
    (∑ s : Matrix (Fin r) (Fin n) F, a (s * i0) * ∑ i : Matrix (Fin n) (Fin r) F,
      if s * B * i = 1 then a (s0 * i)ᵀ else 0) =
      if B = i0 * s0 then
        (Fintype.card F : K) ^ (r * n - r * r) * (Fintype.card F : K) ^ (r * n - r * r)
      else 0 := by
  set c : K := (Fintype.card F : K) ^ (r * n - r * r) with hc
  rcases lt_or_eq_of_le hB with hlt | heq
  · rw [if_neg]
    · refine Finset.sum_eq_zero fun s _ => ?_
      rw [Finset.sum_eq_zero, mul_zero]
      intro i _
      rw [if_neg]
      intro h
      have h1 : (s * B * i).rank = r := by rw [h, rank_one, Fintype.card_fin]
      have h2 := (rank_mul_le_left (s * B) i).trans (rank_mul_le_right s B)
      omega
    · intro h
      have h1 : i0' * B * s0' = 1 := by
        rw [h, ← Matrix.mul_assoc, hi0, Matrix.one_mul, hs0]
      have h3 : (i0' * B * s0').rank = r := by rw [h1, rank_one, Fintype.card_fin]
      have h2 := (rank_mul_le_left (i0' * B) s0').trans (rank_mul_le_right i0' B)
      omega
  · obtain ⟨i1, s1, i1', s1', hi1, hs1, hB1⟩ := fac B heq
    have e1 : ∀ s : Matrix (Fin r) (Fin n) F,
        (∑ i : Matrix (Fin n) (Fin r) F, if s * B * i = 1 then a (s0 * i)ᵀ else 0) =
          if s * i1 * s1 = s0 then c else 0 := by
      intro s
      by_cases hm : IsUnit (s * i1)
      · obtain ⟨m', hm'⟩ := hm.exists_left_inv
        have hm2 : s * i1 * m' = 1 := mul_eq_one_comm.1 hm'
        have hu : IsUnit m'ᵀ := (Matrix.isUnit_transpose m').2 (IsUnit.of_mul_eq_one _ hm')
        have := key2 ha s1ᵀ s0ᵀ s1'ᵀ s0'ᵀ
          (by rw [← Matrix.transpose_mul, hs1, Matrix.transpose_one])
          (by rw [← Matrix.transpose_mul, hs0, Matrix.transpose_one]) m'ᵀ hu
        have h1 : s0ᵀ * m'ᵀ = s1ᵀ ↔ s * i1 * s1 = s0 := by
          rw [← Matrix.transpose_mul, Matrix.transpose_inj]
          constructor
          · intro h; rw [← h, ← Matrix.mul_assoc, hm2, Matrix.one_mul]
          · intro h; rw [← h, ← Matrix.mul_assoc, hm', Matrix.one_mul]
        simp only [h1] at this
        rw [← this]
        refine Fintype.sum_equiv (Matrix.transposeAddEquiv (Fin n) (Fin r) F).toEquiv _ _ ?_
        intro i
        change _ = if iᵀ * s1ᵀ = m'ᵀ then a (iᵀ * s0ᵀ) else 0
        simp only [← Matrix.transpose_mul, Matrix.transpose_inj]
        have h2 : s * B * i = 1 ↔ s1 * i = m' := by
          rw [← hB1, ← Matrix.mul_assoc, Matrix.mul_assoc _ s1]
          constructor
          · intro h
            rw [← Matrix.one_mul (s1 * i), ← hm', Matrix.mul_assoc, h, Matrix.mul_one]
          · intro h; rw [h, hm2]
        simp only [h2]
      · rw [if_neg]
        · refine Finset.sum_eq_zero fun i _ => ?_
          rw [if_neg]
          intro h
          apply hm
          refine IsUnit.of_mul_eq_one (s1 * i) ?_
          rw [← h, ← hB1]; simp only [Matrix.mul_assoc]
        · intro h
          apply hm
          refine IsUnit.of_mul_eq_one (s1 * s0') ?_
          rw [← Matrix.mul_assoc, h, hs0]
    simp only [e1]
    by_cases hm : ∃ m0 : Matrix (Fin r) (Fin r) F, m0 * s1 = s0
    · obtain ⟨m0, hm0⟩ := hm
      have hu : IsUnit m0 := IsUnit.of_mul_eq_one (s1 * s0') (by
        rw [← Matrix.mul_assoc, hm0, hs0])
      have h1 : ∀ s : Matrix (Fin r) (Fin n) F, s * i1 * s1 = s0 ↔ s * i1 = m0 := by
        intro s
        constructor
        · intro h
          rw [← Matrix.mul_one (s * i1), ← hs1, ← Matrix.mul_assoc, h, ← hm0, Matrix.mul_assoc,
            hs1, Matrix.mul_one]
        · intro h; rw [h, hm0]
      have h2 := key2 ha i1 i0 i1' i0' hi1 hi0 m0 hu
      have h3 : B = i0 * s0 ↔ i0 * m0 = i1 := by
        rw [← hB1, ← hm0, ← Matrix.mul_assoc]
        constructor
        · intro h
          rw [← Matrix.mul_one i1, ← hs1, ← Matrix.mul_assoc, h, Matrix.mul_assoc, hs1,
            Matrix.mul_one]
        · intro h; rw [h]
      simp only [h1, h3]
      have h4 : ∀ s : Matrix (Fin r) (Fin n) F, a (s * i0) * (if s * i1 = m0 then c else 0) =
          (if s * i1 = m0 then a (s * i0) else 0) * c := by
        intro s; split_ifs <;> simp
      rw [Finset.sum_congr rfl (fun s _ => h4 s), ← Finset.sum_mul, h2]
      split_ifs <;> simp [hc]
    · rw [if_neg]
      · refine Finset.sum_eq_zero fun s _ => ?_
        rw [if_neg (fun h => hm ⟨_, h⟩), mul_zero]
      · intro h
        apply hm
        refine ⟨i0' * i1, ?_⟩
        rw [Matrix.mul_assoc, hB1, h, ← Matrix.mul_assoc, hi0, Matrix.one_mul]

/-- Invertibility: the matrix has trivial kernel. -/
theorem nonsing (n : ℕ) (hq : n ≤ 1 ∨ (Fintype.card F : K) ≠ 0)
    (hu : ∀ r ≤ n, (units F r : K) ≠ 0) (hs : ∀ r ≤ n, (surj F r n : K) ≠ 0)
    (f : Matrix (Fin n) (Fin n) F → K) (hf : ∀ A, ∑ B, LK K A B * f B = 0) : f = 0 := by
  by_contra hne
  have h1 : (Finset.univ.filter (fun B => f B ≠ 0)).Nonempty := by
    by_contra h
    apply hne
    funext B
    by_contra hB
    exact h ⟨B, by simpa using hB⟩
  obtain ⟨B0, hB0, hmax⟩ := Finset.exists_max_image _ (fun B => B.rank) h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB0 hmax
  generalize hr : B0.rank = r at hmax
  have hrn : r ≤ n := by rw [← hr]; exact rank_le_width B0
  obtain ⟨a, ha⟩ := exists_good (F := F) (K := K) r (hq.imp (fun h => by omega) id)
    (fun s hs => hu s (by omega))
  obtain ⟨i0, s0, i0', s0', hi0, hs0, hB⟩ := fac B0 hr
  set c : K := (Fintype.card F : K) ^ (r * n - r * r) with hc
  have hc0 : c ≠ 0 := pow_ne F hrn hq
  have e1 : ∀ (B : Matrix (Fin n) (Fin n) F), B.rank ≤ r →
      (∑ s : Matrix (Fin r) (Fin n) F, ∑ i : Matrix (Fin n) (Fin r) F,
        ∑ k, a (s * i0) * (a (s0 * i)ᵀ * (a k * LK K (i * k * s) B))) =
        if B = B0 then (surj F r n : K) * (c * c) else 0 := by
    intro B hBr
    have e2 : ∀ (s : Matrix (Fin r) (Fin n) F) (i : Matrix (Fin n) (Fin r) F),
        ∑ k, a k * LK K (i * k * s) B = if s * B * i = 1 then (surj F r n : K) else 0 := by
      intro s i
      rw [← phi ha]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := cyc K (N := n) i (k * s * B)
      unfold LK
      simp only [Matrix.mul_assoc] at this ⊢
      rw [this]
    simp only [← Finset.mul_sum, e2]
    have := weight ha i0 s0 i0' s0' hi0 hs0 B hBr
    rw [hB] at this
    have e3 : ∀ s : Matrix (Fin r) (Fin n) F,
        (∑ i : Matrix (Fin n) (Fin r) F, a (s0 * i)ᵀ *
          (if s * B * i = 1 then (surj F r n : K) else 0)) =
        (surj F r n : K) * ∑ i : Matrix (Fin n) (Fin r) F,
          if s * B * i = 1 then a (s0 * i)ᵀ else 0 := by
      intro s
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    have e4 : ∀ x y : K, x * ((surj F r n : K) * y) = (surj F r n : K) * (x * y) := by
      intros; ring
    simp only [e3, e4]
    rw [← Finset.mul_sum, this]
    split_ifs <;> simp [hc]
  have e5 : ∑ B, (∑ s : Matrix (Fin r) (Fin n) F, ∑ i : Matrix (Fin n) (Fin r) F,
        ∑ k, a (s * i0) * (a (s0 * i)ᵀ * (a k * LK K (i * k * s) B))) * f B = 0 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have : ∀ B, a (s * i0) * (a (s0 * i)ᵀ * (a k * LK K (i * k * s) B)) * f B =
        a (s * i0) * (a (s0 * i)ᵀ * a k) * (LK K (i * k * s) B * f B) := by intro B; ring
    rw [Finset.sum_congr rfl (fun B _ => this B), ← Finset.mul_sum, hf, mul_zero]
  have e6 : ∀ B, (∑ s : Matrix (Fin r) (Fin n) F, ∑ i : Matrix (Fin n) (Fin r) F,
        ∑ k, a (s * i0) * (a (s0 * i)ᵀ * (a k * LK K (i * k * s) B))) * f B =
        if B = B0 then (surj F r n : K) * (c * c) * f B0 else 0 := by
    intro B
    by_cases hB : f B = 0
    · rw [hB, mul_zero, if_neg]
      intro h; rw [h] at hB; exact hB0 hB
    · rw [e1 B (hmax B hB)]
      split_ifs with h
      · rw [h]
      · simp
  rw [Finset.sum_congr rfl (fun B _ => e6 B)] at e5
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at e5
  exact mul_ne_zero (mul_ne_zero (hs r hrn) (mul_ne_zero hc0 hc0)) hB0 e5

/-- A kernel vector from the smallest `r` with `|GL_r|` zero in `K`. -/
theorem sing_a {n r : ℕ} {a : Matrix (Fin r) (Fin r) F → K} (ha : Good a) (hrn : r ≤ n)
    (hs : (surj F r n : K) = 0) :
    ∃ f : Matrix (Fin n) (Fin n) F → K, f ≠ 0 ∧ ∀ A, ∑ B, LK K A B * f B = 0 := by
  let i0 : Matrix (Fin n) (Fin r) F := Matrix.of fun x y => if x.1 = y.1 then 1 else 0
  have hi0 : i0ᵀ * i0 = 1 := by
    ext x y
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hrn x)]
    · simp [i0, Matrix.one_apply, Fin.ext_iff]
    · intro z _ hz
      have : z.1 ≠ x.1 := fun h => hz (Fin.ext h)
      simp [i0, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  let f : Matrix (Fin n) (Fin n) F → K := fun B =>
    ∑ g : Matrix (Fin r) (Fin r) F, ∑ k, if IsUnit g ∧ i0 * (k * g) * i0ᵀ = B then a k else 0
  refine ⟨f, ?_, ?_⟩
  · intro h
    have h1 : f (i0 * i0ᵀ) = 1 := by
      have e : ∀ k g : Matrix (Fin r) (Fin r) F,
          i0 * (k * g) * i0ᵀ = i0 * i0ᵀ ↔ k * g = 1 := by
        intro k g
        constructor
        · intro h
          have : i0ᵀ * (i0 * (k * g) * i0ᵀ) * i0 = i0ᵀ * (i0 * i0ᵀ) * i0 := by rw [h]
          simp only [← Matrix.mul_assoc, hi0, Matrix.one_mul] at this
          simpa only [Matrix.mul_assoc, hi0, Matrix.mul_one] using this
        · intro h; rw [h, Matrix.mul_one]
      change (∑ g : Matrix (Fin r) (Fin r) F, ∑ k,
        if IsUnit g ∧ i0 * (k * g) * i0ᵀ = i0 * i0ᵀ then a k else 0) = 1
      simp only [e]
      rw [Finset.sum_eq_single 1]
      · rw [Finset.sum_eq_single 1]
        · simp [ha.1]
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro g _ hg
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs with h
        · refine ha.2.1 k (IsUnit.of_mul_eq_one g h.2) ?_
          intro hk; rw [hk, Matrix.one_mul] at h; exact hg h.2
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h] at h1
    exact zero_ne_one h1
  · intro A
    have e1 : ∑ B, LK K A B * f B = ∑ g : Matrix (Fin r) (Fin r) F, if IsUnit g then
        ∑ k, a k * LK K A (i0 * (k * g) * i0ᵀ) else 0 := by
      simp only [f, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_comm]
      split_ifs with hg
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [hg, true_and, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        ring
      · simp [hg]
    rw [e1]
    refine Finset.sum_eq_zero fun g _ => ?_
    split_ifs with hg
    · have := phi (n := n) ha (g * i0ᵀ * A * i0)
      rw [hs, ite_self] at this
      rw [← this]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := cyc K (N := n) (A * i0) (k * g * i0ᵀ)
      unfold LK
      simp only [Matrix.mul_assoc] at this ⊢
      rw [this]
    · rfl

/-- When `q = 0` and `|GL_n| = 0` in `K`, the all-ones vector is in the kernel. -/
theorem sing_b {n : ℕ} (hq : (Fintype.card F : K) = 0) (hu : (units F n : K) = 0)
    (A : Matrix (Fin n) (Fin n) F) : ∑ B, LK K A B = 0 := by
  unfold LK
  rw [Finset.sum_comm]
  have e : ∀ C : Matrix (Fin n) (Fin n) F,
      (∑ B : Matrix (Fin n) (Fin n) F, if A * B * C = C then (1 : K) else 0) =
        if IsUnit C then (if IsUnit A then 1 else 0) else 0 := by
    intro C
    by_cases h : IsUnit A ∧ IsUnit C
    · rw [if_pos h.2, if_pos h.1]
      obtain ⟨A', hA'⟩ := h.1.exists_left_inv
      obtain ⟨C', hC'⟩ := h.2.exists_right_inv
      have : ∀ B, A * B * C = C ↔ B = A' := by
        intro B
        constructor
        · intro hB
          have h1 : A * B = 1 := by
            rw [← Matrix.mul_one (A * B), ← hC', ← Matrix.mul_assoc, hB]
          rw [← Matrix.one_mul B, ← hA', Matrix.mul_assoc, h1, Matrix.mul_one]
        · intro hB; rw [hB, mul_eq_one_comm.1 hA', Matrix.one_mul]
      simp [this]
    · have h0 : ∃ B0 : Matrix (Fin n) (Fin n) F, B0 ≠ 0 ∧ A * B0 * C = 0 := by
        by_cases hA : IsUnit A
        · have hC : ¬ IsUnit C := fun hC => h ⟨hA, hC⟩
          have hC' : C.det = 0 := by
            by_contra h'
            exact hC ((Matrix.isUnit_iff_isUnit_det C).2 (isUnit_iff_ne_zero.2 h'))
          obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hC'
          refine ⟨Matrix.of fun _ => v, ?_, ?_⟩
          · intro h'
            apply hv
            obtain ⟨y, hy⟩ : ∃ y, v y ≠ 0 := Function.ne_iff.1 hv
            exact absurd (congrFun (congrFun h' y) y) hy
          · rw [Matrix.mul_assoc]
            have : (Matrix.of fun _ => v : Matrix (Fin n) (Fin n) F) * C = 0 := by
              ext x y; exact congrFun hv0 y
            rw [this, Matrix.mul_zero]
        · have hA' : A.det = 0 := by
            by_contra h'
            exact hA ((Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 h'))
          obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hA'
          refine ⟨Matrix.of fun x _ => v x, ?_, ?_⟩
          · intro h'
            apply hv
            obtain ⟨y, hy⟩ : ∃ y, v y ≠ 0 := Function.ne_iff.1 hv
            exact absurd (congrFun (congrFun h' y) y) hy
          · have : A * (Matrix.of fun x _ => v x : Matrix (Fin n) (Fin n) F) = 0 := by
              ext x y; exact congrFun hv0 x
            rw [this, Matrix.zero_mul]
      have hr : (if IsUnit C then (if IsUnit A then (1 : K) else 0) else 0) = 0 := by
        split_ifs with h1 h2
        · exact absurd ⟨h2, h1⟩ h
        · rfl
        · rfl
      rw [hr]
      obtain ⟨B0, hB0, hB1⟩ := h0
      obtain ⟨l, v, hlv⟩ := exists_entry hB0
      -- split along `B ↦ B - (l B v) B0`
      rw [← Finset.sum_fiberwise Finset.univ
        (fun B : Matrix (Fin n) (Fin n) F => B - ((l * B * v) 0 0) • B0)]
      refine Finset.sum_eq_zero fun B' _ => ?_
      have h2 : ∀ x : F, (l * (x • B0) * v) 0 0 = x := by
        intro x
        rw [Matrix.mul_smul, Matrix.smul_mul, hlv]; simp
      by_cases h3 : (l * B' * v) 0 0 = 0
      · have h4 : ∀ B, B - ((l * B * v) 0 0) • B0 = B' ↔ ∃ x : F, B = B' + x • B0 := by
          intro B
          constructor
          · intro h; exact ⟨(l * B * v) 0 0, by rw [← h, sub_add_cancel]⟩
          · rintro ⟨x, rfl⟩
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, h3, h2]; simp
        have h5 : ∀ x : F, A * (B' + x • B0) * C = A * B' * C := by
          intro x
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hB1]; simp
        have h6 : (Finset.univ.filter (fun B : Matrix (Fin n) (Fin n) F =>
            B - ((l * B * v) 0 0) • B0 = B')) =
            Finset.univ.image (fun x : F => B' + x • B0) := by
          ext B
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, h4, Finset.mem_image]
          exact ⟨fun ⟨x, hx⟩ => ⟨x, hx.symm⟩, fun ⟨x, hx⟩ => ⟨x, hx.symm⟩⟩
        rw [h6, Finset.sum_image]
        · simp only [h5, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hq, zero_mul]
        · intro x _ y _ hxy
          have h7 : x • B0 = y • B0 := add_left_cancel hxy
          rw [← h2 x, h7, h2]
      · rw [Finset.filter_eq_empty_iff.2, Finset.sum_empty]
        intro B _ hB
        apply h3
        rw [← hB, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, h2, sub_self]
  rw [Finset.sum_congr rfl (fun C _ => e C), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (units F n : K) * _ = 0
  rw [hu, zero_mul]


/-! Counting invertible matrices and matrices of full rank. -/

theorem surj_eq {r n : ℕ} (h : r ≤ n) :
    surj F r n = ∏ i : Fin r, (Fintype.card F ^ n - Fintype.card F ^ (i : ℕ)) := by
  have h1 := card_linearIndependent (K := F) (V := Fin n → F) (k := r) (by simpa using h)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  rw [← h1, surj, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) ?_)
  intro D
  change D.rank = r ↔ LinearIndependent F D.row
  constructor
  · intro hD
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← D.rank_eq_finrank_span_row, hD,
      Fintype.card_fin]
  · intro hD
    rw [hD.rank_matrix, Fintype.card_fin]

theorem units_eq (n : ℕ) : units F n = surj F n n := by
  unfold units surj
  congr 1
  ext D
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨rank_of_unit, unit_of_rank⟩

theorem gl_eq (n : ℕ) : Nat.card (GL (Fin n) F) = surj F n n := by
  rw [Matrix.card_GL_field, surj_eq le_rfl]

theorem surj_zero {r n : ℕ} (h : r ≤ n) :
    (surj F r n : K) = 0 ↔ ∃ i < r, (Fintype.card F : K) ^ n = (Fintype.card F : K) ^ i := by
  rw [surj_eq h, Nat.cast_prod, Finset.prod_eq_zero_iff]
  have e : ∀ i : Fin r, ((Fintype.card F ^ n - Fintype.card F ^ (i : ℕ) : ℕ) : K) = 0 ↔
      (Fintype.card F : K) ^ n = (Fintype.card F : K) ^ (i : ℕ) := by
    intro i
    rw [Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos (by omega)), sub_eq_zero]
    simp
  simp only [e, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩

theorem field_case (K : Type*) [Field K] (F : Type) [Field F] [Fintype F] (n : ℕ) :
    (∃ f : Matrix (Fin n) (Fin n) F → K, f ≠ 0 ∧ ∀ A, ∑ B, LK K A B * f B = 0) ↔
      ((Nat.card (GL (Fin n) F) : ℕ) : K) = 0 := by
  rw [gl_eq]
  set q : K := (Fintype.card F : K) with hq
  constructor
  · rintro ⟨f, hf, hf0⟩
    by_contra hne
    rw [surj_zero le_rfl] at hne
    push Not at hne
    have h1 : n ≤ 1 ∨ q ≠ 0 := by
      by_contra h
      push Not at h
      refine hne 1 (by omega) ?_
      rw [← hq, h.2, zero_pow (by omega), zero_pow (by omega)]
    refine hf (nonsing n h1 ?_ ?_ f hf0)
    · intro r hr h
      rw [units_eq, surj_zero le_rfl] at h
      obtain ⟨i, hi, h⟩ := h
      refine hne (n - r + i) (by omega) ?_
      calc (Fintype.card F : K) ^ n = q ^ (n - r) * q ^ r := by
            rw [← pow_add, Nat.sub_add_cancel hr]
        _ = q ^ (n - r) * q ^ i := by rw [h]
        _ = _ := by rw [← pow_add]
    · intro r hr h
      rw [surj_zero hr] at h
      obtain ⟨i, hi, h⟩ := h
      exact hne i (by omega) h
  · intro h0
    by_cases hq0 : q = 0
    · refine ⟨fun _ => 1, ?_, ?_⟩
      · intro h; exact one_ne_zero (congrFun h 0)
      · intro A
        simp only [mul_one]
        exact sing_b hq0 (by rw [units_eq]; exact h0) A
    · have key : ∀ m i : ℕ, i < m → q ^ m = q ^ i → q ^ (m - i) = 1 := by
        intro m i hi h
        have h2 : q ^ i * q ^ (m - i) = q ^ i * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hi.le, h, mul_one]
        exact mul_left_cancel₀ (pow_ne_zero _ hq0) h2
      rw [surj_zero le_rfl] at h0
      obtain ⟨i, hi, h⟩ := h0
      have hex : ∃ j, 0 < j ∧ q ^ j = 1 := ⟨n - i, by omega, key n i hi h⟩
      have hr := Nat.find_spec hex
      have hmin : ∀ j, j < Nat.find hex → ¬ (0 < j ∧ q ^ j = 1) := fun j hj => Nat.find_min hex hj
      have hrn : Nat.find hex ≤ n :=
        (Nat.find_min' hex ⟨by omega, key n i hi h⟩).trans (Nat.sub_le n i)
      generalize Nat.find hex = r at hr hmin hrn
      obtain ⟨a, ha⟩ := exists_good (F := F) (K := K) r (Or.inr hq0) (by
        intro s hs h
        rw [units_eq, surj_zero le_rfl] at h
        obtain ⟨i, hi, h⟩ := h
        exact hmin (s - i) (by omega) ⟨by omega, key s i hi h⟩)
      refine sing_a ha hrn ((surj_zero hrn).2 ⟨n % r, Nat.mod_lt _ hr.1, ?_⟩)
      conv_lhs => rw [← Nat.div_add_mod n r, pow_add, pow_mul]
      change (q ^ r) ^ _ * _ = _
      rw [hr.2, one_pow, one_mul]

/-! The matrix of the statement. -/

open OMA.S_mo_360516_c2 (L LOver)

theorem L_count (F : Type) [Field F] [Fintype F] (n : ℕ) (A B : Matrix (Fin n) (Fin n) F) :
    L F n A B = Nat.card {C : Matrix (Fin n) (Fin n) F // A * B * C = C} := by
  let E := Module.End.eigenspace (Matrix.toLin' (A * B)) (1 : F)
  have hE : ∀ v : Fin n → F, v ∈ E ↔ (A * B) *ᵥ v = v := by
    intro v
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, one_smul]
  let e : {C : Matrix (Fin n) (Fin n) F // A * B * C = C} ≃ (Fin n → E) :=
    { toFun := fun C y => ⟨fun x => C.1 x y, (hE _).2 (by
        funext x; exact congrFun (congrFun C.2 x) y)⟩
      invFun := fun v => ⟨Matrix.of fun x y => (v y).1 x, by
        ext x y; exact congrFun ((hE _).1 (v y).2) x⟩
      left_inv := fun C => rfl
      right_inv := fun v => rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin,
    Module.natCard_eq_pow_finrank (K := F) (V := E), Nat.card_eq_fintype_card, ← pow_mul,
    mul_comm]
  rfl

theorem L_eq_LK (K : Type) [Field K] (F : Type) [Field F] [Fintype F] (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) F) : LOver K F n A B = LK K A B := by
  change ((L F n A B : ℕ) : K) = _
  rw [L_count, LK, Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem unit_field (K : Type) [Field K] (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    (LOver K F n).det = 0 ↔ ((Nat.card (GL (Fin n) F) : ℕ) : K) = 0 := by
  rw [← field_case K F n, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun f => and_congr Iff.rfl ?_
  rw [funext_iff]
  refine forall_congr' fun A => ?_
  change (∑ B, LOver K F n A B * f B = 0) ↔ _
  simp only [L_eq_LK]

theorem unit_of_fields {R : Type} [CommRing R] {a b : ℤ}
    (h : ∀ (K : Type) [Field K], (a : K) = 0 → (b : K) = 0) (hb : IsUnit (b : R)) :
    IsUnit (a : R) := by
  by_contra hn
  obtain ⟨M, hM, haM⟩ := exists_max_ideal_of_mem_nonunits hn
  let _ : Field (R ⧸ M) := Ideal.Quotient.field M
  have h1 : ((a : ℤ) : R ⧸ M) = 0 := by
    have := Ideal.Quotient.eq_zero_iff_mem.2 haM
    rwa [map_intCast] at this
  have h2 := h (R ⧸ M) h1
  have h3 := hb.map (Ideal.Quotient.mk M)
  rw [map_intCast, h2] at h3
  exact not_isUnit_zero h3

theorem det_cast (R : Type) [CommRing R] (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    (LOver R F n).det = (((LOver ℤ F n).det : ℤ) : R) := by
  change _ = Int.castRingHom R _
  rw [RingHom.map_det]
  congr 1
  ext A B
  simp [LOver]

theorem unit_ring (R : Type) [CommRing R] (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    IsUnit (LOver R F n) ↔ IsUnit ((Nat.card (GL (Fin n) F) : ℕ) : R) := by
  have h : ∀ (K : Type) [Field K], (((LOver ℤ F n).det : ℤ) : K) = 0 ↔
      (((Nat.card (GL (Fin n) F) : ℕ) : ℤ) : K) = 0 := by
    intro K _
    rw [← det_cast, unit_field, Int.cast_natCast]
  rw [Matrix.isUnit_iff_isUnit_det, det_cast, ← Int.cast_natCast (R := R)]
  exact ⟨unit_of_fields fun K _ => (h K).2, unit_of_fields fun K _ => (h K).1⟩

theorem unit_K (K : Type) [Field K] (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    IsUnit (LOver K F n) ↔
      ¬ ∃ i < n, (Fintype.card F : K) ^ n = (Fintype.card F : K) ^ i := by
  rw [unit_ring, isUnit_iff_ne_zero, gl_eq, Ne, surj_zero le_rfl]

theorem unit_large (K : Type) [Field K] (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ)
    (h : ringChar K = 0 ∨ Fintype.card F ^ n ≤ ringChar K) : IsUnit (LOver K F n) := by
  rw [unit_K]
  rintro ⟨i, hi, h1⟩
  have hlt : Fintype.card F ^ i < Fintype.card F ^ n :=
    Nat.pow_lt_pow_right Fintype.one_lt_card hi
  have h2 : ((Fintype.card F ^ n - Fintype.card F ^ i : ℕ) : K) = 0 := by
    rw [Nat.cast_sub hlt.le, Nat.cast_pow, Nat.cast_pow, h1, sub_self]
  have h3 := (ringChar.spec K _).1 h2
  have hpos : 0 < Fintype.card F ^ i := pow_pos Fintype.card_pos _
  rcases h with h | h
  · rw [h, zero_dvd_iff] at h3; omega
  · have := Nat.le_of_dvd (by omega) h3
    omega

theorem small_unit (R : Type) [CommRing R] (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ)
    (h : n = 0 ∨ (n = 1 ∧ Fintype.card F = 2)) : IsUnit (LOver R F n) := by
  rw [unit_ring, Matrix.card_GL_field]
  rcases h with rfl | ⟨rfl, h⟩
  · simp
  · simp [h]

theorem only_small (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ)
    (h : ∀ (K : Type) [Field K], ringChar K ≠ ringChar F → IsUnit (LOver K F n)) :
    n = 0 ∨ (n = 1 ∧ Fintype.card F = 2) := by
  by_contra hn
  push Not at hn
  obtain ⟨hn0, hn1⟩ := hn
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hpq : ringChar F ∣ Fintype.card F := (ringChar.spec F _).1 (Nat.cast_card_eq_zero F)
  -- a prime different from the characteristic, and a vanishing factor of the order
  have main : ∀ l j : ℕ, l.Prime → 0 < j → j ≤ n → l ∣ Fintype.card F ^ j - 1 → False := by
    intro l j hl hj hjn hd
    have : Fact l.Prime := ⟨hl⟩
    have hj1 : 1 ≤ Fintype.card F ^ j := Nat.one_le_pow _ _ Fintype.card_pos
    have h1 : (Fintype.card F : ZMod l) ^ j = 1 := by
      have := (ZMod.natCast_eq_zero_iff _ l).2 hd
      rwa [Nat.cast_sub hj1, sub_eq_zero, Nat.cast_pow, Nat.cast_one] at this
    have hc : ringChar (ZMod l) ≠ ringChar F := by
      rw [ZMod.ringChar_zmod_n]
      intro he
      have h2 : l ∣ Fintype.card F ^ j := (he ▸ hpq).trans (dvd_pow_self _ hj.ne')
      have h3 : l ∣ 1 := by
        have := Nat.dvd_sub h2 hd
        rwa [Nat.sub_sub_self hj1] at this
      exact hl.one_lt.ne' (Nat.dvd_one.1 h3)
    refine (unit_K (ZMod l) F n).1 (h (ZMod l) hc) ⟨n - j, by omega, ?_⟩
    calc (Fintype.card F : ZMod l) ^ n
        = (Fintype.card F : ZMod l) ^ (n - j) * (Fintype.card F : ZMod l) ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hjn]
      _ = _ := by rw [h1, mul_one]
  by_cases hq2 : Fintype.card F = 2
  · have hn2 : 2 ≤ n := by
      have : n ≠ 1 := fun h => hn1 h hq2
      omega
    exact main 3 2 Nat.prime_three (by omega) hn2 (by rw [hq2]; decide)
  · exact main _ 1 (Nat.minFac_prime (n := Fintype.card F - 1) (by omega)) one_pos (by omega)
      (by rw [pow_one]; exact Nat.minFac_dvd _)

theorem away_iff (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    IsUnit (LOver (Localization.Away ((ringChar F : ℕ) : ℤ)) F n) ↔
      n = 0 ∨ (n = 1 ∧ Fintype.card F = 2) := by
  refine ⟨fun h => only_small F n ?_, small_unit _ F n⟩
  intro K _ hK
  rw [unit_ring] at h ⊢
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have hu : IsUnit (Int.castRingHom K ((ringChar F : ℕ) : ℤ)) := by
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [map_natCast, ringChar.spec] at h0
    rcases (Nat.dvd_prime hp).1 h0 with h1 | h1
    · exact CharP.ringChar_ne_one h1
    · exact hK h1
  have := h.map (IsLocalization.Away.lift (S := Localization.Away ((ringChar F : ℕ) : ℤ))
    ((ringChar F : ℕ) : ℤ) hu)
  rwa [map_natCast] at this

end MO360516

theorem OMA.solution : type_of% @OMA.S_mo_360516_c2.main := by
  intro F _ _ _ n
  exact ⟨MO360516.L_count F n, MO360516.unit_large ℚ F n (Or.inl (ringChar.eq_zero)),
    fun R _ => MO360516.unit_ring R F n, fun K _ h => MO360516.unit_large K F n h,
    ⟨MO360516.only_small F n, fun h K _ _ => MO360516.small_unit K F n h⟩,
    MO360516.away_iff F n⟩

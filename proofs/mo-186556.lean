import OMAStatements.S_mo_186556
import Mathlib
-- Credit: @pankajarm

namespace OMA.X283w1P186556

open OMA.S_mo_186556

section
variable {K A G : Type} [Field K] [CommRing A] [Algebra K A] [CommRing G] [Algebra K G]
variable {m : Ideal A} {q : K} {av : A →ₐ[K] K} {bv : G →ₐ[K] K}

theorem cancel_smul (I : Ideal A) {c : K} (hc : c ≠ 0) {x : A} (h : c • x ∈ I) : x ∈ I := by
  rw [Algebra.smul_def] at h
  have := I.mul_mem_left (algebraMap K A c⁻¹) h
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at this

theorem parts_parts (D : Dilation m q) (x : A) (i : ℕ) :
    D.parts (D.parts x i) = Finsupp.single i (D.parts x i) :=
  D.purePart i _ (D.eigen x i)

theorem hom_mul (D : Dilation m q) {x y : A} {i j : ℕ} (hx : D.d x = q ^ i • x)
    (hy : D.d y = q ^ j • y) : D.d (x * y) = q ^ (i + j) • (x * y) := by
  rw [map_mul, hx, hy, smul_mul_smul_comm, pow_add]

theorem parts_mul (D : Dilation m q) (x y : A) :
    D.parts (x * y) = ∑ a ∈ (D.parts x).support, ∑ b ∈ (D.parts y).support,
      Finsupp.single (a + b) (D.parts x a * D.parts y b) := by
  have e : x * y = (∑ a ∈ (D.parts x).support, D.parts x a) *
      (∑ b ∈ (D.parts y).support, D.parts y b) := by rw [D.expand, D.expand]
  rw [e, Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact D.purePart _ _ (hom_mul D (D.eigen x a) (D.eigen y b))

theorem parts_mul_apply (D : Dilation m q) (x y : A) (j : ℕ) :
    D.parts (x * y) j = ∑ a ∈ (D.parts x).support, ∑ b ∈ (D.parts y).support,
      (if a + b = j then D.parts x a * D.parts y b else 0) := by
  rw [parts_mul, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finsupp.single_apply]

theorem mem_m_of_pos (D : Dilation m q) {x : A} {i : ℕ} (hx : D.d x = q ^ i • x)
    (hi : i ≠ 0) : x ∈ m := by
  have h := D.fixed x
  rw [hx] at h
  have hne : q ^ i - 1 ≠ 0 := by
    intro h'
    apply hi
    exact D.distinct (show q ^ i = q ^ 0 by rw [pow_zero]; exact sub_eq_zero.mp h')
  apply cancel_smul m hne
  rwa [sub_smul, one_smul]

theorem mem_sq_of_hom (D : Dilation m q) {x : A} {i : ℕ} (hx : D.d x = q ^ i • x)
    (hi : i ≠ 1) (hxm : x ∈ m) : x ∈ m ^ 2 := by
  have h := D.tangent x hxm
  rw [hx, ← sub_smul] at h
  have hne : q ^ i - q ≠ 0 := by
    intro h'
    apply hi
    exact D.distinct (show q ^ i = q ^ 1 by rw [pow_one]; exact sub_eq_zero.mp h')
  exact cancel_smul _ hne h

theorem hom_zero (D : Dilation m q) (x : A) : D.d (D.parts x 0) = D.parts x 0 := by
  rw [D.eigen, pow_zero, one_smul]

theorem parts_zero_mem (av : A →ₐ[K] K) (hav : ∀ x, x ∈ m ↔ av x = 0)
    (D : Dilation m q) {x : A} (hx : x ∈ m) : D.parts x 0 ∈ m := by
  rw [hav] at hx ⊢
  rw [← D.expand x, map_sum] at hx
  rw [Finset.sum_eq_single 0] at hx
  · exact hx
  · intro b _ hb
    exact (hav _).mp (mem_m_of_pos D (D.eigen x b) hb)
  · intro h0
    rw [Finsupp.notMem_support_iff.mp h0, map_zero]

theorem deg_zero_pow (av : A →ₐ[K] K) (hav : ∀ x, x ∈ m ↔ av x = 0)
    (D : Dilation m q) (n : ℕ) : ∀ x, x ∈ m → D.d x = x → x ∈ m ^ (n + 1) := by
  induction n with
  | zero => intro x hx _; rwa [zero_add, pow_one]
  | succ n ih =>
    intro x hx hdx
    have hdx' : D.d x = q ^ 0 • x := by rw [pow_zero, one_smul]; exact hdx
    have hsq := mem_sq_of_hom D hdx' (by norm_num) hx
    have hpx : D.parts x 0 = x := by
      rw [D.purePart 0 x hdx', Finsupp.single_eq_same]
    rw [← hpx]
    rw [pow_two] at hsq
    refine Submodule.mul_induction_on (C := fun w => D.parts w 0 ∈ m ^ (n + 1 + 1)) hsq ?_ ?_
    · intro u hu v hv
      rw [parts_mul_apply]
      refine Ideal.sum_mem _ fun a _ => Ideal.sum_mem _ fun b _ => ?_
      split_ifs with hab
      · have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        subst ha0 hb0
        have h1 := ih _ (parts_zero_mem av hav D hu) (hom_zero D u)
        have h2 := parts_zero_mem av hav D hv
        rw [pow_succ]
        exact Ideal.mul_mem_mul h1 h2
      · exact Ideal.zero_mem _
    · intro w1 w2 h1 h2
      rw [map_add, Finsupp.add_apply]
      exact Ideal.add_mem _ h1 h2

theorem parts_zero_eq (av : A →ₐ[K] K) (hav : ∀ x, x ∈ m ↔ av x = 0)
    (hsep : ∀ x, (∀ n : ℕ, x ∈ m ^ n) → x = 0)
    (D : Dilation m q) {x : A} (hx : x ∈ m) : D.parts x 0 = 0 := by
  apply hsep
  intro n
  cases n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; trivial
  | succ n => exact deg_zero_pow av hav D n _ (parts_zero_mem av hav D hx) (hom_zero D x)

theorem pow_low (av : A →ₐ[K] K) (hav : ∀ x, x ∈ m ↔ av x = 0)
    (hsep : ∀ x, (∀ n : ℕ, x ∈ m ^ n) → x = 0)
    (D : Dilation m q) (n : ℕ) : ∀ x, x ∈ m ^ n → ∀ j < n, D.parts x j = 0 := by
  induction n with
  | zero => intro x _ j hj; omega
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on (C := fun w => ∀ j < n + 1, D.parts w j = 0) hx ?_ ?_
    · intro u hu v hv j hj
      rw [parts_mul_apply]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      split_ifs with hab
      · by_cases hb : b = 0
        · subst hb
          rw [parts_zero_eq av hav hsep D hv, mul_zero]
        · rw [ih u hu a (by omega), zero_mul]
      · rfl
    · intro w1 w2 h1 h2 j hj
      rw [map_add, Finsupp.add_apply, h1 j hj, h2 j hj, add_zero]

theorem hom_pow (av : A →ₐ[K] K) (hav : ∀ x, x ∈ m ↔ av x = 0)
    (hsep : ∀ x, (∀ n : ℕ, x ∈ m ^ n) → x = 0)
    (D : Dilation m q) (i : ℕ) : ∀ x, D.d x = q ^ i • x → x ∈ m ^ i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro x hx
    rcases Nat.lt_or_ge i 2 with hi | hi
    · interval_cases i
      · rw [pow_zero, Ideal.one_eq_top]; trivial
      · rw [pow_one]; exact mem_m_of_pos D hx (by norm_num)
    have hxm := mem_m_of_pos D hx (by omega)
    have hsq := mem_sq_of_hom D hx (by omega) hxm
    have hpx : D.parts x i = x := by
      rw [D.purePart i x hx, Finsupp.single_eq_same]
    rw [← hpx]
    rw [pow_two] at hsq
    refine Submodule.mul_induction_on (C := fun w => D.parts w i ∈ m ^ i) hsq ?_ ?_
    · intro u hu v hv
      rw [parts_mul_apply]
      refine Ideal.sum_mem _ fun a _ => Ideal.sum_mem _ fun b _ => ?_
      split_ifs with hab
      · by_cases ha : a = 0
        · subst ha
          rw [parts_zero_eq av hav hsep D hu, zero_mul]
          exact Ideal.zero_mem _
        by_cases hb : b = 0
        · subst hb
          rw [parts_zero_eq av hav hsep D hv, mul_zero]
          exact Ideal.zero_mem _
        have h1 := ih a (by omega) _ (D.eigen u a)
        have h2 := ih b (by omega) _ (D.eigen v b)
        rw [← hab, pow_add]
        exact Ideal.mul_mem_mul h1 h2
      · exact Ideal.zero_mem _
    · intro w1 w2 h1 h2
      rw [map_add, Finsupp.add_apply]
      exact Ideal.add_mem _ h1 h2

noncomputable def emap (C : ConeRing m av bv) (D : Dilation m q) : A →ₗ[K] G :=
  (Finsupp.lsum K C.s).comp D.parts

theorem emap_apply (C : ConeRing m av bv) (D : Dilation m q) (x : A) :
    emap C D x = ∑ i ∈ (D.parts x).support, C.s i (D.parts x i) := by
  simp [emap, Finsupp.sum]

theorem emap_hom (C : ConeRing m av bv) (D : Dilation m q) {x : A} {i : ℕ}
    (hx : D.d x = q ^ i • x) : emap C D x = C.s i x := by
  simp only [emap, LinearMap.coe_comp, Function.comp_apply, D.purePart i x hx,
    Finsupp.lsum_single]

theorem emap_mul (C : ConeRing m av bv) (D : Dilation m q)
    (hav : ∀ x, x ∈ m ↔ av x = 0) (hsep : ∀ x, (∀ n : ℕ, x ∈ m ^ n) → x = 0) (x y : A) :
    emap C D (x * y) = emap C D x * emap C D y := by
  have e : x * y = (∑ a ∈ (D.parts x).support, D.parts x a) *
      (∑ b ∈ (D.parts y).support, D.parts y b) := by rw [D.expand, D.expand]
  rw [e, Finset.sum_mul_sum, map_sum, emap_apply C D x, emap_apply C D y, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [emap_hom C D (hom_mul D (D.eigen x a) (D.eigen y b))]
  exact C.product a b _ _ (hom_pow av hav hsep D a _ (D.eigen x a))
    (hom_pow av hav hsep D b _ (D.eigen y b))

theorem emap_one (C : ConeRing m av bv) (D : Dilation m q) : emap C D 1 = 1 := by
  rw [emap_hom C D (i := 0) (by rw [map_one, pow_zero, one_smul]), C.unit]

theorem emap_inj (C : ConeRing m av bv) (D : Dilation m q)
    (hav : ∀ x, x ∈ m ↔ av x = 0) (hsep : ∀ x, (∀ n : ℕ, x ∈ m ^ n) → x = 0) (x : A)
    (hx : emap C D x = 0) : x = 0 := by
  rw [emap_apply] at hx
  have h := C.direct _ (fun i => D.parts x i) (fun i _ => hom_pow av hav hsep D i _ (D.eigen x i)) hx
  rw [← D.expand x]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h1 := (C.ker i _ (hom_pow av hav hsep D i _ (D.eigen x i))).mp (h i hi)
  have h2 := pow_low av hav hsep D (i + 1) _ h1 i (by omega)
  rwa [parts_parts, Finsupp.single_eq_same] at h2

theorem emap_surj (C : ConeRing m av bv) (D : Dilation m q)
    (hav : ∀ x, x ∈ m ↔ av x = 0) (hsep : ∀ x, (∀ n : ℕ, x ∈ m ^ n) → x = 0) (g : G) :
    ∃ x, emap C D x = g := by
  obtain ⟨t, v, hv, hsum⟩ := C.span g
  refine ⟨∑ i ∈ t, D.parts (v i) i, ?_⟩
  rw [map_sum, ← hsum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [emap_hom C D (D.eigen (v i) i)]
  conv_rhs => rw [← D.expand (v i)]
  rw [map_sum]
  symm
  apply Finset.sum_eq_single i
  · intro j _ hji
    rcases Nat.lt_or_gt_of_ne hji with hlt | hgt
    · rw [pow_low av hav hsep D i _ (hv i hi) j hlt, map_zero]
    · have hj := hom_pow av hav hsep D j _ (D.eigen (v i) j)
      have h1 : D.parts (v i) j ∈ m ^ (i + 1) := Ideal.pow_le_pow_right (by omega) hj
      have h2 : D.parts (v i) j ∈ m ^ i := Ideal.pow_le_pow_right (by omega) hj
      exact (C.ker i _ h2).mpr h1
  · intro hni
    rw [Finsupp.notMem_support_iff.mp hni, map_zero]

theorem emap_vertex (C : ConeRing m av bv) (D : Dilation m q)
    (hav : ∀ x, x ∈ m ↔ av x = 0) (hsep : ∀ x, (∀ n : ℕ, x ∈ m ^ n) → x = 0) (x : A) :
    bv (emap C D x) = av x := by
  rw [emap_apply, map_sum]
  conv_rhs => rw [← D.expand x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases i with _ | k
  · exact C.vertex _
  · rw [C.positive k _ (hom_pow av hav hsep D (k + 1) _ (D.eigen x (k + 1)))]
    exact ((hav _).mp (mem_m_of_pos D (D.eigen x (k + 1)) (by omega))).symm

theorem solve' (av : A →ₐ[K] K) (bv : G →ₐ[K] K)
    (hav : ∀ x, x ∈ m ↔ av x = 0) (hsep : ∀ x, (∀ n : ℕ, x ∈ m ^ n) → x = 0)
    (D : Dilation m q) (C : ConeRing m av bv) :
    ∃ e : A ≃ₐ[K] G, ∀ x, bv (e x) = av x := by
  let φ : A →ₐ[K] G := AlgHom.ofLinearMap (emap C D) (emap_one C D) (emap_mul C D hav hsep)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    exact emap_inj C D hav hsep
  have hsurj : Function.Surjective φ := emap_surj C D hav hsep
  exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩, fun x => emap_vertex C D hav hsep x⟩

end

theorem solve : ∀ {K A G : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing G] [Algebra K G] (a : A →ₐ[K] K) (b : G →ₐ[K] K)
    (m : Ideal A), (∀ x, x ∈ m ↔ a x = 0) →
    (∀ x, (∀ n : ℕ, x ∈ m^n) → x = 0) →
    ∀ q : K, Dilation m q → ConeRing m a b →
    ∃ e : A ≃ₐ[K] G, ∀ x, b (e x) = a x := by
  intro K A G _ _ _ _ _ a b m ha hsep q D C
  exact solve' a b ha hsep D C

end OMA.X283w1P186556

theorem OMA.solution : type_of% @OMA.S_mo_186556.main := OMA.X283w1P186556.solve

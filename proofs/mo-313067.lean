import OMAStatements.S_mo_313067
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace OMA.S_mo_313067_Proof

open OMA.S_mo_313067

/-! ### Part 1: Universal Betti-sum vs. cup-length bound -/

private lemma prod_take_mem {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A)
    (h1 : (1 : A) ∈ 𝒜 0)
    (hmul : ∀ i j : ℕ, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, a * b ∈ 𝒜 (i + j))
    {r : ℕ} (d : Fin r → ℕ) (a : Fin r → A) (ha : ∀ i, a i ∈ 𝒜 (d i)) :
    ∀ m (hm : m ≤ r),
      ((List.ofFn a).take m).prod ∈ 𝒜 (∑ i : Fin r with i.1 < m, d i) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp [h1]
  | succ m ih =>
    intro hm
    have htake : (List.ofFn a).take (m + 1) =
        (List.ofFn a).take m ++ [a ⟨m, hm⟩] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hm)]
      simp
    rw [htake, List.prod_append, List.prod_singleton]
    have hsum : (∑ i : Fin r with i.1 < m + 1, d i) =
        (∑ i : Fin r with i.1 < m, d i) + d ⟨m, hm⟩ := by
      have hfilt : (Finset.univ.filter fun i : Fin r => i.1 < m + 1) =
          insert ⟨m, hm⟩ (Finset.univ.filter fun i : Fin r => i.1 < m) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_insert]
      · ring
      · simp
    rw [hsum]
    exact hmul _ _ _ (ih (Nat.le_of_succ_le hm)) _ (ha ⟨m, hm⟩)

private lemma part1 (k : Type*) [Field k] (A : Type*) [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) (N : ℕ)
    (h1 : (1 : A) ∈ 𝒜 0)
    (hmul : ∀ i j : ℕ, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, a * b ∈ 𝒜 (i + j))
    (htop : ∀ d : ℕ, N < d → 𝒜 d = ⊥)
    (hfin : ∀ d : ℕ, d ≤ N → Module.Finite k (𝒜 d))
    (hne : (1 : A) ≠ 0) :
    cupLength k 𝒜 + 1 ≤ (bettiSum k 𝒜 N : ℕ∞) := by
  have hcl_le : cupLength k 𝒜 ≤ ((bettiSum k 𝒜 N - 1 : ℕ) : ℕ∞) := by
    apply sSup_le
    rintro n ⟨r, rfl, d, a, hdpos, ha, hprod⟩
    suffices hr : r + 1 ≤ bettiSum k 𝒜 N by
      exact_mod_cast (show r ≤ bettiSum k 𝒜 N - 1 by omega)
    let D : Fin (r + 1) → ℕ := fun m => ∑ i : Fin r with i.1 < m.1, d i
    have hD_strict : StrictMono D := by
      intro m₁ m₂ hlt
      have hsub : (Finset.univ.filter fun i : Fin r => i.1 < m₁.1) ⊆
          (Finset.univ.filter fun i : Fin r => i.1 < m₂.1) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        omega
      have hmem : (⟨m₁.1, by omega⟩ : Fin r) ∈
          (Finset.univ.filter fun i : Fin r => i.1 < m₂.1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hlt
      have hnotmem : (⟨m₁.1, by omega⟩ : Fin r) ∉
          (Finset.univ.filter fun i : Fin r => i.1 < m₁.1) := by
        simp
      exact Finset.sum_lt_sum_of_subset hsub hmem hnotmem (hdpos _) (fun _ _ _ => Nat.zero_le _)
    have hD_ne : ∀ m : Fin (r + 1), ((List.ofFn a).take m.1).prod ≠ 0 := by
      intro m h0
      apply hprod
      rw [← List.take_append_drop m.1 (List.ofFn a), List.prod_append, h0, zero_mul]
    have hD_le : ∀ m : Fin (r + 1), D m ≤ N := by
      intro m
      by_contra hgt
      push_neg at hgt
      have hmem := prod_take_mem 𝒜 h1 hmul d a ha m.1 (Nat.le_of_lt_succ m.2)
      rw [htop (D m) hgt, Submodule.mem_bot] at hmem
      exact hD_ne m hmem
    have hD_pos : ∀ m : Fin (r + 1), 1 ≤ Module.finrank k (𝒜 (D m)) := by
      intro m
      haveI : Module.Finite k (𝒜 (D m)) := hfin (D m) (hD_le m)
      have hmem := prod_take_mem 𝒜 h1 hmul d a ha m.1 (Nat.le_of_lt_succ m.2)
      haveI : Nontrivial (𝒜 (D m)) :=
        ⟨⟨⟨_, hmem⟩, 0, fun h => hD_ne m (congrArg Subtype.val h)⟩⟩
      exact Module.finrank_pos
    have hcard : r + 1 = (Finset.univ.image D).card := by
      rw [Finset.card_image_of_injective _ hD_strict.injective, Finset.card_univ, Fintype.card_fin]
    have hsub : Finset.univ.image D ⊆ Finset.range (N + 1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hD_le m))
    calc
      r + 1 = ∑ _ ∈ Finset.univ.image D, 1 := by
        rw [Finset.sum_const, smul_eq_mul, mul_one]
        exact hcard
      _ ≤ ∑ x ∈ Finset.univ.image D, Module.finrank k (𝒜 x) := by
        apply Finset.sum_le_sum
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
        exact hD_pos m
      _ ≤ ∑ x ∈ Finset.range (N + 1), Module.finrank k (𝒜 x) :=
        Finset.sum_le_sum_of_subset hsub
  have hbs_pos : 1 ≤ bettiSum k 𝒜 N := by
    haveI : Module.Finite k (𝒜 0) := hfin 0 (Nat.zero_le N)
    haveI : Nontrivial (𝒜 0) := ⟨⟨⟨1, h1⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
    have h0 : 1 ≤ Module.finrank k (𝒜 0) := Module.finrank_pos
    have hmem0 : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
    rw [bettiSum]
    exact le_trans h0 (Finset.single_le_sum (f := fun d => Module.finrank k (𝒜 d)) (fun _ _ => Nat.zero_le _) hmem0)
  calc
    cupLength k 𝒜 + 1 ≤ ((bettiSum k 𝒜 N - 1 : ℕ) : ℕ∞) + 1 := add_le_add hcl_le le_rfl
    _ = (bettiSum k 𝒜 N : ℕ∞) := by
      norm_cast
      omega

/-! ### Part 2: Universal LS-category vs. cup-length bound -/

private lemma prod_vanish_list {X : Type*} {R : Type*} [CommRing R] {A : Type*} [Ring A]
    [Algebra R A] (vanish : Set X → Submodule R A)
    (hmul : ∀ U V : Set X, ∀ a ∈ vanish U, ∀ b ∈ vanish V, a * b ∈ vanish (U ∪ V)) :
    ∀ (l : List (Set X × A)),
      l ≠ [] →
      (∀ p ∈ l, p.2 ∈ vanish p.1) →
      (l.map Prod.snd).prod ∈ vanish (⋃ p ∈ l, p.1) := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons p t ih =>
    intro _ hall
    cases t with
    | nil =>
      simpa using hall p (by simp)
    | cons q t' =>
      have hp : p.2 ∈ vanish p.1 := hall p (by simp)
      have ht : ((q :: t').map Prod.snd).prod ∈ vanish (⋃ x ∈ (q :: t'), x.1) :=
        ih (List.cons_ne_nil _ _) (fun x hx => hall x (List.mem_cons_of_mem p hx))
      have hres := hmul p.1 (⋃ x ∈ (q :: t'), x.1) p.2 hp _ ht
      have hun : (⋃ x ∈ (p :: q :: t'), x.1) = p.1 ∪ ⋃ x ∈ (q :: t'), x.1 := by
        ext y
        simp
      rw [hun]
      simpa using hres

private lemma part2 (X : Type*) [TopologicalSpace X] [Nonempty X]
    (R : Type*) [CommRing R] (A : Type*) [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) (vanish : Set X → Submodule R A)
    (hvan : ∀ U : Set X, IsOpen U →
      (∃ x₀ : X, ContinuousMap.Homotopic
        ⟨(Subtype.val : U → X), continuous_subtype_val⟩
        (ContinuousMap.const U x₀)) →
      ∀ d : ℕ, 0 < d → 𝒜 d ≤ vanish U)
    (hmul : ∀ U V : Set X, ∀ a ∈ vanish U, ∀ b ∈ vanish V, a * b ∈ vanish (U ∪ V))
    (huniv : vanish Set.univ = ⊥) :
    cupLength R 𝒜 + 1 ≤ lsCat X := by
  apply le_sInf
  rintro c ⟨U, hcov, hopen, hnull, rfl⟩
  have hU_pos : 1 ≤ U.card := by
    by_contra h0
    have hUempty : U = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hUempty] at hcov
    have ⟨x⟩ := ‹Nonempty X›
    have hx : x ∈ (Set.univ : Set X) := Set.mem_univ x
    rw [← hcov] at hx
    simp at hx
  have hcl : cupLength R 𝒜 ≤ ((U.card - 1 : ℕ) : ℕ∞) := by
    apply sSup_le
    rintro n ⟨r, rfl, d, a, hdpos, ha, hprod⟩
    suffices hr : r + 1 ≤ U.card by
      exact_mod_cast (show r ≤ U.card - 1 by omega)
    by_contra hlt
    have hle : U.card ≤ r := by omega
    let m := U.card
    let uList : List (Set X) := U.toList
    have huLen : uList.length = m := Finset.length_toList U
    have hm_pos : 0 < m := hU_pos
    let pairs : List (Set X × A) :=
      List.ofFn fun j : Fin m =>
        (uList[j.1]'(by omega), a ⟨j.1, by omega⟩)
    have hpairs_ne : pairs ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp [pairs] at hlen
      omega
    have hpairs_mem : ∀ p ∈ pairs, p.2 ∈ vanish p.1 := by
      intro p hp
      rcases List.mem_ofFn.mp hp with ⟨j, rfl⟩
      have hu_mem : uList[j.1]'(by omega) ∈ U := by
        rw [← Finset.mem_toList]
        exact List.getElem_mem _
      exact hvan _ (hopen _ hu_mem) (hnull _ hu_mem) (d ⟨j.1, by omega⟩)
        (hdpos ⟨j.1, by omega⟩) (ha ⟨j.1, by omega⟩)
    have hprod_mem := prod_vanish_list vanish hmul pairs hpairs_ne hpairs_mem
    have hunion : (⋃ p ∈ pairs, p.1) = Set.univ := by
      rw [← hcov]
      ext x
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨p, hp, hx⟩
        rcases List.mem_ofFn.mp hp with ⟨j, rfl⟩
        have hu_mem : uList[j.1]'(by omega) ∈ U := by
          rw [← Finset.mem_toList]
          exact List.getElem_mem _
        exact ⟨_, hu_mem, hx⟩
      · rintro ⟨u, hu, hx⟩
        have hu' : u ∈ uList := Finset.mem_toList.mpr hu
        rcases List.getElem_of_mem hu' with ⟨idx, hidx, rfl⟩
        refine ⟨(uList[idx], a ⟨idx, by omega⟩), ?_, hx⟩
        exact List.mem_ofFn.mpr ⟨⟨idx, by omega⟩, rfl⟩
    rw [hunion, huniv, Submodule.mem_bot] at hprod_mem
    have hmap : pairs.map Prod.snd = (List.ofFn a).take m := by
      apply List.ext_getElem
      · simp [pairs]
        exact hle
      · intro i hi1 hi2
        simp [pairs]
    rw [hmap] at hprod_mem
    apply hprod
    rw [← List.take_append_drop m (List.ofFn a), List.prod_append, hprod_mem, zero_mul]
  calc
    cupLength R 𝒜 + 1 ≤ ((U.card - 1 : ℕ) : ℕ∞) + 1 := add_le_add hcl le_rfl
    _ = (U.card : ℕ∞) := by
      norm_cast
      omega

/-! ### Part 3: `lsCat S^n ≤ 2` -/

private lemma sphere_compl_nullhomotopic (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ContinuousMap.Homotopic
      ⟨(Subtype.val : ({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 | x ≠ p}) →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1), continuous_subtype_val⟩
      (ContinuousMap.const
        ({x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 | x ≠ p})
        ⟨-(p : EuclideanSpace ℝ (Fin (n + 1))), by simpa using p.2⟩) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let U : Set S := {x : S | x ≠ p}
  let antipode : S := ⟨-(p : EuclideanSpace ℝ (Fin (n + 1))), by
    rw [mem_sphere_zero_iff_norm, norm_neg]
    exact mem_sphere_zero_iff_norm.mp p.2⟩
  let v : unitInterval × U → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun ⟨t, x⟩ => (1 - (t : ℝ)) • (x.1 : EuclideanSpace ℝ (Fin (n + 1))) + (t : ℝ) • (-(p : EuclideanSpace ℝ (Fin (n + 1))))
  have hv_cont : Continuous v := by
    fun_prop
  have hv_ne : ∀ z : unitInterval × U, v z ≠ 0 := by
    rintro ⟨t, ⟨x, hx⟩⟩ h0
    have h1 : (1 - (t : ℝ)) • (x : EuclideanSpace ℝ (Fin (n + 1))) =
        (t : ℝ) • (p : EuclideanSpace ℝ (Fin (n + 1))) := by
      have h0' : (1 - (t : ℝ)) • (x : EuclideanSpace ℝ (Fin (n + 1))) +
          -((t : ℝ) • (p : EuclideanSpace ℝ (Fin (n + 1)))) = 0 := by
        simpa [v, smul_neg] using h0
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0')
    have hnorm := congrArg norm h1
    have hxnorm : ‖(x : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simpa using x.2
    have hpnorm : ‖(p : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simpa using p.2
    rw [norm_smul, norm_smul, hxnorm, hpnorm, mul_one, mul_one,
      Real.norm_of_nonneg (sub_nonneg.mpr t.2.2), Real.norm_of_nonneg t.2.1] at hnorm
    have ht : (t : ℝ) = 1 / 2 := by linarith
    rw [ht] at h1
    have hxp : (x : EuclideanSpace ℝ (Fin (n + 1))) = (p : EuclideanSpace ℝ (Fin (n + 1))) := by
      have h2 : (1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin (n + 1))) =
          (1 / 2 : ℝ) • (p : EuclideanSpace ℝ (Fin (n + 1))) := by
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1
        exact h1
      exact smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h2
    exact hx (Subtype.ext hxp)
  let H : ContinuousMap.Homotopy
      ⟨(Subtype.val : U → S), continuous_subtype_val⟩
      (ContinuousMap.const U antipode) :=
    { toFun := fun z => ⟨‖v z‖⁻¹ • v z, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne z))⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (hv_cont.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (hv_ne z))).smul hv_cont
      map_zero_left := fun x => by
        apply Subtype.ext
        have hxnorm : ‖(x.1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simpa using x.1.2
        simp [v, hxnorm]
      map_one_left := fun x => by
        apply Subtype.ext
        have hpnorm : ‖(p : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simpa using p.2
        simp [v, antipode, hpnorm] }
  exact ⟨H⟩

private lemma part3 (n : ℕ) :
    lsCat (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≤ 2 := by
  classical
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S := Metric.sphere (0 : E) 1
  let e0 : E := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_single]
    norm_num
  let N : S := ⟨e0, by rw [mem_sphere_zero_iff_norm]; exact he0_norm⟩
  let Spole : S := ⟨-e0, by rw [mem_sphere_zero_iff_norm, norm_neg]; exact he0_norm⟩
  let U1 : Set S := {x : S | x ≠ N}
  let U2 : Set S := {x : S | x ≠ Spole}
  have hNne : N ≠ Spole := by
    intro h
    have heq : e0 = -e0 := congrArg Subtype.val h
    have h2 : (2 : ℝ) • e0 = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr heq
    rcases smul_eq_zero.mp h2 with h0 | h0
    · norm_num at h0
    · rw [h0, norm_zero] at he0_norm
      norm_num at he0_norm
  let U : Finset (Set S) := {U1, U2}
  have hcov : (⋃ u ∈ U, u) = Set.univ := by
    ext x
    simp only [U, Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion, exists_prop,
      Set.mem_univ, iff_true]
    by_cases hx : x = N
    · exact ⟨U2, Or.inr rfl, by rw [hx]; exact hNne⟩
    · exact ⟨U1, Or.inl rfl, hx⟩
  have hopen : ∀ u ∈ U, IsOpen u := by
    intro u hu
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact isOpen_ne
    · exact isOpen_ne
  have hnull : ∀ u ∈ U, ∃ x₀ : S,
      ContinuousMap.Homotopic
        ⟨(Subtype.val : u → S), continuous_subtype_val⟩
        (ContinuousMap.const u x₀) := by
    intro u hu
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact ⟨_, sphere_compl_nullhomotopic n N⟩
    · exact ⟨_, sphere_compl_nullhomotopic n Spole⟩
  have hle : lsCat S ≤ (U.card : ℕ∞) :=
    sInf_le ⟨U, hcov, hopen, hnull, rfl⟩
  have hcard : U.card ≤ 2 := Finset.card_le_two
  exact le_trans hle (by exact_mod_cast hcard)

/-! ### Part 4: Surface cohomology algebra `H*(Σ_g; ℚ)` -/

private lemma surfMat_one (g : ℕ) :
    surfMat g 1 0 0 = (1 : Matrix (Fin (2 * g + 2)) (Fin (2 * g + 2)) ℚ) := by
  ext i j
  simp only [surfMat, Matrix.of_apply, Matrix.one_apply, Pi.zero_apply, sympVec]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    split_ifs <;> first | rfl | omega
  · have hij' : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rw [if_neg hij]
    split_ifs <;> first | rfl | omega | simp

private lemma surfMat_add (g : ℕ) (c₁ c₂ : ℚ) (v₁ v₂ : Fin (2 * g) → ℚ) (z₁ z₂ : ℚ) :
    surfMat g c₁ v₁ z₁ + surfMat g c₂ v₂ z₂ = surfMat g (c₁ + c₂) (v₁ + v₂) (z₁ + z₂) := by
  ext i j
  simp only [Matrix.add_apply, surfMat, Matrix.of_apply, Pi.add_apply]
  split_ifs <;> try ring
  simp only [sympVec]
  split_ifs <;> simp <;> ring

private lemma surfMat_smul (g : ℕ) (r c : ℚ) (v : Fin (2 * g) → ℚ) (z : ℚ) :
    r • surfMat g c v z = surfMat g (r * c) (r • v) (r * z) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, surfMat, Matrix.of_apply, Pi.smul_apply]
  split_ifs <;> try ring
  simp only [sympVec]
  split_ifs <;> simp <;> ring

private lemma surfMat_apply_zero_zero (g : ℕ) (c : ℚ) (v : Fin (2 * g) → ℚ) (z : ℚ)
    {i j : Fin (2 * g + 2)} (hi : i.1 = 0) (hj : j.1 = 0) :
    surfMat g c v z i j = c := by
  simp only [surfMat, Matrix.of_apply, hi, hj, and_self, ↓reduceIte]

private lemma surfMat_apply_last_last (g : ℕ) (c : ℚ) (v : Fin (2 * g) → ℚ) (z : ℚ)
    {i j : Fin (2 * g + 2)} (hi : i.1 = 2 * g + 1) (hj : j.1 = 2 * g + 1) :
    surfMat g c v z i j = c := by
  simp only [surfMat, Matrix.of_apply, hi, hj, and_self, ↓reduceIte]
  split_ifs <;> rfl

private lemma surfMat_apply_zero_last (g : ℕ) (c : ℚ) (v : Fin (2 * g) → ℚ) (z : ℚ)
    {i j : Fin (2 * g + 2)} (hi : i.1 = 0) (hj : j.1 = 2 * g + 1) :
    surfMat g c v z i j = z := by
  simp only [surfMat, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

private lemma surfMat_apply_zero_mid (g : ℕ) (c : ℚ) (v : Fin (2 * g) → ℚ) (z : ℚ)
    {i j : Fin (2 * g + 2)} (hi : i.1 = 0) (hj1 : 1 ≤ j.1) (hj2 : j.1 ≤ 2 * g) :
    surfMat g c v z i j = v ⟨j.1 - 1, by omega⟩ := by
  have hj0 : j.1 ≠ 0 := by omega
  have hjN : j.1 ≠ 2 * g + 1 := by omega
  simp only [surfMat, Matrix.of_apply, hi, hj0, hjN, hj1, hj2,
    and_false, and_self, ↓reduceIte, ↓reduceDIte]

private lemma surfMat_apply_mid_last (g : ℕ) (c : ℚ) (v : Fin (2 * g) → ℚ) (z : ℚ)
    {i j : Fin (2 * g + 2)} (hi1 : 1 ≤ i.1) (hi2 : i.1 ≤ 2 * g) (hj : j.1 = 2 * g + 1) :
    surfMat g c v z i j = sympVec g v ⟨i.1 - 1, by omega⟩ := by
  have hi0 : i.1 ≠ 0 := by omega
  have hiN : i.1 ≠ 2 * g + 1 := by omega
  simp only [surfMat, Matrix.of_apply, hi0, hiN, hi1, hi2, hj,
    false_and, and_self, true_and, ↓reduceIte, ↓reduceDIte]

private lemma surfMat_apply_mid_diag (g : ℕ) (c : ℚ) (v : Fin (2 * g) → ℚ) (z : ℚ)
    {i : Fin (2 * g + 2)} (hi1 : 1 ≤ i.1) (hi2 : i.1 ≤ 2 * g) :
    surfMat g c v z i i = c := by
  have hi0 : i.1 ≠ 0 := by omega
  have hiN : i.1 ≠ 2 * g + 1 := by omega
  simp only [surfMat, Matrix.of_apply, hi0, hiN, hi1, hi2,
    false_and, and_false, and_self, ↓reduceIte, ↓reduceDIte]

private lemma surfMat_apply_zero_of (g : ℕ) (c : ℚ) (v : Fin (2 * g) → ℚ) (z : ℚ)
    {i j : Fin (2 * g + 2)}
    (h1 : ¬(i.1 = 0 ∧ j.1 = 0))
    (h2 : ¬(i.1 = 2 * g + 1 ∧ j.1 = 2 * g + 1))
    (h3 : ¬(i.1 = 0 ∧ j.1 = 2 * g + 1))
    (h4 : ¬(i.1 = 0 ∧ 1 ≤ j.1 ∧ j.1 ≤ 2 * g))
    (h5 : ¬(1 ≤ i.1 ∧ i.1 ≤ 2 * g ∧ j.1 = 2 * g + 1))
    (h6 : ¬(1 ≤ i.1 ∧ i.1 ≤ 2 * g ∧ i.1 = j.1)) :
    surfMat g c v z i j = 0 := by
  simp only [surfMat, Matrix.of_apply, h1, h2, h3, h4, h5, h6, ↓reduceIte, ↓reduceDIte]

private lemma surfMat_mul (g : ℕ) (c₁ c₂ : ℚ) (v₁ v₂ : Fin (2 * g) → ℚ) (z₁ z₂ : ℚ) :
    surfMat g c₁ v₁ z₁ * surfMat g c₂ v₂ z₂ =
      surfMat g (c₁ * c₂) (c₁ • v₂ + c₂ • v₁)
        (c₁ * z₂ + c₂ * z₁ + ∑ k : Fin (2 * g), v₁ k * sympVec g v₂ k) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi0 : i.1 = 0
  · by_cases hj0 : j.1 = 0
    · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * g + 2))]
      · rw [surfMat_apply_zero_zero _ _ _ _ hi0 rfl, surfMat_apply_zero_zero _ _ _ _ rfl hj0,
          surfMat_apply_zero_zero _ _ _ _ hi0 hj0]
      · intro k _ hk
        have hk0 : k.1 ≠ 0 := fun h => hk (Fin.ext h)
        rw [surfMat_apply_zero_of (i := k) (j := j) (h1 := by omega) (h2 := by omega) (h3 := by omega)
          (h4 := by omega) (h5 := by omega) (h6 := by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hjN : j.1 = 2 * g + 1
      · have hsplit :
            (∑ k : Fin (2 * g + 2), surfMat g c₁ v₁ z₁ i k * surfMat g c₂ v₂ z₂ k j) =
              surfMat g c₁ v₁ z₁ i ⟨0, by omega⟩ * surfMat g c₂ v₂ z₂ ⟨0, by omega⟩ j +
              surfMat g c₁ v₁ z₁ i ⟨2 * g + 1, by omega⟩ * surfMat g c₂ v₂ z₂ ⟨2 * g + 1, by omega⟩ j +
              ∑ k : Fin (2 * g),
                surfMat g c₁ v₁ z₁ i ⟨k.1 + 1, by omega⟩ *
                  surfMat g c₂ v₂ z₂ ⟨k.1 + 1, by omega⟩ j := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
          have hlast :
              (∑ k : Fin (2 * g),
                  surfMat g c₁ v₁ z₁ i (Fin.succ (Fin.castSucc k)) *
                    surfMat g c₂ v₂ z₂ (Fin.succ (Fin.castSucc k)) j) =
                ∑ k : Fin (2 * g),
                  surfMat g c₁ v₁ z₁ i ⟨k.1 + 1, by omega⟩ *
                    surfMat g c₂ v₂ z₂ ⟨k.1 + 1, by omega⟩ j := rfl
          rw [hlast]
          have h0eq : (0 : Fin (2 * g + 2)) = ⟨0, by omega⟩ := rfl
          have hNeq : (Fin.last (2 * g)).succ = (⟨2 * g + 1, by omega⟩ : Fin (2 * g + 2)) := rfl
          rw [h0eq, hNeq]
          ring
        rw [hsplit, surfMat_apply_zero_zero _ _ _ _ hi0 rfl,
          surfMat_apply_zero_last _ _ _ _ rfl hjN,
          surfMat_apply_zero_last _ _ _ _ hi0 rfl,
          surfMat_apply_last_last _ _ _ _ rfl hjN,
          surfMat_apply_zero_last _ _ _ _ hi0 hjN]
        have hmid : (∑ k : Fin (2 * g),
              surfMat g c₁ v₁ z₁ i ⟨k.1 + 1, by omega⟩ *
                surfMat g c₂ v₂ z₂ ⟨k.1 + 1, by omega⟩ j) =
            ∑ k : Fin (2 * g), v₁ k * sympVec g v₂ k := by
          apply Finset.sum_congr rfl
          intro k _
          have hk1 : 1 ≤ (⟨k.1 + 1, by omega⟩ : Fin (2 * g + 2)).1 := by dsimp; omega
          have hk2 : (⟨k.1 + 1, by omega⟩ : Fin (2 * g + 2)).1 ≤ 2 * g := by dsimp; omega
          rw [surfMat_apply_zero_mid (j := ⟨k.1 + 1, by omega⟩) _ _ _ _ hi0 hk1 hk2,
            surfMat_apply_mid_last (i := ⟨k.1 + 1, by omega⟩) _ _ _ _ hk1 hk2 hjN]
          simp
        rw [hmid]
        ring
      · have hjMid : 1 ≤ j.1 ∧ j.1 ≤ 2 * g := by omega
        have hsum : (∑ k : Fin (2 * g + 2), surfMat g c₁ v₁ z₁ i k * surfMat g c₂ v₂ z₂ k j) =
            surfMat g c₁ v₁ z₁ i ⟨0, by omega⟩ * surfMat g c₂ v₂ z₂ ⟨0, by omega⟩ j +
            surfMat g c₁ v₁ z₁ i j * surfMat g c₂ v₂ z₂ j j := by
          rw [← Finset.sum_subset (s₁ := {⟨0, by omega⟩, j}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair (fun h => hj0 (by rw [← h]))]
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            have hk0 : k.1 ≠ 0 := fun h => hk.1 (Fin.ext h)
            have hkj : k.1 ≠ j.1 := fun h => hk.2 (Fin.ext h)
            rw [surfMat_apply_zero_of (i := k) (j := j) (h1 := by omega) (h2 := by omega) (h3 := by omega)
              (h4 := by omega) (h5 := by omega) (h6 := by omega), mul_zero]
        rw [hsum, surfMat_apply_zero_zero _ _ _ _ hi0 rfl,
          surfMat_apply_zero_mid _ _ _ _ rfl hjMid.1 hjMid.2,
          surfMat_apply_zero_mid _ _ _ _ hi0 hjMid.1 hjMid.2,
          surfMat_apply_mid_diag _ _ _ _ hjMid.1 hjMid.2,
          surfMat_apply_zero_mid _ _ _ _ hi0 hjMid.1 hjMid.2]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
  · by_cases hiN : i.1 = 2 * g + 1
    · by_cases hjN : j.1 = 2 * g + 1
      · rw [Finset.sum_eq_single (⟨2 * g + 1, by omega⟩ : Fin (2 * g + 2))]
        · rw [surfMat_apply_last_last _ _ _ _ hiN rfl, surfMat_apply_last_last _ _ _ _ rfl hjN,
            surfMat_apply_last_last _ _ _ _ hiN hjN]
        · intro k _ hk
          have hkN : k.1 ≠ 2 * g + 1 := fun h => hk (Fin.ext h)
          rw [surfMat_apply_zero_of (h1 := by omega) (h2 := by omega) (h3 := by omega)
            (h4 := by omega) (h5 := by omega) (h6 := by omega), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero, surfMat_apply_zero_of (h1 := by omega) (h2 := by omega)
          (h3 := by omega) (h4 := by omega) (h5 := by omega) (h6 := by omega)]
        intro k _
        by_cases hkN : k.1 = 2 * g + 1
        · rw [surfMat_apply_zero_of (i := k) (j := j) (h1 := by omega) (h2 := by omega) (h3 := by omega)
            (h4 := by omega) (h5 := by omega) (h6 := by omega), mul_zero]
        · rw [surfMat_apply_zero_of (h1 := by omega) (h2 := by omega) (h3 := by omega)
            (h4 := by omega) (h5 := by omega) (h6 := by omega), zero_mul]
    · have hiMid : 1 ≤ i.1 ∧ i.1 ≤ 2 * g := by omega
      by_cases hjN : j.1 = 2 * g + 1
      · have hsum : (∑ k : Fin (2 * g + 2), surfMat g c₁ v₁ z₁ i k * surfMat g c₂ v₂ z₂ k j) =
            surfMat g c₁ v₁ z₁ i i * surfMat g c₂ v₂ z₂ i j +
            surfMat g c₁ v₁ z₁ i ⟨2 * g + 1, by omega⟩ * surfMat g c₂ v₂ z₂ ⟨2 * g + 1, by omega⟩ j := by
          rw [← Finset.sum_subset (s₁ := {i, ⟨2 * g + 1, by omega⟩}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair (fun h => hiN (congrArg Fin.val h))]
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            have hki : i.1 ≠ k.1 := fun h => hk.1 (Fin.ext h.symm)
            have hkN : k.1 ≠ 2 * g + 1 := fun h => hk.2 (Fin.ext h)
            rw [surfMat_apply_zero_of (h1 := by omega) (h2 := by omega) (h3 := by omega)
              (h4 := by omega) (h5 := by omega) (h6 := by omega), zero_mul]
        rw [hsum, surfMat_apply_mid_diag _ _ _ _ hiMid.1 hiMid.2,
          surfMat_apply_mid_last _ _ _ _ hiMid.1 hiMid.2 hjN,
          surfMat_apply_mid_last _ _ _ _ hiMid.1 hiMid.2 rfl,
          surfMat_apply_last_last _ _ _ _ rfl hjN,
          surfMat_apply_mid_last _ _ _ _ hiMid.1 hiMid.2 hjN]
        simp only [sympVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring
      · by_cases hij : i = j
        · subst hij
          rw [Finset.sum_eq_single i]
          · rw [surfMat_apply_mid_diag _ _ _ _ hiMid.1 hiMid.2,
              surfMat_apply_mid_diag _ _ _ _ hiMid.1 hiMid.2,
              surfMat_apply_mid_diag _ _ _ _ hiMid.1 hiMid.2]
          · intro k _ hk
            have hki : i.1 ≠ k.1 := fun h => hk (Fin.ext h.symm)
            by_cases hkN : k.1 = 2 * g + 1
            · rw [surfMat_apply_zero_of (i := k) (j := i) (h1 := by omega) (h2 := by omega) (h3 := by omega)
                (h4 := by omega) (h5 := by omega) (h6 := by omega), mul_zero]
            · rw [surfMat_apply_zero_of (h1 := by omega) (h2 := by omega) (h3 := by omega)
                (h4 := by omega) (h5 := by omega) (h6 := by omega), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hij' : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
          rw [Finset.sum_eq_zero, surfMat_apply_zero_of (h1 := by omega) (h2 := by omega)
            (h3 := by omega) (h4 := by omega) (h5 := by omega) (h6 := by omega)]
          intro k _
          by_cases hkN : k.1 = 2 * g + 1
          · rw [surfMat_apply_zero_of (i := k) (j := j) (h1 := by omega) (h2 := by omega) (h3 := by omega)
              (h4 := by omega) (h5 := by omega) (h6 := by omega), mul_zero]
          · by_cases hki : i.1 = k.1
            · rw [surfMat_apply_zero_of (i := k) (j := j) (h1 := by omega) (h2 := by omega) (h3 := by omega)
                (h4 := by omega) (h5 := by omega) (h6 := by omega), mul_zero]
            · rw [surfMat_apply_zero_of (h1 := by omega) (h2 := by omega) (h3 := by omega)
                (h4 := by omega) (h5 := by omega) (h6 := by omega), zero_mul]

private lemma surfPiece1_linearEquiv (g : ℕ) :
    Nonempty ((Fin (2 * g) → ℚ) ≃ₗ[ℚ] surfPiece g 1) := by
  let f : (Fin (2 * g) → ℚ) →ₗ[ℚ] Matrix (Fin (2 * g + 2)) (Fin (2 * g + 2)) ℚ :=
    { toFun := fun v => surfMat g 0 v 0
      map_add' := fun v₁ v₂ => by simpa using (surfMat_add g 0 0 v₁ v₂ 0 0).symm
      map_smul' := fun r v => by simpa using (surfMat_smul g r 0 v 0).symm }
  have hrange : LinearMap.range f = surfPiece g 1 := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact Submodule.subset_span ⟨v, rfl⟩
    · rw [surfPiece, Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      exact ⟨v, rfl⟩
  have hinj : Function.Injective f := by
    intro v₁ v₂ h
    ext k
    have hentry := congrArg (fun M : Matrix (Fin (2 * g + 2)) (Fin (2 * g + 2)) ℚ =>
      M ⟨0, by omega⟩ ⟨k.1 + 1, by omega⟩) h
    have hk_ne : k.1 ≠ 2 * g := by omega
    simpa [f, surfMat, hk_ne, show 1 ≤ k.1 + 1 by omega, show k.1 + 1 ≤ 2 * g by omega,
      show k.1 + 1 ≠ 2 * g + 1 by omega] using hentry
  exact ⟨(LinearEquiv.ofInjective f hinj).trans (LinearEquiv.ofEq _ _ hrange)⟩

private lemma part4 (g : ℕ) (hg : 1 ≤ g) :
    (1 : Matrix (Fin (2 * g + 2)) (Fin (2 * g + 2)) ℚ) ∈ surfPiece g 0 ∧
    (∀ i j : ℕ, ∀ a ∈ surfPiece g i, ∀ b ∈ surfPiece g j, a * b ∈ surfPiece g (i + j)) ∧
    bettiSum ℚ (surfPiece g) 2 = 2 + 2 * g ∧
    cupLength ℚ (surfPiece g) = 2 := by
  have h1 : (1 : Matrix (Fin (2 * g + 2)) (Fin (2 * g + 2)) ℚ) ∈ surfPiece g 0 := by
    rw [← surfMat_one g]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hmul : ∀ i j : ℕ, ∀ a ∈ surfPiece g i, ∀ b ∈ surfPiece g j, a * b ∈ surfPiece g (i + j) := by
    intro i j a ha b hb
    match i, j with
    | 0, j =>
      rw [surfPiece, Submodule.mem_span_singleton] at ha
      rcases ha with ⟨c, rfl⟩
      rw [surfMat_one, zero_add, Algebra.smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ c hb
    | i + 1, 0 =>
      rw [surfPiece, Submodule.mem_span_singleton] at hb
      rcases hb with ⟨c, rfl⟩
      rw [surfMat_one, add_zero, Algebra.mul_smul_comm, mul_one]
      exact Submodule.smul_mem _ c ha
    | 1, 1 =>
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨v₁, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
        · rintro _ ⟨v₂, rfl⟩
          rw [surfMat_mul]
          simp only [zero_mul, zero_smul, add_zero, zero_add]
          rw [show surfMat g 0 0 (∑ k : Fin (2 * g), v₁ k * sympVec g v₂ k) =
              (∑ k : Fin (2 * g), v₁ k * sympVec g v₂ k) • surfMat g 0 0 1 by
            rw [surfMat_smul]; simp]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
        · intro r x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
      · rw [zero_mul]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
      · intro r x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
    | 1, 2 =>
      rw [surfPiece, Submodule.mem_span_singleton] at hb
      rcases hb with ⟨z, rfl⟩
      rw [mul_smul_comm]
      have h0 : a * surfMat g 0 0 1 = 0 := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨v, rfl⟩
          rw [surfMat_mul]
          ext i j
          simp [surfMat, sympVec]
        · rw [zero_mul]
        · intro x y _ _ hx hy; rw [add_mul, hx, hy, add_zero]
        · intro r x _ hx; rw [smul_mul_assoc, hx, smul_zero]
      rw [h0, smul_zero]
      exact Submodule.zero_mem _
    | 2, 1 =>
      rw [surfPiece, Submodule.mem_span_singleton] at ha
      rcases ha with ⟨z, rfl⟩
      rw [smul_mul_assoc]
      have h0 : surfMat g 0 0 1 * b = 0 := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
        · rintro _ ⟨v, rfl⟩
          rw [surfMat_mul]
          ext i j
          simp [surfMat, sympVec]
        · rw [mul_zero]
        · intro x y _ _ hx hy; rw [mul_add, hx, hy, add_zero]
        · intro r x _ hx; rw [mul_smul_comm, hx, smul_zero]
      rw [h0, smul_zero]
      exact Submodule.zero_mem _
    | 2, 2 =>
      rw [surfPiece, Submodule.mem_span_singleton] at ha hb
      rcases ha with ⟨z₁, rfl⟩
      rcases hb with ⟨z₂, rfl⟩
      rw [smul_mul_assoc, mul_smul_comm, surfMat_mul]
      simp only [zero_mul, zero_smul, add_zero, zero_add, Pi.zero_apply, Finset.sum_const_zero]
      have h0 : surfMat g 0 0 0 = 0 := by
        ext i j; simp [surfMat, sympVec]
      rw [h0, smul_zero, smul_zero]
      exact Submodule.zero_mem _
    | _ + 3, _ =>
      rw [surfPiece, Submodule.mem_bot] at ha
      rw [ha, zero_mul]
      exact Submodule.zero_mem _
    | _, _ + 3 =>
      rw [surfPiece, Submodule.mem_bot] at hb
      rw [hb, mul_zero]
      exact Submodule.zero_mem _
  have hbetti : bettiSum ℚ (surfPiece g) 2 = 2 + 2 * g := by
    rw [bettiSum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : Module.finrank ℚ (surfPiece g 0) = 1 := by
      rw [surfPiece, finrank_span_singleton]
      rw [surfMat_one]
      exact one_ne_zero
    have h1' : Module.finrank ℚ (surfPiece g 1) = 2 * g := by
      rcases surfPiece1_linearEquiv g with ⟨e⟩
      rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
    have h2 : Module.finrank ℚ (surfPiece g 2) = 1 := by
      rw [surfPiece, finrank_span_singleton]
      intro h0
      have h := congrArg (fun M : Matrix (Fin (2 * g + 2)) (Fin (2 * g + 2)) ℚ =>
        M ⟨0, by omega⟩ ⟨2 * g + 1, by omega⟩) h0
      simp [surfMat] at h
    rw [h0, h1', h2]
    omega
  have hcl : cupLength ℚ (surfPiece g) = 2 := by
    apply le_antisymm
    · apply sSup_le
      rintro n ⟨r, rfl, d, a, hdpos, ha, hprod⟩
      suffices hr : r ≤ 2 by exact_mod_cast hr
      by_contra hgt
      have hge3 : 3 ≤ r := by omega
      have hmem := prod_take_mem (surfPiece g) h1 hmul d a ha r (le_refl r)
      rw [List.take_of_length_le (by simp)] at hmem
      have hsum_ge3 : 3 ≤ ∑ i : Fin r with i.1 < r, d i := by
        calc
          3 ≤ r := hge3
          _ = ∑ _ : Fin r, 1 := by simp
          _ = ∑ i : Fin r with i.1 < r, 1 := by
            congr 1; ext i; simp [i.2]
          _ ≤ ∑ i : Fin r with i.1 < r, d i :=
            Finset.sum_le_sum (fun i _ => hdpos i)
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hsum_ge3
      rw [hm, surfPiece, Submodule.mem_bot] at hmem
      exact hprod hmem
    · apply le_sSup
      refine ⟨2, rfl, fun _ => 1,
        ![surfMat g 0 (Pi.single ⟨0, by omega⟩ 1) 0,
          surfMat g 0 (Pi.single ⟨1, by omega⟩ 1) 0],
        fun _ => Nat.zero_lt_one, ?_, ?_⟩
      · intro i
        fin_cases i
        · exact Submodule.subset_span ⟨Pi.single ⟨0, by omega⟩ 1, rfl⟩
        · exact Submodule.subset_span ⟨Pi.single ⟨1, by omega⟩ 1, rfl⟩
      · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
          Matrix.cons_val_zero, Matrix.cons_val_succ]
        rw [surfMat_mul]
        intro h0
        have hentry := congrArg (fun M : Matrix (Fin (2 * g + 2)) (Fin (2 * g + 2)) ℚ =>
          M ⟨0, by omega⟩ ⟨2 * g + 1, by omega⟩) h0
        have hsum : (∑ k : Fin (2 * g),
            Pi.single (M := fun _ => ℚ) ⟨0, by omega⟩ (1 : ℚ) k *
              sympVec g (Pi.single ⟨1, by omega⟩ 1) k) = -1 := by
          rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * g))]
          · simp [sympVec]
          · intro k _ hk
            simp [Pi.single_eq_of_ne hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp [surfMat, hsum] at hentry
  exact ⟨h1, hmul, hbetti, hcl⟩

/-! ### Part 5: `ℝP^{2k+1}` over `ℚ` and `𝔽₂` -/

private lemma shiftMat_pow_apply {R : Type*} [CommRing R] (m d : ℕ) (i j : Fin m) :
    (shiftMat R m ^ d) i j = if i.1 + d = j.1 then 1 else 0 := by
  induction d generalizing i j with
  | zero =>
    simp [Matrix.one_apply, Fin.ext_iff]
  | succ d ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases h : i.1 + (d + 1) = j.1
    · rw [Finset.sum_eq_single (⟨i.1 + d, by omega⟩ : Fin m)]
      · rw [ih]
        simp [shiftMat, h, Nat.add_assoc]
      · intro k _ hk
        rw [ih]
        have hk' : i.1 + d ≠ k.1 := fun heq => hk (Fin.ext heq.symm)
        simp [hk']
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [Finset.sum_eq_zero]
      · simp [h]
      · intro k _
        rw [ih]
        by_cases hik : i.1 + d = k.1
        · have hkj : k.1 + 1 ≠ j.1 := by omega
          simp [shiftMat, hik, hkj]
        · simp [hik]

private lemma shiftMat_pow_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {m d : ℕ}
    (hd : d < m) : shiftMat R m ^ d ≠ 0 := by
  intro h
  have h0 := congrArg (fun M : Matrix (Fin m) (Fin m) R => M ⟨0, by omega⟩ ⟨d, hd⟩) h
  rw [shiftMat_pow_apply] at h0
  simp at h0

private lemma shiftMat_pow_eq_zero {R : Type*} [CommRing R] {m d : ℕ}
    (hd : m ≤ d) : shiftMat R m ^ d = 0 := by
  ext i j
  rw [shiftMat_pow_apply]
  have hne : i.1 + d ≠ j.1 := by omega
  simp [hne]

private lemma truncPolyPiece_mul (R : Type*) [CommRing R] (m : ℕ) :
    ∀ i j : ℕ, ∀ a ∈ truncPolyPiece R m i, ∀ b ∈ truncPolyPiece R m j,
      a * b ∈ truncPolyPiece R m (i + j) := by
  intro i j a ha b hb
  by_cases hi : i < m
  · by_cases hj : j < m
    · rw [truncPolyPiece, if_pos hi, Submodule.mem_span_singleton] at ha
      rw [truncPolyPiece, if_pos hj, Submodule.mem_span_singleton] at hb
      rcases ha with ⟨r, rfl⟩
      rcases hb with ⟨s, rfl⟩
      rw [smul_mul_assoc, mul_smul_comm, ← pow_add]
      by_cases hij : i + j < m
      · rw [truncPolyPiece, if_pos hij]
        exact Submodule.smul_mem _ r (Submodule.smul_mem _ s (Submodule.subset_span (Set.mem_singleton _)))
      · rw [shiftMat_pow_eq_zero (by omega), smul_zero, smul_zero]
        exact Submodule.zero_mem _
    · rw [truncPolyPiece, if_neg hj, Submodule.mem_bot] at hb
      rw [hb, mul_zero]
      exact Submodule.zero_mem _
  · rw [truncPolyPiece, if_neg hi, Submodule.mem_bot] at ha
    rw [ha, zero_mul]
    exact Submodule.zero_mem _

private lemma part5 (k : ℕ) :
    (1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ rpOddRatPiece k 0 ∧
    (∀ i j : ℕ, ∀ a ∈ rpOddRatPiece k i, ∀ b ∈ rpOddRatPiece k j,
      a * b ∈ rpOddRatPiece k (i + j)) ∧
    bettiSum ℚ (rpOddRatPiece k) (2 * k + 1) = 2 ∧
    cupLength ℚ (rpOddRatPiece k) = 1 ∧
    cupLength (ZMod 2) (truncPolyPiece (ZMod 2) (2 * k + 2)) = (2 * k + 1 : ℕ) ∧
    ∀ (X : Type*) [TopologicalSpace X] [Nonempty X]
      (vanish : Set X → Submodule (ZMod 2) (Matrix (Fin (2 * k + 2)) (Fin (2 * k + 2)) (ZMod 2))),
      (∀ U : Set X, IsOpen U →
        (∃ x₀ : X, ContinuousMap.Homotopic
          ⟨(Subtype.val : U → X), continuous_subtype_val⟩
          (ContinuousMap.const U x₀)) →
        ∀ d : ℕ, 0 < d → truncPolyPiece (ZMod 2) (2 * k + 2) d ≤ vanish U) →
      (∀ U V : Set X, ∀ a ∈ vanish U, ∀ b ∈ vanish V, a * b ∈ vanish (U ∪ V)) →
      vanish Set.univ = ⊥ →
      ((2 * k + 2 : ℕ) : ℕ∞) ≤ lsCat X := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ rpOddRatPiece k 0 := by
    rw [rpOddRatPiece, if_pos rfl, pow_zero]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hmul : ∀ i j : ℕ, ∀ a ∈ rpOddRatPiece k i, ∀ b ∈ rpOddRatPiece k j,
      a * b ∈ rpOddRatPiece k (i + j) := by
    intro i j a ha b hb
    by_cases hi0 : i = 0
    · subst hi0
      rw [rpOddRatPiece, if_pos rfl, pow_zero, Submodule.mem_span_singleton] at ha
      rcases ha with ⟨r, rfl⟩
      rw [zero_add, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ r hb
    · by_cases hj0 : j = 0
      · subst hj0
        rw [rpOddRatPiece, if_pos rfl, pow_zero, Submodule.mem_span_singleton] at hb
        rcases hb with ⟨r, rfl⟩
        rw [add_zero, mul_smul_comm, mul_one]
        exact Submodule.smul_mem _ r ha
      · by_cases hi1 : i = 2 * k + 1
        · by_cases hj1 : j = 2 * k + 1
          · subst hi1; subst hj1
            rw [rpOddRatPiece, if_neg hi0, if_pos rfl, Submodule.mem_span_singleton] at ha hb
            rcases ha with ⟨r, rfl⟩
            rcases hb with ⟨s, rfl⟩
            rw [smul_mul_assoc, mul_smul_comm, ← pow_add, shiftMat_pow_eq_zero (by omega),
              smul_zero, smul_zero]
            exact Submodule.zero_mem _
          · rw [rpOddRatPiece, if_neg hj0, if_neg hj1, Submodule.mem_bot] at hb
            rw [hb, mul_zero]; exact Submodule.zero_mem _
        · rw [rpOddRatPiece, if_neg hi0, if_neg hi1, Submodule.mem_bot] at ha
          rw [ha, zero_mul]; exact Submodule.zero_mem _
  have hbetti : bettiSum ℚ (rpOddRatPiece k) (2 * k + 1) = 2 := by
    rw [bettiSum]
    have hsub : ({0, 2 * k + 1} : Finset ℕ) ⊆ Finset.range (2 * k + 1 + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by omega)]
      have h0 : Module.finrank ℚ (rpOddRatPiece k 0) = 1 := by
        rw [rpOddRatPiece, if_pos rfl, finrank_span_singleton (shiftMat_pow_ne_zero (by omega))]
      have htop : Module.finrank ℚ (rpOddRatPiece k (2 * k + 1)) = 1 := by
        rw [rpOddRatPiece, if_neg (by omega), if_pos rfl,
          finrank_span_singleton (shiftMat_pow_ne_zero (by omega))]
      rw [h0, htop]
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [rpOddRatPiece, if_neg hx.1, if_neg hx.2, finrank_bot]
  have hcl_rat : cupLength ℚ (rpOddRatPiece k) = 1 := by
    apply le_antisymm
    · apply sSup_le
      rintro n ⟨r, rfl, d, a, hdpos, ha, hprod⟩
      suffices hr : r ≤ 1 by exact_mod_cast hr
      by_contra hgt
      have hge2 : 2 ≤ r := by omega
      have ha0 := ha ⟨0, by omega⟩
      have ha1 := ha ⟨1, by omega⟩
      have hd0 : d ⟨0, by omega⟩ = 2 * k + 1 := by
        by_contra hne
        rw [rpOddRatPiece, if_neg (Nat.ne_of_gt (hdpos _)), if_neg hne, Submodule.mem_bot] at ha0
        apply hprod
        have htake : (List.ofFn a).take 1 = [a ⟨0, by omega⟩] := by
          apply List.ext_getElem
          · simp [show 1 ≤ r by omega]
          · intro i hi1 _
            have hi0 : i < 1 := by simpa [show 1 ≤ r by omega] using hi1
            interval_cases i; simp
        rw [← List.take_append_drop 1 (List.ofFn a), List.prod_append, htake,
          List.prod_singleton, ha0, zero_mul]
      have hd1 : d ⟨1, by omega⟩ = 2 * k + 1 := by
        by_contra hne
        rw [rpOddRatPiece, if_neg (Nat.ne_of_gt (hdpos _)), if_neg hne, Submodule.mem_bot] at ha1
        apply hprod
        have htake : (List.ofFn a).take 2 = [a ⟨0, by omega⟩, a ⟨1, by omega⟩] := by
          apply List.ext_getElem
          · simp [hge2]
          · intro i hi1 _
            have hi2 : i < 2 := by simpa [hge2] using hi1
            interval_cases i <;> simp
        rw [← List.take_append_drop 2 (List.ofFn a), List.prod_append, htake,
          List.prod_cons, List.prod_singleton, ha1, mul_zero, zero_mul]
      have h01 : a ⟨0, by omega⟩ * a ⟨1, by omega⟩ = 0 := by
        have hmem := hmul _ _ _ ha0 _ ha1
        rw [hd0, hd1, rpOddRatPiece, if_neg (by omega), if_neg (by omega), Submodule.mem_bot] at hmem
        exact hmem
      apply hprod
      have htake : (List.ofFn a).take 2 = [a ⟨0, by omega⟩, a ⟨1, by omega⟩] := by
        apply List.ext_getElem
        · simp [hge2]
        · intro i hi1 _
          have hi2 : i < 2 := by simpa [hge2] using hi1
          interval_cases i <;> simp
      rw [← List.take_append_drop 2 (List.ofFn a), List.prod_append, htake,
        List.prod_cons, List.prod_singleton, h01, zero_mul]
    · apply le_sSup
      refine ⟨1, rfl, fun _ => 2 * k + 1, fun _ => shiftMat ℚ 2 ^ 1,
        fun _ => Nat.succ_pos _, ?_, ?_⟩
      · intro _
        rw [rpOddRatPiece, if_neg (Nat.succ_ne_zero _), if_pos rfl]
        exact Submodule.subset_span (Set.mem_singleton _)
      · simpa using shiftMat_pow_ne_zero (R := ℚ) (m := 2) (d := 1) (by omega)
  have hcl_f2 : cupLength (ZMod 2) (truncPolyPiece (ZMod 2) (2 * k + 2)) = (2 * k + 1 : ℕ) := by
    apply le_antisymm
    · apply sSup_le
      rintro n ⟨r, rfl, d, a, hdpos, ha, hprod⟩
      suffices hr : r ≤ 2 * k + 1 by exact_mod_cast hr
      by_contra hgt
      have hge : 2 * k + 2 ≤ r := by omega
      have h1_f2 : (1 : Matrix (Fin (2 * k + 2)) (Fin (2 * k + 2)) (ZMod 2)) ∈
          truncPolyPiece (ZMod 2) (2 * k + 2) 0 := by
        rw [truncPolyPiece, if_pos (by omega), pow_zero]
        exact Submodule.subset_span (Set.mem_singleton _)
      have hmem := prod_take_mem (truncPolyPiece (ZMod 2) (2 * k + 2)) h1_f2
        (truncPolyPiece_mul (ZMod 2) (2 * k + 2)) d a ha r (le_refl r)
      rw [List.take_of_length_le (by simp)] at hmem
      have hsum_ge : 2 * k + 2 ≤ ∑ i : Fin r with i.1 < r, d i := by
        calc
          2 * k + 2 ≤ r := hge
          _ = ∑ _ : Fin r, 1 := by simp
          _ = ∑ i : Fin r with i.1 < r, 1 := by
            congr 1; ext i; simp [i.2]
          _ ≤ ∑ i : Fin r with i.1 < r, d i :=
            Finset.sum_le_sum (fun i _ => hdpos i)
      rw [truncPolyPiece, if_neg (by omega), Submodule.mem_bot] at hmem
      exact hprod hmem
    · apply le_sSup
      refine ⟨2 * k + 1, rfl, fun _ => 1, fun _ => shiftMat (ZMod 2) (2 * k + 2) ^ 1,
        fun _ => Nat.zero_lt_one, ?_, ?_⟩
      · intro _
        rw [truncPolyPiece, if_pos (by omega : 1 < 2 * k + 2)]
        exact Submodule.subset_span (Set.mem_singleton _)
      · rw [List.ofFn_const, List.prod_replicate, pow_one]
        exact shiftMat_pow_ne_zero (R := ZMod 2) (m := 2 * k + 2) (d := 2 * k + 1) (by omega)
  refine ⟨h1, hmul, hbetti, hcl_rat, hcl_f2, ?_⟩
  intro X _ _ vanish hvan hvmul huniv
  have hls := part2 X (ZMod 2) _ (truncPolyPiece (ZMod 2) (2 * k + 2)) vanish hvan hvmul huniv
  rw [hcl_f2] at hls
  exact le_trans (by norm_cast) hls

end OMA.S_mo_313067_Proof

theorem OMA.solution : type_of% @OMA.S_mo_313067.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k _ A _ _ 𝒜 N h1 hmul htop hfin hne
    exact OMA.S_mo_313067_Proof.part1 k A 𝒜 N h1 hmul htop hfin hne
  · intro X _ _ R _ A _ _ 𝒜 vanish hvan hmul huniv
    exact OMA.S_mo_313067_Proof.part2 X R A 𝒜 vanish hvan hmul huniv
  · intro n
    exact OMA.S_mo_313067_Proof.part3 n
  · intro g hg
    exact OMA.S_mo_313067_Proof.part4 g hg
  · intro k
    exact OMA.S_mo_313067_Proof.part5 k

import OMAStatements.S_mo_401542
import Mathlib
-- Credit: @pankajarm

namespace OMA.X401542

open OMA.S_mo_401542

lemma cd_mul {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (conj : A →ₗ[ℝ] A)
    (p q : A × A) : (cdDouble 𝒜 conj).mul p q =
      (𝒜.mul p.1 q.1 - 𝒜.mul (conj q.2) p.2, 𝒜.mul q.2 p.1 + 𝒜.mul p.2 (conj q.1)) := rfl

lemma cdConj_ap {A : Type*} [AddCommGroup A] [Module ℝ A] (conj : A →ₗ[ℝ] A) (p : A × A) :
    cdConj conj p = (conj p.1, -p.2) := rfl

lemma algR_mul (x y : ℝ) : algR.mul x y = x * y := rfl

lemma conjR_ap (x : ℝ) : conjR x = x := rfl

lemma cdNorm_nonneg {A : Type*} (N : A → ℝ) (hN : ∀ a, 0 ≤ N a) (p : A × A) :
    0 ≤ cdNormSq N p := add_nonneg (hN _) (hN _)

lemma cdNorm_zero {A : Type*} [Zero A] (N : A → ℝ) (hN : ∀ a, 0 ≤ N a)
    (hz : ∀ a, N a = 0 → a = 0) (p : A × A) (h : cdNormSq N p = 0) : p = 0 := by
  unfold cdNormSq at h
  have h1 : N p.1 = 0 := by linarith [hN p.1, hN p.2]
  have h2 : N p.2 = 0 := by linarith [hN p.1, hN p.2]
  exact Prod.ext (hz _ h1) (hz _ h2)

lemma nR_nonneg (x : ℝ) : 0 ≤ normSqR x := sq_nonneg x
lemma nR_zero (x : ℝ) (h : normSqR x = 0) : x = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
lemma nC_nonneg (x : ℝ × ℝ) : 0 ≤ normSqC x := cdNorm_nonneg _ nR_nonneg x
lemma nC_zero (x : ℝ × ℝ) (h : normSqC x = 0) : x = 0 := cdNorm_zero _ nR_nonneg nR_zero x h
lemma nH_nonneg (x) : 0 ≤ normSqH x := cdNorm_nonneg _ nC_nonneg x
lemma nH_zero (x) (h : normSqH x = 0) : x = 0 := cdNorm_zero _ nC_nonneg nC_zero x h
lemma nO_nonneg (x) : 0 ≤ normSqO x := cdNorm_nonneg _ nH_nonneg x
lemma nO_zero (x) (h : normSqO x = 0) : x = 0 := cdNorm_zero _ nH_nonneg nH_zero x h

lemma div_of_norm {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (N : A → ℝ)
    (hmul : ∀ x y, N (𝒜.mul x y) = N x * N y) (hz : ∀ x, N x = 0 → x = 0) (h0 : N 0 = 0) :
    IsDivision 𝒜 := by
  intro x y hxy
  have := hmul x y
  rw [hxy, h0] at this
  rcases mul_eq_zero.mp this.symm with h | h
  · exact Or.inl (hz x h)
  · exact Or.inr (hz y h)

/-- unit is preserved by isomorphisms -/
lemma iso_unit {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (𝒜 : RealAlg A) (ℬ : RealAlg B) (f : A ≃ₗ[ℝ] B)
    (hf : ∀ x y : A, f (𝒜.mul x y) = ℬ.mul (f x) (f y)) (e : A) (he : HasUnit 𝒜 e) :
    HasUnit ℬ (f e) := by
  refine ⟨fun h => he.1 (f.injective (by rw [h, map_zero])), fun y => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := f.surjective y
    rw [← hf, he.2.1]
  · obtain ⟨x, rfl⟩ := f.surjective y
    rw [← hf, he.2.2]

lemma unit_unique {A : Type*} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e e' : A)
    (he : HasUnit 𝒜 e) (he' : HasUnit 𝒜 e') : e = e' := by
  have h1 := he.2.1 e'
  have h2 := he'.2.2 e
  rw [h2] at h1
  exact h1

lemma iso_symm_unit {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (𝒜 : RealAlg A) (ℬ : RealAlg B) (h : RealAlgIso 𝒜 ℬ) (e : B) (he : HasUnit ℬ e) :
    ∃ e', HasUnit 𝒜 e' := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f.symm e, iso_unit ℬ 𝒜 f.symm ?_ e he⟩
  intro x y
  apply f.injective
  rw [hf]; simp

lemma iso_alt {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (𝒜 : RealAlg A) (ℬ : RealAlg B) (h : RealAlgIso 𝒜 ℬ) (hB : IsAlternative ℬ) :
    IsAlternative 𝒜 := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun x y => f.injective ?_, fun x y => f.injective ?_⟩
  · rw [hf, hf, hf, hf, hB.1]
  · rw [hf, hf, hf, hf, hB.2]

lemma partR : HasUnit algR 1 ∧ IsDivision algR ∧ IsCommutative algR ∧ IsAssociative algR ∧
      IsAlternative algR ∧ (∀ x y, normSqR (algR.mul x y) = normSqR x * normSqR y) := by
  refine ⟨⟨one_ne_zero, fun x => ?_, fun x => ?_⟩, fun x y h => ?_, fun x y => ?_,
    fun x y z => ?_, ⟨fun x y => ?_, fun x y => ?_⟩, fun x y => ?_⟩ <;>
    simp only [algR_mul, normSqR] at * <;> try ring
  exact mul_eq_zero.mp h

lemma partC : HasUnit algC (1, 0) ∧ IsDivision algC ∧ IsCommutative algC ∧ IsAssociative algC ∧
      IsAlternative algC ∧ (∀ x y, normSqC (algC.mul x y) = normSqC x * normSqC y) := by
  have hn : ∀ x y, normSqC (algC.mul x y) = normSqC x * normSqC y := by
    intro x y
    simp only [algC, normSqC, cdNormSq, cd_mul, algR_mul, conjR_ap, normSqR]
    ring
  refine ⟨⟨by simp, fun x => ?_, fun x => ?_⟩, div_of_norm _ _ hn nC_zero (by simp [normSqC,
    cdNormSq, normSqR]), fun x y => ?_, fun x y z => ?_, ⟨fun x y => ?_, fun x y => ?_⟩, hn⟩ <;>
    ext <;> simp only [algC, cd_mul, algR_mul, conjR_ap] <;> ring

lemma partH : HasUnit algH ((1, 0), (0, 0)) ∧ IsDivision algH ∧ ¬ IsCommutative algH ∧
      IsAssociative algH ∧ IsAlternative algH ∧
      (∀ x y, normSqH (algH.mul x y) = normSqH x * normSqH y) := by
  have hn : ∀ x y, normSqH (algH.mul x y) = normSqH x * normSqH y := by
    intro x y
    simp only [algH, algC, conjC, normSqH, normSqC, cdNormSq, cd_mul, cdConj_ap, algR_mul,
      conjR_ap, normSqR, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add]
    ring
  refine ⟨⟨by simp, fun x => ?_, fun x => ?_⟩, div_of_norm _ _ hn nH_zero (by simp [normSqH,
    normSqC, cdNormSq, normSqR]), fun h => ?_, fun x y z => ?_,
    ⟨fun x y => ?_, fun x y => ?_⟩, hn⟩
  rotate_left 2
  · have := congrArg (fun p => p.2.2) (h ((0, 1), (0, 0)) ((0, 0), (1, 0)))
    simp [algH, algC, conjC, cd_mul, cdConj_ap, algR_mul, conjR_ap] at this
    norm_num at this
  all_goals
    ext <;> simp only [algH, algC, conjC, cd_mul, cdConj_ap, algR_mul, conjR_ap,
      Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] <;> ring

lemma partO : HasUnit algO (((1, 0), (0, 0)), ((0, 0), (0, 0))) ∧ IsDivision algO ∧
      ¬ IsAssociative algO ∧ IsAlternative algO ∧
      (∀ x y, normSqO (algO.mul x y) = normSqO x * normSqO y) := by
  have hn : ∀ x y, normSqO (algO.mul x y) = normSqO x * normSqO y := by
    intro x y
    simp only [algO, conjO, algH, conjH, algC, conjC, normSqO, normSqH, normSqC, cdNormSq,
      cd_mul, cdConj_ap, algR_mul, conjR_ap, normSqR, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub,
      Prod.snd_sub, Prod.fst_add, Prod.snd_add]
    ring
  refine ⟨⟨by simp, fun x => ?_, fun x => ?_⟩, div_of_norm _ _ hn nO_zero (by simp [normSqO,
    normSqH, normSqC, cdNormSq, normSqR]), fun h => ?_,
    ⟨fun x y => ?_, fun x y => ?_⟩, hn⟩
  rotate_left 2
  · have := congrArg (fun p => p.2.2.2) (h (((0, 1), (0, 0)), ((0, 0), (0, 0)))
      (((0, 0), (1, 0)), ((0, 0), (0, 0))) (((0, 0), (0, 0)), ((1, 0), (0, 0))))
    simp [algO, conjO, algH, conjH, algC, conjC, cd_mul, cdConj_ap, algR_mul, conjR_ap] at this
    norm_num at this
  all_goals
    ext <;> simp only [algO, conjO, algH, conjH, algC, conjC, cd_mul, cdConj_ap, algR_mul,
      conjR_ap, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add] <;> ring

lemma partS : ¬ IsDivision algS := by
  intro h
  have := h ((((0, 1), (0, 0)), ((0, 0), (0, 0))), (((0, 0), (1, 0)), ((0, 0), (0, 0))))
    ((((0, 0), (0, 0)), ((1, 0), (0, 0))), (((0, 0), (0, 0)), ((0, 0), (0, -1)))) (by
      ext <;> simp [algS, conjO, algO, conjO, algH, conjH, algC, conjC, cd_mul, cdConj_ap,
        algR_mul, conjR_ap])
  simp at this

section P2
variable {A : Type} [AddCommGroup A] [Module ℝ A]

lemma uniq2 (e v : A) (hb : ∀ x : A, ∃! p : ℝ × ℝ, x = p.1 • e + p.2 • v)
    (a b c d : ℝ) (h : a • e + b • v = c • e + d • v) : a = c ∧ b = d := by
  obtain ⟨p, -, hp⟩ := hb (a • e + b • v)
  have h1 := hp (a, b) rfl
  have h2 := hp (c, d) h
  rw [← h2] at h1
  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩

lemma part2 (𝒜 : RealAlg A) (e v : A) (he : HasUnit 𝒜 e) (hd : IsDivision 𝒜)
    (hb : ∀ x : A, ∃! p : ℝ × ℝ, x = p.1 • e + p.2 • v) : RealAlgIso 𝒜 algC := by
  obtain ⟨⟨n, t⟩, hvv, -⟩ := hb (𝒜.mul v v)
  simp only at hvv
  have hU := uniq2 e v hb
  have hdisc : t ^ 2 + 4 * n < 0 := by
    by_contra hc
    push_neg at hc
    set s := Real.sqrt (t ^ 2 + 4 * n) with hs
    have hss : s ^ 2 = t ^ 2 + 4 * n := Real.sq_sqrt hc
    have hprod : 𝒜.mul (v - ((t + s) / 2) • e) (v - ((t - s) / 2) • e) = 0 := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, he.2.1, he.2.2,
        hvv]
      have h1 : n + (t + s) / 2 * ((t - s) / 2) = 0 := by linear_combination -hss / 4
      have h2 : t - (t - s) / 2 - (t + s) / 2 = 0 := by ring
      calc _ = (n + (t + s) / 2 * ((t - s) / 2)) • e + (t - (t - s) / 2 - (t + s) / 2) • v := by
            module
        _ = 0 := by rw [h1, h2, zero_smul, zero_smul, add_zero]
    rcases hd _ _ hprod with h | h
    · have := (hU 0 1 ((t + s) / 2) 0 (by rw [sub_eq_zero] at h; rw [h]; simp)).2
      norm_num at this
    · have := (hU 0 1 ((t - s) / 2) 0 (by rw [sub_eq_zero] at h; rw [h]; simp)).2
      norm_num at this
  set s := Real.sqrt (-(t ^ 2 + 4 * n)) with hs
  have hss : s ^ 2 = -(t ^ 2 + 4 * n) := Real.sq_sqrt (by linarith)
  have hspos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hsne : s ≠ 0 := hspos.ne'
  set u : A := (2 / s) • v - (t / s) • e with hu
  have huu : 𝒜.mul u u = -e := by
    rw [hu]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, he.2.1, he.2.2,
      hvv]
    have h1 : (4 * n + t ^ 2) / s ^ 2 = -1 := by
      have hne : -(t ^ 2 + 4 * n) ≠ 0 := by linarith
      rw [hss, div_eq_iff hne]; ring
    have h2 : 4 * t / s ^ 2 - 2 * t / s ^ 2 - 2 * t / s ^ 2 = 0 := by ring
    calc _ = ((4 * n + t ^ 2) / s ^ 2) • e + (4 * t / s ^ 2 - 2 * t / s ^ 2 - 2 * t / s ^ 2) • v := by
          module
      _ = -e := by rw [h1, h2]; simp
  let g : (ℝ × ℝ) →ₗ[ℝ] A := (LinearMap.fst ℝ ℝ ℝ).smulRight e + (LinearMap.snd ℝ ℝ ℝ).smulRight u
  have hg : ∀ p : ℝ × ℝ, g p = p.1 • e + p.2 • u := fun p => rfl
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    rw [hg, hu] at hp
    have : (p.1 - p.2 * t / s) • e + (2 * p.2 / s) • v = (0 : ℝ) • e + (0 : ℝ) • v := by
      rw [zero_smul, zero_smul, add_zero, ← hp]; module
    obtain ⟨h1, h2⟩ := hU _ _ _ _ this
    have hp2 : p.2 = 0 := by
      field_simp at h2; linarith
    rw [hp2] at h1
    have hp1 : p.1 = 0 := by simpa using h1
    exact Prod.ext hp1 hp2
  have hsurj : Function.Surjective g := by
    intro x
    obtain ⟨⟨a, b⟩, hx, -⟩ := hb x
    refine ⟨(a + b * t / 2, b * s / 2), ?_⟩
    rw [hg, hu, hx]
    simp only
    have : (b * s / 2) • ((2 / s) • v - (t / s) • e) = b • v - (b * t / 2) • e := by
      rw [smul_sub, smul_smul, smul_smul]
      congr 2
      · field_simp
      · field_simp
    rw [this]
    module
  let E : (ℝ × ℝ) ≃ₗ[ℝ] A := LinearEquiv.ofBijective g ⟨hinj, hsurj⟩
  have hmul : ∀ p q : ℝ × ℝ, g (algC.mul p q) = 𝒜.mul (g p) (g q) := by
    intro p q
    rw [hg, hg, hg]
    simp only [algC, cd_mul, algR_mul, conjR_ap, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, he.2.1, he.2.2, huu]
    module
  refine ⟨E.symm, fun x y => ?_⟩
  apply E.injective
  rw [LinearEquiv.apply_symm_apply]
  change _ = g (algC.mul (E.symm x) (E.symm y))
  rw [hmul]
  change _ = 𝒜.mul (E (E.symm x)) (E (E.symm y))
  simp
end P2

lemma cc_mul (x y : ℝ × ℝ) :
    algCConj.mul x y = (x.1 * y.1 - x.2 * y.2, -(x.1 * y.2 + x.2 * y.1)) := rfl

lemma noUnitCC (e : ℝ × ℝ) : ¬ HasUnit algCConj e := by
  intro he
  have h1 := he.2.1 (1, 0)
  have h2 := he.2.1 (0, 1)
  simp only [cc_mul, Prod.ext_iff] at h1 h2
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  simp at h1a h1b h2a h2b
  linarith

lemma part3 : IsDivision algCConj ∧ IsCommutative algCConj ∧
      (∀ x y, normSqC (algCConj.mul x y) = normSqC x * normSqC y) ∧
      (∀ e, ¬ HasUnit algCConj e) ∧ ¬ RealAlgIso algCConj algC := by
  have hn : ∀ x y, normSqC (algCConj.mul x y) = normSqC x * normSqC y := by
    intro x y
    simp only [cc_mul, normSqC, cdNormSq, normSqR]
    ring
  refine ⟨div_of_norm _ _ hn nC_zero (by simp [normSqC, cdNormSq, normSqR]), fun x y => ?_,
    hn, noUnitCC, fun h => ?_⟩
  · ext <;> simp only [cc_mul] <;> ring
  · obtain ⟨e', he'⟩ := iso_symm_unit algCConj algC h (1, 0) partC.1
    exact noUnitCC e' he'

lemma hd_mul (lam : ℝ) (p q : ℝ × ℝ × ℝ × ℝ) : (algHDeform lam).mul p q =
    (p.1 * q.1 - (p.2.1 * q.2.1 + p.2.2.1 * q.2.2.1 + p.2.2.2 * q.2.2.2),
     p.1 * q.2.1 + q.1 * p.2.1 + lam * (p.2.2.1 * q.2.2.2 - p.2.2.2 * q.2.2.1),
     p.1 * q.2.2.1 + q.1 * p.2.2.1 + lam * (p.2.2.2 * q.2.1 - p.2.1 * q.2.2.2),
     p.1 * q.2.2.2 + q.1 * p.2.2.2 + lam * (p.2.1 * q.2.2.1 - p.2.2.1 * q.2.1)) := rfl

lemma sq4_zero (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]

lemma hdDiv (lam : ℝ) (hl : lam ≠ 0) : IsDivision (algHDeform lam) := by
  rintro ⟨a, u1, u2, u3⟩ ⟨b, v1, v2, v3⟩ hxy
  simp only [hd_mul, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hxy
  obtain ⟨h0, h1, h2, h3⟩ := hxy
  set C := (u2 * v3 - u3 * v2) ^ 2 + (u3 * v1 - u1 * v3) ^ 2 + (u1 * v2 - u2 * v1) ^ 2 with hCdef
  have hid : (a * b - (u1 * v1 + u2 * v2 + u3 * v3)) ^ 2 +
      (a * v1 + b * u1 + lam * (u2 * v3 - u3 * v2)) ^ 2 +
      (a * v2 + b * u2 + lam * (u3 * v1 - u1 * v3)) ^ 2 +
      (a * v3 + b * u3 + lam * (u1 * v2 - u2 * v1)) ^ 2 =
      a ^ 2 * b ^ 2 + a ^ 2 * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) + b ^ 2 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) +
        (u1 * v1 + u2 * v2 + u3 * v3) ^ 2 + lam ^ 2 * C := by
    rw [hCdef]; ring
  rw [h0, h1, h2, h3] at hid
  have hC0 : 0 ≤ C := by positivity
  have hlC : lam ^ 2 * C = 0 := by
    have : 0 ≤ lam ^ 2 * C := by positivity
    nlinarith [sq_nonneg (a * b), sq_nonneg a, sq_nonneg b,
      mul_nonneg (sq_nonneg a) (by positivity : (0 : ℝ) ≤ v1 ^ 2 + v2 ^ 2 + v3 ^ 2),
      mul_nonneg (sq_nonneg b) (by positivity : (0 : ℝ) ≤ u1 ^ 2 + u2 ^ 2 + u3 ^ 2),
      sq_nonneg (u1 * v1 + u2 * v2 + u3 * v3)]
  have hC : C = 0 := by
    rcases mul_eq_zero.mp hlC with h | h
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h) hl
    · exact h
  have hL : (a ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * (b ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2) =
      (a * b - (u1 * v1 + u2 * v2 + u3 * v3)) ^ 2 +
      (a * v1 + b * u1 + lam * (u2 * v3 - u3 * v2)) ^ 2 +
      (a * v2 + b * u2 + lam * (u3 * v1 - u1 * v3)) ^ 2 +
      (a * v3 + b * u3 + lam * (u1 * v2 - u2 * v1)) ^ 2 + (1 - lam ^ 2) * C := by
    rw [hCdef]; ring
  rw [h0, h1, h2, h3, hC] at hL
  have : (a ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * (b ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2) = 0 := by
    rw [hL]; ring
  rcases mul_eq_zero.mp this with h | h
  · obtain ⟨r1, r2, r3, r4⟩ := sq4_zero _ _ _ _ h
    left; subst r1 r2 r3 r4; rfl
  · obtain ⟨r1, r2, r3, r4⟩ := sq4_zero _ _ _ _ h
    right; subst r1 r2 r3 r4; rfl

lemma hdQ (lam : ℝ) (X Y : ℝ × ℝ × ℝ × ℝ)
    (hX : (algHDeform lam).mul X X = (-1, 0, 0, 0))
    (hY : (algHDeform lam).mul Y Y = (-1, 0, 0, 0))
    (hXY : (algHDeform lam).mul X Y + (algHDeform lam).mul Y X = 0) :
    ((algHDeform lam).mul ((algHDeform lam).mul X Y) ((algHDeform lam).mul X Y)).1 =
      -lam ^ 2 := by
  obtain ⟨a, u1, u2, u3⟩ := X
  obtain ⟨b, v1, v2, v3⟩ := Y
  simp only [hd_mul, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero,
    Prod.snd_zero] at hX hY hXY ⊢
  obtain ⟨hX0, hX1, hX2, hX3⟩ := hX
  obtain ⟨hY0, hY1, hY2, hY3⟩ := hY
  obtain ⟨hD, -, -, -⟩ := hXY
  have ha1 : a * u1 = 0 := by linear_combination hX1 / 2
  have ha2 : a * u2 = 0 := by linear_combination hX2 / 2
  have ha3 : a * u3 = 0 := by linear_combination hX3 / 2
  have hb1 : b * v1 = 0 := by linear_combination hY1 / 2
  have hb2 : b * v2 = 0 := by linear_combination hY2 / 2
  have hb3 : b * v3 = 0 := by linear_combination hY3 / 2
  have ha : a * (a ^ 2 + 1) = 0 := by
    linear_combination a * hX0 + u1 * ha1 + u2 * ha2 + u3 * ha3
  have hb : b * (b ^ 2 + 1) = 0 := by
    linear_combination b * hY0 + v1 * hb1 + v2 * hb2 + v3 * hb3
  have ha0 : a = 0 := by
    rcases mul_eq_zero.mp ha with h | h
    · exact h
    · nlinarith [sq_nonneg a]
  have hb0 : b = 0 := by
    rcases mul_eq_zero.mp hb with h | h
    · exact h
    · nlinarith [sq_nonneg b]
  subst ha0 hb0
  have hU : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = 1 := by linear_combination -hX0
  have hV : v1 ^ 2 + v2 ^ 2 + v3 ^ 2 = 1 := by linear_combination -hY0
  have hD' : u1 * v1 + u2 * v2 + u3 * v3 = 0 := by linear_combination -hD / 2
  linear_combination (1 + lam ^ 2) * (u1 * v1 + u2 * v2 + u3 * v3) * hD' +
    (-lam ^ 2 * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2)) * hU + (-lam ^ 2) * hV

lemma hdUnit (lam : ℝ) : HasUnit (algHDeform lam) (1, 0, 0, 0) := by
  refine ⟨by simp, fun x => ?_, fun x => ?_⟩ <;>
    ext <;> simp only [hd_mul] <;> ring

lemma hdNotAlt (lam : ℝ) (h1 : lam ≠ 1) (h2 : lam ≠ -1) : ¬ IsAlternative (algHDeform lam) := by
  intro h
  have := congrArg (fun p => p.2.2.1) (h.1 (0, 1, 0, 0) (0, 0, 1, 0))
  simp only [hd_mul] at this
  norm_num at this
  have h3 : (lam - 1) * (lam + 1) = 0 := by linear_combination -this
  rcases mul_eq_zero.mp h3 with h | h
  · exact h1 (by linarith)
  · exact h2 (by linarith)

lemma part4 : (∀ lam : ℝ, lam ≠ 0 →
      HasUnit (algHDeform lam) (1, 0, 0, 0) ∧
      IsDivision (algHDeform lam) ∧
      IsQuadratic (algHDeform lam) (1, 0, 0, 0) ∧
      IsFlexible (algHDeform lam)) ∧
     RealAlgIso (algHDeform 1) algH ∧
     (∀ lam : ℝ, lam ≠ 1 → lam ≠ -1 →
      ¬ IsAlternative (algHDeform lam) ∧ ¬ RealAlgIso (algHDeform lam) algH) ∧
     (∀ lam1 lam2 : ℝ, 0 < lam1 → 0 < lam2 → lam1 ≠ lam2 →
      ¬ RealAlgIso (algHDeform lam1) (algHDeform lam2)) := by
  refine ⟨fun lam hl => ⟨hdUnit lam, hdDiv lam hl, fun x => ?_, fun x y => ?_⟩, ?_,
    fun lam h1 h2 => ⟨hdNotAlt lam h1 h2, fun h => hdNotAlt lam h1 h2
      (iso_alt _ _ h partH.2.2.2.2.1)⟩, ?_⟩
  · refine ⟨2 * x.1, -(x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2), ?_⟩
    ext <;> simp only [hd_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] <;> ring
  · ext <;> simp only [hd_mul] <;> ring
  · let f : (ℝ × ℝ × ℝ × ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
      { toFun := fun x => ((x.1, x.2.1), (x.2.2.1, x.2.2.2))
        invFun := fun y => (y.1.1, y.1.2, y.2.1, y.2.2)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine ⟨f, fun x y => ?_⟩
    ext <;> simp only [f, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hd_mul, algH,
      algC, conjC, cd_mul, cdConj_ap, algR_mul, conjR_ap, Prod.fst_neg, Prod.snd_neg,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] <;> ring
  · intro l1 l2 hl1 hl2 hne ⟨f, hf⟩
    have hfe : f (1, 0, 0, 0) = (1, 0, 0, 0) :=
      unit_unique _ _ _ (iso_unit _ _ f hf _ (hdUnit l1)) (hdUnit l2)
    have hi : (algHDeform l1).mul (0, 1, 0, 0) (0, 1, 0, 0) = -(1, 0, 0, 0) := by
      ext <;> simp [hd_mul]
    have hj : (algHDeform l1).mul (0, 0, 1, 0) (0, 0, 1, 0) = -(1, 0, 0, 0) := by
      ext <;> simp [hd_mul]
    have hij : (algHDeform l1).mul (0, 1, 0, 0) (0, 0, 1, 0) +
        (algHDeform l1).mul (0, 0, 1, 0) (0, 1, 0, 0) = 0 := by
      ext <;> simp [hd_mul]
    have hk : (algHDeform l1).mul ((algHDeform l1).mul (0, 1, 0, 0) (0, 0, 1, 0))
        ((algHDeform l1).mul (0, 1, 0, 0) (0, 0, 1, 0)) = (-l1 ^ 2) • (1, 0, 0, 0) := by
      ext <;> simp [hd_mul] <;> ring
    have hX : (algHDeform l2).mul (f (0, 1, 0, 0)) (f (0, 1, 0, 0)) = (-1, 0, 0, 0) := by
      rw [← hf, hi, map_neg, hfe]; simp
    have hY : (algHDeform l2).mul (f (0, 0, 1, 0)) (f (0, 0, 1, 0)) = (-1, 0, 0, 0) := by
      rw [← hf, hj, map_neg, hfe]; simp
    have hXY : (algHDeform l2).mul (f (0, 1, 0, 0)) (f (0, 0, 1, 0)) +
        (algHDeform l2).mul (f (0, 0, 1, 0)) (f (0, 1, 0, 0)) = 0 := by
      rw [← hf, ← hf, ← map_add, hij, map_zero]
    have hQ := hdQ l2 _ _ hX hY hXY
    rw [← hf, ← hf, hk, map_smul, hfe] at hQ
    simp at hQ
    have : (l1 - l2) * (l1 + l2) = 0 := by linear_combination hQ
    rcases mul_eq_zero.mp this with h | h
    · exact hne (by linarith)
    · linarith

section P5
variable {A : Type} [AddCommGroup A] [Module ℝ A] {𝒜 : RealAlg A} {e : A}

lemma sq_pos_line (he : HasUnit 𝒜 e) (hd : IsDivision 𝒜) (w : A) (c : ℝ) (hc : 0 < c)
    (hw : 𝒜.mul w w = c • e) : ∃ r : ℝ, w = r • e := by
  set s := Real.sqrt c
  have hss : s ^ 2 = c := Real.sq_sqrt hc.le
  have hprod : 𝒜.mul (w - s • e) (w + s • e) = 0 := by
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, he.2.1, he.2.2, hw]
    calc _ = (c - s ^ 2) • e := by module
      _ = 0 := by rw [hss, sub_self, zero_smul]
  rcases hd _ _ hprod with h | h
  · exact ⟨s, sub_eq_zero.mp h⟩
  · exact ⟨-s, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h⟩

lemma reduce (he : HasUnit 𝒜 e) (hq : IsQuadratic 𝒜 e) (x : A) :
    ∃ t c : ℝ, 𝒜.mul (x - t • e) (x - t • e) = c • e := by
  obtain ⟨T, N, hx⟩ := hq x
  refine ⟨T / 2, N + T ^ 2 / 4, ?_⟩
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, he.2.1, he.2.2, hx]
  module

lemma line_or_imag (he : HasUnit 𝒜 e) (hd : IsDivision 𝒜) (hq : IsQuadratic 𝒜 e) (x : A) :
    (∃ r : ℝ, x = r • e) ∨ ∃ t c : ℝ, c < 0 ∧ 𝒜.mul (x - t • e) (x - t • e) = c • e := by
  obtain ⟨t, c, h⟩ := reduce he hq x
  rcases lt_trichotomy c 0 with hc | hc | hc
  · exact Or.inr ⟨t, c, hc, h⟩
  · left
    rw [hc, zero_smul] at h
    rcases hd _ _ h with h' | h' <;> exact ⟨t, sub_eq_zero.mp h'⟩
  · left
    obtain ⟨r, hr⟩ := sq_pos_line he hd _ c hc h
    exact ⟨r + t, by rw [add_smul, ← hr]; abel⟩

lemma normalize (w : A) (c : ℝ) (hc : c < 0) (hw : 𝒜.mul w w = c • e) :
    𝒜.mul ((1 / Real.sqrt (-c)) • w) ((1 / Real.sqrt (-c)) • w) = -e := by
  have hss : Real.sqrt (-c) ^ 2 = -c := Real.sq_sqrt (by linarith)
  have hsne : Real.sqrt (-c) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  simp only [map_smul, LinearMap.smul_apply, hw, smul_smul]
  have : 1 / Real.sqrt (-c) * (1 / Real.sqrt (-c) * c) = -1 := by
    field_simp
    linarith
  rw [this]; simp

lemma ne_zero_of_sq (he : HasUnit 𝒜 e) {i : A} (hi : 𝒜.mul i i = -e) : i ≠ 0 := by
  intro h
  simp only [h, map_zero, LinearMap.zero_apply] at hi
  exact he.1 (neg_eq_zero.mp hi.symm)

lemma commute_mem (he : HasUnit 𝒜 e) (hd : IsDivision 𝒜) (hA : IsAssociative 𝒜)
    (hq : IsQuadratic 𝒜 e) {i : A} (hi : 𝒜.mul i i = -e) (z : A)
    (hz : 𝒜.mul i z = 𝒜.mul z i) : ∃ a b : ℝ, z = a • e + b • i := by
  rcases line_or_imag he hd hq z with ⟨r, hr⟩ | ⟨t, c, hc, hw⟩
  · exact ⟨r, 0, by simp [hr]⟩
  set w := z - t • e with hwdef
  have hcw : 𝒜.mul i w = 𝒜.mul w i := by
    rw [hwdef]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, he.2.1, he.2.2, hz]
  have hy : 𝒜.mul (𝒜.mul i w) (𝒜.mul i w) = (-c) • e := by
    rw [hA, hcw, ← hA w w i, hw]
    simp only [map_smul, LinearMap.smul_apply, he.2.1, hi, smul_neg, neg_smul]
  obtain ⟨r, hr⟩ := sq_pos_line he hd _ (-c) (by linarith) hy
  have hw' : w = -(r • i) := by
    have h1 : 𝒜.mul i (𝒜.mul i w) = -w := by
      rw [← hA, hi, map_neg, LinearMap.neg_apply, he.2.1]
    rw [hr, map_smul, he.2.2] at h1
    rw [h1, neg_neg]
  refine ⟨t, -r, ?_⟩
  have : z = w + t • e := by rw [hwdef]; abel
  rw [this, hw']
  module

lemma anti_sq (he : HasUnit 𝒜 e) (hd : IsDivision 𝒜) (hA : IsAssociative 𝒜)
    (hq : IsQuadratic 𝒜 e) {i : A} (hi : 𝒜.mul i i = -e) (w : A) (hw0 : w ≠ 0)
    (hw : 𝒜.mul i w = -(𝒜.mul w i)) : ∃ c : ℝ, c < 0 ∧ 𝒜.mul w w = c • e := by
  have hi0 := ne_zero_of_sq he hi
  have hcomm : 𝒜.mul i (𝒜.mul w w) = 𝒜.mul (𝒜.mul w w) i := by
    rw [← hA, hw, map_neg, LinearMap.neg_apply, hA, hw, map_neg, neg_neg, hA]
  obtain ⟨a, b, hab⟩ := commute_mem he hd hA hq hi _ hcomm
  have hb : b = 0 := by
    have h1 := hA w w w
    rw [hab] at h1
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, he.2.1,
      he.2.2, hw] at h1
    have h2 : (2 * b) • 𝒜.mul w i = 0 := by
      calc _ = (a • w + b • 𝒜.mul w i) - (a • w + b • -𝒜.mul w i) := by module
        _ = 0 := by rw [h1, sub_self]
    rcases smul_eq_zero.mp h2 with h | h
    · linarith
    · rcases hd _ _ h with h' | h'
      · exact absurd h' hw0
      · exact absurd h' hi0
  rw [hb, zero_smul, add_zero] at hab
  rcases lt_trichotomy a 0 with ha | ha | ha
  · exact ⟨a, ha, hab⟩
  · rw [ha, zero_smul] at hab
    rcases hd _ _ hab with h | h <;> exact absurd h hw0
  · obtain ⟨r, hr⟩ := sq_pos_line he hd _ a ha hab
    rw [hr, map_smul, he.2.2, map_smul, LinearMap.smul_apply, he.2.1] at hw
    have : (2 * r) • i = 0 := by
      calc _ = r • i - -(r • i) := by module
        _ = 0 := by rw [← hw, sub_self]
    rcases smul_eq_zero.mp this with h | h
    · exact absurd (by rw [hr, show r = 0 by linarith, zero_smul]) hw0
    · exact absurd h hi0

lemma indep2 (he : HasUnit 𝒜 e) {i : A} (hi : 𝒜.mul i i = -e) (a b : ℝ)
    (h : a • e + b • i = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · rw [hb, zero_smul, add_zero] at h
    rcases smul_eq_zero.mp h with h' | h'
    · exact ⟨h', hb⟩
    · exact absurd h' he.1
  · exfalso
    have hi' : i = (-a / b) • e := by
      have : b • i = -(a • e) := eq_neg_of_add_eq_zero_right h
      calc i = (1 / b) • (b • i) := by rw [smul_smul]; field_simp; simp
        _ = (-a / b) • e := by rw [this]; module
    simp only [hi', map_smul, LinearMap.smul_apply, he.2.2, he.2.1, smul_smul] at hi
    have : ((-a / b) * (-a / b) + 1) • e = 0 := by
      rw [add_smul, hi, one_smul, neg_add_cancel]
    rcases smul_eq_zero.mp this with h' | h'
    · nlinarith [sq_nonneg (-a / b)]
    · exact he.1 h'

end P5

section P5b
variable {A : Type} [AddCommGroup A] [Module ℝ A] {𝒜 : RealAlg A} {e : A}

lemma iso_of_bij {B : Type*} [AddCommGroup B] [Module ℝ B] (ℬ : RealAlg B) (g : B →ₗ[ℝ] A)
    (hinj : Function.Injective g) (hsurj : Function.Surjective g)
    (hmul : ∀ p q, g (ℬ.mul p q) = 𝒜.mul (g p) (g q)) : RealAlgIso 𝒜 ℬ := by
  let E : B ≃ₗ[ℝ] A := LinearEquiv.ofBijective g ⟨hinj, hsurj⟩
  refine ⟨E.symm, fun x y => ?_⟩
  apply E.injective
  rw [LinearEquiv.apply_symm_apply]
  change _ = g (ℬ.mul (E.symm x) (E.symm y))
  rw [hmul]
  change _ = 𝒜.mul (E (E.symm x)) (E (E.symm y))
  simp

lemma isoR (he : HasUnit 𝒜 e) (h1 : ∀ x : A, ∃ r : ℝ, x = r • e) : RealAlgIso 𝒜 algR := by
  refine iso_of_bij algR (LinearMap.toSpanSingleton ℝ A e) ?_ ?_ ?_
  · intro r s h
    simp only [LinearMap.toSpanSingleton_apply] at h
    have : (r - s) • e = 0 := by rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.mp this with h' | h'
    · linarith
    · exact absurd h' he.1
  · intro x
    obtain ⟨r, hr⟩ := h1 x
    exact ⟨r, by simp [hr]⟩
  · intro p q
    simp only [LinearMap.toSpanSingleton_apply, algR_mul, map_smul, LinearMap.smul_apply,
      he.2.1, smul_smul, mul_comm]

lemma isoC (he : HasUnit 𝒜 e) {i : A} (hi : 𝒜.mul i i = -e)
    (h2 : ∀ z : A, ∃ a b : ℝ, z = a • e + b • i) : RealAlgIso 𝒜 algC := by
  let g : (ℝ × ℝ) →ₗ[ℝ] A :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight e + (LinearMap.snd ℝ ℝ ℝ).smulRight i
  have hg : ∀ p : ℝ × ℝ, g p = p.1 • e + p.2 • i := fun p => rfl
  refine iso_of_bij algC g ?_ ?_ ?_
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    rw [hg] at hp
    obtain ⟨h1, h2⟩ := indep2 he hi _ _ hp
    exact Prod.ext h1 h2
  · intro z
    obtain ⟨a, b, h⟩ := h2 z
    exact ⟨(a, b), by rw [hg, h]⟩
  · intro p q
    rw [hg, hg, hg]
    simp only [algC, cd_mul, algR_mul, conjR_ap, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, he.2.1, he.2.2, hi]
    module

lemma decomp (he : HasUnit 𝒜 e) (hA : IsAssociative 𝒜) {i : A} (hi : 𝒜.mul i i = -e)
    (z : A) : ∃ p q : A, z = p + q ∧ 𝒜.mul i p = 𝒜.mul p i ∧ 𝒜.mul i q = -(𝒜.mul q i) := by
  have hL : ∀ x, 𝒜.mul i (𝒜.mul i x) = -x := by
    intro x; rw [← hA, hi, map_neg, LinearMap.neg_apply, he.2.1]
  have hR : ∀ x, 𝒜.mul (𝒜.mul x i) i = -x := by
    intro x; rw [hA, hi, map_neg, he.2.2]
  have hM : 𝒜.mul (𝒜.mul i (𝒜.mul z i)) i = -(𝒜.mul i z) := by
    rw [hA, hR, map_neg]
  refine ⟨(1 / 2 : ℝ) • (z - 𝒜.mul i (𝒜.mul z i)), (1 / 2 : ℝ) • (z + 𝒜.mul i (𝒜.mul z i)),
    by module, ?_, ?_⟩
  · simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, hL, hM]
    module
  · simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, hL, hM]
    module

lemma isoH (he : HasUnit 𝒜 e) (hd : IsDivision 𝒜) (hA : IsAssociative 𝒜)
    (hq : IsQuadratic 𝒜 e) {i j : A} (hi : 𝒜.mul i i = -e) (hj : 𝒜.mul j j = -e)
    (hanti : 𝒜.mul j i = -(𝒜.mul i j)) : RealAlgIso 𝒜 algH := by
  set k := 𝒜.mul i j with hkdef
  have hjk : 𝒜.mul j k = i := by
    rw [hkdef, ← hA, hanti, map_neg, LinearMap.neg_apply, hA, hj, map_neg, he.2.2, neg_neg]
  have hkj : 𝒜.mul k j = -i := by
    rw [hkdef, hA, hj, map_neg, he.2.2]
  have hik : 𝒜.mul i k = -j := by
    rw [hkdef, ← hA, hi, map_neg, LinearMap.neg_apply, he.2.1]
  have hki : 𝒜.mul k i = j := by
    rw [hkdef, hA, hanti, map_neg, hik, neg_neg]
  have hkk : 𝒜.mul k k = -e := by
    conv_lhs => rw [hkdef]
    rw [hA, ← hkdef, hjk, hi]
  have hi0 := ne_zero_of_sq he hi
  -- spanning
  have hspan : ∀ z : A, ∃ a b c d : ℝ, z = a • e + b • i + c • j + d • k := by
    intro z
    obtain ⟨p, q, hz, hp, hqa⟩ := decomp he hA hi z
    obtain ⟨a, b, hab⟩ := commute_mem he hd hA hq hi p hp
    have hcq : 𝒜.mul i (𝒜.mul q j) = 𝒜.mul (𝒜.mul q j) i := by
      rw [← hA, hqa, map_neg, LinearMap.neg_apply, hA, hA, ← hkdef]
      rw [show k = -(𝒜.mul j i) by rw [hanti, neg_neg]]
      rw [map_neg, neg_neg]
    obtain ⟨c, d, hcd⟩ := commute_mem he hd hA hq hi _ hcq
    have hqq : q = -(𝒜.mul (𝒜.mul q j) j) := by
      rw [hA, hj, map_neg, he.2.2, neg_neg]
    rw [hcd] at hqq
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, he.2.1,
      ← hkdef] at hqq
    refine ⟨a, b, -c, -d, ?_⟩
    rw [hz, hab, hqq]
    module
  let g : ((ℝ × ℝ) × (ℝ × ℝ)) →ₗ[ℝ] A :=
    { toFun := fun p => p.1.1 • e + p.1.2 • i + p.2.1 • j + p.2.2 • k
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add]
        module
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
        module }
  have hg : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), g p = p.1.1 • e + p.1.2 • i + p.2.1 • j + p.2.2 • k :=
    fun p => rfl
  refine iso_of_bij algH g ?_ ?_ ?_
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
    rw [hg] at hp
    simp only at hp
    have h1 : 𝒜.mul i (a • e + b • i + c • j + d • k) -
        𝒜.mul (a • e + b • i + c • j + d • k) i = 0 := by rw [hp]; simp
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, he.2.1, he.2.2,
      hi, hik, hki, hanti, ← hkdef] at h1
    have h1' : (2 * c) • k - (2 * d) • j = 0 := by rw [← h1]; module
    have h2 : 𝒜.mul ((2 * c) • k - (2 * d) • j) j = 0 := by
      rw [h1', map_zero, LinearMap.zero_apply]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hkj, hj] at h2
    have h3 : (2 * d) • e + (-(2 * c)) • i = 0 := by rw [← h2]; module
    obtain ⟨hd0, hc0⟩ := indep2 he hi _ _ h3
    have hd' : d = 0 := by linarith
    have hc' : c = 0 := by linarith
    rw [hd', hc', zero_smul, zero_smul, add_zero, add_zero] at hp
    obtain ⟨ha', hb'⟩ := indep2 he hi _ _ hp
    rw [ha', hb', hc', hd']
    rfl
  · intro z
    obtain ⟨a, b, c, d, h⟩ := hspan z
    exact ⟨((a, b), (c, d)), by rw [hg, h]⟩
  · intro p q
    rw [hg, hg, hg]
    simp only [algH, algC, conjC, cd_mul, cdConj_ap, algR_mul, conjR_ap, Prod.fst_neg,
      Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, he.2.1, he.2.2, hi, hj, hkk, hanti, hjk, hkj,
      hik, hki, ← hkdef]
    module

lemma part5 (𝒜 : RealAlg A) (e : A)
    (he : HasUnit 𝒜 e) (hd : IsDivision 𝒜) (hA : IsAssociative 𝒜) (hq : IsQuadratic 𝒜 e) :
    RealAlgIso 𝒜 algR ∨ RealAlgIso 𝒜 algC ∨ RealAlgIso 𝒜 algH := by
  by_cases h1 : ∀ x : A, ∃ r : ℝ, x = r • e
  · exact Or.inl (isoR he h1)
  push_neg at h1
  obtain ⟨x, hx⟩ := h1
  rcases line_or_imag he hd hq x with ⟨r, hr⟩ | ⟨t, c, hc, hw⟩
  · exact absurd hr (hx r)
  obtain ⟨i, hi⟩ : ∃ i, 𝒜.mul i i = -e := ⟨_, normalize _ c hc hw⟩
  by_cases h2 : ∀ z : A, ∃ a b : ℝ, z = a • e + b • i
  · exact Or.inr (Or.inl (isoC he hi h2))
  push_neg at h2
  obtain ⟨z, hz⟩ := h2
  obtain ⟨p, q, hzpq, hp, hqa⟩ := decomp he hA hi z
  have hq0 : q ≠ 0 := by
    intro h0
    obtain ⟨a, b, hab⟩ := commute_mem he hd hA hq hi p hp
    exact hz a b (by rw [hzpq, h0, add_zero, hab])
  obtain ⟨c', hc', hqq⟩ := anti_sq he hd hA hq hi q hq0 hqa
  obtain ⟨j, hj, hanti⟩ : ∃ j, 𝒜.mul j j = -e ∧ 𝒜.mul j i = -(𝒜.mul i j) :=
    ⟨_, normalize _ c' hc' hqq, by simp only [map_smul, LinearMap.smul_apply, hqa, smul_neg, neg_neg]⟩
  exact Or.inr (Or.inr (isoH he hd hA hq hi hj hanti))

end P5b

end OMA.X401542

theorem OMA.solution : type_of% @OMA.S_mo_401542.main :=
  ⟨OMA.X401542.partR, OMA.X401542.partC, OMA.X401542.partH, OMA.X401542.partO,
    OMA.X401542.partS, fun _ _ _ 𝒜 e v he hd hb => OMA.X401542.part2 𝒜 e v he hd hb,
    OMA.X401542.part3, OMA.X401542.part4,
    fun _ _ _ 𝒜 e he hd hA hq => OMA.X401542.part5 𝒜 e he hd hA hq⟩

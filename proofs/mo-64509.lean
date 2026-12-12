import OMAStatements.S_mo_64509
import Mathlib

namespace OMA.W2653
open CategoryTheory CategoryTheory.Limits OMA.S_mo_64509

lemma arg_aux (d r : ℝ) (hr : 0 < r) :
    Complex.arg ((-d : ℂ) + (r : ℂ) * Complex.I) =
      Real.pi / 2 + Real.arctan (d / r) := by
  set θ := Real.pi / 2 + Real.arctan (d / r)
  set s := Real.sqrt (d ^ 2 + r ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (1 + (d / r) ^ 2) = s / r := by
    calc Real.sqrt (1 + (d / r) ^ 2)
        = Real.sqrt ((d ^ 2 + r ^ 2) / r ^ 2) := by
            congr 1; field_simp; ring
      _ = s / r := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_sq hr.le]
  have hcos : Real.cos θ = -d / s := by
    simp only [θ, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul,
      zero_sub, Real.sin_arctan, hsq]
    field_simp
  have hsin : Real.sin θ = r / s := by
    simp only [θ, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, one_mul, zero_mul,
      add_zero, Real.cos_arctan, hsq]
    field_simp
  have hz : (-d : ℂ) + (r : ℂ) * Complex.I =
      (s : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simp [hcos, mul_div_cancel₀ _ hs.ne']
    · simp [hsin, mul_div_cancel₀ _ hs.ne']
  have hmem : θ ∈ Set.Ioc (-Real.pi) Real.pi := by
    have ha := Real.neg_pi_div_two_lt_arctan (d / r)
    have hb := Real.arctan_lt_pi_div_two (d / r)
    dsimp only [θ]
    constructor <;> linarith [Real.pi_pos]
  rw [hz, Complex.arg_real_mul _ hs, Complex.arg_cos_add_sin_mul_I hmem]

lemma argZ (x : ClassPair) (hx : 0 < x.1) :
    (Z x).arg = Real.pi / 2 + Real.arctan (slope x) := by
  have h : Z x = (-((x.2 : ℝ)) : ℂ) + (((x.1 : ℝ)) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Z]
  rw [h, arg_aux _ _ (by exact_mod_cast hx)]
  rfl

lemma lt_iff (x y : ClassPair) (hx : 0 < x.1) (hy : 0 < y.1) :
    (slope x < slope y ↔ (Z x).arg < (Z y).arg) := by
  rw [argZ x hx, argZ y hy, add_lt_add_iff_left]
  exact Real.arctan_strictMono.lt_iff_lt.symm

lemma le_iff (x y : ClassPair) (hx : 0 < x.1) (hy : 0 < y.1) :
    (slope x ≤ slope y ↔ (Z x).arg ≤ (Z y).arg) := by
  rw [argZ x hx, argZ y hy, add_le_add_iff_left]
  exact Real.arctan_strictMono.le_iff_le.symm

lemma slope_lt (a b : ClassPair) (h1 : a.1 = b.1) (h0 : 0 < a.1) (h2 : a.2 < b.2) :
    slope a < slope b := by
  unfold OMA.S_mo_64509.slope
  rw [← h1]
  have : (0 : ℝ) < a.1 := by exact_mod_cast h0
  have h2' : (a.2 : ℝ) < b.2 := by exact_mod_cast h2
  exact div_lt_div_of_pos_right h2' this

lemma slope_le (a b : ClassPair) (h1 : a.1 = b.1) (h0 : 0 < a.1) (h2 : a.2 ≤ b.2) :
    slope a ≤ slope b := by
  unfold OMA.S_mo_64509.slope
  rw [← h1]
  have : (0 : ℝ) < a.1 := by exact_mod_cast h0
  have h2' : (a.2 : ℝ) ≤ b.2 := by exact_mod_cast h2
  exact div_le_div_of_nonneg_right h2' this.le

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]

lemma coker_nz {F E : C} (i : F ⟶ E) [Mono i] (h : ¬ IsIso i) : ¬ IsZero (cokernel i) := by
  intro hz
  have : Epi i := Preadditive.epi_of_isZero_cokernel i hz
  exact h (isIso_of_mono_of_epi i)

lemma cl_epi (cl : C → ClassPair) (hiso : ∀ {A B : C}, (A ≅ B) → cl A = cl B)
    (hadd : ∀ {F E : C} (i : F ⟶ E), Mono i → cl E = cl F + cl (cokernel i))
    {E B : C} (p : E ⟶ B) [Epi p] : cl E = cl (kernel p) + cl B := by
  have e : cokernel (kernel.ι p) ≅ B :=
    (colimit.isColimit _).coconePointUniqueUpToIso
      (Abelian.epiIsCokernelOfKernel _ (limit.isLimit (parallelPair p 0)))
  rw [hadd (kernel.ι p) inferInstance, hiso e]

lemma slope_phase (R : ℝ → ℝ → Prop) (P1 : ∀ a b, a < b → R a b)
    (P3 : ∀ x y : ClassPair, 0 < x.1 → 0 < y.1 →
      (R (slope x) (slope y) ↔ R (Z x).arg (Z y).arg))
    (cl : C → ClassPair) (h0 : ∀ X, IsZero X → cl X = 0)
    (hpos : ∀ X, ¬ IsZero X → 0 < (cl X).1 ∨ ((cl X).1 = 0 ∧ 0 < (cl X).2))
    (hadd : ∀ {F E : C} (i : F ⟶ E), Mono i → cl E = cl F + cl (cokernel i))
    (E : C) (hE : 0 < (cl E).1) (tf : torsionFree cl E) :
    (slopeTest cl E R ↔ phaseTest cl E R) := by
  constructor
  · intro hs F i hm hni hnz
    have hF : 0 < (cl F).1 := tf F i hm hnz
    have hQ := coker_nz i hni
    have ha := hadd i hm
    have ha1 : (cl E).1 = (cl F).1 + (cl (cokernel i)).1 := by rw [ha]; rfl
    have ha2 : (cl E).2 = (cl F).2 + (cl (cokernel i)).2 := by rw [ha]; rfl
    rw [← P3 _ _ hF hE]
    rcases hpos _ hQ with h | ⟨h1, h2⟩
    · exact hs F i hm hni hF (by omega)
    · exact P1 _ _ (slope_lt _ _ (by omega) hF (by omega))
  · intro hp F i hm hni hF hlt
    have hnz : ¬ IsZero F := by
      intro hz
      rw [h0 F hz] at hF
      exact lt_irrefl _ hF
    rw [P3 _ _ hF hE]
    exact hp F i hm hni hnz

lemma bundle_phase (R : ℝ → ℝ → Prop) (P1 : ∀ a b, a < b → R a b)
    (P2 : ∀ a b c, a ≤ b → R b c → R a c)
    (P3 : ∀ x y : ClassPair, 0 < x.1 → 0 < y.1 →
      (R (slope x) (slope y) ↔ R (Z x).arg (Z y).arg))
    (cl : C → ClassPair) (h0 : ∀ X, IsZero X → cl X = 0)
    (hpos : ∀ X, ¬ IsZero X → 0 < (cl X).1 ∨ ((cl X).1 = 0 ∧ 0 < (cl X).2))
    (hadd : ∀ {F E : C} (i : F ⟶ E), Mono i → cl E = cl F + cl (cokernel i))
    (E : C) (hE : 0 < (cl E).1) (tf : torsionFree cl E)
    (hiso : ∀ {A B : C}, (A ≅ B) → cl A = cl B)
    (htors : ∀ Q : C, ∃ (B : C) (q : Q ⟶ B), Epi q ∧ (cl (kernel q)).1 = 0 ∧ torsionFree cl B) :
    (bundleTest cl E R ↔ phaseTest cl E R) := by
  constructor
  · intro hb F i hm hni hnz
    have hF : 0 < (cl F).1 := tf F i hm hnz
    have hQ := coker_nz i hni
    have ha := hadd i hm
    have ha1 : (cl E).1 = (cl F).1 + (cl (cokernel i)).1 := by rw [ha]; rfl
    have ha2 : (cl E).2 = (cl F).2 + (cl (cokernel i)).2 := by rw [ha]; rfl
    obtain ⟨B, q, hq, hk, tfB⟩ := htors (cokernel i)
    have hb' := cl_epi cl hiso hadd q
    have hb1 : (cl (cokernel i)).1 = (cl (kernel q)).1 + (cl B).1 := by rw [hb']; rfl
    have hb2 : (cl (cokernel i)).2 = (cl (kernel q)).2 + (cl B).2 := by rw [hb']; rfl
    have hc' := cl_epi cl hiso hadd (cokernel.π i ≫ q)
    have hc1 : (cl E).1 = (cl (kernel (cokernel.π i ≫ q))).1 + (cl B).1 := by rw [hc']; rfl
    have hc2 : (cl E).2 = (cl (kernel (cokernel.π i ≫ q))).2 + (cl B).2 := by rw [hc']; rfl
    have hkq : 0 ≤ (cl (kernel q)).2 := by
      by_cases hz : IsZero (kernel q)
      · rw [h0 _ hz]; rfl
      · rcases hpos _ hz with h | ⟨_, h⟩ <;> omega
    rw [← P3 _ _ hF hE]
    by_cases hlt : (cl (kernel (cokernel.π i ≫ q))).1 < (cl E).1
    · have := hb B (cokernel.π i ≫ q) inferInstance tfB (by omega) hlt
      exact P2 _ _ _ (slope_le _ _ (by omega) hF (by omega)) this
    · have hBz : IsZero B := by
        by_contra hBn
        have := tfB B (𝟙 B) inferInstance hBn
        omega
      have hB0 := h0 B hBz
      have hB1 : (cl B).1 = 0 := by rw [hB0]; rfl
      have hB2 : (cl B).2 = 0 := by rw [hB0]; rfl
      apply P1
      rcases hpos _ hQ with h | ⟨h1, h2⟩
      · omega
      · exact slope_lt _ _ (by omega) hF (by omega)
  · intro hp B p hpe tfB hK hlt
    have hni : ¬ IsIso (kernel.ι p) := by
      intro h
      have := hiso (asIso (kernel.ι p))
      rw [this] at hlt
      exact lt_irrefl _ hlt
    have hnz : ¬ IsZero (kernel p) := by
      intro hz
      rw [h0 _ hz] at hK
      exact lt_irrefl _ hK
    rw [P3 _ _ hK hE]
    exact hp _ (kernel.ι p) inferInstance hni hnz

theorem aux.{w, z} {C : Type z} [Category.{w} C] [Abelian C] :
    (¬ ∃ L : ClassPair →+ ℂ, ∀ x, 0 < x.1 → L x = (slope x : ℂ)) ∧
    (∀ x : ClassPair, ‖((x.1 : ℝ), (x.2 : ℝ))‖ ≤ ‖Z x‖) ∧
    (∀ x : ClassPair, 0 < x.1 →
      (Z x).arg = Real.pi / 2 + Real.arctan (slope x)) ∧
    (∀ x y : ClassPair, 0 < x.1 → 0 < y.1 →
      ((slope x < slope y ↔ (Z x).arg < (Z y).arg) ∧
       (slope x ≤ slope y ↔ (Z x).arg ≤ (Z y).arg))) ∧
    (∀ (cl : C → ClassPair),
      ((∃ X, ¬ IsZero X ∧ cl X = 0) →
        ¬ ∃ L : ClassPair →+ ℂ, ∀ X, ¬ IsZero X → upper (L (cl X))) ∧
      ((∀ X, IsZero X → cl X = 0) →
       (∀ X, ¬ IsZero X → 0 < (cl X).1 ∨ ((cl X).1 = 0 ∧ 0 < (cl X).2)) →
       (∀ {F E : C} (i : F ⟶ E), Mono i → cl E = cl F + cl (cokernel i)) →
       (∀ X, ¬ IsZero X → upper (Z (cl X))) ∧
       (∀ {F E : C} (i : F ⟶ E), Mono i →
         Z (cl E) = Z (cl F) + Z (cl (cokernel i))) ∧
       (∀ E, 0 < (cl E).1 →
         torsionFree cl E →
         (slopeTest cl E (· < ·) ↔ phaseTest cl E (· < ·)) ∧
         (slopeTest cl E (· ≤ ·) ↔ phaseTest cl E (· ≤ ·)) ∧
         ((∀ {A B : C}, (A ≅ B) → cl A = cl B) →
          (∀ Q : C, ∃ (B : C) (q : Q ⟶ B), Epi q ∧ (cl (kernel q)).1 = 0 ∧ torsionFree cl B) →
          (bundleTest cl E (· < ·) ↔ phaseTest cl E (· < ·)) ∧
          (bundleTest cl E (· ≤ ·) ↔ phaseTest cl E (· ≤ ·)))))) := by
  refine ⟨?_, ?_, argZ, fun x y hx hy => ⟨lt_iff x y hx hy, le_iff x y hx hy⟩, ?_⟩
  · rintro ⟨L, hL⟩
    have h1 := hL (1, 0) (by norm_num)
    have h2 := hL (1, 1) (by norm_num)
    have h3 := hL (2, 1) (by norm_num)
    have h4 : L (2, 1) = L (1, 0) + L (1, 1) := by rw [← map_add]; rfl
    rw [h1, h2, h3] at h4
    simp [OMA.S_mo_64509.slope] at h4
  · intro x
    rw [Prod.norm_def]
    apply max_le
    · have := Complex.abs_im_le_norm (Z x)
      simpa [Z] using this
    · have := Complex.abs_re_le_norm (Z x)
      simpa [Z] using this
  · intro cl
    refine ⟨?_, ?_⟩
    · rintro ⟨X, hX, hc⟩ ⟨L, hL⟩
      have := hL X hX
      rw [hc, map_zero] at this
      simp [upper] at this
    · intro h0 hpos hadd
      refine ⟨?_, ?_, ?_⟩
      · intro X hX
        rcases hpos X hX with h | ⟨h1, h2⟩
        · left; simpa [Z] using h
        · right; simp [Z, h1, h2]
      · intro F E i hm
        rw [hadd i hm, map_add]
      · intro E hE tf
        have Q1 : ∀ x y : ClassPair, 0 < x.1 → 0 < y.1 →
            (slope x < slope y ↔ (Z x).arg < (Z y).arg) := lt_iff
        have Q2 : ∀ x y : ClassPair, 0 < x.1 → 0 < y.1 →
            (slope x ≤ slope y ↔ (Z x).arg ≤ (Z y).arg) := le_iff
        refine ⟨slope_phase (· < ·) (fun a b h => h) Q1 cl h0 hpos hadd E hE tf,
          slope_phase (· ≤ ·) (fun a b h => le_of_lt h) Q2 cl h0 hpos hadd E hE tf, ?_⟩
        intro hiso htors
        exact ⟨bundle_phase (· < ·) (fun a b h => h) (fun a b c h h' => lt_of_le_of_lt h h')
            Q1 cl h0 hpos hadd E hE tf hiso htors,
          bundle_phase (· ≤ ·) (fun a b h => le_of_lt h) (fun a b c h h' => le_trans h h')
            Q2 cl h0 hpos hadd E hE tf hiso htors⟩

end OMA.W2653

theorem OMA.solution : type_of% @OMA.S_mo_64509.main := OMA.W2653.aux

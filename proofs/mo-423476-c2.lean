import OMAStatements.S_mo_423476_c2
import Mathlib

namespace P423476
open OMA.S_mo_423476_c2 NumberField nonZeroDivisors

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]


lemma smul_i (s : Gal(L/K)) (r : 𝓞 K) : s • ((algebraMap (𝓞 K) (𝓞 L)) r) = (algebraMap (𝓞 K) (𝓞 L)) r :=
  RingOfIntegers.ext (s.commutes (r : K))

lemma i_inj : Function.Injective ((algebraMap (𝓞 K) (𝓞 L))) := FaithfulSMul.algebraMap_injective _ _

lemma fixed [IsGalois K L] (z : 𝓞 L) (h : ∀ s : Gal(L/K), s • z = z) : ∃ k : 𝓞 K, (algebraMap (𝓞 K) (𝓞 L)) k = z :=
  Algebra.IsInvariant.isInvariant (A := 𝓞 K) (B := 𝓞 L) (G := Gal(L/K)) z h

lemma gen_ne {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) {a : 𝓞 L} (h : I.map (algebraMap (𝓞 K) (𝓞 L)) = Ideal.span {a}) : a ≠ 0 := by
  rintro rfl
  apply hI
  rw [Ideal.span_singleton_eq_bot.2 rfl] at h
  exact (Ideal.map_eq_bot_iff_of_injective i_inj).1 h

lemma exists_c {I : Ideal (𝓞 K)} {a : 𝓞 L} (h : I.map (algebraMap (𝓞 K) (𝓞 L)) = Ideal.span {a}) :
    ∃ c : Gal(L/K) → (𝓞 L)ˣ, ∀ s, s • a = c s * a := by
  have : ∀ s : Gal(L/K), ∃ u : (𝓞 L)ˣ, s • a = u * a := by
    intro s
    let φ : 𝓞 L →+* 𝓞 L := MulSemiringAction.toRingHom (Gal(L/K)) (𝓞 L) s
    have h1 : (I.map (algebraMap (𝓞 K) (𝓞 L))).map φ = I.map (algebraMap (𝓞 K) (𝓞 L)) := by
      rw [Ideal.map_map]
      congr 1
      ext1 r
      exact smul_i s r
    rw [h, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_span_singleton] at h1
    obtain ⟨u, hu⟩ := h1.symm
    exact ⟨u, by rw [mul_comm]; exact hu.symm⟩
  choose c hc using this
  exact ⟨c, hc⟩

lemma cocycle {a : 𝓞 L} (ha : a ≠ 0) {c : Gal(L/K) → (𝓞 L)ˣ} (h : ∀ s, s • a = c s * a) : IsCocycle c := by
  intro s t
  apply mul_right_cancel₀ ha
  rw [← h, mul_smul, h t, smul_mul', h s, mul_assoc]

lemma loc {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) {a : 𝓞 L} (hm : I.map (algebraMap (𝓞 K) (𝓞 L)) = Ideal.span {a})
    {c : Gal(L/K) → (𝓞 L)ˣ} (h : ∀ s, s • a = c s * a) : LocallyTrivial c := by
  intro p hp hp0
  have hlt : ¬ I ≤ p * I := by
    intro hle
    have : p * I = 1 * I := by rw [one_mul]; exact le_antisymm Ideal.mul_le_right hle
    exact hp.ne_top (by simpa using mul_right_cancel₀ hI this)
  obtain ⟨k, hk, hk'⟩ := Set.not_subset.1 hlt
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem I).2 hk)
  have hJp : ¬ J ≤ p := by
    intro hle
    apply hk'
    have : k ∈ I * J := by rw [← hJ]; exact Ideal.mem_span_singleton_self k
    rw [mul_comm p I]
    exact Ideal.mul_mono_right hle this
  obtain ⟨r, hr, hrp⟩ := Set.not_subset.1 hJp
  have hk0 : k ≠ 0 := by rintro rfl; exact hk' (Submodule.zero_mem _)
  have h1 : (algebraMap (𝓞 K) (𝓞 L)) r * a ∈ Ideal.span {(algebraMap (𝓞 K) (𝓞 L)) k} := by
    have e : Ideal.span {(algebraMap (𝓞 K) (𝓞 L)) k} = Ideal.span {a} * J.map (algebraMap (𝓞 K) (𝓞 L)) := by
      rw [← hm, ← Ideal.map_mul, ← hJ, Ideal.map_span, Set.image_singleton]
    rw [e, mul_comm ((algebraMap (𝓞 K) (𝓞 L)) r) a]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a) (Ideal.mem_map_of_mem _ hr)
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.1 h1
  have h2 : (algebraMap (𝓞 K) (𝓞 L)) k ∈ Ideal.span {a} := hm ▸ Ideal.mem_map_of_mem _ hk
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 h2
  have hik : (algebraMap (𝓞 K) (𝓞 L)) k ≠ 0 := fun h0 => hk0 (i_inj (by rw [h0, map_zero]))
  have ha : a ≠ 0 := gen_ne hI hm
  refine ⟨x, y, r, hrp, ?_, fun s => ?_⟩
  · apply mul_right_cancel₀ ha
    rw [hx, hy]; ring
  · apply mul_left_cancel₀ hik
    have := congrArg (fun z => s • z) hx
    simp only [smul_mul', smul_i, h] at this
    rw [← this]
    calc (algebraMap (𝓞 K) (𝓞 L)) r * (↑(c s) * a) = c s * ((algebraMap (𝓞 K) (𝓞 L)) r * a) := by ring
      _ = _ := by rw [hx]; ring

lemma surj [IsGalois K L] {c : Gal(L/K) → (𝓞 L)ˣ} (hc : IsCocycle c) (hl : LocallyTrivial c) :
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ Corresponds I c := by
  have h90 := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units
    (fun s : Gal(L/K) => Units.map (algebraMap (𝓞 L) L : 𝓞 L →* L) (c s)) (by
      intro s t
      apply Units.ext
      exact (congrArg (algebraMap (𝓞 L) L) (hc s t)).trans (map_mul _ _ _))
  obtain ⟨x, hx⟩ := h90
  have hx1 : ∀ s : Gal(L/K), s • (x : L) = algebraMap (𝓞 L) L (c s) * x := fun s => by
    have := congrArg Units.val (div_eq_iff_eq_mul.1 (hx s))
    exact this
  have halg : IsAlgebraic ℤ (x : L) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ L).2 (Algebra.IsAlgebraic.isAlgebraic (x : L))
  obtain ⟨m, hm, hint⟩ := halg.exists_integral_multiple
  let a : 𝓞 L := ⟨m • (x : L), hint⟩
  have haL : algebraMap (𝓞 L) L a = m • (x : L) := rfl
  have ha0 : a ≠ 0 := by
    intro h
    have : m • (x : L) = 0 := by rw [← haL, h, map_zero]
    rw [zsmul_eq_mul] at this
    rcases mul_eq_zero.1 this with h | h
    · exact hm (by exact_mod_cast h)
    · exact x.ne_zero h
  have ha : ∀ s, s • a = c s * a := by
    intro s
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_mul, haL]
    show s • (m • (x : L)) = _
    rw [smul_comm s m, hx1, mul_smul_comm]
  let I : Ideal (𝓞 K) := (Ideal.span {a}).comap (algebraMap (𝓞 K) (𝓞 L))
  have hle : I.map (algebraMap (𝓞 K) (𝓞 L)) ≤ Ideal.span {a} := Ideal.map_comap_le
  have hmem : a ∈ I.map (algebraMap (𝓞 K) (𝓞 L)) := by
    let J : Ideal (𝓞 K) := ((I.map (algebraMap (𝓞 K) (𝓞 L))).colon {a}).comap (algebraMap (𝓞 K) (𝓞 L))
    have hJ : ∀ r, r ∈ J ↔ (algebraMap (𝓞 K) (𝓞 L)) r * a ∈ I.map (algebraMap (𝓞 K) (𝓞 L)) := fun r => by
      simp [J, Ideal.mem_comap, Submodule.mem_colon_singleton]
    by_contra hna
    have hJt : J ≠ ⊤ := by
      intro h
      have := (hJ 1).1 (h ▸ Submodule.mem_top)
      rw [map_one, one_mul] at this
      exact hna this
    obtain ⟨p, hp, hJp⟩ := Ideal.exists_le_maximal J hJt
    obtain ⟨u, v, r, hr, huv, hu⟩ := hl p hp.isPrime (Ring.ne_bot_of_isMaximal_of_not_isField hp
      (RingOfIntegers.not_isField K))
    have hr0 : (algebraMap (𝓞 K) (𝓞 L)) r ≠ 0 := by
      intro h0
      exact hr (by rw [i_inj (h0.trans (map_zero (algebraMap (𝓞 K) (𝓞 L))).symm)]; exact Submodule.zero_mem _)
    have hu0 : u ≠ 0 := by rintro rfl; rw [zero_mul] at huv; exact hr0 huv.symm
    have hfix : ∀ s : Gal(L/K), s • (a * v) = a * v := by
      intro s
      have h1 : s • u * s • v = u * v := by rw [← smul_mul', huv, smul_i]
      rw [hu] at h1
      apply mul_left_cancel₀ hu0
      rw [smul_mul', ha]
      calc u * (↑(c s) * a * s • v) = a * (↑(c s) * u * s • v) := by ring
        _ = _ := by rw [h1]; ring
    obtain ⟨k, hk⟩ := fixed _ hfix
    have hkI : k ∈ I := by
      show (algebraMap (𝓞 K) (𝓞 L)) k ∈ Ideal.span {a}
      rw [hk]; exact Ideal.mem_span_singleton.2 ⟨v, rfl⟩
    apply hr
    apply hJp
    rw [hJ]
    have : (algebraMap (𝓞 K) (𝓞 L)) r * a = u * (algebraMap (𝓞 K) (𝓞 L)) k := by rw [hk, ← huv]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hkI)
  have heq : I.map (algebraMap (𝓞 K) (𝓞 L)) = Ideal.span {a} := le_antisymm hle ((Ideal.span_singleton_le_iff_mem _).2 hmem)
  refine ⟨I, ?_, a, heq, ha⟩
  intro h0
  rw [h0, Ideal.map_bot] at heq
  exact ha0 (Ideal.span_singleton_eq_bot.1 heq.symm)

lemma cls [IsGalois K L] (I J : (Ideal (𝓞 K))⁰) (c d : Gal(L/K) → (𝓞 L)ˣ)
    (hc : Corresponds I.1 c) (hd : Corresponds J.1 d) :
    ClassGroup.mk0 I = ClassGroup.mk0 J ↔ Cohomologous c d := by
  obtain ⟨a, hIa, ha⟩ := hc
  obtain ⟨b, hJb, hb⟩ := hd
  have ha0 := gen_ne (nonZeroDivisors.ne_zero I.2) hIa
  have hb0 := gen_ne (nonZeroDivisors.ne_zero J.2) hJb
  have i0 : ∀ {r : 𝓞 K}, r ≠ 0 → (algebraMap (𝓞 K) (𝓞 L)) r ≠ 0 := fun hr h => hr (i_inj (h.trans (map_zero (algebraMap (𝓞 K) (𝓞 L))).symm))
  rw [ClassGroup.mk0_eq_mk0_iff]
  have trans : ∀ x y : 𝓞 K, Ideal.span {x} * I.1 = Ideal.span {y} * J.1 ↔ Associated ((algebraMap (𝓞 K) (𝓞 L)) x * a) ((algebraMap (𝓞 K) (𝓞 L)) y * b) := by
    intro x y
    rw [← (Ideal.map_injective_of_faithfullyFlat (A := 𝓞 K) (B := 𝓞 L)).eq_iff, Ideal.map_mul, Ideal.map_mul, hIa, hJb,
      Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
      Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_eq_span_singleton]
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    obtain ⟨u, hu⟩ := (trans x y).1 h
    refine ⟨u, fun s => ?_⟩
    have h1 := congrArg (fun z => s • z) hu
    simp only [smul_mul', smul_i, ha, hb] at h1
    apply mul_left_cancel₀ (mul_ne_zero (i0 hx) ha0)
    calc (algebraMap (𝓞 K) (𝓞 L)) x * a * (↑(c s) * s • (u : 𝓞 L)) = (algebraMap (𝓞 K) (𝓞 L)) x * (↑(c s) * a) * s • (u : 𝓞 L) := by ring
      _ = d s * ((algebraMap (𝓞 K) (𝓞 L)) y * b) := by rw [h1]; ring
      _ = _ := by rw [← hu]; ring
  · rintro ⟨u, hu⟩
    -- `a u / b` is fixed by the Galois group; multiply by the norm-like element `y` of `b`.
    obtain ⟨y, hy0, hy⟩ : ∃ y : 𝓞 K, y ≠ 0 ∧ (algebraMap (𝓞 K) (𝓞 L)) y ∈ Ideal.span {b} := by
      have : J.1 ≠ ⊥ := nonZeroDivisors.ne_zero J.2
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
      exact ⟨y, hy0, hJb ▸ Ideal.mem_map_of_mem _ hy⟩
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 hy
    have hw0 : w ≠ 0 := by rintro rfl; rw [mul_zero] at hw; exact i0 hy0 hw
    have hfix : ∀ s : Gal(L/K), s • (a * u * w) = a * u * w := by
      intro s
      have h1 := congrArg (fun z => s • z) hw
      simp only [smul_mul', smul_i, hb] at h1
      have h2 := hu s
      apply mul_left_cancel₀ hb0
      rw [smul_mul', smul_mul', ha]
      calc b * (↑(c s) * a * s • (u : 𝓞 L) * s • w) = a * b * (↑(c s) * s • (u : 𝓞 L)) * s • w := by ring
        _ = a * u * (↑(d s) * b * s • w) := by rw [h2]; ring
        _ = _ := by rw [← h1, hw]; ring
    obtain ⟨k, hk⟩ := fixed _ hfix
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [map_zero] at hk
      exact mul_ne_zero (mul_ne_zero ha0 u.ne_zero) hw0 hk.symm
    refine ⟨y, k, hy0, hk0, (trans y k).2 ⟨u, ?_⟩⟩
    rw [hk, hw]; ring

end P423476

open OMA.S_mo_423476_c2 P423476 NumberField nonZeroDivisors in
theorem OMA.solution : type_of% @OMA.S_mo_423476_c2.main := by
  intro K L _ _ _ _ _ _
  have S : ∀ c : Gal(L/K) → (𝓞 L)ˣ, IsCocycle c → LocallyTrivial c → ∃ I : (Ideal (𝓞 K))⁰, Corresponds I.1 c := by
    intro c h1 h2
    obtain ⟨I, hI, h⟩ := surj h1 h2
    exact ⟨⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩, h⟩
  refine ⟨fun I => ⟨?_, ?_⟩, ?_, S, fun I J c d hc hd => ⟨cls I J c d hc hd, ?_⟩, ?_⟩
  · rintro ⟨a, ha⟩
    obtain ⟨c, hc⟩ := exists_c (I := I.1) (a := a) ha
    exact ⟨c, a, ha, hc⟩
  · rintro ⟨c, a, ha, -⟩
    exact ⟨a, ha⟩
  · rintro I c ⟨a, ha, hc⟩
    have hI : I.1 ≠ ⊥ := nonZeroDivisors.ne_zero I.2
    exact ⟨cocycle (gen_ne hI ha) hc, loc hI ha hc⟩
  · obtain ⟨a, hIa, ha⟩ := hc
    obtain ⟨b, hJb, hb⟩ := hd
    refine ⟨a * b, ?_, fun s => ?_⟩
    · show (I.1 * J.1).map _ = _
      rw [Ideal.map_mul, hIa, hJb, Ideal.span_singleton_mul_span_singleton]
    · rw [smul_mul', ha, hb, Pi.mul_apply, Units.val_mul]; ring
  · classical
    let good : ClassGroup (𝓞 K) → (Gal(L/K) → (𝓞 L)ˣ) → Prop :=
      fun C c => ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧ Corresponds I.1 c
    let pick : ClassGroup (𝓞 K) → (Gal(L/K) → (𝓞 L)ˣ) := fun C => if h : ∃ c, good C c then h.choose else 1
    refine ⟨Set.range pick, Set.finite_range pick, fun c h1 h2 => ?_⟩
    obtain ⟨I, hI⟩ := S c h1 h2
    have hex : ∃ c, good (ClassGroup.mk0 I) c := ⟨c, I, rfl, hI⟩
    refine ⟨pick (ClassGroup.mk0 I), ⟨_, rfl⟩, ?_⟩
    have e : pick (ClassGroup.mk0 I) = hex.choose := dif_pos hex
    rw [e]
    obtain ⟨J, hJ, hJ'⟩ := hex.choose_spec
    exact (cls I J _ _ hI hJ').1 hJ.symm

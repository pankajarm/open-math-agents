import OMAStatements.S_mo_358005_c2
import Mathlib

namespace Y1_358005
open OMA.S_mo_358005_c2

section
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
  {t d : Module.End K M} {V : ℤ → Submodule K M}

lemma icast (k : ℤ) (x : M) : ((k : Module.End K M)) x = (k : K) • x := by
  rw [Module.End.intCast_apply, Int.cast_smul_eq_zsmul]

lemma dt (hV : IsVFiltration t d V) (x : M) : d (t x) = t (d x) + x := by
  have := LinearMap.congr_fun hV.weyl x
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply] at this
  rw [sub_eq_iff_eq_add.mp this, add_comm]

variable [CharZero K]

lemma inj (hV : IsVFiltration t d V) {k : ℤ} (hk : k ≠ 0) {x : M} (hx : x ∈ V k) (h : t x ∈ V (k - 2)) :
    x ∈ V (k - 1) := by
  obtain ⟨N, hN⟩ := hV.nilp k
  have st : ∀ y ∈ V (k - 1), (d * t + (k : Module.End K M)) y ∈ V (k - 1) := by
    intro y hy
    rw [LinearMap.add_apply, icast, Module.End.mul_apply]
    refine add_mem ?_ (Submodule.smul_mem _ _ hy)
    have := hV.d_mem _ _ (hV.t_mem _ _ hy)
    rwa [show k - 1 - 1 + 1 = k - 1 by ring] at this
  have key : ∀ n : ℕ, ((d * t + (k : Module.End K M)) ^ n) x - (k : K) ^ n • x ∈ V (k - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := st _ ih
      rw [map_sub, ← Module.End.mul_apply, ← pow_succ', map_smul] at h1
      have h2 : (d * t + (k : Module.End K M)) x - (k : K) • x ∈ V (k - 1) := by
        rw [LinearMap.add_apply, icast, Module.End.mul_apply, add_sub_cancel_right]
        have := hV.d_mem _ _ h
        rwa [show k - 2 + 1 = k - 1 by ring] at this
      have h3 := add_mem h1 (Submodule.smul_mem _ ((k : K) ^ n) h2)
      have e : ((d * t + (k : Module.End K M)) ^ (n + 1)) x - (k : K) ^ (n + 1) • x =
        ((d * t + (k : Module.End K M)) ^ (n + 1)) x - (k : K) ^ n • (d * t + (k : Module.End K M)) x +
          (k : K) ^ n • ((d * t + (k : Module.End K M)) x - (k : K) • x) := by
        rw [smul_sub, smul_smul, pow_succ (k : K)]; abel
      rw [e]; exact h3
  have h4 := sub_mem (hN x hx) (key N)
  rw [sub_sub_cancel] at h4
  have hk' : ((k : K) ^ N) ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.mpr hk)
  exact (Submodule.smul_mem_iff _ hk').mp h4

lemma surj (hV : IsVFiltration t d V) {k : ℤ} (hk : k ≠ 0) {y : M} (hy : y ∈ V (k - 1)) :
    ∃ x ∈ V k, y - t x ∈ V (k - 2) := by
  obtain ⟨N, hN⟩ := hV.nilp (k - 1)
  have key : ∀ n : ℕ, ∃ x ∈ V k, ((d * t + ((k - 1 : ℤ) : Module.End K M)) ^ n) y = (k : K) ^ n • y + t x := by
    intro n
    induction n with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | succ n ih =>
      obtain ⟨x, hx, e⟩ := ih
      have hdy := hV.d_mem _ _ hy
      rw [sub_add_cancel] at hdy
      have hdt := hV.d_mem _ _ (hV.t_mem _ _ hx)
      rw [sub_add_cancel] at hdt
      refine ⟨(k : K) ^ n • d y + d (t x) + (k : K) • x, add_mem (add_mem (Submodule.smul_mem _ _ hdy) hdt)
        (Submodule.smul_mem _ _ hx), ?_⟩
      rw [pow_succ', Module.End.mul_apply, e, LinearMap.add_apply, icast, Module.End.mul_apply]
      simp only [map_add, map_smul, dt hV, pow_succ]
      push_cast
      module
  obtain ⟨x, hx, e⟩ := key N
  have h1 := hN y hy
  rw [e, show k - 1 - 1 = k - 2 by ring] at h1
  have hk' : ((k : K) ^ N) ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.mpr hk)
  refine ⟨-((k : K) ^ N)⁻¹ • x, Submodule.smul_mem _ _ hx, ?_⟩
  have h2 := Submodule.smul_mem _ ((k : K) ^ N)⁻¹ h1
  rw [smul_add, smul_smul, inv_mul_cancel₀ hk', one_smul] at h2
  rw [map_smul, neg_smul, sub_neg_eq_add]; exact h2

lemma down (hV : IsVFiltration t d V) (x : M) (h : t x ∈ V (0 - 1)) : x ∈ V 0 := by
  obtain ⟨k, hk⟩ := hV.exhaust x
  have : ∀ n : ℕ, x ∈ V n → x ∈ V 0 := by
    intro n
    induction n with
    | zero => exact fun h => h
    | succ n ih =>
      intro hx
      apply ih
      have := inj hV (k := ((n + 1 : ℕ) : ℤ)) (by positivity) hx (hV.mono (by push_cast; omega) h)
      simpa using this
  exact this k.toNat (hV.mono (Int.self_le_toNat k) hk)

lemma cov (hV : IsVFiltration t d V) (y : M) : ∃ b ∈ V (0 - 1), ∃ a, y = b + t a := by
  obtain ⟨k, hk⟩ := hV.exhaust y
  have : ∀ n : ℕ, ∀ y, y ∈ V ((n : ℤ) - 1) → ∃ b ∈ V (0 - 1), ∃ a, y = b + t a := by
    intro n
    induction n with
    | zero => exact fun y h => ⟨y, by simpa using h, 0, by simp⟩
    | succ n ih =>
      intro y hy
      obtain ⟨x, hx, hx'⟩ := surj hV (k := ((n + 1 : ℕ) : ℤ)) (by positivity) hy
      obtain ⟨b, hb, a, e⟩ := ih (y - t x) (by convert hx' using 2; push_cast; ring)
      exact ⟨b, hb, a + x, by rw [map_add, ← add_assoc, ← e]; abel⟩
  exact this (k + 1).toNat y (hV.mono (by have := Int.self_le_toNat (k + 1); omega) hk)

lemma part1 (hV : IsVFiltration t d V) :
      IsQuasiIso (t.restrict (hV.t_mem 0)) t (V 0).subtype (V (0 - 1)).subtype ∧
      IsQuasiIso (t.restrict (hV.t_mem 0)) (grMap V t 0 (0 - 1) (hV.t_mem 0) (hV.t_mem (0 - 1)))
        (Submodule.mkQ _) (Submodule.mkQ _) := by
  refine ⟨⟨fun a => rfl, fun a _ h => Subtype.ext h, ?_, ?_, ?_⟩, ⟨fun a => rfl, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    exact ⟨⟨x, down hV x (by rw [hx]; exact zero_mem _)⟩, Subtype.ext hx, rfl⟩
  · rintro ⟨b, hb⟩ ⟨a, ha⟩
    exact ⟨⟨a, down hV a (by rw [ha]; exact hb)⟩, Subtype.ext ha⟩
  · intro y
    obtain ⟨b, hb, a, e⟩ := cov hV y
    exact ⟨⟨b, hb⟩, a, e⟩
  · rintro ⟨a, ha⟩ h1 h2
    have h3 : (⟨a, ha⟩ : V 0) ∈ (V (0 - 1)).submoduleOf (V 0) := (Submodule.Quotient.mk_eq_zero _).mp h2
    have h4 : t a = 0 := congrArg Subtype.val h1
    obtain ⟨z, _, hz⟩ := hV.t_bij (0 - 1) (by norm_num) 0 (zero_mem _)
    exact Subtype.ext ((hz a ⟨h3, h4⟩).trans (hz 0 ⟨zero_mem _, map_zero _⟩).symm)
  · intro a' h
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ a'
    have h1 : (⟨t x, hV.t_mem 0 x hx⟩ : V (0 - 1)) ∈ (V (0 - 1 - 1)).submoduleOf (V (0 - 1)) := (Submodule.Quotient.mk_eq_zero _).mp h
    obtain ⟨w, ⟨hw, hw'⟩, _⟩ := hV.t_bij (0 - 1) (by norm_num) _ h1
    refine ⟨⟨x - w, sub_mem hx (hV.mono (by norm_num) hw)⟩, Subtype.ext ?_, ?_⟩
    · show t (x - w) = 0
      rw [map_sub, hw']; exact sub_self _
    · refine (Submodule.Quotient.eq _).mpr ?_
      show x - w - x ∈ V (0 - 1)
      rw [sub_sub_cancel_left]; exact neg_mem hw
  · rintro ⟨b, hb⟩ ⟨a', h⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ a'
    have h1 : (⟨t x, hV.t_mem 0 x hx⟩ - ⟨b, hb⟩ : V (0 - 1)) ∈ (V (0 - 1 - 1)).submoduleOf (V (0 - 1)) := (Submodule.Quotient.eq _).mp h
    obtain ⟨w, ⟨hw, hw'⟩, _⟩ := hV.t_bij (0 - 1) (by norm_num) _ h1
    refine ⟨⟨x - w, sub_mem hx (hV.mono (by norm_num) hw)⟩, Subtype.ext ?_⟩
    show t (x - w) = b
    rw [map_sub, hw']; exact sub_sub_cancel _ _
  · intro b'
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b'
    exact ⟨b, 0, by simp⟩
end

section ex
variable (K : Type) [Field K]
open Finsupp

noncomputable def T : Module.End K (ℤ →₀ K) := Finsupp.lmapDomain K K (· + 1)
noncomputable def D : Module.End K (ℤ →₀ K) :=
  Finsupp.linearCombination K (fun j : ℤ => Finsupp.single (j - 1) (j : K))
noncomputable def W (k : ℤ) : Submodule K (ℤ →₀ K) := Finsupp.supported K K {j | -k - 1 ≤ j}

lemma T_s (j : ℤ) (a : K) : T K (single j a) = single (j + 1) a := by simp [T]
lemma D_s (j : ℤ) (a : K) : D K (single j a) = single (j - 1) (a * j) := by simp [D]

lemma W_s {k j : ℤ} (h : -k - 1 ≤ j) (a : K) : single j a ∈ W K k := Finsupp.single_mem_supported K a h

lemma W_ind {k : ℤ} (P : Submodule K (ℤ →₀ K)) (F : Module.End K (ℤ →₀ K))
    (h : ∀ j : ℤ, -k - 1 ≤ j → F (single j 1) ∈ P) : ∀ x ∈ W K k, F x ∈ P := by
  have : W K k ≤ P.comap F := by
    rw [W, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact h j hj
  exact fun x hx => this hx

/-- the inverse of `t` -/
noncomputable def S : Module.End K (ℤ →₀ K) := Finsupp.lmapDomain K K (· - 1)
lemma S_s (j : ℤ) (a : K) : S K (single j a) = single (j - 1) a := by simp [S]
lemma ST (x) : S K (T K x) = x := by
  have : S K * T K = 1 := by
    ext j : 2; simp [Module.End.mul_apply, T_s, S_s]
  exact LinearMap.congr_fun this x
lemma TS (x) : T K (S K x) = x := by
  have : T K * S K = 1 := by
    ext j : 2; simp [Module.End.mul_apply, T_s, S_s]
  exact LinearMap.congr_fun this x

lemma vf : IsVFiltration (T K) (D K) (W K) where
  weyl := by
    ext j : 2
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.mul_apply, lsingle_apply, T_s, D_s,
      Module.End.one_apply]
    rw [show j + 1 - 1 = j by ring, show j - 1 + 1 = j by ring, ← Finsupp.single_sub]
    congr 1; push_cast; ring
  mono := fun a b h => Finsupp.supported_mono (fun j (hj : -a - 1 ≤ j) => show -b - 1 ≤ j by omega)
  exhaust := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => exact ⟨0, zero_mem _⟩
    | add f g hf hg =>
      obtain ⟨a, ha⟩ := hf
      obtain ⟨b, hb⟩ := hg
      have mono : ∀ a b : ℤ, a ≤ b → W K a ≤ W K b := fun a b h =>
        Finsupp.supported_mono (fun j (hj : -a - 1 ≤ j) => show -b - 1 ≤ j by omega)
      exact ⟨max a b, add_mem (mono _ _ (le_max_left _ _) ha) (mono _ _ (le_max_right _ _) hb)⟩
    | single j a => exact ⟨-j - 1, W_s K (by omega) a⟩
  t_mem := fun k => W_ind K _ _ fun j hj => by rw [T_s]; exact W_s K (by omega) _
  d_mem := fun k => W_ind K _ _ fun j hj => by rw [D_s]; exact W_s K (by omega) _
  nilp := fun k => ⟨1, W_ind K _ _ fun j hj => by
    rw [pow_one, LinearMap.add_apply, icast, Module.End.mul_apply, T_s, D_s, Finsupp.smul_single,
      show j + 1 - 1 = j by ring, ← Finsupp.single_add]
    by_cases h : j = -k - 1
    · have : (1 * ((j + 1 : ℤ) : K) + (k : K) • (1 : K)) = 0 := by rw [h]; push_cast; simp
      rw [this, Finsupp.single_zero]; exact zero_mem _
    · exact W_s K (by omega) _⟩
  t_bij := fun k _ y hy => ⟨S K y, ⟨W_ind K _ (S K) (fun j hj => by rw [S_s]; exact W_s K (by omega) _) y hy, TS K y⟩,
    fun z hz => by rw [← hz.2, ST]⟩

end ex

end Y1_358005

theorem OMA.solution : type_of% @OMA.S_mo_358005_c2.main := by
  refine ⟨fun K M _ _ _ _ t d V hV => Y1_358005.part1 hV, fun K _ _ =>
    ⟨ℤ →₀ K, inferInstance, inferInstance, Y1_358005.T K, Y1_358005.D K, Y1_358005.W K, Y1_358005.vf K,
      ⟨Function.LeftInverse.injective (Y1_358005.ST K), Function.RightInverse.surjective (Y1_358005.TS K)⟩, ?_, ?_⟩⟩
  · refine ⟨⟨Submodule.Quotient.mk ⟨Finsupp.single 0 1, Y1_358005.W_s K (by norm_num) 1⟩, 0, ?_⟩⟩
    intro h
    have h1 : (⟨Finsupp.single 0 1, Y1_358005.W_s K (by norm_num) 1⟩ : Y1_358005.W K (-1)) ∈
        (Y1_358005.W K (-1 - 1)).submoduleOf (Y1_358005.W K (-1)) := (Submodule.Quotient.mk_eq_zero _).mp h
    have := (Finsupp.mem_supported' K _).mp h1 0 (by simp)
    simp at this
  · refine LinearMap.ext fun a => ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ a
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    show Y1_358005.D K x ∈ Y1_358005.W K (-1 + 1 - 1)
    revert x hx
    refine Y1_358005.W_ind K _ _ fun j hj => ?_
    rw [Y1_358005.D_s]
    by_cases h : j = 0
    · simp [h]
    · exact Y1_358005.W_s K (by omega) _

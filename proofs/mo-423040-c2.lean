import OMAStatements.S_mo_423040_c2
import Mathlib

namespace P423040
open OMA.S_mo_423040_c2

/-- kernel and cokernel are `S`-torsion -/
def Tors {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (S : Submonoid R) (f : M →ₗ[R] N) : Prop :=
  (∀ m, f m = 0 → ∃ s ∈ S, s • m = 0) ∧ ∀ n, ∃ s ∈ S, ∃ m, f m = s • n

lemma bij_iff {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (S : Submonoid R) (f : M →ₗ[R] N) : Function.Bijective (LocalizedModule.map S f) ↔ Tors S f := by
  constructor
  · rintro ⟨hi, hs⟩
    constructor
    · intro m hm
      have h : LocalizedModule.map S f (LocalizedModule.mk m 1) = LocalizedModule.map S f 0 := by
        rw [map_zero, LocalizedModule.map_mk, hm, LocalizedModule.zero_mk]
      have h2 := hi h
      rw [← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq] at h2
      obtain ⟨u, hu⟩ := h2
      exact ⟨u, u.2, by simpa [Submonoid.smul_def] using hu⟩
    · intro n
      obtain ⟨z, hz⟩ := hs (LocalizedModule.mk n 1)
      induction z using LocalizedModule.induction_on with | h m s => ?_
      rw [LocalizedModule.map_mk, LocalizedModule.mk_eq] at hz
      obtain ⟨u, hu⟩ := hz
      refine ⟨(u * s : S), (u * s).2, (u : R) • m, ?_⟩
      rw [map_smul]
      simpa [Submonoid.smul_def, mul_smul] using hu
  · rintro ⟨hk, hc⟩
    constructor
    · rw [injective_iff_map_eq_zero]
      intro z hz
      induction z using LocalizedModule.induction_on with | h m s => ?_
      rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq] at hz
      obtain ⟨u, hu⟩ := hz
      have h1 : f ((u : R) • m) = 0 := by simpa [Submonoid.smul_def] using hu
      obtain ⟨t, ht, h2⟩ := hk _ h1
      rw [← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq]
      exact ⟨⟨t, ht⟩ * u, by simpa [Submonoid.smul_def, mul_smul] using h2⟩
    · intro z
      induction z using LocalizedModule.induction_on with | h n s => ?_
      obtain ⟨t, ht, m, hm⟩ := hc n
      refine ⟨LocalizedModule.mk m (⟨t, ht⟩ * s), ?_⟩
      rw [LocalizedModule.map_mk, hm, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [Submonoid.smul_def, Submonoid.coe_mul, one_smul, smul_smul, mul_comm]

variable {R G X : Type} [CommRing R] [Group G] [MulAction G X] (h : Theory R G X) (S : Submonoid R)

lemma tors_iff {A B : SubMulAction G X} (hl : B ≤ A) :
    Tors S (h.res hl) ↔ ∀ m : h.H A B, ∃ s ∈ S, s • m = 0 := by
  constructor
  · rintro ⟨hk, hc⟩ m
    obtain ⟨s, hs, h1⟩ := hk (h.rel A B m) ((h.exact_rel_res hl _).2 ⟨m, rfl⟩)
    rw [← map_smul] at h1
    obtain ⟨n, hn⟩ := (h.exact_conn_rel hl _).1 h1
    obtain ⟨t, ht, x, hx⟩ := hc n
    refine ⟨t * s, S.mul_mem ht hs, ?_⟩
    rw [mul_smul, ← hn, ← map_smul, ← hx]
    exact (h.exact_res_conn hl _).2 ⟨x, rfl⟩
  · intro H
    constructor
    · intro m hm
      obtain ⟨y, rfl⟩ := (h.exact_rel_res hl _).1 hm
      obtain ⟨s, hs, e⟩ := H y
      exact ⟨s, hs, by rw [← map_smul, e, map_zero]⟩
    · intro n
      obtain ⟨s, hs, e⟩ := H (h.conn A B n)
      rw [← map_smul] at e
      obtain ⟨m, hm⟩ := (h.exact_res_conn hl _).1 e
      exact ⟨s, hs, m, hm⟩

lemma tors_trans {A B C : SubMulAction G X} (h1 : B ≤ A) (h2 : C ≤ B) (t1 : Tors S (h.res h1)) (t2 : Tors S (h.res h2)) :
    Tors S (h.res (h2.trans h1)) := by
  constructor
  · intro m hm
    rw [← h.res_res h1 h2] at hm
    obtain ⟨s, hs, e⟩ := t2.1 _ hm
    rw [← map_smul] at e
    obtain ⟨t, ht, e'⟩ := t1.1 _ e
    exact ⟨t * s, S.mul_mem ht hs, by rw [mul_smul, e']⟩
  · intro n
    obtain ⟨s, hs, m, hm⟩ := t2.2 n
    obtain ⟨t, ht, x, hx⟩ := t1.2 m
    exact ⟨t * s, S.mul_mem ht hs, x, by rw [← h.res_res h1 h2, hx, map_smul, hm, mul_smul]⟩

lemma tors_refl (A : SubMulAction G X) : Tors S (h.res (le_refl A)) := by
  constructor
  · intro m hm
    rw [h.res_self] at hm
    exact ⟨1, S.one_mem, by rw [hm, smul_zero]⟩
  · intro n
    exact ⟨1, S.one_mem, n, by rw [h.res_self, one_smul]⟩

end P423040

open P423040 OMA.S_mo_423040_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_423040_c2.main := by
  intro R G X _ _ _ _ h S
  refine ⟨(bij_iff S _).trans (tors_iff h S _), ?_⟩
  intro hT n F h0 hn hle hcl hone
  have key : ∀ i ≤ n, ∃ hl : F 0 ≤ F i, Tors S (h.res hl) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨le_refl _, tors_refl h S _⟩
    | succ i ih =>
      intro hi
      obtain ⟨hl, ht⟩ := ih (by omega)
      have hs := hle i (by omega)
      exact ⟨hl.trans hs, tors_trans h S hs hl
        ((tors_iff h S hs).2 (hT _ _ hs (hcl _ hi) (hcl _ (by omega)) (hone i (by omega)))) ht⟩
  obtain ⟨hl, ht⟩ := key n le_rfl
  unfold LocalizationHolds
  rw [bij_iff]
  have fin : ∀ (P Q : SubMulAction G X) (_ : F 0 = P) (_ : F n = Q) (hl' : P ≤ Q), Tors S (h.res hl') := by
    rintro P Q rfl rfl _; exact ht
  exact fin _ _ h0 hn _

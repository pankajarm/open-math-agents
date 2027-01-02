import OMAStatements.S_mo_366877_c2
import Mathlib

namespace P366877
open OMA.S_mo_366877_c2

variable {G K ι : Type} [Group G] [Field K] {η : G →* Kˣ} {c : G → K}

lemma ker_val {n : G} (hn : n ∈ η.ker) : (η n : K) = 1 := by
  rw [MonoidHom.mem_ker.1 hn]; rfl

lemma one (hc : IsCocycle η c) : c 1 = 0 := by
  have := hc 1 1
  simpa using this

lemma conj (hc : IsCocycle η c) (g : G) {n : G} (hn : n ∈ η.ker) : c (g * n * g⁻¹) = η g * c n := by
  have h1 := hc (g * n) g⁻¹
  have h2 := hc g n
  have h3 := hc g g⁻¹
  rw [mul_inv_cancel, one hc] at h3
  rw [h1, h2, map_mul, Units.val_mul, ker_val hn]
  linear_combination -h3

/-- The elements of the kernel of η on which c vanishes. -/
def Z (hc : IsCocycle η c) : Subgroup G where
  carrier := {n | n ∈ η.ker ∧ c n = 0}
  one_mem' := ⟨one_mem _, one hc⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨mul_mem ha hb, by rw [hc, ha', hb']; simp⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨inv_mem ha, ?_⟩
    have := hc a a⁻¹
    rw [mul_inv_cancel, one hc, ha', ker_val ha] at this
    linear_combination -this

lemma Z_normal (hc : IsCocycle η c) : (Z hc).Normal :=
  ⟨fun n hn g => ⟨(MonoidHom.normal_ker η).conj_mem n hn.1 g, by rw [conj hc g hn.1, hn.2, mul_zero]⟩⟩

lemma comm_mem (hc : IsCocycle η c) : ⁅η.ker, η.ker⁆ ≤ Z hc := by
  rw [Subgroup.commutator_le]
  intro a ha b hb
  have h1 := conj hc a hb
  rw [ker_val ha, one_mul] at h1
  have hm : a * b * a⁻¹ ∈ η.ker := mul_mem (mul_mem ha hb) (inv_mem ha)
  refine ⟨mul_mem hm (inv_mem hb), ?_⟩
  have h2 := hc b b⁻¹
  rw [mul_inv_cancel, one hc, ker_val hb] at h2
  change c (a * b * a⁻¹ * b⁻¹) = 0
  rw [hc, h1, ker_val hm]
  linear_combination -h2

lemma unram_le [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace K] [T1Space K] {I : ι → Subgroup G}
    (hη : Continuous (fun g => (η g : K))) (hcc : Continuous c) (hc : IsCocycle η c) (hI : ∀ v, TrivialOn η c (I v)) :
    unramPart η I ≤ Z hc := by
  have := Z_normal hc
  refine Subgroup.topologicalClosure_minimal _ (sup_le (comm_mem hc) (Subgroup.normalClosure_le_normal ?_)) ?_
  · intro n hn
    obtain ⟨v, hv, hk⟩ := Set.mem_iUnion.1 hn
    obtain ⟨x, hx⟩ := hI v
    exact ⟨hk, by rw [hx n hv, ker_val hk]; ring⟩
  · have e : ((Z hc : Subgroup G) : Set G) = (fun g => (η g : K)) ⁻¹' {1} ∩ c ⁻¹' {0} := by
      ext n
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨ker_val h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨MonoidHom.mem_ker.2 (Units.ext h1), h2⟩
    rw [e]
    exact (isClosed_singleton.preimage hη).inter (isClosed_singleton.preimage hcc)

lemma triv_iff (hc : IsCocycle η c) : TrivialOn η c ⊤ ↔ ∀ n ∈ η.ker, c n = 0 := by
  constructor
  · rintro ⟨x, hx⟩ n hn
    rw [hx n trivial, ker_val hn]; ring
  · intro h
    by_cases ht : ∀ g, η g = 1
    · exact ⟨0, fun g _ => by rw [h g (MonoidHom.mem_ker.2 (ht g))]; ring⟩
    · push Not at ht
      obtain ⟨a, ha⟩ := ht
      have ha' : (η a : K) - 1 ≠ 0 := fun h0 => ha (Units.ext (sub_eq_zero.1 h0))
      refine ⟨c a / (η a - 1), fun g _ => ?_⟩
      have hk : (a * g)⁻¹ * (g * a) ∈ η.ker := by
        rw [MonoidHom.mem_ker]
        simp only [map_mul, map_inv]
        rw [mul_comm (η g) (η a), inv_mul_cancel]
      have h1 := hc (a * g) ((a * g)⁻¹ * (g * a))
      rw [mul_inv_cancel_left, h _ hk, mul_zero, add_zero, hc, hc] at h1
      field_simp
      linear_combination -h1

lemma fin_triv [CharZero K] (hc : IsCocycle η c) {U : Subgroup G} (hU : U ≤ Z hc) (hf : (U.subgroupOf η.ker).FiniteIndex) :
    ∀ n ∈ η.ker, c n = 0 := by
  intro n hn
  have hp : ∀ k : ℕ, c (n ^ k) = k * c n := by
    intro k
    induction k with
    | zero => simp [one hc]
    | succ k ih => rw [pow_succ, hc, ih, ker_val (pow_mem hn k)]; push_cast; ring
  obtain ⟨k, hk, -, hk'⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hf.index_ne_zero (⟨n, hn⟩ : η.ker)
  have h1 : c (n ^ k) = 0 := (hU (Subgroup.mem_subgroupOf.1 hk')).2
  rw [hp] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast (Nat.pos_iff_ne_zero.1 hk))

end P366877

theorem OMA.solution : type_of% @OMA.S_mo_366877_c2.main := by
  intro G K ι _ _ _ _ _ _ _ _ η I hη
  refine ⟨fun c hcc hc hI => ⟨fun n hn => (P366877.unram_le hη hcc hc hI hn).2, fun g n hn => P366877.conj hc g hn,
    P366877.triv_iff hc⟩, fun hf c hcc hc hI => ?_⟩
  exact (P366877.triv_iff hc).2 (P366877.fin_triv hc (P366877.unram_le hη hcc hc hI) hf)

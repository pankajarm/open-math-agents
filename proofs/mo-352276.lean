import OMAStatements.S_mo_352276
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_352276

theorem aux_equiv {R : Type*} {B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (ε : B →ₐ[R] R) {A : Type*} [CommRing A] [Algebra R A]
    (P : (B →ₐ[R] A) → Prop)
    (h1 : ∀ (n : ℕ) (ψ : (B ⧸ RingHom.ker ε.toRingHom ^ (n + 1)) →ₐ[R] A),
      P (ψ.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (n + 1)))))
    (h2 : ∀ φ, P φ → ∃ n : ℕ, ∀ a ∈ RingHom.ker ε.toRingHom ^ (n + 1), φ a = 0) :
    ∃ e : FormalCompPt R B ε A ≃ { φ : B →ₐ[R] A // P φ },
      ∀ (n : ℕ) (ψ : (B ⧸ RingHom.ker ε.toRingHom ^ (n + 1)) →ₐ[R] A),
        (e (Quotient.mk (formalCompSetoid R B ε A) ⟨n, ψ⟩)).1 =
          ψ.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (n + 1))) := by
  let F : FormalCompPt R B ε A → { φ : B →ₐ[R] A // P φ } :=
    Quotient.lift (fun x => ⟨x.2.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (x.1 + 1))),
      h1 x.1 x.2⟩) (fun x y h => Subtype.ext h)
  have hinj : Function.Injective F := by
    intro x y
    induction x using Quotient.inductionOn with
    | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
    intro h
    exact Quotient.sound (congrArg Subtype.val h)
  have hsurj : Function.Surjective F := by
    rintro ⟨φ, hφ⟩
    obtain ⟨n, hn⟩ := h2 φ hφ
    refine ⟨Quotient.mk _ ⟨n, Ideal.Quotient.liftₐ _ φ hn⟩, ?_⟩
    apply Subtype.ext
    apply AlgHom.ext
    intro b
    rfl
  exact ⟨Equiv.ofBijective F ⟨hinj, hsurj⟩, fun n ψ => rfl⟩

theorem aux_nil {R : Type*} {B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (ε : B →ₐ[R] R) {A : Type*} [CommRing A] [Algebra R A]
    (n : ℕ) (ψ : (B ⧸ RingHom.ker ε.toRingHom ^ (n + 1)) →ₐ[R] A) (b : B)
    (hb : b ∈ RingHom.ker ε.toRingHom) :
    IsNilpotent ((ψ.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (n + 1)))) b) := by
  refine ⟨n + 1, ?_⟩
  have : b ^ (n + 1) ∈ RingHom.ker ε.toRingHom ^ (n + 1) := Ideal.pow_mem_pow hb _
  rw [AlgHom.comp_apply, ← map_pow, ← map_pow, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr this, map_zero]

theorem aux_kill {R : Type*} {B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (ε : B →ₐ[R] R) {A : Type*} [CommRing A] [Algebra R A] (φ : B →ₐ[R] A) (K : Ideal A)
    (hK : IsNilpotent K) (h : RingHom.ker ε.toRingHom ≤ K.comap φ.toRingHom) :
    ∃ n : ℕ, ∀ a ∈ RingHom.ker ε.toRingHom ^ (n + 1), φ a = 0 := by
  obtain ⟨N, hN⟩ := hK
  refine ⟨N, fun a ha => ?_⟩
  have h3 : Ideal.map φ.toRingHom (RingHom.ker ε.toRingHom ^ (N + 1)) ≤ K ^ (N + 1) := by
    rw [Ideal.map_pow]
    apply Ideal.pow_right_mono
    exact Ideal.map_le_iff_le_comap.mpr h
  have h4 : K ^ (N + 1) = ⊥ := by
    rw [pow_succ, hN]; simp
  have := h3 (Ideal.mem_map_of_mem _ ha)
  rw [h4] at this
  simpa using this

theorem aux_part1 {R : Type*} {B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (ε : B →ₐ[R] R) {A : Type*} [CommRing A] [Algebra R A] (φ : B →ₐ[R] A) :
    (∀ p : Ideal A, p.IsPrime → RingHom.ker ε.toRingHom ≤ p.comap φ.toRingHom) ↔
        RingHom.ker ε.toRingHom ≤ (nilradical A).comap φ.toRingHom := by
  constructor
  · intro h b hb
    show φ b ∈ nilradical A
    rw [nilradical_eq_sInf, Ideal.mem_sInf]
    intro p hp
    exact h p hp hb
  · intro h p hp b hb
    have := h hb
    change φ b ∈ nilradical A at this
    rw [nilradical_eq_sInf, Ideal.mem_sInf] at this
    exact this hp

end OMA.S_mo_352276

open OMA.S_mo_352276

theorem OMA.solution : type_of% @OMA.S_mo_352276.main := by
  intro R B _ _ _ ε
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A _ _ φ
    exact aux_part1 ε φ
  · intro A _ _ hor
    apply aux_equiv ε
    · intro n ψ
      rw [aux_part1]
      intro b hb
      exact aux_nil ε n ψ b hb
    · intro φ hφ
      rw [aux_part1] at hφ
      rcases hor with hfg | hnil
      · have hK : IsNilpotent (Ideal.map φ.toRingHom (RingHom.ker ε.toRingHom)) := by
          rw [(hfg.map φ.toRingHom).isNilpotent_iff_le_nilradical]
          exact Ideal.map_le_iff_le_comap.mpr hφ
        exact aux_kill ε φ _ hK (Ideal.le_comap_map)
      · exact aux_kill ε φ _ hnil hφ
  · intro A A' _ _ _ _ f φ p hp b hb
    exact φ.2 (p.comap f.toRingHom) (Ideal.comap_isPrime _ _) hb
  · intro A _ _ J φ
    constructor
    · intro h b hb
      have := congrArg (fun g : B →ₐ[R] A ⧸ J => g b) h
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
      have hb' : ε b = 0 := hb
      rw [hb', map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem] at this
      exact this
    · intro h
      apply AlgHom.ext
      intro b
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq]
      have hm : b - algebraMap R B (ε b) ∈ RingHom.ker ε.toRingHom := by
        show ε (b - algebraMap R B (ε b)) = 0
        simp
      have := h hm
      simpa [Algebra.ofId_apply] using this
  · intro A _ _ J hJ hnil
    apply aux_equiv ε
    · intro n ψ b hb
      exact hnil (aux_nil ε n ψ b hb)
    · intro φ hφ
      exact aux_kill ε φ J hJ hφ

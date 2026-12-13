import OMAStatements.S_mo_421866
import Mathlib
-- Credit: @pankajarm

namespace X209w4A

open OMA.S_mo_421866

theorem tate_ext {p : Nat} {A : Type} [AddCommGroup A] (x y : TateModule p A)
    (h : ∀ n, x.seq n = y.seq n) : x = y := by
  cases x; cases y; simp only [TateModule.mk.injEq]; funext n; exact h n

theorem seq_pow {p : Nat} {A : Type} [AddCommGroup A] (x : TateModule p A) (n j : Nat) :
    x.seq n = (p ^ j) • x.seq (n + j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [ih n, pow_succ, mul_smul, ← Nat.add_assoc, x.compat (n + j)]

theorem part1 (p : Nat) (A : Type) [AddCommGroup A] (x : TateModule p A)
    (h : tateNSmul p x = tateZero p A) : x = tateZero p A := by
  apply tate_ext
  intro n
  have h1 := congrArg (fun z => z.seq (n + 1)) h
  simp only [tateNSmul, tateZero] at h1
  show x.seq n = 0
  rw [← x.compat n, h1]

theorem part2a (G : Type) [Group G] (p : Nat) (A : Type) [AddCommGroup A] [DistribMulAction G A]
    (hb : HasBoundedFixedPTorsion G p A) (x : TateModule p A)
    (hx : ∀ g : G, tateGSmul g x = x) : x = tateZero p A := by
  obtain ⟨m, hm⟩ := hb
  apply tate_ext
  intro n
  show x.seq n = 0
  have key : ∀ j, (p ^ m) • x.seq j = 0 := by
    intro j
    apply hm
    · intro g
      exact congrArg (fun z => z.seq j) (hx g)
    · exact ⟨j, x.torsion j⟩
  rw [seq_pow x n m, key]

theorem part2b (G : Type) [Group G] (p : Nat) (A : Type) [AddCommGroup A] [DistribMulAction G A]
    (hb : HasBoundedFixedPTorsion G p A) (v : TateModule p A × Nat)
    (hv : IsRatTateFixed G v) : ratTateEquiv v (tateZero p A, 0) := by
  obtain ⟨m, hm⟩ := hb
  obtain ⟨x, k⟩ := v
  intro n
  simp only [tateZero, pow_zero, one_smul, smul_zero]
  have key : ∀ j, (p ^ (m + k)) • x.seq j = 0 := by
    intro j
    rw [pow_add, mul_smul]
    apply hm
    · intro g
      have := hv g j
      simp only [tateGSmul] at this
      rw [smul_comm]
      exact this
    · refine ⟨j, ?_⟩
      rw [smul_comm, x.torsion j, smul_zero]
  rw [seq_pow x n (m + k), key]

theorem part3 (G : Type) [Group G] (p : Nat) (A : Type) [AddCommGroup A] [DistribMulAction G A]
    (h : ∃ x : TateModule p A, x ≠ tateZero p A ∧ ∀ g : G, tateGSmul g x = x) :
    ∃ v : TateModule p A × Nat, IsRatTateFixed G v ∧ ¬ ratTateEquiv v (tateZero p A, 0) := by
  obtain ⟨x, hx0, hx⟩ := h
  refine ⟨(x, 0), ?_, ?_⟩
  · intro g n
    show (p ^ 0) • (g • x.seq n) = (p ^ 0) • x.seq n
    rw [show g • x.seq n = x.seq n from congrArg (fun z => z.seq n) (hx g)]
  · intro he
    apply hx0
    apply tate_ext
    intro n
    have := he n
    simp only [tateZero, pow_zero, one_smul, smul_zero] at this
    exact this

theorem part4 (k G V : Type) [Field k] [Group G] [AddCommGroup V] [Module k V]
    [DistribMulAction G V] [SMulCommClass G k V] :
    IsGaloisStable (G := G) (GaloisFixed k G V) ∧
      (∀ (W : Submodule k V) (χ : G → kˣ),
        ActsByCharacter W χ → (∃ g : G, χ g ≠ 1) → W ⊓ GaloisFixed k G V = ⊥) ∧
      (∀ (W₁ W₂ : Submodule k V) (χ₁ χ₂ : G → kˣ),
        W₁ ⊔ W₂ = ⊤ → W₁ ⊓ W₂ = ⊥ →
        ActsByCharacter W₁ χ₁ → ActsByCharacter W₂ χ₂ →
        (∃ g : G, χ₁ g ≠ 1) → (∃ g : G, χ₂ g ≠ 1) →
        GaloisFixed k G V = ⊥) := by
  have char : ∀ (W : Submodule k V) (χ : G → kˣ),
      ActsByCharacter W χ → (∃ g : G, χ g ≠ 1) → W ⊓ GaloisFixed k G V = ⊥ := by
    intro W χ hW ⟨g, hg⟩
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_inf] at hw
    rw [Submodule.mem_bot]
    have h1 : g • w = w := hw.2 g
    rw [hW g w hw.1] at h1
    have h2 : ((χ g : k) - 1) • w = 0 := by rw [sub_smul, h1, one_smul, sub_self]
    have h3 : (χ g : k) - 1 ≠ 0 := by
      intro h
      apply hg
      ext
      simpa [sub_eq_zero] using h
    exact (smul_eq_zero.mp h2).resolve_left h3
  refine ⟨?_, char, ?_⟩
  · intro g v hv h
    show h • g • v = g • v
    rw [show g • v = v from hv g]
    exact hv h
  · intro W₁ W₂ χ₁ χ₂ hsup hinf h1 h2 hn1 hn2
    rw [eq_bot_iff]
    intro v hv
    have hvt : v ∈ W₁ ⊔ W₂ := by rw [hsup]; exact Submodule.mem_top
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hvt
    have comp : ∀ g : G, (χ₁ g : k) • w₁ = w₁ ∧ (χ₂ g : k) • w₂ = w₂ := by
      intro g
      have e : g • (w₁ + w₂) = w₁ + w₂ := hv g
      rw [smul_add, h1 g w₁ hw₁, h2 g w₂ hw₂] at e
      have d : (χ₁ g : k) • w₁ - w₁ = w₂ - (χ₂ g : k) • w₂ := by
        rw [sub_eq_sub_iff_add_eq_add, e, add_comm]
      have m1 : (χ₁ g : k) • w₁ - w₁ ∈ W₁ ⊓ W₂ := by
        rw [Submodule.mem_inf]
        refine ⟨W₁.sub_mem (W₁.smul_mem _ hw₁) hw₁, ?_⟩
        rw [d]; exact W₂.sub_mem hw₂ (W₂.smul_mem _ hw₂)
      rw [hinf, Submodule.mem_bot] at m1
      have m2 := m1
      rw [d] at m2
      exact ⟨sub_eq_zero.mp m1, (sub_eq_zero.mp m2).symm⟩
    have f1 : w₁ ∈ W₁ ⊓ GaloisFixed k G V := by
      rw [Submodule.mem_inf]
      refine ⟨hw₁, fun g => ?_⟩
      rw [h1 g w₁ hw₁]; exact (comp g).1
    have f2 : w₂ ∈ W₂ ⊓ GaloisFixed k G V := by
      rw [Submodule.mem_inf]
      refine ⟨hw₂, fun g => ?_⟩
      rw [h2 g w₂ hw₂]; exact (comp g).2
    rw [char W₁ χ₁ h1 hn1, Submodule.mem_bot] at f1
    rw [char W₂ χ₂ h2 hn2, Submodule.mem_bot] at f2
    rw [f1, f2, add_zero]; exact Submodule.zero_mem _

theorem part5 : ∃ (G : Type) (_ : Group G) (V : Type) (_ : AddCommGroup V) (_ : Module Rat V)
        (_ : DistribMulAction G V) (_ : SMulCommClass G Rat V)
        (W₁ W₂ : Submodule Rat V),
      IsGaloisStable (G := G) W₁ ∧ IsGaloisStable (G := G) W₂ ∧
      W₁ ≠ ⊥ ∧ W₁ ≠ ⊤ ∧ W₂ ≠ ⊥ ∧ W₂ ≠ ⊤ ∧
      W₁ ⊔ W₂ = ⊤ ∧ W₁ ⊓ W₂ = ⊥ ∧
      GaloisFixed Rat G V = ⊥ := by
  refine ⟨ℤˣ, inferInstance, Rat × Rat, inferInstance, inferInstance, inferInstance,
    inferInstance, Submodule.prod ⊤ ⊥, Submodule.prod ⊥ ⊤, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g w hw
    exact (Submodule.prod ⊤ ⊥).smul_of_tower_mem g hw
  · intro g w hw
    exact (Submodule.prod ⊥ ⊤).smul_of_tower_mem g hw
  · intro h
    have : ((1 : Rat), (0 : Rat)) ∈ Submodule.prod (⊤ : Submodule Rat Rat) ⊥ := by
      simp [Submodule.mem_prod]
    rw [h, Submodule.mem_bot] at this
    simp at this
  · intro h
    have : ((0 : Rat), (1 : Rat)) ∈ Submodule.prod (⊤ : Submodule Rat Rat) ⊥ := by
      rw [h]; exact Submodule.mem_top
    simp [Submodule.mem_prod] at this
  · intro h
    have : ((0 : Rat), (1 : Rat)) ∈ Submodule.prod (⊥ : Submodule Rat Rat) ⊤ := by
      simp [Submodule.mem_prod]
    rw [h, Submodule.mem_bot] at this
    simp at this
  · intro h
    have : ((1 : Rat), (0 : Rat)) ∈ Submodule.prod (⊥ : Submodule Rat Rat) ⊤ := by
      rw [h]; exact Submodule.mem_top
    simp [Submodule.mem_prod] at this
  · rw [eq_top_iff]
    rintro ⟨a, b⟩ -
    have e : ((a, b) : Rat × Rat) = (a, 0) + (0, b) := by simp
    rw [e]
    apply Submodule.add_mem_sup <;> simp [Submodule.mem_prod]
  · rw [eq_bot_iff]
    rintro ⟨a, b⟩ h
    simp only [Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_bot] at h
    rw [Submodule.mem_bot]
    simp [h.1.2, h.2.1]
  · rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    have h : ((-1 : ℤˣ)) • v = v := hv (-1)
    rw [Units.neg_smul, one_smul, neg_eq_iff_add_eq_zero, ← two_smul ℚ v] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)

end X209w4A

theorem OMA.solution : type_of% @OMA.S_mo_421866.main :=
  ⟨X209w4A.part1, fun G _ p A _ _ hb => ⟨X209w4A.part2a G p A hb, X209w4A.part2b G p A hb⟩,
    X209w4A.part3, X209w4A.part4, X209w4A.part5⟩

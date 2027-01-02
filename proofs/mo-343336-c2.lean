import OMAStatements.S_mo_343336_c2
import Mathlib

namespace P343336

open OMA.S_mo_343336_c2 IsLocalRing Module

section Apartment

open scoped Pointwise

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Every scalar becomes integral after multiplication by a power of the uniformizer. -/
lemma clear_scalar {ϖ : R} (h : Irreducible ϖ) (c : K) :
    ∃ (N : ℕ) (r : R), (algebraMap R K ϖ) ^ N * c = algebraMap R K r := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) c
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨N, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 h
  refine ⟨N, ↑u⁻¹ * a, ?_⟩
  have h1 : algebraMap R K ϖ ≠ 0 := by simpa using h.ne_zero
  have h2 : algebraMap R K u ≠ 0 := by simp
  have h3 : algebraMap R K ↑u⁻¹ * algebraMap R K u = 1 := by rw [← map_mul]; simp
  rw [map_mul, map_mul, map_pow]
  field_simp
  linear_combination (-(algebraMap R K a)) * h3

lemma up {V : Type} [AddCommGroup V] [Module R V] {L : Submodule R V} {ϖ : R} {x : V} {N M : ℕ}
    (hNM : N ≤ M) (h : ϖ ^ N • x ∈ L) : ϖ ^ M • x ∈ L := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
  rw [add_comm, pow_add, mul_smul]
  exact L.smul_mem _ h

lemma clear_vec {n : ℕ} {ϖ : R} (h : Irreducible ϖ) (L : Submodule R (Fin n → K)) [L.IsLattice K]
    (x : Fin n → K) : ∃ N : ℕ, ϖ ^ N • x ∈ L := by
  have hx : x ∈ Submodule.span K (L : Set (Fin n → K)) := by
    rw [Submodule.IsLattice.span_eq_top]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨0, by simpa using hx⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    exact ⟨max N M, by
      rw [smul_add]; exact L.add_mem (up (le_max_left _ _) hN) (up (le_max_right _ _) hM)⟩
  | smul c x _ hx =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, r, hr⟩ := clear_scalar (K := K) h c
    refine ⟨N + M, ?_⟩
    have : ϖ ^ (N + M) • c • x = r • ϖ ^ N • x := by
      rw [← algebraMap_smul K (ϖ ^ (N + M)), ← algebraMap_smul K r, ← algebraMap_smul K (ϖ ^ N),
        smul_smul, smul_smul, ← hr, map_pow, map_pow]
      congr 1; ring
    rw [this]; exact L.smul_mem _ hN

lemma clear_lat {n : ℕ} {ϖ : R} (h : Irreducible ϖ) (L L' : Submodule R (Fin n → K))
    [L.IsLattice K] [L'.IsLattice K] : ∃ N : ℕ, ∀ x ∈ L', ϖ ^ N • x ∈ L := by
  obtain ⟨S, hS⟩ := Submodule.IsLattice.fg (A := K) (M := L')
  choose f hf using clear_vec (K := K) h L
  refine ⟨S.sup f, fun x hx => ?_⟩
  rw [← hS] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact up (Finset.le_sup hx) (hf x)
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact L.add_mem hx hy
  | smul c x _ hx => rw [smul_comm]; exact L.smul_mem _ hx

lemma span_basis {ι : Type} {V : Type} [AddCommGroup V] [Module R V] {L : Submodule R V}
    (b : Basis ι R L) : L = Submodule.span R (Set.range fun i => (b i : V)) := by
  have h := congrArg (Submodule.map L.subtype) b.span_eq
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h
  exact h.symm

lemma apartment {ϖ : R} (h : Irreducible ϖ) {n : ℕ} (L L' : Submodule R (Fin n → K))
    [L.IsLattice K] [L'.IsLattice K] :
    ∃ (e : Basis (Fin n) K (Fin n → K)) (m : Fin n → ℤ),
      L = Submodule.span R (Set.range e) ∧
      L' = Submodule.span R (Set.range fun i => (algebraMap R K ϖ) ^ m i • e i) := by
  have h1 : algebraMap R K ϖ ≠ 0 := by simpa using h.ne_zero
  obtain ⟨N, hN⟩ := clear_lat (K := K) h L L'
  let a : Kˣ := Units.mk0 ((algebraMap R K ϖ) ^ N) (pow_ne_zero _ h1)
  have ha : ∀ x : Fin n → K, a • x = ϖ ^ N • x := by
    intro x
    rw [← algebraMap_smul K (ϖ ^ N), map_pow]; rfl
  let P : Submodule R (Fin n → K) := a • L'
  have hP : P ≤ L := by
    rintro _ ⟨x, hx, rfl⟩
    have := hN x hx
    rw [← ha] at this
    exact this
  have hmem : ∀ x, x ∈ L' ↔ ϖ ^ N • x ∈ P := by
    intro x
    constructor
    · intro hx; rw [← ha]; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have h2 : a • y = a • x := hyx.trans (ha x).symm
      rwa [← smul_left_cancel a h2]
  have : P.IsLattice K := Submodule.IsLattice.smul K L' a
  have : Module.Free R L := Submodule.IsLattice.free K L
  have rL : finrank R L = n := by simpa using Submodule.IsLattice.finrank_of_pi K L
  have rP : finrank R P = n := by simpa using Submodule.IsLattice.finrank_of_pi K P
  let b : Basis (Fin n) R L := finBasisOfFinrankEq R L rL
  let eP := Submodule.comapSubtypeEquivOfLe hP
  obtain ⟨b', c, ab, hab⟩ := Submodule.exists_smith_normal_form_of_rank_eq
    (N := P.comap L.subtype) b (by rw [eP.finrank_eq, rP, rL])
  have hc : ∀ i, c i ≠ 0 := by
    intro i hi
    have h2 := hab i
    rw [hi, zero_smul] at h2
    exact ab.ne_zero i (Subtype.ext h2)
  choose k u hu using fun i => IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (hc i) h
  have hPs : P = Submodule.span R (Set.range fun i => c i • (b' i : Fin n → K)) := by
    have h2 := span_basis (ab.map eP)
    rw [h2]
    congr 2; ext1 i
    have h3 := congrArg Subtype.val (hab i)
    simpa [eP] using h3
  have hw : ∀ i, ϖ ^ N • ((algebraMap R K ϖ) ^ ((k i : ℤ) - N) • (b' i : Fin n → K))
      = (ϖ ^ k i) • (b' i : Fin n → K) := by
    intro i
    rw [← algebraMap_smul K (ϖ ^ N), ← algebraMap_smul K (ϖ ^ k i), smul_smul, map_pow, map_pow,
      zpow_sub₀ h1, zpow_natCast, zpow_natCast]
    congr 1
    field_simp
  have hcu : ∀ i, c i • (b' i : Fin n → K) = (u i : R) • ϖ ^ k i • (b' i : Fin n → K) := by
    intro i; rw [hu i, mul_smul]
  refine ⟨b'.extendOfIsLattice K, fun i => (k i : ℤ) - N, ?_, ?_⟩
  · have : ⇑(b'.extendOfIsLattice K) = fun i => (b' i : Fin n → K) := by
      ext1 i; exact Basis.extendOfIsLattice_apply K b' i
    rw [this]; exact span_basis b'
  · simp only [Basis.extendOfIsLattice_apply]
    apply le_antisymm
    · intro x hx
      have hx' := (hmem x).1 hx
      rw [hPs] at hx'
      have key : ∀ y ∈ Submodule.span R (Set.range fun i => c i • (b' i : Fin n → K)),
          ∃ z ∈ Submodule.span R (Set.range fun i =>
            (algebraMap R K ϖ) ^ ((k i : ℤ) - N) • (b' i : Fin n → K)), ϖ ^ N • z = y := by
        intro y hy
        have : Submodule.span R (Set.range fun i => c i • (b' i : Fin n → K)) ≤
            (Submodule.span R (Set.range fun i =>
            (algebraMap R K ϖ) ^ ((k i : ℤ) - N) • (b' i : Fin n → K))).map
              (LinearMap.lsmul R (Fin n → K) (ϖ ^ N)) := by
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          refine ⟨(u i : R) • ((algebraMap R K ϖ) ^ ((k i : ℤ) - N) • (b' i : Fin n → K)),
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
          simp only [LinearMap.lsmul_apply]
          rw [smul_comm, hw, hcu]
        obtain ⟨z, hz, hzy⟩ := this hy
        exact ⟨z, hz, hzy⟩
      obtain ⟨z, hz, hzx⟩ := key _ hx'
      have : z = x := by
        rw [← ha, ← ha] at hzx
        exact smul_left_cancel a hzx
      rwa [← this]
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine (hmem _).2 ?_
      rw [hw, hPs]
      have : ϖ ^ k i • (b' i : Fin n → K) = (↑(u i)⁻¹ : R) • c i • (b' i : Fin n → K) := by
        rw [hcu, smul_smul]; simp
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end Apartment

section Neighbours

variable (R : Type) [CommRing R] [IsLocalRing R]

lemma mem_red (l : Submodule (ResidueField R) (Fin 2 → ResidueField R)) (v : Fin 2 → R) :
    v ∈ reductionIn R l ↔ (fun i => residue R (v i)) ∈ l := Iff.rfl

lemma red_surj (w : Fin 2 → ResidueField R) : ∃ v : Fin 2 → R, (fun i => residue R (v i)) = w := by
  choose f hf using residue_surjective (R := R)
  exact ⟨fun i => f (w i), funext fun i => hf _⟩

lemma red_bot : maximalIdeal R • (⊤ : Submodule R (Fin 2 → R)) = reductionIn R ⊥ := by
  ext v
  rw [mem_red, Submodule.mem_bot]
  constructor
  · intro hv
    refine Submodule.smul_induction_on (p := fun v => (fun i => residue R (v i)) = 0) hv ?_ ?_
    · intro r hr x _
      funext i
      simp [(residue_eq_zero_iff r).2 hr]
    · intro x y hx hy
      funext i
      have h1 := congrFun hx i
      have h2 := congrFun hy i
      simp only [Pi.zero_apply] at h1 h2
      simp [h1, h2]
  · intro hv
    have : v = ∑ i, v i • (Pi.single i 1 : Fin 2 → R) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul ?_ trivial
    exact (residue_eq_zero_iff _).1 (congrFun hv i)

lemma red_le {l l' : Submodule (ResidueField R) (Fin 2 → ResidueField R)} :
    reductionIn R l ≤ reductionIn R l' ↔ l ≤ l' := by
  constructor
  · intro h w hw
    obtain ⟨v, rfl⟩ := red_surj R w
    exact h hw
  · intro h v hv; exact h hv

lemma red_lt {l l' : Submodule (ResidueField R) (Fin 2 → ResidueField R)} :
    reductionIn R l < reductionIn R l' ↔ l < l' := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, red_le, red_le]

lemma red_top : reductionIn R ⊤ = ⊤ := rfl

lemma line_iff (l : Submodule (ResidueField R) (Fin 2 → ResidueField R)) :
    finrank (ResidueField R) l = 1 ↔ ⊥ < l ∧ l < ⊤ := by
  have h2 : finrank (ResidueField R) (Fin 2 → ResidueField R) = 2 := by simp
  constructor
  · intro h
    refine ⟨bot_lt_iff_ne_bot.2 ?_, lt_top_iff_ne_top.2 ?_⟩
    · rintro rfl; simp at h
    · rintro rfl; rw [finrank_top, h2] at h; omega
  · rintro ⟨h, h'⟩
    have a := Submodule.finrank_lt_finrank_of_lt h
    have b := Submodule.finrank_lt_finrank_of_lt h'
    rw [finrank_bot] at a
    rw [finrank_top, h2] at b
    omega

lemma bij : Set.BijOn (reductionIn R) {l | finrank (ResidueField R) l = 1} (neighbours R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨h1, h2⟩ := (line_iff R l).1 hl
    refine ⟨?_, ?_⟩
    · rw [red_bot]; exact (red_lt R).2 h1
    · rw [← red_top]; exact (red_lt R).2 h2
  · intro l _ l' _ h
    exact le_antisymm ((red_le R).1 h.le) ((red_le R).1 h.ge)
  · rintro M ⟨h1, h2⟩
    let l : Submodule (ResidueField R) (Fin 2 → ResidueField R) :=
      { carrier := {w | ∃ v ∈ M, (fun i => residue R (v i)) = w}
        zero_mem' := ⟨0, M.zero_mem, by ext; simp⟩
        add_mem' := by
          rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
          exact ⟨v + w, M.add_mem hv hw, by ext; simp⟩
        smul_mem' := by
          rintro c _ ⟨v, hv, rfl⟩
          obtain ⟨r, rfl⟩ := residue_surjective c
          exact ⟨r • v, M.smul_mem _ hv, by ext; simp⟩ }
    have hl : reductionIn R l = M := by
      ext v
      rw [mem_red]
      constructor
      · rintro ⟨w, hw, h⟩
        have : v - w ∈ M := by
          apply h1.le
          rw [red_bot, mem_red, Submodule.mem_bot]
          ext i
          have := congrFun h i
          simp [this]
        simpa using M.add_mem this hw
      · intro hv; exact ⟨v, hv, rfl⟩
    refine ⟨l, (line_iff R l).2 ⟨?_, ?_⟩, hl⟩
    · rw [← red_lt R, hl, ← red_bot]; exact h1
    · rw [← red_lt R, hl, red_top]; exact h2

lemma fin_iff : (neighbours R).Finite ↔ Finite (ResidueField R) := by
  rw [← (bij R).finite_iff_finite]
  constructor
  · intro h
    have := h.to_subtype
    refine Finite.of_injective (β := {l : Submodule (ResidueField R) (Fin 2 → ResidueField R) |
      finrank (ResidueField R) l = 1}) (fun a => ⟨Submodule.span _ {![1, a]}, ?_⟩) ?_
    · exact finrank_span_singleton (by intro h; simpa using congrFun h 0)
    · intro a b hab
      have h1 := congrArg Subtype.val hab
      have h2 : (![1, a] : Fin 2 → ResidueField R) ∈ Submodule.span (ResidueField R) {![1, b]} := by
        have h3 : Submodule.span (ResidueField R) {![1, a]}
          = Submodule.span (ResidueField R) {![1, b]} := h1
        exact h3 ▸ Submodule.mem_span_singleton_self _
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h2
      have c0 := congrFun hc 0
      have c1 := congrFun hc 1
      simp at c0 c1
      rw [← c1, c0, one_mul]
  · intro h
    have : Finite {l : Submodule (ResidueField R) (Fin 2 → ResidueField R) //
      finrank (ResidueField R) l = 1} :=
      Finite.of_equiv _ (Projectivization.equivSubmodule (ResidueField R) (Fin 2 → ResidueField R))
    exact Set.toFinite
      {l : Submodule (ResidueField R) (Fin 2 → ResidueField R) | finrank (ResidueField R) l = 1}

lemma card_eq [Finite (ResidueField R)] :
    (neighbours R).ncard = Nat.card (ResidueField R) + 1 := by
  rw [← (bij R).ncard_eq, ← Projectivization.card_of_finrank_two (ResidueField R)
    (Fin 2 → ResidueField R) (by simp), ← Nat.card_coe_set_eq]
  exact (Nat.card_congr
    (Projectivization.equivSubmodule (ResidueField R) (Fin 2 → ResidueField R))).symm

end Neighbours

end P343336

theorem OMA.solution : type_of% @OMA.S_mo_343336_c2.main := by
  intro R _ _ _
  refine ⟨fun K _ _ _ ϖ h n L L' hL hL' => ?_, P343336.bij R, P343336.fin_iff R,
    fun _ => P343336.card_eq R⟩
  exact P343336.apartment h L L'

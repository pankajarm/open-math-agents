import OMAStatements.S_mo_463410

namespace OMA.P_mo_463410

open OMA.S_mo_463410

private lemma part1 {G : Type*} [Group G] (Q : ℕ → Type*) [∀ m, Group (Q m)]
    (π : ∀ m, G →* Q m) (ρ : ∀ m d, d ∣ m → Q m →* Q d)
    (H : Subgroup G) (hsys : IsAdelicReductionSystem Q π ρ) (hH : H.index ≠ 0)
    (m : ℕ) (hm : 1 ≤ m) :
    (H.map (π m)).index ∣ H.index ∧ (H.map (π m)).index ≤ H.index := by
  have hsurj : Function.Surjective (π m) := hsys.1 m hm
  have hle : H ≤ (H.map (π m)).comap (π m) := Subgroup.le_comap_map (π m) H
  have hdvd : ((H.map (π m)).comap (π m)).index ∣ H.index := Subgroup.index_dvd_of_le hle
  rw [Subgroup.index_comap_of_surjective _ hsurj] at hdvd
  exact ⟨hdvd, Nat.le_of_dvd (Nat.pos_of_ne_zero hH) hdvd⟩

private lemma part2 {G : Type*} [Group G] (Q : ℕ → Type*) [∀ m, Group (Q m)]
    (π : ∀ m, G →* Q m) (ρ : ∀ m d, d ∣ m → Q m →* Q d)
    (H : Subgroup G) (M : ℕ) (hsys : IsAdelicReductionSystem Q π ρ)
    (hcond : HasConductor π H M) (m : ℕ) (hm : 1 ≤ m) (hdvd : M ∣ m) :
    (H.map (π m)).index = H.index ∧
    H.map (π m) = (H.map (π M)).comap (ρ m M hdvd) := by
  have hsurj : Function.Surjective (π m) := hsys.1 m hm
  have hcomp : ∀ g : G, ρ m M hdvd (π m g) = π M g := hsys.2 m M hcond.1 hm hdvd
  have hker : (π m).ker ≤ H := by
    intro g hg
    apply hcond.2
    rw [MonoidHom.mem_ker] at hg ⊢
    rw [← hcomp g, hg, map_one]
  have hcomap : (H.map (π m)).comap (π m) = H := by
    ext g
    simp only [Subgroup.mem_comap, Subgroup.mem_map]
    constructor
    · rintro ⟨h, hh, hgh⟩
      have hmem : g * h⁻¹ ∈ (π m).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, ← hgh, mul_inv_cancel]
      have := mul_mem (hker hmem) hh
      simpa using this
    · intro hg
      exact ⟨g, hg, rfl⟩
  constructor
  · rw [← Subgroup.index_comap_of_surjective (H.map (π m)) hsurj, hcomap]
  · ext x
    simp only [Subgroup.mem_comap, Subgroup.mem_map]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, hg, (hcomp g).symm⟩
    · rintro ⟨h, hh, hEq⟩
      rcases hsurj x with ⟨g, rfl⟩
      rw [hcomp g] at hEq
      have hmem : g * h⁻¹ ∈ (π M).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, ← hEq, mul_inv_cancel]
      have hg : g ∈ H := by
        have := mul_mem (hcond.2 hmem) hh
        simpa using this
      exact ⟨g, hg, rfl⟩

private lemma part3 {N : Type*} [Group N] (C H : Subgroup N)
    (hC : C.index = 2) (hnot : ¬ H ≤ C) :
    H.index = (H.comap C.subtype).index := by
  have hne_exists : ∃ h0 : N, h0 ∈ H ∧ h0 ∉ C := by
    by_contra hall
    apply hnot
    intro x hx
    by_contra hxC
    exact hall ⟨x, hx, hxC⟩
  rcases hne_exists with ⟨h0, hh0H, hh0C⟩
  -- Construct a bijection (C ⧸ H.comap C.subtype) ≃ (N ⧸ H)
  let f : C ⧸ H.comap C.subtype → N ⧸ H :=
    Quotient.lift (fun c : C => (c.1 : N ⧸ H)) (by
      intro a b hab
      have hab' : a⁻¹ * b ∈ H.comap C.subtype := QuotientGroup.leftRel_apply.mp hab
      rw [QuotientGroup.eq]
      exact hab')
  have hfin : Finite (N ⧸ C) := Nat.finite_of_card_ne_zero (by rw [← Subgroup.index_eq_card, hC]; omega)
  have hcard : Nat.card (N ⧸ C) = 2 := by rw [← Subgroup.index_eq_card, hC]
  have hcoset_eq : ∀ a b : N, a ∉ C → b ∉ C → (a : N ⧸ C) = (b : N ⧸ C) := by
    intro a b ha hb
    have h1a : ((1 : N) : N ⧸ C) ≠ (a : N ⧸ C) := by
      intro h
      have : (1 : N)⁻¹ * a ∈ C := QuotientGroup.eq.mp h
      simpa using ha (by simpa using this)
    have h1b : ((1 : N) : N ⧸ C) ≠ (b : N ⧸ C) := by
      intro h
      have : (1 : N)⁻¹ * b ∈ C := QuotientGroup.eq.mp h
      simpa using hb (by simpa using this)
    by_contra hab
    -- Three distinct elements in N ⧸ C contradicts Nat.card (N ⧸ C) = 2
    let g : Fin 3 → N ⧸ C := fun i =>
      match i.1 with
      | 0 => ((1 : N) : N ⧸ C)
      | 1 => (a : N ⧸ C)
      | _ => (b : N ⧸ C)
    have hginj : Function.Injective g := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hi3 with rfl | rfl | rfl <;> rcases hj3 with rfl | rfl | rfl <;> simp [g] at hij ⊢
      · exact absurd hij h1a
      · exact absurd hij h1b
      · exact absurd hij.symm h1a
      · exact absurd hij hab
      · exact absurd hij.symm h1b
      · exact absurd hij.symm hab
    have hle : 3 ≤ Nat.card (N ⧸ C) := by
      have := Nat.card_le_card_of_injective g hginj
      simpa using this
    omega
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      refine Quotient.inductionOn₂' x y (fun a b hab => ?_) hxy
      change (a.1 : N ⧸ H) = (b.1 : N ⧸ H) at hab
      rw [QuotientGroup.eq]
      have hab' : a.1⁻¹ * b.1 ∈ H := QuotientGroup.eq.mp hab
      exact hab'
    · intro q
      refine Quotient.inductionOn' q (fun n => ?_)
      by_cases hn : n ∈ C
      · exact ⟨QuotientGroup.mk ⟨n, hn⟩, rfl⟩
      · have hninv : n⁻¹ ∉ C := fun h => hn (by simpa using inv_mem h)
        have heq : ((n⁻¹ : N) : N ⧸ C) = (h0 : N ⧸ C) := hcoset_eq n⁻¹ h0 hninv hh0C
        have hnh0 : n * h0 ∈ C := by
          have := QuotientGroup.eq.mp heq
          simpa using this
        refine ⟨QuotientGroup.mk ⟨n * h0, hnh0⟩, ?_⟩
        change ((n * h0 : N) : N ⧸ H) = (n : N ⧸ H)
        rw [QuotientGroup.eq]
        have : (n * h0)⁻¹ * n = h0⁻¹ := by
          rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        rw [this]
        exact inv_mem hh0H
  rw [Subgroup.index_eq_card, Subgroup.index_eq_card]
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm

private lemma part4 :
    ∃ (G : Type) (_ : Group G) (Q : ℕ → Type) (_ : ∀ m, Group (Q m))
      (π : ∀ m, G →* Q m) (ρ : ∀ m d, d ∣ m → Q m →* Q d)
      (H : Subgroup G),
      IsAdelicReductionSystem Q π ρ ∧
      ∀ B : ℕ, ∃ m : ℕ, 1 ≤ m ∧ B < (H.map (π m)).index := by
  let G := Multiplicative ℤ
  let K : ℕ → Subgroup G := fun m => Subgroup.zpowers (Multiplicative.ofAdd (m : ℤ))
  let Q : ℕ → Type := fun m => G ⧸ K m
  let π : ∀ m, G →* Q m := fun m => QuotientGroup.mk' (K m)
  have hK_le : ∀ m d : ℕ, d ∣ m → K m ≤ K d := by
    intro m d ⟨k, hk⟩
    rw [Subgroup.zpowers_le]
    refine ⟨(k : ℤ), ?_⟩
    change Multiplicative.ofAdd ((k : ℤ) * (d : ℤ)) = Multiplicative.ofAdd (m : ℤ)
    congr 1
    have : (m : ℤ) = (d : ℤ) * (k : ℤ) := by exact_mod_cast hk
    rw [Int.mul_comm]; exact this.symm
  let ρ : ∀ m d, d ∣ m → Q m →* Q d := fun m d h =>
    QuotientGroup.map (K m) (K d) (MonoidHom.id G) (by
      intro x hx
      simpa using hK_le m d h hx)
  refine ⟨G, inferInstance, Q, fun _ => inferInstance, π, ρ, ⊥, ?_, ?_⟩
  · constructor
    · intro m _
      exact QuotientGroup.mk'_surjective (K m)
    · intro m d _ _ h g
      rfl
  · intro B
    refine ⟨B + 1, by omega, ?_⟩
    have hmap : (⊥ : Subgroup G).map (π (B + 1)) = ⊥ := Subgroup.map_bot (π (B + 1))
    rw [hmap, Subgroup.index_bot]
    -- Show Q (B + 1) is finite and has card ≥ B + 1
    let g : Fin (B + 1) → Q (B + 1) := fun i => π (B + 1) (Multiplicative.ofAdd (i.1 : ℤ))
    have hsurj_g : Function.Surjective g := by
      intro q
      rcases QuotientGroup.mk'_surjective (K (B + 1)) q with ⟨x, rfl⟩
      let n : ℤ := Multiplicative.toAdd x
      have hpos : (0 : ℤ) < (B + 1 : ℕ) := by omega
      let r : ℤ := n % (B + 1 : ℕ)
      have hr0 : 0 ≤ r := Int.emod_nonneg n (by omega)
      have hrlt : r < (B + 1 : ℕ) := Int.emod_lt_of_pos n hpos
      refine ⟨⟨r.toNat, by omega⟩, ?_⟩
      change QuotientGroup.mk (Multiplicative.ofAdd (r.toNat : ℤ)) = QuotientGroup.mk x
      rw [QuotientGroup.eq]
      refine ⟨n / (B + 1 : ℕ), ?_⟩
      change ((n / (B + 1 : ℕ)) * (B + 1 : ℕ) : ℤ) = -(r.toNat : ℤ) + n
      have hto : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
      have hdiv : (B + 1 : ℕ) * (n / (B + 1 : ℕ)) + r = n := Int.mul_ediv_add_emod n (B + 1 : ℕ)
      rw [hto, Int.mul_comm]
      omega
    have hfin : Finite (Q (B + 1)) := Finite.of_surjective g hsurj_g
    have hinj : Function.Injective g := by
      intro i j hij
      have hmem : (Multiplicative.ofAdd (i.1 : ℤ))⁻¹ * Multiplicative.ofAdd (j.1 : ℤ) ∈ K (B + 1) :=
        QuotientGroup.eq.mp hij
      rcases hmem with ⟨k, hk⟩
      have heq : k * ((B + 1 : ℕ) : ℤ) = (j.1 : ℤ) - (i.1 : ℤ) := by
        have hk' : k • ((B + 1 : ℕ) : ℤ) = -(i.1 : ℤ) + (j.1 : ℤ) := hk
        rw [zsmul_eq_mul, Int.cast_id] at hk'
        rw [hk']
        omega
      have hk0 : k = 0 := by
        have hi : (i.1 : ℤ) < (B + 1 : ℕ) := by exact_mod_cast i.2
        have hj : (j.1 : ℤ) < (B + 1 : ℕ) := by exact_mod_cast j.2
        by_cases h1 : k ≥ 1
        · have := Int.mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (B + 1 : ℕ) by omega); omega
        · by_cases h2 : k ≤ -1
          · have := Int.mul_le_mul_of_nonneg_right h2 (show (0 : ℤ) ≤ (B + 1 : ℕ) by omega); omega
          · omega
      subst hk0
      ext
      omega
    have hle : B + 1 ≤ Nat.card (Q (B + 1)) := by
      have := Nat.card_le_card_of_injective g hinj
      simpa using this
    omega

end OMA.P_mo_463410

open OMA.P_mo_463410 in
theorem OMA.solution : type_of% @OMA.S_mo_463410.main :=
  ⟨fun _ _ Q _ π ρ H hsys hH m hm => part1 Q π ρ H hsys hH m hm,
   fun _ _ Q _ π ρ H M hsys hcond m hm hdvd => part2 Q π ρ H M hsys hcond m hm hdvd,
   fun _ _ C H hC hnot => part3 C H hC hnot,
   part4⟩

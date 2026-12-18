import OMAStatements.S_mo_46830
import Mathlib
-- Credit: @pankajarm

namespace OMA.X242w2D

open OMA.S_mo_46830 Submodule

section Generic

variable {V : Type} [AddCommGroup V] [Module ℝ V] {B H D Z : Submodule ℝ V}

theorem cB (hBH : Disjoint B H) (hZ : B ⊔ H = Z) (hZD : IsCompl Z D) : IsCompl B (H ⊔ D) := by
  subst hZ
  exact Disjoint.isCompl_sup_right_of_isCompl_sup_left hBH hZD

theorem cH (hBH : Disjoint B H) (hZ : B ⊔ H = Z) (hZD : IsCompl Z D) : IsCompl H (B ⊔ D) := by
  subst hZ
  rw [sup_comm] at hZD
  exact Disjoint.isCompl_sup_right_of_isCompl_sup_left hBH.symm hZD

theorem decomp3 (hZ : B ⊔ H = Z) (hZD : IsCompl Z D) (x : V) :
    ∃ b ∈ B, ∃ h ∈ H, ∃ e ∈ D, x = b + h + e := by
  have hx : x ∈ (B ⊔ H) ⊔ D := by
    rw [hZ, hZD.codisjoint.eq_top]
    exact mem_top
  obtain ⟨y, hy, e, he, rfl⟩ := mem_sup.1 hx
  obtain ⟨b, hb, h, hh, rfl⟩ := mem_sup.1 hy
  exact ⟨b, hb, h, hh, e, he, rfl⟩

end Generic

structure Dat {C : ℕ → Type} [∀ i, AddCommGroup (C i)] [∀ i, Module ℝ (C i)]
    (d : ∀ i, C i →ₗ[ℝ] C (i+1)) where
  D : ∀ n, Submodule ℝ (C n)
  hD : ∀ n, IsCompl (LinearMap.ker (d n)) (D n)
  H : ∀ n, Submodule ℝ (C (n+1))
  hH1 : ∀ n, Disjoint (LinearMap.range (d n)) (H n)
  hH2 : ∀ n, LinearMap.range (d n) ⊔ H n = LinearMap.ker (d (n+1))

theorem exists_dat {C : ℕ → Type} [∀ i, AddCommGroup (C i)] [∀ i, Module ℝ (C i)]
    (d : ∀ i, C i →ₗ[ℝ] C (i+1)) (hdd : ∀ i x, d (i+1) (d i x) = 0) : Nonempty (Dat d) := by
  have hD : ∀ n, ∃ D : Submodule ℝ (C n), IsCompl (LinearMap.ker (d n)) D :=
    fun n => Submodule.exists_isCompl _
  choose D hD using hD
  have hH : ∀ n, ∃ H : Submodule ℝ (C (n+1)), Disjoint (LinearMap.range (d n)) H ∧
      LinearMap.range (d n) ⊔ H = LinearMap.ker (d (n+1)) := by
    intro n
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range (d n))
    have hle : LinearMap.range (d n) ≤ LinearMap.ker (d (n+1)) := by
      rintro _ ⟨y, rfl⟩
      exact hdd n y
    refine ⟨W ⊓ LinearMap.ker (d (n+1)), hW.disjoint.mono_right inf_le_left, ?_⟩
    rw [← sup_inf_assoc_of_le W hle, hW.codisjoint.eq_top, top_inf_eq]
  choose H hH1 hH2 using hH
  exact ⟨⟨D, hD, H, hH1, hH2⟩⟩

section Main

variable {C : ℕ → Type} [∀ i, AddCommGroup (C i)] [∀ i, Module ℝ (C i)]
    {d : ∀ i, C i →ₗ[ℝ] C (i+1)} (S : Dat d)

theorem hBn (n : ℕ) : IsCompl (LinearMap.range (d n)) (S.H n ⊔ S.D (n+1)) :=
  cB (S.hH1 n) (S.hH2 n) (S.hD (n+1))

theorem hHn (n : ℕ) : IsCompl (S.H n) (LinearMap.range (d n) ⊔ S.D (n+1)) :=
  cH (S.hH1 n) (S.hH2 n) (S.hD (n+1))

/-- projection onto D n along the kernel -/
noncomputable def πD (n : ℕ) : C n →ₗ[ℝ] C n := (S.D n).projection _ (S.hD n).symm

noncomputable def πH (n : ℕ) : C (n+1) →ₗ[ℝ] C (n+1) := (S.H n).projection _ (hHn S n)

noncomputable def πB (n : ℕ) : C (n+1) →ₗ[ℝ] C (n+1) :=
  (LinearMap.range (d n)).projection _ (hBn S n)

noncomputable def ρ (n : ℕ) : C (n+1) →ₗ[ℝ] LinearMap.range (d n) :=
  (LinearMap.range (d n)).projectionOnto _ (hBn S n)

noncomputable def dres (n : ℕ) : S.D n →ₗ[ℝ] LinearMap.range (d n) :=
  ((d n).domRestrict (S.D n)).codRestrict (LinearMap.range (d n))
    (fun x => LinearMap.mem_range_self (d n) x)

theorem d_πD (n : ℕ) (y : C n) : d n (πD S n y) = d n y := by
  have := projection_add_projection_eq_self (S.hD n) y
  have hk : d n ((LinearMap.ker (d n)).projection _ (S.hD n) y) = 0 :=
    LinearMap.mem_ker.1 (projection_apply_mem _ _)
  conv_rhs => rw [← this]
  rw [map_add, hk, zero_add]
  rfl

theorem dres_bij (n : ℕ) : Function.Bijective (dres S n) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : (x : C n) ∈ LinearMap.ker (d n) := by
      have := congrArg Subtype.val hx
      exact this
    have := (S.hD n).disjoint.le_bot ⟨h1, x.2⟩
    exact Subtype.ext this
  · rintro ⟨_, y, rfl⟩
    refine ⟨⟨πD S n y, projection_apply_mem _ _⟩, ?_⟩
    apply Subtype.ext
    exact d_πD S n y

noncomputable def eD (n : ℕ) : S.D n ≃ₗ[ℝ] LinearMap.range (d n) :=
  LinearEquiv.ofBijective (dres S n) (dres_bij S n)

noncomputable def δ (n : ℕ) : C (n+1) →ₗ[ℝ] C n :=
  (S.D n).subtype ∘ₗ (eD S n).symm.toLinearMap ∘ₗ ρ S n

theorem δ_mem (n : ℕ) (x : C (n+1)) : δ S n x ∈ S.D n := by
  simp [δ]

theorem δ_zero_of_mem (n : ℕ) (x : C (n+1)) (hx : x ∈ S.H n ⊔ S.D (n+1)) : δ S n x = 0 := by
  simp only [δ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [ρ, projectionOnto_apply_of_mem_right _ hx]
  simp

theorem d_δ (n : ℕ) (x : C (n+1)) : d n (δ S n x) = πB S n x := by
  simp only [δ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype]
  have := congrArg Subtype.val ((eD S n).apply_symm_apply (ρ S n x))
  exact this

theorem δ_d (n : ℕ) (y : C n) : δ S n (d n y) = πD S n y := by
  have h1 : ρ S n (d n y) = ⟨d n y, LinearMap.mem_range_self _ _⟩ :=
    projectionOnto_apply_of_mem_left _ _
  have h2 : (eD S n).symm ⟨d n y, LinearMap.mem_range_self _ _⟩ =
      ⟨πD S n y, projection_apply_mem _ _⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    apply Subtype.ext
    exact (d_πD S n y).symm
  simp only [δ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [h1, h2]
  rfl

theorem δ_eq_zero_iff (n : ℕ) (x : C (n+1)) : δ S n x = 0 ↔ πB S n x = 0 := by
  simp only [δ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [Submodule.coe_subtype, ZeroMemClass.coe_eq_zero, LinearEquiv.map_eq_zero_iff]
  simp only [πB, ρ, projection_apply]
  rw [ZeroMemClass.coe_eq_zero]

theorem decomp (n : ℕ) (x : C (n+1)) : x = πB S n x + πH S n x + πD S (n+1) x := by
  obtain ⟨b, hb, h, hh, e, he, rfl⟩ := decomp3 (S.hH2 n) (S.hD (n+1)) x
  have hb1 : πB S n b = b := projection_apply_of_mem_left _ hb
  have hb2 : πH S n b = 0 := projection_apply_of_mem_right _ (mem_sup_left hb)
  have hb3 : πD S (n+1) b = 0 := projection_apply_of_mem_right _ (by
    rw [← S.hH2 n]; exact mem_sup_left hb)
  have hh1 : πB S n h = 0 := projection_apply_of_mem_right _ (mem_sup_left hh)
  have hh2 : πH S n h = h := projection_apply_of_mem_left _ hh
  have hh3 : πD S (n+1) h = 0 := projection_apply_of_mem_right _ (by
    rw [← S.hH2 n]; exact mem_sup_right hh)
  have he1 : πB S n e = 0 := projection_apply_of_mem_right _ (mem_sup_right he)
  have he2 : πH S n e = 0 := projection_apply_of_mem_right _ (mem_sup_right he)
  have he3 : πD S (n+1) e = e := projection_apply_of_mem_left _ he
  simp only [map_add, hb1, hb2, hb3, hh1, hh2, hh3, he1, he2, he3]
  abel

theorem πH_of_range (n : ℕ) (x : C (n+1)) (hx : x ∈ LinearMap.range (d n)) : πH S n x = 0 :=
  projection_apply_of_mem_right _ (mem_sup_left hx)

theorem πH_of_D (n : ℕ) (x : C (n+1)) (hx : x ∈ S.D (n+1)) : πH S n x = 0 :=
  projection_apply_of_mem_right _ (mem_sup_right hx)

theorem πD_of_ker (n : ℕ) (x : C n) (hx : d n x = 0) : πD S n x = 0 :=
  projection_apply_of_mem_right _ hx

theorem πD_eq_zero_iff (n : ℕ) (x : C n) : πD S n x = 0 ↔ d n x = 0 :=
  projection_apply_eq_zero_iff _

theorem πD_of_D (n : ℕ) (x : C n) (hx : x ∈ S.D n) : πD S n x = x :=
  projection_apply_of_mem_left _ hx

theorem πH_of_H (n : ℕ) (x : C (n+1)) (hx : x ∈ S.H n) : πH S n x = x :=
  projection_apply_of_mem_left _ hx

theorem πH_mem (n : ℕ) (x : C (n+1)) : πH S n x ∈ S.H n := projection_apply_mem _ _

theorem πB_mem (n : ℕ) (x : C (n+1)) : πB S n x ∈ LinearMap.range (d n) :=
  projection_apply_mem _ _

theorem πD_mem (n : ℕ) (x : C n) : πD S n x ∈ S.D n := projection_apply_mem _ _

end Main

section Metric

variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem pair_zero_left (g : MetricForm E) (y : E) : g.pair 0 y = 0 := by
  have := g.scale 0 0 y
  rw [zero_smul, zero_mul] at this
  exact this

theorem pair_zero_right (g : MetricForm E) (y : E) : g.pair y 0 = 0 := by
  rw [g.sym]; exact pair_zero_left g y

end Metric

section Final

variable {C : ℕ → Type} [∀ i, AddCommGroup (C i)] [∀ i, Module ℝ (C i)]
    {d : ∀ i, C i →ₗ[ℝ] C (i+1)} (S : Dat d)

theorem πB_of_H (n : ℕ) (x : C (n+1)) (hx : x ∈ S.H n) : πB S n x = 0 :=
  projection_apply_of_mem_right _ (mem_sup_left hx)

theorem πD_of_H (n : ℕ) (x : C (n+1)) (hx : x ∈ S.H n) : πD S (n+1) x = 0 :=
  projection_apply_of_mem_right _ (by rw [← S.hH2 n]; exact mem_sup_right hx)

theorem πB_ker (n : ℕ) (x : C (n+1)) : d (n+1) (πB S n x) = 0 := by
  have : πB S n x ∈ LinearMap.ker (d (n+1)) := by
    rw [← S.hH2 n]; exact mem_sup_left (πB_mem S n x)
  exact this

theorem sum_zero_iff (n : ℕ) (x : C (n+1)) :
    πB S n x + πD S (n+1) x = 0 ↔ πD S (n+1) x = 0 ∧ πB S n x = 0 := by
  constructor
  · intro h
    have e : πD S (n+1) x = -πB S n x := eq_neg_of_add_eq_zero_right h
    have hk : πD S (n+1) x ∈ LinearMap.ker (d (n+1)) := by
      rw [e]
      exact neg_mem (πB_ker S n x)
    have h0 : πD S (n+1) x = 0 := (S.hD (n+1)).disjoint.le_bot ⟨hk, πD_mem S (n+1) x⟩
    refine ⟨h0, ?_⟩
    rw [h0, add_zero] at h
    exact h
  · rintro ⟨h1, h2⟩
    rw [h1, h2, add_zero]

noncomputable def gm (G : ∀ i, MetricForm (C i)) (n : ℕ) : MetricForm (C (n+1)) where
  pair x y := (G n).pair (δ S n x) (δ S n y) + (G (n+1)).pair (πH S n x) (πH S n y) +
    (G (n+1)).pair (πD S (n+1) x) (πD S (n+1) y)
  sym x y := by
    rw [(G n).sym (δ S n x), (G (n+1)).sym (πH S n x), (G (n+1)).sym (πD S (n+1) x)]
  add x y z := by
    simp only [map_add, (G _).add]
    ring
  scale r x y := by
    simp only [map_smul, (G _).scale]
    ring
  nn x := add_nonneg (add_nonneg ((G n).nn _) ((G (n+1)).nn _)) ((G (n+1)).nn _)
  definite x hx := by
    have a1 := (G n).nn (δ S n x)
    have a2 := (G (n+1)).nn (πH S n x)
    have a3 := (G (n+1)).nn (πD S (n+1) x)
    have b1 := (G n).definite (δ S n x) (by linarith)
    have b2 := (G (n+1)).definite (πH S n x) (by linarith)
    have b3 := (G (n+1)).definite (πD S (n+1) x) (by linarith)
    rw [δ_eq_zero_iff] at b1
    rw [decomp S n x, b1, b2, b3]
    simp

end Final

end OMA.X242w2D

open OMA.X242w2D in
theorem OMA.solution : type_of% @OMA.S_mo_46830.main := by
  intro C _ _ d hdd G
  obtain ⟨S⟩ := exists_dat d hdd
  refine ⟨δ S, gm S G, ?_, ?_, ?_⟩
  · intro i x
    exact δ_zero_of_mem S i _ (Submodule.mem_sup_right (δ_mem S (i+1) x))
  · intro i x y
    show (G (i+1)).pair (δ S (i+1) (d (i+1) x)) (δ S (i+1) y) +
        (G (i+2)).pair (πH S (i+1) (d (i+1) x)) (πH S (i+1) y) +
        (G (i+2)).pair (πD S (i+2) (d (i+1) x)) (πD S (i+2) y) =
      (G i).pair (δ S i x) (δ S i (δ S (i+1) y)) +
        (G (i+1)).pair (πH S i x) (πH S i (δ S (i+1) y)) +
        (G (i+1)).pair (πD S (i+1) x) (πD S (i+1) (δ S (i+1) y))
    rw [δ_d S (i+1) x, πH_of_range S (i+1) _ (LinearMap.mem_range_self _ _),
      πD_of_ker S (i+2) _ (hdd (i+1) x),
      δ_zero_of_mem S i _ (Submodule.mem_sup_right (δ_mem S (i+1) y)),
      πH_of_D S i _ (δ_mem S (i+1) y), πD_of_D S (i+1) _ (δ_mem S (i+1) y)]
    simp only [pair_zero_left, pair_zero_right]
    ring
  · intro i
    intro Δ
    have hΔ : ∀ x, Δ x = πB S i x + πD S (i+1) x := by
      intro x
      show d i (δ S i x) + δ S (i+1) (d (i+1) x) = _
      rw [d_δ, δ_d]
    have key : ∀ x, Δ x = 0 ↔ d (i+1) x = 0 ∧ δ S i x = 0 := by
      intro x
      rw [hΔ, sum_zero_iff, πD_eq_zero_iff, δ_eq_zero_iff]
    refine ⟨key, ?_⟩
    intro x hx
    refine ⟨πH S i x, ⟨?_, ?_⟩, ?_⟩
    · rw [hΔ, πB_of_H S i _ (πH_mem S i x), πD_of_H S i _ (πH_mem S i x), add_zero]
    · obtain ⟨y, hy⟩ := πB_mem S i x
      refine ⟨y, ?_⟩
      have := decomp S i x
      rw [πD_of_ker S (i+1) x hx, add_zero] at this
      rw [hy]
      nth_rewrite 1 [this]
      abel
    · rintro h' ⟨hh', y, hy⟩
      rw [key] at hh'
      obtain ⟨h1, h2⟩ := hh'
      rw [δ_eq_zero_iff] at h2
      have e1 : h' = πH S i h' := by
        have := decomp S i h'
        rw [h2, πD_of_ker S (i+1) h' h1, zero_add, add_zero] at this
        exact this
      have e2 : πH S i (x - h') = 0 := by
        rw [hy]
        exact πH_of_range S i _ (LinearMap.mem_range_self _ _)
      rw [map_sub, sub_eq_zero] at e2
      rw [e1, e2]

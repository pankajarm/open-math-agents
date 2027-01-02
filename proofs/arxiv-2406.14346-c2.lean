import OMAStatements.S_arxiv_2406_14346_c2

/-! The first conjunct reuses the merged proof of arxiv-2406.14346 (by @pankajarm) word for word,
in a renamed namespace. The freeness: F_2 maps to a semidirect product of the free group on the
nonzero integers by Z, under which each x^n y^(-n) goes to the basis element n; so the lift from the
free group on the nonzero integers has a left inverse on its image and is injective. -/

namespace OMA.P2406c2a

noncomputable def φ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ : Fin 2 => Multiplicative.ofAdd (1 : ℤ))

def H : Subgroup (FreeGroup (Fin 2)) :=
  Subgroup.closure (Set.range fun n : ℤ =>
    (FreeGroup.of (0 : Fin 2)) ^ n * (FreeGroup.of (1 : Fin 2)) ^ (-n))

lemma gen_mem (n : ℤ) :
    (FreeGroup.of (0 : Fin 2)) ^ n * (FreeGroup.of (1 : Fin 2)) ^ (-n) ∈ H :=
  Subgroup.subset_closure ⟨n, rfl⟩

lemma conj_y (h : FreeGroup (Fin 2)) (hh : h ∈ H) :
    FreeGroup.of 1 * h * (FreeGroup.of 1)⁻¹ ∈ H ∧
      (FreeGroup.of 1)⁻¹ * h * FreeGroup.of 1 ∈ H := by
  induction hh using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨n, rfl⟩ := hg
    constructor
    · have e : FreeGroup.of (1 : Fin 2) * ((FreeGroup.of (0 : Fin 2)) ^ n *
          (FreeGroup.of (1 : Fin 2)) ^ (-n)) * (FreeGroup.of 1)⁻¹ =
          ((FreeGroup.of (0 : Fin 2)) ^ (1 : ℤ) * (FreeGroup.of (1 : Fin 2)) ^ (-(1 : ℤ)))⁻¹ *
          ((FreeGroup.of (0 : Fin 2)) ^ (n + 1) * (FreeGroup.of (1 : Fin 2)) ^ (-(n + 1))) := by
        group
      rw [e]
      exact H.mul_mem (H.inv_mem (gen_mem 1)) (gen_mem (n + 1))
    · have e : (FreeGroup.of (1 : Fin 2))⁻¹ * ((FreeGroup.of (0 : Fin 2)) ^ n *
          (FreeGroup.of (1 : Fin 2)) ^ (-n)) * FreeGroup.of 1 =
          ((FreeGroup.of (0 : Fin 2)) ^ (-1 : ℤ) * (FreeGroup.of (1 : Fin 2)) ^ (-(-1 : ℤ)))⁻¹ *
          ((FreeGroup.of (0 : Fin 2)) ^ (n - 1) * (FreeGroup.of (1 : Fin 2)) ^ (-(n - 1))) := by
        group
      rw [e]
      exact H.mul_mem (H.inv_mem (gen_mem (-1))) (gen_mem (n - 1))
  | one => simp [H.one_mem]
  | mul a b _ _ ha hb =>
    constructor
    · have e : FreeGroup.of (1 : Fin 2) * (a * b) * (FreeGroup.of 1)⁻¹ =
          (FreeGroup.of 1 * a * (FreeGroup.of 1)⁻¹) * (FreeGroup.of 1 * b * (FreeGroup.of 1)⁻¹) := by
        group
      rw [e]; exact H.mul_mem ha.1 hb.1
    · have e : (FreeGroup.of (1 : Fin 2))⁻¹ * (a * b) * FreeGroup.of 1 =
          ((FreeGroup.of 1)⁻¹ * a * FreeGroup.of 1) * ((FreeGroup.of 1)⁻¹ * b * FreeGroup.of 1) := by
        group
      rw [e]; exact H.mul_mem ha.2 hb.2
  | inv a _ ha =>
    constructor
    · have e : FreeGroup.of (1 : Fin 2) * a⁻¹ * (FreeGroup.of 1)⁻¹ =
          (FreeGroup.of 1 * a * (FreeGroup.of 1)⁻¹)⁻¹ := by group
      rw [e]; exact H.inv_mem ha.1
    · have e : (FreeGroup.of (1 : Fin 2))⁻¹ * a⁻¹ * FreeGroup.of 1 =
          ((FreeGroup.of 1)⁻¹ * a * FreeGroup.of 1)⁻¹ := by group
      rw [e]; exact H.inv_mem ha.2

lemma conj_pow (k : ℤ) : ∀ h ∈ H,
    (FreeGroup.of (1 : Fin 2)) ^ k * h * (FreeGroup.of 1) ^ (-k) ∈ H := by
  induction k using Int.induction_on with
  | zero => intro h hh; simp [hh]
  | succ k ih =>
    intro h hh
    have e : (FreeGroup.of (1 : Fin 2)) ^ ((k : ℤ) + 1) * h * (FreeGroup.of 1) ^ (-((k : ℤ) + 1)) =
        FreeGroup.of 1 * ((FreeGroup.of (1 : Fin 2)) ^ (k : ℤ) * h * (FreeGroup.of 1) ^ (-(k : ℤ))) *
          (FreeGroup.of 1)⁻¹ := by group
    rw [e]; exact (conj_y _ (ih h hh)).1
  | pred k ih =>
    intro h hh
    have e : (FreeGroup.of (1 : Fin 2)) ^ (-(k : ℤ) - 1) * h * (FreeGroup.of 1) ^ (-(-(k : ℤ) - 1)) =
        (FreeGroup.of 1)⁻¹ * ((FreeGroup.of (1 : Fin 2)) ^ (-(k : ℤ)) * h *
          (FreeGroup.of 1) ^ (-(-(k : ℤ)))) * FreeGroup.of 1 := by group
    rw [e]; exact (conj_y _ (ih h hh)).2

lemma key (w : FreeGroup (Fin 2)) : w * (FreeGroup.of (1 : Fin 2)) ^ (-(Multiplicative.toAdd (φ w))) ∈ H := by
  induction w using FreeGroup.induction_on with
  | C1 => simp [H.one_mem]
  | of i =>
    fin_cases i
    · simpa [φ] using gen_mem 1
    · simp [φ, H.one_mem]
  | inv_of i _ =>
    fin_cases i
    · simpa [φ] using gen_mem (-1)
    · simp [φ, H.one_mem]
  | mul u v hu hv =>
    have e : u * v * (FreeGroup.of (1 : Fin 2)) ^ (-(Multiplicative.toAdd (φ (u * v)))) =
        (u * (FreeGroup.of (1 : Fin 2)) ^ (-(Multiplicative.toAdd (φ u)))) *
        ((FreeGroup.of (1 : Fin 2)) ^ (Multiplicative.toAdd (φ u)) *
          (v * (FreeGroup.of (1 : Fin 2)) ^ (-(Multiplicative.toAdd (φ v)))) *
          (FreeGroup.of (1 : Fin 2)) ^ (-(Multiplicative.toAdd (φ u)))) := by
      rw [map_mul, toAdd_mul]
      group
    rw [e]
    exact H.mul_mem hu (conj_pow _ _ hv)

end OMA.P2406c2a

private theorem OMA.P2406c2a.parent_main :
    (FreeGroup.lift (fun _ : Fin 2 => Multiplicative.ofAdd (1 : ℤ))).ker =
      Subgroup.closure (Set.range fun n : ℤ =>
        (FreeGroup.of (0 : Fin 2)) ^ n * (FreeGroup.of (1 : Fin 2)) ^ (-n)) := by
  apply le_antisymm
  · intro w hw
    have h := OMA.P2406c2a.key w
    have h0 : Multiplicative.toAdd (OMA.P2406c2a.φ w) = 0 := by
      rw [MonoidHom.mem_ker] at hw
      simp [OMA.P2406c2a.φ, hw]
    rw [h0] at h
    simpa [OMA.P2406c2a.H] using h
  · rw [Subgroup.closure_le]
    rintro _ ⟨n, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    simp

namespace OMA.P2406c2

abbrev S := {n : ℤ // n ≠ 0}

noncomputable def g (n : ℤ) : FreeGroup S := if h : n = 0 then 1 else FreeGroup.of ⟨n, h⟩

lemma g_zero : g 0 = 1 := by simp [g]

lemma g_ne (n : ℤ) (h : n ≠ 0) : g n = FreeGroup.of ⟨n, h⟩ := by simp [g, h]

lemma g_of (n : S) : g n.1 = FreeGroup.of n := g_ne n.1 n.2

noncomputable def fwd : FreeGroup S →* FreeGroup S :=
  FreeGroup.lift fun n => g (n.1 + 1) * (g 1)⁻¹

noncomputable def bwd : FreeGroup S →* FreeGroup S :=
  FreeGroup.lift fun n => g (n.1 - 1) * (g (-1))⁻¹

lemma fwd_g (n : ℤ) : fwd (g n) = g (n + 1) * (g 1)⁻¹ := by
  by_cases h : n = 0
  · subst h; simp [g_zero]
  · rw [g_ne n h]; simp [fwd]

lemma bwd_g (n : ℤ) : bwd (g n) = g (n - 1) * (g (-1))⁻¹ := by
  by_cases h : n = 0
  · subst h; simp [g_zero]
  · rw [g_ne n h]; simp [bwd]

lemma bwd_fwd : bwd.comp fwd = MonoidHom.id _ := by
  ext n
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
  rw [← g_of, fwd_g, map_mul, map_inv, bwd_g, bwd_g]
  simp [g_zero]

lemma fwd_bwd : fwd.comp bwd = MonoidHom.id _ := by
  ext n
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
  rw [← g_of, bwd_g, map_mul, map_inv, fwd_g, fwd_g]
  simp [g_zero]

noncomputable def α : MulAut (FreeGroup S) := MonoidHom.toMulEquiv fwd bwd bwd_fwd fwd_bwd

noncomputable def act : Multiplicative ℤ →* MulAut (FreeGroup S) := zpowersHom (MulAut (FreeGroup S)) α

abbrev SD := FreeGroup S ⋊[act] Multiplicative ℤ

noncomputable def t : Multiplicative ℤ := Multiplicative.ofAdd 1

lemma act_t (a : FreeGroup S) : act t a = fwd a := by
  simp [act, t, α]

lemma act_t_inv (a : FreeGroup S) : (act t)⁻¹ a = bwd a := by
  rw [MulAut.inv_apply]
  simp [act, t, α]

noncomputable def Θ : FreeGroup (Fin 2) →* SD :=
  FreeGroup.lift fun i => if i = 0 then SemidirectProduct.inr t
    else SemidirectProduct.inl (g 1)⁻¹ * SemidirectProduct.inr t

lemma Θx : Θ (FreeGroup.of 0) = SemidirectProduct.inr t := by simp [Θ]

lemma Θy : Θ (FreeGroup.of 1) = SemidirectProduct.inl (g 1)⁻¹ * SemidirectProduct.inr t := by
  simp [Θ]

lemma Θz (n : ℤ) :
    Θ ((FreeGroup.of (0 : Fin 2)) ^ n * (FreeGroup.of (1 : Fin 2)) ^ (-n)) =
      SemidirectProduct.inl (g n) := by
  induction n using Int.induction_on with
  | zero => simp [g_zero]
  | succ k ih =>
    have e : (FreeGroup.of (0 : Fin 2)) ^ ((k : ℤ) + 1) * (FreeGroup.of (1 : Fin 2)) ^ (-((k : ℤ) + 1)) =
        FreeGroup.of 0 * ((FreeGroup.of (0 : Fin 2)) ^ (k : ℤ) * (FreeGroup.of (1 : Fin 2)) ^ (-(k : ℤ))) *
          (FreeGroup.of 1)⁻¹ := by group
    rw [e, map_mul, map_mul, map_inv, ih, Θx, Θy, mul_inv_rev, ← map_inv SemidirectProduct.inl,
      inv_inv, ← map_inv SemidirectProduct.inr, ← mul_assoc, ← SemidirectProduct.inl_aut,
      ← map_mul, act_t, fwd_g]
    simp
  | pred k ih =>
    have e : (FreeGroup.of (0 : Fin 2)) ^ (-(k : ℤ) - 1) * (FreeGroup.of (1 : Fin 2)) ^ (-(-(k : ℤ) - 1)) =
        (FreeGroup.of 0)⁻¹ * ((FreeGroup.of (0 : Fin 2)) ^ (-(k : ℤ)) *
          (FreeGroup.of (1 : Fin 2)) ^ (-(-(k : ℤ)))) * FreeGroup.of 1 := by group
    rw [e, map_mul, map_mul, map_inv, ih, Θx, Θy, ← mul_assoc, ← map_inv SemidirectProduct.inr,
      mul_assoc (SemidirectProduct.inr t⁻¹) (SemidirectProduct.inl _) (SemidirectProduct.inl _),
      ← map_mul, ← SemidirectProduct.inl_aut_inv, act_t_inv, map_mul, map_inv, bwd_g, bwd_g]
    simp [g_zero]

noncomputable def L : FreeGroup S →* FreeGroup (Fin 2) :=
  FreeGroup.lift fun n : S =>
    (FreeGroup.of (0 : Fin 2)) ^ (n : ℤ) * (FreeGroup.of (1 : Fin 2)) ^ (-(n : ℤ))

lemma ΘL : Θ.comp L = SemidirectProduct.inl := by
  apply FreeGroup.ext_hom
  intro n
  simp only [MonoidHom.comp_apply, L, FreeGroup.lift_apply_of]
  rw [Θz, g_of]

lemma L_injective : Function.Injective L := by
  intro a b h
  have : Θ (L a) = Θ (L b) := by rw [h]
  rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ΘL] at this
  exact SemidirectProduct.inl_injective this

end OMA.P2406c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_14346_c2.main := by
  refine ⟨OMA.P2406c2a.parent_main, ?_, OMA.P2406c2.L_injective⟩
  rw [OMA.P2406c2a.parent_main]
  change (FreeGroup.lift _).range = _
  rw [FreeGroup.range_lift_eq_closure]
  apply le_antisymm
  · apply Subgroup.closure_mono
    rintro _ ⟨n, rfl⟩
    exact ⟨n.1, rfl⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨n, rfl⟩
    by_cases h : n = 0
    · subst h
      simp
    · exact Subgroup.subset_closure ⟨⟨n, h⟩, rfl⟩

import OMAStatements.S_mo_506511
import Mathlib
-- Credit: @pankajarm
-- Proof of Baumslag's theorem (free metabelian groups of rank at least 2 are not
-- finitely presented), following the classical argument: the relators
-- [a, a^(b^i)] for 1 ≤ i ≤ k never imply [a, a^(b^(k+1))].

open scoped commutatorElement

namespace X289w3A

theorem comm_bot_of_surj {F Q : Type*} [Group F] [Group Q] (f : F →* Q)
    (hf : Function.Surjective f)
    (hD : ⁅commutator F, commutator F⁆ ≤ f.ker) :
    ⁅commutator Q, commutator Q⁆ = ⊥ := by
  have h1 : (commutator F).map f = commutator Q := by
    rw [commutator_def, commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective f hf]
  rw [← h1, ← Subgroup.map_commutator, eq_bot_iff]
  rintro _ ⟨d, hd, rfl⟩
  exact hD hd

theorem comm_of_bot {Q : Type*} [Group Q] (h : ⁅commutator Q, commutator Q⁆ = ⊥) {x y : Q}
    (hx : x ∈ commutator Q) (hy : y ∈ commutator Q) : Commute x y := by
  have := Subgroup.commutator_mem_commutator hx hy
  rw [h, Subgroup.mem_bot] at this
  exact commutatorElement_eq_one_iff_commute.mp this

theorem lemA {Q : Type*} [Group Q] (h : ⁅commutator Q, commutator Q⁆ = ⊥) (a b : Q)
    (h1 : Commute a (b * a * b⁻¹)) :
    ∀ i : ℕ, Commute a (b ^ i * a * (b ^ i)⁻¹) := by
  have huQ : b * a * b⁻¹ * a⁻¹ ∈ commutator Q := by
    have : b * a * b⁻¹ * a⁻¹ = ⁅b, a⁆ := rfl
    rw [this, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hau : Commute a (b * a * b⁻¹ * a⁻¹) :=
    h1.mul_right (Commute.inv_right (Commute.refl a))
  have key : ∀ i : ℕ, ∃ w ∈ commutator Q, Commute a w ∧ b ^ i * a * (b ^ i)⁻¹ = w * a := by
    intro i
    induction i with
    | zero => exact ⟨1, Subgroup.one_mem _, Commute.one_right _, by simp⟩
    | succ i ih =>
      obtain ⟨w, hw, haw, hweq⟩ := ih
      have hbw : b * w * b⁻¹ ∈ commutator Q := (inferInstance : (commutator Q).Normal).conj_mem w hw b
      refine ⟨b * w * b⁻¹ * (b * a * b⁻¹ * a⁻¹), Subgroup.mul_mem _ hbw huQ, ?_, ?_⟩
      · apply Commute.mul_right _ hau
        have h2 : Commute (b * a * b⁻¹) (b * w * b⁻¹) := (Commute.conj_iff b).mpr haw
        have h3 : Commute (b * a * b⁻¹ * a⁻¹) (b * w * b⁻¹) := comm_of_bot h huQ hbw
        have h4 : b * a * b⁻¹ = (b * a * b⁻¹ * a⁻¹) * a := by group
        rw [h4] at h2
        have := h3.inv_left.mul_left h2
        have h5 : (b * a * b⁻¹ * a⁻¹)⁻¹ * (b * a * b⁻¹ * a⁻¹ * a) = a := by group
        rw [h5] at this
        exact this
      · calc b ^ (i + 1) * a * (b ^ (i + 1))⁻¹ = b * (b ^ i * a * (b ^ i)⁻¹) * b⁻¹ := by
              rw [pow_succ']; group
          _ = b * (w * a) * b⁻¹ := by rw [hweq]
          _ = b * w * b⁻¹ * (b * a * b⁻¹ * a⁻¹) * a := by group
  intro i
  obtain ⟨w, _, haw, heq⟩ := key i
  rw [heq]
  exact haw.mul_right (Commute.refl a)

theorem lemB {Q : Type*} [Group Q] (a b : Q)
    (hgen : ∀ x : Q, x ∈ Subgroup.closure ({a, b} : Set Q))
    (hc : ∀ i : ℤ, 1 ≤ i → Commute a (b ^ i * a * (b ^ i)⁻¹)) :
    ⁅commutator Q, commutator Q⁆ = ⊥ := by
  set c : ℤ → Q := fun i => b ^ i * a * (b ^ i)⁻¹ with hcdef
  have hca : ∀ m : ℤ, Commute a (c m) := by
    intro m
    rcases lt_trichotomy m 0 with hm | hm | hm
    · have := hc (-m) (by omega)
      have h2 := (Commute.conj_iff (b ^ m)).mpr this
      have e : b ^ m * (b ^ (-m) * a * (b ^ (-m))⁻¹) * (b ^ m)⁻¹ = a := by
        rw [zpow_neg]; group
      have e2 : b ^ m * a * (b ^ m)⁻¹ = c m := rfl
      rw [e, e2] at h2
      exact h2.symm
    · subst hm; simp [c]
    · exact hc m (by omega)
  have hcc : ∀ i j : ℤ, Commute (c i) (c j) := by
    intro i j
    have := (Commute.conj_iff (b ^ i)).mpr (hca (j - i))
    have e : b ^ i * c (j - i) * (b ^ i)⁻¹ = c j := by
      simp only [c]; rw [zpow_sub]; group
    rw [e] at this; exact this
  set H := Subgroup.closure (Set.range c) with hH
  have hcH : ∀ i, c i ∈ H := fun i => Subgroup.subset_closure ⟨i, rfl⟩
  have haH : a ∈ H := by
    have : c 0 = a := by simp [c]
    rw [← this]; exact hcH 0
  -- H is commutative
  have hHcomm : ∀ x ∈ H, ∀ y ∈ H, Commute x y := by
    have h1 : H ≤ Subgroup.centralizer (Set.range c) := by
      rw [hH, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      rintro _ ⟨j, rfl⟩
      exact (hcc j i)
    have h2 : H ≤ Subgroup.centralizer (H : Set Q) := by
      rw [hH, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro y hy
      have := h1 hy
      rw [Subgroup.mem_centralizer_iff] at this
      exact (this (c i) ⟨i, rfl⟩).symm
    intro x hx y hy
    have := h2 hy
    rw [Subgroup.mem_centralizer_iff] at this
    exact this x hx
  -- conjugation invariance
  have hgen_conj : ∀ g : Q, (∀ i, g * c i * g⁻¹ ∈ H) → ∀ h ∈ H, g * h * g⁻¹ ∈ H := by
    intro g hg h hh
    induction hh using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hg i
    | one => simp
    | mul x y _ _ ihx ihy =>
      have : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
      rw [this]; exact H.mul_mem ihx ihy
    | inv x _ ihx =>
      have : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
      rw [this]; exact H.inv_mem ihx
  have hconj : ∀ g : Q, ∀ h ∈ H, g * h * g⁻¹ ∈ H := by
    intro g
    induction hgen g using Subgroup.closure_induction'' with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with hx | hx <;> rw [hx]
      · intro h hh
        exact H.mul_mem (H.mul_mem haH hh) (H.inv_mem haH)
      · apply hgen_conj
        intro i
        have : b * c i * b⁻¹ = c (i + 1) := by
          simp only [c]; rw [zpow_add_one]; group
        rw [this]; exact hcH _
    | inv_mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with hx | hx <;> rw [hx]
      · intro h hh
        have := H.mul_mem (H.mul_mem (H.inv_mem haH) hh) haH
        simpa using this
      · apply hgen_conj
        intro i
        have : b⁻¹ * c i * b⁻¹⁻¹ = c (i - 1) := by
          simp only [c]; rw [zpow_sub_one]; group
        rw [this]; exact hcH _
    | one => intro h hh; simpa using hh
    | mul x y _ _ ihx ihy =>
      intro h hh
      have : x * y * h * (x * y)⁻¹ = x * (y * h * y⁻¹) * x⁻¹ := by group
      rw [this]; exact ihx _ (ihy h hh)
  have hN : H.Normal := ⟨fun h hh g => hconj g h hh⟩
  have hzp : ∀ x : Q, (x : Q ⧸ H) ∈ Subgroup.zpowers (b : Q ⧸ H) := by
    intro x
    induction hgen x using Subgroup.closure_induction'' with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with hx | hx <;> rw [hx]
      · rw [(QuotientGroup.eq_one_iff a).mpr haH]; exact Subgroup.one_mem _
      · exact Subgroup.mem_zpowers _
    | inv_mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; rcases hx with hx | hx <;> rw [hx]
      · rw [QuotientGroup.mk_inv, (QuotientGroup.eq_one_iff a).mpr haH, inv_one]
        exact Subgroup.one_mem _
      · rw [QuotientGroup.mk_inv]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
    | one => exact Subgroup.one_mem _
    | mul x y _ _ ihx ihy =>
      rw [QuotientGroup.mk_mul]; exact Subgroup.mul_mem _ ihx ihy
  have hQH : ∀ x y : Q, ⁅x, y⁆ ∈ H := by
    intro x y
    rw [← QuotientGroup.eq_one_iff]
    have e : ((⁅x, y⁆ : Q) : Q ⧸ H) = ⁅(x : Q ⧸ H), (y : Q ⧸ H)⁆ :=
      map_commutatorElement (QuotientGroup.mk' H) x y
    rw [e, commutatorElement_eq_one_iff_commute]
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hzp x)
    obtain ⟨m', hm'⟩ := Subgroup.mem_zpowers_iff.mp (hzp y)
    rw [← hm, ← hm']
    exact Commute.zpow_zpow_self _ _ _
  have hle : commutator Q ≤ H := by
    rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    exact hQH x y
  rw [eq_bot_iff]
  calc ⁅commutator Q, commutator Q⁆ ≤ ⁅H, H⁆ := Subgroup.commutator_mono hle hle
    _ ≤ ⊥ := by
      rw [Subgroup.commutator_le]
      intro x hx y hy
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
      exact hHcomm x hx y hy


theorem ker_fng {α G : Type*} [Finite α] [Group G] (hG : Group.IsFinitelyPresented G)
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) :
    π.ker.IsFinitelyNormallyGenerated := by
  obtain ⟨m, φ, hφ, S, hS, hSφ⟩ := hG.out
  let ψ : FreeGroup α →* FreeGroup (Fin m) :=
    FreeGroup.lift (fun x => Function.surjInv hφ (π (FreeGroup.of x)))
  let θ : FreeGroup (Fin m) →* FreeGroup α :=
    FreeGroup.lift (fun y => Function.surjInv hπ (φ (FreeGroup.of y)))
  have hφψ : φ.comp ψ = π := by
    ext x
    simp [ψ, Function.surjInv_eq hφ]
  have hπθ : π.comp θ = φ := by
    ext y
    simp [θ, Function.surjInv_eq hπ]
  refine ⟨θ '' S ∪ Set.range (fun x => (FreeGroup.of x)⁻¹ * θ (ψ (FreeGroup.of x))),
    hS.image _ |>.union (Set.finite_range _), ?_⟩
  set K := Subgroup.normalClosure
    (θ '' S ∪ Set.range (fun x => (FreeGroup.of x)⁻¹ * θ (ψ (FreeGroup.of x)))) with hK
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro _ (⟨s, hs, rfl⟩ | ⟨x, rfl⟩)
    · rw [SetLike.mem_coe, MonoidHom.mem_ker]
      have : s ∈ φ.ker := by rw [← hSφ]; exact Subgroup.subset_normalClosure hs
      rw [MonoidHom.mem_ker] at this
      rw [← MonoidHom.comp_apply, hπθ]; exact this
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply π θ,
        hπθ, ← MonoidHom.comp_apply φ ψ, hφψ, inv_mul_cancel]
  · intro w hw
    have hθ : ∀ r ∈ φ.ker, θ r ∈ K := by
      intro r hr
      rw [← hSφ] at hr
      have : Subgroup.normalClosure S ≤ K.comap θ := by
        apply Subgroup.normalClosure_le_normal
        intro s hs
        exact Subgroup.subset_normalClosure (Or.inl ⟨s, hs, rfl⟩)
      exact this hr
    have heq : (QuotientGroup.mk' K).comp (θ.comp ψ) = QuotientGroup.mk' K := by
      ext x
      simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply]
      symm
      rw [QuotientGroup.eq]
      exact Subgroup.subset_normalClosure (Or.inr ⟨x, rfl⟩)
    have h1 : ψ w ∈ φ.ker := by
      rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, hφψ]; exact hw
    have h2 := hθ _ h1
    rw [← QuotientGroup.eq_one_iff] at h2 ⊢
    have := congrArg (fun f => f w) heq
    simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply] at this
    rw [← this]; exact h2


theorem D_le_ker {F Q : Type*} [Group F] [Group Q] (f : F →* Q)
    (h : ⁅commutator Q, commutator Q⁆ = ⊥) :
    ⁅commutator F, commutator F⁆ ≤ f.ker := by
  intro d hd
  have h1 : (commutator F).map f ≤ commutator Q := by
    rw [commutator_def, commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top
  have : f d ∈ ⁅commutator Q, commutator Q⁆ := by
    have := Subgroup.mem_map_of_mem f hd
    rw [Subgroup.map_commutator] at this
    exact Subgroup.commutator_mono h1 h1 this
  rw [h] at this
  exact MonoidHom.mem_ker.mpr (Subgroup.mem_bot.mp this)

theorem shift_zpow (i : ℤ) : ∀ y : ℤ, ((Equiv.addRight (1:ℤ)) ^ i) y = y + i := by
  induction i using Int.induction_on with
  | zero => intro y; simp
  | succ n ih => intro y; rw [zpow_add_one, Equiv.Perm.mul_apply, ih]; simp; ring
  | pred n ih =>
    intro y
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    simp [Equiv.Perm.inv_def]
    ring

theorem conj_app (α : Equiv.Perm ℤ) (i y : ℤ) :
    ((Equiv.addRight (1:ℤ)) ^ i * α * ((Equiv.addRight (1:ℤ)) ^ i)⁻¹) y = α (y - i) + i := by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← zpow_neg, shift_zpow, shift_zpow]
  ring_nf

theorem not_fp (n : ℕ) (hn : 2 ≤ n) :
    ¬ Group.IsFinitelyPresented (OMA.S_mo_506511.FreeMetabelian n) := by
  intro hfp
  obtain ⟨S, hSfin, hSD⟩ : (⁅commutator (FreeGroup (Fin n)),
      commutator (FreeGroup (Fin n))⁆ : Subgroup (FreeGroup (Fin n))).IsFinitelyNormallyGenerated := by
    have := ker_fng hfp (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
    rwa [QuotientGroup.ker_mk'] at this
  set D : Subgroup (FreeGroup (Fin n)) :=
    ⁅commutator (FreeGroup (Fin n)), commutator (FreeGroup (Fin n))⁆ with hD
  let a : FreeGroup (Fin n) := FreeGroup.of ⟨0, by omega⟩
  let b : FreeGroup (Fin n) := FreeGroup.of ⟨1, by omega⟩
  let e : ℤ → FreeGroup (Fin n) := fun i => ⁅a, b ^ i * a * (b ^ i)⁻¹⁆
  let T : ℕ → Set (FreeGroup (Fin n)) := fun k =>
    {x | ∃ j : Fin n, 2 ≤ j.val ∧ x = FreeGroup.of j} ∪ {x | ∃ i : ℤ, 1 ≤ i ∧ i ≤ k ∧ x = e i}
  let N : ℕ → Subgroup (FreeGroup (Fin n)) := fun k => Subgroup.normalClosure (T k)
  have Nmono : ∀ k l, k ≤ l → N k ≤ N l := by
    intro k l hkl
    apply Subgroup.normalClosure_mono
    rintro x (h | ⟨i, h1, h2, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, h1, by omega, rfl⟩
  let W : Subgroup (FreeGroup (Fin n)) :=
    { carrier := {x | ∃ k, x ∈ N k}
      one_mem' := ⟨0, (N 0).one_mem⟩
      mul_mem' := by
        rintro x y ⟨k, hk⟩ ⟨l, hl⟩
        exact ⟨max k l, (N _).mul_mem (Nmono _ _ (le_max_left _ _) hk)
          (Nmono _ _ (le_max_right _ _) hl)⟩
      inv_mem' := by
        rintro x ⟨k, hk⟩
        exact ⟨k, (N k).inv_mem hk⟩ }
  have hWn : W.Normal := ⟨by
    rintro x ⟨k, hk⟩ g
    exact ⟨k, (Subgroup.normalClosure_normal (s := T k)).conj_mem x hk g⟩⟩
  let Ninf := Subgroup.normalClosure (⋃ k, T k)
  have hNinfW : Ninf ≤ W := Subgroup.normalClosure_le_normal (by
    intro x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    exact ⟨k, Subgroup.subset_normalClosure hk⟩)
  -- Step 1: the second derived subgroup lies in the normal closure of all relators
  have hDinf : D ≤ Ninf := by
    have hc := lemB (QuotientGroup.mk' Ninf a) (QuotientGroup.mk' Ninf b) ?_ ?_
    · have := D_le_ker (QuotientGroup.mk' Ninf) hc
      rwa [QuotientGroup.ker_mk'] at this
    · intro x
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective Ninf x
      have : (⊤ : Subgroup (FreeGroup (Fin n))) ≤ (Subgroup.closure
          {QuotientGroup.mk' Ninf a, QuotientGroup.mk' Ninf b}).comap (QuotientGroup.mk' Ninf) := by
        rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
        rintro _ ⟨j, rfl⟩
        simp only [SetLike.mem_coe, Subgroup.mem_comap]
        by_cases h0 : j.val = 0
        · have : j = ⟨0, by omega⟩ := Fin.ext h0
          rw [this]; exact Subgroup.subset_closure (Or.inl rfl)
        by_cases h1 : j.val = 1
        · have : j = ⟨1, by omega⟩ := Fin.ext h1
          rw [this]; exact Subgroup.subset_closure (Or.inr rfl)
        · have : (FreeGroup.of j : FreeGroup (Fin n)) ∈ Ninf :=
            Subgroup.subset_normalClosure (Set.mem_iUnion.mpr ⟨0, Or.inl ⟨j, by omega, rfl⟩⟩)
          have h' : QuotientGroup.mk' Ninf (FreeGroup.of j) = 1 := by
            rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']; exact this
          rw [h']; exact Subgroup.one_mem _
      exact this (Subgroup.mem_top y)
    · intro i hi
      have hm : e i ∈ Ninf := Subgroup.subset_normalClosure
        (Set.mem_iUnion.mpr ⟨i.toNat, Or.inr ⟨i, hi, by omega, rfl⟩⟩)
      rw [← QuotientGroup.ker_mk' Ninf, MonoidHom.mem_ker] at hm
      simp only [e, map_commutatorElement, map_mul, map_zpow, map_inv] at hm
      exact commutatorElement_eq_one_iff_commute.mp hm
  -- Step 2: finitely many relators already suffice
  have hall : ∀ s ∈ S, ∃ k, s ∈ N k := by
    intro s hs
    have : s ∈ D := by rw [← hSD]; exact Subgroup.subset_normalClosure hs
    exact hNinfW (hDinf this)
  choose kf hkf using fun s : S => hall s.1 s.2
  have := hSfin.to_subtype
  obtain ⟨M, hM⟩ := (Set.finite_range kf).bddAbove
  set k := M + 1 with hk
  have hDk : D ≤ N k := by
    rw [← hSD]
    apply Subgroup.normalClosure_le_normal
    intro s hs
    exact Nmono _ _ (by have := hM ⟨⟨s, hs⟩, rfl⟩; omega) (hkf ⟨s, hs⟩)
  -- Step 4: metabelian identity
  have hek : e ((k + 1 : ℕ) : ℤ) ∈ N k := by
    have hQ := comm_bot_of_surj (QuotientGroup.mk' (N k)) (QuotientGroup.mk'_surjective _)
      (by rw [QuotientGroup.ker_mk']; exact hDk)
    have he1 : e 1 ∈ N k := Subgroup.subset_normalClosure (Or.inr ⟨1, le_rfl, by omega, rfl⟩)
    rw [← QuotientGroup.ker_mk' (N k), MonoidHom.mem_ker] at he1 ⊢
    simp only [e, map_commutatorElement, map_mul, map_zpow, map_inv, zpow_one,
      zpow_natCast] at he1 ⊢
    exact commutatorElement_eq_one_iff_commute.mpr
      (lemA hQ _ _ (commutatorElement_eq_one_iff_commute.mp he1) (k + 1))
  -- Step 5: a permutation representation separating e (k+1) from N k
  let α : Equiv.Perm ℤ := Equiv.swap 0 ((k : ℤ) + 1)
  let ρ : FreeGroup (Fin n) →* Equiv.Perm ℤ :=
    FreeGroup.lift (fun j => if j.val = 0 then α else if j.val = 1 then Equiv.addRight (1:ℤ) else 1)
  have ρa : ρ a = α := by simp [ρ, a]
  have ρb : ρ b = Equiv.addRight (1:ℤ) := by simp [ρ, b]
  have hNk : N k ≤ ρ.ker := Subgroup.normalClosure_le_normal (by
    rintro x (⟨j, hj, rfl⟩ | ⟨i, hi1, hi2, rfl⟩)
    · rw [SetLike.mem_coe, MonoidHom.mem_ker]
      simp [ρ, show j.val ≠ 0 by omega, show j.val ≠ 1 by omega]
    · rw [SetLike.mem_coe, MonoidHom.mem_ker]
      simp only [e, map_commutatorElement, map_mul, map_zpow, map_inv, ρa, ρb]
      rw [commutatorElement_eq_one_iff_commute]
      unfold Commute SemiconjBy
      refine Equiv.ext fun y => ?_
      show α ((Equiv.addRight (1:ℤ) ^ i * α * (Equiv.addRight (1:ℤ) ^ i)⁻¹) y) =
        (Equiv.addRight (1:ℤ) ^ i * α * (Equiv.addRight (1:ℤ) ^ i)⁻¹) (α y)
      rw [conj_app, conj_app]
      simp only [α, Equiv.swap_apply_def]
      split_ifs <;> omega)
  have hbad := hNk hek
  rw [MonoidHom.mem_ker] at hbad
  simp only [e, map_commutatorElement, map_mul, map_zpow, map_inv, ρa, ρb] at hbad
  rw [commutatorElement_eq_one_iff_commute] at hbad
  unfold Commute SemiconjBy at hbad
  have := congrArg (fun p => p 0) hbad
  change α ((Equiv.addRight (1:ℤ) ^ ((k + 1 : ℕ) : ℤ) * α *
      (Equiv.addRight (1:ℤ) ^ ((k + 1 : ℕ) : ℤ))⁻¹) 0) =
    (Equiv.addRight (1:ℤ) ^ ((k + 1 : ℕ) : ℤ) * α *
      (Equiv.addRight (1:ℤ) ^ ((k + 1 : ℕ) : ℤ))⁻¹) (α 0) at this
  rw [conj_app, conj_app] at this
  simp only [α, Equiv.swap_apply_def] at this
  split_ifs at this <;> omega

end X289w3A

theorem OMA.solution : type_of% @OMA.S_mo_506511.main := X289w3A.not_fp

import OMAStatements.S_mo_319596
import Mathlib

open OMA.S_mo_319596 TensorProduct

lemma W26_QZ_baer : Module.Baer ℤ QModZ := by
  letI : DivisibleBy QModZ ℤ := divisibleByOfSMulRightSurj QModZ ℤ (fun {n} hn x => by
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨QuotientAddGroup.mk (q / n), ?_⟩
    show n • (QuotientAddGroup.mk (q / n) : QModZ) = QuotientAddGroup.mk q
    rw [← QuotientAddGroup.mk_zsmul]
    congr 1
    rw [zsmul_eq_mul]; field_simp)
  exact Module.Baer.of_divisible QModZ

lemma W26_P_baer (B : Type) [AddCommGroup B] : Module.Baer ℤ (pushQModZ B).range := by
  letI : DivisibleBy (pushQModZ B).range ℤ := divisibleByOfSMulRightSurj _ ℤ (fun {n} hn x => by
    obtain ⟨_, g, rfl⟩ := x
    let g' : B →+ ℚ :=
      { toFun := fun b => g b / n, map_zero' := by simp, map_add' := by intros; simp [add_div] }
    refine ⟨⟨pushQModZ B g', g', rfl⟩, ?_⟩
    apply Subtype.ext
    show n • pushQModZ B g' = pushQModZ B g
    ext b
    simp only [AddMonoidHom.smul_apply]
    show n • (QuotientAddGroup.mk (g b / n) : QModZ) = QuotientAddGroup.mk (g b)
    rw [← QuotientAddGroup.mk_zsmul]
    congr 1
    rw [zsmul_eq_mul]; field_simp)
  exact Module.Baer.of_divisible _

lemma W26_part2 (A B M : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    (ι : Ext1Z B →+ M) (π : M →+ (A →+ ℤ)) (h : IsShortExact ι π) :
    ∃ s : (A →+ ℤ) →+ M, ∀ φ, π (s φ) = φ := by
  obtain ⟨hι, hπ, hex⟩ := h
  set P := (pushQModZ B).range with hP
  obtain ⟨ρ, hρ⟩ := (W26_P_baer B).extension_property_addMonoidHom P.subtype
    Subtype.val_injective (AddMonoidHom.id P)
  have hρ' : ∀ x : P, ρ x = x := fun x => congrArg (fun f => f x) hρ
  let j : Ext1Z B →+ (B →+ QModZ) :=
    QuotientAddGroup.lift P (AddMonoidHom.id _ - P.subtype.comp ρ) (by
      intro x hx
      have := hρ' ⟨x, hx⟩
      show x - ((ρ x : P) : B →+ QModZ) = 0
      rw [this, sub_self])
  have hj : ∀ e, (QuotientAddGroup.mk' P) (j e) = e := by
    intro e
    obtain ⟨d, rfl⟩ := QuotientAddGroup.mk'_surjective P e
    show (QuotientAddGroup.mk' P) (j (QuotientAddGroup.mk d)) = QuotientAddGroup.mk d
    simp only [j, QuotientAddGroup.lift_mk, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
      AddMonoidHom.coe_comp, AddSubgroup.coe_subtype, Function.comp_apply, map_sub]
    rw [show (QuotientAddGroup.mk' P) ((ρ d : P) : B →+ QModZ) = 0 from
      (QuotientAddGroup.eq_zero_iff _).mpr (ρ d).2, sub_zero]
    rfl
  have : Module.IsTorsionFree ℤ (A →+ ℤ) := Module.IsTorsionFree.of_smul_eq_zero
    (fun r m hrm => by
      by_cases hr : r = 0
      · left; exact hr
      · right; ext a
        have := congrArg (fun f => f a) hrm
        simp only [AddMonoidHom.smul_apply, AddMonoidHom.zero_apply, smul_eq_mul] at this
        simpa [hr] using this)
  have : Module.Flat ℤ (A →+ ℤ) := inferInstance
  let Jb : B →ₗ[ℤ] Ext1Z B →ₗ[ℤ] QModZ :=
    LinearMap.mk₂ ℤ (fun b e => j e b) (by intros; simp) (by intros; simp) (by intros; simp)
      (by intros; simp)
  let β := TensorProduct.lift Jb
  have hinj : Function.Injective (ι.toIntLinearMap.lTensor B) :=
    LinearMap.lTensor_injective_of_exact_of_flat π.toIntLinearMap hπ ι.toIntLinearMap hι
      (fun y => by simpa using hex y) B
  obtain ⟨γ, hγ⟩ := W26_QZ_baer.extension_property _ hinj β
  let j' : M →+ (B →+ QModZ) :=
    AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun b => γ (b ⊗ₜ m)) (by
      intros; simp [add_tmul])) (by intros; ext; simp [tmul_add])
  have hj' : ∀ e, j' (ι e) = j e := by
    intro e; ext b
    have := LinearMap.congr_fun hγ (b ⊗ₜ e)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.lTensor_tmul,
      AddMonoidHom.coe_toIntLinearMap] at this
    simp only [j', AddMonoidHom.mk'_apply, this, β, TensorProduct.lift.tmul, Jb,
      LinearMap.mk₂_apply]
  let r : M →+ Ext1Z B := (QuotientAddGroup.mk' P).comp j'
  have hr : ∀ e, r (ι e) = e := fun e => by
    simp only [r, AddMonoidHom.coe_comp, Function.comp_apply, hj', hj]
  have hker : ∀ x, π x = 0 → x - ι (r x) = 0 := by
    intro x hx
    obtain ⟨e, rfl⟩ := (hex x).mp hx
    rw [hr, sub_self]
  have hπι : ∀ e, π (ι e) = 0 := fun e => (hex _).mpr ⟨e, rfl⟩
  let σ := Function.surjInv hπ
  have hσ : ∀ φ, π (σ φ) = φ := Function.surjInv_eq hπ
  refine ⟨AddMonoidHom.mk' (fun φ => σ φ - ι (r (σ φ))) ?_, fun φ => ?_⟩
  · intro φ ψ
    have := hker (σ (φ + ψ) - σ φ - σ ψ) (by simp [hσ])
    simp only [map_sub] at this
    rw [← sub_eq_zero]
    rw [← this]
    abel
  · simp [hσ, hπι]

lemma W26_part1 (A B I : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup I]
    (h : AndersonDualLES A B I) :
    ∃ (ι : Ext1Z B →+ I) (π : I →+ (A →+ ℤ)),
      (∀ f, ι (QuotientAddGroup.mk f) = h.delta f) ∧
      (∀ x a, ((π x a : ℤ) : ℚ) = h.alpha x a) ∧
      IsShortExact ι π ∧
      ∃ s : (A →+ ℤ) →+ I, ∀ φ, π (s φ) = φ := by
  let ι : Ext1Z B →+ I := QuotientAddGroup.lift (pushQModZ B).range h.delta
    (fun f hf => (h.exact_delta f).mpr hf)
  have hι : ∀ f, ι (QuotientAddGroup.mk f) = h.delta f := fun f => rfl
  have hint : ∀ x a, ∃ n : ℤ, (n : ℚ) = h.alpha x a := by
    intro x a
    have h0 : pushQModZ A (h.alpha x) = 0 := (h.exact_push _).mpr ⟨x, rfl⟩
    have h1 := congrArg (fun f => f a) h0
    simp only [AddMonoidHom.zero_apply] at h1
    have h2 : qToQModZ (h.alpha x a) = 0 := h1
    have h3 := (QuotientAddGroup.eq_zero_iff _).mp h2
    obtain ⟨n, hn⟩ := h3
    exact ⟨n, hn⟩
  have hfl : ∀ x a, ((⌊h.alpha x a⌋ : ℤ) : ℚ) = h.alpha x a := by
    intro x a
    obtain ⟨n, hn⟩ := hint x a
    rw [← hn, Int.floor_intCast]
  let πf : I → (A →+ ℤ) := fun x => AddMonoidHom.mk' (fun a => ⌊h.alpha x a⌋) (by
    intro a b
    have e := hfl x (a + b)
    have ha := hfl x a
    have hb := hfl x b
    exact_mod_cast (show ((⌊h.alpha x (a + b)⌋ : ℤ) : ℚ) =
      ((⌊h.alpha x a⌋ + ⌊h.alpha x b⌋ : ℤ) : ℚ) by push_cast; rw [e, ha, hb, map_add]))
  let π : I →+ (A →+ ℤ) := AddMonoidHom.mk' πf (by
    intro x y; ext a
    show ⌊h.alpha (x + y) a⌋ = ⌊h.alpha x a⌋ + ⌊h.alpha y a⌋
    have e := hfl (x + y) a
    have ex := hfl x a
    have ey := hfl y a
    exact_mod_cast (show ((⌊h.alpha (x + y) a⌋ : ℤ) : ℚ) =
      ((⌊h.alpha x a⌋ + ⌊h.alpha y a⌋ : ℤ) : ℚ) by
        push_cast; rw [e, ex, ey, map_add, AddMonoidHom.add_apply]))
  have hπ : ∀ x a, ((π x a : ℤ) : ℚ) = h.alpha x a := fun x a => hfl x a
  have hπ0 : ∀ x, π x = 0 ↔ h.alpha x = 0 := by
    intro x
    constructor
    · intro hx; ext a
      rw [← hπ x a, hx]; simp
    · intro hx; ext a
      have := hπ x a
      rw [hx] at this
      simp only [AddMonoidHom.zero_apply] at this ⊢
      exact_mod_cast this
  have hSES : IsShortExact ι π := by
    refine ⟨?_, ?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro e he
      obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective e
      rw [hι] at he
      exact (QuotientAddGroup.eq_zero_iff _).mpr ((h.exact_delta f).mp he)
    · intro φ
      let g : A →+ ℚ := (Int.castAddHom ℚ).comp φ
      have hg : pushQModZ A g = 0 := by
        ext a
        show qToQModZ (g a) = 0
        exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨φ a, rfl⟩
      obtain ⟨x, hx⟩ := (h.exact_push g).mp hg
      refine ⟨x, ?_⟩
      ext a
      have := hπ x a
      rw [hx] at this
      have h2 : ((π x a : ℤ) : ℚ) = ((φ a : ℤ) : ℚ) := this
      exact_mod_cast h2
    · intro x
      rw [hπ0, h.exact_alpha]
      constructor
      · rintro ⟨f, rfl⟩; exact ⟨QuotientAddGroup.mk f, rfl⟩
      · rintro ⟨e, rfl⟩
        obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective e
        exact ⟨f, rfl⟩
  exact ⟨ι, π, hι, hπ, hSES, W26_part2 A B I ι π hSES⟩

lemma W26_half_ne : (QuotientAddGroup.mk ((1:ℚ)/2) : QModZ) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
  have : ((2 * n : ℤ) : ℚ) = 1 := by
    have : ((n : ℤ) : ℚ) = 1/2 := hn
    push_cast; rw [this]; norm_num
  have : (2 * n : ℤ) = 1 := by exact_mod_cast this
  omega

lemma W26_part3 :
    ∃ (A₁ B₁ M₁ A₂ B₂ M₂ : Type)
      (_ : AddCommGroup A₁) (_ : AddCommGroup B₁) (_ : AddCommGroup M₁)
      (_ : AddCommGroup A₂) (_ : AddCommGroup B₂) (_ : AddCommGroup M₂)
      (ι₁ : Ext1Z B₁ →+ M₁) (π₁ : M₁ →+ (A₁ →+ ℤ))
      (ι₂ : Ext1Z B₂ →+ M₂) (π₂ : M₂ →+ (A₂ →+ ℤ))
      (fA : A₂ →+ A₁) (fB : B₂ →+ B₁) (fM : M₁ →+ M₂),
      IsShortExact ι₁ π₁ ∧
      IsShortExact ι₂ π₂ ∧
      (∀ f, fM (ι₁ (QuotientAddGroup.mk f)) = ι₂ (QuotientAddGroup.mk (f.comp fB))) ∧
      (∀ x, π₂ (fM x) = (π₁ x).comp fA) ∧
      ∀ (s₁ : (A₁ →+ ℤ) →+ M₁) (s₂ : (A₂ →+ ℤ) →+ M₂),
        (∀ φ, π₁ (s₁ φ) = φ) → (∀ ψ, π₂ (s₂ ψ) = ψ) →
        ∃ φ, fM (s₁ φ) ≠ s₂ (φ.comp fA) := by
  let f0 : ℤ →+ QModZ := zmultiplesHom QModZ (QuotientAddGroup.mk ((1:ℚ)/2))
  have hf0 : f0 2 = 0 := by
    show (2:ℤ) • (QuotientAddGroup.mk ((1:ℚ)/2) : QModZ) = 0
    rw [← QuotientAddGroup.mk_zsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨1, by norm_num⟩
  let h0 : ZMod 2 →+ QModZ := ZMod.lift 2 ⟨f0, by exact_mod_cast hf0⟩
  have hh0 : h0 1 = QuotientAddGroup.mk ((1:ℚ)/2) := by
    show ZMod.lift 2 ⟨f0, _⟩ ((1 : ℤ) : ZMod 2) = _
    rw [ZMod.lift_coe]
    simp [f0]
  let c : Ext1Z (ZMod 2) := QuotientAddGroup.mk h0
  have hc : c ≠ 0 := by
    intro hc0
    obtain ⟨g, hg⟩ := (QuotientAddGroup.eq_zero_iff _).mp hc0
    have hg1 : g 1 = 0 := by
      have h2 : (2:ℤ) • g 1 = 0 := by
        rw [← map_zsmul]
        have : ((2:ℤ) • (1 : ZMod 2)) = 0 := by decide
        rw [this, map_zero]
      have : (2:ℚ) * g 1 = 0 := by
        have h3 := h2
        rw [zsmul_eq_mul] at h3
        exact_mod_cast h3
      linarith
    have := DFunLike.congr_fun hg 1
    rw [hh0] at this
    apply W26_half_ne
    rw [← this]
    show qToQModZ (g 1) = 0
    rw [hg1, map_zero]
  have hsub : ∀ e : Ext1Z Unit, e = 0 := by
    intro e
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective e
    have : f = 0 := by ext u; cases u; exact map_zero f
    rw [this]; rfl
  refine ⟨ℤ, Unit, ℤ, Unit, ZMod 2, Ext1Z (ZMod 2), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, 0, AddMonoidHom.mul, AddMonoidHom.id _, 0, 0, 0,
    zmultiplesHom _ c, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun x y _ => by rw [hsub x, hsub y], fun φ => ⟨φ 1, ?_⟩, fun x => ?_⟩
    · ext; simp
    · constructor
      · intro hx
        have := congrArg (fun f => f 1) hx
        simp at this
        exact ⟨0, by simp [this]⟩
      · rintro ⟨e, rfl⟩; ext; simp
  · refine ⟨fun x y h => h, fun φ => ⟨0, ?_⟩, fun x => ?_⟩
    · ext u; cases u; show (0 : ℤ) = φ 0; rw [map_zero]
    · simp
  · intro f; simp
  · intro x; ext u; cases u; simp
  · intro s₁ s₂ h₁ h₂
    refine ⟨AddMonoidHom.id ℤ, ?_⟩
    have e1 : s₁ (AddMonoidHom.id ℤ) = 1 := by
      have := congrArg (fun f => f 1) (h₁ (AddMonoidHom.id ℤ))
      simpa using this
    have e2 : (AddMonoidHom.id ℤ).comp (0 : Unit →+ ℤ) = 0 := by ext u; cases u; simp
    rw [e1, e2, map_zero]
    simpa using hc

theorem OMA.solution : type_of% @OMA.S_mo_319596.main := by
  refine ⟨fun A B I _ _ _ h => W26_part1 A B I h, fun A B M _ _ _ ι π h => W26_part2 A B M ι π h,
    W26_part3⟩

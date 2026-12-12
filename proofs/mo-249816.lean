import OMAStatements.S_mo_249816
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

noncomputable section

namespace OMA.S_mo_249816

section generic

variable {M : Type*} [LieRing M]

theorem ds_zero (x : M) : x ∈ LieAlgebra.derivedSeries ℤ M 0 := by
  simp [LieAlgebra.derivedSeries_def]

theorem ds_lie {k : ℕ} {a b : M} (ha : a ∈ LieAlgebra.derivedSeries ℤ M k)
    (hb : b ∈ LieAlgebra.derivedSeries ℤ M k) :
    ⁅a, b⁆ ∈ LieAlgebra.derivedSeries ℤ M (k + 1) := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
  rw [LieAlgebra.derivedSeries_def] at ha hb
  exact LieSubmodule.lie_mem_lie ha hb

theorem ds_ind {k : ℕ} (P : M → Prop) (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hneg : ∀ x, P x → P (-x))
    (hgen : ∀ a b, a ∈ LieAlgebra.derivedSeries ℤ M k → b ∈ LieAlgebra.derivedSeries ℤ M k →
      P ⁅a, b⁆) :
    ∀ x ∈ LieAlgebra.derivedSeries ℤ M (k + 1), P x := by
  intro x hx
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    exact hgen a b (by rw [LieAlgebra.derivedSeries_def]; exact ha)
      (by rw [LieAlgebra.derivedSeries_def]; exact hb)
  | zero => exact h0
  | add u v _ _ hu hv => exact hadd u v hu hv
  | smul n z _ hz =>
    induction n using Int.induction_on with
    | zero => simpa using h0
    | succ i ih =>
      rw [add_zsmul, one_zsmul]
      exact hadd _ _ ih hz
    | pred i ih =>
      rw [sub_zsmul, one_zsmul]
      exact hadd _ _ ih (hneg _ hz)

theorem solv_iff : LieAlgebra.IsSolvable M ↔
    ∃ k, ∀ x ∈ LieAlgebra.derivedSeries ℤ M k, x = 0 := by
  rw [LieAlgebra.isSolvable_iff_int]
  simp [LieSubmodule.eq_bot_iff]

theorem solv_of_subset {R1 R2 V : Type*} [CommRing R1] [CommRing R2] [LieRing V]
    [LieAlgebra R1 V] [LieAlgebra R2 V] (S : LieSubalgebra R1 V) (T : LieSubalgebra R2 V)
    (h : ∀ x, x ∈ S → x ∈ T) (hT : LieAlgebra.IsSolvable T) : LieAlgebra.IsSolvable S := by
  let f : S →ₗ⁅ℤ⁆ T :=
    { toFun := fun s => ⟨s.1, h _ s.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun n s => Subtype.ext (by simp)
      map_lie' := fun {_ _} => rfl }
  exact Function.Injective.lieAlgebra_isSolvable (f := f)
    (fun a b hab => Subtype.ext (congrArg (fun t : T => (t : V)) hab))

theorem span_lie {K V : Type*} [CommRing K] [LieRing V] [LieAlgebra K V] (A B : Set V)
    {x y : V} (hx : x ∈ Submodule.span K A) (hy : y ∈ Submodule.span K B) :
    ⁅x, y⁆ ∈ Submodule.span K {z | ∃ a ∈ A, ∃ b ∈ B, ⁅a, b⁆ = z} := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    induction hy using Submodule.span_induction with
    | mem b hb => exact Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
    | zero => simp
    | add u v _ _ hu hv => rw [lie_add]; exact add_mem hu hv
    | smul c u _ hu => rw [lie_smul]; exact Submodule.smul_mem _ c hu
  | zero => simp
  | add u v _ _ hu hv => rw [add_lie]; exact add_mem hu hv
  | smul c u _ hu => rw [smul_lie]; exact Submodule.smul_mem _ c hu

end generic

section field

variable {V : Type*} [LieRing V] [LieAlgebra F V]

/-- The `F`-span of an `O`-Lie subalgebra, as an `F`-Lie subalgebra. -/
def spanSub (S : LieSubalgebra O V) : LieSubalgebra F V :=
  { Submodule.span F (S : Set V) with
    lie_mem' := fun {x y} hx hy => by
      have := span_lie (K := F) (S : Set V) (S : Set V) hx hy
      refine Submodule.span_mono ?_ this
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact S.lie_mem ha hb }

theorem mem_fieldSpan (S : LieSubalgebra O V) (x : V) :
    x ∈ fieldSpan S ↔ x ∈ Submodule.span F (S : Set V) := by
  constructor
  · intro hx
    have hle : fieldSpan S ≤ spanSub S :=
      LieSubalgebra.lieSpan_le.mpr (fun y hy => Submodule.subset_span hy)
    exact hle hx
  · intro hx
    have hle : Submodule.span F (S : Set V) ≤ (fieldSpan S).toSubmodule :=
      Submodule.span_le.mpr (fun y hy => LieSubalgebra.subset_lieSpan hy)
    exact hle hx

theorem le_fieldSpan (S : LieSubalgebra O V) (x : V) (hx : x ∈ S) : x ∈ fieldSpan S :=
  LieSubalgebra.subset_lieSpan hx

theorem fieldSpan_solv (S : LieSubalgebra O V) (hS : LieAlgebra.IsSolvable S) :
    LieAlgebra.IsSolvable (fieldSpan S) := by
  have claim : ∀ k, ∀ t : fieldSpan S, t ∈ LieAlgebra.derivedSeries ℤ (fieldSpan S) k →
      (t : V) ∈ Submodule.span F
        (Subtype.val '' (LieAlgebra.derivedSeries ℤ S k : Set S)) := by
    intro k
    induction k with
    | zero =>
      intro t _
      have := (mem_fieldSpan S t).mp t.2
      refine Submodule.span_mono ?_ this
      intro y hy
      exact ⟨⟨y, hy⟩, ds_zero _, rfl⟩
    | succ k ih =>
      apply ds_ind (P := fun t : fieldSpan S => (t : V) ∈ Submodule.span F
        (Subtype.val '' (LieAlgebra.derivedSeries ℤ S (k + 1) : Set S)))
      · simp
      · intro x y hx hy
        simpa using add_mem hx hy
      · intro x hx
        simpa using neg_mem hx
      · intro a b ha hb
        rw [LieSubalgebra.coe_bracket]
        have := span_lie (K := F) _ _ (ih a ha) (ih b hb)
        refine Submodule.span_mono ?_ this
        rintro _ ⟨_, ⟨s1, hs1, rfl⟩, _, ⟨s2, hs2, rfl⟩, rfl⟩
        exact ⟨⁅s1, s2⁆, ds_lie hs1 hs2, rfl⟩
  obtain ⟨K, hK⟩ := solv_iff.mp hS
  refine solv_iff.mpr ⟨K, fun t ht => ?_⟩
  have h1 := claim K t ht
  have h2 : Submodule.span F (Subtype.val '' (LieAlgebra.derivedSeries ℤ S K : Set S)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨s, hs, rfl⟩
    rw [hK s hs]
    rfl
  rw [h2, Submodule.mem_bot] at h1
  exact Subtype.ext h1

theorem solv_fieldSpan_iff (S : LieSubalgebra O V) :
    LieAlgebra.IsSolvable (fieldSpan S) ↔ LieAlgebra.IsSolvable S :=
  ⟨fun h => solv_of_subset S (fieldSpan S) (le_fieldSpan S) h, fieldSpan_solv S⟩

/-- An `F`-Lie subalgebra viewed as an `O`-Lie subalgebra. -/
def restrO (T : LieSubalgebra F V) : LieSubalgebra O V where
  carrier := T
  add_mem' := T.add_mem
  zero_mem' := T.zero_mem
  smul_mem' c _ hx := T.smul_mem (algebraMap O F c) hx
  lie_mem' := T.lie_mem

theorem max_iff (S : LieSubalgebra O V) :
    Maximal (fun T : LieSubalgebra O V => LieAlgebra.IsSolvable T) S ↔
      LieAlgebra.IsSolvable S ∧
        ∀ T : LieSubalgebra F V, LieAlgebra.IsSolvable T →
          (S : Set V) ⊆ T → (T : Set V) ⊆ S := by
  constructor
  · rintro ⟨hS, hmax⟩
    refine ⟨hS, fun T hT hST => ?_⟩
    have h1 : LieAlgebra.IsSolvable (restrO T) :=
      solv_of_subset (restrO T) T (fun x hx => hx) hT
    have h2 : S ≤ restrO T := fun x hx => hST hx
    exact fun x hx => hmax h1 h2 hx
  · rintro ⟨hS, hall⟩
    refine ⟨hS, fun T hT hST => ?_⟩
    have h1 := hall (fieldSpan T) ((solv_fieldSpan_iff T).mpr hT)
      (fun x hx => le_fieldSpan T x (hST hx))
    exact fun x hx => h1 (le_fieldSpan T x hx)

/-- The `F`-line through `v`, as an abelian `F`-Lie subalgebra. -/
def lineSub (v : V) : LieSubalgebra F V :=
  { Submodule.span F {v} with
    lie_mem' := fun {x y} hx hy => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
      exact (Submodule.span F {v}).zero_mem }

theorem lineSub_solv (v : V) : LieAlgebra.IsSolvable (lineSub v) := by
  have : IsLieAbelian (lineSub v) := by
    constructor
    intro x y
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp y.2
    rw [← hc, ← hd, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    rfl
  exact LieAlgebra.ofAbelianIsSolvable _

theorem mem_lineSub (v : V) : v ∈ lineSub v := Submodule.subset_span rfl

end field

end OMA.S_mo_249816

end

noncomputable section

namespace OMA.S_mo_249816

section loop

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]

theorem smulF_smul (c d : F) (v : Loop 𝔤) : c • d • v = (c * d) • v := smul_smul c d v

theorem subF_smul (c d : F) (v : Loop 𝔤) : (c - d) • v = c • v - d • v := sub_smul c d v

theorem oneF_smul (v : Loop 𝔤) : (1 : F) • v = v := one_smul F v

theorem smulF_zero (c : F) : c • (0 : Loop 𝔤) = 0 := smul_zero c

theorem smul_eq_zero_F {v : Loop 𝔤} {c : F} (hc : c ≠ 0) (h : c • v = 0) : v = 0 := by
  have : c⁻¹ • c • v = v := by rw [smulF_smul, inv_mul_cancel₀ hc, oneF_smul]
  rw [← this, h, smulF_zero]

set_option synthInstance.maxHeartbeats 400000 in
theorem tmul_zero_imp (f : F) (hf : f ≠ 0) (y : 𝔤) (h : (f ⊗ₜ[ℂ] y : Loop 𝔤) = 0) : y = 0 := by
  have h1 : (f ⊗ₜ[ℂ] y : Loop 𝔤) = f • ((1 : F) ⊗ₜ[ℂ] y : Loop 𝔤) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h1] at h
  have h2 := smul_eq_zero_F hf h
  have : Module.FaithfullyFlat ℂ F := inferInstance
  exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff (R := ℂ) (A := F) (M := 𝔤) y).mp h2

theorem XF_ne_zero : (algebraMap O F PowerSeries.X) ≠ 0 := by
  intro h
  have : algebraMap O F PowerSeries.X = algebraMap O F 0 := by rw [h, map_zero]
  exact PowerSeries.X_ne_zero (HahnSeries.ofPowerSeries_injective this)

theorem finite_contra (S : LieSubalgebra O (Loop 𝔤)) [Module.Finite O S]
    (x : Loop 𝔤) (hx0 : x ≠ 0) (hmemF : ∀ c : F, c • x ∈ S) : False := by
  set XF : F := algebraMap O F PowerSeries.X with hXFdef
  have hXF : XF ≠ 0 := XF_ne_zero
  let u : ℕ → F := fun n => XF⁻¹ ^ n
  have hstep : ∀ n, XF * u (n + 1) = u n := by
    intro n
    simp only [u, pow_succ]
    field_simp
  let N : ℕ →o Submodule O S :=
    ⟨fun n => Submodule.span O {(⟨u n • x, hmemF _⟩ : S)}, monotone_nat_of_le_succ (fun n => by
      rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      refine ⟨PowerSeries.X, Subtype.ext ?_⟩
      show XF • (u (n + 1) • x) = u n • x
      rw [smulF_smul, hstep])⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance N
  have hmem : (⟨u (n + 1) • x, hmemF _⟩ : S) ∈ N n := by
    rw [hn (n + 1) (Nat.le_succ n)]
    exact Submodule.subset_span rfl
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
  have ha' : (algebraMap O F a * u n) • x = u (n + 1) • x := by
    have := congrArg Subtype.val ha
    rw [← smulF_smul]
    exact this
  have heq : algebraMap O F a * u n = u (n + 1) := by
    by_contra hne
    have h2 : (algebraMap O F a * u n - u (n + 1)) • x = 0 := by rw [subF_smul, ha', sub_self]
    exact hx0 (smul_eq_zero_F (sub_ne_zero.mpr hne) h2)
  have hun : u n ≠ 0 := pow_ne_zero _ (inv_ne_zero hXF)
  have h3 : algebraMap O F (a * PowerSeries.X) = algebraMap O F 1 := by
    rw [map_mul, map_one, ← hXFdef]
    have h4 : algebraMap O F a * u n * XF = u (n + 1) * XF := by rw [heq]
    have h5 : u (n + 1) * XF = u n := by rw [mul_comm, hstep]
    rw [h5] at h4
    have h6 : (algebraMap O F a * XF) * u n = 1 * u n := by
      calc (algebraMap O F a * XF) * u n = algebraMap O F a * u n * XF := by ring
        _ = u n := h4
        _ = 1 * u n := (one_mul _).symm
    exact mul_right_cancel₀ hun h6
  have h7 := HahnSeries.ofPowerSeries_injective h3
  have h8 := congrArg PowerSeries.constantCoeff h7
  simp at h8

theorem fin_clause (S : LieSubalgebra O (Loop 𝔤)) (hfin : Module.Finite O S) :
    (Maximal (fun T : LieSubalgebra O (Loop 𝔤) => LieAlgebra.IsSolvable T) S ↔
        Subsingleton (Loop 𝔤)) ∧
      (Maximal (fun T : LieSubalgebra O (Loop 𝔤) => LieAlgebra.IsSolvable T) S →
        ∀ T : LieSubalgebra O (Loop 𝔤), S = T) := by
  have fwd : Maximal (fun T : LieSubalgebra O (Loop 𝔤) => LieAlgebra.IsSolvable T) S →
      Subsingleton (Loop 𝔤) := by
    intro hmax
    obtain ⟨hS, hall⟩ := (max_iff S).mp hmax
    have hsub : ((fieldSpan S : LieSubalgebra F (Loop 𝔤)) : Set (Loop 𝔤)) ⊆ S :=
      hall (fieldSpan S) ((solv_fieldSpan_iff S).mpr hS) (fun x hx => le_fieldSpan S x hx)
    have key : ∀ x ∈ S, x = 0 := by
      intro x hx
      by_contra hx0
      exact finite_contra S x hx0
        (fun c => hsub ((fieldSpan S).smul_mem c (le_fieldSpan S x hx)))
    have hall0 : ∀ v : Loop 𝔤, v = 0 := by
      intro v
      have h1 := hall (lineSub v) (lineSub_solv v) (fun x hx => by
        rw [key x hx]
        exact (lineSub v).zero_mem)
      exact key v (h1 (mem_lineSub v))
    exact ⟨fun a b => by rw [hall0 a, hall0 b]⟩
  have allEq : Subsingleton (Loop 𝔤) → ∀ T : LieSubalgebra O (Loop 𝔤), S = T := by
    intro hs T
    ext x
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => T.zero_mem, fun _ => S.zero_mem⟩
  refine ⟨⟨fwd, fun hs => ?_⟩, fun hmax => allEq (fwd hmax)⟩
  refine ⟨?_, fun T _ _ => (allEq hs T).symm.le⟩
  have : IsLieAbelian S := ⟨fun x y => Subsingleton.elim _ _⟩
  exact LieAlgebra.ofAbelianIsSolvable _

theorem last_clause (I : LieSubalgebra O (Loop 𝔤))
    (hI : ∀ x : 𝔤, (algebraMap O F PowerSeries.X ⊗ₜ[ℂ] x : Loop 𝔤) ∈ I) :
    LieAlgebra.IsSolvable I ↔ LieAlgebra.IsSolvable (Loop 𝔤) := by
  set XF : F := algebraMap O F PowerSeries.X with hXFdef
  constructor
  · intro hIsol
    have claim : ∀ k, ∀ y ∈ LieAlgebra.derivedSeries ℤ 𝔤 k,
        ∃ t : I, t ∈ LieAlgebra.derivedSeries ℤ I k ∧
          (t : Loop 𝔤) = (XF ^ (2 ^ k)) ⊗ₜ[ℂ] y := by
      intro k
      induction k with
      | zero =>
        intro y _
        exact ⟨⟨_, hI y⟩, ds_zero _, by simp⟩
      | succ k ih =>
        apply ds_ind (P := fun y => ∃ t : I, t ∈ LieAlgebra.derivedSeries ℤ I (k + 1) ∧
          (t : Loop 𝔤) = (XF ^ (2 ^ (k + 1))) ⊗ₜ[ℂ] y)
        · exact ⟨0, zero_mem _, by simp⟩
        · rintro x y ⟨t1, h1, e1⟩ ⟨t2, h2, e2⟩
          exact ⟨t1 + t2, add_mem h1 h2, by simp [e1, e2, TensorProduct.tmul_add]⟩
        · rintro x ⟨t, h, e⟩
          exact ⟨-t, neg_mem h, by simp [e, TensorProduct.tmul_neg]⟩
        · intro a b ha hb
          obtain ⟨ta, hta, ea⟩ := ih a ha
          obtain ⟨tb, htb, eb⟩ := ih b hb
          refine ⟨⁅ta, tb⁆, ds_lie hta htb, ?_⟩
          rw [LieSubalgebra.coe_bracket, ea, eb, LieAlgebra.ExtendScalars.bracket_tmul,
            ← pow_add]
          congr 2
          ring
    obtain ⟨K, hK⟩ := solv_iff.mp hIsol
    have hg : LieAlgebra.IsSolvable 𝔤 := by
      refine solv_iff.mpr ⟨K, fun y hy => ?_⟩
      obtain ⟨t, ht, e⟩ := claim K y hy
      rw [hK t ht] at e
      exact tmul_zero_imp _ (pow_ne_zero _ XF_ne_zero) y e.symm
    infer_instance
  · intro h
    exact Function.Injective.lieAlgebra_isSolvable (f := I.incl)
      (fun a b hab => Subtype.ext hab)

end loop

end OMA.S_mo_249816

end

open OMA.S_mo_249816 in
theorem OMA.solution : type_of% @OMA.S_mo_249816.main := by
  intro 𝔤 _ _
  refine ⟨fun S => ⟨?_, solv_fieldSpan_iff S, max_iff S, fun hfin => fin_clause S hfin⟩,
    fun I hI => last_clause I hI⟩
  ext x
  exact mem_fieldSpan S x

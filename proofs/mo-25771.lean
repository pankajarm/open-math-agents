import OMAStatements.S_mo_25771
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_25771
open scoped TensorProduct

namespace MO25771Proof

/-! ### Part 1: Intrinsic Filtration & Berenstein–Kazhdan Crystal Uniqueness -/

private lemma perfect_E_mem_span_lt {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    {E : V →ₗ[K] V} {b : Module.Basis ι K V} {ε : ι → ℕ} {eTilde : ι → Option ι}
    (hP : IsPerfectBasis E b ε eTilde) (x : ι) :
    E (b x) ∈ Submodule.span K (b '' {z | ε z < ε x}) := by
  rcases hP with ⟨hpow, hnone, hsome, _⟩
  cases he : eTilde x with
  | none =>
    have h0 : ε x = 0 := (hnone x).mp he
    have hE0 : E (b x) = 0 := by
      have h1 := hpow x
      rw [h0] at h1
      simpa using h1
    rw [hE0]
    exact Submodule.zero_mem _
  | some y =>
    rcases hsome x y he with ⟨hε, c, _, hmem⟩
    have hsub : Submodule.span K (b '' {z | ε z < ε y}) ≤
        Submodule.span K (b '' {z | ε z < ε x}) := by
      apply Submodule.span_mono
      rintro _ ⟨z, hz, rfl⟩
      have hz' : ε z < ε y := hz
      exact ⟨z, show ε z < ε x by omega, rfl⟩
    have hy : b y ∈ Submodule.span K (b '' {z | ε z < ε x}) :=
      Submodule.subset_span ⟨y, show ε y < ε x by omega, rfl⟩
    have h1 : E (b x) - c • b y ∈ Submodule.span K (b '' {z | ε z < ε x}) := hsub hmem
    have h2 : c • b y ∈ Submodule.span K (b '' {z | ε z < ε x}) := Submodule.smul_mem _ c hy
    simpa using Submodule.add_mem _ h1 h2

private lemma perfect_ker_pow {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι]
    {E : V →ₗ[K] V} {b : Module.Basis ι K V} {ε : ι → ℕ} {eTilde : ι → Option ι}
    (hP : IsPerfectBasis E b ε eTilde) :
    ∀ k : ℕ, LinearMap.ker (E ^ k) = Submodule.span K (b '' {x | ε x < k}) := by
  classical
  intro k
  induction k with
  | zero =>
    ext v
    simp
  | succ k ih =>
    apply le_antisymm
    · intro v hv
      have hEv : E v ∈ LinearMap.ker (E ^ k) := by
        rw [LinearMap.mem_ker] at hv ⊢
        have hmul : (E ^ (k + 1)) v = (E ^ k) (E v) := by
          rw [pow_succ, Module.End.mul_apply]
        rw [← hmul, hv]
      rw [ih] at hEv
      -- Express v in basis b
      rw [← b.sum_repr v]
      -- Show that every x with b.repr v x ≠ 0 has ε x < k + 1
      have hsupp : ∀ x : ι, b.repr v x ≠ 0 → ε x < k + 1 := by
        by_contra hcontra
        push_neg at hcontra
        let S := Finset.univ.filter (fun x : ι => b.repr v x ≠ 0)
        have hSne : S.Nonempty := by
          rcases hcontra with ⟨x, hx, _⟩
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
        obtain ⟨x₀, hx₀S, hx₀max⟩ := Finset.exists_max_image S ε hSne
        have hx₀ne : b.repr v x₀ ≠ 0 := (Finset.mem_filter.mp hx₀S).2
        have hM : k + 1 ≤ ε x₀ := by
          rcases hcontra with ⟨x, hx, hkx⟩
          have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
          exact le_trans hkx (hx₀max x hxS)
        have hε_pos : 0 < ε x₀ := by omega
        rcases hP with ⟨hpow, hnone, hsome, hinj⟩
        cases he₀ : eTilde x₀ with
        | none =>
          have := (hnone x₀).mp he₀
          omega
        | some y₀ =>
          rcases hsome x₀ y₀ he₀ with ⟨hεy₀, c₀, hc₀ne, hmem₀⟩
          -- Compute b.repr (E v) y₀
          have hEv_repr_zero : b.repr (E v) y₀ = 0 := by
            have hlt : ∀ w ∈ Submodule.span K (b '' {z | ε z < k}), b.repr w y₀ = 0 := by
              intro w hw
              refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
                (fun a _ _ ha => by simp [ha]) hw
              rintro _ ⟨z, hz, rfl⟩
              have hz' : ε z < k := hz
              rw [b.repr_self]
              simp only [Finsupp.single_apply, ite_eq_right_iff]
              intro hzy
              rw [hzy] at hz'
              omega
            exact hlt (E v) hEv
          have hEv_expand : E v = ∑ x : ι, b.repr v x • E (b x) := by
            conv_lhs => rw [← b.sum_repr v]
            rw [map_sum]
            exact Finset.sum_congr rfl fun x _ => map_smul E _ _
          have hrepr_sum : b.repr (E v) y₀ = ∑ x : ι, b.repr v x * b.repr (E (b x)) y₀ := by
            rw [hEv_expand, map_sum]
            simp [Finset.sum_apply, map_smul, smul_eq_mul]
          have hterm : ∀ x : ι, x ≠ x₀ → b.repr v x * b.repr (E (b x)) y₀ = 0 := by
            intro x hne
            by_cases hcx : b.repr v x = 0
            · simp [hcx]
            · have hxle : ε x ≤ ε x₀ := hx₀max x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx⟩)
              have hzero : b.repr (E (b x)) y₀ = 0 := by
                by_cases hlt : ε x < ε x₀
                · have hspan := perfect_E_mem_span_lt ⟨hpow, hnone, hsome, hinj⟩ x
                  refine Submodule.span_induction ?_ (by simp)
                    (fun _ _ _ _ ha hb => by simp [ha, hb]) (fun a _ _ ha => by simp [ha]) hspan
                  rintro _ ⟨z, hz, rfl⟩
                  have hz' : ε z < ε x := hz
                  rw [b.repr_self]
                  simp only [Finsupp.single_apply, ite_eq_right_iff]
                  intro hzy
                  rw [hzy] at hz'
                  omega
                · have heq : ε x = ε x₀ := by omega
                  cases hex : eTilde x with
                  | none =>
                    have := (hnone x).mp hex
                    omega
                  | some y =>
                    rcases hsome x y hex with ⟨hεy, c, _, hmemx⟩
                    have hyne : y ≠ y₀ := by
                      intro hy
                      rw [hy] at hex
                      exact hne (hinj x x₀ y₀ hex he₀)
                    have hdiff : b.repr (E (b x) - c • b y) y₀ = 0 := by
                      refine Submodule.span_induction ?_ (by simp)
                        (fun _ _ _ _ ha hb => by simp [ha, hb]) (fun a _ _ ha => by simp [ha]) hmemx
                      rintro _ ⟨z, hz, rfl⟩
                      have hz' : ε z < ε y := hz
                      rw [b.repr_self]
                      simp only [Finsupp.single_apply, ite_eq_right_iff]
                      intro hzy
                      rw [hzy] at hz'
                      omega
                    rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
                      b.repr_self] at hdiff
                    simp [hyne, Finsupp.single_apply] at hdiff
                    exact hdiff
              rw [hzero, mul_zero]
          have hterm₀ : b.repr (E (b x₀)) y₀ = c₀ := by
            have hdiff : b.repr (E (b x₀) - c₀ • b y₀) y₀ = 0 := by
              refine Submodule.span_induction ?_ (by simp)
                (fun _ _ _ _ ha hb => by simp [ha, hb]) (fun a _ _ ha => by simp [ha]) hmem₀
              rintro _ ⟨z, hz, rfl⟩
              have hz' : ε z < ε y₀ := hz
              rw [b.repr_self]
              simp only [Finsupp.single_apply, ite_eq_right_iff]
              intro hzy
              rw [hzy] at hz'
              omega
            rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
              b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one, sub_eq_zero] at hdiff
            exact hdiff
          rw [Finset.sum_eq_single x₀ (fun x _ hne => hterm x hne) (by simp), hterm₀] at hrepr_sum
          rw [hEv_repr_zero] at hrepr_sum
          exact mul_ne_zero hx₀ne hc₀ne hrepr_sum.symm
      refine Submodule.sum_mem _ fun x _ => ?_
      by_cases hcx : b.repr v x = 0
      · simp [hcx]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hsupp x hcx, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hx' : ε x < k + 1 := hx
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hle : ε x + 1 ≤ k + 1 := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd, add_comm, pow_add, Module.End.mul_apply, hP.1 x, map_zero]

private lemma finrank_span_basis_image {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι] (b : Module.Basis ι K V) (P : ι → Prop) [DecidablePred P] :
    Module.finrank K (Submodule.span K (b '' {x | P x})) =
      (Finset.univ.filter P).card := by
  let S : Set ι := {x | P x}
  have hli : LinearIndependent K (fun x : S => b x.1) := b.linearIndependent.comp _ Subtype.val_injective
  have hrange : Set.range (fun x : S => b x.1) = b '' S := by
    ext v; simp [S]
  have hfr : Module.finrank K (Submodule.span K (b '' S)) = Fintype.card S := by
    rw [← hrange]
    exact finrank_span_eq_card hli
  rw [hfr, Fintype.card_subtype]
  rfl

private lemma crystal_chain_equiv {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (ε₁ : ι₁ → ℕ) (e₁ : ι₁ → Option ι₁)
    (ε₂ : ι₂ → ℕ) (e₂ : ι₂ → Option ι₂)
    (h1_none : ∀ x, e₁ x = none ↔ ε₁ x = 0)
    (h1_some : ∀ x y, e₁ x = some y → ε₁ y + 1 = ε₁ x)
    (h1_inj : ∀ x₁ x₂ y, e₁ x₁ = some y → e₁ x₂ = some y → x₁ = x₂)
    (h2_none : ∀ x, e₂ x = none ↔ ε₂ x = 0)
    (h2_some : ∀ x y, e₂ x = some y → ε₂ y + 1 = ε₂ x)
    (h2_inj : ∀ x₁ x₂ y, e₂ x₁ = some y → e₂ x₂ = some y → x₁ = x₂)
    (hcard : ∀ k : ℕ, (Finset.univ.filter (fun x => ε₁ x = k)).card =
      (Finset.univ.filter (fun y => ε₂ y = k)).card) :
    ∃ ψ : ι₁ ≃ ι₂, (∀ x, ε₂ (ψ x) = ε₁ x) ∧ (∀ x, e₂ (ψ x) = (e₁ x).map ψ) := by
  classical
  -- Iterated raising operator
  let iter : ∀ {α : Type}, (α → Option α) → ℕ → α → Option α :=
    fun e n x => Nat.rec (some x) (fun _ acc => acc.bind e) n
  have hiter_zero : ∀ {α : Type} (e : α → Option α) (x : α), iter e 0 x = some x := fun _ _ => rfl
  have hiter_succ : ∀ {α : Type} (e : α → Option α) (n : ℕ) (x : α),
      iter e (n + 1) x = (iter e n x).bind e := fun _ _ _ => rfl
  -- Depth drops by n under iter
  have hiter_some : ∀ {α : Type} (ε : α → ℕ) (e : α → Option α)
      (_ : ∀ x, e x = none ↔ ε x = 0) (_ : ∀ x y, e x = some y → ε y + 1 = ε x)
      (n : ℕ) (x : α), n ≤ ε x → ∃ y : α, iter e n x = some y ∧ ε y + n = ε x := by
    intro α ε e hnone hsome n
    induction n with
    | zero => intro x _; exact ⟨x, rfl, by omega⟩
    | succ n ih =>
      intro x hn
      obtain ⟨y, hy, hεy⟩ := ih x (by omega)
      cases hey : e y with
      | none =>
        have := (hnone y).mp hey; omega
      | some z =>
        have hεz := hsome y z hey
        refine ⟨z, ?_, by omega⟩
        rw [hiter_succ, hy]
        exact hey
  -- Maximal elements (not in image of e)
  let IsTop : ∀ {α : Type}, (α → Option α) → α → Prop := fun e x => ∀ z, e z ≠ some x
  -- Every element has a unique predecessor chain up to a top element
  have hfind_top : ∀ {α : Type} [Fintype α] (ε : α → ℕ) (e : α → Option α)
      (_ : ∀ x y, e x = some y → ε y + 1 = ε x)
      (x : α), ∃ (d : ℕ) (t : α), IsTop e t ∧ iter e d t = some x := by
    intro α _ ε e hsome x
    -- Induction on (max_ε + 1 - ε x)
    let M := (Finset.univ.image ε).sup id
    have hleM : ∀ z : α, ε z ≤ M := fun z =>
      Finset.le_sup (f := id) (Finset.mem_image_of_mem ε (Finset.mem_univ z))
    suffices h : ∀ (m : ℕ) (x : α), M - ε x ≤ m →
        ∃ (d : ℕ) (t : α), IsTop e t ∧ iter e d t = some x by
      exact h (M - ε x) x le_rfl
    intro m
    induction m with
    | zero =>
      intro x hm
      refine ⟨0, x, ?_, rfl⟩
      intro z hz
      have hε := hsome z x hz
      have hzM := hleM z
      omega
    | succ m ih =>
      intro x hm
      by_cases htop : IsTop e x
      · exact ⟨0, x, htop, rfl⟩
      · dsimp only [IsTop] at htop
        push_neg at htop
        rcases htop with ⟨z, hz⟩
        have hε := hsome z x hz
        have hzM := hleM z
        obtain ⟨d, t, ht, hiter⟩ := ih z (by omega)
        refine ⟨d + 1, t, ht, ?_⟩
        rw [hiter_succ, hiter]
        exact hz
  -- Uniqueness of (d, t)
  have huniq_top : ∀ {α : Type} (e : α → Option α)
      (_ : ∀ x₁ x₂ y, e x₁ = some y → e x₂ = some y → x₁ = x₂)
      (d₁ d₂ : ℕ) (t₁ t₂ x : α),
      IsTop e t₁ → IsTop e t₂ → iter e d₁ t₁ = some x → iter e d₂ t₂ = some x →
      d₁ = d₂ ∧ t₁ = t₂ := by
    intro α e hinj d₁
    induction d₁ with
    | zero =>
      intro d₂ t₁ t₂ x ht₁ ht₂ h1 h2
      simp only [hiter_zero, Option.some.injEq] at h1
      subst h1
      cases d₂ with
      | zero =>
        simp only [hiter_zero, Option.some.injEq] at h2
        exact ⟨rfl, h2.symm⟩
      | succ d₂ =>
        rw [hiter_succ] at h2
        cases hprev : iter e d₂ t₂ with
        | none => simp [hprev] at h2
        | some w =>
          simp only [hprev, Option.bind_some] at h2
          exact absurd h2 (ht₁ w)
    | succ d₁ ih =>
      intro d₂ t₁ t₂ x ht₁ ht₂ h1 h2
      cases d₂ with
      | zero =>
        simp only [hiter_zero, Option.some.injEq] at h2
        subst h2
        rw [hiter_succ] at h1
        cases hprev : iter e d₁ t₁ with
        | none => simp [hprev] at h1
        | some w =>
          simp only [hprev, Option.bind_some] at h1
          exact absurd h1 (ht₂ w)
      | succ d₂ =>
        rw [hiter_succ] at h1 h2
        cases hp1 : iter e d₁ t₁ with
        | none => simp [hp1] at h1
        | some w₁ =>
          cases hp2 : iter e d₂ t₂ with
          | none => simp [hp2] at h2
          | some w₂ =>
            simp only [hp1, hp2, Option.bind_some] at h1 h2
            have hw : w₁ = w₂ := hinj w₁ w₂ x h1 h2
            subst hw
            obtain ⟨hd, ht⟩ := ih d₂ t₁ t₂ w₁ ht₁ ht₂ hp1 hp2
            exact ⟨by omega, ht⟩
  -- For each k, |{t : ι₁ | IsTop e₁ t ∧ ε₁ t = k}| = |{t : ι₂ | IsTop e₂ t ∧ ε₂ t = k}|
  have htop_card : ∀ k : ℕ,
      (Finset.univ.filter (fun t : ι₁ => IsTop e₁ t ∧ ε₁ t = k)).card =
      (Finset.univ.filter (fun t : ι₂ => IsTop e₂ t ∧ ε₂ t = k)).card := by
    intro k
    have hsplit : ∀ {α : Type} [Fintype α] (ε : α → ℕ) (e : α → Option α)
        (_ : ∀ x, e x = none ↔ ε x = 0) (_ : ∀ x y, e x = some y → ε y + 1 = ε x)
        (_ : ∀ x₁ x₂ y, e x₁ = some y → e x₂ = some y → x₁ = x₂),
        (Finset.univ.filter (fun t : α => IsTop e t ∧ ε t = k)).card +
        (Finset.univ.filter (fun x : α => ε x = k + 1)).card =
        (Finset.univ.filter (fun x : α => ε x = k)).card := by
      intro α _ ε e hnone hsome hinj
      have hdisj : Disjoint
          (Finset.univ.filter (fun t : α => IsTop e t ∧ ε t = k))
          (Finset.univ.filter (fun t : α => ¬ IsTop e t ∧ ε t = k)) := by
        rw [Finset.disjoint_filter]
        intro x _ h1 h2
        exact h2.1 h1.1
      have hunion :
          (Finset.univ.filter (fun t : α => IsTop e t ∧ ε t = k)) ∪
          (Finset.univ.filter (fun t : α => ¬ IsTop e t ∧ ε t = k)) =
          Finset.univ.filter (fun x : α => ε x = k) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hisSome : ∀ x : α, ε x = k + 1 → (e x).isSome := by
        intro x hxk
        rw [Option.isSome_iff_ne_none]
        intro h0
        have := (hnone x).mp h0
        omega
      have hbij : (Finset.univ.filter (fun x : α => ε x = k + 1)).card =
          (Finset.univ.filter (fun t : α => ¬ IsTop e t ∧ ε t = k)).card := by
        refine Finset.card_bij
          (fun x hx => Option.get (e x) (hisSome x (Finset.mem_filter.mp hx).2)) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          have hsome' : e x = some (Option.get (e x) (hisSome x hx)) := (Option.some_get _).symm
          have hε := hsome x _ hsome'
          exact ⟨fun htop => htop x hsome', by omega⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 : e x₁ = some (Option.get (e x₁) (hisSome x₁ (Finset.mem_filter.mp hx₁).2)) :=
            (Option.some_get _).symm
          have h2 : e x₂ = some (Option.get (e x₂) (hisSome x₂ (Finset.mem_filter.mp hx₂).2)) :=
            (Option.some_get _).symm
          rw [heq] at h1
          exact hinj x₁ x₂ _ h1 h2
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          rcases hy with ⟨hntop, hyk⟩
          dsimp only [IsTop] at hntop
          push_neg at hntop
          rcases hntop with ⟨x, hx⟩
          have hε := hsome x y hx
          refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
          simp [hx]
      rw [hbij, ← Finset.card_union_of_disjoint hdisj, hunion]
    have hs1 := hsplit ε₁ e₁ h1_none h1_some h1_inj
    have hs2 := hsplit ε₂ e₂ h2_none h2_some h2_inj
    have hk := hcard k
    have hk1 := hcard (k + 1)
    omega
  -- Choose bijections between tops of each depth k
  have htop_equiv : ∀ k : ℕ,
      Nonempty ({t : ι₁ // IsTop e₁ t ∧ ε₁ t = k} ≃ {t : ι₂ // IsTop e₂ t ∧ ε₂ t = k}) := by
    intro k
    apply Fintype.card_eq.mp
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact htop_card k
  let φTop : ∀ k : ℕ, {t : ι₁ // IsTop e₁ t ∧ ε₁ t = k} ≃ {t : ι₂ // IsTop e₂ t ∧ ε₂ t = k} :=
    fun k => Classical.choice (htop_equiv k)
  -- Helper: get (d, t) for any x : ι₁
  let toPair₁ : ι₁ → Σ (k : ℕ), {t : ι₁ // IsTop e₁ t ∧ ε₁ t = k} × Fin (k + 1) := fun x =>
    let h := hfind_top ε₁ e₁ h1_some x
    let d := Classical.choose h
    let ht := Classical.choose_spec h
    let t := Classical.choose ht
    let hspec := Classical.choose_spec ht
    have hdle : d ≤ ε₁ t := by
      have hiter_eq : ∀ n (a b : ι₁), iter e₁ n a = some b → ε₁ b + n = ε₁ a := by
        intro n
        induction n with
        | zero => intro a b hab; simp only [hiter_zero, Option.some.injEq] at hab; subst hab; omega
        | succ n ih =>
          intro a b hab
          rw [hiter_succ] at hab
          cases hp : iter e₁ n a with
          | none => simp [hp] at hab
          | some w =>
            simp only [hp, Option.bind_some] at hab
            have := ih a w hp
            have := h1_some w b hab
            omega
      have := hiter_eq d t x hspec.2
      omega
    ⟨ε₁ t, ⟨t, hspec.1, rfl⟩, ⟨d, by omega⟩⟩
  let toPair₂ : ι₂ → Σ (k : ℕ), {t : ι₂ // IsTop e₂ t ∧ ε₂ t = k} × Fin (k + 1) := fun x =>
    let h := hfind_top ε₂ e₂ h2_some x
    let d := Classical.choose h
    let ht := Classical.choose_spec h
    let t := Classical.choose ht
    let hspec := Classical.choose_spec ht
    have hdle : d ≤ ε₂ t := by
      have hiter_eq : ∀ n (a b : ι₂), iter e₂ n a = some b → ε₂ b + n = ε₂ a := by
        intro n
        induction n with
        | zero => intro a b hab; simp only [hiter_zero, Option.some.injEq] at hab; subst hab; omega
        | succ n ih =>
          intro a b hab
          rw [hiter_succ] at hab
          cases hp : iter e₂ n a with
          | none => simp [hp] at hab
          | some w =>
            simp only [hp, Option.bind_some] at hab
            have := ih a w hp
            have := h2_some w b hab
            omega
      have := hiter_eq d t x hspec.2
      omega
    ⟨ε₂ t, ⟨t, hspec.1, rfl⟩, ⟨d, by omega⟩⟩
  let fromPair₁ : (Σ (k : ℕ), {t : ι₁ // IsTop e₁ t ∧ ε₁ t = k} × Fin (k + 1)) → ι₁ :=
    fun ⟨k, ⟨t, _, htk⟩, ⟨d, hdk⟩⟩ =>
      Classical.choose (hiter_some ε₁ e₁ h1_none h1_some d t (by omega))
  let fromPair₂ : (Σ (k : ℕ), {t : ι₂ // IsTop e₂ t ∧ ε₂ t = k} × Fin (k + 1)) → ι₂ :=
    fun ⟨k, ⟨t, _, htk⟩, ⟨d, hdk⟩⟩ =>
      Classical.choose (hiter_some ε₂ e₂ h2_none h2_some d t (by omega))
  have hfrom₁_spec : ∀ p : Σ (k : ℕ), {t : ι₁ // IsTop e₁ t ∧ ε₁ t = k} × Fin (k + 1),
      iter e₁ p.2.2.val p.2.1.val = some (fromPair₁ p) ∧ ε₁ (fromPair₁ p) + p.2.2.val = p.1 := by
    rintro ⟨k, ⟨t, _, htk⟩, ⟨d, hdk⟩⟩
    have hs := Classical.choose_spec (hiter_some ε₁ e₁ h1_none h1_some d t (by omega))
    exact ⟨hs.1, by change ε₁ (Classical.choose _) + d = k; omega⟩
  have hfrom₂_spec : ∀ p : Σ (k : ℕ), {t : ι₂ // IsTop e₂ t ∧ ε₂ t = k} × Fin (k + 1),
      iter e₂ p.2.2.val p.2.1.val = some (fromPair₂ p) ∧ ε₂ (fromPair₂ p) + p.2.2.val = p.1 := by
    rintro ⟨k, ⟨t, _, htk⟩, ⟨d, hdk⟩⟩
    have hs := Classical.choose_spec (hiter_some ε₂ e₂ h2_none h2_some d t (by omega))
    exact ⟨hs.1, by change ε₂ (Classical.choose _) + d = k; omega⟩
  let mapPair : (Σ (k : ℕ), {t : ι₁ // IsTop e₁ t ∧ ε₁ t = k} × Fin (k + 1)) →
      (Σ (k : ℕ), {t : ι₂ // IsTop e₂ t ∧ ε₂ t = k} × Fin (k + 1)) :=
    fun ⟨k, t, d⟩ => ⟨k, φTop k t, d⟩
  let mapPairInv : (Σ (k : ℕ), {t : ι₂ // IsTop e₂ t ∧ ε₂ t = k} × Fin (k + 1)) →
      (Σ (k : ℕ), {t : ι₁ // IsTop e₁ t ∧ ε₁ t = k} × Fin (k + 1)) :=
    fun ⟨k, t, d⟩ => ⟨k, (φTop k).symm t, d⟩
  have hto₁_spec : ∀ x : ι₁,
      iter e₁ (toPair₁ x).2.2.val (toPair₁ x).2.1.val = some x := fun x =>
    (Classical.choose_spec (Classical.choose_spec (hfind_top ε₁ e₁ h1_some x))).2
  have hto₂_spec : ∀ x : ι₂,
      iter e₂ (toPair₂ x).2.2.val (toPair₂ x).2.1.val = some x := fun x =>
    (Classical.choose_spec (Classical.choose_spec (hfind_top ε₂ e₂ h2_some x))).2
  have hto₁_from₁ : ∀ p, toPair₁ (fromPair₁ p) = p := by
    rintro ⟨k, ⟨t, ht, htk⟩, ⟨d, hdk⟩⟩
    have h1 := hto₁_spec (fromPair₁ ⟨k, ⟨t, ht, htk⟩, ⟨d, hdk⟩⟩)
    have h2 := (hfrom₁_spec ⟨k, ⟨t, ht, htk⟩, ⟨d, hdk⟩⟩).1
    have ht1 : IsTop e₁ (toPair₁ (fromPair₁ ⟨k, ⟨t, ht, htk⟩, ⟨d, hdk⟩⟩)).2.1.val :=
      (toPair₁ _).2.1.2.1
    obtain ⟨hd, htt⟩ := huniq_top e₁ h1_inj _ _ _ _ _ ht1 ht h1 h2
    have hk : (toPair₁ (fromPair₁ ⟨k, ⟨t, ht, htk⟩, ⟨d, hdk⟩⟩)).1 = k :=
      ((toPair₁ (fromPair₁ ⟨k, ⟨t, ht, htk⟩, ⟨d, hdk⟩⟩)).2.1.2.2.symm).trans (by rw [htt, htk])
    cases hp : toPair₁ (fromPair₁ ⟨k, ⟨t, ht, htk⟩, ⟨d, hdk⟩⟩) with
    | mk k' p' =>
      rcases p' with ⟨⟨t', ht', htk'⟩, ⟨d', hdk'⟩⟩
      rw [hp] at hd htt hk
      dsimp only at hd htt hk
      subst hk; subst hd; subst htt; rfl
  have hto₂_from₂ : ∀ p, toPair₂ (fromPair₂ p) = p := by
    rintro ⟨k, ⟨t, ht, htk⟩, ⟨d, hdk⟩⟩
    have h1 := hto₂_spec (fromPair₂ ⟨k, ⟨t, ht, htk⟩, ⟨d, hdk⟩⟩)
    have h2 := (hfrom₂_spec ⟨k, ⟨t, ht, htk⟩, ⟨d, hdk⟩⟩).1
    have ht1 : IsTop e₂ (toPair₂ (fromPair₂ ⟨k, ⟨t, ht, htk⟩, ⟨d, hdk⟩⟩)).2.1.val :=
      (toPair₂ _).2.1.2.1
    obtain ⟨hd, htt⟩ := huniq_top e₂ h2_inj _ _ _ _ _ ht1 ht h1 h2
    have hk : (toPair₂ (fromPair₂ ⟨k, ⟨t, ht, htk⟩, ⟨d, hdk⟩⟩)).1 = k :=
      ((toPair₂ (fromPair₂ ⟨k, ⟨t, ht, htk⟩, ⟨d, hdk⟩⟩)).2.1.2.2.symm).trans (by rw [htt, htk])
    cases hp : toPair₂ (fromPair₂ ⟨k, ⟨t, ht, htk⟩, ⟨d, hdk⟩⟩) with
    | mk k' p' =>
      rcases p' with ⟨⟨t', ht', htk'⟩, ⟨d', hdk'⟩⟩
      rw [hp] at hd htt hk
      dsimp only at hd htt hk
      subst hk; subst hd; subst htt; rfl
  have hfrom₁_to₁ : ∀ x, fromPair₁ (toPair₁ x) = x := by
    intro x
    have h1 := (hfrom₁_spec (toPair₁ x)).1
    have h2 := hto₁_spec x
    rw [h2] at h1
    exact (Option.some.inj h1).symm
  have hfrom₂_to₂ : ∀ x, fromPair₂ (toPair₂ x) = x := by
    intro x
    have h1 := (hfrom₂_spec (toPair₂ x)).1
    have h2 := hto₂_spec x
    rw [h2] at h1
    exact (Option.some.inj h1).symm
  let ψ : ι₁ ≃ ι₂ :=
    { toFun := fun x => fromPair₂ (mapPair (toPair₁ x))
      invFun := fun y => fromPair₁ (mapPairInv (toPair₂ y))
      left_inv := by
        intro x
        simp only [hto₂_from₂]
        have hinv : mapPairInv (mapPair (toPair₁ x)) = toPair₁ x := by
          cases hp : toPair₁ x with
          | mk k p => rcases p with ⟨t, d⟩; simp [mapPair, mapPairInv]
        rw [hinv, hfrom₁_to₁]
      right_inv := by
        intro y
        simp only [hto₁_from₁]
        have hinv : mapPair (mapPairInv (toPair₂ y)) = toPair₂ y := by
          cases hp : toPair₂ y with
          | mk k p => rcases p with ⟨t, d⟩; simp [mapPair, mapPairInv]
        rw [hinv, hfrom₂_to₂] }
  refine ⟨ψ, ?_, ?_⟩
  · intro x
    have h1 := (hfrom₁_spec (toPair₁ x)).2
    rw [hfrom₁_to₁] at h1
    have h2 := (hfrom₂_spec (mapPair (toPair₁ x))).2
    have h1' : (mapPair (toPair₁ x)).1 = (toPair₁ x).1 := rfl
    have h2' : (mapPair (toPair₁ x)).2.2.val = (toPair₁ x).2.2.val := rfl
    change ε₂ (fromPair₂ (mapPair (toPair₁ x))) = ε₁ x
    omega
  · intro x
    have hεeq : ε₂ (ψ x) = ε₁ x := by
      have h1 := (hfrom₁_spec (toPair₁ x)).2
      rw [hfrom₁_to₁] at h1
      have h2 := (hfrom₂_spec (mapPair (toPair₁ x))).2
      change ε₂ (fromPair₂ (mapPair (toPair₁ x))) = ε₁ x
      have h1' : (mapPair (toPair₁ x)).1 = (toPair₁ x).1 := rfl
      have h2' : (mapPair (toPair₁ x)).2.2.val = (toPair₁ x).2.2.val := rfl
      omega
    cases he₁ : e₁ x with
    | none =>
      have h0 : ε₁ x = 0 := (h1_none x).mp he₁
      have h0' : ε₂ (ψ x) = 0 := by omega
      simp [(h2_none (ψ x)).mpr h0']
    | some y =>
      simp only [Option.map_some]
      have hεy := h1_some x y he₁
      let py : Σ (k : ℕ), {t : ι₁ // IsTop e₁ t ∧ ε₁ t = k} × Fin (k + 1) :=
        ⟨(toPair₁ x).1, (toPair₁ x).2.1, ⟨(toPair₁ x).2.2.val + 1, by
          have h1 := (hfrom₁_spec (toPair₁ x)).2
          rw [hfrom₁_to₁] at h1
          omega⟩⟩
      have hto₁_y : toPair₁ y = py := by
        have hiter_y : iter e₁ py.2.2.val py.2.1.val = some y := by
          rw [hiter_succ, hto₁_spec x]
          exact he₁
        have hfrom_y : fromPair₁ py = y := by
          have hs := (hfrom₁_spec py).1
          rw [hiter_y] at hs
          exact (Option.some.inj hs).symm
        exact (congrArg toPair₁ hfrom_y.symm).trans (hto₁_from₁ py)
      have hiter_ψx := (hfrom₂_spec (mapPair (toPair₁ x))).1
      have hiter_ψy := (hfrom₂_spec (mapPair (toPair₁ y))).1
      have hstep : iter e₂ ((toPair₁ x).2.2.val + 1) (mapPair (toPair₁ x)).2.1.val =
          some (ψ y) := by
        change iter e₂ ((toPair₁ x).2.2.val + 1) (mapPair (toPair₁ x)).2.1.val =
          some (fromPair₂ (mapPair (toPair₁ y)))
        rw [hto₁_y] at hiter_ψy ⊢
        exact hiter_ψy
      rw [hiter_succ, hiter_ψx] at hstep
      exact hstep

/-! ### Part 2: Universal Failure of Naive Tensor Product -/

private lemma naive_tensor_fails {K V W ι₁ ι₂ : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (E₁ : V →ₗ[K] V) (E₂ : W →ₗ[K] W)
    (b₁ : Module.Basis ι₁ K V) (ε₁ : ι₁ → ℕ) (e₁ : ι₁ → Option ι₁)
    (b₂ : Module.Basis ι₂ K W) (ε₂ : ι₂ → ℕ) (e₂ : ι₂ → Option ι₂)
    (hP₁ : IsPerfectBasis E₁ b₁ ε₁ e₁) (hP₂ : IsPerfectBasis E₂ b₂ ε₂ e₂)
    (hx : ∃ x : ι₁, ε₁ x = 1) (hy : ∃ y : ι₂, ε₂ y = 1) :
    ¬ ∃ (ε : ι₁ × ι₂ → ℕ) (eTilde : ι₁ × ι₂ → Option (ι₁ × ι₂)),
      IsPerfectBasis (tensorLieAction E₁ E₂) (b₁.tensorProduct b₂) ε eTilde := by
  classical
  rintro ⟨ε, eTilde, hP⟩
  rcases hx with ⟨x, hx1⟩
  rcases hy with ⟨y, hy1⟩
  -- Find x₀ with e₁ x = some x₀, ε₁ x₀ = 0, E₁ (b₁ x) = c₁ • b₁ x₀
  cases hex : e₁ x with
  | none => have := (hP₁.2.1 x).mp hex; omega
  | some x₀ =>
    rcases hP₁.2.2.1 x x₀ hex with ⟨hx₀0, c₁, hc₁, hmem₁⟩
    have hEx : E₁ (b₁ x) = c₁ • b₁ x₀ := by
      have hempty : {z : ι₁ | ε₁ z < ε₁ x₀} = ∅ := by ext z; simp; omega
      rw [hempty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot, sub_eq_zero] at hmem₁
      exact hmem₁
    have hEx₀ : E₁ (b₁ x₀) = 0 := by
      have h := hP₁.1 x₀
      have h0 : ε₁ x₀ = 0 := by omega
      rw [h0] at h
      simpa using h
    -- Find y₀ with e₂ y = some y₀, ε₂ y₀ = 0, E₂ (b₂ y) = c₂ • b₂ y₀
    cases hey : e₂ y with
    | none => have := (hP₂.2.1 y).mp hey; omega
    | some y₀ =>
      rcases hP₂.2.2.1 y y₀ hey with ⟨hy₀0, c₂, hc₂, hmem₂⟩
      have hEy : E₂ (b₂ y) = c₂ • b₂ y₀ := by
        have hempty : {z : ι₂ | ε₂ z < ε₂ y₀} = ∅ := by ext z; simp; omega
        rw [hempty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot, sub_eq_zero] at hmem₂
        exact hmem₂
      have hEy₀ : E₂ (b₂ y₀) = 0 := by
        have h := hP₂.1 y₀
        have h0 : ε₂ y₀ = 0 := by omega
        rw [h0] at h
        simpa using h
      let B := b₁.tensorProduct b₂
      let E := tensorLieAction E₁ E₂
      have hB : ∀ a c, B (a, c) = b₁ a ⊗ₜ[K] b₂ c := fun a c => b₁.tensorProduct_apply b₂ a c
      have hE_x₀y₀ : E (B (x₀, y₀)) = 0 := by
        simp [E, tensorLieAction, hB, hEx₀, hEy₀]
      have hE_x₀y : E (B (x₀, y)) = c₂ • B (x₀, y₀) := by
        simp [E, tensorLieAction, hB, hEx₀, hEy, TensorProduct.tmul_smul]
      have hE_xy₀ : E (B (x, y₀)) = c₁ • B (x₀, y₀) := by
        simp [E, tensorLieAction, hB, hEx, hEy₀, TensorProduct.smul_tmul']
      have hE_xy : E (B (x, y)) = c₁ • B (x₀, y) + c₂ • B (x, y₀) := by
        simp [E, tensorLieAction, hB, hEx, hEy, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      -- Note (x₀, y) ≠ (x, y₀) since ε₁ x₀ = 0 ≠ 1 = ε₁ x
      have hne_pair : (x₀, y) ≠ (x, y₀) := by
        intro h
        have hx_eq : x₀ = x := congrArg Prod.fst h
        rw [hx_eq] at hx₀0
        omega
      -- Show ε (x₀, y) = 1 and ε (x, y₀) = 1
      have hε_x₀y₀ : ε (x₀, y₀) = 0 := by
        by_contra hne0
        cases h0 : eTilde (x₀, y₀) with
        | none => exact hne0 ((hP.2.1 _).mp h0)
        | some z =>
          rcases hP.2.2.1 _ z h0 with ⟨hεz, c, hc, hmem⟩
          rw [hE_x₀y₀, zero_sub, neg_mem_iff] at hmem
          have hcz : B.repr (c • B z) z = 0 := by
            refine Submodule.span_induction ?_ (by simp)
              (fun _ _ _ _ ha hb => by simp [ha, hb]) (fun a _ _ ha => by simp [ha]) hmem
            rintro _ ⟨w, hw, rfl⟩
            have hw' : ε w < ε z := hw
            rw [B.repr_self]
            simp only [Finsupp.single_apply, ite_eq_right_iff]
            intro hwz; rw [hwz] at hw'; omega
          rw [map_smul, Finsupp.smul_apply, B.repr_self, Finsupp.single_eq_same, smul_eq_mul,
            mul_one] at hcz
          exact hc hcz
      have hε_one : ∀ (p : ι₁ × ι₂) (d : K), d ≠ 0 → E (B p) = d • B (x₀, y₀) → ε p = 1 := by
        intro p d hd hEp
        cases hep : eTilde p with
        | none =>
          have h0 := (hP.2.1 p).mp hep
          have hE0 := hP.1 p
          rw [h0] at hE0
          simp only [zero_add, pow_one] at hE0
          rw [hEp] at hE0
          have := congrArg (fun v => B.repr v (x₀, y₀)) hE0
          simp [hd] at this
        | some z =>
          rcases hP.2.2.1 p z hep with ⟨hεz, c, hc, hmem⟩
          rw [hEp] at hmem
          have hz_eq : z = (x₀, y₀) := by
            by_contra hzne
            have hrepr : B.repr (d • B (x₀, y₀) - c • B z) z = 0 := by
              refine Submodule.span_induction ?_ (by simp)
                (fun _ _ _ _ ha hb => by simp [ha, hb]) (fun a _ _ ha => by simp [ha]) hmem
              rintro _ ⟨w, hw, rfl⟩
              have hw' : ε w < ε z := hw
              rw [B.repr_self]
              simp only [Finsupp.single_apply, ite_eq_right_iff]
              intro hwz; rw [hwz] at hw'; omega
            rw [map_sub, map_smul, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
              Finsupp.smul_apply, B.repr_self, B.repr_self] at hrepr
            simp [Ne.symm hzne, hc] at hrepr
          rw [hz_eq, hε_x₀y₀] at hεz
          omega
      have hε_x₀y : ε (x₀, y) = 1 := hε_one (x₀, y) c₂ hc₂ hE_x₀y
      have hε_xy₀ : ε (x, y₀) = 1 := hε_one (x, y₀) c₁ hc₁ hE_xy₀
      -- Now look at eTilde (x, y)
      cases hexy : eTilde (x, y) with
      | none =>
        have h0 := (hP.2.1 (x, y)).mp hexy
        have hE0 := hP.1 (x, y)
        rw [h0] at hE0
        simp only [zero_add, pow_one] at hE0
        change E (B (x, y)) = 0 at hE0
        rw [hE_xy] at hE0
        have := congrArg (fun v => B.repr v (x₀, y)) hE0
        simp [hne_pair.symm, hc₁] at this
      | some z =>
        rcases hP.2.2.1 (x, y) z hexy with ⟨hεz, c, hc, hmem⟩
        change E (B (x, y)) - c • B z ∈ Submodule.span K (B '' {w | ε w < ε z}) at hmem
        rw [hE_xy] at hmem
        have hrepr_zero : ∀ u : ι₁ × ι₂, ε z ≤ ε u →
            B.repr (c₁ • B (x₀, y) + c₂ • B (x, y₀) - c • B z) u = 0 := by
          intro u hu
          refine Submodule.span_induction ?_ (by simp)
            (fun _ _ _ _ ha hb => by simp [ha, hb]) (fun a _ _ ha => by simp [ha]) hmem
          rintro _ ⟨w, hw, rfl⟩
          have hw' : ε w < ε z := hw
          rw [B.repr_self]
          simp only [Finsupp.single_apply, ite_eq_right_iff]
          intro hwu; rw [hwu] at hw'; omega
        -- z must be (x₀, y) or (x, y₀), otherwise repr at z is -c ≠ 0
        have hz_mem : z = (x₀, y) ∨ z = (x, y₀) := by
          by_contra hnot
          push_neg at hnot
          have h := hrepr_zero z le_rfl
          rw [map_sub, map_add, map_smul, map_smul, map_smul, Finsupp.sub_apply, Finsupp.add_apply,
            Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
            B.repr_self, B.repr_self, B.repr_self] at h
          simp [hnot.1.symm, hnot.2.symm, hc] at h
        rcases hz_mem with rfl | rfl
        · -- z = (x₀, y), evaluate at (x, y₀) which has ε = 1 = ε z
          have h := hrepr_zero (x, y₀) (by omega)
          rw [map_sub, map_add, map_smul, map_smul, map_smul, Finsupp.sub_apply, Finsupp.add_apply,
            Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
            B.repr_self, B.repr_self] at h
          simp [Finsupp.single_apply, hne_pair, hc₂] at h
        · -- z = (x, y₀), evaluate at (x₀, y) which has ε = 1 = ε z
          have h := hrepr_zero (x₀, y) (by omega)
          rw [map_sub, map_add, map_smul, map_smul, map_smul, Finsupp.sub_apply, Finsupp.add_apply,
            Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
            B.repr_self, B.repr_self] at h
          simp [Finsupp.single_apply, hne_pair.symm, hc₁] at h

/-! ### Part 3: Kashiwara's Crystal Tensor Product -/

private lemma tensor_isCrystal {ι₁ ι₂ : Type}
    (ε₁ φ₁ : ι₁ → ℕ) (e₁ : ι₁ → Option ι₁)
    (ε₂ φ₂ : ι₂ → ℕ) (e₂ : ι₂ → Option ι₂)
    (hC₁ : IsCrystal ε₁ φ₁ e₁) (hC₂ : IsCrystal ε₂ φ₂ e₂) :
    IsCrystal (tensorCrystalEps ε₁ φ₁ ε₂) (tensorCrystalPhi φ₁ ε₂ φ₂)
      (tensorCrystalETilde φ₁ ε₂ e₁ e₂) := by
  rcases hC₁ with ⟨h1_none, h1_some, h1_inj⟩
  rcases hC₂ with ⟨h2_none, h2_some, h2_inj⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩
    simp only [tensorCrystalETilde, tensorCrystalEps]
    split_ifs with h
    · simp only [Option.map_eq_none_iff, h1_none]
      omega
    · simp only [Option.map_eq_none_iff, h2_none]
      omega
  · rintro ⟨a, b⟩ ⟨a', b'⟩ he
    simp only [tensorCrystalETilde] at he
    split_ifs at he with h
    · simp only [Option.map_eq_some_iff] at he
      rcases he with ⟨x, hx, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      rcases h1_some a x hx with ⟨hε, hφ⟩
      simp only [tensorCrystalEps, tensorCrystalPhi]
      omega
    · simp only [Option.map_eq_some_iff] at he
      rcases he with ⟨y, hy, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      rcases h2_some b y hy with ⟨hε, hφ⟩
      simp only [tensorCrystalEps, tensorCrystalPhi]
      omega
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a', b'⟩ he₁ he₂
    simp only [tensorCrystalETilde] at he₁ he₂
    split_ifs at he₁ with h1 <;> split_ifs at he₂ with h2
    · simp only [Option.map_eq_some_iff] at he₁ he₂
      rcases he₁ with ⟨x₁, hx₁, hp₁⟩
      rcases he₂ with ⟨x₂, hx₂, hp₂⟩
      rcases Prod.mk.inj hp₁ with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hp₂ with ⟨hx_eq, rfl⟩
      subst hx_eq
      exact Prod.ext (h1_inj a₁ a₂ x₂ hx₁ hx₂) rfl
    · simp only [Option.map_eq_some_iff] at he₁ he₂
      rcases he₁ with ⟨x₁, hx₁, hp₁⟩
      rcases he₂ with ⟨y₂, hy₂, hp₂⟩
      rcases Prod.mk.inj hp₁ with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hp₂ with ⟨rfl, rfl⟩
      rcases h1_some a₁ a₂ hx₁ with ⟨_, hφ₁⟩
      rcases h2_some b₂ y₂ hy₂ with ⟨hε₂, _⟩
      omega
    · simp only [Option.map_eq_some_iff] at he₁ he₂
      rcases he₁ with ⟨y₁, hy₁, hp₁⟩
      rcases he₂ with ⟨x₂, hx₂, hp₂⟩
      rcases Prod.mk.inj hp₁ with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hp₂ with ⟨rfl, rfl⟩
      rcases h1_some a₂ x₂ hx₂ with ⟨_, hφ₁⟩
      rcases h2_some b₁ b₂ hy₁ with ⟨hε₂, _⟩
      omega
    · simp only [Option.map_eq_some_iff] at he₁ he₂
      rcases he₁ with ⟨y₁, hy₁, hp₁⟩
      rcases he₂ with ⟨y₂, hy₂, hp₂⟩
      rcases Prod.mk.inj hp₁ with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hp₂ with ⟨rfl, hy_eq⟩
      subst hy_eq
      exact Prod.ext rfl (h2_inj b₁ b₂ y₂ hy₁ hy₂)

/-! ### Part 4: Canonical Perfect Basis on `V_p ⊗ V_q` via `sl₂` -/

private def sl2LowerOp (p : ℕ) (K : Type) [Field K] :
    (Fin (p + 1) → K) →ₗ[K] (Fin (p + 1) → K) where
  toFun v i := if h : 0 < i.val then
    ((i.val : K) * ((p + 1 - i.val : ℕ) : K)) * v ⟨i.val - 1, by omega⟩ else 0
  map_add' v w := by
    ext i
    by_cases h : 0 < i.val <;> simp only [h, ↓reduceDIte, Pi.add_apply, mul_add, add_zero]
  map_smul' c v := by
    ext i
    by_cases h : 0 < i.val
    · simp only [h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
    · simp only [h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_zero]

private def sl2CartanOp (p : ℕ) (K : Type) [Field K] :
    (Fin (p + 1) → K) →ₗ[K] (Fin (p + 1) → K) where
  toFun v i := (((p : ℤ) - 2 * (i.val : ℤ) : ℤ) : K) * v i
  map_add' v w := by ext i; simp [mul_add]
  map_smul' c v := by ext i; simp; ring

private lemma sl2_comm_EF (p : ℕ) (K : Type) [Field K] :
    sl2RaiseOp p K ∘ₗ sl2LowerOp p K - sl2LowerOp p K ∘ₗ sl2RaiseOp p K = sl2CartanOp p K := by
  ext v i
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, sl2RaiseOp, sl2LowerOp, sl2CartanOp,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply]
  by_cases hlt : i.val < p <;> by_cases hpos : 0 < i.val
  · have h1 : 0 < i.val + 1 := by omega
    have h2 : i.val - 1 < p := by omega
    simp only [hlt, hpos, h1, h2, ↓reduceDIte]
    have hidx1 : (⟨i.val + 1 - 1, by omega⟩ : Fin (p + 1)) = i := Fin.ext (by dsimp)
    have hidx2 : (⟨i.val - 1 + 1, by omega⟩ : Fin (p + 1)) = i := Fin.ext (by dsimp; omega)
    rw [hidx1, hidx2]
    have hc1 : ((p + 1 - (i.val + 1) : ℕ) : K) = (p : K) - (i.val : K) := by
      have : p + 1 - (i.val + 1) = p - i.val := by omega
      rw [this, Nat.cast_sub (by omega)]
    have hc2 : ((p + 1 - i.val : ℕ) : K) = (p : K) + 1 - (i.val : K) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hc1, hc2]; push_cast; ring
  · have hi0 : i.val = 0 := by omega
    have h1 : 0 < i.val + 1 := by omega
    simp only [hlt, hpos, h1, ↓reduceDIte, sub_zero]
    have hidx1 : (⟨i.val + 1 - 1, by omega⟩ : Fin (p + 1)) = i := Fin.ext (by dsimp)
    rw [hidx1, hi0]
    simp
  · have hip : i.val = p := by omega
    have h2 : i.val - 1 < p := by omega
    simp only [hlt, hpos, h2, ↓reduceDIte, zero_sub]
    have hidx2 : (⟨i.val - 1 + 1, by omega⟩ : Fin (p + 1)) = i := Fin.ext (by dsimp; omega)
    rw [hidx2, hip]
    have hc : ((p + 1 - p : ℕ) : K) = 1 := by
      have : p + 1 - p = 1 := by omega
      rw [this]; simp
    rw [hc]; push_cast; ring
  · have hi0 : i.val = 0 := by omega
    have hip : p = 0 := by omega
    simp [hlt, hpos, hi0, hip]

private lemma sl2_comm_HF (p : ℕ) (K : Type) [Field K] :
    sl2CartanOp p K ∘ₗ sl2LowerOp p K - sl2LowerOp p K ∘ₗ sl2CartanOp p K =
      (-2 : K) • sl2LowerOp p K := by
  ext v i
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, sl2CartanOp,
    sl2LowerOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hpos : 0 < i.val
  · simp only [hpos, ↓reduceDIte]
    have hc : ((i.val - 1 : ℕ) : K) = (i.val : K) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    push_cast; rw [hc]; ring
  · simp [hpos]

private lemma tensor_comm_EF {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (E₁ F₁ H₁ : V →ₗ[K] V) (E₂ F₂ H₂ : W →ₗ[K] W)
    (h1 : E₁ ∘ₗ F₁ - F₁ ∘ₗ E₁ = H₁) (h2 : E₂ ∘ₗ F₂ - F₂ ∘ₗ E₂ = H₂) :
    tensorLieAction E₁ E₂ ∘ₗ tensorLieAction F₁ F₂ -
      tensorLieAction F₁ F₂ ∘ₗ tensorLieAction E₁ E₂ =
    tensorLieAction H₁ H₂ := by
  apply TensorProduct.ext'
  intro v w
  have hv1 := LinearMap.congr_fun h1 v
  have hw2 := LinearMap.congr_fun h2 w
  simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hv1 hw2
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, tensorLieAction, LinearMap.add_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, map_add]
  rw [← hv1, ← hw2, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

private lemma tensor_comm_HF {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (F₁ H₁ : V →ₗ[K] V) (F₂ H₂ : W →ₗ[K] W)
    (h1 : H₁ ∘ₗ F₁ - F₁ ∘ₗ H₁ = (-2 : K) • F₁)
    (h2 : H₂ ∘ₗ F₂ - F₂ ∘ₗ H₂ = (-2 : K) • F₂) :
    tensorLieAction H₁ H₂ ∘ₗ tensorLieAction F₁ F₂ -
      tensorLieAction F₁ F₂ ∘ₗ tensorLieAction H₁ H₂ =
    (-2 : K) • tensorLieAction F₁ F₂ := by
  apply TensorProduct.ext'
  intro v w
  have hv1 := LinearMap.congr_fun h1 v
  have hw2 := LinearMap.congr_fun h2 w
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hv1 hw2
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, tensorLieAction,
    LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply, map_add, smul_add]
  rw [TensorProduct.smul_tmul', ← hv1, ← TensorProduct.tmul_smul, ← hw2,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

private lemma sl2_H_Fpow {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (F H : V →ₗ[K] V) (hHF : H ∘ₗ F - F ∘ₗ H = (-2 : K) • F)
    (v : V) (μ : K) (hHv : H v = μ • v) :
    ∀ k : ℕ, H ((F ^ k) v) = (μ - 2 * (k : K)) • (F ^ k) v := by
  intro k
  induction k with
  | zero => simpa using hHv
  | succ k ih =>
    have hcomm := LinearMap.congr_fun hHF ((F ^ k) v)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hcomm
    have hpow : (F ^ (k + 1)) v = F ((F ^ k) v) := by rw [pow_succ', Module.End.mul_apply]
    rw [hpow]
    have h1 : H (F ((F ^ k) v)) = F (H ((F ^ k) v)) + (-2 : K) • F ((F ^ k) v) := by
      rw [← hcomm]; abel
    rw [h1, ih, map_smul, ← add_smul]
    congr 1; push_cast; ring

private lemma sl2_E_Fpow {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (E F H : V →ₗ[K] V)
    (hEF : E ∘ₗ F - F ∘ₗ E = H)
    (hHF : H ∘ₗ F - F ∘ₗ H = (-2 : K) • F)
    (v : V) (μ : K) (hEv : E v = 0) (hHv : H v = μ • v) :
    ∀ k : ℕ, E ((F ^ (k + 1)) v) =
      (((k + 1 : ℕ) : K) * (μ - (k : K))) • (F ^ k) v := by
  intro k
  induction k with
  | zero =>
    have hcomm := LinearMap.congr_fun hEF v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, hEv, map_zero, sub_zero] at hcomm
    simp [hcomm, hHv]
  | succ k ih =>
    have hcomm := LinearMap.congr_fun hEF ((F ^ (k + 1)) v)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hcomm
    have hpow : (F ^ (k + 2)) v = F ((F ^ (k + 1)) v) := by rw [pow_succ', Module.End.mul_apply]
    rw [hpow]
    have h1 : E (F ((F ^ (k + 1)) v)) = F (E ((F ^ (k + 1)) v)) + H ((F ^ (k + 1)) v) := by
      rw [← hcomm]; abel
    rw [h1, ih, map_smul, sl2_H_Fpow F H hHF v μ hHv (k + 1)]
    have hpow' : F ((F ^ k) v) = (F ^ (k + 1)) v := by rw [pow_succ', Module.End.mul_apply]
    rw [hpow', ← add_smul]
    congr 1; push_cast; ring

private lemma sl2_Epow_Fpow {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (E F H : V →ₗ[K] V)
    (hEF : E ∘ₗ F - F ∘ₗ E = H)
    (hHF : H ∘ₗ F - F ∘ₗ H = (-2 : K) • F)
    (v : V) (lam : ℕ) (hEv : E v = 0) (hHv : H v = (lam : K) • v) :
    ∀ k : ℕ, k ≤ lam → ∃ c : K, c ≠ 0 ∧ (E ^ k) ((F ^ k) v) = c • v := by
  intro k
  induction k with
  | zero => intro _; exact ⟨1, one_ne_zero, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨c, hc, hce⟩ := ih (by omega)
    have hE1 := sl2_E_Fpow E F H hEF hHF v (lam : K) hEv hHv k
    have hpow : (E ^ (k + 1)) ((F ^ (k + 1)) v) = (E ^ k) (E ((F ^ (k + 1)) v)) := by
      rw [pow_succ, Module.End.mul_apply]
    rw [hpow, hE1, map_smul, hce, smul_smul]
    refine ⟨((k + 1 : ℕ) : K) * ((lam : K) - (k : K)) * c, ?_, rfl⟩
    have h1 : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (lam : K) - (k : K) ≠ 0 := by
      intro h0
      have : (lam : K) = (k : K) := sub_eq_zero.mp h0
      have : lam = k := Nat.cast_injective this
      omega
    exact mul_ne_zero (mul_ne_zero h1 h2) hc

private lemma sl2_isCrystal (p : ℕ) : IsCrystal (sl2Eps p) (sl2Phi p) (sl2ETilde p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    simp only [sl2ETilde, sl2Eps]
    split_ifs with h
    · exact ⟨fun h0 => False.elim h0, fun h0 => by omega⟩
    · exact ⟨fun _ => by omega, fun _ => rfl⟩
  · intro x y h
    simp only [sl2ETilde] at h
    split_ifs at h with hx
    simp only [Option.some.injEq] at h
    subst h
    simp only [sl2Eps, sl2Phi]
    omega
  · intro x₁ x₂ y h₁ h₂
    simp only [sl2ETilde] at h₁ h₂
    split_ifs at h₁ with hx₁
    split_ifs at h₂ with hx₂
    simp only [Option.some.injEq] at h₁ h₂
    have hv : x₁.val - 1 = x₂.val - 1 := by
      have := congrArg Fin.val (h₁.trans h₂.symm)
      simpa using this
    exact Fin.ext (by omega)

private lemma sl2_raise_basis (p : ℕ) (K : Type) [Field K] (k : Fin (p + 1)) :
    sl2RaiseOp p K (Pi.basisFun K (Fin (p + 1)) k) =
      if h : 0 < k.val then Pi.basisFun K (Fin (p + 1)) ⟨k.val - 1, by omega⟩ else 0 := by
  ext i
  simp only [sl2RaiseOp, LinearMap.coe_mk, AddHom.coe_mk, Pi.basisFun_apply]
  split_ifs with h1 h2 h3
  · simp only [Pi.single_apply]
    congr 1
    apply propext
    simp only [Fin.ext_iff]
    omega
  · simp only [Pi.single_apply, Pi.zero_apply]
    have hne : (⟨i.val + 1, by omega⟩ : Fin (p + 1)) ≠ k := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [hne]
  · simp only [Pi.single_apply]
    have hne : i ≠ ⟨k.val - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [hne]
  · rfl

private lemma sl2_isPerfectBasis (p : ℕ) (K : Type) [Field K] :
    IsPerfectBasis (sl2RaiseOp p K) (Pi.basisFun K (Fin (p + 1))) (sl2Eps p) (sl2ETilde p) := by
  refine ⟨?_, (sl2_isCrystal p).1, ?_, (sl2_isCrystal p).2.2⟩
  · intro x
    suffices h : ∀ (n : ℕ) (k : Fin (p + 1)), k.val < n →
        ((sl2RaiseOp p K) ^ n) (Pi.basisFun K (Fin (p + 1)) k) = 0 by
      exact h (x.val + 1) x (by omega)
    intro n
    induction n with
    | zero => intro k hk; omega
    | succ n ih =>
      intro k hk
      rw [pow_succ, Module.End.mul_apply, sl2_raise_basis]
      split_ifs with hpos
      · exact ih ⟨k.val - 1, by omega⟩ (by dsimp; omega)
      · exact map_zero _
  · intro x y h
    simp only [sl2ETilde] at h
    split_ifs at h with hx
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨by simp [sl2Eps]; omega, 1, one_ne_zero, ?_⟩
    rw [sl2_raise_basis, dif_pos hx, one_smul, sub_self]
    exact Submodule.zero_mem _

private lemma canonical_tensor_perfect_basis (p q : ℕ) (K : Type) [Field K] [CharZero K] :
    ∃ u : Module.Basis (Fin (p + 1) × Fin (q + 1)) K
        (TensorProduct K (Fin (p + 1) → K) (Fin (q + 1) → K)),
      IsPerfectBasis
        (tensorLieAction (sl2RaiseOp p K) (sl2RaiseOp q K))
        u
        (tensorCrystalEps (sl2Eps p) (sl2Phi p) (sl2Eps q))
        (tensorCrystalETilde (sl2Phi p) (sl2Eps q) (sl2ETilde p) (sl2ETilde q)) := by
  classical
  let Vp := Fin (p + 1) → K
  let Vq := Fin (q + 1) → K
  let bp := Pi.basisFun K (Fin (p + 1))
  let bq := Pi.basisFun K (Fin (q + 1))
  let B := bp.tensorProduct bq
  let E := tensorLieAction (sl2RaiseOp p K) (sl2RaiseOp q K)
  let F := tensorLieAction (sl2LowerOp p K) (sl2LowerOp q K)
  let H := tensorLieAction (sl2CartanOp p K) (sl2CartanOp q K)
  have hEF : E ∘ₗ F - F ∘ₗ E = H :=
    tensor_comm_EF _ _ _ _ _ _ (sl2_comm_EF p K) (sl2_comm_EF q K)
  have hHF : H ∘ₗ F - F ∘ₗ H = (-2 : K) • F :=
    tensor_comm_HF _ _ _ _ (sl2_comm_HF p K) (sl2_comm_HF q K)
  -- Weight spaces W d = span {B (i, j) | i.val + j.val = d}
  let W : ℕ → Submodule K (TensorProduct K Vp Vq) := fun d =>
    Submodule.span K (B '' {x : Fin (p + 1) × Fin (q + 1) | x.1.val + x.2.val = d})
  have hH_on_B : ∀ x : Fin (p + 1) × Fin (q + 1),
      H (B x) = (((p + q : ℤ) - 2 * ((x.1.val + x.2.val : ℕ) : ℤ) : ℤ) : K) • B x := by
    rintro ⟨i, j⟩
    have hHp : sl2CartanOp p K (bp i) = (((p : ℤ) - 2 * (i.val : ℤ) : ℤ) : K) • bp i := by
      ext a
      simp only [sl2CartanOp, LinearMap.coe_mk, AddHom.coe_mk, bp, Pi.basisFun_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs with h
      · subst h; ring
      · simp
    have hHq : sl2CartanOp q K (bq j) = (((q : ℤ) - 2 * (j.val : ℤ) : ℤ) : K) • bq j := by
      ext a
      simp only [sl2CartanOp, LinearMap.coe_mk, AddHom.coe_mk, bq, Pi.basisFun_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs with h
      · subst h; ring
      · simp
    rw [show B (i, j) = bp i ⊗ₜ[K] bq j from bp.tensorProduct_apply bq i j]
    simp only [H, tensorLieAction, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      hHp, hHq, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    rw [← TensorProduct.add_tmul, ← add_smul]
    congr 2
    push_cast; ring
  have hH_on_W : ∀ d (v : TensorProduct K Vp Vq), v ∈ W d →
      H v = (((p + q : ℤ) - 2 * (d : ℤ) : ℤ) : K) • v := by
    intro d v hv
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb, smul_add])
      (fun c a _ ha => by rw [map_smul, ha, smul_comm]) hv
    rintro _ ⟨x, hx, rfl⟩
    rw [hH_on_B x, hx]
  have hE_maps_W : ∀ d (v : TensorProduct K Vp Vq), v ∈ W d →
      (if d = 0 then E v = 0 else E v ∈ W (d - 1)) := by
    intro d v hv
    split_ifs with hd0
    · subst hd0
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha => by rw [map_smul, ha, smul_zero]) hv
      rintro _ ⟨⟨i, j⟩, hij, rfl⟩
      have hij' : i.val + j.val = 0 := hij
      have hi0 : i.val = 0 := by omega
      have hj0 : j.val = 0 := by omega
      rw [show B (i, j) = bp i ⊗ₜ[K] bq j from bp.tensorProduct_apply bq i j]
      simp only [E, tensorLieAction, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        bp, bq, sl2_raise_basis, hi0, hj0, lt_self_iff_false, ↓reduceDIte,
        TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
    · refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hv
      rintro _ ⟨⟨i, j⟩, hij, rfl⟩
      have hij' : i.val + j.val = d := hij
      rw [show B (i, j) = bp i ⊗ₜ[K] bq j from bp.tensorProduct_apply bq i j]
      simp only [E, tensorLieAction, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        bp, bq, sl2_raise_basis]
      apply Submodule.add_mem
      · split_ifs with hi
        · exact Submodule.subset_span ⟨(⟨i.val - 1, by omega⟩, j), by dsimp; omega,
            bp.tensorProduct_apply bq _ _⟩
        · simp
      · split_ifs with hj
        · exact Submodule.subset_span ⟨(i, ⟨j.val - 1, by omega⟩), by dsimp; omega,
            bp.tensorProduct_apply bq _ _⟩
        · simp
  -- Dimension of W r for r ≤ min p q is r + 1
  have hdim_W : ∀ r : ℕ, r ≤ p → r ≤ q → Module.finrank K (W r) = r + 1 := by
    intro r hrp hrq
    rw [finrank_span_basis_image B]
    have hbij : (Finset.univ.filter (fun x : Fin (p + 1) × Fin (q + 1) => x.1.val + x.2.val = r)).card =
        (Finset.range (r + 1)).card := by
      refine Finset.card_bij (fun x _ => x.1.val) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_range]; omega
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        exact Prod.ext (Fin.ext heq) (Fin.ext (by omega))
      · intro a ha
        simp only [Finset.mem_range] at ha
        refine ⟨(⟨a, by omega⟩, ⟨r - a, by omega⟩), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    rw [hbij, Finset.card_range]
  -- For each r ≤ min p q, there exists nonzero v_r ∈ W r with E v_r = 0
  have : FiniteDimensional K (TensorProduct K Vp Vq) := Module.Finite.of_basis B
  have hex_hw : ∀ r : ℕ, r ≤ p → r ≤ q → ∃ v : TensorProduct K Vp Vq, v ∈ W r ∧ E v = 0 ∧ v ≠ 0 := by
    intro r hrp hrq
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨B (⟨0, by omega⟩, ⟨0, by omega⟩),
        Submodule.subset_span ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), rfl, rfl⟩, ?_, B.ne_zero _⟩
      have h := hE_maps_W 0 _ (Submodule.subset_span ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), rfl, rfl⟩)
      simpa using h
    · let f : W r →ₗ[K] W (r - 1) :=
        { toFun := fun v => ⟨E v.1, by have h := hE_maps_W r v.1 v.2; simpa [hr0] using h⟩
          map_add' := fun a b => Subtype.ext (map_add E a.1 b.1)
          map_smul' := fun c a => Subtype.ext (map_smul E c a.1) }
      have hlt : Module.finrank K (W (r - 1)) < Module.finrank K (W r) := by
        rw [hdim_W r hrp hrq, hdim_W (r - 1) (by omega) (by omega)]
        omega
      have hker_ne : LinearMap.ker f ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective f := by
          intro a b hab
          have hsub : a - b ∈ LinearMap.ker f := by
            rw [LinearMap.mem_ker]
            apply Subtype.ext
            change E (a.1 - b.1) = 0
            rw [map_sub, show E a.1 = E b.1 from congrArg Subtype.val hab, sub_self]
          rw [hbot, Submodule.mem_bot] at hsub
          exact Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val hsub))
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        omega
      obtain ⟨⟨v, hvW⟩, hvker, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      refine ⟨v, hvW, ?_, fun h0 => hvne (Subtype.ext h0)⟩
      exact congrArg Subtype.val (LinearMap.mem_ker.mp hvker)
  -- Pick v_r for each r : ℕ
  let hwVec : ∀ r : ℕ, TensorProduct K Vp Vq := fun r =>
    if h : r ≤ p ∧ r ≤ q then Classical.choose (hex_hw r h.1 h.2) else 0
  have hwVec_spec : ∀ r : ℕ, r ≤ p → r ≤ q →
      hwVec r ∈ W r ∧ E (hwVec r) = 0 ∧ hwVec r ≠ 0 := by
    intro r hrp hrq
    simp only [hwVec, hrp, hrq, and_self, ↓reduceDIte]
    exact Classical.choose_spec (hex_hw r hrp hrq)
  -- Define u_raw (i, j) = F^(ε_⊗ (i, j)) (hwVec (min (p - i) j))
  let rOf : Fin (p + 1) × Fin (q + 1) → ℕ := fun x => min (p - x.1.val) x.2.val
  let εT := tensorCrystalEps (sl2Eps p) (sl2Phi p) (sl2Eps q)
  let eT := tensorCrystalETilde (sl2Phi p) (sl2Eps q) (sl2ETilde p) (sl2ETilde q)
  let uFun : Fin (p + 1) × Fin (q + 1) → TensorProduct K Vp Vq :=
    fun x => (F ^ (εT x)) (hwVec (rOf x))
  have hr_le : ∀ x : Fin (p + 1) × Fin (q + 1), rOf x ≤ p ∧ rOf x ≤ q := fun x => by
    simp only [rOf]; omega
  have hr_add_ε : ∀ x : Fin (p + 1) × Fin (q + 1), rOf x + εT x = x.1.val + x.2.val := fun x => by
    simp only [rOf, εT, tensorCrystalEps, sl2Eps, sl2Phi]; omega
  have hε_le_lam : ∀ x : Fin (p + 1) × Fin (q + 1), εT x ≤ p + q - 2 * rOf x := fun x => by
    simp only [rOf, εT, tensorCrystalEps, sl2Eps, sl2Phi]; omega
  have hH_hw : ∀ r : ℕ, r ≤ p → r ≤ q →
      H (hwVec r) = ((p + q - 2 * r : ℕ) : K) • hwVec r := by
    intro r hrp hrq
    have h1 := hH_on_W r (hwVec r) (hwVec_spec r hrp hrq).1
    rw [h1]
    congr 1
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  -- Linear independence of uFun
  have hli : LinearIndependent K uFun := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    by_contra hne
    push_neg at hne
    -- First, decompose by H-eigenvalues (i.e. weight = p + q - 2*(i+j))
    -- Pick x₀ with c x₀ ≠ 0 maximizing εT x₀ (equivalently minimizing rOf x₀ for a given d)
    -- Wait: let's first show that for each d, the degree-d part vanishes!
    -- Even simpler: uFun x is an eigenvector of H with eigenvalue (p + q - 2 * (x.1 + x.2))!
    have hH_u : ∀ x : Fin (p + 1) × Fin (q + 1),
        H (uFun x) = (((p + q : ℤ) - 2 * ((x.1.val + x.2.val : ℕ) : ℤ) : ℤ) : K) • uFun x := by
      intro x
      have hr := hr_le x
      have h1 := sl2_H_Fpow F H hHF (hwVec (rOf x)) ((p + q - 2 * rOf x : ℕ) : K)
        (hH_hw (rOf x) hr.1 hr.2) (εT x)
      change H ((F ^ (εT x)) (hwVec (rOf x))) = _
      rw [h1]
      congr 1
      have hsum_rx : ((rOf x : K) + (εT x : K)) = ((x.1.val : K) + (x.2.val : K)) := by
        exact_mod_cast hr_add_ε x
      rw [Nat.cast_sub (by omega)]
      push_cast
      calc (p : K) + (q : K) - 2 * (rOf x : K) - 2 * (εT x : K)
          = (p : K) + (q : K) - 2 * ((rOf x : K) + (εT x : K)) := by ring
        _ = (p : K) + (q : K) - 2 * ((x.1.val : K) + (x.2.val : K)) := by rw [hsum_rx]
    -- Since H-eigenspaces for distinct eigenvalues are independent, for each d:
    -- ∑_{x : x.1 + x.2 = d} c x • uFun x = 0
    have hdeg_zero : ∀ d : ℕ,
        ∑ x ∈ Finset.univ.filter (fun x : Fin (p + 1) × Fin (q + 1) => x.1.val + x.2.val = d),
          c x • uFun x = 0 := by
      -- Prove by Vandermonde / eigenspace independence:
      -- Let v_d = ∑_{x.1+x.2=d} c x • uFun x, then H v_d = μ_d • v_d and ∑_{d ≤ p+q} v_d = 0
      let vDeg : Fin (p + q + 1) → TensorProduct K Vp Vq := fun d =>
        ∑ x ∈ Finset.univ.filter (fun x : Fin (p + 1) × Fin (q + 1) => x.1.val + x.2.val = d.val),
          c x • uFun x
      have hHv : ∀ d : Fin (p + q + 1),
          H (vDeg d) = (((p + q : ℤ) - 2 * (d.val : ℤ) : ℤ) : K) • vDeg d := by
        intro d
        simp only [vDeg, map_sum, map_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxd : x.1.val + x.2.val = d.val := (Finset.mem_filter.mp hx).2
        rw [hH_u x, hxd, smul_comm]
      have hsum_v : ∑ d : Fin (p + q + 1), vDeg d = 0 := by
        rw [← hsum]
        simp only [vDeg]
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun x : Fin (p + 1) × Fin (q + 1) => (⟨x.1.val + x.2.val, by omega⟩ : Fin (p + q + 1)))
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x; simp [Fin.ext_iff]
      -- Eigenvectors of H with distinct eigenvalues are linearly independent
      have hAllZero : ∀ (S : Finset (Fin (p + q + 1))) (coeff : Fin (p + q + 1) → K),
          (∑ d ∈ S, coeff d • vDeg d = 0) → ∀ d ∈ S, coeff d • vDeg d = 0 := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _ _ _ hd; exact absurd hd (Finset.notMem_empty _)
        | insert a S ha ih =>
          intro coeff hS
          rw [Finset.sum_insert ha] at hS
          let μ : Fin (p + q + 1) → K := fun d => (((p + q : ℤ) - 2 * (d.val : ℤ) : ℤ) : K)
          have hS' : ∑ d ∈ S, ((μ d - μ a) * coeff d) • vDeg d = 0 := by
            have h1 := congrArg H hS
            rw [map_add, map_smul, hHv a, map_sum, map_zero] at h1
            have h2 : μ a • (coeff a • vDeg a) + ∑ d ∈ S, μ a • (coeff d • vDeg d) = 0 := by
              rw [← Finset.smul_sum, ← smul_add, hS, smul_zero]
            have h3 : (coeff a • (μ a • vDeg a) + ∑ d ∈ S, H (coeff d • vDeg d)) -
                (μ a • (coeff a • vDeg a) + ∑ d ∈ S, μ a • (coeff d • vDeg d)) = 0 := by
              rw [h1, h2, sub_self]
            rw [smul_comm (coeff a) (μ a) (vDeg a), add_sub_add_left_eq_sub,
              ← Finset.sum_sub_distrib] at h3
            rw [← h3]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [map_smul, hHv d, smul_comm (coeff d) (μ d), smul_smul, smul_smul, ← sub_smul]
            congr 1; ring
          have hSzero : ∀ d ∈ S, coeff d • vDeg d = 0 := by
            intro d hd
            have hstep := ih (fun d => (μ d - μ a) * coeff d) hS' d hd
            rw [mul_smul, smul_eq_zero] at hstep
            rcases hstep with hμ | h0
            · exfalso
              have hne : d ≠ a := fun h => ha (h ▸ hd)
              have hEq : μ d = μ a := sub_eq_zero.mp hμ
              have hEqZ : ((p + q : ℤ) - 2 * (d.val : ℤ)) = ((p + q : ℤ) - 2 * (a.val : ℤ)) :=
                Int.cast_injective hEq
              exact hne (Fin.ext (by omega))
            · exact h0
          intro d hd
          rcases Finset.mem_insert.mp hd with rfl | hdS
          · have hrest : ∑ x ∈ S, coeff x • vDeg x = 0 :=
              Finset.sum_eq_zero fun x hx => hSzero x hx
            rw [hrest, add_zero] at hS
            exact hS
          · exact hSzero d hdS
      intro d
      by_cases hd : d < p + q + 1
      · have h := hAllZero Finset.univ (fun _ => 1) (by simpa using hsum_v) ⟨d, hd⟩ (Finset.mem_univ _)
        simpa using h
      · have hempty : Finset.univ.filter (fun x : Fin (p + 1) × Fin (q + 1) => x.1.val + x.2.val = d) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
        rw [hempty, Finset.sum_empty]
    -- Now pick x₀ with c x₀ ≠ 0, let d = x₀.1 + x₀.2, pick x₁ in degree d with c x₁ ≠ 0 maximizing εT
    rcases hne with ⟨x₀, hx₀⟩
    let d := x₀.1.val + x₀.2.val
    let Sd := Finset.univ.filter (fun x : Fin (p + 1) × Fin (q + 1) => x.1.val + x.2.val = d ∧ c x ≠ 0)
    have hSdne : Sd.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hx₀⟩⟩
    obtain ⟨x₁, hx₁Sd, hx₁max⟩ := Finset.exists_max_image Sd εT hSdne
    have hx₁d : x₁.1.val + x₁.2.val = d := (Finset.mem_filter.mp hx₁Sd).2.1
    have hx₁ne : c x₁ ≠ 0 := (Finset.mem_filter.mp hx₁Sd).2.2
    -- Apply E^(εT x₁) to ∑_{x.1+x.2=d} c x • uFun x = 0
    have hdeg := congrArg (E ^ (εT x₁)) (hdeg_zero d)
    rw [map_sum, map_zero] at hdeg
    have hkill : ∀ x ∈ Finset.univ.filter (fun x : Fin (p + 1) × Fin (q + 1) => x.1.val + x.2.val = d),
        x ≠ x₁ → (E ^ (εT x₁)) (c x • uFun x) = 0 := by
      intro x hx hne'
      by_cases hcx : c x = 0
      · simp [hcx]
      · have hxSd : x ∈ Sd := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2, hcx⟩
        have hle := hx₁max x hxSd
        have hlt : εT x < εT x₁ := by
          -- If εT x = εT x₁ and x.1 + x.2 = x₁.1 + x₁.2, then x = x₁!
          by_contra hge
          have heqε : εT x = εT x₁ := by omega
          have hxd : x.1.val + x.2.val = x₁.1.val + x₁.2.val := by
            have := (Finset.mem_filter.mp hx).2; omega
          have hx_eq : x = x₁ := by
            have heqε' : x.1.val + (x.2.val - (p - x.1.val)) =
                x₁.1.val + (x₁.2.val - (p - x₁.1.val)) := heqε
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          exact hne' hx_eq
        rw [map_smul]
        have hr := hr_le x
        obtain ⟨α, _, hα⟩ := sl2_Epow_Fpow E F H hEF hHF (hwVec (rOf x)) (p + q - 2 * rOf x)
          (hwVec_spec (rOf x) hr.1 hr.2).2.1 (hH_hw (rOf x) hr.1 hr.2) (εT x) (hε_le_lam x)
        have hsplit : εT x₁ = (εT x₁ - εT x - 1) + 1 + εT x := by omega
        rw [hsplit, pow_add, pow_add, Module.End.mul_apply, Module.End.mul_apply,
          show uFun x = (F ^ (εT x)) (hwVec (rOf x)) from rfl, hα, pow_one, map_smul,
          (hwVec_spec (rOf x) hr.1 hr.2).2.1, smul_zero, map_zero, smul_zero]
    rw [Finset.sum_eq_single x₁ hkill (fun h => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ x₁, hx₁d⟩) h)] at hdeg
    rw [map_smul] at hdeg
    have hr₁ := hr_le x₁
    obtain ⟨α, hαne, hα⟩ := sl2_Epow_Fpow E F H hEF hHF (hwVec (rOf x₁)) (p + q - 2 * rOf x₁)
      (hwVec_spec (rOf x₁) hr₁.1 hr₁.2).2.1 (hH_hw (rOf x₁) hr₁.1 hr₁.2) (εT x₁) (hε_le_lam x₁)
    change c x₁ • (E ^ (εT x₁)) ((F ^ (εT x₁)) (hwVec (rOf x₁))) = 0 at hdeg
    rw [hα, smul_smul, smul_eq_zero] at hdeg
    rcases hdeg with hcα | hhw0
    · exact mul_ne_zero hx₁ne hαne hcα
    · exact (hwVec_spec (rOf x₁) hr₁.1 hr₁.2).2.2 hhw0
  -- Span is ⊤ by finrank comparison
  have : FiniteDimensional K (TensorProduct K Vp Vq) := Module.Finite.of_basis B
  have hspan : ⊤ ≤ Submodule.span K (Set.range uFun) := by
    apply le_of_eq
    symm
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Module.finrank_eq_card_basis B]
  let u : Module.Basis (Fin (p + 1) × Fin (q + 1)) K (TensorProduct K Vp Vq) :=
    Module.Basis.mk hli hspan
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [Module.Basis.mk_apply]
    have hr := hr_le x
    obtain ⟨α, _, hα⟩ := sl2_Epow_Fpow E F H hEF hHF (hwVec (rOf x)) (p + q - 2 * rOf x)
      (hwVec_spec (rOf x) hr.1 hr.2).2.1 (hH_hw (rOf x) hr.1 hr.2) (εT x) (hε_le_lam x)
    rw [pow_succ', Module.End.mul_apply]
    change E ((E ^ (εT x)) ((F ^ (εT x)) (hwVec (rOf x)))) = 0
    rw [hα, map_smul, (hwVec_spec (rOf x) hr.1 hr.2).2.1, smul_zero]
  · exact (tensor_isCrystal (sl2Eps p) (sl2Phi p) (sl2ETilde p)
      (sl2Eps q) (sl2Phi q) (sl2ETilde q) (sl2_isCrystal p) (sl2_isCrystal q)).1
  · intro x y he
    have hC := tensor_isCrystal (sl2Eps p) (sl2Phi p) (sl2ETilde p)
      (sl2Eps q) (sl2Phi q) (sl2ETilde q) (sl2_isCrystal p) (sl2_isCrystal q)
    have hεy : εT y + 1 = εT x := (hC.2.1 x y he).1
    refine ⟨hεy, ?_⟩
    have hry : rOf y = rOf x := by
      rcases x with ⟨a, b⟩; rcases y with ⟨a', b'⟩
      simp only [tensorCrystalETilde, sl2Phi, sl2Eps, sl2ETilde] at he
      split_ifs at he with h1 h2 h3
      · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl⟩
        simp only [rOf]; omega
      · simp at he
      · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl⟩
        simp only [rOf]; omega
      · simp at he
    have hr := hr_le x
    have hlam := hε_le_lam x
    have hE1 := sl2_E_Fpow E F H hEF hHF (hwVec (rOf x)) ((p + q - 2 * rOf x : ℕ) : K)
      (hwVec_spec (rOf x) hr.1 hr.2).2.1 (hH_hw (rOf x) hr.1 hr.2) (εT y)
    refine ⟨((εT y + 1 : ℕ) : K) * (((p + q - 2 * rOf x : ℕ) : K) - (εT y : K)), ?_, ?_⟩
    · have h1 : ((εT y + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : ((p + q - 2 * rOf x : ℕ) : K) - (εT y : K) ≠ 0 := by
        intro h0
        have : p + q - 2 * rOf x = εT y := Nat.cast_injective (sub_eq_zero.mp h0)
        omega
      exact mul_ne_zero h1 h2
    · rw [Module.Basis.mk_apply, Module.Basis.mk_apply]
      change E ((F ^ (εT x)) (hwVec (rOf x))) - _ • (F ^ (εT y)) (hwVec (rOf y)) ∈ _
      rw [← hεy, hry, hE1, sub_self]
      exact Submodule.zero_mem _
  · exact (tensor_isCrystal (sl2Eps p) (sl2Phi p) (sl2ETilde p)
      (sl2Eps q) (sl2Phi q) (sl2ETilde q) (sl2_isCrystal p) (sl2_isCrystal q)).2.2

end MO25771Proof

theorem OMA.solution : type_of% @OMA.S_mo_25771.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ V _ _ E ι₁ ι₂ _ _ b₁ ε₁ e₁ b₂ ε₂ e₂ hP₁ hP₂
    have hker₁ := MO25771Proof.perfect_ker_pow hP₁
    have hker₂ := MO25771Proof.perfect_ker_pow hP₂
    have hcard : ∀ k : ℕ, (Finset.univ.filter (fun x => ε₁ x = k)).card =
        (Finset.univ.filter (fun y => ε₂ y = k)).card := by
      have hlt : ∀ k : ℕ, (Finset.univ.filter (fun x => ε₁ x < k)).card =
          (Finset.univ.filter (fun y => ε₂ y < k)).card := by
        intro k
        rw [← MO25771Proof.finrank_span_basis_image b₁, ← MO25771Proof.finrank_span_basis_image b₂,
          ← hker₁ k, ← hker₂ k]
      intro k
      have hsplit : ∀ {α : Type} [Fintype α] (ε : α → ℕ),
          (Finset.univ.filter (fun x => ε x < k)).card +
          (Finset.univ.filter (fun x => ε x = k)).card =
          (Finset.univ.filter (fun x => ε x < k + 1)).card := by
        intro α _ ε
        classical
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
      have hs1 := hsplit ε₁
      have hs2 := hsplit ε₂
      have hk := hlt k
      have hk1 := hlt (k + 1)
      omega
    refine ⟨hker₁, hcard, ?_⟩
    exact MO25771Proof.crystal_chain_equiv ε₁ e₁ ε₂ e₂
      hP₁.2.1 (fun x y h => (hP₁.2.2.1 x y h).1) hP₁.2.2.2
      hP₂.2.1 (fun x y h => (hP₂.2.2.1 x y h).1) hP₂.2.2.2
      hcard
  · intro K _ V W _ _ _ _ E₁ E₂ ι₁ ι₂ b₁ ε₁ e₁ b₂ ε₂ e₂ hP₁ hP₂ hx hy
    exact MO25771Proof.naive_tensor_fails E₁ E₂ b₁ ε₁ e₁ b₂ ε₂ e₂ hP₁ hP₂ hx hy
  · intro ι₁ ι₂ ε₁ φ₁ e₁ ε₂ φ₂ e₂ hC₁ hC₂
    exact MO25771Proof.tensor_isCrystal ε₁ φ₁ e₁ ε₂ φ₂ e₂ hC₁ hC₂
  · intro p q K _ _
    exact ⟨MO25771Proof.sl2_isCrystal p,
           MO25771Proof.sl2_isPerfectBasis p K,
           MO25771Proof.canonical_tensor_perfect_basis p q K⟩

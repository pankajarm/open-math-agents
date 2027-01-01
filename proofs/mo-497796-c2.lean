import OMAStatements.S_mo_497796_c2
import Mathlib

open OMA.S_mo_497796_c2 Module

namespace P497796

variable (X : FormComplex)

/-- `H^{2,0}_∂`. -/
abbrev H20 := LinearMap.ker (X.del 2 0) ⧸
  (LinearMap.range (X.del 1 0)).submoduleOf (LinearMap.ker (X.del 2 0))

lemma mem_ker_d2 (w : F2 X) : w ∈ LinearMap.ker (d2 X) ↔ X.del 2 0 w.1 = 0 ∧
    X.delbar 2 0 w.1 + X.del 1 1 w.2.1 = 0 ∧ X.delbar 1 1 w.2.1 + X.del 0 2 w.2.2 = 0 ∧
    X.delbar 0 2 w.2.2 = 0 := by
  simp [d2, LinearMap.mem_ker, Prod.ext_iff]

lemma g1 {G : Type} [AddCommGroup G] {x y z : G} (h : x + y + z = 0) : -y + 0 - z = x := by
  rw [eq_neg_of_add_eq_zero_right h]; abel

lemma g2 {G : Type} [AddCommGroup G] {b c v : G} (h : b + (c + v) = 0) : 0 + -v - b = c := by
  rw [eq_neg_of_add_eq_zero_left h]; abel

lemma g3 {G : Type} [AddCommGroup G] {a b : G} (h : a + b = 0) : b - -a - 0 = 0 := by
  rw [eq_neg_of_add_eq_zero_left h]; abel

lemma g4 {G : Type} [AddCommGroup G] {b c : G} (h : b + c = 0) : b - 0 - -c = 0 := by
  rw [eq_neg_of_add_eq_zero_left h]; abel

/-- Obstruction to lifting a pair of edge classes. -/
lemma obstruction (a : X.A 2 0) (c : X.A 0 2) (ha : X.del 2 0 a = 0) (hc : X.delbar 0 2 c = 0) :
    (∃ ω ∈ LinearMap.ker (d2 X), ∃ (u : X.A 1 0) (v : X.A 0 1),
          ω.1 = a + X.del 1 0 u ∧ ω.2.2 = c + X.delbar 0 1 v) ↔
        ∃ α : X.A 1 1, X.del 1 1 α = X.delbar 2 0 a ∧ X.delbar 1 1 α = X.del 0 2 c := by
  constructor
  · rintro ⟨⟨a', b, c'⟩, hw, u, v, h1, h2⟩
    obtain ⟨-, e1, e2, -⟩ := (mem_ker_d2 X _).1 hw
    dsimp only at h1 h2 e1 e2
    rw [h1, map_add] at e1
    rw [h2, map_add] at e2
    refine ⟨X.delbar 1 0 u + X.del 0 1 v - b, ?_, ?_⟩
    · rw [map_sub, map_add, X.del_del, eq_neg_of_add_eq_zero_left (X.anticomm 1 0 u)]
      exact g1 e1
    · rw [map_sub, map_add, X.delbar_delbar, eq_neg_of_add_eq_zero_right (X.anticomm 0 1 v)]
      exact g2 e2
  · rintro ⟨α, h1, h2⟩
    refine ⟨(a, -α, c), (mem_ker_d2 X _).2 ⟨ha, by simp [h1], by simp [h2], hc⟩, 0, 0, by simp, by simp⟩

def p20 : LinearMap.ker (d2 X) →ₗ[ℂ] LinearMap.ker (X.del 2 0) :=
  (LinearMap.fst ℂ _ _ ∘ₗ (LinearMap.ker (d2 X)).subtype).codRestrict _
    (fun w => ((mem_ker_d2 X _).1 w.2).1)

def p02 : LinearMap.ker (d2 X) →ₗ[ℂ] LinearMap.ker (X.delbar 0 2) :=
  (LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ (LinearMap.ker (d2 X)).subtype).codRestrict _
    (fun w => ((mem_ker_d2 X _).1 w.2).2.2.2)

/-- The map `π` on closed 2-forms. -/
def pr : LinearMap.ker (d2 X) →ₗ[ℂ] H20 X × H02 X :=
  (Submodule.mkQ _ ∘ₗ p20 X).prod (Submodule.mkQ _ ∘ₗ p02 X)

/-- `π` on `H^2`. -/
def pi2 : H2 X →ₗ[ℂ] H20 X × H02 X := Submodule.liftQ _ (pr X) (by
  rintro ⟨w, hw⟩ h
  obtain ⟨⟨u, v⟩, huv⟩ := h
  simp only [Submodule.subtype_apply] at huv
  subst huv
  rw [LinearMap.mem_ker]
  refine Prod.ext ?_ ?_
  · exact (Submodule.Quotient.mk_eq_zero _).2 ⟨u, rfl⟩
  · exact (Submodule.Quotient.mk_eq_zero _).2 ⟨v, rfl⟩)

lemma in11_closed (α : Z11 X) : in11 X α ∈ LinearMap.ker (d2 X) := by
  obtain ⟨α, h1, h2⟩ := α
  rw [mem_ker_d2]
  have h1' : X.del 1 1 α = 0 := h1
  have h2' : X.delbar 1 1 α = 0 := h2
  simp [h1', h2']

/-- `(1,1)`-forms to `H^2`. -/
def j : Z11 X →ₗ[ℂ] H2 X := Submodule.mkQ _ ∘ₗ (in11 X ∘ₗ (Z11 X).subtype).codRestrict _ (in11_closed X)

lemma j_zero (α : Z11 X) : j X α = 0 ↔ in11 X α ∈ LinearMap.range (d1 X) :=
  Submodule.Quotient.mk_eq_zero _

lemma j_ker : LinearMap.ker (j X) = ((LinearMap.range (d1 X)).comap (in11 X)).submoduleOf (Z11 X) := by
  ext α
  rw [LinearMap.mem_ker, j_zero]
  rfl

lemma range_j : LinearMap.range (j X) = LinearMap.ker (pi2 X) := by
  ext x
  constructor
  · rintro ⟨α, rfl⟩
    rw [LinearMap.mem_ker]
    refine Prod.ext ?_ ?_
    · exact (Submodule.Quotient.mk_eq_zero _).2 ⟨0, (X.del 1 0).map_zero⟩
    · exact (Submodule.Quotient.mk_eq_zero _).2 ⟨0, (X.delbar 0 1).map_zero⟩
  · obtain ⟨⟨⟨a, b, c⟩, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    intro h
    rw [LinearMap.mem_ker] at h
    obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst h)
    obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.snd h)
    have hu' : X.del 1 0 u = a := hu
    have hv' : X.delbar 0 1 v = c := hv
    obtain ⟨-, e1, e2, -⟩ := (mem_ker_d2 X _).1 hw
    dsimp only at e1 e2
    have q1 : X.del 1 1 (b - X.delbar 1 0 u - X.del 0 1 v) = 0 := by
      rw [map_sub, map_sub, X.del_del, eq_neg_of_add_eq_zero_left (X.anticomm 1 0 u), hu']
      exact g3 e1
    have q2 : X.delbar 1 1 (b - X.delbar 1 0 u - X.del 0 1 v) = 0 := by
      rw [map_sub, map_sub, X.delbar_delbar, eq_neg_of_add_eq_zero_right (X.anticomm 0 1 v), hv']
      exact g4 e2
    refine ⟨⟨_, q1, q2⟩, ?_⟩
    refine (Submodule.Quotient.eq _).2 ⟨(-u, -v), ?_⟩
    change d1 X (-u, -v) = in11 X (b - X.delbar 1 0 u - X.del 0 1 v) - (a, b, c)
    simp only [d1, LinearMap.coe_mk, AddHom.coe_mk, map_neg, hu', hv']
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp; abel
    · simp

lemma surj_iff : Function.Surjective (pi2 X) ↔ MixedLemma X := by
  have key : Function.Surjective (pi2 X) ↔ ∀ (a : X.A 2 0) (c : X.A 0 2), X.del 2 0 a = 0 →
      X.delbar 0 2 c = 0 → ∃ α : X.A 1 1, X.del 1 1 α = X.delbar 2 0 a ∧ X.delbar 1 1 α = X.del 0 2 c := by
    constructor
    · intro hs a c ha hc
      rw [← obstruction X a c ha hc]
      obtain ⟨x, hx⟩ := hs (Submodule.Quotient.mk ⟨a, ha⟩, Submodule.Quotient.mk ⟨c, hc⟩)
      obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨u, hu⟩ := (Submodule.Quotient.eq _).1 (congrArg Prod.fst hx)
      obtain ⟨v, hv⟩ := (Submodule.Quotient.eq _).1 (congrArg Prod.snd hx)
      have hu' : X.del 1 0 u = w.1 - a := hu
      have hv' : X.delbar 0 1 v = w.2.2 - c := hv
      exact ⟨w, hw, u, v, by rw [hu']; abel, by rw [hv']; abel⟩
    · rintro hs ⟨y, z⟩
      obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      obtain ⟨w, hw, u, v, h1, h2⟩ := (obstruction X a c ha hc).2 (hs a c ha hc)
      refine ⟨Submodule.Quotient.mk ⟨w, hw⟩, Prod.ext ?_ ?_⟩
      · refine (Submodule.Quotient.eq _).2 ⟨u, ?_⟩
        change X.del 1 0 u = w.1 - a
        rw [h1]; abel
      · refine (Submodule.Quotient.eq _).2 ⟨v, ?_⟩
        change X.delbar 0 1 v = w.2.2 - c
        rw [h2]; abel
  rw [key]
  constructor
  · rintro h β γ ⟨⟨a, b, c⟩, hw⟩
    simp only [d2, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at hw
    obtain ⟨h1, h2, h3, h4⟩ := hw
    obtain ⟨α, e1, e2⟩ := h a c h1 h4
    exact ⟨α + b, by simp [d2, e1, e2, ← h2, ← h3, add_comm]⟩
  · intro h a c ha hc
    obtain ⟨α, hα⟩ := h (X.delbar 2 0 a) (X.del 0 2 c) ⟨(a, 0, c), by simp [d2, ha, hc]⟩
    simp only [d2, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq, in11, LinearMap.comp_apply,
      LinearMap.inr_apply, LinearMap.inl_apply, map_zero, zero_add, add_zero] at hα
    exact ⟨α, hα.2.1, hα.2.2.1⟩

/-- Conjugation identifies `H^{2,0}_∂` with `H^{0,2}_∂bar`. -/
lemma exists_conj : ∃ e : H20 X →ₛₗ[starRingEnd ℂ] H02 X, Function.Bijective e := by
  let f : LinearMap.ker (X.del 2 0) →ₛₗ[starRingEnd ℂ] LinearMap.ker (X.delbar 0 2) :=
    ((X.conj 2 0).toLinearMap.comp (LinearMap.ker (X.del 2 0)).subtype).codRestrict _ (by
      rintro ⟨a, ha⟩
      have ha' : X.del 2 0 a = 0 := ha
      change X.delbar 0 2 (X.conj 2 0 a) = 0
      rw [← X.conj_del, ha', map_zero])
  have hf : ∀ a, ((f a : X.A 0 2)) = X.conj 2 0 a := fun _ => rfl
  have hle : ∀ a, a ∈ (LinearMap.range (X.del 1 0)).submoduleOf (LinearMap.ker (X.del 2 0)) ↔
      f a ∈ (LinearMap.range (X.delbar 0 1)).submoduleOf (LinearMap.ker (X.delbar 0 2)) := by
    rintro ⟨a, ha⟩
    constructor
    · rintro ⟨u, hu⟩
      have hu' : X.del 1 0 u = a := hu
      refine ⟨X.conj 1 0 u, ?_⟩
      change _ = X.conj 2 0 a
      rw [← X.conj_del, hu']
    · rintro ⟨v, hv⟩
      have hv' : X.delbar 0 1 v = X.conj 2 0 a := hv
      refine ⟨(X.conj 1 0).symm v, ?_⟩
      change X.del 1 0 _ = a
      apply (X.conj 2 0).injective
      rw [X.conj_del, LinearEquiv.apply_symm_apply, hv']
  refine ⟨Submodule.mapQ _ _ f (fun a ha => (hle a).1 ha), ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    exact (Submodule.Quotient.mk_eq_zero _).2 ((hle a).2 hx)
  · intro y
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hc' : X.delbar 0 2 c = 0 := hc
    refine ⟨Submodule.Quotient.mk ⟨(X.conj 2 0).symm c, ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker]
      apply (X.conj 3 0).injective
      rw [X.conj_del, LinearEquiv.apply_symm_apply, hc', map_zero]
    · rw [Submodule.mapQ_apply]
      congr 1
      exact Subtype.ext ((X.conj 2 0).apply_symm_apply c)

lemma rank_conj : Module.rank ℂ (H20 X) = Module.rank ℂ (H02 X) := by
  obtain ⟨e, he⟩ := exists_conj X
  exact rank_eq_of_equiv_equiv (starRingEnd ℂ) (AddEquiv.ofBijective e.toAddMonoidHom he)
    (starRingAut (R := ℂ)).bijective (fun r m => e.map_smulₛₗ r m)

end P497796

open P497796 in
theorem OMA.solution : type_of% @OMA.S_mo_497796_c2.main := by
  intro X _ _ _
  have hf20 : finrank ℂ (H20 X) = finrank ℂ (H02 X) := by
    unfold finrank; rw [rank_conj]
  haveI : FiniteDimensional ℂ (H20 X) := by
    rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff, rank_conj]
    exact Module.rank_lt_aleph0 _ _
  have h1 := (pi2 X).finrank_range_add_finrank_ker
  have h2 : finrank ℂ (H20 X × H02 X) = 2 * finrank ℂ (H02 X) := by
    rw [finrank_prod, hf20]; ring
  have h3 : finrank ℂ (HdR11 X) = finrank ℂ (LinearMap.ker (pi2 X)) := by
    rw [← range_j]
    exact ((Submodule.quotEquivOfEq _ _ (j_ker X).symm).trans (j X).quotKerEquivRange).finrank_eq
  have h4 : finrank ℂ (LinearMap.range (pi2 X)) ≤ 2 * finrank ℂ (H02 X) := h2 ▸ Submodule.finrank_le _
  have h5 : finrank ℂ (LinearMap.range (pi2 X)) = 2 * finrank ℂ (H02 X) ↔ MixedLemma X := by
    rw [← surj_iff, ← LinearMap.range_eq_top, ← h2]
    exact ⟨Submodule.eq_top_of_finrank_eq, fun h => by rw [h, finrank_top]⟩
  have hle : (LinearMap.range (X.del 0 1 ∘ₗ X.delbar 0 0)).submoduleOf (Z11 X) ≤ LinearMap.ker (j X) := by
    rintro α ⟨f, hf⟩
    rw [LinearMap.mem_ker, j_zero]
    have hf' : X.del 0 1 (X.delbar 0 0 f) = α := hf
    exact ⟨(0, X.delbar 0 0 f), by simp [d1, hf', X.delbar_delbar]⟩
  let J : HBC11 X →ₗ[ℂ] H2 X := Submodule.liftQ _ (j X) hle
  have hJr : LinearMap.range J = LinearMap.ker (pi2 X) := by rw [Submodule.range_liftQ, range_j]
  have h6 := J.finrank_range_add_finrank_ker
  rw [hJr] at h6
  have h7 : finrank ℂ (LinearMap.ker J) = 0 ↔ DDbarLemma X := by
    rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot, injective_iff_map_eq_zero]
    constructor
    · intro h α hα
      have hc : α ∈ Z11 X := by
        obtain ⟨⟨u, v⟩, huv⟩ := hα
        simp only [d1, LinearMap.coe_mk, AddHom.coe_mk, in11, LinearMap.comp_apply,
          LinearMap.inr_apply, LinearMap.inl_apply, Prod.mk.injEq] at huv
        obtain ⟨e1, rfl, e3⟩ := huv
        constructor
        · rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, X.del_del, add_zero,
            eq_neg_of_add_eq_zero_left (X.anticomm 1 0 u), e1, map_zero, neg_zero]
        · rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, X.delbar_delbar, zero_add,
            eq_neg_of_add_eq_zero_right (X.anticomm 0 1 v), e3, map_zero, neg_zero]
      obtain ⟨f, hf⟩ := (Submodule.Quotient.mk_eq_zero _).1
        (h (Submodule.Quotient.mk ⟨α, hc⟩) ((j_zero X ⟨α, hc⟩).2 hα))
      exact ⟨f, hf.symm⟩
    · intro h x hx
      obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨f, hf⟩ := h α ((j_zero X α).1 hx)
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨f, hf.symm⟩
  refine ⟨by omega, ?_, ?_, fun a c ha hc => obstruction X a c ha hc⟩
  · rw [← h5, ← h7]; omega
  · rw [← h5, h3]; omega

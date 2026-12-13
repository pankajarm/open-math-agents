import OMAStatements.S_mo_397612
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

namespace OMA.X224w5E

open OMA.S_mo_397612

theorem card_aux {a b : Cardinal} (h : a * b = 1) : a = 1 := by
  have ha : a ≠ 0 := by rintro rfl; simp at h
  have hb : b ≠ 0 := by rintro rfl; simp at h
  apply le_antisymm
  · calc a ≤ a * b := le_mul_of_one_le_right' (Cardinal.one_le_iff_ne_zero.2 hb)
      _ = 1 := h
  · exact Cardinal.one_le_iff_ne_zero.2 ha

theorem rank_one {k : Type} [Field k] {O' : Type} {P' : Type*} [AddCommGroup O'] [Module k O']
    [AddCommGroup P'] [Module k P'] (Φ : O' ⊗[k] P' ≃ₗ[k] k) : Module.rank k O' = 1 := by
  have h1 := Φ.lift_rank_eq
  rw [rank_tensorProduct, Module.rank_self, Cardinal.lift_one, Cardinal.lift_mul, Cardinal.lift_lift,
    Cardinal.lift_lift] at h1
  exact Cardinal.lift_eq_one.1 (card_aux h1)

section ops
variable {k : Type} [Field k] {O : ℕ → Type} [∀ n, AddCommGroup (O n)] [∀ n, Module k (O n)]

theorem castArity_heq {a b : ℕ} (h : a = b) (x : O a) : HEq (castArity h x) x := by
  subst h; rfl

theorem castArity_smul {a b : ℕ} (h : a = b) (c : k) (x : O a) :
    castArity h (c • x) = c • castArity h x := by
  subst h; rfl

theorem castArity_ne {a b : ℕ} (h : a = b) (x : O a) (hx : x ≠ 0) : castArity h x ≠ 0 := by
  subst h; exact hx

theorem cast_cancel {a b c : ℕ} (h1 : a = b) (h2 : c = b) (x : O a) (y : O c)
    (h : castArity h1 x = castArity h2 y) : HEq x y :=
  (castArity_heq h1 x).symm.trans ((heq_of_eq h).trans (castArity_heq h2 y))

theorem castArity_self {a : ℕ} (h : a = a) (x : O a) : castArity h x = x := rfl

theorem circ_heq (circ : ∀ m n, Fin (m + 1) → O (m + 1) →ₗ[k] O n →ₗ[k] O (m + n))
    {m m' n n' : ℕ} (hm : m = m') (hn : n = n') (i : Fin (m + 1)) (i' : Fin (m' + 1))
    (hi : i.val = i'.val) {x : O (m + 1)} {x' : O (m' + 1)} {y : O n} {y' : O n'}
    (hx : HEq x x') (hy : HEq y y') : HEq (circ m n i x y) (circ m' n' i' x' y') := by
  subst hm; subst hn
  obtain rfl : i = i' := Fin.ext hi
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hy
  rfl

theorem bc_smul (circ : ∀ m n, Fin (m + 1) → O (m + 1) →ₗ[k] O n →ₗ[k] O (m + n))
    (a b : ℕ) (c : k) (x : O 2) (y : O a) (z : O b) :
    binaryComp circ a b (c • x) y z = c • binaryComp circ a b x y z := by
  unfold binaryComp
  rw [map_smul, LinearMap.smul_apply, castArity_smul, map_smul, LinearMap.smul_apply]

/-- The normalized generators. -/
def eSeq (circ : ∀ m n, Fin (m + 1) → O (m + 1) →ₗ[k] O n →ₗ[k] O (m + n))
    (e0 : O 0) (u : O 1) (e2 : O 2) : ∀ n, O n
  | 0 => e0
  | 1 => u
  | (n + 2) => castArity (by omega : 1 + (n + 1) = n + 2)
      (circ 1 (n + 1) 0 e2 (eSeq circ e0 u e2 (n + 1)))

theorem eSeq_heq (circ : ∀ m n, Fin (m + 1) → O (m + 1) →ₗ[k] O n →ₗ[k] O (m + n))
    (e0 : O 0) (u : O 1) (e2 : O 2) {a b : ℕ} (h : a = b) :
    HEq (eSeq circ e0 u e2 a) (eSeq circ e0 u e2 b) := by
  subst h; rfl

end ops

theorem part2 : (∀ (k : Type) [Field k] (d₁ d₂ : ℤ) (n : ℕ) (σ τ : Equiv.Perm (Fin n)),
      suspDeg d₁ n + suspDeg d₂ n = suspDeg (d₁ + d₂) n ∧
      suspDeg d₁ n + suspDeg (-d₁) n = 0 ∧
      suspSign (k := k) d₁ n 1 = 1 ∧
      suspSign (k := k) d₁ n (σ * τ) = suspSign (k := k) d₁ n σ * suspSign (k := k) d₁ n τ ∧
      suspSign (k := k) d₁ n σ * suspSign (k := k) d₂ n σ = suspSign (k := k) (d₁ + d₂) n σ ∧
      suspSign (k := k) d₁ n σ * suspSign (k := k) (-d₁) n σ = 1) := by
  intro k _ d₁ d₂ n σ τ
  have sq : ((Equiv.Perm.sign σ : ℤ) : k) * ((Equiv.Perm.sign σ : ℤ) : k) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  refine ⟨by unfold suspDeg; ring, by unfold suspDeg; ring, ?_, ?_, ?_, ?_⟩
  · unfold suspSign; split_ifs <;> simp
  · unfold suspSign; split_ifs <;> simp
  · unfold suspSign
    by_cases h1 : Even d₁ <;> by_cases h2 : Even d₂
    · rw [if_pos h1, if_pos h2, if_pos (h1.add h2), one_mul]
    · rw [if_pos h1, if_neg h2, if_neg (by rw [Int.even_add]; tauto), one_mul]
    · rw [if_neg h1, if_pos h2, if_neg (by rw [Int.even_add]; tauto), mul_one]
    · rw [if_neg h1, if_neg h2, if_pos (by rw [Int.even_add]; tauto), sq]
  · unfold suspSign
    by_cases h1 : Even d₁
    · rw [if_pos h1, if_pos (even_neg.2 h1), one_mul]
    · rw [if_neg h1, if_neg (by rwa [even_neg]), sq]

theorem part3 : (∀ (X : Type) (μ₁ μ₂ : X → X → X) (e₁ e₂ : X),
      (∀ x, μ₁ e₁ x = x ∧ μ₁ x e₁ = x) →
      (∀ x, μ₂ e₂ x = x ∧ μ₂ x e₂ = x) →
      (∀ a b c d, μ₁ (μ₂ a b) (μ₂ c d) = μ₂ (μ₁ a c) (μ₁ b d)) →
      e₁ = e₂ ∧ μ₁ = μ₂ ∧
      (∀ a b, μ₁ a b = μ₁ b a) ∧
      (∀ a b c, μ₁ (μ₁ a b) c = μ₁ a (μ₁ b c))) := by
  intro X μ₁ μ₂ e₁ e₂ h1 h2 hd
  have u1 : EckmannHilton.IsUnital μ₁ e₁ :=
    EckmannHilton.IsUnital.mk { left_id := fun x => (h1 x).1, right_id := fun x => (h1 x).2 }
  have u2 : EckmannHilton.IsUnital μ₂ e₂ :=
    EckmannHilton.IsUnital.mk { left_id := fun x => (h2 x).1, right_id := fun x => (h2 x).2 }
  have hm := EckmannHilton.mul u1 u2 hd
  refine ⟨EckmannHilton.one u1 u2 hd, hm, fun a b => ?_, fun a b c => ?_⟩
  · rw [hm]; exact (EckmannHilton.mul_comm u1 u2 hd).comm a b
  · rw [hm]; exact (EckmannHilton.mul_assoc u1 u2 hd).assoc a b c


theorem insert_swap (m : ℕ) (i : Fin (m + 1)) :
    insertPerm m 2 i (Equiv.swap 0 1) = Equiv.swap i.castSucc i.succ := by
  apply Equiv.ext
  intro j
  apply Fin.ext
  simp only [insertPerm, Equiv.coe_fn_mk, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castSucc,
    Fin.val_succ]
  split_ifs <;> simp_all <;> split_ifs <;> simp_all <;> omega

theorem swapBlock_eq : swapBlock 2 2 = insertPerm 2 2 1 (Equiv.swap 0 1) *
    insertPerm 2 2 0 (Equiv.swap 0 1) * insertPerm 2 2 2 (Equiv.swap 0 1) *
    insertPerm 2 2 1 (Equiv.swap 0 1) := by
  decide


theorem part1 : (∀ (k : Type) [Field k] (O : ℕ → Type)
      [∀ n, AddCommGroup (O n)] [∀ n, Module k (O n)]
      (actO : ∀ n, Equiv.Perm (Fin n) → O n ≃ₗ[k] O n)
      (uO : O 1)
      (circO : ∀ m n, Fin (m + 1) → O (m + 1) →ₗ[k] O n →ₗ[k] O (m + n)),
      IsSymmetricOperad O actO uO circO →
      IsHadamardInvertible O actO uO circO →
      (∀ n σ, actO n σ = LinearEquiv.refl k (O n)) ∧
      ∃ φ : ∀ n, O n ≃ₗ[k] k,
        φ 1 uO = 1 ∧
        (∀ n σ x, φ n (actO n σ x) = φ n x) ∧
        (∀ m n i x y, φ (m + n) (circO m n i x y) = φ (m + 1) x * φ n y)) := by
  intro k _ O _ _ act u circ hS hH
  obtain ⟨hact1, hactmul, hunitL, hunitR, hassoc, hequiv, hswap⟩ := hS
  obtain ⟨P, _, _, actP, uP, circP, Φ, hΦ1, hΦ2, hΦ3⟩ := hH
  have finrank1 : ∀ n, Module.finrank k (O n) = 1 := fun n =>
    Module.finrank_eq_of_rank_eq (by rw [rank_one (Φ n), Nat.cast_one])
  have span1 : ∀ n (v : O n), v ≠ 0 → ∀ w : O n, ∃ c : k, c • v = w := fun n v hv =>
    (finrank_eq_one_iff_of_nonzero' v hv).1 (finrank1 n)
  have exne : ∀ n, ∃ v : O n, v ≠ 0 := by
    intro n
    have : Nontrivial (O n) := Module.nontrivial_of_finrank_eq_succ (finrank1 n)
    exact exists_ne 0
  have pair : ∀ n (x : O n), x ≠ 0 → ∃ x' : P n, Φ n (x ⊗ₜ[k] x') ≠ 0 := by
    intro n x hx
    by_contra h
    push Not at h
    have hz : ∀ t : O n ⊗[k] P n, Φ n t = 0 := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => exact map_zero _
      | tmul a b =>
        obtain ⟨c, rfl⟩ := span1 n x hx a
        rw [← TensorProduct.smul_tmul', map_smul, h b, smul_zero]
      | add s t hs ht => rw [map_add, hs, ht, add_zero]
    have := hz ((Φ n).symm 1)
    rw [LinearEquiv.apply_symm_apply] at this
    exact one_ne_zero this
  have nz : ∀ m n (i : Fin (m + 1)) (x : O (m + 1)) (y : O n), x ≠ 0 → y ≠ 0 →
      circ m n i x y ≠ 0 := by
    intro m n i x y hx hy hc
    obtain ⟨x', hx'⟩ := pair _ x hx
    obtain ⟨y', hy'⟩ := pair _ y hy
    have := hΦ3 m n i x y x' y'
    rw [hc, TensorProduct.zero_tmul, map_zero] at this
    exact mul_ne_zero hx' hy' this.symm
  have hu : u ≠ 0 := by
    intro h
    rw [h, TensorProduct.zero_tmul, map_zero] at hΦ1
    exact zero_ne_one hΦ1
  obtain ⟨e2, he2⟩ := exne 2
  obtain ⟨ε, hε⟩ := span1 2 e2 he2 (act 2 (Equiv.swap 0 1) e2)
  have hins : ∀ m (i : Fin (m + 1)) (z : O (m + 2)),
      act (m + 2) (insertPerm m 2 i (Equiv.swap 0 1)) z = ε • z := by
    intro m i z
    obtain ⟨x, hx⟩ := exne (m + 1)
    obtain ⟨c, rfl⟩ := span1 (m + 2) (circ m 2 i x e2) (nz m 2 i x e2 hx he2) z
    rw [map_smul, hequiv, ← hε, map_smul, smul_comm]
  have hεε : ε * ε = 1 := by
    have h := hactmul 2 (Equiv.swap 0 1) (Equiv.swap 0 1) e2
    rw [Equiv.swap_mul_self, hact1, LinearEquiv.refl_apply, ← hε, map_smul, ← hε, smul_smul] at h
    have : (ε * ε - 1) • e2 = 0 := by rw [sub_smul, ← h, one_smul, sub_self]
    rcases smul_eq_zero.1 this with h' | h'
    · exact sub_eq_zero.1 h'
    · exact absurd h' he2
  have hact4 : ∀ z, act (2 + 2) (swapBlock 2 2) z = z := by
    intro z
    rw [swapBlock_eq, hactmul, hactmul, hactmul, hins, hins, hins, hins, smul_smul, smul_smul,
      smul_smul, show ε * ε * ε * ε = 1 by rw [hεε, one_mul, hεε], one_smul]
  have hε1 : ε = 1 := by
    have h := hswap 2 2 e2 e2 e2
    rw [← hε, bc_smul, map_smul, hact4, castArity_self] at h
    have hB : binaryComp circ 2 2 e2 e2 e2 ≠ 0 := by
      unfold binaryComp
      exact nz _ _ _ _ _ (castArity_ne _ _ (nz _ _ _ _ _ he2 he2)) he2
    have : (ε - 1) • binaryComp circ 2 2 e2 e2 e2 = 0 := by rw [sub_smul, h, one_smul, sub_self]
    rcases smul_eq_zero.1 this with h' | h'
    · exact sub_eq_zero.1 h'
    · exact absurd h' hB
  have hadj : ∀ m (i : Fin (m + 1)),
      act (m + 2) (Equiv.swap i.castSucc i.succ) = LinearEquiv.refl k _ := by
    intro m i
    rw [← insert_swap]
    ext z
    rw [hins, hε1, one_smul]
    rfl
  have hactT : ∀ n σ, act n σ = LinearEquiv.refl k (O n) := by
    intro n σ
    rcases n with _ | _ | m
    · rw [show σ = 1 from Equiv.ext fun x => @Subsingleton.elim (Fin 0) _ _ _]
      exact hact1 0
    · rw [show σ = 1 from Equiv.ext fun x => @Subsingleton.elim (Fin 1) _ _ _]
      exact hact1 _
    · have hmem : σ ∈ (⊤ : Submonoid (Equiv.Perm (Fin (m + 2)))) := trivial
      rw [← Equiv.Perm.mclosure_swap_castSucc_succ (m + 1)] at hmem
      induction hmem using Submonoid.closure_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact hadj m i
      | one => exact hact1 _
      | mul x y _ _ hx hy =>
        ext z
        rw [hactmul, hx, hy]
        rfl
  have hL : circ 1 0 0 e2 ≠ 0 := by
    obtain ⟨y, hy⟩ := exne 0
    intro h
    exact nz 1 0 0 e2 y he2 hy (by rw [h]; rfl)
  obtain ⟨e0, he0⟩ := surjective_of_nonzero_of_finrank_eq_one (finrank1 (1 + 0)) hL u
  set e := eSeq circ e0 u e2 with he_def
  have eU : ∀ n, HEq (circ 1 n 0 e2 (e n)) (e (n + 1)) := by
    intro n
    rcases n with _ | n
    · exact heq_of_eq he0
    · exact (castArity_heq _ _).symm
  have eV : ∀ a, HEq (circ 1 a 1 e2 (e a)) (e (a + 1)) := by
    intro a
    have h := hswap a 1 e2 (e a) u
    simp only [hactT, LinearEquiv.refl_apply] at h
    unfold binaryComp at h
    simp only [hunitR] at h
    have hh := cast_cancel (O := O) _ _ _ _ h
    refine HEq.trans ?_ (hh.symm.trans (eU a))
    exact circ_heq circ rfl rfl _ _ rfl (castArity_heq _ _).symm HEq.rfl
  have claim : ∀ N p (j : Fin (N + 1)), HEq (circ N p j (e (N + 1)) (e p)) (e (N + p)) := by
    intro N
    induction N with
    | zero =>
      intro p j
      obtain rfl : j = 0 := @Subsingleton.elim (Fin 1) _ _ _
      show HEq (circ 0 p 0 u (e p)) (e (0 + p))
      rw [hunitL]
      exact (castArity_heq _ _).trans (eSeq_heq circ e0 u e2 (by omega))
    | succ n ih =>
      intro p j
      by_cases hj : j.val ≤ n
      · have h := hassoc 1 n p 0 ⟨j.val, by omega⟩ e2 (e (n + 1)) (e p)
        refine HEq.trans ?_ ((heq_of_eq h).trans ((castArity_heq _ _).trans ?_))
        · exact circ_heq circ (by omega) rfl _ _ (by simp) (eU (n + 1)).symm HEq.rfl
        · exact (circ_heq circ rfl rfl 0 0 rfl HEq.rfl (ih p ⟨j.val, by omega⟩)).trans
            ((eU (n + p)).trans (eSeq_heq circ e0 u e2 (by omega)))
      · have h := hassoc 1 n p 1 ⟨n, by omega⟩ e2 (e (n + 1)) (e p)
        refine HEq.trans ?_ ((heq_of_eq h).trans ((castArity_heq _ _).trans ?_))
        · exact circ_heq circ (by omega) rfl _ _ (by simp; omega) (eV (n + 1)).symm HEq.rfl
        · exact (circ_heq circ rfl rfl 1 1 rfl HEq.rfl (ih p ⟨n, by omega⟩)).trans
            ((eV (n + p)).trans (eSeq_heq circ e0 u e2 (by omega)))
  have he1 : ∀ n, e (n + 1) ≠ 0 := by
    intro n
    induction n with
    | zero => exact hu
    | succ n ih => exact castArity_ne _ _ (nz _ _ _ _ _ he2 ih)
  have hne : ∀ n, e n ≠ 0 := by
    intro n
    rcases n with _ | n
    · intro h
      apply hu
      rw [← he0]
      show circ 1 0 0 e2 (e 0) = 0
      rw [h, map_zero]
    · exact he1 n
  let F : ∀ n, k ≃ₗ[k] O n := fun n => LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton k (O n) (e n))
    ⟨fun a b hab => smul_left_injective k (hne n) hab, fun w => span1 n (e n) (hne n) w⟩
  have hF : ∀ n c, F n c = c • e n := fun n c => rfl
  refine ⟨hactT, fun n => (F n).symm, ?_, ?_, ?_⟩
  · show (F 1).symm (e 1) = 1
    rw [← one_smul k (e 1), ← hF, LinearEquiv.symm_apply_apply]
  · intro n σ x
    rw [hactT]
    rfl
  · intro m n i x y
    obtain ⟨a, rfl⟩ := span1 (m + 1) (e (m + 1)) (hne _) x
    obtain ⟨b, rfl⟩ := span1 n (e n) (hne n) y
    have hc : circ m n i (a • e (m + 1)) (b • e n) = (b * a) • e (m + n) := by
      simp only [map_smul, LinearMap.smul_apply, smul_smul]
      rw [eq_of_heq (claim m n i)]
    show (F (m + n)).symm (circ m n i (a • e (m + 1)) (b • e n)) =
      (F (m + 1)).symm (a • e (m + 1)) * (F n).symm (b • e n)
    rw [hc, ← hF, ← hF, ← hF]
    simp only [LinearEquiv.symm_apply_apply]
    ring

end OMA.X224w5E

theorem OMA.solution : type_of% @OMA.S_mo_397612.main :=
  ⟨OMA.X224w5E.part1, OMA.X224w5E.part2, OMA.X224w5E.part3⟩

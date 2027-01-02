import OMAStatements.S_mo_230695_c2
import Mathlib

namespace MO230695
open Matrix OMA.S_mo_230695_c2

section lin
variable {V : Type} [AddCommGroup V] [Module ℂ V] {A B : Module.End ℂ V} {q : ℂ}

lemma eig_pow (h : A * B = q • (B * A)) {v : V} {l : ℂ} (hv : A v = l • v) (k : ℕ) :
    A ((B ^ k) v) = (q ^ k * l) • (B ^ k) v := by
  induction k with
  | zero => simp [hv]
  | succ k ih =>
    have h1 : A (B ((B ^ k) v)) = q • B (A ((B ^ k) v)) := LinearMap.congr_fun h _
    rw [pow_succ', Module.End.mul_apply, h1, ih, map_smul, smul_smul]; congr 1; ring

lemma pow_ne {B : Module.End ℂ V} (hB : Function.Injective B) {v : V} (hv : v ≠ 0) (k : ℕ) : (B ^ k) v ≠ 0 := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact fun h => ih (hB (h.trans (map_zero B).symm))

lemma li (h : A * B = q • (B * A)) (hA : Function.Injective A) (hB : Function.Injective B) {n : ℕ}
    (hq : IsPrimitiveRoot q n) {v : V} {l : ℂ} (hv0 : v ≠ 0) (hv : A v = l • v) :
    LinearIndependent ℂ fun k : Fin n => (B ^ (k : ℕ)) v := by
  have hl : l ≠ 0 := by
    rintro rfl
    exact hv0 (hA (by rw [hv, zero_smul, map_zero]))
  refine Module.End.eigenvectors_linearIndependent' A (fun k : Fin n => q ^ (k : ℕ) * l) ?_ _ fun k => ?_
  · intro i j hij
    exact Fin.ext (hq.pow_inj i.2 j.2 (mul_right_cancel₀ hl hij))
  · exact ⟨Module.End.mem_eigenspace_iff.2 (eig_pow h hv k), pow_ne hB hv0 k⟩

lemma exists_eig [FiniteDimensional ℂ V] (A : Module.End ℂ V) {W : Submodule ℂ V} (hW : W ≠ ⊥)
    (h : ∀ v ∈ W, A v ∈ W) : ∃ v ∈ W, v ≠ 0 ∧ ∃ l : ℂ, A v = l • v := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue (A.restrict h)
  obtain ⟨w, hw⟩ := hl.exists_hasEigenvector
  refine ⟨w, w.2, fun h0 => hw.2 (Subtype.ext h0), l, ?_⟩
  exact congrArg Subtype.val hw.apply_eq_smul

/-- with `q` primitive of order the dimension, there are no proper invariant subspaces -/
lemma irr [FiniteDimensional ℂ V] (h : A * B = q • (B * A)) (hA : Function.Injective A) (hB : Function.Injective B)
    (hq : IsPrimitiveRoot q (Module.finrank ℂ V)) (W : Submodule ℂ V) (hWA : ∀ v ∈ W, A v ∈ W) (hWB : ∀ v ∈ W, B v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  obtain ⟨v, hvW, hv0, l, hv⟩ := exists_eig A hW hWA
  have hli := li h hA hB hq hv0 hv
  have hmem : ∀ k : ℕ, (B ^ k) v ∈ W := by
    intro k
    induction k with
    | zero => simpa using hvW
    | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact hWB _ ih
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp)
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact hmem k

/-- an irreducible pair has dimension at most the order of `q` -/
lemma dim_le [FiniteDimensional ℂ V] [Nontrivial V] (h : A * B = q • (B * A))
    (hirr : ∀ W : Submodule ℂ V, (∀ v ∈ W, A v ∈ W ∧ B v ∈ W) → W = ⊥ ∨ W = ⊤) {d : ℕ} (hd : 0 < d) (hq : q ^ d = 1) :
    Module.finrank ℂ V ≤ d := by
  -- `B ^ d` is a scalar
  have hc : A * B ^ d = B ^ d * A := by
    have : ∀ k : ℕ, A * B ^ k = q ^ k • (B ^ k * A) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul, ← mul_assoc,
          ← pow_succ]
    rw [this, hq, one_smul]
  obtain ⟨b, hb⟩ := Module.End.exists_eigenvalue (B ^ d)
  have hE := (hirr (Module.End.eigenspace (B ^ d) b) fun v hv => by
    rw [Module.End.mem_eigenspace_iff] at hv
    constructor
    · rw [Module.End.mem_eigenspace_iff, ← Module.End.mul_apply, ← hc, Module.End.mul_apply, hv, map_smul]
    · rw [Module.End.mem_eigenspace_iff, ← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hv,
        map_smul]).resolve_left hb
  have hbv : ∀ v, (B ^ d) v = b • v := fun v => Module.End.mem_eigenspace_iff.1 (hE ▸ Submodule.mem_top)
  obtain ⟨v, -, hv0, l, hv⟩ := exists_eig A (W := ⊤) top_ne_bot fun _ _ => Submodule.mem_top
  let W : Submodule ℂ V := Submodule.span ℂ (Set.range fun k : Fin d => (B ^ (k : ℕ)) v)
  have hgen : ∀ k : Fin d, (B ^ (k : ℕ)) v ∈ W := fun k => Submodule.subset_span ⟨k, rfl⟩
  have hinv : ∀ w ∈ W, A w ∈ W ∧ B w ∈ W := by
    intro w hw
    have h1 : W ≤ W.comap A ⊓ W.comap B := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k, rfl⟩
      refine ⟨?_, ?_⟩
      · change A ((B ^ (k : ℕ)) v) ∈ W
        rw [eig_pow h hv]; exact W.smul_mem _ (hgen k)
      · change B ((B ^ (k : ℕ)) v) ∈ W
        rw [← Module.End.mul_apply, ← pow_succ']
        by_cases hk : (k : ℕ) + 1 < d
        · exact hgen ⟨k + 1, hk⟩
        · have : (k : ℕ) + 1 = d := by have := k.2; omega
          rw [this, hbv]
          have := hgen ⟨0, hd⟩
          simp only [pow_zero, Module.End.one_apply] at this
          exact W.smul_mem _ this
    exact h1 hw
  have hWt : W = ⊤ := (hirr W hinv).resolve_left fun h0 => hv0 (by
    have := hgen ⟨0, hd⟩
    rw [h0] at this; simpa using this)
  have := finrank_range_le_card (R := ℂ) (fun k : Fin d => (B ^ (k : ℕ)) v)
  rw [Set.finrank] at this
  change Module.finrank ℂ W ≤ _ at this
  rw [hWt, finrank_top, Fintype.card_fin] at this
  exact this

/-- two representations with the same central values are equivalent -/
lemma conj [FiniteDimensional ℂ V] [Nontrivial V] {A' B' : Module.End ℂ V} (h : A * B = q • (B * A))
    (h' : A' * B' = q • (B' * A'))
    (hA : Function.Injective A) (hB : Function.Injective B) (hA' : Function.Injective A') (hB' : Function.Injective B')
    {n : ℕ} (hn : n = Module.finrank ℂ V) (hq : IsPrimitiveRoot q n) {α β : ℂ} (h1 : ∀ v, (A ^ n) v = α • v) (h2 : ∀ v, (A' ^ n) v = α • v)
    (h3 : ∀ v, (B ^ n) v = β • v) (h4 : ∀ v, (B' ^ n) v = β • v) :
    ∃ P : V ≃ₗ[ℂ] V, (∀ v, P (A v) = A' (P v)) ∧ ∀ v, P (B v) = B' (P v) := by
  have hn0 : 0 < n := hn ▸ Module.finrank_pos
  have hpow : ∀ (T : Module.End ℂ V) (v : V) (l : ℂ), T v = l • v → ∀ k : ℕ, (T ^ k) v = l ^ k • v := by
    intro T v l hv k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, ← pow_succ]
  obtain ⟨v, -, hv0, l, hv⟩ := exists_eig A (W := ⊤) top_ne_bot fun _ _ => Submodule.mem_top
  obtain ⟨u, -, hu0, m, hu⟩ := exists_eig A' (W := ⊤) top_ne_bot fun _ _ => Submodule.mem_top
  have hl : l ^ n = α := smul_left_injective ℂ hv0 ((hpow A v l hv n).symm.trans (h1 v))
  have hm : m ^ n = α := smul_left_injective ℂ hu0 ((hpow A' u m hu n).symm.trans (h2 u))
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hu0 (hA' (by rw [hu, zero_smul, map_zero]))
  have : NeZero n := ⟨hn0.ne'⟩
  obtain ⟨j, -, hj⟩ := hq.eq_pow_of_pow_eq_one (ξ := l / m) (by rw [div_pow, hl, hm, div_self]; rw [← hm]; exact pow_ne_zero _ hm0)
  let v' := (B' ^ j) u
  have hv0' : v' ≠ 0 := pow_ne hB' hu0 j
  have hv' : A' v' = l • v' := by
    rw [eig_pow h' hu, hj, div_mul_cancel₀ _ hm0]
  have l1 := li h hA hB hq hv0 hv
  have l2 := li h' hA' hB' hq hv0' hv'
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank l1 (by simp [hn])
  let b' := basisOfLinearIndependentOfCardEqFinrank l2 (by simp [hn])
  have hb : ∀ k, b k = (B ^ (k : ℕ)) v := fun k => by simp [b]
  have hb' : ∀ k, b' k = (B' ^ (k : ℕ)) v' := fun k => by simp [b']
  let P := b.equiv b' (Equiv.refl _)
  have hP : ∀ k, P (b k) = b' k := fun k => by simp [P]
  refine ⟨P, ?_, ?_⟩
  · intro w
    have : P.toLinearMap ∘ₗ A = A' ∘ₗ P.toLinearMap := by
      refine b.ext fun k => ?_
      change P (A (b k)) = A' (P (b k))
      rw [hP, hb, hb', eig_pow h hv, eig_pow h' hv', map_smul, ← hb, hP, hb']
    exact LinearMap.congr_fun this w
  · intro w
    have : P.toLinearMap ∘ₗ B = B' ∘ₗ P.toLinearMap := by
      refine b.ext fun k => ?_
      change P (B (b k)) = B' (P (b k))
      rw [hP, hb, hb', ← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ', ← pow_succ']
      by_cases hk : (k : ℕ) + 1 < n
      · have e1 := hb ⟨k + 1, hk⟩
        have e2 := hb' ⟨k + 1, hk⟩
        simp only at e1 e2
        rw [← e1, ← e2, hP]
      · have : (k : ℕ) + 1 = n := by have := k.2; omega
        rw [this, h3, h4, map_smul]
        have e1 := hb ⟨0, hn0⟩
        have e2 := hb' ⟨0, hn0⟩
        simp only [pow_zero, Module.End.one_apply] at e1 e2
        rw [← e1, hP, e2]
    exact LinearMap.congr_fun this w

end lin

/-! ### matrices -/
variable {n : ℕ} {q : ℂ} {A B : Matrix (Fin n) (Fin n) ℂ}

lemma inj_of_unitary (h : A ∈ unitaryGroup (Fin n) ℂ) : Function.Injective (toLin' A) := by
  have h1 := mem_unitaryGroup_iff'.1 h
  intro v w hvw
  rw [toLin'_apply, toLin'_apply] at hvw
  have := congrArg (fun x => star A *ᵥ x) hvw
  simpa [mulVec_mulVec, h1] using this

lemma rel_lin (h : A * B = q • (B * A)) : toLin' A * toLin' B = q • (toLin' B * toLin' A) := by
  have := congrArg toLin' h
  rwa [toLin'_mul, map_smul, toLin'_mul] at this

lemma pow_lin (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) {α : ℂ} (h : A ^ k = α • 1) (v : Fin n → ℂ) :
    ((toLin' A) ^ k) v = α • v := by
  rw [← toLin'_pow, h, toLin'_apply, smul_mulVec, one_mulVec]

lemma root_of_det (hA : A ∈ unitaryGroup (Fin n) ℂ) (hB : B ∈ unitaryGroup (Fin n) ℂ) (h : A * B = q • (B * A)) :
    q ^ n = 1 := by
  have hd : ∀ M ∈ unitaryGroup (Fin n) ℂ, M.det ≠ 0 := by
    intro M hM h0
    have := congrArg det (mem_unitaryGroup_iff.1 hM)
    rw [det_mul, h0, zero_mul, det_one] at this
    exact zero_ne_one this
  have h1 := congrArg det h
  rw [det_mul, det_smul, det_mul, Fintype.card_fin, mul_comm B.det] at h1
  exact mul_right_cancel₀ (mul_ne_zero (hd A hA) (hd B hB)) (by rw [one_mul, ← h1])

/-- clock and shift matrices -/
lemma clock (hn : 1 ≤ n) (hq : IsPrimitiveRoot q n) : ∃ A B : Matrix (Fin n) (Fin n) ℂ, Pair n q A B := by
  have : NeZero n := ⟨by omega⟩
  have hq1 : ‖q‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hq.pow_eq_one (NeZero.ne n)
  let σ : Equiv.Perm (Fin n) := Equiv.addRight 1
  let A : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => q ^ (i : ℕ)
  let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => if i = σ j then 1 else 0
  refine ⟨A, B, ?_, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext1 i
    simp only [Pi.star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hq1, one_pow,
      Complex.ofReal_one]
  · rw [mem_unitaryGroup_iff']
    ext i j
    simp only [star_eq_conjTranspose, mul_apply, conjTranspose_apply, B, of_apply]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases h : i = j
      · subst h; simp
      · simp [h, one_apply]
    · intro k _ hk; simp [hk]
    · simp
  · ext i j
    simp only [A, B, diagonal_mul, mul_diagonal, Matrix.smul_apply, of_apply, smul_eq_mul]
    by_cases h : i = σ j
    · subst h
      simp only [if_true, mul_one, one_mul]
      have e : ((σ j : Fin n) : ℕ) = ((j : ℕ) + 1) % n := by
        change ((j + 1 : Fin n) : ℕ) = _
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      have e2 : q ^ (((j : ℕ) + 1) % n) = q ^ ((j : ℕ) + 1) := by
        conv_rhs => rw [← Nat.div_add_mod ((j : ℕ) + 1) n, pow_add, pow_mul, hq.pow_eq_one, one_pow, one_mul]
      rw [e, e2, pow_succ']
    · simp [h]

end MO230695

open Matrix OMA.S_mo_230695_c2 MO230695 in
theorem OMA.solution : type_of% @OMA.S_mo_230695_c2.main := by
  refine ⟨fun n hn q => ⟨?_, fun hq => ?_⟩, ?_⟩
  · rintro ⟨A, B, ⟨hA, hB, h⟩, hirr⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hqn := root_of_det hA hB h
    have hpos : 0 < orderOf q := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hqn⟩)
    have hle := dim_le (rel_lin h) (fun W hW => hirr W fun v hv => by simpa using hW v hv) hpos
      (pow_orderOf_eq_one q)
    rw [Module.finrank_fin_fun] at hle
    have : orderOf q = n := le_antisymm (Nat.le_of_dvd hn (orderOf_dvd_of_pow_eq_one hqn)) hle
    exact this ▸ IsPrimitiveRoot.orderOf q
  · obtain ⟨A, B, hAB⟩ := clock hn hq
    refine ⟨A, B, hAB, fun W hW => ?_⟩
    exact irr (rel_lin hAB.2.2) (inj_of_unitary hAB.1) (inj_of_unitary hAB.2.1) (by rwa [Module.finrank_fin_fun]) W
      (fun v hv => by simpa using (hW v hv).1) (fun v hv => by simpa using (hW v hv).2)
  · intro n hn q hq α β A B A' B' h h' h1 h2 h3 h4
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨P, hP1, hP2⟩ := conj (rel_lin h.2.2) (rel_lin h'.2.2) (inj_of_unitary h.1) (inj_of_unitary h.2.1)
      (inj_of_unitary h'.1) (inj_of_unitary h'.2.1) (Module.finrank_fin_fun ℂ).symm hq (pow_lin A n h1) (pow_lin A' n h2)
      (pow_lin B n h3) (pow_lin B' n h4)
    let M := LinearMap.toMatrix' P.toLinearMap
    let M' := LinearMap.toMatrix' P.symm.toLinearMap
    have e1 : M * M' = 1 := by rw [← LinearMap.toMatrix'_comp]; simp
    have e2 : M' * M = 1 := by rw [← LinearMap.toMatrix'_comp]; simp
    refine ⟨⟨M, M', e1, e2⟩, ?_, ?_⟩
    · apply toLin'.injective
      change toLin' (M * A) = toLin' (A' * M)
      rw [toLin'_mul, toLin'_mul, toLin'_toMatrix']
      exact (LinearMap.ext hP1 : P.toLinearMap ∘ₗ toLin' A = toLin' A' ∘ₗ P.toLinearMap)
    · apply toLin'.injective
      change toLin' (M * B) = toLin' (B' * M)
      rw [toLin'_mul, toLin'_mul, toLin'_toMatrix']
      exact (LinearMap.ext hP2 : P.toLinearMap ∘ₗ toLin' B = toLin' B' ∘ₗ P.toLinearMap)

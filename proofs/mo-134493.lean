import OMAStatements.S_mo_134493
import Mathlib

namespace OMA_H_S
open Matrix OMA.S_mo_134493

variable {n : ℕ}

theorem uu (U : unitaryGroup (Fin n) ℂ) : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * U = 1 := by
  have := U.2.1
  simpa [star_eq_conjTranspose] using this

theorem uu' (U : unitaryGroup (Fin n) ℂ) : (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
  have := U.2.2
  simpa [star_eq_conjTranspose] using this

theorem conj_comm (U : unitaryGroup (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
    (h : (U : Matrix (Fin n) (Fin n) ℂ) * M = M * U) :
    (U : Matrix (Fin n) (Fin n) ℂ) * M * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = M := by
  rw [h, Matrix.mul_assoc, uu', Matrix.mul_one]

theorem schur {L : Type*} [Group L] (V : L →* unitaryGroup (Fin n) ℂ) (hn : 1 ≤ n)
    (hV : IsIrreducibleRep V) (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ l, (V l : Matrix (Fin n) (Fin n) ℂ) * M = M * V l) :
    ∃ c : ℂ, M = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  refine ⟨c, ?_⟩
  have h := hV (Module.End.eigenspace (Matrix.toLin' M) c) (by
    intro l v hv
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← hM, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul])
  rcases h with h | h
  · exact absurd h hc
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have hv : v ∈ Module.End.eigenspace (Matrix.toLin' M) c := by rw [h]; trivial
    rw [Module.End.mem_eigenspace_iff] at hv
    rw [hv, Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem abel {L : Type} [Group L] {n : ℕ} (V : L →* unitaryGroup (Fin n) ℂ)
    (hn : 1 ≤ n) (hab : ∀ l₁ l₂ : L, l₁ * l₂ = l₂ * l₁) (hV : IsIrreducibleRep V) : n = 1 := by
  have sc : ∀ l, ∃ c : ℂ, (V l : Matrix (Fin n) (Fin n) ℂ) = c • 1 := by
    intro l
    apply schur V hn hV
    intro l'
    have := congrArg (fun x => ((V x : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) (hab l' l)
    simpa using this
  let i : Fin n := ⟨0, hn⟩
  let e : Fin n → ℂ := Pi.single i 1
  have h := hV (Submodule.span ℂ {e}) (by
    intro l v hv
    obtain ⟨c, hc⟩ := sc l
    rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact Submodule.smul_mem _ _ hv)
  have he : e ≠ 0 := by
    intro h0
    have := congrFun h0 i
    simp [e] at this
  rcases h with h | h
  · exact absurd (Submodule.span_singleton_eq_bot.mp h) he
  · have h1 := finrank_span_singleton (K := ℂ) he
    rw [h, finrank_top, Module.finrank_fin_fun] at h1
    exact h1

theorem tr_eq (M : Matrix (Fin n) (Fin n) ℂ) :
    (Mᴴ * M).trace = ((∑ i, ∑ k, Complex.normSq (M k i) : ℝ) : ℂ) := by
  push_cast
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

theorem tr_conj (U : unitaryGroup (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (((U : Matrix (Fin n) (Fin n) ℂ) * M * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ)ᴴ *
      ((U : Matrix (Fin n) (Fin n) ℂ) * M * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ)).trace = (Mᴴ * M).trace := by
  have e : (((U : Matrix (Fin n) (Fin n) ℂ) * M * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ)ᴴ *
      ((U : Matrix (Fin n) (Fin n) ℂ) * M * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ))
      = (U : Matrix (Fin n) (Fin n) ℂ) * (Mᴴ * M) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix (Fin n) (Fin n) ℂ)ᴴ (U : Matrix (Fin n) (Fin n) ℂ), uu, Matrix.one_mul]
  rw [e, Matrix.trace_mul_cycle, uu, Matrix.one_mul]

theorem perm_part {G L : Type} [Group G] [Group L] [DecidableEq G]
    (S_pos : Finset G) (act : L →* MulAut G)
    (hpres : ∀ (l : L) (h : G), h ∈ S_pos → act l h ∈ S_pos) :
    ∃ (V : L →* unitaryGroup (Fin S_pos.card) ℂ)
        (A : G → Matrix (Fin S_pos.card) (Fin S_pos.card) ℂ),
        IsUnitaryQCA (fullNeighborhood S_pos) A ∧
        IsCovariant act V A ∧
        (∀ h, h ∉ S_pos → A h = 0) ∧
        (∀ h ∈ S_pos, A h ≠ 0) := by
  classical
  let e := S_pos.equivFin
  have iff : ∀ l h, act l h ∈ S_pos ↔ h ∈ S_pos := by
    intro l h
    refine ⟨fun hh => ?_, hpres l h⟩
    have := hpres l⁻¹ _ hh
    rwa [map_inv, MulAut.inv_apply_self] at this
  let τ : L → Equiv.Perm S_pos := fun l => (act l).toEquiv.subtypeEquiv (fun a => (iff l a).symm)
  let σ : L → Equiv.Perm (Fin S_pos.card) := fun l => e.symm.trans ((τ l).trans e)
  have σmul : ∀ a b j, σ (a * b) j = σ a (σ b j) := by
    intro a b j
    simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply]
    congr 1
    apply Subtype.ext
    change act (a*b) _ = act a (act b _)
    rw [map_mul]; rfl
  have σone : ∀ j, σ 1 j = j := by
    intro j
    have : τ 1 (e.symm j) = e.symm j := by
      apply Subtype.ext
      change act 1 _ = _
      rw [map_one]; rfl
    simp only [σ, Equiv.trans_apply, this, Equiv.apply_symm_apply]
  let P : L → Matrix (Fin S_pos.card) (Fin S_pos.card) ℂ :=
    fun l => Matrix.of (fun i j => if i = σ l j then 1 else 0)
  have Pmul : ∀ a b, P (a*b) = P a * P b := by
    intro a b
    ext i j
    simp [P, Matrix.mul_apply, σmul]
  have Pone : P 1 = 1 := by
    ext i j
    simp [P, σone, Matrix.one_apply]
  have PhP : ∀ l, (P l)ᴴ * P l = 1 := by
    intro l
    ext i j
    simp [P, Matrix.mul_apply, Matrix.one_apply, apply_ite, (σ l).injective.eq_iff, eq_comm]
  have Pmem : ∀ l, P l ∈ unitaryGroup (Fin S_pos.card) ℂ := by
    intro l
    rw [Matrix.mem_unitaryGroup_iff']
    exact PhP l
  let V : L →* unitaryGroup (Fin S_pos.card) ℂ :=
    { toFun := fun l => ⟨P l, Pmem l⟩
      map_one' := Subtype.ext Pone
      map_mul' := fun a b => Subtype.ext (Pmul a b) }
  let E : Fin S_pos.card → Matrix (Fin S_pos.card) (Fin S_pos.card) ℂ :=
    fun k => Matrix.diagonal (Pi.single k 1)
  let A : G → Matrix (Fin S_pos.card) (Fin S_pos.card) ℂ :=
    fun h => if hh : h ∈ S_pos then E (e ⟨h, hh⟩) else 0
  have EH : ∀ k, (E k)ᴴ = E k := by
    intro k
    simp only [E, diagonal_conjTranspose]
    congr 1
    ext i
    by_cases h : i = k <;> simp [Pi.single_apply, h]
  have AH : ∀ h, (A h)ᴴ = A h := by
    intro h
    simp only [A]
    split
    · exact EH _
    · exact conjTranspose_zero
  have Amul : ∀ g h, g ≠ h → A g * A h = 0 := by
    intro g h hne
    simp only [A]
    split
    · split
      · rename_i hg hh
        simp only [E, diagonal_mul_diagonal]
        rw [← diagonal_zero]
        congr 1
        ext i
        have : e ⟨g, hg⟩ ≠ e ⟨h, hh⟩ := fun c => hne (congrArg Subtype.val (e.injective c))
        by_cases h1 : i = e ⟨g, hg⟩
        · subst h1; simp [this]
        · simp [h1]
      · exact Matrix.mul_zero _
    · exact Matrix.zero_mul _
  have sub : S_pos ⊆ fullNeighborhood S_pos := by
    intro x hx
    simp [fullNeighborhood, hx]
  have tot : ∑ h ∈ fullNeighborhood S_pos, A h * A h = 1 := by
    rw [← Finset.sum_subset sub (fun x _ hx => by simp [A, hx])]
    rw [← Finset.sum_attach]
    have : ∀ x : S_pos, A x.1 * A x.1 = E (e x) := by
      intro x
      simp only [A, dif_pos x.2, E, diagonal_mul_diagonal, Subtype.coe_eta]
      congr 1
      ext i
      by_cases h : i = e x <;> simp [Pi.single_apply, h]
    rw [Finset.sum_congr rfl (fun x _ => this x), ← Finset.univ_eq_attach, e.sum_comp E]
    ext i j
    rw [Matrix.sum_apply]
    by_cases h : i = j
    · subst h
      simp [E, Pi.single_apply]
    · simp [E, h]
  refine ⟨V, A, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa only [AH] using tot
  · simpa only [AH] using tot
  · intro x hx
    refine Finset.sum_eq_zero (fun g _ => Finset.sum_eq_zero (fun h _ => ?_))
    split
    · rename_i hgh
      rw [AH]
      apply Amul
      rintro rfl
      exact hx (by rw [← hgh, inv_mul_cancel])
    · rfl
  · intro x hx
    refine Finset.sum_eq_zero (fun g _ => Finset.sum_eq_zero (fun h _ => ?_))
    split
    · rename_i hgh
      rw [AH]
      apply Amul
      rintro rfl
      exact hx (by rw [← hgh, mul_inv_cancel])
    · rfl
  · intro l h
    change A (act l h) = P l * A h * (P l)ᴴ
    by_cases hh : h ∈ S_pos
    · have hh' := hpres l h hh
      have key : e ⟨act l h, hh'⟩ = σ l (e ⟨h, hh⟩) := by
        simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply]
        rfl
      have comm : P l * E (e ⟨h, hh⟩) = E (σ l (e ⟨h, hh⟩)) * P l := by
        ext i j
        simp only [E, mul_diagonal, diagonal_mul, P, Matrix.of_apply]
        by_cases h1 : i = σ l j
        · subst h1
          simp [Pi.single_apply, (σ l).injective.eq_iff]
        · simp [h1]
      have hP : P l * (P l)ᴴ = 1 := uu' (V l)
      simp only [A, dif_pos hh, dif_pos hh', key]
      rw [comm, Matrix.mul_assoc, hP, Matrix.mul_one]
    · have hh' : act l h ∉ S_pos := fun c => hh ((iff l h).1 c)
      simp [A, hh, hh']
  · intro h hh
    simp [A, hh]
  · intro h hh c
    have := congrFun (congrFun c (e ⟨h, hh⟩)) (e ⟨h, hh⟩)
    simp [A, hh, E] at this

end OMA_H_S

open Matrix OMA.S_mo_134493 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_134493.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L _ n V hn hab hV
    exact abel V hn hab hV
  · intro G L _ _ _ n S_pos act V A hn hV hcov hU
    have comm : ∀ l, (V l : Matrix (Fin n) (Fin n) ℂ) * A 1 = A 1 * V l := by
      intro l
      have h := hcov l 1
      rw [map_one] at h
      conv_rhs => rw [h]
      rw [Matrix.mul_assoc _ _ (V l : Matrix (Fin n) (Fin n) ℂ), uu, Matrix.mul_one]
    obtain ⟨c, hc⟩ := schur V hn hV (A 1) comm
    refine ⟨c, hc, ?_⟩
    let i : Fin n := ⟨0, hn⟩
    have h := congrFun (congrFun hU.1 i) i
    rw [Matrix.sum_apply, Matrix.one_apply_eq] at h
    have e : ∀ g, ((A g)ᴴ * A g) i i = ((∑ k, Complex.normSq (A g k i) : ℝ) : ℂ) := by
      intro g
      push_cast
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Complex.normSq_eq_conj_mul_self]
      rfl
    simp only [e] at h
    have h' : ∑ g ∈ fullNeighborhood S_pos, ∑ k, Complex.normSq (A g k i) = 1 := by
      exact_mod_cast h
    have h1 : Complex.normSq (A 1 i i) ≤ 1 := by
      rw [← h']
      refine le_trans ?_ (Finset.single_le_sum (f := fun g => ∑ k, Complex.normSq (A g k i))
        (fun g _ => Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg _))
        (show (1:G) ∈ fullNeighborhood S_pos by simp [fullNeighborhood]))
      exact Finset.single_le_sum (f := fun k => Complex.normSq (A 1 k i))
        (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    rw [hc] at h1
    simp [Complex.normSq_eq_norm_sq] at h1
    nlinarith [norm_nonneg c]
  · intro G L _ _ _ n S_pos act V A h₀ hS h0 hcov hU
    obtain ⟨h1, hdis, hpres, htr⟩ := hS
    have t1 : ∀ h ∈ S_pos, ((A h)ᴴ * A h).trace = ((A h₀)ᴴ * A h₀).trace := by
      intro h hh
      obtain ⟨l, hl⟩ := htr h₀ h0 h hh
      rw [← hl, hcov, tr_conj]
    have t2 : ∀ h ∈ S_pos.image (·⁻¹), ((A h)ᴴ * A h).trace = ((A h₀⁻¹)ᴴ * A h₀⁻¹).trace := by
      intro h hh
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hh
      obtain ⟨l, hl⟩ := htr h₀ h0 g hg
      change ((A g⁻¹)ᴴ * A g⁻¹).trace = _
      rw [← hl, ← map_inv, hcov, tr_conj]
    have tot : (S_pos.card : ℂ) * (((A h₀)ᴴ * A h₀).trace + ((A h₀⁻¹)ᴴ * A h₀⁻¹).trace) +
        ((A 1)ᴴ * A 1).trace = (n : ℂ) := by
      have h := congrArg Matrix.trace hU.1
      rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at h
      have d1 : Disjoint (S_pos ∪ S_pos.image (·⁻¹)) {1} := by
        rw [Finset.disjoint_singleton_right]
        simp [h1]
      unfold fullNeighborhood at h
      rw [Finset.sum_union d1, Finset.sum_union hdis, Finset.sum_singleton,
        Finset.sum_congr rfl t1, Finset.sum_congr rfl t2, Finset.sum_const, Finset.sum_const,
        Finset.card_image_of_injective _ inv_injective] at h
      rw [← h]
      simp [nsmul_eq_mul, mul_add]
    refine ⟨t1, t2, tot, ?_⟩
    intro c hc hnorm h hh
    have e1 : ((A 1)ᴴ * A 1).trace = (n : ℂ) := by
      have : (starRingEnd ℂ) c * c = 1 := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm]
        simp
      rw [hc, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, smul_smul,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
      change ((starRingEnd ℂ) c * c) • (n:ℂ) = n
      rw [this, one_smul]
    rw [e1] at tot
    have z : (S_pos.card : ℂ) * (((A h₀)ᴴ * A h₀).trace + ((A h₀⁻¹)ᴴ * A h₀⁻¹).trace) = 0 := by
      linear_combination tot
    have card : (S_pos.card : ℂ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr ⟨h₀, h0⟩).ne'
    have z2 := (mul_eq_zero.mp z).resolve_left card
    have nn : ∀ M : Matrix (Fin n) (Fin n) ℂ, 0 ≤ ∑ i, ∑ k, Complex.normSq (M k i) :=
      fun M => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg _))
    have zero : ∀ M : Matrix (Fin n) (Fin n) ℂ, (∑ i, ∑ k, Complex.normSq (M k i)) = 0 → M = 0 := by
      intro M hM
      ext k i
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
        (fun k _ => Complex.normSq_nonneg _))] at hM
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)).mp
        (hM i (Finset.mem_univ _)) k (Finset.mem_univ _)
      simpa using this
    rw [tr_eq, tr_eq] at z2
    have z3 : (∑ i, ∑ k, Complex.normSq (A h₀ k i)) + (∑ i, ∑ k, Complex.normSq (A h₀⁻¹ k i)) = 0 := by
      exact_mod_cast z2
    have a := nn (A h₀)
    have b := nn (A h₀⁻¹)
    apply zero
    rcases Finset.mem_union.mp hh with hh | hh
    · have := t1 h hh
      rw [tr_eq, tr_eq] at this
      have := Complex.ofReal_injective this
      linarith
    · have := t2 h hh
      rw [tr_eq, tr_eq] at this
      have := Complex.ofReal_injective this
      linarith
  · intro G L _ _ _ n S_pos act V h₀ M₁ Mp Mn hS h0 hM1 hstab
    obtain ⟨h1, hdis, hpres, htr⟩ := hS
    have iff : ∀ l h, act l h ∈ S_pos ↔ h ∈ S_pos := by
      intro l h
      refine ⟨fun hh => ?_, hpres l h⟩
      have := hpres l⁻¹ _ hh
      rwa [map_inv, MulAut.inv_apply_self] at this
    have inv0 : h₀⁻¹ ∉ S_pos := fun c =>
      Finset.disjoint_left.mp hdis c (Finset.mem_image_of_mem _ h0)
    let c : (Matrix (Fin n) (Fin n) ℂ) → L → Matrix (Fin n) (Fin n) ℂ :=
      fun M l => (V l : Matrix (Fin n) (Fin n) ℂ) * M * (V l : Matrix (Fin n) (Fin n) ℂ)ᴴ
    have cmul : ∀ M a b, c M (a*b) = c (c M b) a := by
      intro M a b
      simp only [c, map_mul, Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
    have wd : ∀ M : Matrix (Fin n) (Fin n) ℂ,
        (∀ l, act l h₀ = h₀ → (V l : Matrix (Fin n) (Fin n) ℂ) * M = M * V l) →
        ∀ a b, act a h₀ = act b h₀ → c M a = c M b := by
      intro M hM a b hab
      have s : act (b⁻¹ * a) h₀ = h₀ := by
        rw [map_mul, MulAut.mul_apply, hab, map_inv, MulAut.inv_apply_self]
      have : a = b * (b⁻¹ * a) := by group
      rw [this, cmul]
      congr 1
      exact conj_comm _ _ (hM _ s)
    let pick : G → L := fun h => if hh : h ∈ S_pos then (htr h₀ h0 h hh).choose else 1
    have pk : ∀ h ∈ S_pos, act (pick h) h₀ = h := by
      intro h hh
      simp only [pick, dif_pos hh]
      exact (htr h₀ h0 h hh).choose_spec
    let A : G → Matrix (Fin n) (Fin n) ℂ := fun h =>
      if h = 1 then M₁ else if h ∈ S_pos then c Mp (pick h)
      else if h⁻¹ ∈ S_pos then c Mn (pick h⁻¹) else 0
    have hp := wd Mp (fun l hl => (hstab l hl).1)
    have hn := wd Mn (fun l hl => (hstab l hl).2)
    have cov : IsCovariant act V A := by
      intro l h
      change A (act l h) = c (A h) l
      by_cases e1 : h = 1
      · subst e1
        rw [map_one]
        simp only [A, if_true]
        exact (conj_comm _ _ (hM1 l)).symm
      have e1' : act l h ≠ 1 := fun x => e1 ((act l).injective (by rw [x, map_one]))
      by_cases e2 : h ∈ S_pos
      · have e2' := hpres l h e2
        simp only [A, if_neg e1, if_neg e1', if_pos e2, if_pos e2']
        rw [← cmul]
        apply hp
        rw [pk _ e2', map_mul, MulAut.mul_apply, pk _ e2]
      have e2' : act l h ∉ S_pos := fun x => e2 ((iff l h).1 x)
      by_cases e3 : h⁻¹ ∈ S_pos
      · have e3' : (act l h)⁻¹ ∈ S_pos := by
          rw [← map_inv]; exact hpres l _ e3
        simp only [A, if_neg e1, if_neg e1', if_neg e2, if_neg e2', if_pos e3, if_pos e3']
        rw [← cmul]
        apply hn
        rw [pk _ e3', map_mul, MulAut.mul_apply, pk _ e3, map_inv]
      have e3' : (act l h)⁻¹ ∉ S_pos := by
        rw [← map_inv]; exact fun x => e3 ((iff l _).1 x)
      simp only [A, if_neg e1, if_neg e1', if_neg e2, if_neg e2', if_neg e3, if_neg e3']
      simp [c]
    have ne0 : h₀ ≠ 1 := fun x => h1 (x ▸ h0)
    have ne0' : h₀⁻¹ ≠ 1 := fun x => ne0 (inv_eq_one.mp x)
    have c1 : ∀ M, c M 1 = M := by
      intro M
      simp [c]
    have v0 : A h₀ = Mp := by
      simp only [A, if_neg ne0, if_pos h0]
      rw [hp (pick h₀) 1 (by rw [pk _ h0, map_one]; rfl), c1]
    have v1 : A h₀⁻¹ = Mn := by
      simp only [A, if_neg ne0', if_neg inv0, inv_inv, if_pos h0]
      rw [hn (pick h₀) 1 (by rw [pk _ h0, map_one]; rfl), c1]
    have supp : ∀ h, h ∉ fullNeighborhood S_pos → A h = 0 := by
      intro h hh
      simp only [fullNeighborhood, Finset.mem_union, Finset.mem_singleton, not_or] at hh
      have e3 : h⁻¹ ∉ S_pos := fun x => hh.1.2 (Finset.mem_image.mpr ⟨_, x, inv_inv h⟩)
      simp only [A, if_neg hh.2, if_neg hh.1.1, if_neg e3]
    have a1 : A 1 = M₁ := by simp [A]
    refine ⟨A, ⟨cov, supp, a1, v0, v1⟩, ?_⟩
    rintro B ⟨bcov, bsupp, b1, b0, bm⟩
    funext h
    by_cases e1 : h = 1
    · rw [e1, b1, a1]
    by_cases e2 : h ∈ S_pos
    · conv_lhs => rw [← pk h e2]
      conv_rhs => rw [← pk h e2]
      rw [bcov, cov, b0, v0]
    by_cases e3 : h⁻¹ ∈ S_pos
    · have : act (pick h⁻¹) h₀⁻¹ = h := by rw [map_inv, pk _ e3, inv_inv]
      rw [← this, bcov, cov, bm, v1]
    have : h ∉ fullNeighborhood S_pos := by
      simp only [fullNeighborhood, Finset.mem_union, Finset.mem_singleton, not_or]
      refine ⟨⟨e2, fun x => ?_⟩, e1⟩
      obtain ⟨g, hg, hgh⟩ := Finset.mem_image.mp x
      exact e3 (by rw [← hgh, inv_inv]; exact hg)
    rw [bsupp h this, supp h this]
  · intro G L _ _ _ S_pos act _ _ _ hpres
    exact perm_part S_pos act hpres

import OMAStatements.S_arxiv_2312_16766_c2
import Mathlib

namespace Gr
open OMA.S_arxiv_2312_16766_c2

variable {k L V : Type} [Field k] [LieRing L] [LieAlgebra k L] [AddCommGroup V] [Module k V]
    [LieRingModule L V] [LieModule k L V]

/-- A subspace stable under all homogeneous elements is a Lie submodule. -/
def mkSub (A : ℕ → Submodule k L) (hA : ⨆ n, A n = ⊤) (S : Submodule k V)
    (h : ∀ n, ∀ x ∈ A n, ∀ v ∈ S, ⁅x, v⁆ ∈ S) : LieSubmodule k L V :=
  { S with
    lie_mem := by
      intro x v hv
      have hx : x ∈ ⨆ n, A n := by rw [hA]; trivial
      change ⁅x, v⁆ ∈ S
      induction hx using Submodule.iSup_induction' with
      | mem n x hx => exact h n x hx v hv
      | zero => rw [zero_lie]; exact S.zero_mem
      | add x y _ _ h1 h2 => rw [add_lie]; exact S.add_mem h1 h2 }

lemma mkSub_coe (A : ℕ → Submodule k L) (hA : ⨆ n, A n = ⊤) (S : Submodule k V)
    (h : ∀ n, ∀ x ∈ A n, ∀ v ∈ S, ⁅x, v⁆ ∈ S) : (mkSub A hA S h : Submodule k V) = S := rfl

theorem simple_iff [FiniteDimensional k V] (A : ℕ → Submodule k L) (W : ℤ → Submodule k V)
    (hA : ⨆ n, A n = ⊤) (hbr : ∀ m n, ∀ x ∈ A m, ∀ y ∈ A n, ⁅x, y⁆ ∈ A (m + n))
    (hW : DirectSum.IsInternal W) (hact : ∀ (n : ℕ) (i : ℤ), ∀ x ∈ A n, ∀ v ∈ W i, ⁅x, v⁆ ∈ W (n + i)) :
    GradedSimple (L := L) W ↔
      ∃ d : ℤ, W d = ⊤ ∧ (∀ n, 0 < n → ∀ x ∈ A n, ∀ v : V, ⁅x, v⁆ = 0) ∧ Nontrivial V ∧
        ∀ S : Submodule k V, (∀ x ∈ A 0, ∀ v ∈ S, ⁅x, v⁆ ∈ S) → S = ⊥ ∨ S = ⊤ := by
  have hsup := hW.submodule_iSup_eq_top
  have hind := hW.submodule_iSupIndep
  constructor
  · rintro ⟨hnt, hsimple⟩
    -- the lowest degree that occurs
    have hfin : {i | W i ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep hind
    have hne : hfin.toFinset.Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty] at hcon
      have h0 : ∀ i, W i = ⊥ := by
        intro i
        by_contra hi
        have : i ∈ hfin.toFinset := by rw [Set.Finite.mem_toFinset]; exact hi
        rw [hcon] at this
        simp at this
      have : (⊤ : Submodule k V) = ⊥ := by rw [← hsup]; simp [h0]
      exact top_ne_bot this
    obtain ⟨d, hd, hmin⟩ : ∃ d, W d ≠ ⊥ ∧ ∀ i, W i ≠ ⊥ → d ≤ i := by
      refine ⟨hfin.toFinset.min' hne, ?_, ?_⟩
      · have := hfin.toFinset.min'_mem hne
        rwa [Set.Finite.mem_toFinset] at this
      · intro i hi
        exact Finset.min'_le _ _ (by rw [Set.Finite.mem_toFinset]; exact hi)
    -- the image of the positive part
    let G : Set V := {w | ∃ n : ℕ, 0 < n ∧ ∃ x ∈ A n, ∃ i, ∃ v ∈ W i, ⁅x, v⁆ = w}
    let P : Submodule k V := Submodule.span k G
    have hP : ∀ n, 0 < n → ∀ x ∈ A n, ∀ v : V, ⁅x, v⁆ ∈ P := by
      intro n hn x hx v
      have hv : v ∈ ⨆ i, W i := by rw [hsup]; trivial
      induction hv using Submodule.iSup_induction' with
      | mem i v hv => exact Submodule.subset_span ⟨n, hn, x, hx, i, v, hv, rfl⟩
      | zero => rw [lie_zero]; exact P.zero_mem
      | add v w _ _ h1 h2 => rw [lie_add]; exact P.add_mem h1 h2
    have hPst : ∀ m, ∀ y ∈ A m, ∀ v ∈ P, ⁅y, v⁆ ∈ P := by
      intro m y hy v hv
      induction hv using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨n, hn, x, hx, i, v, hv, rfl⟩ := hw
        rw [leibniz_lie]
        exact P.add_mem (hP (m + n) (by omega) _ (hbr m n y hy x hx) v) (hP n hn x hx _)
      | zero => rw [lie_zero]; exact P.zero_mem
      | add v w _ _ h1 h2 => rw [lie_add]; exact P.add_mem h1 h2
      | smul c v _ h1 => rw [lie_smul]; exact P.smul_mem c h1
    have hPhom : P ≤ ⨆ i, P ⊓ W i := by
      refine Submodule.span_le.2 ?_
      rintro w ⟨n, hn, x, hx, i, v, hv, rfl⟩
      exact Submodule.mem_iSup_of_mem (n + i)
        ⟨hP n hn x hx v, hact n i x hx v hv⟩
    have hPlow : P ≤ ⨆ i, ⨆ (_ : i ≠ d), W i := by
      refine Submodule.span_le.2 ?_
      rintro w ⟨n, hn, x, hx, i, v, hv, rfl⟩
      by_cases hi : W i = ⊥
      · rw [hi, Submodule.mem_bot] at hv
        rw [hv, lie_zero]; exact Submodule.zero_mem _
      · have h1 := hmin i hi
        have h2 : (n : ℤ) + i ≠ d := by omega
        exact Submodule.mem_iSup_of_mem (n + i) (Submodule.mem_iSup_of_mem h2 (hact n i x hx v hv))
    have hP0 : P = ⊥ := by
      rcases hsimple (mkSub A hA P hPst) hPhom with h | h
      · have := congrArg (fun N : LieSubmodule k L V => (N : Submodule k V)) h
        simpa [mkSub_coe] using this
      · exfalso
        have h1 := congrArg (fun N : LieSubmodule k L V => (N : Submodule k V)) h
        simp only [mkSub_coe, LieSubmodule.top_toSubmodule] at h1
        apply hd
        have h2 := hind d
        rw [h1] at hPlow
        rw [top_le_iff.1 hPlow] at h2
        exact disjoint_top.1 h2
    have hkill : ∀ n, 0 < n → ∀ x ∈ A n, ∀ v : V, ⁅x, v⁆ = 0 := by
      intro n hn x hx v
      have := hP n hn x hx v
      rwa [hP0, Submodule.mem_bot] at this
    have hstab : ∀ S : Submodule k V, (∀ x ∈ A 0, ∀ v ∈ S, ⁅x, v⁆ ∈ S) →
        ∀ n, ∀ x ∈ A n, ∀ v ∈ S, ⁅x, v⁆ ∈ S := by
      intro S hS n x hx v hv
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact hS x hx v hv
      · rw [hkill n hn x hx v]; exact S.zero_mem
    have hdtop : W d = ⊤ := by
      have hs := hstab (W d) (fun x hx v hv => by simpa using hact 0 d x hx v hv)
      rcases hsimple (mkSub A hA (W d) hs) (by
        rw [mkSub_coe]; exact le_iSup_of_le d (le_inf le_rfl le_rfl)) with h | h
      · exfalso
        apply hd
        have := congrArg (fun N : LieSubmodule k L V => (N : Submodule k V)) h
        simpa [mkSub_coe] using this
      · have := congrArg (fun N : LieSubmodule k L V => (N : Submodule k V)) h
        simpa [mkSub_coe] using this
    refine ⟨d, hdtop, hkill, hnt, fun S hS => ?_⟩
    rcases hsimple (mkSub A hA S (hstab S hS)) (by
        rw [mkSub_coe]; exact le_iSup_of_le d (le_inf le_rfl (by rw [hdtop]; exact le_top))) with h | h
    · left
      have := congrArg (fun N : LieSubmodule k L V => (N : Submodule k V)) h
      simpa [mkSub_coe] using this
    · right
      have := congrArg (fun N : LieSubmodule k L V => (N : Submodule k V)) h
      simpa [mkSub_coe] using this
  · rintro ⟨d, -, -, hnt, hS⟩
    refine ⟨hnt, fun N _ => ?_⟩
    rcases hS (N : Submodule k V) (fun x _ v hv => N.lie_mem hv) with h | h
    · left; exact (LieSubmodule.toSubmodule_eq_bot N).1 h
    · right; exact (LieSubmodule.toSubmodule_eq_top N).1 h

section cur
open TensorProduct Polynomial
variable {k : Type} [Field k]


noncomputable def A (k : Type) [Field k] (n : ℕ) : Submodule k (Cur k) :=
  LinearMap.range (TensorProduct.mk k k[X] (LieAlgebra.SpecialLinear.sl (Fin 2) k) (X ^ n))

lemma mem_A (n : ℕ) (a : Cur k) : a ∈ A k n ↔ ∃ x, mon n x = a := Iff.rfl

lemma A_top : ⨆ n, A k n = ⊤ := by
  rw [eq_top_iff]
  rintro a -
  induction a using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | tmul p x =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ hp hq
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, ← TensorProduct.smul_tmul']
      exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem n ⟨x, rfl⟩)

lemma A_bracket (m n : ℕ) : ∀ a ∈ A k m, ∀ b ∈ A k n, ⁅a, b⁆ ∈ A k (m + n) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  refine ⟨⁅x, y⁆, ?_⟩
  simp only [TensorProduct.mk_apply, LieAlgebra.ExtendScalars.bracket_tmul, pow_add]

/-- A property of elements of `k[t] ⊗ sl₂` that is additive can be checked on the elements `tⁿ ⊗ x`. -/
lemma cur_ind {P : Cur k → Prop} (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hm : ∀ n x, P (mon n x)) (a : Cur k) : P a := by
  have ha : a ∈ ⨆ n, A k n := by rw [A_top]; trivial
  induction ha using Submodule.iSup_induction' with
  | mem n x hx => obtain ⟨y, rfl⟩ := hx; exact hm n y
  | zero => exact h0
  | add x y _ _ h1 h2 => exact hadd x y h1 h2

theorem cfin_simple (M : CFin k) : M.IsSimple ↔ ∃ d : ℤ, M.deg d = ⊤ ∧
    (∀ n, 0 < n → ∀ x, M.rep (mon n x) = 0) ∧ OMA.S_arxiv_2312_16766_c2.Irreducible fun x => M.rep (mon 0 x) := by
  let i1 : LieRingModule (Cur k) M.V := LieRingModule.compLieHom M.V M.rep
  let i2 : LieModule k (Cur k) M.V := LieModule.compLieHom M.V M.rep
  have hb : ∀ (a : Cur k) (v : M.V), ⁅a, v⁆ = M.rep a v := fun a v => rfl
  have h := simple_iff (L := Cur k) (A k) M.deg A_top A_bracket M.internal (by
    rintro n i _ ⟨x, rfl⟩ v hv
    exact M.shifts n i x v hv)
  have h1 : M.IsSimple ↔ GradedSimple (L := Cur k) M.deg := by
    constructor
    · rintro ⟨hn, hs⟩
      refine ⟨hn, fun N hN => ?_⟩
      rcases hs (N : Submodule k M.V) (fun a v hv => N.lie_mem hv) hN with h | h
      · left; exact (LieSubmodule.toSubmodule_eq_bot N).1 h
      · right; exact (LieSubmodule.toSubmodule_eq_top N).1 h
    · rintro ⟨hn, hs⟩
      refine ⟨hn, fun N hst hN => ?_⟩
      rcases hs (mkSub (A k) A_top N fun _ a _ v hv => hst a v hv) hN with h | h
      · left
        have := congrArg (fun N : LieSubmodule k (Cur k) M.V => (N : Submodule k M.V)) h
        simpa [mkSub_coe] using this
      · right
        have := congrArg (fun N : LieSubmodule k (Cur k) M.V => (N : Submodule k M.V)) h
        simpa [mkSub_coe] using this
  rw [h1, h]
  refine exists_congr fun d => and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · intro h n hn x
      ext v
      exact h n hn _ ⟨x, rfl⟩ v
    · rintro h n hn _ ⟨x, rfl⟩ v
      change M.rep (mon n x) v = 0
      rw [h n hn x]; rfl
  · refine and_congr Iff.rfl (forall_congr' fun S => ?_)
    constructor
    · intro h hS
      exact h (by rintro _ ⟨x, rfl⟩ v hv; exact hS x v hv)
    · intro h hS
      exact h fun x v hv => hS _ ⟨x, rfl⟩ v hv

noncomputable def evLin {S : Type} [AddCommGroup S] [Module k S] (ρ : LieAlgebra.SpecialLinear.sl (Fin 2) k →ₗ⁅k⁆ Module.End k S) :
    Cur k →ₗ[k] Module.End k S :=
  TensorProduct.lift ((LinearMap.lsmul k (LieAlgebra.SpecialLinear.sl (Fin 2) k →ₗ[k] Module.End k S)).flip (ρ : LieAlgebra.SpecialLinear.sl (Fin 2) k →ₗ[k] Module.End k S) ∘ₗ
      (Polynomial.leval (0 : k)))

lemma evLin_tmul {S : Type} [AddCommGroup S] [Module k S] (ρ : LieAlgebra.SpecialLinear.sl (Fin 2) k →ₗ⁅k⁆ Module.End k S) (p : k[X]) (x : LieAlgebra.SpecialLinear.sl (Fin 2) k) :
    evLin ρ (p ⊗ₜ[k] x) = p.eval 0 • ρ x := by
  simp [evLin, TensorProduct.lift.tmul, Polynomial.leval]

lemma evLin_lie {S : Type} [AddCommGroup S] [Module k S] (ρ : LieAlgebra.SpecialLinear.sl (Fin 2) k →ₗ⁅k⁆ Module.End k S) (a b : Cur k) :
    evLin ρ ⁅a, b⁆ = ⁅evLin ρ a, evLin ρ b⁆ := by
  induction a using TensorProduct.induction_on with
  | zero => exact (congrArg (evLin ρ) (zero_lie b)).trans (by simp)
  | add x y hx hy =>
    refine (congrArg (evLin ρ) (add_lie x y b)).trans ?_
    rw [map_add, map_add, add_lie, hx, hy]
  | tmul p x =>
    induction b using TensorProduct.induction_on with
    | zero => exact (congrArg (evLin ρ) (lie_zero (p ⊗ₜ[k] x : Cur k))).trans (by simp)
    | add y z hy hz =>
      refine (congrArg (evLin ρ) (lie_add (p ⊗ₜ[k] x : Cur k) y z)).trans ?_
      rw [map_add, map_add, lie_add, hy, hz]
    | tmul q y =>
      refine (congrArg (evLin ρ) (LieAlgebra.ExtendScalars.bracket_tmul k k[X] (LieAlgebra.SpecialLinear.sl (Fin 2) k) (LieAlgebra.SpecialLinear.sl (Fin 2) k) p q x y)).trans ?_
      rw [evLin_tmul, evLin_tmul, evLin_tmul, LieHom.map_lie, smul_lie, lie_smul, smul_smul, eval_mul]

/-- The action of `k[t] ⊗ sl₂` through the value of polynomials at zero. -/
noncomputable def evRep {S : Type} [AddCommGroup S] [Module k S] (ρ : LieAlgebra.SpecialLinear.sl (Fin 2) k →ₗ⁅k⁆ Module.End k S) :
    Cur k →ₗ⁅k⁆ Module.End k S :=
  { evLin ρ with map_lie' := fun {a b} => evLin_lie ρ a b }

lemma evRep_mon {S : Type} [AddCommGroup S] [Module k S] (ρ : LieAlgebra.SpecialLinear.sl (Fin 2) k →ₗ⁅k⁆ Module.End k S) (n : ℕ) (x : LieAlgebra.SpecialLinear.sl (Fin 2) k) :
    evRep ρ (mon n x) = (0 : k) ^ n • ρ x := by
  change evLin ρ ((X ^ n : k[X]) ⊗ₜ[k] x) = _
  rw [evLin_tmul]; simp

lemma one_internal {S : Type} [AddCommGroup S] [Module k S] (d : ℤ) :
    DirectSum.IsInternal (fun i : ℤ => if i = d then (⊤ : Submodule k S) else ⊥) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · intro i
    by_cases hi : i = d
    · subst hi
      have : (⨆ j, ⨆ (_ : j ≠ i), if j = i then (⊤ : Submodule k S) else ⊥) = ⊥ := by
        simp only [iSup_eq_bot]
        intro j hj; rw [if_neg hj]
      rw [this]; exact disjoint_bot_right
    · simp only [if_neg hi]; exact disjoint_bot_left
  · rw [eq_top_iff]; exact le_iSup_of_le d (by simp)

theorem cfin_exists (S : Type) [AddCommGroup S] [Module k S] [FiniteDimensional k S]
    (ρ : LieAlgebra.SpecialLinear.sl (Fin 2) k →ₗ⁅k⁆ Module.End k S) (d : ℤ) (hρ : OMA.S_arxiv_2312_16766_c2.Irreducible ρ) :
    ∃ M : CFin k, M.IsSimple ∧ M.deg d = ⊤ ∧
      ∃ e : S ≃ₗ[k] M.V, ∀ x v, e (ρ x v) = M.rep (mon 0 x) (e v) := by
  let M : CFin k :=
    { V := S
      rep := evRep ρ
      deg := fun i => if i = d then ⊤ else ⊥
      internal := one_internal d
      shifts := by
        intro n i x v hv
        rw [evRep_mon]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · by_cases hi : i = d
          · simp [hi]
          · rw [if_neg hi, Submodule.mem_bot] at hv
            rw [hv, map_zero]; exact Submodule.zero_mem _
        · rw [zero_pow (by omega), zero_smul]; exact Submodule.zero_mem _ }
  have h0 : ∀ x, M.rep (mon 0 x) = ρ x := fun x => by
    change evRep ρ (mon 0 x) = ρ x
    rw [evRep_mon, pow_zero, one_smul]
  have hd : M.deg d = ⊤ := if_pos rfl
  refine ⟨M, (cfin_simple M).2 ⟨d, hd, ?_, ?_⟩, hd, LinearEquiv.refl k S, ?_⟩
  · intro n hn x
    change evRep ρ (mon n x) = 0
    rw [evRep_mon, zero_pow (by omega), zero_smul]
  · have : (fun x => M.rep (mon 0 x)) = ⇑ρ := funext h0
    rw [this]; exact hρ
  · intro x v
    rw [h0]; rfl

theorem cfin_iso (M M' : CFin k) (d : ℤ) (hM : M.IsSimple) (hM' : M'.IsSimple) (hd : M.deg d = ⊤) :
    M.Iso M' ↔ M'.deg d = ⊤ ∧
      ∃ e : M.V ≃ₗ[k] M'.V, ∀ x v, e (M.rep (mon 0 x) v) = M'.rep (mon 0 x) (e v) := by
  constructor
  · rintro ⟨e, he, hdeg⟩
    refine ⟨?_, e, fun x v => he _ v⟩
    rw [eq_top_iff]
    intro w _
    have := hdeg d (e.symm w) (by rw [hd]; trivial)
    rwa [e.apply_symm_apply] at this
  · rintro ⟨hd', e, he⟩
    obtain ⟨_, -, hk, -⟩ := (cfin_simple M).1 hM
    obtain ⟨_, -, hk', -⟩ := (cfin_simple M').1 hM'
    refine ⟨e, fun a => ?_, ?_⟩
    · induction a using cur_ind with
      | h0 => intro v; simp
      | hadd a b ha hb => intro v; simp only [map_add, LinearMap.add_apply, ha v, hb v]
      | hm n x =>
        intro v
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact he x v
        · rw [hk n hn x, hk' n hn x]; simp
    · intro i v hv
      by_cases hi : i = d
      · rw [hi, hd']; trivial
      · have h1 := M.internal.submodule_iSupIndep.pairwiseDisjoint hi
        rw [Function.onFun, hd, disjoint_top] at h1
        rw [h1, Submodule.mem_bot] at hv
        rw [hv, map_zero]; exact Submodule.zero_mem _

end cur

end Gr

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_16766_c2.main := by
  refine ⟨fun k _ => ⟨Gr.cfin_simple, fun S _ _ _ ρ d hρ => Gr.cfin_exists S ρ d hρ,
    fun M M' d hM hM' hd => Gr.cfin_iso M M' d hM hM' hd⟩, ?_⟩
  intro k L V _ _ _ _ _ _ _ _ A W hA hbr hW hact
  exact Gr.simple_iff A W hA hbr hW hact

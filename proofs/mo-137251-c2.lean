import OMAStatements.S_mo_137251_c2
import Mathlib

namespace FibLift137251

open unitInterval

theorem lift {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
    (f : C(X, B)) (h : ∀ b : B, ∃ e : Bundle.Trivialization F f, b ∈ e.baseSet)
    (γ : C(I, B)) (x : X) (hx : γ 0 = f x) :
    ∃ Γ : C(I, X), Γ 0 = x ∧ ∀ s, f (Γ s) = γ s := by
  choose e he using h
  obtain ⟨t, t0, tmono, ⟨N, hN⟩, tsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun b => γ ⁻¹' (e b).baseSet)
      (fun b => (e b).open_baseSet.preimage γ.continuous)
      (fun s _ => Set.mem_iUnion.2 ⟨γ s, he _⟩)
  have key : ∀ n, ∃ g : I → X, ContinuousOn g (Set.Icc 0 (t n)) ∧
      (∀ s ∈ Set.Icc 0 (t n), f (g s) = γ s) ∧ g 0 = x := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ => x, continuousOn_const, ?_, rfl⟩
      intro s hs
      rw [t0] at hs
      have : s = 0 := le_antisymm hs.2 hs.1
      subst this
      exact hx.symm
    | succ n ih =>
      obtain ⟨g, gc, gf, g0⟩ := ih
      obtain ⟨b, hb⟩ := tsub n
      have h0n : (0 : I) ≤ t n := unitInterval.nonneg'
      have hnn : t n ≤ t (n + 1) := tmono (Nat.le_succ n)
      have htn : t n ∈ Set.Icc (t n) (t (n + 1)) := ⟨le_rfl, hnn⟩
      have hgn : f (g (t n)) = γ (t n) := gf _ ⟨h0n, le_rfl⟩
      have hsrc : g (t n) ∈ (e b).source := (e b).mem_source.2 (by rw [hgn]; exact hb htn)
      set c : F := (e b (g (t n))).2 with hc
      have hgt : (e b).toOpenPartialHomeomorph.symm (γ (t n), c) = g (t n) := by
        have := (e b).symm_apply_mk_proj hsrc
        rw [hgn] at this
        exact this
      let g' : I → X := fun s =>
        if s ≤ t n then g s else (e b).toOpenPartialHomeomorph.symm (γ s, c)
      refine ⟨g', ?_, ?_, ?_⟩
      · rw [← Set.Icc_union_Icc_eq_Icc h0n hnn]
        refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
        · exact gc.congr (fun s hs => if_pos hs.2)
        · have hcont : ContinuousOn (fun s => (e b).toOpenPartialHomeomorph.symm (γ s, c))
              (Set.Icc (t n) (t (n + 1))) :=
            (e b).toOpenPartialHomeomorph.continuousOn_symm.comp
              (by fun_prop : Continuous fun s => (γ s, c)).continuousOn
              (fun s hs => (e b).mem_target.2 (hb hs))
          refine hcont.congr (fun s hs => ?_)
          by_cases hs' : s ≤ t n
          · have : s = t n := le_antisymm hs' hs.1
            subst this
            simp only [g', if_pos hs']
            exact hgt.symm
          · simp only [g', if_neg hs']
      · intro s hs
        by_cases hs' : s ≤ t n
        · simp only [g', if_pos hs']
          exact gf s ⟨hs.1, hs'⟩
        · simp only [g', if_neg hs']
          exact (e b).proj_symm_apply' (hb ⟨(not_le.1 hs').le, hs.2⟩)
      · simp only [g', if_pos h0n]
        exact g0
  obtain ⟨g, gc, gf, g0⟩ := key N
  rw [hN N le_rfl] at gc gf
  have hall : Set.Icc (0 : I) 1 = Set.univ :=
    Set.eq_univ_of_forall fun s => ⟨unitInterval.nonneg', unitInterval.le_one'⟩
  rw [hall] at gc gf
  exact ⟨⟨g, continuousOn_univ.1 gc⟩, g0, fun s => gf s (Set.mem_univ s)⟩

theorem surj {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
    [PathConnectedSpace F] (f : C(X, B)) (h : ∀ b : B, ∃ e : Bundle.Trivialization F f, b ∈ e.baseSet)
    (x : X) : Function.Surjective (FundamentalGroup.map f x) := by
  intro q
  induction q using Quotient.ind with
  | _ γ =>
  obtain ⟨Γ, Γ0, hΓ⟩ := lift f h γ.toContinuousMap x (by simp)
  have hf1 : f (Γ 1) = f x := by rw [hΓ]; simp
  obtain ⟨e, he⟩ := h (f x)
  have hxs : x ∈ e.source := e.mem_source.2 he
  have hx1s : Γ 1 ∈ e.source := e.mem_source.2 (by rw [hf1]; exact he)
  let p : Path (e (Γ 1)).2 (e x).2 := PathConnectedSpace.somePath _ _
  let fib : Path (Γ 1) x :=
    { toFun := fun s => e.toOpenPartialHomeomorph.symm (f x, p s)
      continuous_toFun := e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
        (by fun_prop) (fun s => e.mem_target.2 he)
      source' := by
        simp only [Path.source]
        have := e.symm_apply_mk_proj hx1s
        rw [hf1] at this
        exact this
      target' := by
        simp only [Path.target]
        exact e.symm_apply_mk_proj hxs }
  let ΓP : Path x (Γ 1) := ⟨Γ, Γ0, rfl⟩
  refine ⟨Path.Homotopic.Quotient.mk (ΓP.trans fib), ?_⟩
  have h1 : ΓP.map f.continuous = γ.cast rfl hf1 := by
    ext s
    exact hΓ s
  have h2 : fib.map f.continuous = (Path.refl (f x)).cast hf1 rfl := by
    ext s
    exact e.proj_symm_apply' he
  have h3 : (γ.cast rfl hf1).trans ((Path.refl (f x)).cast hf1 rfl) =
      γ.trans (Path.refl (f x)) := by
    ext s
    rfl
  show Path.Homotopic.Quotient.mk ((ΓP.trans fib).map f.continuous) = _
  rw [Path.map_trans, h1, h2, h3]
  exact Quotient.sound (Path.Homotopic.trans_refl γ)

end FibLift137251

theorem OMA.solution : type_of% @OMA.S_mo_137251_c2.main := by
  intro X B F _ _ _ _ f h
  exact ⟨fun x γ hγ => FibLift137251.lift f h γ x hγ, fun x => FibLift137251.surj f h x⟩

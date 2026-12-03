import OMAStatements.S_mo_390883
import Mathlib

open MeasureTheory Filter Topology in
open scoped NNReal in
theorem OMA.W288.aux.{u} : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → OMA.S_mo_390883.Path) (α : ℝ≥0 → Ω → ℝ)
      (hX : ∀ t, Measurable fun ω => X ω t),
      IsProgressive (Filtration.natural (fun t ω => X ω t)
        (fun t => (hX t).stronglyMeasurable)) α →
      (∃ f : ℝ≥0 × OMA.S_mo_390883.Path → ℝ, OMA.S_mo_390883.PathMeasurable f ∧
        ∀ t ω, α t ω = f (t, X ω)) ∨
      (∃ f : ℝ≥0 × OMA.S_mo_390883.Path → ℝ, OMA.S_mo_390883.PathMeasurable f ∧
        ∀ t ω, α t ω = f (t, OMA.S_mo_390883.stoppedPath t (X ω))) := by
  intro Ω _ P _ X α hX hprog
  left
  let mP : MeasurableSpace OMA.S_mo_390883.Path := borel OMA.S_mo_390883.Path
  have : BorelSpace OMA.S_mo_390883.Path := ⟨rfl⟩
  let mX : MeasurableSpace Ω := MeasurableSpace.comap X mP
  let F := Filtration.natural (fun t ω => X ω t) (fun t => (hX t).stronglyMeasurable)
  have hF : ∀ i, F i ≤ mX := by
    intro i
    change (⨆ j ≤ i, MeasurableSpace.comap (fun ω => X ω j) _) ≤ mX
    refine iSup₂_le ?_
    intro j _
    rw [show (fun ω => X ω j) = (fun p : OMA.S_mo_390883.Path => p j) ∘ X from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (continuous_eval_const j).measurable.comap_le
  let mS : MeasurableSpace (ℝ≥0 × Ω) := (inferInstance : MeasurableSpace ℝ≥0).prod mX
  have hn : ∀ n : ℕ, @Measurable _ _ mS _ (fun p : ℝ≥0 × Ω => α (min p.1 n) p.2) := by
    intro n
    have h1 := hprog (n : ℝ≥0)
    have he : @Measurable _ _ mS (Subtype.instMeasurableSpace.prod (F n))
        (fun p : ℝ≥0 × Ω => ((⟨min p.1 n, Set.mem_Iic.mpr (min_le_right _ _)⟩ : Set.Iic (n : ℝ≥0)), p.2)) := by
      have hfst : @Measurable _ _ mS _ (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := measurable_fst
      have hmin : @Measurable _ _ mS _ (fun p : ℝ≥0 × Ω => min p.1 (n : ℝ≥0)) :=
        hfst.min measurable_const
      have hA : @Measurable _ _ mS _ (fun p : ℝ≥0 × Ω =>
          ((⟨min p.1 n, Set.mem_Iic.mpr (min_le_right _ _)⟩ : Set.Iic (n : ℝ≥0)))) :=
        hmin.subtype_mk
      have hsnd : @Measurable _ _ mS mX (Prod.snd : ℝ≥0 × Ω → Ω) := measurable_snd
      have hB : @Measurable _ _ mS (F n) (Prod.snd : ℝ≥0 × Ω → Ω) := hsnd.mono le_rfl (hF n)
      exact hA.prodMk hB
    exact h1.comp he
  have hg : @Measurable _ _ mS _ (fun p : ℝ≥0 × Ω => α p.1 p.2) := by
    refine @measurable_of_tendsto_metrizable _ _ mS _ _ _ _ _ _ hn ?_
    rw [tendsto_pi_nhds]
    intro p
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (⌈(p.1 : ℝ)⌉₊)] with n hn
    have : p.1 ≤ (n : ℝ≥0) := by
      have := Nat.le_ceil (p.1 : ℝ)
      have h2 : (⌈(p.1 : ℝ)⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
      exact_mod_cast this.trans h2
    simp [min_eq_left this]
  have hcomap : mS = MeasurableSpace.comap (fun p : ℝ≥0 × Ω => (p.1, X p.2))
      ((inferInstance : MeasurableSpace ℝ≥0).prod mP) := by
    simp only [mS, mX, MeasurableSpace.prod, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
    rfl
  rw [hcomap] at hg
  obtain ⟨f, hf, hfe⟩ := hg.exists_eq_measurable_comp
  refine ⟨f, hf, ?_⟩
  intro t ω
  exact congrFun hfe (t, ω)

theorem OMA.solution : type_of% @OMA.S_mo_390883.main := OMA.W288.aux


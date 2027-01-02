import OMAStatements.S_mo_460455_c2

open OMA.S_mo_460455_c2

variable {H A U : Type} [MetricSpace H] (D : Data H A U)

private theorem test_open (t ε : ℝ) : IsOpen {p | test D t ε p} := by
  have ha : IsOpen {p : H × H | 1 < dist p.1 D.o} :=
    isOpen_lt continuous_const (continuous_fst.dist continuous_const)
  have hb : IsOpen {p : H × H | dist p.2 (D.scale t p.1) < ε} :=
    isOpen_lt (continuous_snd.dist ((D.scaleCont t).comp continuous_fst)) continuous_const
  exact ha.inter hb

private theorem core_cont (a : A) : Continuous (fun x => corePoint D x a) :=
  (D.actCont a).prodMk (D.jCont.comp (D.actCont (D.adj a)))

private theorem pull_test (x : H) (u : U) (a : A) (t ε : ℝ)
    (h : test D t ε (corePoint D (D.move u x) a)) :
    ∃ b, test D t ε (corePoint D x b) := by
  obtain ⟨b, hb⟩ := D.cov u a
  refine ⟨b, ?_⟩
  obtain ⟨hl, hr⟩ := hb x
  change 1 < dist (D.act a (D.move u x)) D.o ∧
    dist (D.J (D.act (D.adj a) (D.move u x)))
      (D.scale t (D.act a (D.move u x))) < ε at h
  rw [hl, hr, D.jComm, D.scComm, D.iso, ← D.fix u, D.iso] at h
  exact h

private theorem transfer (x y : H)
    (ha : ∀ δ : ℝ, 0 < δ → ∃ u, dist (D.move u x) y < δ) :
    modularSet D y ⊆ modularSet D x := by
  intro s hs
  refine ⟨hs.1, ?_⟩
  intro ε he
  obtain ⟨p, hp, ht⟩ := hs.2 ε he
  obtain ⟨q, hq, a, rfl⟩ :=
    mem_closure_iff.mp hp _ (test_open D (Real.sqrt s) ε) ht
  have op := (test_open D (Real.sqrt s) ε).preimage (core_cont D a)
  obtain ⟨δ, hd, hδ⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (x := y) hq)
  obtain ⟨u, hu⟩ := ha δ hd
  obtain ⟨b, hb⟩ := pull_test D x u a (Real.sqrt s) ε (hδ hu)
  exact ⟨corePoint D x b, subset_closure ⟨b, rfl⟩, hb⟩

theorem OMA.solution : type_of% @OMA.S_mo_460455_c2.main := by
  intro H A U _ D x y gap hp ha
  have h : ∀ δ : ℝ, 0 < δ → ∃ u, dist (D.move u x) y < δ := by
    intro δ hd
    obtain ⟨u, hu⟩ := ha (δ^2) (by nlinarith)
    exact ⟨u, by nlinarith [hp u]⟩
  refine Set.Subset.antisymm (transfer D y x ?_) (transfer D x y h)
  intro δ hd
  obtain ⟨u, hu⟩ := h δ hd
  obtain ⟨v, hv⟩ := D.inv u
  refine ⟨v, ?_⟩
  rw [← D.iso u, hv, dist_comm]
  exact hu

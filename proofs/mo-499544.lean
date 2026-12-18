import OMAStatements.S_mo_499544

open OMA.S_mo_499544

namespace OMA.P_mo_499544

private lemma hom_nsmul_apply {R : Type} [CommRing R] {σ : R →+* R} {r : ℕ}
    {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    {F : FilteredFrobenius σ r X} {E : FilteredFrobenius σ r Y}
    (m : ℕ) (f : Hom F E) (x : X) :
    (m • f).val x = m • f.val x := by
  change homEval x (m • f) = m • homEval x f
  exact map_nsmul (homEval x) m f

private lemma liftSeq {R : Type} [CommRing R] {σ : R →+* R} {r p : ℕ}
    {X Y Z : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z]
    {F : FilteredFrobenius σ r X} {A : FilteredFrobenius σ r Y}
    {D : FilteredFrobenius σ r Z}
    (P : PeriodMaps p A D)
    (fs : ℕ → Hom F D)
    (hkilled : ∀ n, p ^ (n + 1) • fs n = 0)
    (htrans : ∀ n, p • fs (n + 1) = fs n) :
    ∃ g : Hom F A, ∀ n, postcompose (P.j n) g = fs n := by
  have hpoint : ∀ x : X, ∃ a : Y, ∀ n, (P.j n).val a = (fs n).val x := by
    intro x
    apply P.complete (fun n => (fs n).val x)
    · intro n
      have h := congrArg (fun h : Hom F D => h.val x) (hkilled n)
      simpa [hom_nsmul_apply] using h
    · intro n
      have h := congrArg (fun h : Hom F D => h.val x) (htrans n)
      simpa [hom_nsmul_apply] using h
  choose gfun hgfun using hpoint
  let hlin : X →ₗ[R] Y :=
    { toFun := gfun
      map_add' := fun x y => by
        apply P.separated
        funext n
        simp [map_add, hgfun]
      map_smul' := fun c x => by
        apply P.separated
        funext n
        simp [map_smul, hgfun] }
  have hpres : Preserves F A hlin := by
    intro i x
    have hmem : hlin x ∈ A.fil i := by
      apply P.fil_reflect i (hlin x)
      intro n
      have h1 : (P.j n).val (hlin x) = (fs n).val x := hgfun x n
      rw [h1]
      exact ((fs n).property i x).1
    refine ⟨hmem, ?_⟩
    apply P.separated
    funext n
    obtain ⟨hjn_mem, hjn_phi⟩ := (P.j n).property i ⟨hlin x, hmem⟩
    obtain ⟨hfs_mem, hfs_phi⟩ := (fs n).property i x
    have hEq : (⟨(P.j n).val (hlin x), hjn_mem⟩ : D.fil i) = ⟨(fs n).val x, hfs_mem⟩ := by
      apply Subtype.ext
      exact hgfun x n
    calc (P.j n).val (A.phi i ⟨hlin x, hmem⟩)
        = D.phi i ⟨(P.j n).val (hlin x), hjn_mem⟩ := hjn_phi.symm
      _ = D.phi i ⟨(fs n).val x, hfs_mem⟩ := congrArg (D.phi i) hEq
      _ = (fs n).val (F.phi i x) := hfs_phi
      _ = (P.j n).val (hlin (F.phi i x)) := (hgfun (F.phi i x) n).symm
  refine ⟨⟨hlin, hpres⟩, ?_⟩
  intro n
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact hgfun x n

end OMA.P_mo_499544

theorem OMA.solution : type_of% @OMA.S_mo_499544.main := by
  intro p _ k _ _ _ r _ M L V G _ _ _ _ _ _ _ _ _ F _ A D P gA gD hA hD hG hExact
  have hsurj : Function.Surjective (compare (F := F) P) := by
    intro t
    have hstep : ∀ n : ℕ, ∀ f : Hom F D, p ^ (n + 1) • f = 0 →
        ∃ f' : Hom F D, p • f' = f ∧ p ^ (n + 2) • f' = 0 := by
      intro n f hf
      obtain ⟨f', hf'⟩ := hExact n f hf
      refine ⟨f', hf', ?_⟩
      rw [pow_succ, mul_comm, mul_nsmul, hf', hf]
    let seq : (n : ℕ) → { f : Hom F D // p ^ (n + 1) • f = 0 } :=
      Nat.rec ⟨t.val, by
        have ht : p • t.val = 0 := t.property
        simpa using ht⟩
        (fun n prev =>
          let h := hstep n prev.val prev.property
          ⟨h.choose, h.choose_spec.2⟩)
    have htrans : ∀ n, p • (seq (n + 1)).val = (seq n).val := by
      intro n
      exact (hstep n (seq n).val (seq n).property).choose_spec.1
    obtain ⟨g, hg⟩ := OMA.P_mo_499544.liftSeq P (fun n => (seq n).val)
      (fun n => (seq n).property) htrans
    refine ⟨g, ?_⟩
    apply Subtype.ext
    exact hg 0
  have hker : (compare (F := F) P).ker = (timesNat p (Hom F A)).range := by
    ext f
    constructor
    · intro hf
      have hf0 : postcompose (P.j 0) f = 0 := by
        exact congrArg Subtype.val hf
      let fs : ℕ → Hom F D := fun n => postcompose (P.j (n + 1)) f
      have htrans : ∀ n, p • fs (n + 1) = fs n := by
        intro n
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        rw [OMA.P_mo_499544.hom_nsmul_apply]
        exact P.transition (n + 1) (f.val x)
      have hkilled : ∀ n, p ^ (n + 1) • fs n = 0 := by
        intro n
        induction n with
        | zero =>
          apply Subtype.ext
          apply LinearMap.ext
          intro x
          rw [pow_one, OMA.P_mo_499544.hom_nsmul_apply]
          have h0 : (P.j 0).val (f.val x) = 0 := congrArg (fun h : Hom F D => h.val x) hf0
          change p • (P.j 1).val (f.val x) = 0
          rw [P.transition 0 (f.val x), h0]
        | succ n ih =>
          rw [pow_succ, mul_comm, mul_nsmul, htrans n, ih]
      obtain ⟨g, hg⟩ := OMA.P_mo_499544.liftSeq P fs hkilled htrans
      refine ⟨g, ?_⟩
      change p • g = f
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      rw [OMA.P_mo_499544.hom_nsmul_apply]
      apply P.separated
      funext n
      have hgn : (P.j n).val (g.val x) = (P.j (n + 1)).val (f.val x) :=
        congrArg (fun h : Hom F D => h.val x) (hg n)
      change (P.j n).val (p • g.val x) = (P.j n).val (f.val x)
      rw [map_nsmul]
      rw [hgn]
      exact P.transition n (f.val x)
    · rintro ⟨g, rfl⟩
      change compare P (p • g) = 0
      rw [map_nsmul]
      apply Subtype.ext
      exact (compare P g).property
  let e1 := QuotientAddGroup.quotientKerEquivOfSurjective (compare (F := F) P) hsurj
  let e0 := QuotientAddGroup.quotientAddEquivOfEq hker.symm
  let e : Hom F A ⧸ (timesNat p (Hom F A)).range ≃+ Torsion p F D := e0.trans e1
  refine ⟨e, ?_, ?_⟩
  · intro f
    rfl
  · intro g f
    change compare P (postcompose ⟨(gA g).toLinearMap, hA g⟩ f) =
      torsionPostcompose ⟨(gD g).toLinearMap, hD g⟩ (compare P f)
    apply Subtype.ext
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact hG 0 g (f.val x)

import OMAStatements.S_mo_453235_c2
open OMA.S_mo_453235_c2 ContinuousMap
open scoped unitInterval
noncomputable section
variable {X K J : Type} [TopologicalSpace X] [TopologicalSpace K]
  {A : ℕ → Set X}

private def base (F : C(K,Tel A)) : C(K,X) :=
  ⟨fun x => (F x).val.1,continuous_fst.comp (continuous_subtype_val.comp F.continuous)⟩

private def level {n : ℕ} (f : C(K,X)) (h : inside A n f) : C(K,Tel A) :=
  ⟨fun x => ⟨(f x,n),n,h x,le_rfl⟩,(f.continuous.prodMk continuous_const).subtype_mk _⟩

omit [TopologicalSpace X] in
private lemma powerMono (h : Monotone A) (J : Type) : Monotone (powers A J) :=
  fun _ _ hnm _ hp i => h hnm (hp i)

private lemma bounded [CompactSpace K] (h : Monotone A) (F : C(K,Tel A)) :
    ∃ n : ℕ, inside A n (base F) ∧ ∀ x, (F x).val.2 ≤ (n:ℝ) := by
  have c : Continuous (fun x => (F x).val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp F.continuous)
  obtain ⟨B,hB⟩ := (isCompact_range c).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt B
  have eq (x : K) : (F x).val.2 ≤ (n:ℝ) := (hB (Set.mem_range_self x)).trans hn.le
  refine ⟨n,fun x => ?_,eq⟩
  obtain ⟨m,hm,ht⟩ := (F x).property
  exact h (by exact_mod_cast ht.trans (eq x) : m ≤ n) hm

private lemma toStages [CompactSpace K] (h : Monotone A) {F G : C(K,Tel A)}
    (e : F.Homotopic G) : ∃ n, through A n (base F) (base G) := by
  obtain ⟨H⟩ := e
  obtain ⟨n,hn,_⟩ := bounded h H.toContinuousMap
  refine ⟨n,⟨base H.toContinuousMap,fun x => ?_,fun x => ?_⟩,hn⟩
  · exact congrArg (fun v : Tel A => v.val.1) (H.apply_zero x)
  exact congrArg (fun v : Tel A => v.val.1) (H.apply_one x)

private lemma canUp (F : C(K,Tel A)) (v : C(K,ℝ))
    (u : ∀ x, (F x).val.2 ≤ v x) (x : K) :
    ∃ j, (base F) x ∈ A j ∧ (j:ℝ) ≤ v x := by
  obtain ⟨j,h,e⟩ := (F x).property
  exact ⟨j,h,e.trans (u x)⟩

private def up (F : C(K,Tel A)) (v : C(K,ℝ))
    (u : ∀ x, (F x).val.2 ≤ v x) : C(K,Tel A) :=
  ⟨fun x => ⟨((base F) x,v x),canUp F v u x⟩,((base F).continuous.prodMk v.continuous).subtype_mk _⟩

private lemma vert (F : C(K,Tel A)) (v : C(K,ℝ)) (u : ∀ x, (F x).val.2 ≤ v x) :
    F.Homotopic (up F v u) := by
  let y := fun p : I × K => (F p.2).val.2
  let z := fun p : I × K => y p + (p.1:ℝ)*(v p.2 - y p)
  have cy : Continuous y := continuous_snd.comp
    (continuous_subtype_val.comp (F.continuous.comp continuous_snd))
  have cz : Continuous z := cy.add ((continuous_subtype_val.comp continuous_fst).mul
    ((v.continuous.comp continuous_snd).sub cy))
  have good (p : I × K) : ∃ j, (base F) p.2 ∈ A j ∧ (j:ℝ) ≤ z p := by
    obtain ⟨j,h,e⟩ := (F p.2).property
    exact ⟨j,h,e.trans (le_add_of_nonneg_right
      (mul_nonneg p.1.property.1 (sub_nonneg.mpr (u p.2))))⟩
  refine ⟨⟨⟨fun p => ⟨((base F) p.2,z p),good p⟩,
    (((base F).continuous.comp continuous_snd).prodMk cz).subtype_mk _⟩,?_,?_⟩⟩
  · exact fun x => Subtype.ext (Prod.ext rfl (by simp [z,y]))
  exact fun x => Subtype.ext (Prod.ext rfl (by simp [z,y,up]))

private lemma raiseTo (F : C(K,Tel A)) {n : ℕ} (hin : inside A n (base F))
    (hn : ∀ x, (F x).val.2 ≤ (n:ℝ)) : F.Homotopic (level (base F) hin) :=
  vert F ⟨fun _ => n,continuous_const⟩ hn

private lemma fromStages [CompactSpace K] (h : Monotone A) {F G : C(K,Tel A)}
    {n : ℕ} (e : through A n (base F) (base G)) : F.Homotopic G := by
  obtain ⟨H,hH⟩ := e
  obtain ⟨a,ha,ea⟩ := bounded h F
  obtain ⟨b,hb,eb⟩ := bounded h G
  let N := n+a+b
  have u : inside A N (base F) := fun x => h (by unfold N; omega : a ≤ N) (ha x)
  have v : inside A N (base G) := fun x => h (by unfold N; omega : b ≤ N) (hb x)
  have w : inside A N H.toContinuousMap := fun p => h (by unfold N; omega : n ≤ N) (hH p)
  have mid : (level (base F) u).Homotopic (level (base G) v) := by
    refine ⟨⟨level H.toContinuousMap w,fun x => ?_,fun x => ?_⟩⟩
    · exact Subtype.ext (Prod.ext (H.apply_zero x) rfl)
    exact Subtype.ext (Prod.ext (H.apply_one x) rfl)
  have eu := raiseTo F u fun x => (ea x).trans (by exact_mod_cast (show a ≤ N by unfold N; omega))
  have ev := raiseTo G v fun x => (eb x).trans (by exact_mod_cast (show b ≤ N by unfold N; omega))
  exact eu.trans (mid.trans ev.symm)

private def coord {Y : Type} [TopologicalSpace Y] (F : C(K,J → Y)) (i : J) : C(K,Y) :=
  ⟨fun x => F x i,(continuous_apply i).comp F.continuous⟩

private lemma coordHom {Y : Type} [TopologicalSpace Y] {F G : C(K,J → Y)}
    (h : F.Homotopic G) (i : J) : (coord F i).Homotopic (coord G i) := by
  obtain ⟨H⟩ := h
  exact ⟨⟨coord H.toContinuousMap i,fun x => congrFun (H.apply_zero x) i,
    fun x => congrFun (H.apply_one x) i⟩⟩

private lemma joinHom {Y : Type} [TopologicalSpace Y] {F G : C(K,J → Y)}
    (h : ∀ i, (coord F i).Homotopic (coord G i)) : F.Homotopic G :=
  Homotopic.pi (f₀:=coord F) (f₁:=coord G) h

private lemma cmpThrough [CompactSpace K] (h : Monotone A)
    {F G : C(K,J → Tel A)} (e : ∀ i, ∃ m, through A m (base (coord F i)) (base (coord G i))) :
    F.Homotopic G := by
  apply joinHom
  intro i
  obtain ⟨_,hi⟩ := e i
  exact fromStages h hi

private lemma compactTest [CompactSpace K] (h : Monotone A) (J : Type) :
      ((∀ g : C(K,J → Tel A), ∃ f : C(K,Tel (powers A J)), ((cmp A J).comp f).Homotopic g) ↔
       ∀ g : J → C(K,X), (∀ i, ∃ n, inside A n (g i)) →
         ∃ (n : ℕ) (f : J → C(K,X)), ∀ i, inside A n (f i) ∧ ∃ m, through A m (f i) (g i)) ∧
      ((∀ f g : C(K,Tel (powers A J)),
          ((cmp A J).comp f).Homotopic ((cmp A J).comp g) → f.Homotopic g) ↔
       ∀ f g : J → C(K,X), (∃ n, ∀ i, inside A n (f i) ∧ inside A n (g i)) →
         (∀ i, ∃ m, through A m (f i) (g i)) → ∃ m, ∀ i, through A m (f i) (g i)) := by
  have hp := powerMono h J
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro sur g hg
    choose n hn using hg
    obtain ⟨F,e⟩ := sur (.pi (fun i => level (g i) (hn i)))
    obtain ⟨m,hm,_⟩ := bounded hp F
    exact ⟨m,coord (base F),fun i => ⟨fun x => hm x i,toStages h (coordHom e i)⟩⟩
  · intro sur G
    have bd (i : J) : ∃ n, inside A n (base (coord G i)) := by
      obtain ⟨n,u,_⟩ := bounded h (coord G i)
      exact ⟨n,u⟩
    obtain ⟨m,f,hf⟩ := sur _ bd
    have e : inside (powers A J) m (.pi f) := fun x i => (hf i).1 x
    exact ⟨level _ e,cmpThrough h (fun i => (hf i).2)⟩
  · rintro inj f g ⟨n,hn⟩ hs
    have u : inside (powers A J) n (.pi f) := fun x i => (hn i).1 x
    have v : inside (powers A J) n (.pi g) := fun x i => (hn i).2 x
    have a := inj (level _ u) (level _ v) (cmpThrough h hs)
    obtain ⟨m,H,hH⟩ := toStages hp a
    refine ⟨m,fun i => ⟨⟨coord H.toContinuousMap i,?_,?_⟩,fun p => hH p i⟩⟩
    · exact fun x => congrFun (H.apply_zero x) i
    exact fun x => congrFun (H.apply_one x) i
  intro inj F G e
  obtain ⟨n,hn,_⟩ := bounded hp F
  obtain ⟨m,hm,_⟩ := bounded hp G
  obtain ⟨l,hl⟩ := inj (coord (base F)) (coord (base G)) ⟨max n m,fun i =>
    ⟨fun x => h (le_max_left _ _) (hn x i),fun x => h (le_max_right _ _) (hm x i)⟩⟩
    (fun i => toStages h (coordHom e i))
  choose H hH using hl
  apply fromStages hp (n:=l)
  refine ⟨⟨.pi (fun i => (H i).toContinuousMap),?_,?_⟩,fun p i => hH i p⟩
  · exact fun x => funext fun i => (H i).apply_zero x
  exact fun x => funext fun i => (H i).apply_one x

private def cap {k : ℕ} (H : C(I × X,X)) (hk : ∀ n x, x ∈ A n → H (1,x) ∈ A k) :
    C(Tel A,Tel A) :=
  level (A:=A) (n:=k) ⟨fun p => H (1,p.val.1),H.continuous.comp
    (continuous_const.prodMk (continuous_fst.comp continuous_subtype_val))⟩
    fun p => by
      obtain ⟨n,hn,_⟩ := p.property
      exact hk n _ hn

private lemma compressTel {k c : ℕ} (H : C(I × X,X)) (h0 : ∀ x, H (0,x) = x)
    (hs : ∀ n x, x ∈ A n → ∀ t, H (t,x) ∈ A (n+c))
    (hk : ∀ n x, x ∈ A n → H (1,x) ∈ A k) :
    (cap H hk).Homotopic (ContinuousMap.id (Tel A)) := by
  let v : C(Tel A,ℝ) := ⟨fun p => p.val.2 + (c:ℝ) + k,
      ((continuous_snd.comp continuous_subtype_val).add continuous_const).add continuous_const⟩
  have a (p : Tel A) : (ContinuousMap.id (Tel A) p).val.2 ≤ v p := by
    change p.val.2 ≤ p.val.2 + (c:ℝ) + k
    linarith [Nat.cast_nonneg (α:=ℝ) k, Nat.cast_nonneg (α:=ℝ) c]
  have b (p : Tel A) : (cap H hk p).val.2 ≤ v p := by
    obtain ⟨n,_,hn⟩ := p.property
    change (k:ℝ) ≤ p.val.2 + (c:ℝ) + k
    linarith [Nat.cast_nonneg (α:=ℝ) n, Nat.cast_nonneg (α:=ℝ) c]
  let D : C(I × Tel A,X) := ⟨fun p => H (p.1,p.2.val.1),
    H.continuous.comp (continuous_fst.prodMk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))⟩
  have good (p : I × Tel A) : ∃ n, D p ∈ A n ∧ (n:ℝ) ≤ v p.2 := by
    obtain ⟨n,u,hn⟩ := p.2.property
    refine ⟨n+c,hs n _ u p.1,?_⟩
    change ((n+c:ℕ):ℝ) ≤ p.2.val.2 + (c:ℝ) + k
    rw [Nat.cast_add]
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  symm
  refine (vert _ v a).trans (Homotopic.trans ?_ (vert _ v b).symm)
  exact ⟨⟨⟨fun p => ⟨(D p,v p.2),good p⟩,
    (D.continuous.prodMk (v.continuous.comp continuous_snd)).subtype_mk _⟩,
    fun p => Subtype.ext (Prod.ext (h0 p.val.1) rfl),fun p => rfl⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_453235_c2.main := by
  intro X J _ A h _
  refine ⟨fun K _ _ => compactTest h J,?_⟩
  rintro ⟨k,c,H,h0,hs,hk⟩
  let back : C((J → Tel A),Tel (powers A J)) :=
    level (A:=powers A J) (n:=k)
      ⟨fun p i => H (1,(p i).val.1),continuous_pi fun i =>
        H.continuous.comp (continuous_const.prodMk
          (continuous_fst.comp (continuous_subtype_val.comp (continuous_apply i))))⟩
      (fun p i => by
        obtain ⟨n,hn,_⟩ := (p i).property
        exact hk n _ hn)
  let D : C(I × (J → X),J → X) := ⟨fun p i => H (p.1,p.2 i),continuous_pi fun i =>
    H.continuous.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))⟩
  have d0 (x : J → X) : D (0,x) = x := funext fun i => h0 (x i)
  have ds : ∀ n x, x ∈ powers A J n → ∀ t, D (t,x) ∈ powers A J (n+c) :=
    fun n _ hx t i => hs n _ (hx i) t
  have dk : ∀ n x, x ∈ powers A J n → D (1,x) ∈ powers A J k :=
    fun n _ hx i => hk n _ (hx i)
  refine ⟨⟨cmp A J,back,compressTel D d0 ds dk,?_⟩,rfl⟩
  apply joinHom
  intro i
  let e : C((J → Tel A),Tel A) := ⟨fun p => p i,continuous_apply i⟩
  exact (compressTel H h0 hs hk).comp (Homotopic.refl e)
end

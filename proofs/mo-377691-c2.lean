import OMAStatements.S_mo_377691_c2

theorem OMA.solution : type_of% @OMA.S_mo_377691_c2.main := by
  intro G _ loop ls l1 C S W _ _ _ fiber incl δ pieces fs fk ii exactS exactZ ps pk
  constructor
  · intro g
    obtain ⟨n, rfl⟩ := ls g
    have h := map_zsmul loop n (1 : ℤ)
    rw [l1, smul_zero] at h
    simpa using h
  have classify {H : Type} [AddCommGroup H] (p : ℤ →+ H)
      (hs : Function.Surjective p) (hk : ∀ n, p n = 0 ↔ (2 : ℤ) ∣ n) :
      ∃ e : ZMod 2 ≃+ H, ∀ n : ℤ, e n = p n := by
    let f : ZMod 2 →+ H := ZMod.lift 2 ⟨p, (hk _).2 (by simp)⟩
    have fc (n : ℤ) : f n = p n := ZMod.lift_coe _ _ _
    have fi : Function.Injective f := by
      apply (ZMod.lift_injective 2).2
      intro n hn
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).2 ((hk n).1 hn)
    have fo : Function.Surjective f := by
      intro x
      obtain ⟨n, rfl⟩ := hs x
      exact ⟨n, fc n⟩
    exact ⟨AddEquiv.ofBijective f ⟨fi,fo⟩, fc⟩
  have si : Function.Surjective incl := fun x => (exactS x).1 ((exactZ _).1 ⟨x,rfl⟩)
  have sk (n : ℤ) : incl (fiber n) = 0 ↔ (2 : ℤ) ∣ n := by
    rw [← map_zero incl, ii.eq_iff, fk]
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨-t, by omega⟩
    · rintro ⟨t,rfl⟩
      exact ⟨-t, by omega⟩
  obtain ⟨e,he⟩ := classify (incl.comp fiber) (si.comp fs) sk
  let p : ℤ →+ W := pieces.comp ((AddMonoidHom.id ℤ).prod 0)
  have reduce (a b : ℤ) : p (a+b) = pieces (a,b) := by
    change pieces (a+b,0) = _
    apply sub_eq_zero.mp
    rw [← map_sub, pk]
    exact ⟨0, b, Prod.ext (by simp) (by simp)⟩
  have ws : Function.Surjective p := by
    intro x
    obtain ⟨⟨a,b⟩, rfl⟩ := ps x
    exact ⟨_, reduce a b⟩
  have wk (n : ℤ) : p n = 0 ↔ (2 : ℤ) ∣ n := by
    change pieces (n,0) = 0 ↔ _
    rw [pk]
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨a,b,hab,h⟩
      exact ⟨a, by omega⟩
    · rintro ⟨a,rfl⟩
      exact ⟨a,a,by omega,by omega⟩
  obtain ⟨w, hw⟩ := classify p ws wk
  refine ⟨e, e.symm.trans w, he, ?_⟩
  intro a b
  change w (e.symm (incl.comp fiber (a+b))) = _
  rw [← he, AddEquiv.symm_apply_apply, hw, reduce]

import OMAStatements.S_mo_107997_c2
open Module OMA.S_mo_107997_c2

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

private lemma proportional (f g : Dual K V) (hg : g ≠ 0)
    (h : ∀ y, f y = 0 ↔ g y = 0) : ∃ c : K, c ≠ 0 ∧ f = c • g := by
  have ha : ∃ a, g a ≠ 0 := by
    by_contra! hb
    exact hg (LinearMap.ext hb)
  obtain ⟨a,ha⟩ := ha
  let z := (g a)⁻¹ • a
  have hz : g z = 1 := by simp [z,ha]
  refine ⟨f z, fun e => one_ne_zero (hz.symm.trans ((h z).mp e)), ?_⟩
  ext y
  have hy := (h (y - g y • z)).mpr (by simp [hz])
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hy
  rw [hy, LinearMap.smul_apply, smul_eq_mul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_107997_c2.main := by
  intro K V _ _ _ _ two B sym Q D
  have polar (x y : V) : Q (x+y) - Q x - Q y = 2 * B x y := by
    simp only [Q, map_add, LinearMap.add_apply, sym y x]
    ring
  have invsym (f g : Dual K V) : f (B.symm g) = g (B.symm f) := by
    simpa using sym (B.symm f) (B.symm g)
  have polarD (f g : Dual K V) : D (f+g) - D f - D g = 2 * g (B.symm f) := by
    simp only [D, map_add, LinearMap.add_apply, invsym f g]
    ring
  have tv (x : V) (f : Dual K V) :
      tangent Q x f ↔ x ∈ cone Q ∧ ∃ c : K, c ≠ 0 ∧ f = c • B x := by
    constructor
    · rintro ⟨hx,_,h⟩
      exact ⟨hx, proportional _ _ (by simpa using hx.1)
        (fun y => by simpa only [polar, mul_eq_zero, two, false_or] using h y)⟩
    · rintro ⟨hx,c,hc,rfl⟩
      refine ⟨hx, smul_ne_zero hc (by simpa using hx.1), ?_⟩
      intro y
      simp [polar, hc, two]
  refine ⟨?_, tv, ?_, ?_⟩
  · intro x y t
    rw [polar]
    simp only [Q, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, sym y x]
    ring
  · ext f
    constructor
    · rintro ⟨x,h⟩
      refine ⟨h.2.1, ?_⟩
      have hm (y : V) : f y = 0 ↔ B x y = 0 := by
        simpa only [polar, mul_eq_zero, two, false_or] using h.2.2 y
      have fx := (hm x).mpr h.1.2
      apply (hm _).mpr
      simpa [sym x (B.symm f)] using fx
    · rintro ⟨hf,hd⟩
      refine ⟨B.symm f, (tv _ _).mpr ⟨⟨by simpa using hf, ?_⟩, 1, one_ne_zero, by simp⟩⟩
      simpa [Q, D] using hd
  · intro x
    constructor
    · rintro ⟨f,⟨hf,hd⟩,hx,h⟩
      have hm (g : Dual K V) : g x = 0 ↔ g (B.symm f) = 0 := by
        simpa only [Dual.eval_apply, polarD, mul_eq_zero, two, false_or] using h g
      refine ⟨fun he => hx (by simp [he]), (hm (B x)).mpr ?_⟩
      rw [sym, B.apply_symm_apply]
      exact (hm f).mpr hd
    · rintro ⟨hx,hq⟩
      refine ⟨B x, ⟨by simpa using hx, by simpa [D,Q] using hq⟩, ?_, ?_⟩
      · simpa only [Module.eval_apply_eq_zero_iff, ne_eq] using hx
      intro g
      simp [polarD, two]

import OMAStatements.S_mo_476462_c2
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Algebra.AlgebraicCard

open OMA.S_mo_476462_c2 WeierstrassCurve WeierstrassCurve.Affine PeriodPair

open MvPolynomial
private lemma small_orbit {x : ℂ}
    (h : (Set.range fun f : ℂ →ₐ[ℚ] ℂ => f x).Countable) : IsAlgebraic ℚ x := by
  classical
  by_contra hx
  have hs : AlgebraicIndepOn ℚ id ({x} : Set ℂ) :=
    (algebraicIndependent_singleton_iff (⟨x,rfl⟩ : ({x} : Set ℂ))).mpr hx
  obtain ⟨s, hxs, hb⟩ := exists_isTranscendenceBasis_superset hs
  let v : s → ℂ := Subtype.val
  let i : s := ⟨x,hxs rfl⟩
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis v hb
  let B := Algebra.adjoin ℚ (Set.range v)
  let b : MvPolynomial s ℚ ≃ₐ[ℚ] B := hb.1.aevalEquiv
  have hbX (j : s) : algebraMap B ℂ (b (X j)) = v j :=
    (hb.1.algebraMap_aevalEquiv _).trans (aeval_X _ _)
  have hsc : s.Countable := by
    apply h.mono
    intro y hy
    let j : s := ⟨y,hy⟩
    let e := renameEquiv ℚ (Equiv.swap i j)
    let r := (b.symm.trans (e.trans b)).toRingEquiv
    let σ := IsAlgClosure.equivOfEquiv ℂ ℂ r
    let f : ℂ →ₐ[ℚ] ℂ :=
      { σ.toRingHom with
        commutes' := fun q => by
          change σ (q : ℂ) = (q : ℂ)
          exact map_ratCast σ q }
    refine ⟨f, ?_⟩
    change σ (v i) = v j
    rw [← hbX i, ← hbX j, IsAlgClosure.equivOfEquiv_algebraMap]
    change algebraMap B ℂ (b (e (b.symm (b (X i))))) = _
    rw [AlgEquiv.symm_apply_apply]
    simp [e]
  have : Countable s := hsc
  have : Countable ℂ := Cardinal.mk_le_aleph0_iff.mp <|
    (IsAlgClosed.cardinal_le_max_transcendence_basis' v hb).trans <|
      max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl
  exact not_countable (α := ℝ) Complex.ofReal_injective.countable

private lemma order_period (W : Affine ℚ) (L : PeriodPair) (U : ℂ →+ (W⁄ℂ).Point)
    (ker : ∀ z, U z = 0 ↔ z ∈ L.lattice) (n : ℕ) (hn : 0 < n) :
    addOrderOf (U (L.ω₁ / n)) = n := by
  rw [addOrderOf_eq_iff hn]
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor
  · rw [← map_nsmul, ker, nsmul_eq_mul, mul_div_cancel₀ _ hne]
    exact L.ω₁_mem_lattice
  intro m hmn hm
  rw [ne_eq, ← map_nsmul, ker, nsmul_eq_mul]
  intro h
  let q := (m : ℚ) / n
  have hq : q.den = 1 :=
    (mul_ω₁_add_mul_ω₂_mem_lattice (L := L) (α := q) (β := 0) |>.mp (by
      simpa [q, div_mul_eq_mul_div, mul_div_assoc] using h)).1
  have he := (Rat.den_eq_one_iff q).mp hq
  have h0 : 0 < (q.num : ℚ) := by rw [he]; unfold q; positivity
  have h1 : (q.num : ℚ) < 1 := by
    rw [he]
    exact (div_lt_one (by positivity : (0 : ℚ) < n)).mpr (by exact_mod_cast hmn)
  have hs : 0 < q.num := by exact_mod_cast h0
  have ht : q.num < 1 := by exact_mod_cast h1
  omega

private lemma small_point (W : Affine ℚ) (L : PeriodPair) (U : ℂ →+ (W⁄ℂ).Point)
    (ker : ∀ z, U z = 0 ↔ z ∈ L.lattice)
    (coord : ∀ z, z ∉ L.lattice → ∃ h : (W⁄ℂ).Nonsingular (℘[L] z) (℘'[L] z / 2),
        U z = Point.some _ _ h) (w : ℂ) (hw : algebraicImage L w) :
    (Set.range fun f : ℂ →ₐ[ℚ] ℂ => Point.map (W' := W) f (U w)).Countable := by
  classical
  by_cases h : w ∈ L.lattice
  · simp [(ker w).mpr h]
  obtain ⟨p,hp⟩ := coord w h
  obtain ⟨hx,hy⟩ := hw.resolve_left h
  let mk (xy : ℂ × ℂ) : (W⁄ℂ).Point :=
    if k : (W⁄ℂ).Nonsingular xy.1 xy.2 then Point.some _ _ k else 0
  have hc := Algebraic.countable ℚ ℂ
  apply ((hc.prod hc).image mk).mono
  rintro _ ⟨f,rfl⟩
  refine ⟨(f (℘[L] w), f (℘'[L] w / 2)), ⟨hx.algHom f, hy.algHom f⟩, ?_⟩
  rw [hp]
  dsimp only [mk]
  exact dif_pos ((W.baseChange_nonsingular f.injective ..).mpr p)

private lemma division_countable (W : Affine ℚ) (L : PeriodPair)
    (U : ℂ →+ (W⁄ℂ).Point) (surj : Function.Surjective U)
    (ker : ∀ z, U z = 0 ↔ z ∈ L.lattice)
    (n : ℕ) (hn : 0 < n) (P : (W⁄ℂ).Point)
    (h : (Set.range fun f : ℂ →ₐ[ℚ] ℂ => Point.map (W' := W) f (n • P)).Countable) :
    (Set.range fun f : ℂ →ₐ[ℚ] ℂ => Point.map (W' := W) f P).Countable := by
  have hc : Set.Countable (↑L.lattice : Set ℂ) := by
    apply (Set.countable_range (fun t : ℤ × ℤ => t.1 * L.ω₁ + t.2 * L.ω₂)).mono
    intro x hx
    obtain ⟨a,b,e⟩ := mem_lattice.mp hx
    exact ⟨(a,b),e⟩
  let v := Function.surjInv surj
  let liftP (t : (W⁄ℂ).Point × ℂ) := U ((v t.1 + t.2) / n)
  apply ((h.prod hc).image liftP).mono
  rintro _ ⟨f,rfl⟩
  let Q := Point.map (W' := W) f P
  obtain ⟨a,ha⟩ := surj Q
  refine ⟨(n • Q, n • a - v (n • Q)), ⟨⟨f,map_nsmul _ _ _⟩, ?_⟩, ?_⟩
  · apply (ker _).mp
    rw [map_sub, map_nsmul, ha, show U (v (n • Q)) = n • Q from Function.surjInv_eq _ _, sub_self]
  · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    change U ((v (n • Q) + (n • a - v (n • Q))) / n) = Q
    rw [add_sub_cancel, nsmul_eq_mul, mul_div_cancel_left₀ _ hn0, ha]

private def xOf {W : Affine ℂ} : W.Point → ℂ
  | .zero => 0
  | .some x _ _ => x

private def yOf {W : Affine ℂ} : W.Point → ℂ
  | .zero => 0
  | .some _ y _ => y

theorem OMA.solution : type_of% @OMA.S_mo_476462_c2.main := by
  intro E _ L U surj ker coord schneider
  have div (w z : ℂ) (n : ℕ) (hn : 0 < n) (hw : algebraicImage L w)
      (h : n • z - w ∈ L.lattice) (hz : z ∉ L.lattice) : generates L z := by
    have he := (ker _).mpr h
    rw [map_sub, map_nsmul, sub_eq_zero] at he
    have hc := small_point E.toAffine L U ker coord w hw
    rw [← he] at hc
    have hd := division_countable E.toAffine L U surj ker n hn (U z) hc
    obtain ⟨p,hp⟩ := coord z hz
    rw [hp] at hd
    have hx : IsAlgebraic ℚ (℘[L] z) := by
      apply small_orbit
      apply (hd.image xOf).mono
      rintro _ ⟨f,rfl⟩
      exact ⟨_, ⟨f,rfl⟩, rfl⟩
    have hy : IsAlgebraic ℚ (℘'[L] z / 2) := by
      apply small_orbit
      apply (hd.image yOf).mono
      rintro _ ⟨f,rfl⟩
      exact ⟨_, ⟨f,rfl⟩, rfl⟩
    exact ⟨fun ha => schneider z hz ha hx, hx, hy⟩
  refine ⟨div, ?_⟩
  intro n hn
  have hpos : 0 < n := by omega
  have ho := order_period E.toAffine L U ker n hpos
  refine ⟨div 0 _ n hpos (Or.inl L.lattice.zero_mem) ?_ ?_, ho⟩
  · rw [sub_zero]
    apply (ker _).mp
    rw [map_nsmul]
    exact ((addOrderOf_eq_iff hpos).mp ho).1
  · intro h
    rw [(ker _).mpr h, addOrderOf_zero] at ho
    omega

import OMAStatements.S_mo_354378
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_354378

namespace OMA.X209w6B

variable {k : Type} [CommRing k]

theorem mem_cob_succ {C : CochainComplex k} (n : ℕ) (z : cocycles C (n + 1)) :
    z ∈ coboundaries C (n + 1) ↔ ∃ x, C.d n x = z.1 := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩

theorem mem_cob_zero {C : CochainComplex k} (z : cocycles C 0) :
    z ∈ coboundaries C 0 ↔ z = 0 := Submodule.mem_bot k

theorem cyc {C : CochainComplex k} {n : ℕ} (z : cocycles C n) : C.d n z.1 = 0 := z.2

theorem cohom_all_zero {C : CochainComplex k} (n : ℕ)
    (h : Subsingleton (C.obj n).carrier) (c : Cohom C n) : c = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have : z = 0 := Subtype.ext (Subsingleton.elim _ _)
  rw [this]
  rfl

section

variable {C D : CochainComplex k} (f : CochainMap C D) (hs : ∀ n, Function.Surjective (f.map n))

def bdry (n : ℕ) (x : (C.obj n).carrier) (hx : D.d n (f.map n x) = 0) :
    cocycles (relComplex f) (n + 1) :=
  ⟨⟨C.d n x, by
      show f.map (n + 1) (C.d n x) = 0
      rw [f.comm]
      exact hx⟩, by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    exact C.d_comp_d n x⟩

theorem bdry_sub_mem (n : ℕ) (x x' : (C.obj n).carrier) (hx : D.d n (f.map n x) = 0)
    (hx' : D.d n (f.map n x') = 0) (h : f.map n x = f.map n x') :
    bdry f n x hx - bdry f n x' hx' ∈ coboundaries (relComplex f) (n + 1) := by
  rw [mem_cob_succ]
  refine ⟨⟨x - x', by
    show f.map n (x - x') = 0
    rw [map_sub, h, sub_self]⟩, Subtype.ext ?_⟩
  show C.d n (x - x') = C.d n x - C.d n x'
  exact map_sub _ _ _

theorem bdry_zero (n : ℕ) (x : (C.obj n).carrier) (hx : D.d n (f.map n x) = 0)
    (h0 : C.d n x = 0) : bdry f n x hx = 0 := Subtype.ext (Subtype.ext h0)

noncomputable def lft (n : ℕ) (y : (D.obj n).carrier) : (C.obj n).carrier :=
  Function.surjInv (hs n) y

theorem lft_spec (n : ℕ) (y : (D.obj n).carrier) : f.map n (lft f hs n y) = y :=
  Function.surjInv_eq (hs n) y

noncomputable def dfun (n : ℕ) (z : cocycles D n) : Cohom (relComplex f) (n + 1) :=
  Submodule.Quotient.mk (bdry f n (lft f hs n z.1) (by rw [lft_spec]; exact z.2))

theorem dfun_eq (n : ℕ) (z : cocycles D n) (x : (C.obj n).carrier) (hx : f.map n x = z.1) :
    dfun f hs n z = Submodule.Quotient.mk (bdry f n x (by rw [hx]; exact z.2)) := by
  unfold dfun
  rw [Submodule.Quotient.eq]
  exact bdry_sub_mem f n _ _ _ _ (by rw [lft_spec, hx])

noncomputable def dlin (n : ℕ) : cocycles D n →ₗ[k] Cohom (relComplex f) (n + 1) where
  toFun := dfun f hs n
  map_add' z w := by
    rw [dfun_eq f hs n z _ (lft_spec f hs n z.1), dfun_eq f hs n w _ (lft_spec f hs n w.1),
      dfun_eq f hs n (z + w) (lft f hs n z.1 + lft f hs n w.1)
        (by rw [map_add, lft_spec, lft_spec]; rfl), ← Submodule.Quotient.mk_add]
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    exact map_add _ _ _
  map_smul' c z := by
    rw [dfun_eq f hs n z _ (lft_spec f hs n z.1),
      dfun_eq f hs n (c • z) (c • lft f hs n z.1) (by rw [map_smul, lft_spec]; rfl)]
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    exact map_smul _ _ _

noncomputable def delta (n : ℕ) : Cohom D n →ₗ[k] Cohom (relComplex f) (n + 1) :=
  (coboundaries D n).liftQ (dlin f hs n) (by
    intro z hz
    rw [LinearMap.mem_ker]
    cases n with
    | zero =>
      rw [mem_cob_zero] at hz
      subst hz
      exact map_zero _
    | succ m =>
      obtain ⟨w, hw⟩ := (mem_cob_succ m z).1 hz
      show dfun f hs (m + 1) z = 0
      rw [dfun_eq f hs (m + 1) z (C.d m (lft f hs m w)) (by rw [f.comm, lft_spec, hw]),
        bdry_zero f _ _ _ (C.d_comp_d m _)]
      rfl)

theorem delta_mk (n : ℕ) (z : cocycles D n) :
    delta f hs n (Submodule.Quotient.mk z) = dfun f hs n z := rfl

theorem les :
    Function.Injective (cohomMap (relIncl f) 0) ∧
        ∀ n : ℕ,
          LinearMap.ker (cohomMap f n) = LinearMap.range (cohomMap (relIncl f) n) ∧
          LinearMap.ker (delta f hs n) = LinearMap.range (cohomMap f n) ∧
          LinearMap.ker (cohomMap (relIncl f) (n + 1)) = LinearMap.range (delta f hs n) := by
  refine ⟨?_, fun n => ⟨?_, ?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have h1 := (Submodule.Quotient.mk_eq_zero _).1 hc
    rw [mem_cob_zero] at h1
    have h3 : z.1.1 = 0 := congrArg Subtype.val h1
    have h2 : z = 0 := Subtype.ext (Subtype.ext h3)
    rw [h2]
    rfl
  · ext c
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hc
      have h1 := (Submodule.Quotient.mk_eq_zero _).1 hc
      cases n with
      | zero =>
        rw [mem_cob_zero] at h1
        have hf : f.map 0 z.1 = 0 := congrArg Subtype.val h1
        refine ⟨Submodule.Quotient.mk ⟨⟨z.1, hf⟩, Subtype.ext (cyc z)⟩, ?_⟩
        rfl
      | succ m =>
        obtain ⟨w, hw⟩ := (mem_cob_succ m _).1 h1
        change D.d m w = f.map (m + 1) z.1 at hw
        have hmem : f.map (m + 1) (z.1 - C.d m (lft f hs m w)) = 0 := by
          rw [map_sub, f.comm, lft_spec, hw, sub_self]
        have hcyc : C.d (m + 1) (z.1 - C.d m (lft f hs m w)) = 0 := by
          rw [map_sub, cyc z, C.d_comp_d, sub_self]
        refine ⟨Submodule.Quotient.mk ⟨⟨_, hmem⟩, Subtype.ext hcyc⟩, ?_⟩
        show Submodule.Quotient.mk _ = Submodule.Quotient.mk z
        rw [Submodule.Quotient.eq, mem_cob_succ]
        refine ⟨-lft f hs m w, ?_⟩
        show C.d m (-lft f hs m w) = (z.1 - C.d m (lft f hs m w)) - z.1
        rw [map_neg, sub_sub_cancel_left]
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [← hy]
      show Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      have : cocyclesMap f n (cocyclesMap (relIncl f) n y) = 0 :=
        Subtype.ext (y.1.2 : f.map n y.1.1 = 0)
      rw [this]
      exact Submodule.zero_mem _
  · ext c
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [LinearMap.mem_ker, LinearMap.mem_range, delta_mk]
    constructor
    · intro hc
      have h1 := (Submodule.Quotient.mk_eq_zero _).1 hc
      obtain ⟨y, hy⟩ := (mem_cob_succ n _).1 h1
      have hy' : C.d n y.1 = C.d n (lft f hs n z.1) := congrArg Subtype.val hy
      have hcyc : C.d n (lft f hs n z.1 - y.1) = 0 := by rw [map_sub, hy', sub_self]
      refine ⟨Submodule.Quotient.mk ⟨_, hcyc⟩, ?_⟩
      show Submodule.Quotient.mk _ = Submodule.Quotient.mk z
      congr 1
      apply Subtype.ext
      show f.map n (lft f hs n z.1 - y.1) = z.1
      rw [map_sub, lft_spec, (y.2 : f.map n y.1 = 0), sub_zero]
    · rintro ⟨x, hx⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [← delta_mk, ← hx]
      show dfun f hs n (cocyclesMap f n x) = 0
      rw [dfun_eq f hs n _ x.1 rfl, bdry_zero f _ _ _ (cyc x)]
      rfl
  · ext c
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hc
      have h1 := (Submodule.Quotient.mk_eq_zero _).1 hc
      obtain ⟨x, hx⟩ := (mem_cob_succ n _).1 h1
      change C.d n x = z.1.1 at hx
      let w : cocycles D n := ⟨f.map n x, by
        show D.d n (f.map n x) = 0
        rw [← f.comm, hx]
        exact z.1.2⟩
      refine ⟨Submodule.Quotient.mk w, ?_⟩
      rw [delta_mk, dfun_eq f hs n w x rfl]
      congr 1
      exact Subtype.ext (Subtype.ext hx)
    · rintro ⟨w, hw⟩
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rw [← hw, delta_mk]
      unfold dfun
      show Submodule.Quotient.mk (cocyclesMap (relIncl f) (n + 1) _) = 0
      rw [Submodule.Quotient.mk_eq_zero, mem_cob_succ]
      exact ⟨lft f hs n w.1, rfl⟩

include hs in
theorem fib (n : ℕ) : Function.Bijective (cohomMap (fiberIncl f) n) := by
  cases n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro c hc
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      have h1 := (Submodule.Quotient.mk_eq_zero _).1 hc
      rw [mem_cob_zero] at h1
      have h3 : z.1.1 = 0 := congrArg Subtype.val h1
      have h2 : z = 0 := Subtype.ext (Subtype.ext h3)
      rw [h2]
      rfl
    · intro c
      obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      have h : ((C.d 0 p.1, f.map 0 p.1) : (C.obj 1).carrier × (D.obj 0).carrier) = 0 :=
        LinearMap.mem_ker.mp p.2
      rw [Prod.mk_eq_zero] at h
      exact ⟨Submodule.Quotient.mk ⟨⟨p.1, h.2⟩, Subtype.ext h.1⟩, rfl⟩
  | succ m =>
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro c hc
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      have h1 := (Submodule.Quotient.mk_eq_zero _).1 hc
      obtain ⟨w, hw⟩ := (mem_cob_succ m _).1 h1
      rw [Submodule.Quotient.mk_eq_zero, mem_cob_succ]
      cases m with
      | zero =>
        change ((C.d 0 w, f.map 0 w) : (C.obj 1).carrier × (D.obj 0).carrier) = (z.1.1, 0) at hw
        rw [Prod.mk.injEq] at hw
        exact ⟨⟨w, hw.2⟩, Subtype.ext hw.1⟩
      | succ j =>
        change ((C.d (j + 1) w.1, f.map (j + 1) w.1 - D.d j w.2) :
          (C.obj (j + 2)).carrier × (D.obj (j + 1)).carrier) = (z.1.1, 0) at hw
        rw [Prod.mk.injEq, sub_eq_zero] at hw
        have hm : f.map (j + 1) (w.1 - C.d j (lft f hs j w.2)) = 0 := by
          rw [map_sub, f.comm, lft_spec, hw.2, sub_self]
        refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
        show C.d (j + 1) (w.1 - C.d j (lft f hs j w.2)) = z.1.1
        rw [map_sub, C.d_comp_d, sub_zero, hw.1]
    · intro c
      obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      have h : ((C.d (m + 1) p.1.1, f.map (m + 1) p.1.1 - D.d m p.1.2) :
          (C.obj (m + 2)).carrier × (D.obj (m + 1)).carrier) = 0 :=
        LinearMap.mem_ker.mp p.2
      rw [Prod.mk_eq_zero, sub_eq_zero] at h
      have hm : f.map (m + 1) (p.1.1 - C.d m (lft f hs m p.1.2)) = 0 := by
        rw [map_sub, f.comm, lft_spec, h.2, sub_self]
      have hc : C.d (m + 1) (p.1.1 - C.d m (lft f hs m p.1.2)) = 0 := by
        rw [map_sub, C.d_comp_d, h.1, sub_self]
      refine ⟨Submodule.Quotient.mk ⟨⟨_, hm⟩, Subtype.ext hc⟩, ?_⟩
      show Submodule.Quotient.mk _ = Submodule.Quotient.mk p
      rw [Submodule.Quotient.eq, mem_cob_succ]
      cases m with
      | zero =>
        refine ⟨-lft f hs 0 p.1.2, ?_⟩
        show ((C.d 0 (-lft f hs 0 p.1.2), f.map 0 (-lft f hs 0 p.1.2)) :
          (C.obj 1).carrier × (D.obj 0).carrier) =
          ((p.1.1 - C.d 0 (lft f hs 0 p.1.2)) - p.1.1, 0 - p.1.2)
        rw [map_neg, map_neg, lft_spec, Prod.ext_iff]
        constructor
        · show -C.d 0 (lft f hs 0 p.1.2) = (p.1.1 - C.d 0 (lft f hs 0 p.1.2)) - p.1.1
          rw [sub_sub_cancel_left]
        · show -p.1.2 = 0 - p.1.2
          rw [zero_sub]
      | succ j =>
        refine ⟨(-lft f hs (j + 1) p.1.2, 0), ?_⟩
        show ((C.d (j + 1) (-lft f hs (j + 1) p.1.2),
            f.map (j + 1) (-lft f hs (j + 1) p.1.2) - D.d j 0) :
          (C.obj (j + 2)).carrier × (D.obj (j + 1)).carrier) =
          ((p.1.1 - C.d (j + 1) (lft f hs (j + 1) p.1.2)) - p.1.1, 0 - p.1.2)
        rw [map_neg, map_neg, lft_spec, map_zero, sub_zero, Prod.ext_iff]
        constructor
        · show -C.d (j + 1) (lft f hs (j + 1) p.1.2) =
            (p.1.1 - C.d (j + 1) (lft f hs (j + 1) p.1.2)) - p.1.1
          rw [sub_sub_cancel_left]
        · show -p.1.2 = 0 - p.1.2
          rw [zero_sub]

end

end OMA.X209w6B

open OMA.X209w6B in
theorem OMA.solution : type_of% @OMA.S_mo_354378.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k A _ _ _ I ΩA ΩQ q
    refine ⟨fun n => ⟨Subtype.val_injective, q.surj n, Submodule.range_subtype _⟩, ?_, ?_, ?_⟩
    · intro a
      show q.toCochainMap.map 0 a = 0 ↔ a ∈ I
      rw [q.deg0_mk]
      exact Ideal.Quotient.eq_zero_iff_mem
    · have h := ΩA.leibniz 1 1
      rw [one_mul, one_smul] at h
      have h2 : ΩA.d0 1 + ΩA.d0 1 = ΩA.d0 1 + 0 := by rw [← h, add_zero]
      exact add_left_cancel h2
    · intro a b ha hda hdb
      refine ⟨Ideal.mul_mem_right b I ha, ?_⟩
      rw [ΩA.leibniz, hda, hdb, smul_zero, smul_zero, add_zero]
  · intro k A _ _ _ I ΩA ΩQ q
    exact ⟨delta q.toCochainMap q.surj, les q.toCochainMap q.surj⟩
  · intro k A _ _ _ I ΩA ΩQ q n
    exact fib q.toCochainMap q.surj n
  · intro k A _ _ _ I ΩA ΩQ q
    obtain ⟨hinj0, hles⟩ := les q.toCochainMap q.surj
    constructor
    · intro hsub n
      refine ⟨?_, ?_⟩
      · cases n with
        | zero => exact hinj0
        | succ m =>
          rw [injective_iff_map_eq_zero]
          intro c hc
          have hc' : c ∈ LinearMap.ker (cohomMap (relIncl q.toCochainMap) (m + 1)) := hc
          rw [(hles m).2.2] at hc'
          obtain ⟨c', rfl⟩ := hc'
          rw [cohom_all_zero m (hsub m) c', map_zero]
      · intro c
        have hc : c ∈ LinearMap.ker (cohomMap q.toCochainMap n) :=
          cohom_all_zero n (hsub n) _
        rw [(hles n).1] at hc
        exact hc
    · intro hinj n
      have hK : ∀ m (c : Cohom (relComplex q.toCochainMap) m), c = 0 := by
        intro m c
        refine cohom_all_zero m ⟨fun a b => ?_⟩ c
        apply Subtype.ext
        have ha : q.toCochainMap.map m a.1 = 0 := a.2
        have hb : q.toCochainMap.map m b.1 = 0 := b.2
        exact hinj m (ha.trans hb.symm)
      refine ⟨⟨fun a b => (hK n a).trans (hK n b).symm⟩, ?_, ?_⟩
      · rw [injective_iff_map_eq_zero]
        intro c hc
        have hc' : c ∈ LinearMap.ker (cohomMap q.toCochainMap n) := hc
        rw [(hles n).1] at hc'
        obtain ⟨c', rfl⟩ := hc'
        rw [hK n c', map_zero]
      · intro c
        have hc : c ∈ LinearMap.ker (delta q.toCochainMap q.surj n) := hK (n + 1) _
        rw [(hles n).2.1] at hc
        exact hc

import OMAStatements.S_mo_265953
import Mathlib

namespace OMA.W3005.D

open OMA.S_mo_265953
open Filter
open scoped Topology

section General

variable {H Q : Type} [AddCommGroup H] [AddGroup Q] [TopologicalSpace H]
  [TopologicalSpace Q]

structure LocInv (p : H →+ Q) where
  U : Set H
  V : Set Q
  inv : Q → H
  hU : IsOpen U
  hV : IsOpen V
  maps : ∀ h ∈ U, p h ∈ V
  left : ∀ h ∈ U, inv (p h) = h
  right : ∀ x ∈ V, p (inv x) = x
  cont : ∀ x ∈ V, ContinuousAt inv x

noncomputable def sec (p : H →+ Q) (hs : Function.Surjective p)
    (e : LocInv p) (x : Q) : H :=
  open Classical in
  if x ∈ e.V then e.inv x else Function.surjInv hs x

variable (p : H →+ Q) (hs : Function.Surjective p) (e : LocInv p) (h0 : (0 : H) ∈ e.U)

theorem p_sec (x : Q) : p (sec p hs e x) = x := by
  unfold sec
  split_ifs with hx
  · exact e.right x hx
  · exact Function.surjInv_eq hs x

theorem sec_p (h : H) (hh : h ∈ e.U) : sec p hs e (p h) = h := by
  unfold sec
  rw [if_pos (e.maps h hh)]
  exact e.left h hh

include h0

theorem sec_zero : sec p hs e 0 = 0 := by
  have := sec_p p hs e 0 h0
  rwa [map_zero] at this

theorem sec_cont : ContinuousAt (sec p hs e) 0 := by
  have ht : (0 : Q) ∈ e.V := by
    have := e.maps 0 h0
    rwa [map_zero] at this
  have hev : e.inv =ᶠ[𝓝 0] sec p hs e := by
    filter_upwards [e.hV.mem_nhds ht] with x hx
    unfold sec
    rw [if_pos hx]
  exact (e.cont 0 ht).congr hev

omit h0

noncomputable def kel (x y : Q) : p.ker :=
  ⟨sec p hs e x + sec p hs e y - sec p hs e (x + y), by
    rw [AddMonoidHom.mem_ker, map_sub, map_add, p_sec p hs e, p_sec p hs e,
      p_sec p hs e, sub_self]⟩

noncomputable def pre (h : H) : p.ker :=
  ⟨sec p hs e (p h) - h, by
    rw [AddMonoidHom.mem_ker, map_sub, p_sec p hs e, sub_self]⟩

theorem kel_val (x y : Q) :
    (kel p hs e x y : H) = sec p hs e x + sec p hs e y - sec p hs e (x + y) := rfl

theorem pre_val (h : H) : (pre p hs e h : H) = sec p hs e (p h) - h := rfl

include h0

theorem cocycle [IsTopologicalAddGroup H] (χ : p.ker →+ Coeff) :
    IsCocycle (fun x y => χ (kel p hs e x y)) := by
  have hs0 := sec_zero p hs e h0
  refine ⟨fun x => ⟨?_, ?_⟩, ?_, ?_⟩
  · have : kel p hs e 0 x = 0 := by
      apply Subtype.ext
      rw [kel_val, hs0, zero_add, zero_add, sub_self]
      rfl
    simp only [this, map_zero]
  · have : kel p hs e x 0 = 0 := by
      apply Subtype.ext
      rw [kel_val, hs0, add_zero, add_zero, sub_self]
      rfl
    simp only [this, map_zero]
  · have hW : {q : H × H | q.1 + q.2 ∈ e.U} ∈ 𝓝 ((0 : H), (0 : H)) := by
      have ht := (continuous_add (M := H)).tendsto ((0 : H), (0 : H))
      have hs' : e.U ∈ 𝓝 ((0 : H) + 0) := by
        rw [add_zero]
        exact e.hU.mem_nhds h0
      exact ht hs'
    have hc : ContinuousAt (Prod.map (sec p hs e) (sec p hs e)) ((0 : Q), (0 : Q)) :=
      ContinuousAt.prodMap (sec_cont p hs e h0) (sec_cont p hs e h0)
    have hW' : {q : H × H | q.1 + q.2 ∈ e.U} ∈
        𝓝 (Prod.map (sec p hs e) (sec p hs e) ((0 : Q), (0 : Q))) := by
      simp only [Prod.map_apply, hs0]
      exact hW
    filter_upwards [hc.preimage_mem_nhds hW'] with xy hxy
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.map_fst, Prod.map_snd] at hxy
    have hk : kel p hs e xy.1 xy.2 = 0 := by
      apply Subtype.ext
      rw [kel_val]
      have h1 : p (sec p hs e xy.1 + sec p hs e xy.2) = xy.1 + xy.2 := by
        rw [map_add, p_sec p hs e, p_sec p hs e]
      rw [← h1, sec_p p hs e _ hxy, sub_self]
      rfl
    simp only [hk, map_zero]
  · intro x y z
    rw [← map_sub, ← map_add, ← map_sub]
    have : kel p hs e y z - kel p hs e (x + y) z + kel p hs e x (y + z) -
        kel p hs e x y = 0 := by
      apply Subtype.ext
      simp only [AddSubgroup.coe_sub, AddSubgroup.coe_add, kel_val, add_assoc x y z,
        ZeroMemClass.coe_zero]
      abel
    rw [this, map_zero]

theorem pullback (χ : p.ker →+ Coeff) :
    IsCoboundary (fun x y => χ (kel p hs e (p x) (p y))) := by
  refine ⟨fun h => χ (pre p hs e h), ?_, ?_⟩
  · filter_upwards [e.hU.mem_nhds h0] with h hh
    have : pre p hs e h = 0 := by
      apply Subtype.ext
      rw [pre_val, sec_p p hs e h hh, sub_self]
      rfl
    rw [this, map_zero]
  · intro x y
    simp only [coboundary]
    rw [← map_sub, ← map_add]
    congr 1
    apply Subtype.ext
    simp only [AddSubgroup.coe_sub, AddSubgroup.coe_add, kel_val, pre_val, map_add]
    abel

theorem not_cob [IsTopologicalAddGroup H] [ConnectedSpace H] (hpc : Continuous p) (χ : p.ker →+ Coeff)
    (hχ : ∃ k, χ k ≠ 0) :
    ¬ IsCoboundary (fun x y => χ (kel p hs e x y)) := by
  rintro ⟨b, hb0, hbc⟩
  have hs0 := sec_zero p hs e h0
  have hb00 : b 0 = 0 := hb0.self_of_nhds
  let ψ : H →+ Coeff :=
    { toFun := fun h => χ (pre p hs e h) - b (p h)
      map_zero' := by
        have : pre p hs e 0 = 0 := by
          apply Subtype.ext
          rw [pre_val, map_zero, hs0, sub_self]
          rfl
        simp only [this, map_zero, hb00, sub_self]
      map_add' := by
        intro h h'
        have E1 := hbc (p h) (p h')
        simp only [coboundary] at E1
        have E2 : pre p hs e (h + h') + kel p hs e (p h) (p h') =
            pre p hs e h + pre p hs e h' := by
          apply Subtype.ext
          simp only [AddSubgroup.coe_add, kel_val, pre_val, map_add]
          abel
        have E3 := congrArg χ E2
        rw [map_add, map_add] at E3
        rw [map_add, eq_sub_of_add_eq E3, ← E1]
        abel }
  have hψ : ∀ h, ψ h = χ (pre p hs e h) - b (p h) := fun h => rfl
  have hN : ((ψ.ker : AddSubgroup H) : Set H) ∈ 𝓝 (0 : H) := by
    have hb' : p ⁻¹' {x | b x = 0} ∈ 𝓝 (0 : H) := by
      apply hpc.continuousAt.preimage_mem_nhds
      rw [map_zero]
      exact hb0
    filter_upwards [e.hU.mem_nhds h0, hb'] with h hh hbh
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, hψ]
    have : pre p hs e h = 0 := by
      apply Subtype.ext
      rw [pre_val, sec_p p hs e h hh, sub_self]
      rfl
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hbh
    rw [this, map_zero, hbh, sub_self]
  have hO : IsOpen ((ψ.ker : AddSubgroup H) : Set H) := AddSubgroup.isOpen_of_mem_nhds _ hN
  have hC : IsClosed ((ψ.ker : AddSubgroup H) : Set H) := AddSubgroup.isClosed_of_isOpen _ hO
  have hU : ((ψ.ker : AddSubgroup H) : Set H) = Set.univ :=
    IsClopen.eq_univ ⟨hC, hO⟩ ⟨0, by simp⟩
  obtain ⟨k, hk⟩ := hχ
  apply hk
  have hk1 : (k : H) ∈ ((ψ.ker : AddSubgroup H) : Set H) := by rw [hU]; trivial
  simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, hψ] at hk1
  have hpk : p (k : H) = 0 := k.2
  have : pre p hs e (k : H) = -k := by
    apply Subtype.ext
    rw [pre_val, hpk, hs0, zero_sub]
    rfl
  rw [this, hpk, hb00, sub_zero, map_neg, neg_eq_zero] at hk1
  exact hk1

end General

theorem part1 :
    ∀ {H Q : Type} [AddCommGroup H] [AddGroup Q] [TopologicalSpace H]
      [TopologicalSpace Q] [IsTopologicalAddGroup H] [IsTopologicalAddGroup Q]
      [ConnectedSpace H] [T2Space H] (p : H →+ Q) [Finite p.ker],
      Function.Surjective p → IsLocalHomeomorph p →
      (∃ χ : p.ker →+ Coeff, ∃ k, χ k ≠ 0) → HasVanishingInflation p := by
  intro H Q _ _ _ _ _ _ _ _ p _ hs hl hχ
  obtain ⟨χ, hχ⟩ := hχ
  obtain ⟨e, h0, hpe⟩ := hl 0
  let L : LocInv p :=
    { U := e.source
      V := e.target
      inv := e.symm
      hU := e.open_source
      hV := e.open_target
      maps := fun h hh => by
        rw [hpe]
        exact e.map_source hh
      left := fun h hh => by
        rw [hpe]
        exact e.left_inv hh
      right := fun x hx => by
        rw [hpe]
        exact e.right_inv hx
      cont := fun x hx => e.continuousAt_symm hx }
  have hL0 : (0 : H) ∈ L.U := h0
  exact ⟨fun x y => χ (kel p hs L x y), cocycle p hs L hL0 χ,
    not_cob p hs L hL0 hl.continuous χ hχ, pullback p hs L hL0 χ⟩

theorem aux :
    (∀ {H Q : Type} [AddCommGroup H] [AddGroup Q] [TopologicalSpace H]
      [TopologicalSpace Q] [IsTopologicalAddGroup H] [IsTopologicalAddGroup Q]
      [ConnectedSpace H] [T2Space H] (p : H →+ Q) [Finite p.ker],
      Function.Surjective p → IsLocalHomeomorph p →
      (∃ χ : p.ker →+ Coeff, ∃ k, χ k ≠ 0) → HasVanishingInflation p) ∧
    (∀ n : ℕ, 2 ≤ n →
      let p := nsmulAddMonoidHom (α := UnitAddCircle) n
      Function.Surjective p ∧ IsCoveringMap p ∧ Finite p.ker ∧ HasVanishingInflation p) := by
  refine ⟨part1, ?_⟩
  intro n hn
  have hn0 : NeZero n := ⟨by omega⟩
  have hq := AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) n
  have hsurj : Function.Surjective (nsmulAddMonoidHom (α := UnitAddCircle) n) :=
    hq.toIsQuotientMap.surjective
  have hcov : IsCoveringMap (nsmulAddMonoidHom (α := UnitAddCircle) n) := hq.isCoveringMap
  have hfin : Finite (nsmulAddMonoidHom (α := UnitAddCircle) n).ker := by
    have hf := AddCircle.finite_torsion (1 : ℝ) (n := n) (by omega)
    have heq : ((nsmulAddMonoidHom (α := UnitAddCircle) n).ker : Set UnitAddCircle) =
        {u : AddCircle (1 : ℝ) | n • u = 0} := by
      ext u
      simp
    rw [← heq] at hf
    exact hf.to_subtype
  refine ⟨hsurj, hcov, hfin, ?_⟩
  apply part1 _ hsurj hcov.isLocalHomeomorph
  refine ⟨(nsmulAddMonoidHom (α := UnitAddCircle) n).ker.subtype,
    ⟨((1 / (n : ℝ) : ℝ) : UnitAddCircle), ?_⟩, ?_⟩
  · rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul]
    have : (n : ℝ) * (1 / (n : ℝ)) = 1 := by
      have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      field_simp
    rw [this]
    exact AddCircle.coe_period (p := (1 : ℝ))
  · simp only [AddSubgroup.coe_subtype, ne_eq]
    intro h
    rw [AddCircle.coe_eq_zero_iff] at h
    obtain ⟨m, hm⟩ := h
    rw [zsmul_eq_mul, mul_one] at hm
    have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    have hlt : 1 / (n : ℝ) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    rw [← hm] at hpos hlt
    have h1 : (0 : ℤ) < m := by exact_mod_cast hpos
    have h2 : m < (1 : ℤ) := by exact_mod_cast hlt
    omega

end OMA.W3005.D

theorem OMA.solution : type_of% @OMA.S_mo_265953.main := OMA.W3005.D.aux

import OMAStatements.S_mo_497537_c2
import Mathlib.Tactic

namespace OMAW497

open OMA.S_mo_497537_c2

variable {G : Type} [Group G]

theorem mem_conj {g x : G} {K : Subgroup G} : x ∈ conj g K ↔ g⁻¹ * x * g ∈ K := by
  unfold OMA.S_mo_497537_c2.conj
  rw [Subgroup.mem_map]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [mul_assoc] using hy
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

theorem conj_mul (g h : G) (K : Subgroup G) : conj (g * h) K = conj g (conj h K) := by
  ext x
  simp only [mem_conj, mul_inv_rev, mul_assoc]

theorem conj_one (K : Subgroup G) : conj (1 : G) K = K := by
  ext x
  simp [mem_conj]

theorem conj_inv_conj (g : G) (K : Subgroup G) : conj g⁻¹ (conj g K) = K := by
  rw [← conj_mul]; simp [conj_one]

def Strong (A B : Family G) : Prop :=
  ∃ e : Quotient A.rel ≃ Quotient B.rel, ∀ x y,
    e (Quotient.mk A.rel x) = Quotient.mk B.rel y → ∃ g : G, conj g (A.grp x) = B.grp y

theorem Strong.symm {A B : Family G} (h : Strong A B) : Strong B A := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun y x hyx => ?_⟩
  obtain ⟨g, hg⟩ := he x y (by rw [← hyx]; simp)
  exact ⟨g⁻¹, by rw [← hg, conj_inv_conj]⟩

theorem Strong.trans {A B C : Family G} (h : Strong A B) (h' : Strong B C) : Strong A C := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨e.trans e', fun x z hxz => ?_⟩
  obtain ⟨y, hy⟩ := Quotient.exists_rep (e (Quotient.mk A.rel x))
  obtain ⟨g, hg⟩ := he x y hy.symm
  obtain ⟨g', hg'⟩ := he' y z (by rw [hy]; exact hxz)
  exact ⟨g' * g, by rw [conj_mul, hg, hg']⟩

theorem Strong.agree {A B : Family G} (h : Strong A B) : Agree A B := by
  obtain ⟨e, he⟩ := h
  intro t u ht hu
  refine ⟨e, fun q => ?_⟩
  exact he (t q) (u (e q)) (by rw [ht, hu])

theorem strong_of_map (A B : Family G) (f : A.X → B.X)
    (hrel : ∀ x y, A.rel x y ↔ B.rel (f x) (f y))
    (hsurj : ∀ y, ∃ x, B.rel (f x) y)
    (hgrp : ∀ x, A.grp x = B.grp (f x))
    (hB : ∀ x y, B.rel x y → ∃ g : G, conj g (B.grp x) = B.grp y) : Strong A B := by
  have hbij : Function.Bijective
      (Quotient.map (sa := A.rel) (sb := B.rel) f (fun x y h => (hrel x y).1 h)) := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with | _ x => ?_
      induction b using Quotient.inductionOn with | _ y => ?_
      intro h
      exact Quotient.sound ((hrel x y).2 (Quotient.exact h))
    · intro b
      induction b using Quotient.inductionOn with | _ y => ?_
      obtain ⟨x, hx⟩ := hsurj y
      exact ⟨Quotient.mk A.rel x, Quotient.sound hx⟩
  refine ⟨Equiv.ofBijective _ hbij, fun x y hxy => ?_⟩
  have h1 : B.rel (f x) y := Quotient.exact hxy
  rw [hgrp x]
  exact hB _ _ h1

theorem smul_coset_eq {I : Subgroup G} (g b c : G) :
    g • (b : G ⧸ I) = (c : G ⧸ I) ↔ c⁻¹ * g * b ∈ I := by
  show ((g * b : G) : G ⧸ I) = c ↔ _
  rw [QuotientGroup.eq, ← I.inv_mem_iff]
  simp [mul_assoc]

theorem hubGood (H I : Subgroup G) (x y : (G ⧸ H) × (G ⧸ I))
    (h : (orbitsOnPairs H I).rel x y) :
    ∃ g : G, conj g ((orbitsOnPairs H I).grp x) = (orbitsOnPairs H I).grp y := by
  have h' : ∃ k : G, k • y = x := h
  obtain ⟨g, rfl⟩ := h'
  refine ⟨g⁻¹, ?_⟩
  show conj g⁻¹ (MulAction.stabilizer G (g • y)) = MulAction.stabilizer G y
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  exact conj_inv_conj g _

theorem orbit_pair_iff (H I : Subgroup G) (x y : (G ⧸ H) × (G ⧸ I)) :
    (orbitsOnPairs H I).rel x y ↔ ∃ k : G, k • y.1 = x.1 ∧ k • y.2 = x.2 := by
  show (∃ k : G, k • y = x) ↔ _
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, rfl, rfl⟩
  · rintro ⟨k, h1, h2⟩; exact ⟨k, Prod.ext h1 h2⟩

theorem strong1 (H I : Subgroup G) : Strong (intersectionsByCoset H I) (orbitsOnPairs H I) := by
  refine strong_of_map _ _ (fun g : G => (((1 : G) : G ⧸ H), ((g : G) : G ⧸ I))) ?_ ?_ ?_
    (hubGood H I)
  · intro (g : G) (g' : G)
    rw [orbit_pair_iff]
    show (DoubleCoset.setoid (H : Set G) (I : Set G)) g g' ↔ _
    rw [DoubleCoset.rel_iff]
    simp only [smul_coset_eq]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a⁻¹, by simpa using ha, by simpa [mul_assoc] using hb⟩
    · rintro ⟨k, hk, hb⟩
      exact ⟨k⁻¹, by simpa using hk, _, hb, by simp [mul_assoc]⟩
  · rintro ⟨x1, x2⟩
    induction x1 using QuotientGroup.induction_on with | _ a => ?_
    induction x2 using QuotientGroup.induction_on with | _ b => ?_
    refine ⟨a⁻¹ * b, ?_⟩
    rw [orbit_pair_iff]
    refine ⟨a⁻¹, ?_, ?_⟩
    · rw [smul_coset_eq]; simp
    · rw [smul_coset_eq]; simp
  · intro (g : G)
    ext k
    show k ∈ H ⊓ conj g I ↔ k ∈ MulAction.stabilizer G (((1 : G) : G ⧸ H), ((g : G) : G ⧸ I))
    rw [MulAction.mem_stabilizer_iff, Prod.smul_mk, Prod.mk.injEq, smul_coset_eq, smul_coset_eq,
      Subgroup.mem_inf, mem_conj]
    simp

theorem strong2 (H I : Subgroup G) : Strong (intersectionsByCoset I H) (orbitsOnPairs H I) := by
  refine strong_of_map _ _ (fun g : G => (((g : G) : G ⧸ H), ((1 : G) : G ⧸ I))) ?_ ?_ ?_
    (hubGood H I)
  · intro (g : G) (g' : G)
    rw [orbit_pair_iff]
    show (DoubleCoset.setoid (I : Set G) (H : Set G)) g g' ↔ _
    rw [DoubleCoset.rel_iff]
    simp only [smul_coset_eq]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a⁻¹, by simpa [mul_assoc] using hb, by simpa using ha⟩
    · rintro ⟨k, hb, hk⟩
      exact ⟨k⁻¹, by simpa using hk, _, hb, by simp [mul_assoc]⟩
  · rintro ⟨x1, x2⟩
    induction x1 using QuotientGroup.induction_on with | _ a => ?_
    induction x2 using QuotientGroup.induction_on with | _ b => ?_
    refine ⟨b⁻¹ * a, ?_⟩
    rw [orbit_pair_iff]
    refine ⟨b⁻¹, ?_, ?_⟩
    · rw [smul_coset_eq]; simp
    · rw [smul_coset_eq]; simp
  · intro (g : G)
    ext k
    show k ∈ I ⊓ conj g H ↔ k ∈ MulAction.stabilizer G (((g : G) : G ⧸ H), ((1 : G) : G ⧸ I))
    rw [MulAction.mem_stabilizer_iff, Prod.smul_mk, Prod.mk.injEq, smul_coset_eq, smul_coset_eq,
      Subgroup.mem_inf, mem_conj]
    simp [and_comm]

theorem strong3 (H I : Subgroup G) : Strong (orbitsOnCosets H I) (orbitsOnPairs H I) := by
  refine strong_of_map _ _ (fun x : G ⧸ I => (((1 : G) : G ⧸ H), x)) ?_ ?_ ?_
    (hubGood H I)
  · intro (x : G ⧸ I) (y : G ⧸ I)
    rw [orbit_pair_iff]
    show (∃ h : H, h • y = x) ↔ _
    simp only [smul_coset_eq]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨(h : G), by simp, rfl⟩
    · rintro ⟨k, hk, hb⟩
      exact ⟨⟨k, by simpa using hk⟩, hb⟩
  · rintro ⟨x1, x2⟩
    induction x1 using QuotientGroup.induction_on with | _ a => ?_
    refine ⟨a⁻¹ • x2, ?_⟩
    rw [orbit_pair_iff]
    refine ⟨a⁻¹, ?_, rfl⟩
    rw [smul_coset_eq]; simp
  · intro (x : G ⧸ I)
    ext k
    show k ∈ (MulAction.stabilizer H x).map H.subtype ↔
      k ∈ MulAction.stabilizer G (((1 : G) : G ⧸ H), x)
    rw [MulAction.mem_stabilizer_iff, Prod.smul_mk, Prod.mk.injEq, smul_coset_eq, Subgroup.mem_map]
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨by simp, hh⟩
    · rintro ⟨hk, hx⟩
      exact ⟨⟨k, by simpa using hk⟩, hx, rfl⟩

theorem strong4 (H I : Subgroup G) : Strong (orbitsOnCosets I H) (orbitsOnPairs H I) := by
  refine strong_of_map _ _ (fun x : G ⧸ H => (x, ((1 : G) : G ⧸ I))) ?_ ?_ ?_
    (hubGood H I)
  · intro (x : G ⧸ H) (y : G ⧸ H)
    rw [orbit_pair_iff]
    show (∃ h : I, h • y = x) ↔ _
    simp only [smul_coset_eq]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨(h : G), rfl, by simp⟩
    · rintro ⟨k, hb, hk⟩
      exact ⟨⟨k, by simpa using hk⟩, hb⟩
  · rintro ⟨x1, x2⟩
    induction x2 using QuotientGroup.induction_on with | _ a => ?_
    refine ⟨a⁻¹ • x1, ?_⟩
    rw [orbit_pair_iff]
    refine ⟨a⁻¹, rfl, ?_⟩
    rw [smul_coset_eq]; simp
  · intro (x : G ⧸ H)
    ext k
    show k ∈ (MulAction.stabilizer I x).map I.subtype ↔
      k ∈ MulAction.stabilizer G (x, ((1 : G) : G ⧸ I))
    rw [MulAction.mem_stabilizer_iff, Prod.smul_mk, Prod.mk.injEq, smul_coset_eq, Subgroup.mem_map]
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨hh, by simp⟩
    · rintro ⟨hx, hk⟩
      exact ⟨⟨k, by simpa using hk⟩, hx, rfl⟩

theorem strong5 (H I : Subgroup G) : Strong (orbitsOnPairs H I) (orbitsOnPairs H I) :=
  (strong1 H I).symm.trans (strong1 H I)

theorem strongHub (H I : Subgroup G) (i : Fin 5) :
    Strong (withMultiplicity H I i) (orbitsOnPairs H I) := by
  fin_cases i
  · exact strong1 H I
  · exact strong2 H I
  · exact strong3 H I
  · exact strong4 H I
  · exact strong5 H I

theorem class_subsingleton (H I : Subgroup G) (hN : ∀ g : G, ∃ h ∈ H, conj g I = conj h I)
    (a b : Quotient (intersectionsByClass H I).rel) : a = b := by
  induction a using Quotient.inductionOn with | _ x => ?_
  induction b using Quotient.inductionOn with | _ y => ?_
  apply Quotient.sound
  obtain ⟨K, g, rfl⟩ := x
  obtain ⟨L, g', rfl⟩ := y
  obtain ⟨h, hh, e⟩ := hN g
  obtain ⟨h', hh', e'⟩ := hN g'
  have h1 : ∀ k ∈ H, ∀ x, k⁻¹ * x * k ∈ H ↔ x ∈ H := fun k hk x => by
    rw [H.mul_mem_cancel_right hk, H.mul_mem_cancel_left (H.inv_mem hk)]
  refine ⟨h' * h⁻¹, H.mul_mem hh' (H.inv_mem hh), ?_⟩
  show conj (h' * h⁻¹) (H ⊓ conj g I) = H ⊓ conj g' I
  rw [e, e']
  ext x
  simp only [mem_conj, Subgroup.mem_inf]
  rw [h1 _ (H.mul_mem hh' (H.inv_mem hh))]
  have e2 : h⁻¹ * ((h' * h⁻¹)⁻¹ * x * (h' * h⁻¹)) * h = h'⁻¹ * x * h' := by group
  rw [e2]

theorem conj_two (n : Equiv.Perm (Fin 4))
    (h : (n * Equiv.swap 0 1 * n⁻¹ = Equiv.swap 0 1 ∧ n * Equiv.swap 2 3 * n⁻¹ = Equiv.swap 2 3) ∨
      (n * Equiv.swap 0 1 * n⁻¹ = Equiv.swap 2 3 ∧ n * Equiv.swap 2 3 * n⁻¹ = Equiv.swap 0 1)) :
    conj n twoSwaps = twoSwaps := by
  unfold OMA.S_mo_497537_c2.conj OMA.S_mo_497537_c2.twoSwaps
  rw [MonoidHom.map_closure, Set.image_pair]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b]
  · rw [a, b, Set.pair_comm]

theorem norm_exists (a : Fin 4) :
    ∃ n : Equiv.Perm (Fin 4), n 3 = a ∧ conj n twoSwaps = twoSwaps := by
  match a with
  | 0 => exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by decide, conj_two _ (by decide)⟩
  | 1 => exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, conj_two _ (by decide)⟩
  | 2 => exact ⟨Equiv.swap 2 3, by decide, conj_two _ (by decide)⟩
  | 3 => exact ⟨1, by decide, conj_two _ (by decide)⟩

theorem mem_pS (x : Equiv.Perm (Fin 4)) : x ∈ pointStabilizer ↔ x 3 = 3 := by
  unfold OMA.S_mo_497537_c2.pointStabilizer
  rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]

theorem hN4 (g : Equiv.Perm (Fin 4)) :
    ∃ h ∈ pointStabilizer, conj g twoSwaps = conj h twoSwaps := by
  obtain ⟨n, hn, hc⟩ := norm_exists (g⁻¹ 3)
  refine ⟨g * n, ?_, ?_⟩
  · rw [mem_pS, Equiv.Perm.mul_apply, hn]; simp
  · rw [conj_mul, hc]

theorem I_pres (s : Equiv.Perm (Fin 4)) (hs : s ∈ twoSwaps) :
    ∀ a : Fin 4, (2 : Fin 4) ≤ s a ↔ 2 ≤ a := by
  unfold OMA.S_mo_497537_c2.twoSwaps at hs
  induction hs using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · decide
    · decide
  | one => intro a; simp
  | mul x y _ _ hx hy => intro a; rw [Equiv.Perm.mul_apply, hx, hy]
  | inv x _ hx => intro a; rw [← hx (x⁻¹ a)]; simp

theorem coset_ne :
    Quotient.mk (intersectionsByCoset pointStabilizer twoSwaps).rel (1 : Equiv.Perm (Fin 4)) ≠
      Quotient.mk (intersectionsByCoset pointStabilizer twoSwaps).rel (Equiv.swap 0 3) := by
  intro h
  have h1 : (DoubleCoset.setoid (pointStabilizer : Set (Equiv.Perm (Fin 4)))
      (twoSwaps : Set (Equiv.Perm (Fin 4)))) 1 (Equiv.swap 0 3) := Quotient.exact h
  rw [DoubleCoset.rel_iff] at h1
  obtain ⟨a, ha, b, hb, e⟩ := h1
  rw [mem_pS] at ha
  have hb' := (I_pres b⁻¹ (twoSwaps.inv_mem hb) 3).2 (by decide)
  have e2 : b⁻¹ = (Equiv.swap (0 : Fin 4) 3)⁻¹ * a := by rw [e]; group
  rw [e2, Equiv.Perm.mul_apply, ha] at hb'
  revert hb'
  decide

theorem class_ne :
    ∃ p q : Quotient (intersectionsByClass twoSwaps pointStabilizer).rel, p ≠ q := by
  refine ⟨Quotient.mk _ ⟨twoSwaps ⊓ conj 1 pointStabilizer, 1, rfl⟩,
    Quotient.mk _ ⟨twoSwaps ⊓ conj (Equiv.swap 0 3) pointStabilizer, Equiv.swap 0 3, rfl⟩, ?_⟩
  intro h
  obtain ⟨i, hi, e⟩ := Quotient.exact h
  have e' : conj i (twoSwaps ⊓ conj 1 pointStabilizer) =
      twoSwaps ⊓ conj (Equiv.swap 0 3) pointStabilizer := e
  have m1 : i * Equiv.swap 0 1 * i⁻¹ ∈ conj i (twoSwaps ⊓ conj 1 pointStabilizer) := by
    rw [mem_conj, Subgroup.mem_inf, mem_conj, mem_pS]
    have e3 : i⁻¹ * (i * Equiv.swap (0 : Fin 4) 1 * i⁻¹) * i = Equiv.swap 0 1 := by group
    rw [e3]
    refine ⟨?_, by decide⟩
    unfold OMA.S_mo_497537_c2.twoSwaps
    exact Subgroup.subset_closure (by simp)
  rw [e', Subgroup.mem_inf, mem_conj, mem_pS] at m1
  have m2 := m1.2
  simp only [Equiv.Perm.mul_apply] at m2
  have m3 : Equiv.swap (0 : Fin 4) 1 (i⁻¹ 0) = i⁻¹ 0 := by
    have : (Equiv.swap (0 : Fin 4) 3) 3 = 0 := by decide
    rw [this] at m2
    rw [Equiv.Perm.inv_eq_iff_eq, this, ← Equiv.Perm.eq_inv_iff_eq] at m2
    exact m2
  have m6 : ∀ c : Fin 4, Equiv.swap (0 : Fin 4) 1 c = c → 2 ≤ c := by decide
  have m7 := (I_pres i⁻¹ (twoSwaps.inv_mem hi) 0).1 (m6 _ m3)
  revert m7
  decide

end OMAW497

theorem OMA.solution : type_of% @OMA.S_mo_497537_c2.main := by
  refine ⟨?_, ?_⟩
  · intro G _ H I i j
    exact ((OMAW497.strongHub H I i).trans (OMAW497.strongHub H I j).symm).agree
  · intro j hj
    refine ⟨fun e => ?_⟩
    have sub : ∀ a b : Quotient (OMA.S_mo_497537_c2.withoutMultiplicity
        OMA.S_mo_497537_c2.pointStabilizer OMA.S_mo_497537_c2.twoSwaps 0).rel, a = b :=
      OMAW497.class_subsingleton _ _ OMAW497.hN4
    have sub2 : ∀ a b : Quotient (OMA.S_mo_497537_c2.withoutMultiplicity
        OMA.S_mo_497537_c2.pointStabilizer OMA.S_mo_497537_c2.twoSwaps j).rel, a = b := by
      intro a b
      have := sub (e.symm a) (e.symm b)
      exact e.symm.injective this
    have viaHub : ∀ i : Fin 5, OMA.S_mo_497537_c2.withoutMultiplicity
        OMA.S_mo_497537_c2.pointStabilizer OMA.S_mo_497537_c2.twoSwaps j =
        OMA.S_mo_497537_c2.withMultiplicity
        OMA.S_mo_497537_c2.pointStabilizer OMA.S_mo_497537_c2.twoSwaps i → False := by
      intro i hi
      rw [hi] at sub2
      obtain ⟨e1, -⟩ := (OMAW497.strongHub OMA.S_mo_497537_c2.pointStabilizer
        OMA.S_mo_497537_c2.twoSwaps 0).trans (OMAW497.strongHub
        OMA.S_mo_497537_c2.pointStabilizer OMA.S_mo_497537_c2.twoSwaps i).symm
      exact OMAW497.coset_ne (e1.injective (sub2 _ _))
    fin_cases j
    · exact hj rfl
    · obtain ⟨p, q, hpq⟩ := OMAW497.class_ne
      exact hpq (sub2 p q)
    · exact viaHub 2 rfl
    · exact viaHub 3 rfl
    · exact viaHub 4 rfl

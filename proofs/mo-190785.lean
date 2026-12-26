import OMAStatements.S_mo_190785
import Mathlib

namespace OMA_H_S

open OMA.S_mo_190785

universe u v

noncomputable def th {X : Type u} [PartialOrder X] [DecidableEq X] {p : X} (a b : X)
    (s : Chains p) (t : ℝ) : ℝ :=
  if a ∈ s.val then (if b ∈ s.val then t / 3 else (1 + t) / 3)
  else (if b ∈ s.val then 1 - t / 3 else 2 / 3)

lemma th_cont {X : Type u} [PartialOrder X] [DecidableEq X] {p : X} (a b : X) (s : Chains p) :
    Continuous (fun t : unitInterval => th a b s t) := by
  unfold th
  split_ifs <;> fun_prop

lemma const_of_int (f : unitInterval → ℝ) (hf : Continuous f)
    (h : ∀ x, ((f x : ℝ) : AddCircle (1:ℝ)) = 0) : f 0 = f 1 := by
  have hi : ∀ x, ∃ n : ℤ, (n:ℝ) = f x := by
    intro x
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).1 (h x)
    exact ⟨n, by simpa using hn⟩
  have key : ∀ x y : unitInterval, f x < f y → False := by
    intro x y hxy
    obtain ⟨n, hn⟩ := hi x
    obtain ⟨m, hm⟩ := hi y
    have hnm : n < m := by
      have : (n:ℝ) < m := by rw [hn, hm]; exact hxy
      exact_mod_cast this
    have h1 : (n:ℝ) + 1 ≤ m := by exact_mod_cast hnm
    have : (n:ℝ) + 1/2 ∈ Set.Icc (f x) (f y) := by
      constructor <;> linarith
    obtain ⟨z, hz⟩ := intermediate_value_univ x y hf this
    obtain ⟨k, hk⟩ := hi z
    have h2 : ((2 * k : ℤ) : ℝ) = ((2 * n + 1 : ℤ) : ℝ) := by
      push_cast; rw [hk, hz]; ring
    have h3 : 2 * k = 2 * n + 1 := by exact_mod_cast h2
    omega
  rcases lt_trichotomy (f 0) (f 1) with h1 | h1 | h1
  · exact (key _ _ h1).elim
  · exact h1
  · exact (key _ _ h1).elim

end OMA_H_S

open OMA.S_mo_190785 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_190785.main := by
  refine ⟨?_, ?_⟩
  · intro X _ p a b hpa hab
    classical
    let q : ℝ → AddCircle (1:ℝ) := fun x => (x : AddCircle (1:ℝ))
    let att : Chains p → Chains p → unitInterval := fun s t =>
      if q (th a b t 0) = q (th a b s 0) then 0 else 1
    have hq1 : q 1 = q 0 := by
      show ((1:ℝ) : AddCircle (1:ℝ)) = ((0:ℝ) : AddCircle (1:ℝ))
      rw [AddCircle.coe_period]; rfl
    have hatt : ∀ s t : Chains p, Face s t → q (th a b s (att s t)) = q (th a b t 0) := by
      intro s t ⟨x, hx, ht⟩
      by_cases h : q (th a b t 0) = q (th a b s 0)
      · simp only [att, if_pos h]
        exact h.symm
      · simp only [att, if_neg h]
        have hne : a ≠ b := hab.ne
        by_cases hxa : x = a
        · subst hxa
          have h1 : x ∉ t.val := fun hc => ((ht x).1 hc).2 rfl
          have h2 : b ∈ t.val ↔ b ∈ s.val := by
            rw [ht]; exact ⟨fun h => h.1, fun h => ⟨h, hne.symm⟩⟩
          by_cases hb : b ∈ s.val
          · exfalso
            apply h
            simp [th, h1, h2, hx, hb, hq1]
          · simp only [th, h1, h2, hx, hb, if_true, if_false]
            congr 1
            norm_num
        · by_cases hxb : x = b
          · subst hxb
            have h1 : x ∉ t.val := fun hc => ((ht x).1 hc).2 rfl
            have h2 : a ∈ t.val ↔ a ∈ s.val := by
              rw [ht]; exact ⟨fun h => h.1, fun h => ⟨h, hne⟩⟩
            by_cases ha : a ∈ s.val
            · simp only [th, h1, h2, hx, ha, if_true, if_false]
              congr 1
              norm_num
            · simp only [th, h1, h2, hx, ha, if_true, if_false]
              congr 1
              norm_num
          · exfalso
            apply h
            have h1 : a ∈ t.val ↔ a ∈ s.val := by
              rw [ht]; exact ⟨fun h => h.1, fun h => ⟨h, Ne.symm hxa⟩⟩
            have h2 : b ∈ t.val ↔ b ∈ s.val := by
              rw [ht]; exact ⟨fun h => h.1, fun h => ⟨h, Ne.symm hxb⟩⟩
            simp only [th, h1, h2]
    refine ⟨att, ?_, ?_, ?_, ?_⟩
    · intro s t
      simp only [att]
      split_ifs <;> simp
    · exact (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0, by simp⟩
    · intro s t _
      exact ⟨inferInstance, inferInstance⟩
    · intro hc
      let g0 : Pieces p → AddCircle (1:ℝ) := fun z => q (th a b z.1 z.2)
      have hg0 : ∀ x y, Attach att x y → g0 x = g0 y := by
        rintro x y ⟨s, t, hf, rfl, rfl⟩
        exact hatt s t hf
      have hg0c : Continuous g0 := by
        apply continuous_sigma
        intro s
        exact (AddCircle.continuous_mk' (1:ℝ)).comp (th_cont a b s)
      let g : C(Quot (Attach att), AddCircle (1:ℝ)) :=
        ⟨Quot.lift g0 hg0, continuous_quot_lift hg0 hg0c⟩
      obtain ⟨c, ⟨K⟩⟩ := id_nullhomotopic (Quot (Attach att))
      obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (g c)
      let H : C(unitInterval × Quot (Attach att), AddCircle (1:ℝ)) :=
        ⟨fun z => g (K (unitInterval.symm z.1, z.2)), g.continuous.comp
          (K.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
            continuous_snd))⟩
      have cov := AddCircle.isCoveringMap_coe (1:ℝ)
      have H0 : ∀ z, H (0, z) = ((ContinuousMap.const (Quot (Attach att)) r z : ℝ) : AddCircle (1:ℝ)) := by
        intro z
        show g (K (unitInterval.symm 0, z)) = (r : AddCircle (1:ℝ))
        rw [unitInterval.symm_zero, K.apply_one]
        exact hr.symm
      let L := cov.liftHomotopy H (ContinuousMap.const _ r) H0
      let G : Quot (Attach att) → ℝ := fun z => L (1, z)
      have hGc : Continuous G := L.continuous.comp (Continuous.prodMk_right 1)
      have hG : ∀ z, q (G z) = g z := by
        intro z
        have := congrFun (cov.liftHomotopy_lifts H (ContinuousMap.const _ r) H0) (1, z)
        refine this.trans ?_
        show g (K (unitInterval.symm 1, z)) = g z
        rw [unitInterval.symm_one, K.apply_zero]
        rfl
      have key : ∀ s : Chains p,
          G (Quot.mk _ ⟨s, 0⟩) - th a b s 0 = G (Quot.mk _ ⟨s, 1⟩) - th a b s 1 := by
        intro s
        have := const_of_int (fun u => G (Quot.mk (Attach att) ⟨s, u⟩) - th a b s u)
          ((hGc.comp (continuous_quot_mk.comp continuous_sigmaMk)).sub (th_cont a b s)) (by
            intro u
            have e := hG (Quot.mk (Attach att) ⟨s, u⟩)
            change q (G (Quot.mk (Attach att) ⟨s, u⟩)) = q (th a b s u) at e
            simp only [q] at e
            rw [AddCircle.coe_sub, e, sub_self])
        simpa using this
      have hpb : p < b := hpa.trans hab
      let A : Chains p := ⟨{a, b}, by
        constructor
        · intro x hx
          rcases Finset.mem_insert.1 hx with rfl | h
          · exact hpa
          · rw [Finset.mem_singleton.1 h]; exact hpb
        · intro x hx y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact Or.inl le_rfl
          · exact Or.inl hab.le
          · exact Or.inr hab.le
          · exact Or.inl le_rfl⟩
      let B : Chains p := ⟨{a}, by simp [hpa]⟩
      let C : Chains p := ⟨{b}, by simp [hpb]⟩
      let E : Chains p := ⟨∅, by simp⟩
      have hne : a ≠ b := hab.ne
      have f1 : Face A C := ⟨a, by simp [A], fun y => by
        simp only [A, C, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro rfl; exact ⟨Or.inr rfl, hne.symm⟩
        · rintro ⟨rfl | h, h'⟩
          · exact absurd rfl h'
          · exact h⟩
      have f2 : Face A B := ⟨b, by simp [A], fun y => by
        simp only [A, B, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro rfl; exact ⟨Or.inl rfl, hne⟩
        · rintro ⟨h | rfl, h'⟩
          · exact h
          · exact absurd rfl h'⟩
      have f3 : Face B E := ⟨a, by simp [B], fun y => by simp [B, E]⟩
      have f4 : Face C E := ⟨b, by simp [C], fun y => by simp [C, E]⟩
      have glue : ∀ s t, Face s t →
          G (Quot.mk (Attach att) ⟨s, att s t⟩) = G (Quot.mk (Attach att) ⟨t, 0⟩) := by
        intro s t h
        exact congrArg G (Quot.sound ⟨s, t, h, rfl, rfl⟩)
      have q13 : q (1/3) ≠ q 0 := by
        intro h
        obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).1 (h.trans rfl)
        have : ((3 * n : ℤ) : ℝ) = ((1:ℤ):ℝ) := by
          push_cast; simp at hn; rw [hn]; norm_num
        have : 3 * n = 1 := by exact_mod_cast this
        omega
      have q23 : q (2/3) ≠ q 0 := by
        intro h
        obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).1 (h.trans rfl)
        have : ((3 * n : ℤ) : ℝ) = ((2:ℤ):ℝ) := by
          push_cast; simp at hn; rw [hn]; norm_num
        have : 3 * n = 2 := by exact_mod_cast this
        omega
      have q231 : q (2/3) ≠ q (1/3) := by
        intro h
        apply q13
        have h' : q (2/3) - q (1/3) = 0 := sub_eq_zero.2 h
        simp only [q] at h' ⊢
        rw [← AddCircle.coe_sub] at h'
        norm_num at h' ⊢
        exact h'
      have tA : th a b A 0 = 0 := by simp [th, A]
      have tA1 : th a b A 1 = 1/3 := by simp [th, A]
      have tB : th a b B 0 = 1/3 := by simp [th, B, hne.symm]
      have tB1 : th a b B 1 = 2/3 := by simp [th, B, hne.symm]; norm_num
      have tC : th a b C 0 = 1 := by simp [th, C, hne]
      have tC1 : th a b C 1 = 2/3 := by simp [th, C, hne]; norm_num
      have tE : th a b E 0 = 2/3 := by simp [th, E]
      have a1 : att A C = 0 := by
        simp only [att, tA, tC]; exact if_pos hq1
      have a2 : att A B = 1 := by
        simp only [att, tA, tB]; exact if_neg q13
      have a3 : att B E = 1 := by
        simp only [att, tB, tE]; exact if_neg q231
      have a4 : att C E = 1 := by
        simp only [att, tC, tE, hq1]; exact if_neg q23
      have g1 := glue A C f1
      have g2 := glue A B f2
      have g3 := glue B E f3
      have g4 := glue C E f4
      rw [a1] at g1
      rw [a2] at g2
      rw [a3] at g3
      rw [a4] at g4
      have k1 := key A
      have k2 := key B
      have k3 := key C
      rw [tA, tA1] at k1
      rw [tB, tB1] at k2
      rw [tC, tC1] at k3
      linarith
  · intro J K _ R
    constructor
    · intro hc
      obtain ⟨c, ⟨H⟩⟩ := id_nullhomotopic (Quot R)
      refine ⟨c, fun j => ContinuousMap.curry ⟨fun z : K j × unitInterval =>
        H (z.2, Quot.mk R ⟨j, z.1⟩), H.continuous.comp (continuous_snd.prodMk
          (continuous_quot_mk.comp (continuous_sigmaMk.comp continuous_fst)))⟩, ?_, ?_, ?_⟩
      · intro j x
        exact H.apply_zero _
      · intro j x
        exact H.apply_one _
      · intro x y h t
        show H (t, Quot.mk R x) = H (t, Quot.mk R y)
        rw [Quot.sound h]
    · rintro ⟨c, h, h0, h1, hR⟩
      have hw : ∀ x y, R x y → h x.1 x.2 = h y.1 y.2 := fun x y r =>
        ContinuousMap.ext (hR x y r)
      let F : C(Quot R, C(unitInterval, Quot R)) :=
        ⟨Quot.lift (fun x => h x.1 x.2) hw,
          continuous_quot_lift hw (continuous_sigma fun j => (h j).continuous)⟩
      rw [contractible_iff_id_nullhomotopic]
      refine ⟨c, ⟨{ toFun := fun z => F z.2 z.1, continuous_toFun := ?_,
                    map_zero_left := ?_, map_one_left := ?_ }⟩⟩
      · exact ContinuousEval.continuous_eval.comp
          ((F.continuous.comp continuous_snd).prodMk continuous_fst)
      · intro z
        induction z using Quot.ind with
        | mk x => exact h0 x.1 x.2
      · intro z
        induction z using Quot.ind with
        | mk x => exact h1 x.1 x.2

import OMAStatements.S_mo_136829
import Mathlib

namespace OMA_H_S
open OMA.S_mo_136829

def g {n : ℕ} (i : Fin (n+1)) (s : ℂ) : U n :=
  ⟨Function.update (fun _ => 1) i s, fun a b ha hb => by
    have key : ∀ c, Function.update (fun _ => (1:ℂ)) i s c = 0 → c = i := by
      intro c hc
      by_contra h
      rw [Function.update_of_ne h] at hc
      exact one_ne_zero hc
    rw [key a ha, key b hb]⟩

lemma prod_g {n : ℕ} (i : Fin (n+1)) (s : ℂ) : ∏ k, (g i s).1 k = s := by
  simp [g, Finset.prod_update_of_mem]

lemma relOf {n : ℕ} (t t' : Fin (n+1) → ℂ) (k : Fin (n+1))
    (hz : ∀ i, t i = 0 ↔ t' i = 0) (hk : t k = 0 ∨ ∏ i, t i = ∏ i, t' i)
    (hp : ∏ i, t i = ∏ i, t' i) : ∃ σ : Fin (n+1) → ℂˣ, ∏ i, σ i = 1 ∧ t' = actBase σ t := by
  classical
  let τ : Fin (n+1) → ℂˣ := fun i => if h : t i = 0 then 1 else
    Units.mk0 (t' i / t i) (div_ne_zero (fun h' => h ((hz i).2 h')) h)
  have hτ : ∀ i, t i ≠ 0 → (τ i : ℂ) * t i = t' i := by
    intro i hi
    simp [τ, hi]
  by_cases h0 : t k = 0
  · let σ := Function.update τ k (∏ i ∈ Finset.univ \ {k}, τ i)⁻¹
    refine ⟨σ, ?_, ?_⟩
    · simp only [σ]
      rw [Finset.prod_update_of_mem (Finset.mem_univ k), inv_mul_cancel]
    · funext i
      unfold actBase
      by_cases hi : t i = 0
      · rw [hi, (hz i).1 hi, mul_zero]
      · have : i ≠ k := fun h => hi (h ▸ h0)
        simp only [σ, Function.update_of_ne this]
        exact (hτ i hi).symm
  · by_cases hall : ∀ i, t i ≠ 0
    · refine ⟨τ, ?_, funext fun i => (hτ i (hall i)).symm⟩
      apply Units.ext
      rw [Units.coe_prod, Units.val_one]
      have h1 : (∏ i, (τ i : ℂ)) * ∏ i, t i = 1 * ∏ i, t i := by
        rw [← Finset.prod_mul_distrib, one_mul, hp]
        exact Finset.prod_congr rfl fun i _ => hτ i (hall i)
      exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => hall i) h1
    · push Not at hall
      obtain ⟨m, hm⟩ := hall
      let σ := Function.update τ m (∏ i ∈ Finset.univ \ {m}, τ i)⁻¹
      refine ⟨σ, ?_, ?_⟩
      · simp only [σ]
        rw [Finset.prod_update_of_mem (Finset.mem_univ m), inv_mul_cancel]
      · funext i
        unfold actBase
        by_cases hi : t i = 0
        · rw [hi, (hz i).1 hi, mul_zero]
        · have : i ≠ m := fun h => hi (h ▸ hm)
          simp only [σ, Function.update_of_ne this]
          exact (hτ i hi).symm

lemma zinv {n : ℕ} {M : Type} (act : (Fin (n + 1) → ℂˣ) → M → M) (p : M → (Fin (n+1) → ℂ))
    (h : ∀ σ m, ∏ i, σ i = 1 → p (act σ m) = actBase σ (p m)) (a b : M)
    (e : Quot.mk (rel act) a = Quot.mk (rel act) b) : ∀ k, p a k = 0 ↔ p b k = 0 := by
  let r : Quot (rel act) → (Fin (n+1) → Prop) := Quot.lift (fun m k => p m k = 0) (by
    rintro x y ⟨σ, hσ, rfl⟩
    funext k
    simp [h σ x hσ, actBase])
  intro k
  exact Iff.of_eq (congrFun (congrArg r e) k)

lemma relU {n : ℕ} (t t' : U n) (hz : ∀ i, t.1 i = 0 ↔ t'.1 i = 0)
    (hp : ∏ i, t.1 i = ∏ i, t'.1 i) : Quot.mk (rel (actU (n := n))) t = Quot.mk _ t' := by
  obtain ⟨σ, h1, h2⟩ := relOf t.1 t'.1 0 hz (Or.inr hp) hp
  exact Quot.sound ⟨σ, h1, Subtype.ext h2⟩

lemma gz {n : ℕ} (i k : Fin (n+1)) (s : ℂ) : (g i s).1 k = 0 ↔ k = i ∧ s = 0 := by
  by_cases h : k = i
  · subst h; simp [g]
  · simp [g, h]

lemma toG {n : ℕ} (i : Fin (n+1)) (t : U n) (ht : ∀ j, j ≠ i → t.1 j ≠ 0) :
    Quot.mk (rel (actU (n := n))) t = Quot.mk _ (g i (∏ k, t.1 k)) := by
  apply relU
  · intro k
    rw [gz, Finset.prod_eq_zero_iff]
    constructor
    · intro hk
      have : k = i := by_contra fun h => ht k h hk
      exact ⟨this, k, Finset.mem_univ _, hk⟩
    · rintro ⟨rfl, a, _, ha⟩
      have : a = k := by_contra fun h => ht a h ha
      exact this ▸ ha
  · rw [prod_g]

lemma exV {n : ℕ} (t : U n) : ∃ i, ∀ j, j ≠ i → t.1 j ≠ 0 := by
  by_cases h : ∃ i, t.1 i = 0
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, fun j hj h0 => hj (t.2 j i h0 hi)⟩
  · exact ⟨0, fun j _ h0 => h ⟨j, h0⟩⟩

end OMA_H_S

open OMA.S_mo_136829 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_136829.main := by
  intro n
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ t hσ h
    have h1 : ∀ i, t.1 i ≠ 0 → σ i = 1 := by
      intro i hi
      have := congrFun (congrArg Subtype.val h) i
      simp only [actU, actBase] at this
      exact Units.ext ((mul_eq_right₀ hi).1 this)
    obtain ⟨k, hk⟩ := exV t
    funext i
    by_cases hi : i = k
    · subst hi
      rw [Finset.prod_eq_single i (fun j _ hj => h1 j (hk j hj)) (by simp)] at hσ
      exact hσ
    · exact h1 i (hk i hi)
  · let q : Quot (rel (actU (n := n))) → ℂ := Quot.lift (fun t => ∏ i, t.1 i) (by
      rintro x y ⟨σ, hσ, rfl⟩
      have : ∏ i, (σ i : ℂ) = 1 := by
        rw [← Units.coe_prod, hσ, Units.val_one]
      simp [actU, actBase, Finset.prod_mul_distrib, this])
    have hq : ∀ t : U n, q (Quot.mk _ t) = ∏ i, t.1 i := fun _ => rfl
    have hg : ∀ i s, q (Quot.mk _ (g i s)) = s := fun i s => by rw [hq, prod_g]
    have gc : ∀ i : Fin (n+1), Continuous (g (n := n) i) := fun i => by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun k => ?_
      by_cases h : k = i
      · subst h
        simp only [Function.update_self]
        exact continuous_id
      · simp only [Function.update_of_ne h]
        exact continuous_const
    have qc : Continuous q := continuous_quot_lift _
      (continuous_finsetProd _ fun i _ => (continuous_apply i).comp continuous_subtype_val)
    refine ⟨q, hq, fun s => ⟨Quot.mk (rel (actU (n := n))) (g 0 s), hg 0 s⟩, ?_, ?_, ?_⟩
    · intro x
      induction x using Quot.ind with
      | _ t =>
      obtain ⟨i, hi⟩ := exV t
      let V : Set (U n) := {t | ∀ j, j ≠ i → t.1 j ≠ 0}
      have Vo : IsOpen V := by
        have : V = ⋂ j, {t : U n | j ≠ i → t.1 j ≠ 0} := by
          ext; simp [V]
        rw [this]
        refine isOpen_iInter_of_finite fun j => ?_
        by_cases h : j = i
        · simp [h]
        · simp only [ne_eq, h, not_false_eq_true, true_implies]
          exact isOpen_ne.preimage ((continuous_apply j).comp continuous_subtype_val)
      have W : IsOpen (Quot.mk (rel (actU (n := n))) '' V) := by
        rw [← isQuotientMap_quot_mk.isOpen_preimage]
        have : Quot.mk (rel (actU (n := n))) ⁻¹' (Quot.mk (rel (actU (n := n))) '' V) = V := by
          ext u
          constructor
          · rintro ⟨v, hv, e⟩ j hj h0
            have := zinv (actU (n := n)) Subtype.val (fun _ _ _ => rfl) v u e j
            exact hv j hj (this.2 h0)
          · exact fun h => ⟨u, h, rfl⟩
        rw [this]; exact Vo
      let e : OpenPartialHomeomorph (Quot (rel (actU (n := n)))) ℂ :=
        { toFun := q
          invFun := fun s => Quot.mk _ (g i s)
          source := Quot.mk (rel (actU (n := n))) '' V
          target := Set.univ
          map_source' := fun _ _ => trivial
          map_target' := fun s _ => ⟨g i s, fun j hj h0 => hj ((gz i j s).1 h0).1, rfl⟩
          left_inv' := by
            rintro _ ⟨v, hv, rfl⟩
            exact (toG i v hv).symm
          right_inv' := fun s _ => hg i s
          open_source := W
          open_target := isOpen_univ
          continuousOn_toFun := qc.continuousOn
          continuousOn_invFun := (continuous_quot_mk.comp (gc i)).continuousOn }
      exact ⟨e, ⟨t, hi, rfl⟩, rfl⟩
    · intro s hs
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨?_⟩, ⟨⟨Quot.mk (rel (actU (n := n))) (g 0 s), hg 0 s⟩⟩⟩
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      apply Subtype.ext
      change q a = s at ha
      change q b = s at hb
      induction a using Quot.ind with
      | _ a =>
      induction b using Quot.ind with
      | _ b =>
      rw [hq] at ha hb
      have nz : ∀ u : U n, ∏ i, u.1 i = s → ∀ i, u.1 i ≠ 0 := fun u hu i h0 =>
        hs (hu ▸ Finset.prod_eq_zero (Finset.mem_univ i) h0)
      exact relU a b (fun i => iff_of_false (nz a ha i) (nz b hb i)) (ha.trans hb.symm)
    · have : Function.Bijective (fun i : Fin (n+1) => (⟨Quot.mk _ (g i 0), hg i 0⟩ : q ⁻¹' {0})) := by
        constructor
        · intro i j h
          have := zinv (actU (n := n)) Subtype.val (fun _ _ _ => rfl) _ _ (congrArg Subtype.val h) i
          exact ((gz j i 0).1 (this.1 ((gz i i 0).2 ⟨rfl, rfl⟩))).1
        · rintro ⟨a, ha⟩
          change q a = 0 at ha
          induction a using Quot.ind with
          | _ a =>
          obtain ⟨i, hi⟩ := exV a
          refine ⟨i, Subtype.ext ?_⟩
          rw [hq] at ha
          have := toG i a hi
          rw [ha] at this
          exact this.symm
      rw [← Nat.card_congr (Equiv.ofBijective _ this), Nat.card_fin]
  · let T := {z : Quot (rel (actBase (n := n))) // ∃ t, z = Quot.mk _ t ∧ ∏ i, t i = 0}
    let ind : Finset (Fin (n+1)) → (Fin (n+1) → ℂ) := fun Z i => if i ∈ Z then 0 else 1
    have hind : ∀ Z : Finset (Fin (n+1)), Z.Nonempty → ∏ i, ind Z i = 0 := by
      rintro Z ⟨a, ha⟩
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ind, ha])
    let f : {Z : Finset (Fin (n+1)) // Z ∈ Finset.univ.powerset.erase ∅} → T := fun Z =>
      ⟨Quot.mk _ (ind Z.1), _, rfl, hind _ (Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 Z.2).1)⟩
    have : Function.Bijective f := by
      constructor
      · intro a b h
        apply Subtype.ext
        ext i
        have := zinv (actBase (n := n)) id (fun _ _ _ => rfl) _ _ (congrArg Subtype.val h) i
        simpa [ind] using this
      · rintro ⟨z, t, rfl, ht⟩
        obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.1 ht
        let Z := Finset.univ.filter fun i => t i = 0
        have hZ : Z.Nonempty := ⟨k, by simp [Z, hk]⟩
        refine ⟨⟨Z, Finset.mem_erase.2 ⟨hZ.ne_empty, by simp⟩⟩, Subtype.ext ?_⟩
        have hz : ∀ i, ind Z i = 0 ↔ t i = 0 := by
          intro i; simp [ind, Z]
        have hp := (hind Z hZ).trans ht.symm
        obtain ⟨σ, h1, h2⟩ := relOf (ind Z) t k hz (Or.inr hp) hp
        exact Quot.sound ⟨σ, h1, h2⟩
    change Nat.card T = _
    rw [← Nat.card_congr (Equiv.ofBijective f this), Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_erase_of_mem (by simp), Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
  · intro hn M _ act p s _ sc hp hs hps q hq hsep
    have gc : ∀ i : Fin (n+1), Continuous (g (n := n) i) := fun i => by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun k => ?_
      by_cases h : k = i
      · subst h
        simp only [Function.update_self]
        exact continuous_id
      · simp only [Function.update_of_ne h]
        exact continuous_const
    let i : Fin (n+1) := 0
    let j : Fin (n+1) := ⟨1, by omega⟩
    have hij : i ≠ j := by
      intro h
      exact absurd (congrArg Fin.val h) (by simp [i, j])
    let x : Fin (n+1) → ℂ → Quot (rel act) := fun a e => Quot.mk _ (s (g a e))
    have xc : ∀ a, Continuous (x a) := fun a => continuous_quot_mk.comp (sc.comp (gc a))
    have h0 : ∀ a, q (x a 0) = 0 := by
      intro a
      simp only [x, hq, hps, prod_g]
    have ne : x i 0 ≠ x j 0 := by
      intro h
      have := zinv act p hp _ _ h i
      rw [hps, hps] at this
      exact hij ((gz j i 0).1 (this.1 ((gz i i 0).2 ⟨rfl, rfl⟩))).1
    obtain ⟨A, B, hA, hB, ha, hb, hd⟩ := hsep _ _ ((h0 i).trans (h0 j).symm) ne
    have ev : ∀ᶠ e in nhdsWithin (0:ℂ) {0}ᶜ, x i e ∈ A ∧ x j e ∈ B :=
      nhdsWithin_le_nhds (Filter.inter_mem ((xc i).continuousAt.preimage_mem_nhds (hA.mem_nhds ha))
        ((xc j).continuousAt.preimage_mem_nhds (hB.mem_nhds hb)))
    obtain ⟨e, ⟨e1, e2⟩, e0⟩ := (ev.and self_mem_nhdsWithin).exists
    have e0' : e ≠ 0 := e0
    have hz : ∀ k, (g i e).1 k = 0 ↔ (g j e).1 k = 0 := by
      intro k; simp [gz, e0']
    have hpp : ∏ k, (g i e).1 k = ∏ k, (g j e).1 k := by rw [prod_g, prod_g]
    obtain ⟨σ, h1, h2⟩ := relOf _ _ 0 hz (Or.inr hpp) hpp
    have : x i e = x j e := by
      have h3 : actU σ (g i e) = g j e := Subtype.ext h2.symm
      exact Quot.sound ⟨σ, h1, by rw [← h3, hs σ _ h1]⟩
    exact Set.disjoint_left.1 hd e1 (this ▸ e2)

import OMAStatements.S_mo_492915_c2
import Mathlib

namespace MO492915

open CategoryTheory CategoryTheory.Limits OMA.S_mo_492915_c2

/-- a finite dimensional algebra whose only idempotents are `0`, `1` is local -/
lemma local_of_idem (k R : Type) [Field k] [Ring R] [Algebra k R] [Module.Finite k R] [Nontrivial R]
    (h : ∀ p : R, p * p = p → p = 0 ∨ p = 1) : IsLocalRing R := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  let S := Algebra.adjoin k {a}
  letI : CommRing S := Algebra.adjoinCommRingOfComm k (by rintro x rfl y rfl; rfl)
  have : Module.Finite k S := inferInstanceAs (Module.Finite k (Subalgebra.toSubmodule S))
  have : IsArtinianRing S := IsArtinianRing.of_finite k S
  let b : S := ⟨a, Algebra.subset_adjoin rfl⟩
  obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd b (1 : S)
  simp only [smul_eq_mul, mul_one, Nat.succ_eq_add_one] at hy
  have h1 : ∀ m, b ^ n = b ^ (n + m) * y ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc b ^ n = b ^ n * b ^ m * y ^ m := by rw [← pow_add]; exact ih
        _ = (b ^ (n + 1) * y) * b ^ m * y ^ m := by rw [hy]
        _ = _ := by ring
  have h2 := h1 n
  have he : (b ^ n * y ^ n) * (b ^ n * y ^ n) = b ^ n * y ^ n := by
    calc _ = (b ^ (n + n) * y ^ n) * y ^ n := by ring
      _ = _ := by rw [← h2]
  have hc : ∀ s : S, a * (s : R) = s * a := fun s => congrArg Subtype.val (mul_comm b s)
  rcases h ((b ^ n * y ^ n : S) : R) (congrArg Subtype.val he) with h0 | h0
  · right
    have h3 : b ^ n * y ^ n = 0 := Subtype.ext h0
    have h4 : b ^ n = 0 := by
      rw [h2, pow_add, mul_assoc, h3, mul_zero]
    have h5 : a ^ n = 0 := congrArg Subtype.val h4
    exact IsNilpotent.isUnit_one_sub ⟨n, h5⟩
  · left
    have h3 : b ^ n * y ^ n = 1 := Subtype.ext h0
    have h4 : b * y = 1 := by
      calc b * y = (b ^ n * y ^ n) * (b * y) := by rw [h3, one_mul]
        _ = (b ^ (n + 1) * y) * y ^ n := by ring
        _ = 1 := by rw [hy, h3]
    have h5 : a * (y : R) = 1 := congrArg Subtype.val h4
    exact ⟨⟨a, y, h5, by rw [← hc, h5]⟩, rfl⟩

variable {k : Type} [Field k] {C : Type 1} [Category.{0} C] [Preadditive C] [Linear k C]

/-- a concrete finite direct sum decomposition into objects with local endomorphism ring -/
def Dec (X : C) : Prop := ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (Y : J → C) (i : ∀ j, Y j ⟶ X)
  (p : ∀ j, X ⟶ Y j), (∀ j, IsLocalRing (End (Y j))) ∧ (∀ j, i j ≫ p j = 𝟙 _) ∧
    (∀ j l, j ≠ l → i j ≫ p l = 0) ∧ ∑ j, p j ≫ i j = 𝟙 X

omit [Linear k C] in
lemma dec_sum {X Y Z : C} (i : Y ⟶ X) (e : X ⟶ Y) (i' : Z ⟶ X) (e' : X ⟶ Z) (h : i ≫ e = 𝟙 Y)
    (h' : i' ≫ e' = 𝟙 Z) (o : i ≫ e' = 0) (o' : i' ≫ e = 0) (t : e ≫ i + e' ≫ i' = 𝟙 X)
    (hY : Dec Y) (hZ : Dec Z) : Dec X := by
  obtain ⟨J, _, _, A, a, b, hl, h1, h0, hs⟩ := hY
  obtain ⟨J', _, _, A', a', b', hl', h1', h0', hs'⟩ := hZ
  refine ⟨J ⊕ J', inferInstance, inferInstance, Sum.elim A A',
    fun j => match j with | .inl j => a j ≫ i | .inr j => a' j ≫ i',
    fun j => match j with | .inl j => e ≫ b j | .inr j => e' ≫ b' j, ?_, ?_, ?_, ?_⟩
  · rintro (j | j)
    · exact hl j
    · exact hl' j
  · rintro (j | j)
    · change (a j ≫ i) ≫ e ≫ b j = 𝟙 (A j)
      rw [Category.assoc, reassoc_of% h, h1]
    · change (a' j ≫ i') ≫ e' ≫ b' j = 𝟙 (A' j)
      rw [Category.assoc, reassoc_of% h', h1']
  · rintro (j | j) (l | l) hjl
    · change (a j ≫ i) ≫ e ≫ b l = 0
      rw [Category.assoc, reassoc_of% h, h0 j l (fun hh => hjl (by rw [hh]))]
    · change (a j ≫ i) ≫ e' ≫ b' l = 0
      rw [Category.assoc, reassoc_of% o]; simp
    · change (a' j ≫ i') ≫ e ≫ b l = 0
      rw [Category.assoc, reassoc_of% o']; simp
    · change (a' j ≫ i') ≫ e' ≫ b' l = 0
      rw [Category.assoc, reassoc_of% h', h0' j l (fun hh => hjl (by rw [hh]))]
  · rw [Fintype.sum_sum_type]
    change ∑ j, (e ≫ b j) ≫ a j ≫ i + ∑ j, (e' ≫ b' j) ≫ a' j ≫ i' = 𝟙 X
    have s1 : ∑ j, (e ≫ b j) ≫ a j ≫ i = e ≫ i := by
      calc _ = e ≫ (∑ j, b j ≫ a j) ≫ i := by
            rw [Preadditive.sum_comp, Preadditive.comp_sum]; simp
        _ = _ := by rw [hs]; simp
    have s2 : ∑ j, (e' ≫ b' j) ≫ a' j ≫ i' = e' ≫ i' := by
      calc _ = e' ≫ (∑ j, b' j ≫ a' j) ≫ i' := by
            rw [Preadditive.sum_comp, Preadditive.comp_sum]; simp
        _ = _ := by rw [hs']; simp
    rw [s1, s2, t]

/-- a proper summand has a smaller endomorphism algebra -/
lemma finrank_lt (hf : ∀ X : C, Module.Finite k (X ⟶ X)) {X Y : C} (i : Y ⟶ X) (e : X ⟶ Y)
    (h : i ≫ e = 𝟙 Y) (hne : e ≫ i ≠ 𝟙 X) :
    Module.finrank k (Y ⟶ Y) < Module.finrank k (X ⟶ X) := by
  have := hf X
  have := hf Y
  let φ : (Y ⟶ Y) →ₗ[k] (X ⟶ X) := (Linear.rightComp k X i).comp (Linear.leftComp k Y e)
  have hφ : ∀ f, φ f = (e ≫ f) ≫ i := fun f => rfl
  have inj : Function.Injective φ := by
    intro f g hfg
    have : i ≫ φ f ≫ e = i ≫ φ g ≫ e := by rw [hfg]
    simpa [hφ, h, reassoc_of% h] using this
  rw [← LinearMap.finrank_range_of_inj inj]
  apply Submodule.finrank_lt
  intro htop
  obtain ⟨f, hf'⟩ := (LinearMap.range_eq_top.1 htop) (𝟙 X)
  apply hne
  calc e ≫ i = (e ≫ i) ≫ φ f := by rw [hf', Category.comp_id]
    _ = φ f := by rw [hφ]; simp [reassoc_of% h]
    _ = 𝟙 X := hf'

lemma nontriv {X : C} (hX : ¬ IsZero X) : Nontrivial (End X) :=
  ⟨⟨𝟙 X, 0, fun h => hX ((IsZero.iff_id_eq_zero X).2 h)⟩⟩

lemma loc (hf : ∀ X : C, Module.Finite k (X ⟶ X)) {X : C} (hX : ¬ IsZero X)
    (h : ∀ p : X ⟶ X, p ≫ p = p → p = 0 ∨ p = 𝟙 X) : IsLocalRing (End X) := by
  have := nontriv hX
  have : Module.Finite k (End X) := hf X
  exact local_of_idem k (End X) fun p hp => h p hp

lemma dec [IsIdempotentComplete C] (hf : ∀ X : C, Module.Finite k (X ⟶ X)) :
    ∀ (n : ℕ) (X : C), Module.finrank k (X ⟶ X) < n → Dec X := by
  intro n
  induction n with
  | zero => intro X h; omega
  | succ n ih =>
    intro X hn
    by_cases hX : IsZero X
    · exact ⟨Empty, inferInstance, inferInstance, fun j => j.elim, fun j => j.elim, fun j => j.elim,
        fun j => j.elim, fun j => j.elim, fun j => j.elim, hX.eq_of_src _ _⟩
    by_cases h : ∀ p : X ⟶ X, p ≫ p = p → p = 0 ∨ p = 𝟙 X
    · exact ⟨Unit, inferInstance, inferInstance, fun _ => X, fun _ => 𝟙 X, fun _ => 𝟙 X,
        fun _ => loc hf hX h, fun _ => by simp, fun j l hjl => (hjl rfl).elim, by simp⟩
    push Not at h
    obtain ⟨p, hp, hp0, hp1⟩ := h
    obtain ⟨Y, i, e, h1, h2⟩ := IsIdempotentComplete.idempotents_split X p hp
    obtain ⟨Z, i', e', h1', h2'⟩ := IsIdempotentComplete.idempotents_split X (𝟙 X - p) (by simp [hp])
    have o : i ≫ e' = 0 := by
      have : i ≫ e' = (i ≫ e) ≫ i ≫ (e' ≫ i') ≫ e' := by simp [h1, h1']
      rw [this, h2']
      have : (i ≫ e) ≫ i ≫ (𝟙 X - p) ≫ e' = i ≫ (p ≫ (𝟙 X - p)) ≫ e' := by rw [← h2]; simp
      rw [this]; simp [hp]
    have o' : i' ≫ e = 0 := by
      have : i' ≫ e = (i' ≫ e') ≫ i' ≫ (e ≫ i) ≫ e := by simp [h1, h1']
      rw [this, h2]
      have : (i' ≫ e') ≫ i' ≫ p ≫ e = i' ≫ ((𝟙 X - p) ≫ p) ≫ e := by rw [← h2']; simp
      rw [this]; simp [hp]
    refine dec_sum i e i' e' h1 h1' o o' (by rw [h2, h2']; simp) (ih Y ?_) (ih Z ?_)
    · have := finrank_lt hf i e h1 (by rw [h2]; exact hp1)
      omega
    · have := finrank_lt hf i' e' h1' (by rw [h2']; simpa using hp0)
      omega

end MO492915

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_492915_c2.main := by
  intro k _ C _ _ _ _ _ hf
  refine ⟨fun X => ?_, fun X => ⟨fun h => ⟨fun h0 => ?_, fun p hp => ?_⟩, fun h => MO492915.loc hf h.1 h.2⟩⟩
  · obtain ⟨J, _, _, Y, i, p, hl, h1, h0, hs⟩ := MO492915.dec hf _ X (Nat.lt_succ_self _)
    let φ := (Fintype.equivFin J).symm
    refine ⟨Fintype.card J, fun j => Y (φ j), fun j => hl _, ⟨⟨biproduct.lift fun j => p (φ j),
      biproduct.desc fun j => i (φ j), ?_, ?_⟩⟩⟩
    · rw [biproduct.lift_desc, ← hs]
      exact φ.sum_comp fun j => p j ≫ i j
    · ext a b
      by_cases hab : a = b
      · subst hab; simp [h1]
      · have : φ a ≠ φ b := fun hh => hab (φ.injective hh)
        have h2 := h0 _ _ this.symm
        rw [Category.id_comp, biproduct.ι_π_ne _ (Ne.symm hab)]
        simpa using h2
  · exact h.toNontrivial.exists_pair_ne.elim fun a ⟨b, hab⟩ => hab (h0.eq_of_src a b)
  · have hp' : ∀ q : End X, q * q = q → IsUnit q → q = 1 := by
      intro q hq hu
      exact hu.mul_left_cancel (by rw [hq, mul_one])
    let q : End X := p
    have hadd : q + (1 - q) = 1 := add_sub_cancel _ _
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hadd with hu | hu
    · right; exact hp' p hp hu
    · left
      have hpp : q * q = q := hp
      have h1 := hp' (1 - q) (by rw [mul_sub, mul_one, sub_mul, one_mul, hpp]; simp) hu
      have h2 : q = 0 := by simpa using h1
      exact h2

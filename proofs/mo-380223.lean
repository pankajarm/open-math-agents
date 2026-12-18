import OMAStatements.S_mo_380223

open scoped BigOperators
open OMA.S_mo_380223

namespace OMA.P_mo_380223

private lemma form_apply {α : Type} [Fintype α] (v : α → ℂ) :
    form α v = ∑ i : α, v i * v i := by
  simp [form, QuadraticMap.weightedSumSquares_apply]

private lemma generator_mul_self {α : Type} [Fintype α] [DecidableEq α] (i : α) :
    generator i * generator i = 1 := by
  unfold generator
  rw [CliffordAlgebra.ι_sq_scalar, form_apply]
  have hsum : ∑ j : α, (Pi.single (M := fun _ => ℂ) i (1 : ℂ) j) *
      (Pi.single (M := fun _ => ℂ) i (1 : ℂ) j) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, map_one]

private lemma relations_generator {α : Type} [Fintype α] [DecidableEq α] :
    Relations (fun i : α => generator i) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [generator_mul_self, if_pos rfl]
    norm_num
  · rw [if_neg hij]
    unfold generator
    rw [CliffordAlgebra.ι_mul_ι_add_swap]
    have hpolar : QuadraticMap.polar (form α) (Pi.single (M := fun _ => ℂ) i (1 : ℂ))
        (Pi.single (M := fun _ => ℂ) j (1 : ℂ)) = 0 := by
      unfold QuadraticMap.polar
      simp only [form_apply, Pi.add_apply]
      have h1 : ∀ k : α,
          (Pi.single (M := fun _ => ℂ) i (1 : ℂ) k + Pi.single (M := fun _ => ℂ) j (1 : ℂ) k) *
          (Pi.single (M := fun _ => ℂ) i (1 : ℂ) k + Pi.single (M := fun _ => ℂ) j (1 : ℂ) k) =
          Pi.single (M := fun _ => ℂ) i (1 : ℂ) k * Pi.single (M := fun _ => ℂ) i (1 : ℂ) k +
          Pi.single (M := fun _ => ℂ) j (1 : ℂ) k * Pi.single (M := fun _ => ℂ) j (1 : ℂ) k := by
        intro k
        by_cases hki : k = i
        · subst hki; rw [Pi.single_eq_same, Pi.single_eq_of_ne hij]; ring
        · by_cases hkj : k = j
          · subst hkj; rw [Pi.single_eq_same, Pi.single_eq_of_ne hki]; ring
          · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
      simp_rw [h1, Finset.sum_add_distrib]
      ring
    rw [hpolar, map_zero]

private lemma existsUnique_lift {α A : Type} [Fintype α] [DecidableEq α]
    [Ring A] [Algebra ℂ A] (g : α → A) (hg : Relations g) :
    ∃! F : CliffordAlgebra (form α) →ₐ[ℂ] A, ∀ i, F (generator i) = g i := by
  let f : (α → ℂ) →ₗ[ℂ] A :=
    { toFun := fun v => ∑ i : α, v i • g i
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  have hcond : ∀ v : α → ℂ, f v * f v = algebraMap ℂ A (form α v) := by
    intro v
    have h2 : (2 : ℂ) • (f v * f v) = (2 : ℂ) • algebraMap ℂ A (form α v) := by
      have hdouble : (2 : ℂ) • (f v * f v) = f v * f v + f v * f v := by
        rw [two_smul]
      rw [hdouble]
      change (∑ i : α, v i • g i) * (∑ j : α, v j • g j) +
          (∑ i : α, v i • g i) * (∑ j : α, v j • g j) = _
      simp_rw [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      conv_lhs => arg 1; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      have hinner : ∀ i : α,
          (∑ j : α, (v j * v i) • (g j * g i)) + (∑ j : α, (v i * v j) • (g i * g j)) =
          (2 : ℂ) • ((v i * v i) • (1 : A)) := by
        intro i
        rw [← Finset.sum_add_distrib]
        rw [Finset.sum_eq_single i]
        · rw [← smul_add, hg i i, if_pos rfl]
          rw [show (2 : A) = (2 : ℂ) • (1 : A) by rw [two_smul, one_add_one_eq_two], smul_comm]
        · intro j _ hji
          rw [mul_comm (v j) (v i), ← smul_add, hg j i, if_neg hji, smul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [Finset.sum_congr rfl fun i _ => hinner i, ← Finset.smul_sum, form_apply, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.algebraMap_eq_smul_one]
    have hinv := congrArg (fun x : A => ((2 : ℂ)⁻¹) • x) h2
    simp only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] at hinv
    exact hinv
  let F : CliffordAlgebra (form α) →ₐ[ℂ] A := CliffordAlgebra.lift (form α) ⟨f, hcond⟩
  refine ⟨F, ?_, ?_⟩
  · intro i
    change CliffordAlgebra.lift (form α) ⟨f, hcond⟩ (CliffordAlgebra.ι (form α) (Pi.single i 1)) = g i
    rw [CliffordAlgebra.lift_ι_apply]
    change ∑ j : α, (Pi.single (M := fun _ => ℂ) i (1 : ℂ) j) • g j = g i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro G hG
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    have hv : v = ∑ i : α, v i • Pi.single (M := fun _ => ℂ) i (1 : ℂ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul]
    congr 1
    change G (generator i) = F (generator i)
    rw [hG i]
    symm
    change CliffordAlgebra.lift (form α) ⟨f, hcond⟩ (CliffordAlgebra.ι (form α) (Pi.single i 1)) = g i
    rw [CliffordAlgebra.lift_ι_apply]
    change ∑ j : α, (Pi.single (M := fun _ => ℂ) i (1 : ℂ) j) • g j = g i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma mul_word_mem_span {n : ℕ} (i : Fin n) (l : List (Fin n))
    (hl : l.Pairwise (· < ·)) :
    generator i * word l ∈
      Submodule.span ℂ (Set.range fun l' : {l' : List (Fin n) // l'.Pairwise (· < ·) ∧ ∀ b ∈ l', b = i ∨ b ∈ l} =>
        word l'.val) := by
  induction l with
  | nil =>
    have hmem : word [i] ∈ Set.range (fun l' : {l' : List (Fin n) // l'.Pairwise (· < ·) ∧ ∀ b ∈ l', b = i ∨ b ∈ ([] : List (Fin n))} =>
        word l'.val) :=
      ⟨⟨[i], List.pairwise_singleton _ _, fun b hb => by simp at hb; exact Or.inl hb⟩, rfl⟩
    have heq : generator i * word ([] : List (Fin n)) = word [i] := by simp [word]
    rw [heq]
    exact Submodule.subset_span hmem
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    obtain ⟨ha_lt, ht_pw⟩ := hl
    rcases lt_trichotomy i a with hlt | rfl | hgt
    · have hpw : (i :: a :: t).Pairwise (· < ·) := by
        rw [List.pairwise_cons]
        refine ⟨fun b hb => ?_, List.pairwise_cons.mpr ⟨ha_lt, ht_pw⟩⟩
        rcases List.mem_cons.mp hb with rfl | hbt
        · exact hlt
        · exact hlt.trans (ha_lt b hbt)
      have hmem : word (i :: a :: t) ∈ Set.range
          (fun l' : {l' : List (Fin n) // l'.Pairwise (· < ·) ∧ ∀ b ∈ l', b = i ∨ b ∈ (a :: t)} =>
            word l'.val) :=
        ⟨⟨i :: a :: t, hpw, fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hbt
          · exact Or.inl rfl
          · exact Or.inr hbt⟩, rfl⟩
      have heq : generator i * word (a :: t) = word (i :: a :: t) := by simp [word]
      rw [heq]
      exact Submodule.subset_span hmem
    · have heq : generator i * word (i :: t) = word t := by
        simp only [word, List.map_cons, List.prod_cons, ← mul_assoc, generator_mul_self, one_mul]
      rw [heq]
      exact Submodule.subset_span ⟨⟨t, ht_pw, fun b hb => Or.inr (List.mem_cons_of_mem i hb)⟩, rfl⟩
    · have hswap : generator i * generator a = -(generator a * generator i) := by
        have hrel := relations_generator (α := Fin n) i a
        rw [if_neg hgt.ne'] at hrel
        exact eq_neg_of_add_eq_zero_left hrel
      have heq : generator i * word (a :: t) = -(generator a * (generator i * word t)) := by
        simp only [word, List.map_cons, List.prod_cons, ← mul_assoc, hswap, neg_mul]
      rw [heq]
      apply Submodule.neg_mem
      have hih := ih ht_pw
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by rw [mul_add]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx => by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c hx) hih
      rintro _ ⟨⟨l', hl'_pw, hl'_sub⟩, rfl⟩
      have hpw' : (a :: l').Pairwise (· < ·) := by
        rw [List.pairwise_cons]
        refine ⟨fun b hb => ?_, hl'_pw⟩
        rcases hl'_sub b hb with rfl | hbt
        · exact hgt
        · exact ha_lt b hbt
      have hword : generator a * word l' = word (a :: l') := by simp [word]
      rw [hword]
      exact Submodule.subset_span ⟨⟨a :: l', hpw', fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hbl'
        · exact Or.inr (List.mem_cons_self ..)
        · rcases hl'_sub b hbl' with rfl | hbt
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem a hbt)⟩, rfl⟩

private lemma span_words_eq_top (n : ℕ) :
    Submodule.span ℂ (Set.range fun l : {l : List (Fin n) // l.Pairwise (· < ·)} => word l.val) = ⊤ := by
  let S := Submodule.span ℂ (Set.range fun l : {l : List (Fin n) // l.Pairwise (· < ·)} => word l.val)
  have h1 : (1 : CliffordAlgebra (form (Fin n))) ∈ S :=
    Submodule.subset_span ⟨⟨[], List.Pairwise.nil⟩, by simp [word]⟩
  have hmul_gen : ∀ (i : Fin n) (x : CliffordAlgebra (form (Fin n))), x ∈ S → generator i * x ∈ S := by
    intro i x hx
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [mul_add]; exact Submodule.add_mem S ha hb)
      (fun c a _ ha => by rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem S c ha) hx
    rintro _ ⟨⟨l, hl⟩, rfl⟩
    have hsub := mul_word_mem_span i l hl
    refine Submodule.span_mono ?_ hsub
    rintro _ ⟨⟨l', hl', _⟩, rfl⟩
    exact ⟨⟨l', hl'⟩, rfl⟩
  have hmul_ι : ∀ (v : Fin n → ℂ) (x : CliffordAlgebra (form (Fin n))), x ∈ S →
      CliffordAlgebra.ι (form (Fin n)) v * x ∈ S := by
    intro v x hx
    have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℂ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, Finset.sum_mul]
    refine Submodule.sum_mem S fun i _ => ?_
    rw [map_smul, Algebra.smul_mul_assoc]
    exact Submodule.smul_mem S (v i) (hmul_gen i x hx)
  -- Show S is closed under multiplication on the right by CliffordAlgebra.induction?
  -- Better: show ∀ y, (∀ x ∈ S, y * x ∈ S) by CliffordAlgebra.induction!
  have hall : ∀ y : CliffordAlgebra (form (Fin n)), ∀ x ∈ S, y * x ∈ S := by
    intro y
    induction y using CliffordAlgebra.induction with
    | algebraMap r =>
      intro x hx
      rw [Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul]
      exact Submodule.smul_mem S r hx
    | ι v => exact hmul_ι v
    | mul a b iha ihb =>
      intro x hx
      rw [mul_assoc]
      exact iha (b * x) (ihb x hx)
    | add a b iha ihb =>
      intro x hx
      rw [add_mul]
      exact Submodule.add_mem S (iha x hx) (ihb x hx)
  rw [eq_top_iff]
  intro y _
  simpa using hall y 1 h1

private lemma sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> simp [sign]

private lemma sign_mul_self (b : Bool) : sign b * sign b = 1 := by
  cases b <;> simp [sign]

private lemma flip_self {n : ℕ} (j : Fin n) (s : Fin n → Bool) :
    S_mo_380223.flip j (S_mo_380223.flip j s) = s := by
  ext k
  by_cases hkj : k = j
  · subst hkj; simp [S_mo_380223.flip, Function.update_self]
  · simp [S_mo_380223.flip, Function.update_of_ne hkj]

private lemma flip_comm {n : ℕ} {i j : Fin n} (hij : i ≠ j) (s : Fin n → Bool) :
    S_mo_380223.flip i (S_mo_380223.flip j s) = S_mo_380223.flip j (S_mo_380223.flip i s) := by
  ext k
  by_cases hki : k = i
  · subst hki; simp [S_mo_380223.flip, Function.update_self, Function.update_of_ne hij]
  · by_cases hkj : k = j
    · subst hkj; simp [S_mo_380223.flip, Function.update_self, Function.update_of_ne (Ne.symm hij)]
    · simp [S_mo_380223.flip, Function.update_of_ne hki, Function.update_of_ne hkj]

private lemma prod_sign_flip_lt {n : ℕ} {i j : Fin n} (hij : i < j) (s : Fin n → Bool) :
    (∏ k ∈ Finset.univ.filter (· < j), sign (S_mo_380223.flip i s k)) =
      -(∏ k ∈ Finset.univ.filter (· < j), sign (s k)) := by
  have hi_mem : i ∈ Finset.univ.filter (· < j) := by simp [hij]
  rw [← Finset.mul_prod_erase _ _ hi_mem, ← Finset.mul_prod_erase _ _ hi_mem]
  have hrest : ∏ k ∈ (Finset.univ.filter (· < j)).erase i, sign (S_mo_380223.flip i s k) =
      ∏ k ∈ (Finset.univ.filter (· < j)).erase i, sign (s k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    rw [S_mo_380223.flip, Function.update_of_ne hki]
  rw [hrest, S_mo_380223.flip, Function.update_self, sign_not, neg_mul]

private lemma prod_sign_flip_ge {n : ℕ} {i j : Fin n} (hij : j ≤ i) (s : Fin n → Bool) :
    (∏ k ∈ Finset.univ.filter (· < j), sign (S_mo_380223.flip i s k)) =
      ∏ k ∈ Finset.univ.filter (· < j), sign (s k) := by
  refine Finset.prod_congr rfl fun k hk => ?_
  have hkj : k < j := (Finset.mem_filter.mp hk).2
  have hki : k ≠ i := ne_of_lt (lt_of_lt_of_le hkj hij)
  rw [S_mo_380223.flip, Function.update_of_ne hki]

private lemma pauli_mul_apply {n : ℕ} (i j : Fin n) (y₁ y₂ : Bool) (f : SpinSpace n) (s : Fin n → Bool) :
    (pauliString i y₁ * pauliString j y₂) f s =
      (∏ k ∈ Finset.univ.filter (· < i), sign (s k)) *
        (if y₁ then -Complex.I * sign (s i) else 1) *
        ((∏ k ∈ Finset.univ.filter (· < j), sign (S_mo_380223.flip i s k)) *
          (if y₂ then -Complex.I * sign (S_mo_380223.flip i s j) else 1) *
          f (S_mo_380223.flip j (S_mo_380223.flip i s))) := rfl

private lemma relations_pauliString (n : ℕ) :
    Relations (fun p : Fin n × Bool => pauliString p.1 p.2) := by
  rintro ⟨i, y₁⟩ ⟨j, y₂⟩
  apply LinearMap.ext
  intro f
  funext s
  simp only [LinearMap.add_apply, Pi.add_apply, pauli_mul_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne : (i, y₁) ≠ (j, y₂) := fun h => hij.ne (congrArg Prod.fst h)
    rw [if_neg hne]
    simp only [LinearMap.zero_apply, Pi.zero_apply]
    rw [prod_sign_flip_lt hij s, prod_sign_flip_ge hij.le s, flip_comm hij.ne s]
    have hfj : S_mo_380223.flip i s j = s j := by rw [S_mo_380223.flip, Function.update_of_ne hij.ne']
    have hfi : S_mo_380223.flip j s i = s i := by rw [S_mo_380223.flip, Function.update_of_ne hij.ne]
    rw [hfj, hfi]
    ring
  · by_cases hy : y₁ = y₂
    · subst hy
      rw [if_pos rfl]
      have h2f : ((2 : Module.End ℂ (SpinSpace n)) f) s = (2 : ℂ) * f s := by
        rw [show (2 : Module.End ℂ (SpinSpace n)) = (1 : Module.End ℂ (SpinSpace n)) + 1 by norm_num]
        simp [two_mul]
      rw [h2f]
      rw [prod_sign_flip_ge le_rfl s, flip_self]
      have hfi : S_mo_380223.flip i s i = !s i := by simp [S_mo_380223.flip]
      rw [hfi, sign_not]
      have hprod_sq : (∏ k ∈ Finset.univ.filter (· < i), sign (s k)) *
          (∏ k ∈ Finset.univ.filter (· < i), sign (s k)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        simp [sign_mul_self]
      cases y₁
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
        calc (∏ k ∈ Finset.univ.filter (· < i), sign (s k)) *
              ((∏ k ∈ Finset.univ.filter (· < i), sign (s k)) * f s) +
            (∏ k ∈ Finset.univ.filter (· < i), sign (s k)) *
              ((∏ k ∈ Finset.univ.filter (· < i), sign (s k)) * f s)
            = 2 * ((∏ k ∈ Finset.univ.filter (· < i), sign (s k)) *
                (∏ k ∈ Finset.univ.filter (· < i), sign (s k))) * f s := by ring
          _ = 2 * f s := by rw [hprod_sq, mul_one]
      · simp only [↓reduceIte]
        have hI : (-Complex.I * sign (s i)) * (-Complex.I * -sign (s i)) = 1 := by
          calc (-Complex.I * sign (s i)) * (-Complex.I * -sign (s i))
              = -(Complex.I * Complex.I) * (sign (s i) * sign (s i)) := by ring
            _ = 1 := by rw [Complex.I_mul_I, sign_mul_self]; ring
        calc (∏ k ∈ Finset.univ.filter (· < i), sign (s k)) * (-Complex.I * sign (s i)) *
              ((∏ k ∈ Finset.univ.filter (· < i), sign (s k)) * (-Complex.I * -sign (s i)) * f s) +
            (∏ k ∈ Finset.univ.filter (· < i), sign (s k)) * (-Complex.I * sign (s i)) *
              ((∏ k ∈ Finset.univ.filter (· < i), sign (s k)) * (-Complex.I * -sign (s i)) * f s)
            = 2 * ((∏ k ∈ Finset.univ.filter (· < i), sign (s k)) *
                (∏ k ∈ Finset.univ.filter (· < i), sign (s k))) *
              ((-Complex.I * sign (s i)) * (-Complex.I * -sign (s i))) * f s := by ring
          _ = 2 * f s := by rw [hprod_sq, hI, mul_one, mul_one]
    · have hne : (i, y₁) ≠ (i, y₂) := fun h => hy (congrArg Prod.snd h)
      rw [if_neg hne]
      simp only [LinearMap.zero_apply, Pi.zero_apply]
      rw [prod_sign_flip_ge le_rfl s, flip_self]
      have hfi : S_mo_380223.flip i s i = !s i := by simp [S_mo_380223.flip]
      rw [hfi, sign_not]
      cases y₁ <;> cases y₂
      · exact absurd rfl hy
      · simp; ring
      · simp; ring
      · exact absurd rfl hy
  · have hne : (i, y₁) ≠ (j, y₂) := fun h => hji.ne' (congrArg Prod.fst h)
    rw [if_neg hne]
    simp only [LinearMap.zero_apply, Pi.zero_apply]
    rw [prod_sign_flip_ge hji.le s, prod_sign_flip_lt hji s, flip_comm hji.ne' s]
    have hfj : S_mo_380223.flip i s j = s j := by rw [S_mo_380223.flip, Function.update_of_ne hji.ne]
    have hfi : S_mo_380223.flip j s i = s i := by rw [S_mo_380223.flip, Function.update_of_ne hji.ne']
    rw [hfj, hfi]
    ring

end OMA.P_mo_380223

theorem OMA.solution : type_of% @OMA.S_mo_380223.main := by
  constructor
  · intro n
    refine ⟨OMA.P_mo_380223.relations_generator,
      fun A _ _ g hg => OMA.P_mo_380223.existsUnique_lift g hg,
      OMA.P_mo_380223.span_words_eq_top n, ?_⟩
    intro i j k
    have hrel_jk := OMA.P_mo_380223.relations_generator (α := Fin n) j k
    have hrel_ik := OMA.P_mo_380223.relations_generator (α := Fin n) i k
    have hcomm : (generator i * generator j) * generator k - generator k * (generator i * generator j) =
        generator i * (generator j * generator k + generator k * generator j) -
        (generator i * generator k + generator k * generator i) * generator j := by
      noncomm_ring
    rw [hcomm, hrel_jk, hrel_ik]
    split_ifs <;> simp [two_smul] <;> noncomm_ring
  · intro n
    refine ⟨OMA.P_mo_380223.existsUnique_lift (fun p : Fin n × Bool => pauliString p.1 p.2)
      (OMA.P_mo_380223.relations_pauliString n), ?_, ?_⟩
    · intro j f s
      rw [OMA.P_mo_380223.pauli_mul_apply]
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      rw [OMA.P_mo_380223.prod_sign_flip_ge le_rfl s, OMA.P_mo_380223.flip_self]
      have hfj : S_mo_380223.flip j s j = !s j := by simp [S_mo_380223.flip]
      rw [hfj, OMA.P_mo_380223.sign_not]
      have hprod_sq : (∏ k ∈ Finset.univ.filter (· < j), sign (s k)) *
          (∏ k ∈ Finset.univ.filter (· < j), sign (s k)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        simp [OMA.P_mo_380223.sign_mul_self]
      calc -Complex.I * ((∏ k ∈ Finset.univ.filter (· < j), sign (s k)) *
            ((∏ k ∈ Finset.univ.filter (· < j), sign (s k)) * (-Complex.I * -sign (s j)) * f s))
          = -(Complex.I * Complex.I) *
              ((∏ k ∈ Finset.univ.filter (· < j), sign (s k)) *
               (∏ k ∈ Finset.univ.filter (· < j), sign (s k))) * (sign (s j) * f s) := by ring
        _ = sign (s j) * f s := by rw [Complex.I_mul_I, hprod_sq]; ring
    · intro i j hij f s
      have hlt : i < j := by exact Fin.mk_lt_mk.mpr (by omega)
      rw [OMA.P_mo_380223.pauli_mul_apply]
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      rw [OMA.P_mo_380223.prod_sign_flip_lt hlt s]
      have hfilter : Finset.univ.filter (· < j) = insert i (Finset.univ.filter (· < i)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def]
        omega
      have hi_not : i ∉ Finset.univ.filter (· < i) := by simp
      rw [hfilter, Finset.prod_insert hi_not]
      have hprod_sq : (∏ k ∈ Finset.univ.filter (· < i), sign (s k)) *
          (∏ k ∈ Finset.univ.filter (· < i), sign (s k)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        simp [OMA.P_mo_380223.sign_mul_self]
      calc -Complex.I * ((∏ k ∈ Finset.univ.filter (· < i), sign (s k)) * (-Complex.I * sign (s i)) *
            (-(sign (s i) * ∏ k ∈ Finset.univ.filter (· < i), sign (s k)) *
              f (S_mo_380223.flip j (S_mo_380223.flip i s))))
          = -(Complex.I * Complex.I) * (sign (s i) * sign (s i)) *
              ((∏ k ∈ Finset.univ.filter (· < i), sign (s k)) *
               (∏ k ∈ Finset.univ.filter (· < i), sign (s k))) *
              f (S_mo_380223.flip j (S_mo_380223.flip i s)) := by ring
        _ = f (S_mo_380223.flip j (S_mo_380223.flip i s)) := by
            rw [Complex.I_mul_I, OMA.P_mo_380223.sign_mul_self, hprod_sq]; ring

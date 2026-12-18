import OMAStatements.S_mo_509980

namespace OMA.S_mo_509980

open Submodule

private lemma finrank_A {s φ : Sizes} {R : Type} [AddCommGroup R] [Module ℂ R]
    {A : ℕ → Submodule ℂ R}
    (hA : ∀ n, Nonempty ((A n) ≃ₗ[ℂ] (BasisIx s φ n → ℂ))) (n : ℕ) :
    Module.finrank ℂ (A n) = hilbert s φ n := by
  obtain ⟨e⟩ := hA n
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rfl

private lemma finite_A {s φ : Sizes} {R : Type} [AddCommGroup R] [Module ℂ R]
    {A : ℕ → Submodule ℂ R}
    (hA : ∀ n, Nonempty ((A n) ≃ₗ[ℂ] (BasisIx s φ n → ℂ))) (n : ℕ) :
    Module.Finite ℂ (A n) := by
  obtain ⟨e⟩ := hA n
  exact Module.Finite.equiv e.symm

private lemma finite_normalWords {d : ℕ} (o : OrderData d) (n : ℕ) :
    Finite (NormalWords o n) := by
  let f : NormalWords o n → (Fin n → Fin d) :=
    fun w i => w.val.get ⟨i.val, by have := w.property.1; have := i.isLt; omega⟩
  have hfinj : Function.Injective f := by
    intro w₁ w₂ h
    apply Subtype.ext
    apply List.ext_get (w₁.property.1.trans w₂.property.1.symm)
    intro i h₁ h₂
    have hi := congrFun h ⟨i, by have := w₁.property.1; omega⟩
    exact hi
  exact Finite.of_injective f hfinj

private lemma word_mem {R : Type} [AddCommGroup R] [Module ℂ R] {d : ℕ}
    {A : ℕ → Submodule ℂ R} {P : Product R} (hP : Graded P A)
    {g : Fin d → R} (hg : ∀ x, g x ∈ A 1) :
    ∀ w : List (Fin d), word P g w ∈ A w.length
  | [] => hP.1
  | x :: w => by
    have h1 : P.mul 1 w.length (g x) (word P g w) ∈ A (1 + w.length) :=
      hP.2.1 1 w.length (g x) (hg x) (word P g w) (word_mem hP hg w)
    have hlen : 1 + w.length = (x :: w).length := by simp [Nat.add_comm]
    rw [← hlen]
    exact h1

private lemma word_append {R : Type} [AddCommGroup R] [Module ℂ R] {d : ℕ}
    {A : ℕ → Submodule ℂ R} {P : Product R} (hP : Graded P A)
    {g : Fin d → R} (hg : ∀ x, g x ∈ A 1) :
    ∀ (u v : List (Fin d)),
      word P g (u ++ v) = P.mul u.length v.length (word P g u) (word P g v)
  | [], v => by
    simp only [List.nil_append, List.length_nil, word]
    exact (hP.2.2.1 v.length (word P g v) (word_mem hP hg v)).1.symm
  | x :: u, v => by
    simp only [List.cons_append, word, List.length_cons, List.length_append]
    rw [word_append hP hg u v]
    have hassoc := hP.2.2.2 1 u.length v.length (g x) (hg x)
      (word P g u) (word_mem hP hg u) (word P g v) (word_mem hP hg v)
    have h1 : 1 + u.length = u.length + 1 := Nat.add_comm 1 u.length
    rw [← h1]
    exact hassoc.symm

private lemma word_mem_span_normal {R : Type} [AddCommGroup R] [Module ℂ R] {d : ℕ}
    {A : ℕ → Submodule ℂ R} {P : Product R} (hP : Graded P A)
    {g : Fin d → R} (hg : ∀ x, g x ∈ A 1) {o : OrderData d} (hQ : Quadratic P g o) :
    ∀ (k : ℕ) (w : List (Fin d)), o.rank w ≤ k →
      word P g w ∈ span ℂ (Set.range (evalNormal P g o w.length)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro w hwk
    by_cases hnorm : Normal o w
    · exact subset_span ⟨⟨w, rfl, hnorm⟩, rfl⟩
    · unfold Normal at hnorm
      push Not at hnorm
      obtain ⟨a, b, x, y, hw_eq, hnot⟩ := hnorm
      let L : R →ₗ[ℂ] R :=
        (P.mul a.length (2 + b.length) (word P g a)).comp
          (LinearMap.flip (P.mul 2 b.length) (word P g b))
      have hL_eval : ∀ v : List (Fin d), v.length = 2 →
          L (word P g v) = word P g (a ++ v ++ b) := by
        intro v hv
        dsimp [L]
        rw [← hv, ← word_append hP hg v b, ← List.length_append,
          ← word_append hP hg a (v ++ b), List.append_assoc]
      have hxy_mem := hQ x y hnot
      have hL_mem : L (word P g [x, y]) ∈
          Submodule.map L (span ℂ (word P g '' {v | v.length = 2 ∧ Normal o v ∧ o.rank v < o.rank [x, y]})) :=
        Submodule.mem_map_of_mem hxy_mem
      rw [hL_eval [x, y] rfl, ← hw_eq, Submodule.map_span] at hL_mem
      have hle : span ℂ (L '' (word P g '' {v | v.length = 2 ∧ Normal o v ∧ o.rank v < o.rank [x, y]})) ≤
          span ℂ (Set.range (evalNormal P g o w.length)) := by
        rw [Submodule.span_le]
        rintro _ ⟨_, ⟨v, ⟨hvlen, _, hvrank⟩, rfl⟩, rfl⟩
        rw [hL_eval v hvlen]
        have hlen_eq : (a ++ v ++ b).length = w.length := by
          rw [hw_eq]; simp [hvlen]; omega
        have hrank_lt : o.rank (a ++ v ++ b) < o.rank w := by
          rw [hw_eq]
          exact o.compat a b v [x, y] (by simp [hvlen]) hvrank
        have hmem := ih (o.rank (a ++ v ++ b)) (lt_of_lt_of_le hrank_lt hwk) (a ++ v ++ b) le_rfl
        rw [hlen_eq] at hmem
        exact hmem
      exact hle hL_mem

private lemma span_normal_eq_span_all {R : Type} [AddCommGroup R] [Module ℂ R] {d : ℕ}
    {A : ℕ → Submodule ℂ R} {P : Product R} (hP : Graded P A)
    {g : Fin d → R} (hg : ∀ x, g x ∈ A 1) {o : OrderData d} (hQ : Quadratic P g o) (n : ℕ) :
    span ℂ (Set.range (evalNormal P g o n)) = span ℂ (word P g '' {w | w.length = n}) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact subset_span ⟨w.val, w.property.1, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨w, rfl, rfl⟩
    exact word_mem_span_normal hP hg hQ (o.rank w) w le_rfl

end OMA.S_mo_509980

theorem OMA.solution : type_of% @OMA.S_mo_509980.main := by
  open OMA.S_mo_509980 Submodule in
  intro s φ R _ _ A hA P hP
  refine ⟨?_, ?_⟩
  · -- Part 1: PBW criterion
    intro d g hg o
    constructor
    · rintro ⟨hQ, hPBW⟩
      refine ⟨hQ, ?_, ?_⟩
      · intro n
        rw [← span_normal_eq_span_all hP hg hQ n]
        exact (hPBW n).2
      · intro n
        have := finite_normalWords o n
        have := finite_A hA n
        let v : NormalWords o n → A n :=
          fun w => ⟨evalNormal P g o n w, by
            have h := word_mem hP hg w.val
            rw [w.property.1] at h
            exact h⟩
        have hv_ind : LinearIndependent ℂ v :=
          LinearIndependent.of_comp (A n).subtype (hPBW n).1
        have hv_span : ⊤ ≤ span ℂ (Set.range v) := by
          intro x _
          have hx : (x : R) ∈ span ℂ (Set.range (evalNormal P g o n)) := by
            rw [(hPBW n).2]; exact x.2
          have hmap : Submodule.map (A n).subtype (span ℂ (Set.range v)) =
              span ℂ (Set.range (evalNormal P g o n)) := by
            rw [Submodule.map_span, ← Set.range_comp]
            rfl
          rw [← hmap] at hx
          obtain ⟨y, hy, hyx⟩ := hx
          have : y = x := Subtype.ext hyx
          rwa [← this]
        let b : Module.Basis (NormalWords o n) ℂ (A n) := Module.Basis.mk hv_ind hv_span
        have hcard : Nat.card (NormalWords o n) = Module.finrank ℂ (A n) := by
          rw [Module.finrank_eq_nat_card_basis b]
        rw [hcard, finrank_A hA n]
    · rintro ⟨hQ, hGen, hCard⟩
      refine ⟨hQ, ?_⟩
      intro n
      have hspan : span ℂ (Set.range (evalNormal P g o n)) = A n := by
        rw [span_normal_eq_span_all hP hg hQ n, hGen n]
      refine ⟨?_, hspan⟩
      have := finite_normalWords o n
      let : Fintype (NormalWords o n) := Fintype.ofFinite (NormalWords o n)
      have := finite_A hA n
      let v : NormalWords o n → A n :=
        fun w => ⟨evalNormal P g o n w, by
          have h := word_mem hP hg w.val
          rw [w.property.1] at h
          exact h⟩
      have hv_span : ⊤ ≤ span ℂ (Set.range v) := by
        intro x _
        have hx : (x : R) ∈ span ℂ (Set.range (evalNormal P g o n)) := by
          rw [hspan]; exact x.2
        have hmap : Submodule.map (A n).subtype (span ℂ (Set.range v)) =
            span ℂ (Set.range (evalNormal P g o n)) := by
          rw [Submodule.map_span, ← Set.range_comp]
          rfl
        rw [← hmap] at hx
        obtain ⟨y, hy, hyx⟩ := hx
        have : y = x := Subtype.ext hyx
        rwa [← this]
      have hcard_eq : Fintype.card (NormalWords o n) = Module.finrank ℂ (A n) := by
        rw [← Nat.card_eq_fintype_card, hCard n, finrank_A hA n]
      have hv_ind : LinearIndependent ℂ v :=
        linearIndependent_of_top_le_span_of_card_eq_finrank hv_span hcard_eq
      have hcomp : (A n).subtype ∘ v = evalNormal P g o n := rfl
      rw [← hcomp]
      exact hv_ind.map' (A n).subtype (Submodule.ker_subtype (A n))
  · -- Part 2: Cut product obstruction
    intro t ht hhilb
    have hcoeff_unit : ∀ i, coeff t i 0 = 1 ∧ coeff t 0 i = 1 := by
      intro i; simp [coeff]
    have hcoeff_assoc : ∀ i j k,
        coeff t i j * coeff t (i + j) k = coeff t j k * coeff t i (j + k) := by
      intro i j k
      unfold coeff
      split_ifs <;> first | (norm_num; done) | omega
    have hcut_mul : ∀ i j, (cut P t).mul i j = coeff t i j • P.mul i j := by
      intro i j
      by_cases h : i = 0 ∨ j = 0 ∨ i + j ≤ t <;> simp [cut, coeff, h]
    have hcut_graded : Graded (cut P t) A := by
      refine ⟨hP.1, ?_, ?_, ?_⟩
      · intro i j x hx y hy
        dsimp only [cut]
        split_ifs
        · exact hP.2.1 i j x hx y hy
        · simp
      · intro i x hx
        simp only [cut, true_or, or_true, ↓reduceIte]
        exact hP.2.2.1 i x hx
      · intro i j k x hx y hy z hz
        simp only [hcut_mul, LinearMap.smul_apply, map_smul, smul_smul]
        rw [hP.2.2.2 i j k x hx y hy z hz, hcoeff_assoc i j k]
    have hcut_le : ∀ i j, i + j ≤ t → (cut P t).mul i j = P.mul i j := by
      intro i j hij
      simp [cut, hij]
    have hcut_quad : ∀ (d : ℕ) (g : Fin d → R) (o : OrderData d),
        Quadratic (cut P t) g o ↔ Quadratic P g o := by
      intro d g o
      have hword2 : ∀ v : List (Fin d), v.length = 2 → word (cut P t) g v = word P g v := by
        intro v hv
        match v, hv with
        | [x, y], _ =>
          simp only [word, List.length_cons, List.length_nil, zero_add]
          rw [hcut_le 1 1 (by omega), hcut_le 1 0 (by omega)]
          rfl
      have himg : ∀ x y : Fin d,
          word (cut P t) g '' {v | v.length = 2 ∧ Normal o v ∧ o.rank v < o.rank [x, y]} =
          word P g '' {v | v.length = 2 ∧ Normal o v ∧ o.rank v < o.rank [x, y]} := by
        intro x y
        ext r
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact ⟨v, hv, (hword2 v hv.1).symm⟩
        · rintro ⟨v, hv, rfl⟩
          exact ⟨v, hv, hword2 v hv.1⟩
      unfold Quadratic
      constructor
      · intro h x y hnot
        rw [← hword2 [x, y] rfl, ← himg x y]
        exact h x y hnot
      · intro h x y hnot
        rw [hword2 [x, y] rfl, himg x y]
        exact h x y hnot
    refine ⟨hcoeff_unit, hcoeff_assoc, hcut_mul, hcut_graded, rfl, hcut_le, hcut_quad, ?_⟩
    intro d g
    have hword_zero : ∀ w : List (Fin d), w.length = t + 1 → word (cut P t) g w = 0 := by
      intro w hw
      match w, hw with
      | x :: w', hw' =>
        simp only [List.length_cons] at hw'
        have hlen : w'.length = t := by omega
        simp only [word, hlen, cut]
        have hcond : ¬(1 = 0 ∨ t = 0 ∨ 1 + t ≤ t) := by omega
        rw [if_neg hcond]
        simp
    have hA_ne_bot : A (t + 1) ≠ ⊥ := by
      intro hbot
      have hfr := finrank_A hA (t + 1)
      rw [hbot, finrank_bot] at hfr
      omega
    constructor
    · intro hGen
      have h1 := hGen (t + 1)
      have hbot : span ℂ (word (cut P t) g '' {w | w.length = t + 1}) = ⊥ := by
        rw [eq_bot_iff, Submodule.span_le]
        rintro _ ⟨w, hw, rfl⟩
        rw [hword_zero w hw]
        exact Submodule.zero_mem _
      rw [hbot] at h1
      exact hA_ne_bot h1.symm
    · intro o hPBW
      have h1 := (hPBW.2 (t + 1)).2
      have hbot : span ℂ (Set.range (evalNormal (cut P t) g o (t + 1))) = ⊥ := by
        rw [eq_bot_iff, Submodule.span_le]
        rintro _ ⟨w, rfl⟩
        rw [evalNormal, hword_zero w.val w.property.1]
        exact Submodule.zero_mem _
      rw [hbot] at h1
      exact hA_ne_bot h1.symm

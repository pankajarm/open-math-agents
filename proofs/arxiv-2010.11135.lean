import OMAStatements.S_arxiv_2010_11135
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_2010_11135 Relation
variable {n p : ℕ}

lemma sum_upd {k : ℕ} (f : Fin k → ℕ) (i : Fin k) :
    ∑ j, Function.update f i (f i + 1) j = (∑ j, f j) + 1 := by
  have : ∀ j, Function.update f i (f i + 1) j = f j + (if j = i then 1 else 0) := by
    intro j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  simp [this, Finset.sum_add_distrib]

lemma inv_move {D E : ShadowParams n p} (h : ForwardMove D E) :
    ambientInvariant D = ambientInvariant E ∧ surfaceEuler D = surfaceEuler E ∧ ParamLe D E := by
  have le_upd : ∀ {k : ℕ} (f : Fin k → ℕ) (i j : Fin k), f j ≤ Function.update f i (f i + 1) j := by
    intro k f i j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have s3 : ∀ f : Fin 3 → ℕ, ∀ i, ((Function.update f i (f i + 1) 0 : ℕ) : ℤ)
      + (Function.update f i (f i + 1) 1 : ℕ) + (Function.update f i (f i + 1) 2 : ℕ)
      = (f 0 : ℤ) + f 1 + f 2 + 1 := by
    intro f i
    have := sum_upd f i
    simp only [Fin.sum_univ_three] at this
    exact_mod_cast this
  cases h with
  | coreStab i _ hg hm hb hc hv =>
    refine ⟨?_, ?_, ?_⟩
    · unfold ambientInvariant
      rw [hg, hm, s3]; push_cast; ring
    · unfold surfaceEuler; rw [hb, hc, hv]
    · refine ⟨by omega, fun j => ?_, by omega, fun j => by rw [hc], fun j => by rw [hv]⟩
      rw [hm]; exact le_upd _ _ _
  | interiorPert i _ hg hm hb hc hv =>
    refine ⟨?_, ?_, ?_⟩
    · unfold ambientInvariant; rw [hg, hm]
    · unfold surfaceEuler
      rw [hb, hc, hv]
      have := s3 D.c i
      push_cast
      omega
    · refine ⟨by omega, fun j => by rw [hm], by omega, fun j => ?_, fun j => by rw [hv]⟩
      rw [hc]; exact le_upd _ _ _
  | markovPert i _ hg hm hb hc hv =>
    refine ⟨?_, ?_, ?_⟩
    · unfold ambientInvariant; rw [hg, hm]
    · unfold surfaceEuler
      rw [hb, hc, hv]
      have : (∑ j, ((Function.update D.v i (D.v i + 1) j : ℕ) : ℤ)) = (∑ j, (D.v j : ℤ)) + 1 := by
        exact_mod_cast sum_upd D.v i
      rw [this]; push_cast; ring
    · refine ⟨by omega, fun j => by rw [hm], by omega, fun j => by rw [hc], fun j => ?_⟩
      rw [hv]; exact le_upd _ _ _

lemma le_upd' {k : ℕ} {f g : Fin k → ℕ} (h : ∀ j, f j ≤ g j) (i : Fin k) (hi : f i < g i) :
    ∀ j, Function.update f i (f i + 1) j ≤ g j := by
  intro j
  by_cases e : j = i
  · subst e; simp; omega
  · simp [e, h j]

lemma sum_lt {k : ℕ} {f g : Fin k → ℕ} (h : ∀ j, f j ≤ g j) (i : Fin k) (hi : f i < g i) :
    ∑ j, f j < ∑ j, g j :=
  Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ _, hi⟩

lemma reach (E : ShadowParams n p) : ∀ (N : ℕ) (D : ShadowParams n p),
    (∑ i, (E.m i - D.m i)) + (∑ i, (E.c i - D.c i)) + (∑ j, (E.v j - D.v j)) = N →
    ParamLe D E → ambientInvariant D = ambientInvariant E → surfaceEuler D = surfaceEuler E →
    ReflTransGen ForwardMove D E := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro D hN hle ha he
    obtain ⟨hg, hm, hb, hc, hv⟩ := hle
    have step : ∀ D' : ShadowParams n p, ForwardMove D D' → ParamLe D' E →
        (∑ i, (E.m i - D'.m i)) + (∑ i, (E.c i - D'.c i)) + (∑ j, (E.v j - D'.v j)) < N →
        ReflTransGen ForwardMove D E := by
      intro D' h1 h2 h3
      have := inv_move h1
      exact ReflTransGen.head h1 (ih _ h3 D' rfl h2 (this.1 ▸ ha) (this.2.1 ▸ he))
    have dec : ∀ {k : ℕ} (f g : Fin k → ℕ) (i : Fin k), f i < g i →
        ∑ j, (g j - Function.update f i (f i + 1) j) < ∑ j, (g j - f j) := by
      intro k f g i hi
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
      · by_cases e : j = i
        · subst e; simp; omega
        · simp [e]
      · simp; omega
    have he' := he
    unfold surfaceEuler at he'
    have ha' := ha
    unfold ambientInvariant at ha'
    have hv' : (∑ j, (D.v j : ℤ)) ≤ ∑ j, (E.v j : ℤ) :=
      Finset.sum_le_sum (fun j _ => by exact_mod_cast hv j)
    have h0 := hm 0
    have h1 := hm 1
    have h2 := hm 2
    have k0 := hc 0
    have k1 := hc 1
    have k2 := hc 2
    by_cases A : ∃ i, D.m i < E.m i
    · obtain ⟨i, hi⟩ := A
      have hg' : D.g + 1 ≤ E.g := by
        have : D.m 0 < E.m 0 ∨ D.m 1 < E.m 1 ∨ D.m 2 < E.m 2 := by
          fin_cases i
          · exact Or.inl hi
          · exact Or.inr (Or.inl hi)
          · exact Or.inr (Or.inr hi)
        omega
      let D' : ShadowParams n p :=
        { g := D.g + 1, m := Function.update D.m i (D.m i + 1), b := D.b, c := D.c, v := D.v
          hm := fun j => by
            have := D.hm j
            have := D.hm i
            by_cases e : j = i
            · subst e; simp; omega
            · simp [e]; omega
          hc := D.hc }
      refine step D' (ForwardMove.coreStab D i D' rfl rfl rfl rfl rfl)
        ⟨hg', le_upd' hm i hi, hb, hc, hv⟩ ?_
      have := dec D.m E.m i hi
      show (∑ j, (E.m j - Function.update D.m i (D.m i + 1) j)) + (∑ i, (E.c i - D.c i))
        + (∑ j, (E.v j - D.v j)) < N
      omega
    by_cases B : ∃ i, D.c i < E.c i
    · obtain ⟨i, hi⟩ := B
      have hb' : D.b + 1 ≤ E.b := by
        have : D.c 0 < E.c 0 ∨ D.c 1 < E.c 1 ∨ D.c 2 < E.c 2 := by
          fin_cases i
          · exact Or.inl hi
          · exact Or.inr (Or.inl hi)
          · exact Or.inr (Or.inr hi)
        omega
      let D' : ShadowParams n p :=
        { g := D.g, m := D.m, b := D.b + 1, c := Function.update D.c i (D.c i + 1), v := D.v
          hm := D.hm
          hc := fun j => by
            have := D.hc j
            have := D.hc i
            by_cases e : j = i
            · subst e; simp; omega
            · simp [e]; omega }
      refine step D' (ForwardMove.interiorPert D i D' rfl rfl rfl rfl rfl)
        ⟨hg, hm, hb', le_upd' hc i hi, hv⟩ ?_
      have := dec D.c E.c i hi
      show (∑ i, (E.m i - D.m i)) + (∑ j, (E.c j - Function.update D.c i (D.c i + 1) j))
        + (∑ j, (E.v j - D.v j)) < N
      omega
    by_cases C : ∃ j, D.v j < E.v j
    · obtain ⟨i, hi⟩ := C
      have hb' : D.b + 1 ≤ E.b := by
        have : (∑ j, (D.v j : ℤ)) < ∑ j, (E.v j : ℤ) := by
          exact_mod_cast sum_lt hv i hi
        omega
      let D' : ShadowParams n p :=
        { g := D.g, m := D.m, b := D.b + 1, c := D.c, v := Function.update D.v i (D.v i + 1)
          hm := D.hm
          hc := fun j => le_trans (D.hc j) (Nat.le_succ _) }
      refine step D' (ForwardMove.markovPert D i D' rfl rfl rfl rfl rfl)
        ⟨hg, hm, hb', hc, le_upd' hv i hi⟩ ?_
      have := dec D.v E.v i hi
      show (∑ i, (E.m i - D.m i)) + (∑ i, (E.c i - D.c i))
        + (∑ j, (E.v j - Function.update D.v i (D.v i + 1) j)) < N
      omega
    push_neg at A B C
    have em : D.m = E.m := funext fun i => le_antisymm (hm i) (A i)
    have ec : D.c = E.c := funext fun i => le_antisymm (hc i) (B i)
    have ev : D.v = E.v := funext fun i => le_antisymm (hv i) (C i)
    rw [em] at ha'
    rw [ec, ev] at he'
    have eg : D.g = E.g := by omega
    have eb : D.b = E.b := by omega
    have : D = E := by
      cases D; cases E
      simp only [ShadowParams.mk.injEq]
      exact ⟨eg, em, eb, ec, ev⟩
    rw [this]

lemma inv_reach {D E : ShadowParams n p} (h : ReflTransGen ForwardMove D E) :
    ambientInvariant D = ambientInvariant E ∧ surfaceEuler D = surfaceEuler E ∧ ParamLe D E := by
  induction h with
  | refl =>
    exact ⟨rfl, rfl, le_refl _, fun _ => le_refl _, le_refl _, fun _ => le_refl _, fun _ => le_refl _⟩
  | tail _ h2 ih =>
    have := inv_move h2
    obtain ⟨a, b, c1, c2, c3, c4, c5⟩ := ih
    obtain ⟨a', b', d1, d2, d3, d4, d5⟩ := this
    exact ⟨a.trans a', b.trans b', c1.trans d1, fun i => (c2 i).trans (d2 i), c3.trans d3,
      fun i => (c4 i).trans (d4 i), fun i => (c5 i).trans (d5 i)⟩

lemma join (D1 D2 : ShadowParams n p) (ha : ambientInvariant D1 = ambientInvariant D2)
    (he : surfaceEuler D1 = surfaceEuler D2) :
    ∃ D3 : ShadowParams n p, ReflTransGen ForwardMove D1 D3 ∧ ReflTransGen ForwardMove D2 D3 ∧
      ∀ R : ShadowParams n p, ReflTransGen ForwardMove D1 R → ReflTransGen ForwardMove D2 R →
        ParamLe D3 R := by
  let M : Fin 3 → ℕ := fun i => max (D1.m i) (D2.m i)
  let C : Fin 3 → ℕ := fun i => max (D1.c i) (D2.c i)
  let V : Fin n → ℕ := fun i => max (D1.v i) (D2.v i)
  let G := D1.g + ((M 0 - D1.m 0) + (M 1 - D1.m 1) + (M 2 - D1.m 2))
  let B := D1.b + ((C 0 - D1.c 0) + (C 1 - D1.c 1) + (C 2 - D1.c 2)) + ∑ j, (V j - D1.v j)
  have hV : (∑ j, ((V j - D1.v j : ℕ) : ℤ)) = (∑ j, (V j : ℤ)) - ∑ j, (D1.v j : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have : D1.v j ≤ V j := le_max_left _ _
    omega
  let D3 : ShadowParams n p :=
    { g := G, m := M, b := B, c := C, v := V
      hm := fun i => by
        have := D1.hm i
        have h0 : D1.m 0 ≤ M 0 := le_max_left _ _
        have h1 : D1.m 1 ≤ M 1 := le_max_left _ _
        have h2 : D1.m 2 ≤ M 2 := le_max_left _ _
        fin_cases i <;> simp only [G, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at this ⊢ <;> omega
      hc := fun i => by
        have := D1.hc i
        have h0 : D1.c 0 ≤ C 0 := le_max_left _ _
        have h1 : D1.c 1 ≤ C 1 := le_max_left _ _
        have h2 : D1.c 2 ≤ C 2 := le_max_left _ _
        fin_cases i <;> simp only [B, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at this ⊢ <;> omega }
  have a3 : ambientInvariant D1 = ambientInvariant D3 := by
    have h0 : D1.m 0 ≤ M 0 := le_max_left _ _
    have h1 : D1.m 1 ≤ M 1 := le_max_left _ _
    have h2 : D1.m 2 ≤ M 2 := le_max_left _ _
    show (D1.g : ℤ) - _ = (G : ℤ) - ((M 0 : ℤ) + M 1 + M 2)
    omega
  have e3 : surfaceEuler D1 = surfaceEuler D3 := by
    have h0 : D1.c 0 ≤ C 0 := le_max_left _ _
    have h1 : D1.c 1 ≤ C 1 := le_max_left _ _
    have h2 : D1.c 2 ≤ C 2 := le_max_left _ _
    show _ = (C 0 : ℤ) + C 1 + C 2 + (∑ j, (V j : ℤ)) - (B : ℤ)
    unfold surfaceEuler
    simp only [B]
    rw [Nat.cast_add _ (∑ j, (V j - D1.v j)), Nat.cast_sum, hV]
    omega
  have key : ∀ R : ShadowParams n p, ambientInvariant D3 = ambientInvariant R →
      surfaceEuler D3 = surfaceEuler R →
      (∀ i, M i ≤ R.m i) → (∀ i, C i ≤ R.c i) → (∀ i, V i ≤ R.v i) → ParamLe D3 R := by
    intro R x y hm hc hv
    have h0 := hm 0
    have h1 := hm 1
    have h2 := hm 2
    have k0 := hc 0
    have k1 := hc 1
    have k2 := hc 2
    have hv' : (∑ j, (V j : ℤ)) ≤ ∑ j, (R.v j : ℤ) :=
      Finset.sum_le_sum (fun j _ => by exact_mod_cast hv j)
    change (G : ℤ) - ((M 0 : ℤ) + M 1 + M 2) = (R.g : ℤ) - ((R.m 0 : ℤ) + R.m 1 + R.m 2) at x
    change (C 0 : ℤ) + C 1 + C 2 + (∑ j, (V j : ℤ)) - (B : ℤ)
      = (R.c 0 : ℤ) + R.c 1 + R.c 2 + (∑ j, (R.v j : ℤ)) - (R.b : ℤ) at y
    refine ⟨?_, hm, ?_, hc, hv⟩
    · show G ≤ R.g
      omega
    · show B ≤ R.b
      omega
  refine ⟨D3, ?_, ?_, ?_⟩
  · exact reach D3 _ D1 rfl (key D1 a3.symm e3.symm |> fun _ =>
      ⟨Nat.le_add_right _ _, fun i => le_max_left _ _,
        le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
        fun i => le_max_left _ _, fun i => le_max_left _ _⟩) a3 e3
  · have a4 := ha.symm.trans a3
    have e4 := he.symm.trans e3
    refine reach D3 _ D2 rfl ?_ a4 e4
    refine ⟨?_, fun i => le_max_right _ _, ?_, fun i => le_max_right _ _, fun i => le_max_right _ _⟩
    · have h0 : D2.m 0 ≤ M 0 := le_max_right _ _
      have h1 : D2.m 1 ≤ M 1 := le_max_right _ _
      have h2 : D2.m 2 ≤ M 2 := le_max_right _ _
      change (D2.g : ℤ) - ((D2.m 0 : ℤ) + D2.m 1 + D2.m 2) = (G : ℤ) - ((M 0 : ℤ) + M 1 + M 2) at a4
      show D2.g ≤ G
      omega
    · have h0 : D2.c 0 ≤ C 0 := le_max_right _ _
      have h1 : D2.c 1 ≤ C 1 := le_max_right _ _
      have h2 : D2.c 2 ≤ C 2 := le_max_right _ _
      have hv' : (∑ j, (D2.v j : ℤ)) ≤ ∑ j, (V j : ℤ) :=
        Finset.sum_le_sum (fun j _ => by exact_mod_cast (le_max_right (D1.v j) (D2.v j)))
      change (D2.c 0 : ℤ) + D2.c 1 + D2.c 2 + (∑ j, (D2.v j : ℤ)) - (D2.b : ℤ)
        = (C 0 : ℤ) + C 1 + C 2 + (∑ j, (V j : ℤ)) - (B : ℤ) at e4
      show D2.b ≤ B
      omega
  · intro R r1 r2
    have i1 := inv_reach r1
    have i2 := inv_reach r2
    refine key R (a3.symm.trans i1.1) (e3.symm.trans i1.2.1) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    · exact max_le (i1.2.2.2.1 i) (i2.2.2.2.1 i)
    · exact max_le (i1.2.2.2.2.2.1 i) (i2.2.2.2.2.2.1 i)
    · exact max_le (i1.2.2.2.2.2.2 i) (i2.2.2.2.2.2.2 i)

end OMA_H_S

open OMA_H_S OMA.S_arxiv_2010_11135 Relation in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_11135.main := by
  intro n p D1 D2
  have h1 : MoveEquiv D1 D2 → ambientInvariant D1 = ambientInvariant D2 ∧
      surfaceEuler D1 = surfaceEuler D2 := by
    intro h
    induction h with
    | refl => exact ⟨rfl, rfl⟩
    | tail _ h2 ih =>
      rcases h2 with h2 | h2
      · have := inv_move h2
        exact ⟨ih.1.trans this.1, ih.2.trans this.2.1⟩
      · have := inv_move h2
        exact ⟨ih.1.trans this.1.symm, ih.2.trans this.2.1.symm⟩
  have h3 : ∀ {A B : ShadowParams n p}, ReflTransGen ForwardMove A B → MoveEquiv A B :=
    by
    intro A B h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ h2 ih => exact ReflTransGen.tail ih (Or.inl h2)
  have h4 : ∀ {A B : ShadowParams n p}, ReflTransGen ForwardMove A B → MoveEquiv B A := by
    intro A B h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ h2 ih => exact ReflTransGen.head (Or.inr h2) ih
  have h5 : (∃ D3 : ShadowParams n p, ReflTransGen ForwardMove D1 D3 ∧
      ReflTransGen ForwardMove D2 D3 ∧
      ∀ R : ShadowParams n p, ReflTransGen ForwardMove D1 R → ReflTransGen ForwardMove D2 R →
        ParamLe D3 R) → MoveEquiv D1 D2 := by
    rintro ⟨D3, a, b, _⟩
    exact ReflTransGen.trans (h3 a) (h4 b)
  exact ⟨⟨h1, fun h => h5 (join D1 D2 h.1 h.2)⟩,
    ⟨fun h => join D1 D2 (h1 h).1 (h1 h).2, h5⟩⟩

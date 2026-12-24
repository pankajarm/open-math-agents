import OMAStatements.S_mo_253323
import Mathlib

namespace OMA_H_S
variable {k : Type} [Field k]

lemma range_eq (ω : Fin 6 → Fin 6 → Fin 6 → k)
    (h1 : ∀ i j l, ω i j l = -ω j i l) (h0 : ∀ i l, ω i i l = 0)
    (f : ({p : Fin 6 × Fin 6 // p.1 < p.2} → k) →ₗ[k] (Fin 6 → k))
    (hf : ∀ c l, f c l = ∑ p : {p : Fin 6 × Fin 6 // p.1 < p.2}, c p * ω p.1.1 p.1.2 l) :
    LinearMap.range f = Submodule.span k (Set.range (fun p : Fin 6 × Fin 6 => ω p.1 p.2)) := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    have : f c = ∑ p : {p : Fin 6 × Fin 6 // p.1 < p.2}, c p • ω p.1.1 p.1.2 := by
      funext l; rw [hf]; simp [Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.1, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have key : ∀ i j : Fin 6, i < j → ω i j ∈ LinearMap.range f := by
      intro i j h
      refine ⟨Pi.single ⟨(i, j), h⟩ 1, ?_⟩
      funext l
      rw [hf, Finset.sum_eq_single (⟨(i, j), h⟩ : {p : Fin 6 × Fin 6 // p.1 < p.2})]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    rcases lt_trichotomy i j with h | h | h
    · exact key i j h
    · subst h
      have : ω i i = 0 := funext fun l => h0 i l
      show ω i i ∈ LinearMap.range f
      rw [this]; exact zero_mem _
    · have : ω i j = -ω j i := funext fun l => h1 i j l
      show ω i j ∈ LinearMap.range f
      rw [this]; exact neg_mem (key j i h)

lemma span_act (g h : Matrix (Fin 6) (Fin 6) k) (hg : h * g = 1)
    (ω ω' : Fin 6 → Fin 6 → Fin 6 → k)
    (hw : ∀ i j l, ω' i j l = ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, g i a * g j b * g l c * ω a b c) :
    Submodule.span k (Set.range (fun p : Fin 6 × Fin 6 => ω' p.1 p.2)) =
    (Submodule.span k (Set.range (fun p : Fin 6 × Fin 6 => ω p.1 p.2))).map (Matrix.mulVecLin g) := by
  set u : Fin 6 → Fin 6 → (Fin 6 → k) := fun i j => ∑ a, ∑ b, (g i a * g j b) • ω a b with hu
  have h1 : ∀ i j, ω' i j = Matrix.mulVecLin g (u i j) := by
    intro i j; funext l
    rw [hw]
    simp only [hu, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  have h2 : Submodule.span k (Set.range (fun p : Fin 6 × Fin 6 => ω p.1 p.2)) =
      Submodule.span k (Set.range (fun p : Fin 6 × Fin 6 => u p.1 p.2)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨⟨a, b⟩, rfl⟩
      have : ω a b = ∑ i, ∑ j, (h a i * h b j) • u i j := by
        have e : ∀ a a' : Fin 6, ∑ i, h a i * g i a' = if a = a' then 1 else 0 := by
          intro a a'
          have := congrFun (congrFun hg a) a'
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
        symm
        calc ∑ i, ∑ j, (h a i * h b j) • u i j
            = ∑ i, ∑ j, ∑ a', ∑ b', ((h a i * g i a') * (h b j * g j b')) • ω a' b' := by
              simp only [hu, Finset.smul_sum, smul_smul]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
                  congr 1; ring
          _ = ∑ a', ∑ b', ∑ i, ∑ j, ((h a i * g i a') * (h b j * g j b')) • ω a' b' := by
              rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a' _ => ?_
              rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
              rw [Finset.sum_comm]
          _ = ∑ a', ∑ b', ((∑ i, h a i * g i a') * (∑ j, h b j * g j b')) • ω a' b' := by
              simp only [Finset.sum_mul_sum, Finset.sum_smul]
          _ = ω a b := by
              simp [e, ite_smul]
      show ω a b ∈ _
      rw [this]
      exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨⟨a, b⟩, rfl⟩
      exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  rw [h2, Submodule.map_span, ← Set.range_comp]
  congr 2
  funext p
  exact h1 p.1 p.2

lemma top_of (S : Submodule k (Fin 6 → k)) (h : ∀ m : Fin 6, Pi.single m 1 ∈ S) : S = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [pi_eq_sum_univ' v]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h i)

end OMA_H_S

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_253323.main := by
  intro k _ IsAlt3 e3 contr act ω₁ ω₂ ω₃ ω₄
  have he : ∀ a b c, IsAlt3 (e3 a b c) := by
    intro a b c
    refine ⟨fun i j l => ?_, fun i j l => ?_, fun i l => ?_⟩
    all_goals simp only [e3, and_comm, and_left_comm]
    all_goals ring
  have hadd : ∀ x y, IsAlt3 x → IsAlt3 y → IsAlt3 (fun i j l => x i j l + y i j l) := by
    intro x y hx hy
    refine ⟨fun i j l => ?_, fun i j l => ?_, fun i l => ?_⟩
    · show x i j l + y i j l = -(x j i l + y j i l)
      rw [hx.1 i j l, hy.1 i j l]; ring
    · show x i j l + y i j l = -(x i l j + y i l j)
      rw [hx.2.1 i j l, hy.2.1 i j l]; ring
    · show x i i l + y i i l = 0
      rw [hx.2.2, hy.2.2, add_zero]
  have hsub : ∀ x y, IsAlt3 x → IsAlt3 y → IsAlt3 (fun i j l => x i j l - y i j l) := by
    intro x y hx hy
    refine ⟨fun i j l => ?_, fun i j l => ?_, fun i l => ?_⟩
    · show x i j l - y i j l = -(x j i l - y j i l)
      rw [hx.1 i j l, hy.1 i j l]; ring
    · show x i j l - y i j l = -(x i l j - y i l j)
      rw [hx.2.1 i j l, hy.2.1 i j l]; ring
    · show x i i l - y i i l = 0
      rw [hx.2.2, hy.2.2, sub_zero]
  have A1 : IsAlt3 ω₁ := hadd _ _ (he _ _ _) (he _ _ _)
  have A2 : IsAlt3 ω₂ := hadd _ _ (hsub _ _ (he _ _ _) (he _ _ _)) (he _ _ _)
  have A3 : IsAlt3 ω₃ := hadd _ _ (he _ _ _) (he _ _ _)
  have A4 : IsAlt3 ω₄ := he _ _ _
  have R : ∀ ω, IsAlt3 ω → LinearMap.range (contr ω) =
      Submodule.span k (Set.range (fun p : Fin 6 × Fin 6 => ω p.1 p.2)) :=
    fun ω h => OMA_H_S.range_eq ω h.1 h.2.2 (contr ω) (fun _ _ => rfl)
  have mem : ∀ ω, IsAlt3 ω → ∀ (i j : Fin 6) (v : Fin 6 → k), ω i j = v → v ∈ LinearMap.range (contr ω) := by
    intro ω h i j v hv
    rw [R ω h, ← hv]
    exact Submodule.subset_span ⟨(i, j), rfl⟩
  have full : ∀ ω, LinearMap.range (contr ω) = ⊤ → Function.Surjective (contr ω) ∧
      Module.finrank k (LinearMap.range (contr ω)) = 6 ∧
      Module.finrank k ((Fin 6 → k) ⧸ LinearMap.range (contr ω)) = 0 := by
    intro ω h
    have h6 : Module.finrank k (LinearMap.range (contr ω)) = 6 := by
      rw [h, finrank_top, Module.finrank_fin_fun]
    refine ⟨LinearMap.range_eq_top.1 h, h6, ?_⟩
    have := Submodule.finrank_quotient_add_finrank (LinearMap.range (contr ω))
    rw [h6, Module.finrank_fin_fun] at this
    omega
  refine ⟨⟨A1, A2, A3, A4⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro g ω h
    have A' : IsAlt3 (act g ω) := by
      have sw : ∀ i j l, act g ω i j l = -act g ω j i l := by
        intro i j l
        simp only [act]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => ?_
        rw [h.1 b a c]; ring
      have sw2 : ∀ i j l, act g ω i j l = -act g ω i l j := by
        intro i j l
        simp only [act, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        rw [h.2.1 a c b]; ring
      refine ⟨sw, sw2, fun i l => ?_⟩
      simp only [act]
      simp only [← Fintype.sum_prod_type']
      refine Finset.sum_involution (fun x _ => (x.2.1, (x.1, x.2.2))) ?_ ?_ (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl)
      · intro x _
        show g.1 i x.1 * g.1 i x.2.1 * g.1 l x.2.2 * ω x.1 x.2.1 x.2.2 + g.1 i x.2.1 * g.1 i x.1 * g.1 l x.2.2 * ω x.2.1 x.1 x.2.2 = 0
        rw [h.1 x.2.1 x.1]; ring
      · intro x _ hx heq
        apply hx
        have : x.2.1 = x.1 := congrArg Prod.fst heq
        rw [this, h.2.2, mul_zero]
    have hinv : (g⁻¹).1 * g.1 = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have key : LinearMap.range (contr (act g ω)) =
        (LinearMap.range (contr ω)).map (Matrix.mulVecLin g.1) := by
      rw [R _ A', R _ h]
      exact OMA_H_S.span_act g.1 (g⁻¹).1 hinv ω (act g ω) (fun _ _ _ => rfl)
    have hinj : Function.Injective (Matrix.mulVecLin g.1) := by
      intro x y hxy
      have := congrArg (Matrix.mulVec (g⁻¹).1) hxy
      simpa [Matrix.mulVec_mulVec, hinv] using this
    have e1 : Module.finrank k (LinearMap.range (contr (act g ω))) =
        Module.finrank k (LinearMap.range (contr ω)) := by
      rw [key]
      exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm
    refine ⟨e1, ?_⟩
    have a := Submodule.finrank_quotient_add_finrank (LinearMap.range (contr ω))
    have b := Submodule.finrank_quotient_add_finrank (LinearMap.range (contr (act g ω)))
    omega
  · apply full
    apply OMA_H_S.top_of
    intro m
    fin_cases m
    on_goal 1 => refine mem _ A1 1 2 _ ?_
    on_goal 2 => refine mem _ A1 2 0 _ ?_
    on_goal 3 => refine mem _ A1 0 1 _ ?_
    on_goal 4 => refine mem _ A1 4 5 _ ?_
    on_goal 5 => refine mem _ A1 5 3 _ ?_
    on_goal 6 => refine mem _ A1 3 4 _ ?_
    all_goals funext l; fin_cases l <;> simp [ω₁, e3, Pi.single_apply]
  · have s : LinearMap.range (contr ω₂) = ⊤ := by
      apply OMA_H_S.top_of
      intro m
      fin_cases m
      on_goal 1 => refine mem _ A2 1 3 _ ?_
      on_goal 2 => refine mem _ A2 3 0 _ ?_
      on_goal 3 => refine mem _ A2 0 4 _ ?_
      on_goal 4 => refine mem _ A2 0 1 _ ?_
      on_goal 5 => refine mem _ A2 2 0 _ ?_
      on_goal 6 => refine mem _ A2 1 2 _ ?_
      all_goals funext l; fin_cases l <;> simp [ω₂, e3, Pi.single_apply]
    refine ⟨(full _ s).1, (full _ s).2.1, (full _ s).2.2, ?_⟩
    intro a b c ha hb
    have n : ∀ x : Fin 6, 3 ≤ x.1 → x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2 := by
      intro x hx
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd hx (by decide)
    obtain ⟨a0, a1, a2⟩ := n a ha
    obtain ⟨b0, b1, b2⟩ := n b hb
    simp [ω₂, e3, a0, a1, a2, b0, b1, b2]
  · have r : LinearMap.range (contr ω₃) = LinearMap.ker (LinearMap.proj (R := k) (φ := fun _ : Fin 6 => k) 5) := by
      apply le_antisymm
      · rw [R _ A3, Submodule.span_le]
        rintro _ ⟨⟨i, j⟩, rfl⟩
        show ω₃ i j 5 = 0
        simp [ω₃, e3]
      · intro v hv
        have hv5 : v 5 = 0 := hv
        rw [pi_eq_sum_univ' v]
        refine Submodule.sum_mem _ fun m _ => ?_
        fin_cases m
        on_goal 6 => simp [hv5]
        all_goals refine Submodule.smul_mem _ _ ?_
        on_goal 1 => refine mem _ A3 1 2 _ ?_
        on_goal 2 => refine mem _ A3 2 0 _ ?_
        on_goal 3 => refine mem _ A3 0 1 _ ?_
        on_goal 4 => refine mem _ A3 4 0 _ ?_
        on_goal 5 => refine mem _ A3 0 3 _ ?_
        all_goals funext l; fin_cases l <;> simp [ω₃, e3, Pi.single_apply]
    have d : Module.finrank k (LinearMap.range (contr ω₃)) = 5 := by
      have s : Function.Surjective (LinearMap.proj (R := k) (φ := fun _ : Fin 6 => k) 5) :=
        fun x => ⟨fun _ => x, rfl⟩
      have := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj (R := k) (φ := fun _ : Fin 6 => k) 5)
      rw [LinearMap.range_eq_top.2 s, finrank_top, Module.finrank_self, Module.finrank_fin_fun, ← r] at this
      omega
    refine ⟨?_, d, ?_⟩
    · rw [r]; ext v; exact Iff.rfl
    · have := Submodule.finrank_quotient_add_finrank (LinearMap.range (contr ω₃))
      rw [d, Module.finrank_fin_fun] at this
      omega
  · let P : (Fin 6 → k) →ₗ[k] (Fin 3 → k) := LinearMap.funLeft k k (Fin.natAdd 3)
    have r : LinearMap.range (contr ω₄) = LinearMap.ker P := by
      apply le_antisymm
      · rw [R _ A4, Submodule.span_le]
        rintro _ ⟨⟨i, j⟩, rfl⟩
        show P (ω₄ i j) = 0
        funext x
        show ω₄ i j (Fin.natAdd 3 x) = 0
        fin_cases x <;> simp [ω₄, e3]
      · intro v hv
        have hv' : P v = 0 := hv
        have h3 : v 3 = 0 := congrFun hv' 0
        have h4 : v 4 = 0 := congrFun hv' 1
        have h5 : v 5 = 0 := congrFun hv' 2
        rw [pi_eq_sum_univ' v]
        refine Submodule.sum_mem _ fun m _ => ?_
        fin_cases m
        on_goal 4 => simp [h3]
        on_goal 4 => simp [h4]
        on_goal 4 => simp [h5]
        all_goals refine Submodule.smul_mem _ _ ?_
        on_goal 1 => refine mem _ A4 1 2 _ ?_
        on_goal 2 => refine mem _ A4 2 0 _ ?_
        on_goal 3 => refine mem _ A4 0 1 _ ?_
        all_goals funext l; fin_cases l <;> simp [ω₄, e3, Pi.single_apply]
    have d : Module.finrank k (LinearMap.range (contr ω₄)) = 3 := by
      have s : Function.Surjective P :=
        LinearMap.funLeft_surjective_of_injective k k _ (Fin.natAdd_injective 3 3)
      have := LinearMap.finrank_range_add_finrank_ker P
      rw [LinearMap.range_eq_top.2 s, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun, ← r] at this
      omega
    refine ⟨?_, d, ?_⟩
    · rw [r]; ext v
      show P v = 0 ↔ v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0
      constructor
      · intro h; exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
      · rintro ⟨a, b, c⟩
        funext x; fin_cases x
        exacts [a, b, c]
    · have := Submodule.finrank_quotient_add_finrank (LinearMap.range (contr ω₄))
      rw [d, Module.finrank_fin_fun] at this
      omega

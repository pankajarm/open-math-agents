import OMAStatements.S_mo_352267_c2
open OMA.S_mo_352267_c2 Filter Topology

private def seed {m : ℕ} (f : Fin m → Option Bool) : V m → Option Bool :=
  Sum.elim (fun i => some (decide (i.val < 2))) f

private theorem lower (m : ℕ) : 3^m ≤ Nat.card (types m) := by
  have ok (f : Fin m → Option Bool) : valid (seed f) := by
    intro b
    cases b
    · exact ⟨.inl 2, .inl 3, by simp, rfl, rfl⟩
    · exact ⟨.inl 0, .inl 1, by simp, rfl, rfl⟩
  let g : (Fin m → Option Bool) → types m :=
    fun f => ⟨facets (seed f), seed f, ok f, rfl⟩
  have inj : Function.Injective g := by
    intro f h eq
    have e : facets (seed f) = facets (seed h) := congrArg Subtype.val eq
    funext i
    have e0 := congrFun (congrFun e (.inr i)) (.inl 0)
    have e1 := congrFun (congrFun e (.inr i)) (.inl 2)
    cases hf : f i with
    | none =>
      cases hh : h i with
      | none => rfl
      | some b => cases b <;> simp [facets, seed, hf, hh] at e0 e1
    | some b =>
      cases hh : h i with
      | none => cases b <;> simp [facets, seed, hf, hh] at e0 e1
      | some c => cases b <;> cases c <;> simp_all only [facets, seed, Sum.elim_inr,
          Sum.elim_inl, Bool.exists_bool] <;> simp at e0 e1
  simpa [Nat.card_fun, Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective g inj

private theorem upper (m : ℕ) : Nat.card (simplicial m) ≤ 2^(m+4) := by
  classical
  let h := fun b : V m → Bool => facets (some ∘ b)
  have sub : simplicial m ⊆ Set.range h := by
    rintro p ⟨⟨s, _, rfl⟩, hd⟩
    refine ⟨fun i => (s i).getD false, ?_⟩
    apply congrArg facets
    funext i
    have nz : s i ≠ none := fun e => hd i (Or.inl ⟨rfl, e⟩)
    cases he : s i with
    | none => exact (nz he).elim
    | some b => simp [he]
  refine (Nat.card_mono (Set.finite_range h) sub).trans ?_
  have b := Nat.card_le_card_of_surjective (Set.rangeFactorization h)
    Set.rangeFactorization_surjective
  simpa [Nat.card_fun, V, Nat.card_eq_fintype_card, Nat.add_comm] using b

theorem OMA.solution : type_of% @OMA.S_mo_352267_c2.main := by
  have bound (m : ℕ) : ratio m ≤ 16 * ((2:ℝ)/3)^m := by
    have lo : (3:ℝ)^m ≤ Nat.card (types m) := by exact_mod_cast lower m
    have hi : (Nat.card (simplicial m) : ℝ) ≤ (2:ℝ)^(m+4) := by exact_mod_cast upper m
    calc
      ratio m ≤ (2:ℝ)^(m+4) / 3^m :=
        div_le_div₀ (by positivity) hi (by positivity) lo
      _ = _ := by rw [div_pow, pow_add]; ring
  refine ⟨fun m => ⟨lower m, upper m, bound m⟩, ?_⟩
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 2/3 by norm_num) (by norm_num)).const_mul 16
  rw [mul_zero] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun m => by change 0 ≤ ratio m; unfold ratio; positivity) bound

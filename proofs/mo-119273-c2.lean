import OMAStatements.S_mo_119273_c2

open OMA.S_mo_119273_c2
variable {k m : ℕ} {A B : Type} [CommRing A] [CommRing B]

private lemma weighted (f : A →+* B) (p : ℕ → A) (c : ℕ → B) (t : B)
    (h : ∀ i, f (p i) = t^i * c i) (a : Fin k → ℕ) :
    f (delta p a) = t^(∑ i, a i) * delta c a := by
  unfold delta
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  rw [map_mul, map_intCast, map_prod]
  have fact :
      (∏ i, f (entry p a i (π i))) = t^(∑ i, a i) * ∏ i, entry c a i (π i) := by
    by_cases ok : ∀ i : Fin k, i.val ≤ a i + (π i).val
    · let d := fun i => a i + (π i).val - i.val
      have weight : (∑ i, d i) = ∑ i, a i := by
        suffices (∑ i, d i) + (∑ i : Fin k, i.val) = (∑ i, a i) + (∑ i : Fin k, i.val) from Nat.add_right_cancel this
        calc
          _ = ∑ i, (d i + i.val) := (Finset.sum_add_distrib).symm
          _ = ∑ i, (a i + (π i).val) := by
            apply Finset.sum_congr rfl
            intro i _
            exact Nat.sub_add_cancel (ok i)
          _ = _ := by rw [Finset.sum_add_distrib, Equiv.sum_comp π Fin.val]
      calc
        _ = ∏ i, (t^(d i) * entry c a i (π i)) := by
          apply Finset.prod_congr rfl
          intro i _
          simp only [entry, if_pos (ok i), h, d]
        _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, weight]
    · obtain ⟨i,hi⟩ := not_forall.mp ok
      have hp : (∏ j, f (entry p a j (π j))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [entry,hi])
      have hc : (∏ j, entry c a j (π j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [entry,hi])
      rw [hp,hc,mul_zero]
  rw [fact, mul_left_comm]

private lemma inverse [Algebra ℚ A] {x y : ℕ → A} {u v : ℕ → B}
    (ha : presented k m x y) (f : A →+* B) (g : B →+* A)
    (h₁ : ∀ i, f (x i) = u i) (h₂ : ∀ i, f (y i) = v i)
    (h₃ : ∀ i, g (u i) = x i) (h₄ : ∀ i, g (v i) = y i) :
    Function.LeftInverse g f := by
  have e : g.comp f = RingHom.id A := by
    apply (ha.2 A x y ha.1).unique
    · exact ⟨fun i => by simp [h₁,h₃], fun i => by simp [h₂,h₄]⟩
    · exact ⟨fun _ => rfl,fun _ => rfl⟩
  exact fun z => DFunLike.congr_fun e z

theorem OMA.solution : type_of% @OMA.S_mo_119273_c2.main := by
  intro k m R C _ _ _ _ p p' c c' sr sc κ hr hc hg hi hk hs
  have formula (a) (ha : inBox m a) : sr (DD a) = delta p a := by
    apply hi
    rw [hs a ha, hg a ha, weighted κ p c 2 hk]
  refine ⟨formula, ?_⟩
  obtain ⟨f,⟨h₁,h₂⟩,_⟩ := hc.2 R p p' hr.1
  obtain ⟨g,⟨h₃,h₄⟩,_⟩ := hr.2 C c c' hc.1
  let F : C ≃+* R := {
    toFun := f
    invFun := g
    left_inv := inverse hc f g h₁ h₂ h₃ h₄
    right_inv := inverse hr g f h₃ h₄ h₁ h₂
    map_mul' := f.map_mul
    map_add' := f.map_add }
  refine ⟨F,h₁,h₂,?_⟩
  intro a ha
  change f (sc a) = _
  rw [hg a ha, formula a ha]
  simpa using weighted f c p 1 (fun i => by simp [h₁]) a

import OMAStatements.S_mo_382674

namespace OMA.S_mo_382674.Sol1

def dg {ι : Type} (T : Multiset (ℕ × ι)) : ℕ := (T.map Prod.fst).sum

@[simp] lemma dg_cons {ι : Type} (x : ℕ × ι) (T : Multiset (ℕ × ι)) :
    dg (x ::ₘ T) = x.1 + dg T := by
  simp [dg]

lemma dg_add {ι : Type} (S U : Multiset (ℕ × ι)) : dg (S + U) = dg S + dg U := by
  simp [dg]

lemma dg_erase {ι : Type} [DecidableEq ι] (T : Multiset (ℕ × ι)) (x : ℕ × ι) (h : x ∈ T) :
    dg T = x.1 + dg (T.erase x) := by
  conv_lhs => rw [← Multiset.cons_erase h]
  simp

end OMA.S_mo_382674.Sol1

open OMA.S_mo_382674.Sol1 in
theorem OMA.solution : type_of% @OMA.S_mo_382674.main := by
  intro ι B R _ _ _ _ _ g Dv pair m N N' hD hT hDv hU hT' hDv' hU' hP
  have key : ∀ n : ℕ, ∀ (β : B) (T : Multiset (ℕ × ι)),
      4 * dg T + (3 - Multiset.card T) = n → N β T = N' β T := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro β T hn
    have IH : ∀ (β' : B) (T' : Multiset (ℕ × ι)),
        4 * dg T' + (3 - Multiset.card T') < n → N β' T' = N' β' T' :=
      fun β' T' h => ih _ h β' T' rfl
    by_cases hc : 3 ≤ Multiset.card T
    · by_cases hx : ∀ x ∈ T, x.1 = 0
      · exact hP β T hc hx
      · push_neg at hx
        obtain ⟨x, hxT, hx0⟩ := hx
        obtain ⟨k, hk⟩ : ∃ k, x.1 = k + 1 := Nat.exists_eq_succ_of_ne_zero hx0
        have hcard : 2 ≤ Multiset.card (T.erase x) := by
          rw [Multiset.card_erase_of_mem hxT, Nat.pred_eq_sub_one]; omega
        obtain ⟨⟨l, b⟩, T1, hy⟩ : ∃ y T1, T.erase x = y ::ₘ T1 := by
          have : T.erase x ≠ 0 := by intro h; rw [h] at hcard; simp at hcard
          obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero this
          exact ⟨y, _, (Multiset.cons_erase hy).symm⟩
        obtain ⟨⟨l2, c⟩, S, hz⟩ : ∃ z S, T1 = z ::ₘ S := by
          have : T1 ≠ 0 := by intro h; rw [hy, h] at hcard; simp at hcard
          obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero this
          exact ⟨z, _, (Multiset.cons_erase hz).symm⟩
        have hTe : T = (k + 1, x.2) ::ₘ (l, b) ::ₘ (l2, c) ::ₘ S := by
          rw [← hz, ← hy, ← hk, Prod.mk.eta, Multiset.cons_erase hxT]
        have hdeg : dg T = k + 1 + l + l2 + dg S := by rw [hTe]; simp; ring
        rw [hTe, hT β k l l2 x.2 b c S, hT' β k l l2 x.2 b c S]
        apply Finset.sum_congr rfl
        intro p _
        congr 1
        apply Multiset.map_congr rfl
        intro q hq
        rw [Multiset.mem_antidiagonal] at hq
        have h1 : dg q.1 ≤ dg S := by rw [← hq, dg_add]; omega
        have h2 : dg q.2 ≤ dg S := by rw [← hq, dg_add]; omega
        apply Finset.sum_congr rfl; intro μ _
        apply Finset.sum_congr rfl; intro ν _
        rw [IH p.1 ((k, x.2) ::ₘ (0, μ) ::ₘ q.1), IH p.2 ((0, ν) ::ₘ (l, b) ::ₘ (l2, c) ::ₘ q.2)]
        · simp only [dg_cons]; omega
        · simp only [dg_cons]; omega
    · push_neg at hc
      by_cases hβ : β = 0
      · subst hβ; rw [hU T hc, hU' T hc]
      · obtain ⟨D, hDm, hpD⟩ := hD β hβ
        have e1 := hDv D hDm β T (Or.inl hβ)
        have e2 := hDv' D hDm β T (Or.inl hβ)
        have hup : N β ((0, D) ::ₘ T) = N' β ((0, D) ::ₘ T) :=
          IH _ _ (by simp only [dg_cons, Multiset.card_cons]; omega)
        have hcorr : (T.map (fun x => if x.1 = 0 then (0 : R)
              else ∑ c : ι, m D x.2 c * N β ((x.1 - 1, c) ::ₘ T.erase x))).sum =
            (T.map (fun x => if x.1 = 0 then (0 : R)
              else ∑ c : ι, m D x.2 c * N' β ((x.1 - 1, c) ::ₘ T.erase x))).sum := by
          congr 1
          apply Multiset.map_congr rfl
          intro x hx
          split_ifs with h0
          · rfl
          · apply Finset.sum_congr rfl; intro c _
            rw [IH β ((x.1 - 1, c) ::ₘ T.erase x)]
            have := dg_erase T x hx
            simp only [dg_cons, Multiset.card_cons, Multiset.card_erase_of_mem hx,
              Nat.pred_eq_sub_one]
            omega
        rw [hup, hcorr, e2] at e1
        have := add_right_cancel e1
        exact (mul_left_cancel₀ hpD this).symm
  exact fun β T => key _ β T rfl

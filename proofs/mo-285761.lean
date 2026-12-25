import OMAStatements.S_mo_285761
import Mathlib

open Matrix

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_285761.main := by
  intro n h3 h7 Q
  have hQQ : Q * Q = 1 := by
    simp only [Q, diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; funext i; split_ifs <;> simp
  have hQT : Qᵀ = Q := by simp [Q]
  constructor
  · refine ⟨{ carrier := {g | g.val.transpose * Q * g.val = Q}, mul_mem' := ?_, one_mem' := ?_, inv_mem' := ?_ }, fun g => Iff.rfl⟩
    · intro a b (ha : a.val.transpose * Q * a.val = Q) (hb : b.val.transpose * Q * b.val = Q)
      show (a.val * b.val)ᵀ * Q * (a.val * b.val) = Q
      calc _ = b.valᵀ * (a.valᵀ * Q * a.val) * b.val := by simp only [transpose_mul, Matrix.mul_assoc]
        _ = Q := by rw [ha, hb]
    · show (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)ᵀ * Q * 1 = Q
      simp
    · intro a (ha : a.val.transpose * Q * a.val = Q)
      show (a⁻¹).valᵀ * Q * (a⁻¹).val = Q
      calc _ = (a⁻¹).valᵀ * (a.valᵀ * Q * a.val) * (a⁻¹).val := by rw [ha]
        _ = (a.val * (a⁻¹).val)ᵀ * Q * (a.val * (a⁻¹).val) := by simp only [transpose_mul, Matrix.mul_assoc]
        _ = Q := by rw [a.mul_inv]; simp
  intro G hG
  set S := {g | g ∈ G ∧ ∀ i j, |g.val i j| ≤ 2} with hS
  have main : ∀ N : ℕ, ∀ g ∈ G, (g.val 0 0).natAbs = N → g ∈ Subgroup.closure S := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro g hg hN
      have hgQ := (hG g).1 hg
      have col : ∀ j k, ∑ i, g.val i j * (if i = 0 then 1 else -1) * g.val i k = Q j k := by
        intro j k
        conv_rhs => rw [← hgQ]
        rw [Matrix.mul_apply]
        simp only [Q, mul_diagonal, transpose_apply]
      have split : ∀ j k, ∑ i, g.val i j * (if i = 0 then 1 else -1) * g.val i k
          = g.val 0 j * g.val 0 k - ∑ i ∈ Finset.univ.erase 0, g.val i j * g.val i k := by
        intro j k
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n+1)))]
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [if_neg (Finset.ne_of_mem_erase hi)]; ring
      have h00 : g.val 0 0 * g.val 0 0 - ∑ i ∈ Finset.univ.erase 0, g.val i 0 * g.val i 0 = 1 := by
        rw [← split, col]; simp [Q]
      have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase (0 : Fin (n+1)), g.val i 0 * g.val i 0 :=
        Finset.sum_nonneg fun i _ => mul_self_nonneg _
      set v0 := |g.val 0 0| with hv0
      have hv2 : v0 * v0 = g.val 0 0 * g.val 0 0 := abs_mul_abs_self _
      have hv1 : 1 ≤ v0 := by
        have : g.val 0 0 ≠ 0 := by
          intro h; rw [h] at h00; omega
        exact Int.one_le_abs this
      rcases eq_or_lt_of_le hv1 with h1 | h1
      · refine Subgroup.subset_closure ⟨hg, fun i j => ?_⟩
        have hz : ∀ i ∈ Finset.univ.erase (0 : Fin (n+1)), g.val i 0 = 0 := by
          have hs : ∑ i ∈ Finset.univ.erase (0 : Fin (n+1)), g.val i 0 * g.val i 0 = 0 := by
            rw [← h1] at hv2; omega
          intro i hi
          exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 hs i hi)
        suffices |g.val i j| ≤ 1 by omega
        by_cases hj : j = 0
        · subst hj
          by_cases hi : i = 0
          · subst hi; omega
          · rw [hz i (by simp [hi])]; simp
        have h0j : g.val 0 j = 0 := by
          have h := col 0 j
          rw [split, Finset.sum_eq_zero (fun i hi => by rw [hz i hi, zero_mul])] at h
          simp [Q, Ne.symm hj] at h
          rcases h with h | h
          · rw [h] at hv0; simp at hv0; omega
          · exact h
        by_cases hi : i = 0
        · subst hi; rw [h0j]; simp
        have h := col j j
        rw [split, h0j] at h
        simp [Q, hj] at h
        have := Finset.single_le_sum (f := fun i => g.val i j * g.val i j) (fun i _ => mul_self_nonneg _)
          (show i ∈ Finset.univ.erase 0 by simp [hi])
        have le1 : g.val i j * g.val i j ≤ 1 := by
          have t : g.val i j * g.val i j ≤ ∑ i ∈ Finset.univ.erase 0, g.val i j * g.val i j := this
          have e := col j j
          rw [split, h0j, show Q j j = -1 by simp [Q, hj], zero_mul, zero_sub, neg_inj] at e
          omega
        rw [abs_le]
        constructor <;> nlinarith only [le1]
      · have hne : (Finset.univ.erase (0 : Fin (n+1))).Nonempty :=
          ⟨Fin.last n, by simp [Fin.ext_iff]; omega⟩
        let w : Fin (n+1) → ℤ := fun i => |g.val i 0|
        obtain ⟨a, ha, ma⟩ := Finset.exists_max_image _ w hne
        have c1 : ((Finset.univ.erase (0 : Fin (n+1))).erase a).card = n - 1 := by
          rw [Finset.card_erase_of_mem ha]; simp
        obtain ⟨b, hb, mb⟩ := Finset.exists_max_image _ w (Finset.card_pos.1 (by rw [c1]; omega))
        have c2 : (((Finset.univ.erase (0 : Fin (n+1))).erase a).erase b).card = n - 2 := by
          rw [Finset.card_erase_of_mem hb, c1]; omega
        obtain ⟨c, hc, mc⟩ := Finset.exists_max_image _ w (Finset.card_pos.1 (by rw [c2]; omega))
        have c3 : ((((Finset.univ.erase (0 : Fin (n+1))).erase a).erase b).erase c).card = n - 3 := by
          rw [Finset.card_erase_of_mem hc, c2]; omega
        have hbm := Finset.mem_of_mem_erase hb
        have hcm := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
        have hba : b ≠ a := Finset.ne_of_mem_erase hb
        have hcb : c ≠ b := Finset.ne_of_mem_erase hc
        have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
        have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
        have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hbm
        have hc0 : c ≠ 0 := Finset.ne_of_mem_erase hcm
        have hab := mb c (Finset.mem_of_mem_erase hc)
        have hba' := ma b hbm
        have hsq : ∀ i, g.val i 0 * g.val i 0 = w i * w i := fun i => (abs_mul_abs_self _).symm
        have key : v0 < w a + w b + w c := by
          by_contra hcon
          push_neg at hcon
          have hs : ∑ i ∈ Finset.univ.erase (0 : Fin (n+1)), g.val i 0 * g.val i 0
              ≤ w a * w a + w b * w b + 5 * (w c * w c) := by
            rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hb, ← Finset.add_sum_erase _ _ hc]
            have := Finset.sum_le_card_nsmul ((((Finset.univ.erase (0 : Fin (n+1))).erase a).erase b).erase c)
              (fun i => g.val i 0 * g.val i 0) (w c * w c) (fun i hi => by
                rw [hsq]
                exact mul_self_le_mul_self (abs_nonneg _) (mc i (Finset.mem_of_mem_erase hi)))
            rw [c3, nsmul_eq_mul] at this
            have h4 : ((n-3 : ℕ) : ℤ) * (w c * w c) ≤ 4 * (w c * w c) :=
              mul_le_mul_of_nonneg_right (by omega) (mul_self_nonneg _)
            rw [hsq a, hsq b, hsq c]
            omega
          have wc0 : 0 ≤ w c := abs_nonneg _
          have wac : w c ≤ w a := le_trans hab hba'
          have e1 : w a * w a ≤ (v0 - w b - w c) * (v0 - w b - w c) :=
            mul_self_le_mul_self (abs_nonneg _) (by omega)
          have e2 : (w b - w c) * (w b + 2 * w c - v0) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
          have e3 : v0 * v0 - 1 ≤ (v0 - 2 * w c) * (v0 - 2 * w c) + 6 * (w c * w c) := by
            have i1 : (v0 - w b - w c) * (v0 - w b - w c) + w b * w b
                = (v0 - 2 * w c) * (v0 - 2 * w c) + w c * w c + 2 * ((w b - w c) * (w b + 2 * w c - v0)) := by ring
            have i2 : ∑ i ∈ Finset.univ.erase (0 : Fin (n+1)), g.val i 0 * g.val i 0 = v0 * v0 - 1 := by omega
            linarith only [i1, i2, hs, e1, e2]
          have e4 : w c = 0 := by
            by_contra h
            have c1' : 1 ≤ w c := by omega
            have c3' : 3 * w c ≤ v0 := by omega
            have p1 : w c * (3 * w c) ≤ w c * v0 := mul_le_mul_of_nonneg_left c3' wc0
            have p2 : 1 * 1 ≤ w c * w c := mul_le_mul c1' c1' (by omega) wc0
            have i3 : (v0 - 2 * w c) * (v0 - 2 * w c) + 6 * (w c * w c)
                = v0 * v0 - 4 * (w c * v0) + 10 * (w c * w c) := by ring
            have i4 : w c * (3 * w c) = 3 * (w c * w c) := by ring
            linarith only [e3, i3, i4, p1, p2]
          have e5 : w b = 0 := by
            by_contra h
            have : 0 ≤ w b := abs_nonneg _
            have : 1 ≤ w b := by omega
            have : w b ≤ w a := hba'
            rw [e4] at hs hcon
            have : w a * w a + w b * w b ≤ v0 * v0 - 2 := by nlinarith
            omega
          rw [e4, e5] at hs
          have wa0 : 0 ≤ w a := abs_nonneg _
          have : w a ≤ v0 - 1 := by
            by_contra h
            have : v0 * v0 ≤ w a * w a := mul_self_le_mul_self (by omega) (by omega)
            have : w a = v0 := by rw [e4, e5] at hcon; omega
            have hb1 : ∑ i ∈ Finset.univ.erase (0 : Fin (n+1)), g.val i 0 * g.val i 0 = v0 * v0 - 1 := by omega
            have := Finset.single_le_sum (f := fun i => g.val i 0 * g.val i 0) (fun i _ => mul_self_nonneg _) ha
            beta_reduce at this
            rw [hsq a] at this
            omega
          have : w a * w a ≤ (v0-1) * (v0-1) := mul_self_le_mul_self wa0 this
          nlinarith
        let d : Fin (n+1) → ℤ := fun i =>
          if i = 0 then (if 0 ≤ g.val i 0 then 1 else -1) else (if 0 ≤ g.val i 0 then -1 else 1)
        have dd : ∀ i, d i * d i = 1 := fun i => by simp only [d]; split_ifs <;> simp
        have DD : diagonal d * diagonal d = 1 := by
          rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact dd i
        let D : (Matrix (Fin (n+1)) (Fin (n+1)) ℤ)ˣ := ⟨diagonal d, diagonal d, DD, DD⟩
        have DS : D ∈ S := by
          refine ⟨(hG D).2 ?_, fun i j => ?_⟩
          · show (diagonal d)ᵀ * Q * diagonal d = Q
            simp only [Q, diagonal_transpose, diagonal_mul_diagonal]
            congr 1; funext i; rw [mul_right_comm, dd, one_mul]
          · show |diagonal d i j| ≤ 2
            rw [diagonal_apply]; simp only [d]; split_ifs <;> simp
        let u : Fin (n+1) → ℤ := fun i => if i = 0 ∨ i = a ∨ i = b ∨ i = c then 1 else 0
        have usum : ∀ f : Fin (n+1) → ℤ, ∑ i, u i * f i = f 0 + f a + f b + f c := by
          intro f
          have : ∀ i, u i * f i = (if i = 0 then f i else 0) + (if i = a then f i else 0)
              + (if i = b then f i else 0) + (if i = c then f i else 0) := by
            intro i
            simp only [u]
            by_cases e0 : i = 0
            · subst e0; simp [Ne.symm ha0, Ne.symm hb0, Ne.symm hc0]
            by_cases ea : i = a
            · subst ea; simp [ha0, Ne.symm hba, Ne.symm hca]
            by_cases eb : i = b
            · subst eb; simp [hb0, hba, Ne.symm hcb]
            by_cases ec : i = c
            · subst ec; simp [hc0, hca, hcb]
            simp [e0, ea, eb, ec]
          simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        have Qu : ∀ i, (Q *ᵥ u) i = (if i = 0 then 1 else -1) * u i := fun i => by
          simp only [Q, mulVec_diagonal]
        have uQu : u ⬝ᵥ (Q *ᵥ u) = -2 := by
          simp only [dotProduct]
          rw [usum, Qu, Qu, Qu, Qu]
          simp [u, ha0, hb0, hc0]
        let M := 1 + vecMulVec (Q *ᵥ u) u
        have MM : M * M = 1 := by
          simp only [M, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
            vecMulVec_mul_vecMulVec, uQu]
          ext i j
          simp [vecMulVec_apply]; ring
        have MQ : Mᵀ * Q * M = Q := by
          have t : Mᵀ = 1 + vecMulVec u (Q *ᵥ u) := by
            simp only [M, transpose_add, transpose_one, transpose_vecMulVec]
          have k : Mᵀ * Q = Q * M := by
            have q1 : (Q *ᵥ u) ᵥ* Q = u := by
              rw [← mulVec_transpose, hQT, mulVec_mulVec, hQQ, one_mulVec]
            have q2 : Q *ᵥ (Q *ᵥ u) = u := by rw [mulVec_mulVec, hQQ, one_mulVec]
            rw [t]
            simp only [M, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
              vecMulVec_mul, mul_vecMulVec, q1, q2]
          rw [k, Matrix.mul_assoc, MM, Matrix.mul_one]
        let R : (Matrix (Fin (n+1)) (Fin (n+1)) ℤ)ˣ := ⟨M, M, MM, MM⟩
        have RS : R ∈ S := by
          refine ⟨(hG R).2 MQ, fun i j => ?_⟩
          show |(1 + vecMulVec (Q *ᵥ u) u : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) i j| ≤ 2
          rw [Matrix.add_apply, vecMulVec_apply, Qu, one_apply]
          simp only [u]
          split_ifs <;> simp
        have hh : R * D * g ∈ G := G.mul_mem (G.mul_mem RS.1 DS.1) hg
        have val : (R * D * g).val 0 0 = 2 * v0 - (w a + w b + w c) := by
          have e : (R * D * g).val = diagonal d * g.val + vecMulVec (Q *ᵥ u) u * (diagonal d * g.val) := by
            show M * diagonal d * g.val = _
            simp only [M, Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul]
          have dg : ∀ i, (diagonal d * g.val) i 0 = d i * g.val i 0 := fun i => diagonal_mul _ _ _ _
          have d0 : d 0 * g.val 0 0 = v0 := by
            simp only [d, if_true, hv0]
            split_ifs with h
            · rw [abs_of_nonneg h, one_mul]
            · rw [abs_of_neg (by omega), neg_one_mul]
          have di : ∀ i, i ≠ 0 → d i * g.val i 0 = -w i := by
            intro i hi
            simp only [d, if_neg hi, w]
            split_ifs with h
            · rw [abs_of_nonneg h, neg_one_mul]
            · rw [abs_of_neg (by omega), one_mul, neg_neg]
          rw [e, Matrix.add_apply, dg, Matrix.mul_apply]
          simp only [vecMulVec_apply, mul_assoc, ← Finset.mul_sum, dg]
          rw [usum (fun i => d i * g.val i 0), Qu, d0, di a ha0, di b hb0, di c hc0]
          simp [u]; ring
        have bound : w a + w b + w c < 3 * v0 := by
          have hw : ∀ i, i ≠ 0 → w i < v0 := by
            intro i hi
            by_contra h
            have : v0 * v0 ≤ w i * w i := mul_self_le_mul_self (by omega) (by omega)
            have := Finset.single_le_sum (f := fun i => g.val i 0 * g.val i 0) (fun i _ => mul_self_nonneg _)
              (show i ∈ Finset.univ.erase 0 by simp [hi])
            beta_reduce at this
            rw [hsq i] at this
            omega
          have := hw a ha0
          have := hw b hb0
          have := hw c hc0
          omega
        have lt : ((R * D * g).val 0 0).natAbs < N := by
          have nv : ((g.val 0 0).natAbs : ℤ) = v0 := by rw [hv0, Int.natCast_natAbs]
          rw [← hN, val]
          omega
        have := ih _ lt _ hh rfl
        have m := Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.subset_closure RS) (Subgroup.subset_closure DS))) this
        rwa [inv_mul_cancel_left] at m
  have eq : G = Subgroup.closure S :=
    le_antisymm (fun g hg => main _ g hg rfl) ((Subgroup.closure_le G).2 fun g hg => hg.1)
  refine ⟨eq, ?_⟩
  have fin : S.Finite := by
    have : {M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ | ∀ i j, M i j ∈ Set.Icc (-2 : ℤ) 2}.Finite :=
      Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc _ _
    refine (this.preimage (f := Units.val) Units.val_injective.injOn).subset fun g hg i j => ?_
    exact abs_le.1 (hg.2 i j)
  rw [eq]
  exact ⟨fin.toFinset, by rw [fin.coe_toFinset]⟩

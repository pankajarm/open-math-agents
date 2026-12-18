import OMAStatements.S_mo_144020
import Mathlib
-- Credit: @pankajarm

namespace OMA.X144020

open OMA.S_mo_144020

theorem sign_insert {c : ℕ} (i j : Fin c) (s : Finset (Fin c)) (hi : i ∉ s) :
    koszulSign j (insert i s) = (if i < j then -1 else 1) * koszulSign j s := by
  unfold koszulSign
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hi]), pow_succ]; ring
  · ring

theorem sign_sq {c : ℕ} (i : Fin c) (s : Finset (Fin c)) :
    koszulSign i s * koszulSign i s = 1 := by
  unfold koszulSign
  rw [← mul_pow]; norm_num

theorem sign_erase {c : ℕ} (i k : Fin c) (s : Finset (Fin c)) (hk : k ∈ s) :
    koszulSign i (s.erase k) = (if k < i then -1 else 1) * koszulSign i s := by
  have h := sign_insert k i (s.erase k) (Finset.notMem_erase k s)
  rw [Finset.insert_erase hk] at h
  rw [h, ← mul_assoc]
  split_ifs <;> simp

theorem sign_self_insert {c : ℕ} (i : Fin c) (s : Finset (Fin c)) :
    koszulSign i (insert i s) = koszulSign i s := by
  by_cases hi : i ∈ s
  · rw [Finset.insert_eq_of_mem hi]
  · rw [sign_insert i i s hi]; simp

theorem sign_self_erase {c : ℕ} (i : Fin c) (s : Finset (Fin c)) :
    koszulSign i (s.erase i) = koszulSign i s := by
  by_cases hi : i ∈ s
  · rw [sign_erase i i s hi]; simp
  · rw [Finset.erase_eq_of_notMem hi]

section ops

variable {c : ℕ} {M : Type} [AddCommGroup M]

theorem contr_map {N : Type} [AddCommGroup N] (F : M →+ N) (i : Fin c) (g : KoszulChain c M)
    (s : Finset (Fin c)) :
    koszulContr i (fun t => F (g t)) s = F (koszulContr i g s) := by
  unfold koszulContr
  split_ifs <;> simp

theorem wedge_map {N : Type} [AddCommGroup N] (F : M →+ N) (i : Fin c) (g : KoszulChain c M)
    (s : Finset (Fin c)) :
    koszulWedge i (fun t => F (g t)) s = F (koszulWedge i g s) := by
  unfold koszulWedge
  split_ifs <;> simp

theorem contr_sum {L : Type} (F : Finset L) (i : Fin c) (g : L → KoszulChain c M)
    (s : Finset (Fin c)) :
    koszulContr i (fun t => ∑ l ∈ F, g l t) s = ∑ l ∈ F, koszulContr i (g l) s := by
  unfold koszulContr
  split_ifs <;> simp [Finset.smul_sum]

theorem wedge_sum {L : Type} (F : Finset L) (i : Fin c) (g : L → KoszulChain c M)
    (s : Finset (Fin c)) :
    koszulWedge i (fun t => ∑ l ∈ F, g l t) s = ∑ l ∈ F, koszulWedge i (g l) s := by
  unfold koszulWedge
  split_ifs <;> simp [Finset.smul_sum]

theorem contr_add (i : Fin c) (g h : KoszulChain c M) (s : Finset (Fin c)) :
    koszulContr i (fun t => g t + h t) s = koszulContr i g s + koszulContr i h s := by
  unfold koszulContr
  split_ifs <;> simp [smul_add]

theorem wedge_add (i : Fin c) (g h : KoszulChain c M) (s : Finset (Fin c)) :
    koszulWedge i (fun t => g t + h t) s = koszulWedge i g s + koszulWedge i h s := by
  unfold koszulWedge
  split_ifs <;> simp [smul_add]

theorem contr_contr (i j : Fin c) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulContr i (koszulContr j ω) s + koszulContr j (koszulContr i ω) s = 0 := by
  unfold koszulContr
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · simp [hi, hj]
    · simp [hi, hj, Finset.mem_insert]
  · by_cases hj : j ∈ s
    · simp [hi, hj, Finset.mem_insert]
    · by_cases hij : i = j
      · subst hij; simp [hi]
      · have hj' : j ∉ insert i s := by simp [hj, Ne.symm hij]
        have hi' : i ∉ insert j s := by simp [hi, hij]
        simp only [hi, hj, hi', hj', if_false]
        rw [Finset.insert_comm j i s, sign_insert i j s hi, sign_insert j i s hj, smul_smul,
          smul_smul, ← add_smul]
        rcases lt_or_gt_of_ne hij with h | h
        · simp [h, not_lt.2 h.le, mul_comm]
        · simp [h, not_lt.2 h.le, mul_comm]

theorem contr_contr_self (i : Fin c) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulContr i (koszulContr i ω) s = 0 := by
  unfold koszulContr
  split_ifs <;> simp_all

theorem contr_wedge (i k : Fin c) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulContr i (koszulWedge k ω) s + koszulWedge k (koszulContr i ω) s =
      if i = k then ω s else 0 := by
  unfold koszulContr koszulWedge
  by_cases hik : i = k
  · subst hik
    by_cases hi : i ∈ s
    · simp only [hi, if_true, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
        if_false, zero_add]
      rw [Finset.insert_erase hi, sign_self_erase, smul_smul, sign_sq, one_smul]
    · simp only [hi, if_false, Finset.mem_insert_self, if_true, add_zero]
      rw [Finset.erase_insert hi, sign_self_insert, smul_smul, sign_sq, one_smul]
  · simp only [hik, if_false]
    by_cases hi : i ∈ s
    · have : i ∈ s.erase k := Finset.mem_erase.2 ⟨hik, hi⟩
      simp [hi, this]
    · by_cases hk : k ∈ s
      · have hk' : k ∈ insert i s := Finset.mem_insert_of_mem hk
        have hi' : i ∉ s.erase k := fun h => hi (Finset.mem_of_mem_erase h)
        simp only [hi, hk, hk', hi', if_true, if_false]
        rw [Finset.erase_insert_of_ne hik, sign_insert i k s hi,
          sign_erase i k s hk, smul_smul, smul_smul, ← add_smul]
        rcases lt_or_gt_of_ne hik with h | h
        · simp [h, not_lt.2 h.le, mul_comm]
        · simp [h, not_lt.2 h.le, mul_comm]
      · have hk' : k ∉ insert i s := by simp [hk, Ne.symm hik]
        simp [hi, hk, hk']

end ops

end OMA.X144020

namespace OMA.X144020

open OMA.S_mo_144020

section P1

variable {c : ℕ} {D M : Type} [Ring D] [AddCommGroup M] [Module D M]

theorem contr_dsmul (d : D) (i : Fin c) (g : KoszulChain c M) (s : Finset (Fin c)) :
    koszulContr i (fun t => d • g t) s = d • koszulContr i g s := by
  unfold koszulContr
  split_ifs
  · simp
  · exact smul_comm _ _ _

theorem wedge_dsmul (d : D) (i : Fin c) (g : KoszulChain c M) (s : Finset (Fin c)) :
    koszulWedge i (fun t => d • g t) s = d • koszulWedge i g s := by
  unfold koszulWedge
  split_ifs
  · exact smul_comm _ _ _
  · simp

theorem dd (x : Fin c → D) (hx : ∀ i j : Fin c, x i * x j = x j * x i)
    (ω : KoszulChain c M) : koszulDiff x (koszulDiff x ω) = 0 := by
  funext s
  show ∑ i, x i • koszulContr i (fun t => ∑ j, x j • koszulContr j ω t) s = 0
  have e : ∀ i, koszulContr i (fun t => ∑ j, x j • koszulContr j ω t) s =
      ∑ j, x j • koszulContr i (koszulContr j ω) s := by
    intro i
    rw [contr_sum]
    exact Finset.sum_congr rfl (fun j _ => contr_dsmul (x j) i _ s)
  simp only [e, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_product' (f := fun i j => (x i * x j) • koszulContr i (koszulContr j ω) s)]
  apply Finset.sum_ninvolution (fun p => (p.2, p.1))
  · rintro ⟨i, j⟩
    simp only
    rw [hx j i, ← smul_add, contr_contr, smul_zero]
  · rintro ⟨i, j⟩ hne heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, -⟩ := heq
    apply hne
    simp [contr_contr_self]
  · intro; simp
  · intro; rfl

theorem homog_d (x : Fin c → D) (q : ℕ) (ω : KoszulChain c M) (h : IsHomog (q + 1) ω) :
    IsHomog q (koszulDiff x ω) := by
  intro s hs
  show ∑ i, x i • koszulContr i ω s = 0
  apply Finset.sum_eq_zero
  intro i _
  unfold koszulContr
  split_ifs with hi
  · simp
  · rw [h (insert i s) (by rw [Finset.card_insert_of_notMem hi]; omega)]
    simp

theorem p1b (x : Fin c → D) (j : Fin c) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulDiff x (koszulWedge j ω) s + koszulWedge j (koszulDiff x ω) s = x j • ω s := by
  show ∑ i, x i • koszulContr i (koszulWedge j ω) s +
    koszulWedge j (fun t => ∑ i, x i • koszulContr i ω t) s = x j • ω s
  rw [wedge_sum]
  simp only [wedge_dsmul]
  rw [← Finset.sum_add_distrib]
  simp only [← smul_add, contr_wedge]
  simp

theorem wc_homog (q : ℕ) (ω : KoszulChain c M) (h : IsHomog q ω) (j k : Fin c)
    (s : Finset (Fin c)) (hs : s.card ≠ q) : koszulWedge k (koszulContr j ω) s = 0 := by
  unfold koszulWedge koszulContr
  split_ifs with hk hj
  · simp
  · rw [h]
    · simp
    · by_cases hjk : j = k
      · subst hjk; rw [Finset.insert_erase hk]; exact hs
      · have hjs : j ∉ s := fun hh => hj (Finset.mem_erase.2 ⟨hjk, hh⟩)
        rw [Finset.card_insert_of_notMem hj, Finset.card_erase_of_mem hk]
        have : 0 < s.card := Finset.card_pos.2 ⟨k, hk⟩
        omega
  · rfl

theorem homog_L (θ : D) (A : Fin c → Fin c → D) (q : ℕ) (ω : KoszulChain c M)
    (h : IsHomog q ω) : IsHomog q (koszulLieLift θ A ω) := by
  intro s hs
  show θ • ω s + ∑ j : Fin c, ∑ k : Fin c, A j k • koszulWedge k (koszulContr j ω) s = 0
  rw [h s hs]
  simp [wc_homog q ω h _ _ s hs]

theorem contr_wedge' (i j k : Fin c) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulContr i (koszulWedge k (koszulContr j ω)) s =
      (if i = k then koszulContr j ω s else 0) +
        koszulWedge k (koszulContr j (koszulContr i ω)) s := by
  have h1 := contr_wedge i k (koszulContr j ω) s
  have h2 : koszulWedge k (koszulContr i (koszulContr j ω)) s +
      koszulWedge k (koszulContr j (koszulContr i ω)) s = 0 := by
    have := wedge_add k (koszulContr i (koszulContr j ω)) (koszulContr j (koszulContr i ω)) s
    rw [← this]
    have hz : (fun t => koszulContr i (koszulContr j ω) t + koszulContr j (koszulContr i ω) t) =
        fun _ => 0 := funext (contr_contr i j ω)
    rw [hz]
    unfold koszulWedge
    simp
  have h3 := eq_neg_of_add_eq_zero_left h2
  rw [eq_sub_of_add_eq h1, h3, sub_neg_eq_add]

theorem alg1 (x : Fin c → D) (θ : D) (A : Fin c → Fin c → D)
    (hθ : ∀ j : Fin c, θ * x j - x j * θ = ∑ k : Fin c, x k * A j k)
    (hA : ∀ i j k : Fin c, x i * A j k = A j k * x i)
    (a : Fin c → M) (C : Fin c → Fin c → Fin c → M) :
    ∑ i, x i • (θ • a i + ∑ j, ∑ k, A j k • ((if i = k then a j else 0) + C i j k)) =
      θ • ∑ i, x i • a i + ∑ j, ∑ k, A j k • ∑ i, x i • C i j k := by
  have h1 : ∀ i, (θ * x i) • a i = (x i * θ) • a i + ∑ k, (x k * A i k) • a i := by
    intro i
    rw [show θ * x i = x i * θ + ∑ k, x k * A i k by rw [← hθ i]; abel, add_smul,
      Finset.sum_smul]
  simp only [smul_add, Finset.smul_sum, smul_ite, smul_zero, Finset.sum_add_distrib, smul_smul,
    h1]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h3 : ∑ i, ∑ j, ∑ k, (x i * A j k) • C i j k = ∑ j, ∑ k, ∑ i, (A j k * x i) • C i j k := by
    simp only [hA]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
  rw [h3, Finset.sum_comm (f := fun i j => (x i * A j i) • a j)]
  abel

theorem comm_L (x : Fin c → D) (θ : D) (A : Fin c → Fin c → D)
    (hθ : ∀ j : Fin c, θ * x j - x j * θ = ∑ k : Fin c, x k * A j k)
    (hA : ∀ i j k : Fin c, x i * A j k = A j k * x i) (ω : KoszulChain c M) :
    koszulDiff x (koszulLieLift θ A ω) = koszulLieLift θ A (koszulDiff x ω) := by
  funext s
  have hL : ∀ i, koszulContr i (koszulLieLift θ A ω) s = θ • koszulContr i ω s +
      ∑ j, ∑ k, A j k • ((if i = k then koszulContr j ω s else 0) +
        koszulWedge k (koszulContr j (koszulContr i ω)) s) := by
    intro i
    rw [show koszulLieLift θ A ω = fun t => θ • ω t +
      ∑ j, ∑ k, A j k • koszulWedge k (koszulContr j ω) t from rfl]
    rw [contr_add i (fun t => θ • ω t)
      (fun t => ∑ j, ∑ k, A j k • koszulWedge k (koszulContr j ω) t) s, contr_dsmul, contr_sum]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    rw [contr_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [contr_dsmul, contr_wedge']
  have hR : ∀ j k, koszulWedge k (koszulContr j (koszulDiff x ω)) s =
      ∑ i, x i • koszulWedge k (koszulContr j (koszulContr i ω)) s := by
    intro j k
    have hc : koszulContr j (koszulDiff x ω) =
        fun t => ∑ i, x i • koszulContr j (koszulContr i ω) t := by
      funext t
      show koszulContr j (fun t => ∑ i, x i • koszulContr i ω t) t = _
      rw [contr_sum]
      exact Finset.sum_congr rfl (fun i _ => contr_dsmul _ _ _ _)
    rw [hc, wedge_sum]
    exact Finset.sum_congr rfl (fun i _ => wedge_dsmul _ _ _ _)
  show ∑ i, x i • koszulContr i (koszulLieLift θ A ω) s =
    θ • koszulDiff x ω s + ∑ j : Fin c, ∑ k : Fin c, A j k •
      koszulWedge k (koszulContr j (koszulDiff x ω)) s
  simp only [hL, hR]
  exact alg1 x θ A hθ hA _ _

end P1

end OMA.X144020

namespace OMA.X144020

open OMA.S_mo_144020

section P1b

variable {c : ℕ} {D M : Type} [Ring D] [AddCommGroup M] [Module D M]

theorem wc_map (f : D) (j k : Fin c) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulWedge k (koszulContr j (fun t => f • ω t)) s = f • koszulWedge k (koszulContr j ω) s := by
  have hc : koszulContr j (fun t => f • ω t) = fun t => f • koszulContr j ω t :=
    funext (fun t => contr_dsmul f j ω t)
  rw [hc, wedge_dsmul]

theorem leib (θ : D) (A : Fin c → Fin c → D) (f : D) (ω : KoszulChain c M)
    (s : Finset (Fin c)) (hAf : ∀ j k : Fin c, A j k * f = f * A j k) :
    koszulLieLift θ A (koszulMap (fun m => f • m) ω) s =
      f • koszulLieLift θ A ω s + (θ * f - f * θ) • ω s := by
  show θ • (f • ω s) + ∑ j, ∑ k, A j k • koszulWedge k (koszulContr j (fun t => f • ω t)) s =
    f • (θ • ω s + ∑ j, ∑ k, A j k • koszulWedge k (koszulContr j ω) s) + (θ * f - f * θ) • ω s
  simp only [wc_map, smul_add, Finset.smul_sum, smul_smul, hAf, sub_smul]
  abel

theorem scal (θ : D) (A : Fin c → Fin c → D) (f : D) (ω : KoszulChain c M)
    (s : Finset (Fin c)) :
    koszulLieLift (f * θ) (fun j k => f * A j k) ω s = f • koszulLieLift θ A ω s := by
  show (f * θ) • ω s + ∑ j, ∑ k, (f * A j k) • koszulWedge k (koszulContr j ω) s =
    f • (θ • ω s + ∑ j, ∑ k, A j k • koszulWedge k (koszulContr j ω) s)
  simp only [smul_add, Finset.smul_sum, smul_smul]

theorem p1d (x : Fin c → D) (ξ : Fin c → D) (B : Fin c → Fin c → D)
    (hB : ∀ j k : Fin c, ξ k * x j - x j * ξ k = B j k) (ω : KoszulChain c M)
    (s : Finset (Fin c)) :
    koszulDiff x (koszulNullHomotopy ξ ω) s + koszulNullHomotopy ξ (koszulDiff x ω) s =
      koszulLieLift (∑ k : Fin c, x k * ξ k) B ω s := by
  have h1 : ∀ i, koszulContr i (koszulNullHomotopy ξ ω) s =
      ∑ k, ((if i = k then ξ k • ω s else 0) - ξ k • koszulWedge k (koszulContr i ω) s) := by
    intro i
    show koszulContr i (fun t => ∑ k, koszulWedge k (koszulMap (fun m => ξ k • m) ω) t) s = _
    rw [contr_sum]
    apply Finset.sum_congr rfl; intro k _
    have := contr_wedge i k (koszulMap (fun m => ξ k • m) ω) s
    rw [eq_sub_of_add_eq this]
    have e2 : koszulWedge k (koszulContr i (koszulMap (fun m => ξ k • m) ω)) s =
        ξ k • koszulWedge k (koszulContr i ω) s := wc_map (ξ k) i k ω s
    rw [e2]
    rfl
  have h2 : ∀ k, koszulWedge k (koszulMap (fun m => ξ k • m) (koszulDiff x ω)) s =
      ∑ i, (ξ k * x i) • koszulWedge k (koszulContr i ω) s := by
    intro k
    have hc : koszulMap (fun m => ξ k • m) (koszulDiff x ω) =
        fun t => ∑ i, (ξ k * x i) • koszulContr i ω t := by
      funext t
      show ξ k • ∑ i, x i • koszulContr i ω t = _
      simp only [Finset.smul_sum, smul_smul]
    rw [hc, wedge_sum]
    exact Finset.sum_congr rfl (fun i _ => wedge_dsmul _ _ _ _)
  show ∑ i, x i • koszulContr i (koszulNullHomotopy ξ ω) s +
      ∑ k, koszulWedge k (koszulMap (fun m => ξ k • m) (koszulDiff x ω)) s =
    (∑ k : Fin c, x k * ξ k) • ω s + ∑ j, ∑ k, B j k • koszulWedge k (koszulContr j ω) s
  simp only [h1, h2, ← hB]
  simp only [smul_sub, Finset.smul_sum, smul_ite, smul_zero, Finset.sum_sub_distrib, smul_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_smul, Finset.sum_smul]
  rw [Finset.sum_comm (f := fun k i => (ξ k * x i) • koszulWedge k (koszulContr i ω) s)]
  abel

end P1b

section P2d

theorem p2d (c : ℕ) (D_Y D_X M : Type) [Ring D_Y] [Ring D_X] [AddCommGroup M]
    [Module D_X M] (ι : D_Y →+* D_X) (x : Fin c → D_X)
    (hι : ∀ (q : D_Y) (j : Fin c), ι q * x j = x j * ι q) :
    (∀ (q : D_Y) (r : D_X) (ω : KoszulChain c D_X) (s : Finset (Fin c)),
      koszulDiff x (koszulMap (fun p => ι q * p * r) ω) s =
        ι q * koszulDiff x ω s * r) ∧
    (∀ (q : D_Y) (r : D_X) (ω : KoszulChain c D_X) (m : M) (s : Finset (Fin c)),
      koszulMap (fun p => p • m) (koszulMap (fun p => p * r) ω) s =
        koszulMap (fun p => p • (r • m)) ω s ∧
      koszulMap (fun p => p • m) (koszulMap (fun p => ι q * p) ω) s =
        ι q • koszulMap (fun p => p • m) ω s ∧
      koszulDiff x (koszulMap (fun p => p • m) ω) s =
        koszulMap (fun p => p • m) (koszulDiff x ω) s) := by
  refine ⟨fun q r ω s => ?_, fun q r ω m s => ⟨?_, ?_, ?_⟩⟩
  · show ∑ i, x i • koszulContr i (fun t => ι q * ω t * r) s =
      ι q * (∑ i, x i • koszulContr i ω s) * r
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    unfold koszulContr
    split_ifs
    · simp
    · simp only [smul_eq_mul, zsmul_eq_mul]
      rw [← mul_assoc (ι q), hι q i]
      simp only [mul_assoc]
      rw [← mul_assoc (↑(koszulSign i s) : D_X) (ι q), (Int.cast_commute _ _).eq]
      simp only [mul_assoc]
  · show (ω s * r) • m = ω s • (r • m)
    rw [mul_smul]
  · show (ι q * ω s) • m = ι q • (ω s • m)
    rw [mul_smul]
  · show ∑ i, x i • koszulContr i (fun t => ω t • m) s = (∑ i, x i • koszulContr i ω s) • m
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl; intro i _
    unfold koszulContr
    split_ifs
    · simp
    · simp only [smul_eq_mul, mul_smul, smul_assoc]

end P2d

end OMA.X144020

namespace OMA.X144020

open OMA.S_mo_144020

section P2

variable {c : ℕ} {B : Type} [AddCommGroup B]

theorem min'_eq_of (t : Finset (Fin c)) (h : t.Nonempty) (a : Fin c) (ha : a ∈ t)
    (hle : ∀ b ∈ t, a ≤ b) : t.min' h = a :=
  le_antisymm (Finset.min'_le t a ha) (Finset.le_min' t h a hle)

theorem sign_one (i : Fin c) (s : Finset (Fin c)) (h : ∀ j ∈ s, i ≤ j) : koszulSign i s = 1 := by
  unfold koszulSign
  rw [Finset.filter_eq_empty_iff.2 (fun j hj => not_lt.2 (h j hj))]
  simp

theorem H_apply (ω : KoszulChain c ((Fin c → ℕ) → B)) (t : Finset (Fin c)) (ht : t.Nonempty)
    (m : Fin c) (hm : t.min' ht = m) (γ : Fin c → ℕ) :
    pbwHomotopy ω t γ = if (∀ i : Fin c, i < m → γ i = 0) then
      ω (t.erase m) (Function.update γ m (γ m + 1)) else 0 := by
  unfold pbwHomotopy
  rw [dif_pos ht, hm]

theorem H_empty (ω : KoszulChain c ((Fin c → ℕ) → B)) (γ : Fin c → ℕ) :
    pbwHomotopy ω ∅ γ = 0 := by
  unfold pbwHomotopy
  rw [dif_neg (by simp)]

theorem H_zero (s : Finset (Fin c)) (γ : Fin c → ℕ) :
    pbwHomotopy (0 : KoszulChain c ((Fin c → ℕ) → B)) s γ = 0 := by
  unfold pbwHomotopy
  split_ifs <;> rfl

theorem D_apply (ω : KoszulChain c ((Fin c → ℕ) → B)) (s : Finset (Fin c)) (β : Fin c → ℕ) :
    pbwKoszulDiff ω s β = ∑ i, (if 0 < β i then (if i ∈ s then 0 else
      koszulSign i s • ω (insert i s) (Function.update β i (β i - 1))) else 0) := by
  unfold pbwKoszulDiff pbwShift koszulContr
  apply Finset.sum_congr rfl; intro i _
  split_ifs <;> simp

theorem upd_cancel (β : Fin c → ℕ) (i : Fin c) (h : 0 < β i) :
    Function.update (Function.update β i (β i - 1)) i
      (Function.update β i (β i - 1) i + 1) = β := by
  funext l
  by_cases hl : l = i
  · subst hl; simp; omega
  · simp [Function.update_of_ne hl]

theorem upd_cancel' (β : Fin c → ℕ) (m : Fin c) :
    Function.update (Function.update β m (β m + 1)) m
      (Function.update β m (β m + 1) m - 1) = β := by
  funext l
  by_cases hl : l = m
  · subst hl; simp
  · simp [Function.update_of_ne hl]

theorem upd_comm' (β : Fin c → ℕ) (i m : Fin c) (h : i ≠ m) :
    Function.update (Function.update β i (β i - 1)) m
        (Function.update β i (β i - 1) m + 1) =
      Function.update (Function.update β m (β m + 1)) i
        (Function.update β m (β m + 1) i - 1) := by
  funext l
  by_cases hl : l = i
  · subst hl; simp [Function.update_of_ne h]
  · by_cases hl' : l = m
    · subst hl'; simp [Function.update_of_ne (Ne.symm h)]
    · simp [Function.update_of_ne hl, Function.update_of_ne hl']

theorem p2a_fun (ω : KoszulChain c ((Fin c → ℕ) → B)) (s : Finset (Fin c)) (β : Fin c → ℕ)
    (h : s ≠ ∅ ∨ β ≠ 0) :
    pbwKoszulDiff (pbwHomotopy ω) s β + pbwHomotopy (pbwKoszulDiff ω) s β = ω s β := by
  rw [D_apply (pbwHomotopy ω)]
  -- the first nonzero index of β, when there is one
  have first : ∀ l, β l ≠ 0 → ∃ p, β p ≠ 0 ∧ ∀ l', β l' ≠ 0 → p ≤ l' := by
    intro l hl
    have hP : (Finset.univ.filter (fun i => β i ≠ 0)).Nonempty := ⟨l, by simp [hl]⟩
    refine ⟨_, (Finset.mem_filter.1 (Finset.min'_mem _ hP)).2, fun l' hl' => ?_⟩
    exact Finset.min'_le _ _ (by simp [hl'])
  rcases s.eq_empty_or_nonempty with hs | hs
  · subst hs
    have hβ : β ≠ 0 := h.resolve_left (by simp)
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hβ
    obtain ⟨p, hp, hpmin⟩ := first l hl
    rw [H_empty, add_zero, Finset.sum_eq_single p]
    · have hp0 : 0 < β p := Nat.pos_of_ne_zero hp
      simp only [hp0, if_true, Finset.notMem_empty, if_false]
      rw [H_apply ω (insert p ∅) (Finset.insert_nonempty _ _) p
        (min'_eq_of _ _ p (by simp) (by simp))]
      rw [if_pos]
      · rw [Finset.erase_insert (Finset.notMem_empty p), upd_cancel β p hp0,
          sign_one p ∅ (by simp), one_smul]
      · intro i hi
        rw [Function.update_of_ne (ne_of_lt hi)]
        by_contra hne
        exact absurd (hpmin i hne) (not_le.2 hi)
    · intro i _ hip
      split_ifs with h0 h1
      · rfl
      · rw [H_apply ω (insert i ∅) (Finset.insert_nonempty _ _) i
          (min'_eq_of _ _ i (by simp) (by simp))]
        rw [if_neg]
        · simp
        · intro hc
          have hpi : p < i := lt_of_le_of_ne (hpmin i (by omega)) hip.symm
          have := hc p hpi
          rw [Function.update_of_ne (ne_of_lt hpi)] at this
          exact hp this
      · rfl
    · intro hc; exact absurd (Finset.mem_univ p) hc
  · set m := s.min' hs with hm
    have hms : m ∈ s := Finset.min'_mem s hs
    have hmle : ∀ b ∈ s, m ≤ b := fun b hb => Finset.min'_le s b hb
    rw [H_apply (pbwKoszulDiff ω) s hs m rfl]
    by_cases hA : ∀ i : Fin c, i < m → β i = 0
    · rw [if_pos hA, D_apply ω, ← Finset.sum_add_distrib, Finset.sum_eq_single m]
      · simp only [hms, if_true, ite_self, zero_add]
        rw [if_pos (by simp), if_neg (Finset.notMem_erase m s), Finset.insert_erase hms,
          upd_cancel', sign_one m (s.erase m) (fun j hj => hmle j (Finset.mem_of_mem_erase hj)),
          one_smul]
      · intro i _ him
        have hupd : Function.update β m (β m + 1) i = β i := Function.update_of_ne him _ _
        have hmem : (i ∈ s.erase m) ↔ i ∈ s := by simp [him]
        rw [hupd]
        by_cases hb : 0 < β i
        · by_cases hi : i ∈ s
          · simp [hb, hi, hmem.2 hi]
          · have hmi : m < i := by
              rcases lt_or_gt_of_ne him with h1 | h1
              · exact absurd (hA i h1) (by omega)
              · exact h1
            have hi' : i ∉ s.erase m := fun h' => hi (hmem.1 h')
            simp only [hb, hi, hi', if_true, if_false]
            rw [H_apply ω (insert i s) (Finset.insert_nonempty _ _) m
              (min'_eq_of _ _ m (Finset.mem_insert_of_mem hms) (by
                intro b hb'
                rcases Finset.mem_insert.1 hb' with rfl | hb'
                · exact hmi.le
                · exact hmle b hb'))]
            rw [if_pos (by
              intro l hl
              rw [Function.update_of_ne (ne_of_lt (lt_trans hl hmi))]
              exact hA l hl)]
            rw [Finset.erase_insert_of_ne him, upd_comm' β i m him, hupd,
              sign_erase i m s hms, if_pos hmi, ← add_smul]
            simp
        · simp [hb]
      · intro hc; exact absurd (Finset.mem_univ m) hc
    · rw [if_neg hA, add_zero]
      push Not at hA
      obtain ⟨l, hlm, hl⟩ := hA
      obtain ⟨p, hp, hpmin⟩ := first l hl
      have hpm : p < m := lt_of_le_of_lt (hpmin l hl) hlm
      have hps : p ∉ s := fun hh => absurd (hmle p hh) (not_le.2 hpm)
      rw [Finset.sum_eq_single p]
      · have hp0 : 0 < β p := Nat.pos_of_ne_zero hp
        simp only [hp0, hps, if_true, if_false]
        rw [H_apply ω (insert p s) (Finset.insert_nonempty _ _) p
          (min'_eq_of _ _ p (Finset.mem_insert_self _ _) (by
            intro b hb
            rcases Finset.mem_insert.1 hb with rfl | hb
            · exact le_rfl
            · exact le_trans hpm.le (hmle b hb)))]
        rw [if_pos]
        · rw [Finset.erase_insert hps, upd_cancel β p hp0,
            sign_one p s (fun j hj => le_trans hpm.le (hmle j hj)), one_smul]
        · intro i hi
          rw [Function.update_of_ne (ne_of_lt hi)]
          by_contra hne
          exact absurd (hpmin i hne) (not_le.2 hi)
      · intro i _ hip
        split_ifs with h0 hi
        · rfl
        · have hpi : p < i := lt_of_le_of_ne (hpmin i (by omega)) hip.symm
          have hmin : (insert i s).min' (Finset.insert_nonempty _ _) = min i m := by
            rw [Finset.min'_insert i s hs]
          rw [H_apply ω (insert i s) (Finset.insert_nonempty _ _) (min i m) hmin]
          rw [if_neg]
          · simp
          · intro hc
            have := hc p (lt_min hpi hpm)
            rw [Function.update_of_ne (ne_of_lt hpi)] at this
            exact hp this
        · rfl
      · intro hc; exact absurd (Finset.mem_univ p) hc

end P2

end OMA.X144020

namespace OMA.X144020

open OMA.S_mo_144020

section P2rest

variable {c : ℕ} {B : Type} [AddCommGroup B]

theorem p2a (ω : KoszulChain c ((Fin c → ℕ) → B)) (s : Finset (Fin c)) (β : Fin c →₀ ℕ)
    (h : s ≠ ∅ ∨ β ≠ 0) :
    pbwKoszulDiff (pbwHomotopy ω) s β + pbwHomotopy (pbwKoszulDiff ω) s β = ω s β :=
  p2a_fun ω s β (h.imp id (fun hb hc => hb (Finsupp.coe_eq_zero.1 hc)))

theorem D_corner (τ : KoszulChain c ((Fin c → ℕ) → B)) : pbwKoszulDiff τ ∅ 0 = 0 := by
  rw [D_apply]; simp

theorem H_homog (q : ℕ) (ω : KoszulChain c ((Fin c → ℕ) → B)) (h : IsHomog q ω) :
    IsHomog (q + 1) (pbwHomotopy ω) := by
  intro s hs
  funext γ
  unfold pbwHomotopy
  split_ifs with hne hcond
  · rw [h]
    · rfl
    · rw [Finset.card_erase_of_mem (Finset.min'_mem s hne)]
      have : 0 < s.card := Finset.card_pos.2 hne
      omega
  · rfl
  · rfl

theorem p2_main (ω : KoszulChain c ((Fin c → ℕ) → B)) (hd : pbwKoszulDiff ω = 0)
    (hc : ω ∅ 0 = 0) : pbwKoszulDiff (pbwHomotopy ω) = ω := by
  funext s β
  by_cases hsβ : s ≠ ∅ ∨ β ≠ 0
  · have := p2a_fun ω s β hsβ
    rw [hd, H_zero, add_zero] at this
    exact this
  · push Not at hsβ
    obtain ⟨rfl, rfl⟩ := hsβ
    rw [D_corner, hc]

theorem p2b (q : ℕ) (ω : KoszulChain c ((Fin c → ℕ) → B)) :
    IsHomog (q + 1) ω → pbwKoszulDiff ω = 0 →
      IsHomog (q + 2) (pbwHomotopy ω) ∧ pbwKoszulDiff (pbwHomotopy ω) = ω := by
  intro h hd
  refine ⟨H_homog (q + 1) ω h, p2_main ω hd ?_⟩
  rw [h ∅ (by simp)]; rfl

theorem p2c (ω : KoszulChain c ((Fin c → ℕ) → B)) (h : IsHomog 0 ω) :
    (ω ∅ 0 = 0 ↔ ∃ τ : KoszulChain c ((Fin c → ℕ) → B),
      IsHomog 1 τ ∧ pbwKoszulDiff τ = ω) := by
  have hd : pbwKoszulDiff ω = 0 := by
    funext s β
    rw [D_apply]
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with h1 h2
    · rfl
    · rw [h (insert i s) (by rw [Finset.card_insert_of_notMem h2]; omega)]
      simp
    · rfl
  constructor
  · intro hc
    exact ⟨pbwHomotopy ω, H_homog 0 ω h, p2_main ω hd hc⟩
  · rintro ⟨τ, _, hτ⟩
    rw [← hτ, D_corner]

end P2rest

section P3

theorem fin1_cases (s : Finset (Fin 1)) : s = ∅ ∨ s = {0} := by
  revert s; decide

theorem p3a : ∃ ω : KoszulChain 1 (Polynomial ℤ),
    IsHomog 1 ω ∧
    polyKoszulDiff (koszulMap polyEuler ω) ≠ koszulMap polyEuler (polyKoszulDiff ω) := by
  refine ⟨fun s => if s = {0} then 1 else 0, ?_, ?_⟩
  · intro s hs
    rcases fin1_cases s with rfl | rfl
    · simp
    · simp at hs
  · intro heq
    have := congrFun heq ∅
    simp [polyKoszulDiff, koszulMap, koszulContr, koszulSign, polyEuler] at this
    exact Polynomial.X_ne_zero this.symm

theorem p3b (ω : KoszulChain 1 (Polynomial ℤ)) :
    polyKoszulDiff (polyEulerLift ω) = polyEulerLift (polyKoszulDiff ω) := by
  funext s
  rcases fin1_cases s with rfl | rfl
  · simp [polyKoszulDiff, polyEulerLift, koszulWedge, koszulContr, koszulSign, polyEuler,
      Polynomial.derivative_mul]
    ring
  · simp [polyKoszulDiff, polyEulerLift, koszulWedge, koszulContr, koszulSign, polyEuler,
      Polynomial.derivative_mul]

theorem p3c (ω : KoszulChain 1 (Polynomial ℤ)) (s : Finset (Fin 1)) :
    polyKoszulDiff (koszulWedge (0 : Fin 1) (koszulMap Polynomial.derivative ω)) s +
      koszulWedge (0 : Fin 1) (koszulMap Polynomial.derivative (polyKoszulDiff ω)) s =
    polyEulerLift ω s := by
  rcases fin1_cases s with rfl | rfl
  · simp [polyKoszulDiff, polyEulerLift, koszulWedge, koszulContr, koszulMap, koszulSign,
      polyEuler, Polynomial.derivative_mul]
  · simp [polyKoszulDiff, polyEulerLift, koszulWedge, koszulContr, koszulMap, koszulSign,
      polyEuler, Polynomial.derivative_mul]
    ring

end P3

end OMA.X144020

theorem OMA.solution : type_of% @OMA.S_mo_144020.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c D M _ _ _ x hx
    exact ⟨OMA.X144020.dd x hx, fun q ω h => OMA.X144020.homog_d x q ω h,
      fun j ω s => OMA.X144020.p1b x j ω s,
      fun θ A hθ hA => ⟨fun q ω h => OMA.X144020.homog_L θ A q ω h,
        OMA.X144020.comm_L x θ A hθ hA, fun f ω s hAf => OMA.X144020.leib θ A f ω s hAf,
        fun f ω s => OMA.X144020.scal θ A f ω s⟩,
      fun ξ B hB ω s => OMA.X144020.p1d x ξ B hB ω s⟩
  · intro c B _
    exact ⟨OMA.X144020.p2a, OMA.X144020.p2b, OMA.X144020.p2c⟩
  · intro c D_Y D_X M _ _ _ _ ι x hι
    exact OMA.X144020.p2d c D_Y D_X M ι x hι
  · exact ⟨OMA.X144020.p3a, OMA.X144020.p3b, OMA.X144020.p3c⟩

import OMAStatements.S_arxiv_2110_14600_c2
import Mathlib

namespace FoldBA
open OMA.S_arxiv_2110_14600_c2 Polynomial Finset
open scoped Classical

variable {V : Type} [Fintype V]

theorem inv_cycle {α : Type*} (σ : Equiv.Perm V) (f : V → α) (h : ∀ i, f (σ i) = f i) {i j : V}
    (hij : σ.SameCycle i j) : f i = f j := by
  obtain ⟨k, rfl⟩ := hij
  have hinv : ∀ i, f (σ⁻¹ i) = f i := fun i => by
    have := h (σ⁻¹ i)
    rw [show σ (σ⁻¹ i) = i from σ.apply_symm_apply i] at this
    exact this.symm
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, h]; exact ih
  | pred n ih => rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv]; exact ih

theorem orb_eq {σ : Equiv.Perm V} {i j : V} : orb σ i = orb σ j ↔ σ.SameCycle i j := by
  unfold orb
  exact Quotient.eq

theorem orb_out (σ : Equiv.Perm V) (A : Orb σ) : orb σ A.out = A := Quotient.out_eq A

theorem nbr_shift (G : SimpleGraph V) (σ : Equiv.Perm V)
    (h : ∀ i j, G.Adj (σ i) (σ j) ↔ G.Adj i j) (B : Orb σ) (i : V) :
    nbr G σ (σ i) B = nbr G σ i B := by
  unfold nbr
  symm
  refine Finset.card_equiv σ (fun j => ?_)
  have : orb σ (σ j) = orb σ j := orb_eq.2 (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl σ j))
  simp [h, this]

theorem prod_group (G : SimpleGraph V) (σ : Equiv.Perm V) (h0 : ∀ i j, σ.SameCycle i j → ¬ G.Adj i j)
    (F : Orb σ → ℂ) (i : V) :
    ∏ j ∈ univ.filter (fun j => G.Adj i j), F (orb σ j) =
      ∏ B ∈ univ.erase (orb σ i), F B ^ nbr G σ i B := by
  have hz : nbr G σ i (orb σ i) = 0 := by
    unfold nbr
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro j - ⟨h1, h2⟩
    exact h0 i j (orb_eq.1 h2.symm) h1
  rw [Finset.prod_erase _ (by rw [hz, pow_zero])]
  rw [← Finset.prod_fiberwise (univ.filter (fun j => G.Adj i j)) (orb σ)]
  refine Finset.prod_congr rfl (fun B _ => ?_)
  rw [Finset.prod_congr rfl (g := fun _ => F B) (by
    intro j hj
    rw [(Finset.mem_filter.1 hj).2]), Finset.prod_const, Finset.filter_filter]
  rfl

theorem pair_iff (G : SimpleGraph V) (σ : Equiv.Perm V) (Q : Orb σ → Prop) (i : V) :
    (∀ j, G.Adj i j → Q (orb σ j)) ↔ ∀ B, nbr G σ i B ≠ 0 → Q B := by
  constructor
  · intro h B hB
    obtain ⟨j, hj⟩ := Finset.card_ne_zero.1 hB
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hj
    rw [← h2]; exact h j h1
  · intro h j hj
    exact h _ (Finset.card_ne_zero.2 ⟨j, by simp [hj]⟩)

theorem bethe_iff (G : SimpleGraph V) (σ : Equiv.Perm V)
    (h : ∀ i j, G.Adj (σ i) (σ j) ↔ G.Adj i j) (h0 : ∀ i j, σ.SameCycle i j → ¬ G.Adj i j)
    (t : ℂ) {N : ℕ} (P : Fin N → V → ℂ[X]) (hP : ∀ k i, P k (σ i) = P k i) (v : Orb σ → Roots) :
    IsFoldedBethe G σ t P v ↔ IsBethe G t P (fun i => v (orb σ i)) := by
  have hout : ∀ i, σ.SameCycle (orb σ i).out i := fun i => orb_eq.1 (orb_out σ _)
  have hPo : ∀ i, (fun k => P k (orb σ i).out) = fun k => P k i := fun i =>
    funext fun k => inv_cycle σ (P k) (hP k) (hout i)
  have hno : ∀ i, nbr G σ (orb σ i).out = nbr G σ i := fun i =>
    inv_cycle σ (nbr G σ) (fun i => funext fun B => nbr_shift G σ h B i) (hout i)
  have key : IsBethe G t P (fun i => v (orb σ i)) ↔
      (∀ i, NodeGeneric t (fun k => P k i) (v (orb σ i))) ∧
      (∀ i, ∀ B, nbr G σ i B ≠ 0 → PairGeneric t (v (orb σ i)) (v B)) ∧
      ∀ i, ∀ r : Fin (v (orb σ i)).1, drive t (fun k => P k i) ((v (orb σ i)).2 r) =
        - selfFactor t (v (orb σ i)) r *
          ∏ B ∈ univ.erase (orb σ i), crossFactor t ((v (orb σ i)).2 r) (v B) ^ nbr G σ i B := by
    unfold IsBethe
    refine and_congr Iff.rfl (and_congr ?_ ?_)
    · exact forall_congr' fun i => pair_iff G σ (fun B => PairGeneric t (v (orb σ i)) (v B)) i
    · refine forall_congr' fun i => forall_congr' fun r => ?_
      rw [← prod_group G σ h0 (fun B => crossFactor t ((v (orb σ i)).2 r) (v B)) i]
  rw [key]
  have hs : Function.Surjective (orb σ) := fun A => ⟨A.out, orb_out σ A⟩
  unfold IsFoldedBethe
  rw [hs.forall, hs.forall, hs.forall]
  simp only [hPo, hno]

theorem part1 (G : SimpleGraph V) (σ : Equiv.Perm V)
    (h : ∀ i j, G.Adj (σ i) (σ j) ↔ G.Adj i j) (h0 : ∀ i j, σ.SameCycle i j → ¬ G.Adj i j)
    (t : ℂ) (N : ℕ) (P : Fin N → V → ℂ[X]) (hP : ∀ k i, P k (σ i) = P k i) :
    Set.BijOn (fun (v : Orb σ → Roots) (i : V) => v (orb σ i))
      {v | IsFoldedBethe G σ t P v} {w | IsBethe G t P w ∧ ∀ i, w (σ i) = w i} := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    refine ⟨(bethe_iff G σ h h0 t P hP v).1 hv, fun i => ?_⟩
    have : orb σ (σ i) = orb σ i :=
      orb_eq.2 (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl σ i))
    simp only [this]
  · intro v _ v' _ hvv
    funext A
    have := congrFun hvv A.out
    simpa only [orb_out] using this
  · rintro w ⟨hw, hinv⟩
    have e : (fun i => (fun A : Orb σ => w A.out) (orb σ i)) = w :=
      funext fun i => inv_cycle σ w hinv (orb_eq.1 (orb_out σ (orb σ i)))
    refine ⟨fun A => w A.out, ?_, e⟩
    refine (bethe_iff G σ h h0 t P hP _).2 ?_
    rw [e]; exact hw

theorem rev_cycle {n : ℕ} (i j : Fin n) : Fin.revPerm.SameCycle i j ↔ j = i ∨ j = i.rev := by
  constructor
  · rintro ⟨k, rfl⟩
    have h2 : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by ext x; simp
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · left; rw [zpow_mul, zpow_ofNat, pow_two, h2]; simp
    · right; rw [zpow_add, zpow_mul, zpow_ofNat, pow_two, h2]; simp
  · rintro (rfl | rfl)
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨1, by simp⟩

theorem part2 (r : ℕ) :
    (∀ i j, (SimpleGraph.pathGraph (2 * r + 1)).Adj (Fin.revPerm i) (Fin.revPerm j) ↔
        (SimpleGraph.pathGraph (2 * r + 1)).Adj i j) ∧
      (∀ i j : Fin (2 * r + 1), Fin.revPerm.SameCycle i j →
        ¬ (SimpleGraph.pathGraph (2 * r + 1)).Adj i j) ∧
      ∀ i j : Fin (2 * r + 1), i.1 ≤ r → j.1 ≤ r →
        nbr (SimpleGraph.pathGraph (2 * r + 1)) Fin.revPerm i (orb Fin.revPerm j) =
          if i.1 = r ∧ j.1 + 1 = r then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [SimpleGraph.pathGraph_adj, Fin.revPerm_apply, Fin.val_rev]
    omega
  · intro i j hij
    rw [rev_cycle] at hij
    rw [SimpleGraph.pathGraph_adj]
    rcases hij with rfl | rfl
    · omega
    · rw [Fin.val_rev]; omega
  · intro i j hi hj
    have hmem : ∀ k : Fin (2 * r + 1), ((SimpleGraph.pathGraph (2 * r + 1)).Adj i k ∧
        orb Fin.revPerm k = orb Fin.revPerm j) ↔
        ((i.1 + 1 = k.1 ∨ k.1 + 1 = i.1) ∧ (k.1 = j.1 ∨ k.1 = 2 * r - j.1)) := by
      intro k
      rw [SimpleGraph.pathGraph_adj, eq_comm (a := orb _ k), orb_eq, rev_cycle, Fin.ext_iff, Fin.ext_iff, Fin.val_rev]
      omega
    unfold nbr
    split_ifs with h1 h2
    · rw [Finset.card_eq_two]
      refine ⟨j, j.rev, ?_, ?_⟩
      · rw [Ne, Fin.ext_iff, Fin.val_rev]; omega
      · ext k
        rw [Finset.mem_filter, hmem, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff, Fin.val_rev]
        simp only [Finset.mem_univ, true_and]
        omega
    · rw [Finset.card_eq_one]
      refine ⟨j, ?_⟩
      ext k
      rw [Finset.mem_filter, hmem, Finset.mem_singleton, Fin.ext_iff]
      simp only [Finset.mem_univ, true_and]
      omega
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _
      rw [hmem]
      omega

/-- indicator at a natural number position -/
def ind {m : ℕ} (S : Finset (Fin m)) (k : ℕ) : ℤ := if h : k < m then (if (⟨k, h⟩ : Fin m) ∈ S then 1 else 0) else 0

theorem ind_val {m : ℕ} (S : Finset (Fin m)) (k : Fin m) : ind S k.1 = if k ∈ S then 1 else 0 := by
  unfold ind; rw [dif_pos k.2]

theorem ind_01 {m : ℕ} (S : Finset (Fin m)) (k : ℕ) : ind S k = 0 ∨ ind S k = 1 := by
  unfold ind; split_ifs <;> simp

theorem label_ind {m : ℕ} (S : Finset (Fin (m + 1))) (k : Fin m) : label S k = ind S k.1 - ind S (k.1 + 1) := by
  have h1 := ind_val S k.castSucc
  have h2 := ind_val S k.succ
  rw [Fin.val_castSucc] at h1
  rw [Fin.val_succ] at h2
  unfold label
  rw [h1, h2]

theorem sum_ind {m : ℕ} (S : Finset (Fin m)) : ∑ k : Fin m, ind S k.1 = S.card := by
  simp_rw [ind_val]
  simp

theorem ext_ind {m : ℕ} {S T : Finset (Fin m)} (h : ∀ k < m, ind S k = ind T k) : S = T := by
  ext k
  have := h k.1 k.2
  rw [ind_val, ind_val] at this
  by_cases h1 : k ∈ S <;> by_cases h2 : k ∈ T <;> simp_all

theorem label_inj {m : ℕ} {S T : Finset (Fin (m + 1))} (hc : S.card = T.card) (h : label S = label T) :
    S = T := by
  have hd : ∀ k < m + 1, ind S k - ind T k = ind S 0 - ind T 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have h1 := congrFun h ⟨k, by omega⟩
      rw [label_ind, label_ind] at h1
      have := ih (by omega)
      simp only at h1
      linarith
  have hs : ∑ k : Fin (m + 1), (ind S k.1 - ind T k.1) = 0 := by
    rw [Finset.sum_sub_distrib, sum_ind, sum_ind, hc, sub_self]
  rw [Finset.sum_congr rfl (fun k _ => hd k.1 k.2), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_eq_zero] at hs
  have h0 : ind S 0 - ind T 0 = 0 := hs.resolve_left (by positivity)
  exact ext_ind fun k hk => by have := hd k hk; linarith

theorem inv_iff (r : ℕ) (S : Finset (Fin (2 * r + 1 + 1))) (hS : S.card = r + 1) :
    (∀ k, label S k.rev = label S k) ↔ ∀ k < 2 * r + 2, ind S k + ind S (2 * r + 1 - k) = 1 := by
  constructor
  · intro h
    have hc : ∀ k < 2 * r + 2, ind S k + ind S (2 * r + 1 - k) = ind S 0 + ind S (2 * r + 1) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have h1 := h ⟨k, by omega⟩
        rw [label_ind, label_ind, Fin.val_rev] at h1
        have := ih (by omega)
        simp only at h1
        rw [show 2 * r + 1 - (k + 1) + 1 = 2 * r + 1 - k by omega] at h1
        linarith
    have hs : ∑ k : Fin (2 * r + 1 + 1), (ind S k.1 + ind S (2 * r + 1 - k.1)) = 2 * (r + 1) := by
      rw [Finset.sum_add_distrib]
      have : ∑ k : Fin (2 * r + 1 + 1), ind S (2 * r + 1 - k.1) = ∑ k : Fin (2 * r + 1 + 1), ind S k.1 := by
        refine Fintype.sum_equiv Fin.revPerm _ _ (fun k => ?_)
        rw [Fin.revPerm_apply, Fin.val_rev]
        congr 1; omega
      rw [this, sum_ind, hS]; push_cast; ring
    rw [Finset.sum_congr rfl (fun k _ => hc k.1 k.2), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hs
    intro k hk
    rw [hc k hk]
    have hp : ((2 * r + 1 + 1 : ℕ) : ℤ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hp
    rw [hs]; push_cast; ring
  · intro h k
    rw [label_ind, label_ind, Fin.val_rev]
    have h1 := h k.1 (by omega)
    have h2 := h (k.1 + 1) (by omega)
    rw [show 2 * r + 1 - (k.1 + 1) + 1 = 2 * r + 1 - k.1 by omega]
    linarith

theorem compl_iff (r : ℕ) (S : Finset (Fin (2 * r + 1 + 1))) :
    (∀ k < 2 * r + 2, ind S k + ind S (2 * r + 1 - k) = 1) ↔ ∀ k, k ∈ S ↔ k.rev ∉ S := by
  have e : ∀ k : Fin (2 * r + 1 + 1), ind S (2 * r + 1 - k.1) = if k.rev ∈ S then 1 else 0 := by
    intro k
    rw [← ind_val, Fin.val_rev]; congr 1; omega
  constructor
  · intro h k
    have := h k.1 k.2
    rw [e, ind_val] at this
    clear h e
    by_cases h1 : k ∈ S <;> by_cases h2 : k.rev ∈ S <;> simp_all
  · intro h k hk
    have h1 := ind_val S ⟨k, hk⟩
    have h2 := e ⟨k, hk⟩
    simp only at h1 h2
    rw [h1, h2]
    have := h ⟨k, hk⟩
    clear h h1 h2 e
    by_cases h3 : (⟨k, hk⟩ : Fin (2 * r + 1 + 1)) ∈ S <;>
      by_cases h4 : (⟨k, hk⟩ : Fin (2 * r + 1 + 1)).rev ∈ S <;> simp_all

theorem sgn_pm {r : ℕ} (e : Fin (r + 1) → Bool) (k : ℕ) (h : k < r + 1) : sgn e k = 1 ∨ sgn e k = -1 := by
  unfold sgn; rw [dif_pos h]; split_ifs <;> simp

theorem spin_inj (r : ℕ) : Function.Injective (spinLabel (r := r)) := by
  intro e f h
  have hk : ∀ d ≤ r, sgn e (r - d) = sgn f (r - d) := by
    intro d hd
    induction d with
    | zero =>
      have := congrFun h ⟨r, by omega⟩
      simpa [spinLabel] using this
    | succ d ih =>
      have h1 := congrFun h ⟨r - (d + 1), by omega⟩
      have h2 := ih (by omega)
      unfold spinLabel at h1
      simp only at h1
      rw [if_neg (by omega), if_neg (by omega), show r - (d + 1) + 1 = r - d by omega, h2] at h1
      have a := sgn_pm e (r - (d + 1)) (by omega)
      have b := sgn_pm f (r - (d + 1)) (by omega)
      have c := sgn_pm f (r - d) (by omega)
      omega
  funext k
  have := hk (r - k.1) (by omega)
  rw [show r - (r - k.1) = k.1 by omega] at this
  unfold sgn at this
  rw [dif_pos k.2, dif_pos k.2] at this
  cases h1 : e k <;> cases h2 : f k <;> simp_all

/-- the sign vector of a set -/
def toSign (r : ℕ) (S : Finset (Fin (2 * r + 1 + 1))) (k : Fin (r + 1)) : Bool :=
  decide ((⟨k.1, by omega⟩ : Fin (2 * r + 1 + 1)) ∈ S)

theorem sgn_toSign (r : ℕ) (S : Finset (Fin (2 * r + 1 + 1))) (k : ℕ) (h : k < r + 1) :
    sgn (toSign r S) k = 2 * ind S k - 1 := by
  unfold sgn toSign ind
  rw [dif_pos h, dif_pos (by omega)]
  by_cases h1 : (⟨k, by omega⟩ : Fin (2 * r + 1 + 1)) ∈ S <;> simp [h1]

theorem label_spin (r : ℕ) (S : Finset (Fin (2 * r + 1 + 1)))
    (h : ∀ k < 2 * r + 2, ind S k + ind S (2 * r + 1 - k) = 1) :
    (fun k : Fin (r + 1) => label S ⟨k.1, by omega⟩) = spinLabel (toSign r S) := by
  funext k
  rw [label_ind]
  unfold spinLabel
  simp only
  split_ifs with h1
  · rw [sgn_toSign r S r (by omega), h1]
    have := h r (by omega)
    rw [show 2 * r + 1 - r = r + 1 by omega] at this
    linarith
  · rw [sgn_toSign r S _ k.2, sgn_toSign r S _ (by omega)]
    omega

/-- the set of a sign vector -/
def toSet (r : ℕ) (e : Fin (r + 1) → Bool) : Finset (Fin (2 * r + 1 + 1)) :=
  univ.filter fun k => if h : k.1 < r + 1 then e ⟨k.1, h⟩ = true else e ⟨2 * r + 1 - k.1, by omega⟩ = false

theorem toSet_compl (r : ℕ) (e : Fin (r + 1) → Bool) (k : Fin (2 * r + 1 + 1)) :
    k ∈ toSet r e ↔ k.rev ∉ toSet r e := by
  unfold toSet
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Fin.val_rev]
  by_cases h : k.1 < r + 1
  · rw [dif_pos h, dif_neg (by omega)]
    have : (⟨2 * r + 1 - (2 * r + 1 + 1 - (k.1 + 1)), by omega⟩ : Fin (r + 1)) = ⟨k.1, h⟩ := Fin.ext (by simp only; omega)
    rw [this]; simp
  · rw [dif_neg h, dif_pos (by omega)]
    have : (⟨2 * r + 1 + 1 - (k.1 + 1), by omega⟩ : Fin (r + 1)) = ⟨2 * r + 1 - k.1, by omega⟩ := Fin.ext (by simp only; omega)
    rw [this]; simp

theorem card_compl (r : ℕ) (S : Finset (Fin (2 * r + 1 + 1))) (h : ∀ k, k ∈ S ↔ k.rev ∉ S) : S.card = r + 1 := by
  have h1 : S.card = Sᶜ.card := Finset.card_equiv Fin.revPerm (fun k => by
    rw [Finset.mem_compl, Fin.revPerm_apply]; exact h k)
  rw [Finset.card_compl, Fintype.card_fin] at h1
  have := S.card_le_univ
  rw [Fintype.card_fin] at this
  omega

theorem toSign_toSet (r : ℕ) (e : Fin (r + 1) → Bool) : toSign r (toSet r e) = e := by
  funext k
  unfold toSign toSet
  have hk : k.1 ≤ r := by omega
  simp [hk]

theorem part3 (r : ℕ) :
      Set.InjOn (fun (S : Finset (Fin (2 * r + 1 + 1))) => label S) {S | S.card = r + 1} ∧
      (∀ S : Finset (Fin (2 * r + 1 + 1)), S.card = r + 1 →
        ((∀ k, label S k.rev = label S k) ↔ ∀ k, k ∈ S ↔ k.rev ∉ S)) ∧
      Set.BijOn (fun (S : Finset (Fin (2 * r + 1 + 1))) (k : Fin (r + 1)) =>
          label S ⟨k.1, by omega⟩)
        {S | S.card = r + 1 ∧ ∀ k, label S k.rev = label S k}
        (Set.range (spinLabel (r := r))) ∧
      (Set.range (spinLabel (r := r))).ncard = 2 ^ (r + 1) := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro S hS T hT h
    exact label_inj (Eq.trans hS (Eq.symm hT)) h
  · intro S hS
    rw [inv_iff r S hS, compl_iff]
  · rintro S ⟨hS, h⟩
    exact ⟨toSign r S, (label_spin r S ((inv_iff r S hS).1 h)).symm⟩
  · rintro S ⟨hS, hS'⟩ T ⟨hT, hT'⟩ h
    refine label_inj (hS.trans hT.symm) (funext fun k => ?_)
    have a : ∀ k : Fin (2 * r + 1), k.1 < r + 1 → label S k = label T k := fun k hk => congrFun h ⟨k.1, hk⟩
    by_cases hk : k.1 < r + 1
    · exact a k hk
    · rw [← hS' k, ← hT' k]
      exact a _ (by rw [Fin.val_rev]; omega)
  · rintro _ ⟨e, rfl⟩
    have h1 := toSet_compl r e
    have h2 := card_compl r _ h1
    have h3 := (compl_iff r _).2 h1
    refine ⟨toSet r e, ⟨h2, (inv_iff r _ h2).2 h3⟩, ?_⟩
    exact (label_spin r _ h3).trans (by rw [toSign_toSet])
  · rw [← Set.image_univ, Set.ncard_image_of_injective _ (spin_inj r), Set.ncard_univ]
    simp

end FoldBA

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14600_c2.main :=
  ⟨fun _ _ G σ h h0 t N P hP => FoldBA.part1 G σ h h0 t N P hP, FoldBA.part2, FoldBA.part3⟩

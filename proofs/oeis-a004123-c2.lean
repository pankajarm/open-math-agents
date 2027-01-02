import OMAStatements.S_oeis_a004123_c2
import Mathlib

/-
Proof of oeis-a004123-c2.
Part (i) is the proof of the former edition now on upstream main (proofs/oeis-a004123.lean,
from colorcatalyst PR 57820), copied with namespaces renamed.
Parts (ii) and (iii): counting bipartitional relations by surjections and bits.
-/

/-
A004123 and its weighted variants: sums of S(n,j) j! g(j) over j are eventually periodic
modulo k with period phi(k), for every integer weight g (the entry itself is g(j) = 2^j).

Method, for any S with the Stirling recurrence S(n+1, j+1) = (j+1) S(n, j+1) + S(n, j):
- surj: S(n,j) j! = sum over i <= j of (-1)^(j+i) C(j,i) i^n (the number of surjections), by
  induction on n, using i C(j+1,i) = (j+1) (C(j+1,i) - C(j,i)).
- pow_per: a^(n+d) = a^n modulo k whenever n >= k and phi(k) divides d, by strong induction on k
  (Euler when gcd(a,k) = 1, otherwise split off g = gcd(a,k) and use the case k/g).
- genper: for n >= k the terms with j >= k vanish modulo k because k divides j!, and each
  remaining term is an integer combination of powers i^n.
-/

namespace OMA.P004123c2

lemma pow_per : ∀ k : ℕ, 0 < k → ∀ a n d : ℕ, k ≤ n → k.totient ∣ d →
    a ^ (n + d) ≡ a ^ n [MOD k] := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk a n d hn hd
    rcases Nat.eq_or_lt_of_le (Nat.gcd_pos_of_pos_right a hk) with h | h
    · obtain ⟨t, rfl⟩ := hd
      simpa only [one_pow, mul_one, ← pow_mul, ← pow_add] using
        ((Nat.ModEq.pow_totient h.symm).pow t).mul_left (a ^ n)
    · obtain ⟨a', ha⟩ := Nat.gcd_dvd_left a k
      obtain ⟨q, hq⟩ := Nat.gcd_dvd_right a k
      generalize a.gcd k = g at h ha hq
      subst a k
      have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
      have hle := Nat.mul_le_mul_right q h
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hd' := (Nat.totient_dvd_of_dvd (dvd_mul_left q g)).trans hd
      have hmod := ((ih q (by omega) hq (g*a') m d (by omega) hd').mul_left' g).mul_left a'
      convert hmod using 1 <;> ring

lemma chooseK (j i : ℕ) : (i : ℤ) * ((j + 1).choose i : ℤ) =
    (j + 1) * (((j + 1).choose i : ℤ) - (j.choose i : ℤ)) := by
  rcases i with _ | m
  · simp
  · have h1 := Nat.add_one_mul_choose_eq j m
    have h2 := Nat.choose_succ_succ j m
    zify at h1 h2
    push_cast
    linear_combination (-1 : ℤ) * h1 - ((j : ℤ) + 1) * h2

lemma surj (S : ℕ → ℕ → ℕ) (h00 : S 0 0 = 1) (hn0 : ∀ n, S (n + 1) 0 = 0)
    (h0j : ∀ j, S 0 (j + 1) = 0)
    (hrec : ∀ n j, S (n + 1) (j + 1) = (j + 1) * S n (j + 1) + S n j) :
    ∀ n j : ℕ, (S n j : ℤ) * (j.factorial : ℤ) =
      ∑ i ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j + i) * (j.choose i : ℤ) * (i : ℤ) ^ n := by
  intro n
  induction n with
  | zero =>
    intro j
    simp_rw [pow_zero, mul_one, pow_add, mul_assoc, ← Finset.mul_sum, Int.alternating_sum_range_choose]
    cases j <;> simp [h00, h0j]
  | succ n ih =>
    intro j
    rcases j with _ | j
    · simp [hn0]
    · have ih1 := ih (j + 1)
      have ih0 := ih j
      have ext : ∑ i ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j + i) * (j.choose i : ℤ) * (i : ℤ) ^ n =
          ∑ i ∈ Finset.range (j + 1 + 1), (-1 : ℤ) ^ (j + i) * (j.choose i : ℤ) * (i : ℤ) ^ n := by
        rw [Finset.sum_range_succ _ (j + 1)]
        simp [Nat.choose_succ_self]
      rw [ext] at ih0
      have lhs : (S (n + 1) (j + 1) : ℤ) * ((j + 1).factorial : ℤ) =
          (j + 1) * ((S n (j + 1) : ℤ) * ((j + 1).factorial : ℤ)) +
            (j + 1) * ((S n j : ℤ) * (j.factorial : ℤ)) := by
        rw [hrec, Nat.factorial_succ]
        push_cast
        ring
      rw [lhs, ih1, ih0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have K := chooseK j i
      have s : (-1 : ℤ) ^ (j + i) = -(-1) ^ (j + 1 + i) := by
        rw [show j + 1 + i = j + i + 1 by ring, pow_succ]
        ring
      rw [s, pow_succ]
      linear_combination (-((-1 : ℤ) ^ (j + 1 + i)) * (i : ℤ) ^ n) * K

lemma genper (S : ℕ → ℕ → ℕ) (h00 : S 0 0 = 1) (hn0 : ∀ n, S (n + 1) 0 = 0)
    (h0j : ∀ j, S 0 (j + 1) = 0)
    (hrec : ∀ n j, S (n + 1) (j + 1) = (j + 1) * S n (j + 1) + S n j)
    (g : ℕ → ℤ) (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hn : k ≤ n) :
    (∑ j ∈ Finset.range (n + k.totient + 1),
        (S (n + k.totient) j : ℤ) * (j.factorial : ℤ) * g j) ≡
      ∑ j ∈ Finset.range (n + 1), (S n j : ℤ) * (j.factorial : ℤ) * g j [ZMOD (k : ℤ)] := by
  have trunc : ∀ m : ℕ, k ≤ m →
      (∑ j ∈ Finset.range (m + 1), (S m j : ℤ) * (j.factorial : ℤ) * g j) ≡
        ∑ j ∈ Finset.range k, (S m j : ℤ) * (j.factorial : ℤ) * g j [ZMOD (k : ℤ)] := by
    intro m hm
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) (by omega : k ≤ m + 1),
      Int.modEq_iff_dvd, sub_add_cancel_left]
    refine dvd_neg.2 (Finset.dvd_sum fun j hj => ?_)
    have hj' : k ≤ j := (Finset.mem_Ico.1 hj).1
    exact Dvd.dvd.mul_right
      (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial hk hj')) _) _
  refine (trunc _ (by omega)).trans (Int.ModEq.trans ?_ (trunc n hn).symm)
  refine Int.ModEq.sum fun j _ => Int.ModEq.mul_right _ ?_
  rw [surj S h00 hn0 h0j hrec, surj S h00 hn0 h0j hrec]
  refine Int.ModEq.sum fun i _ => Int.ModEq.mul_left _ ?_
  exact_mod_cast Int.natCast_modEq_iff.2 (pow_per k hk i n k.totient hn dvd_rfl)

lemma main' (S : ℕ → ℕ → ℕ) (h00 : S 0 0 = 1) (hn0 : ∀ n, S (n + 1) 0 = 0)
    (h0j : ∀ j, S 0 (j + 1) = 0)
    (hrec : ∀ n j, S (n + 1) (j + 1) = (j + 1) * S n (j + 1) + S n j) :
    (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∑ j ∈ Finset.range (n + Nat.totient k + 1), S (n + Nat.totient k) j * j.factorial * 2 ^ j) ≡
        ∑ j ∈ Finset.range (n + 1), S n j * j.factorial * 2 ^ j [MOD k]) ∧
    (∀ (g : ℕ → ℤ) (k : ℕ), 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∑ j ∈ Finset.range (n + Nat.totient k + 1),
          (S (n + Nat.totient k) j * j.factorial : ℤ) * g j) ≡
        ∑ j ∈ Finset.range (n + 1), (S n j * j.factorial : ℤ) * g j [ZMOD k]) := by
  refine ⟨fun k hk => ⟨k, fun n hn => ?_⟩,
    fun g k hk => ⟨k, fun n hn => genper S h00 hn0 h0j hrec g k hk n hn⟩⟩
  exact_mod_cast genper S h00 hn0 h0j hrec (fun j => 2 ^ j) k hk n hn

end OMA.P004123c2

namespace OMA.Q004123c2

open OMA.S_oeis_a004123_c2

def sc (n j : ℕ) : ℕ := (Finset.univ.filter fun σ : Fin n → Fin j => Function.Surjective σ).card

lemma sc_avoid (n j : ℕ) (a : Fin (j + 1)) :
    (Finset.univ.filter fun τ : Fin n → Fin (j + 1) =>
      (∀ b, b ≠ a → ∃ i, τ i = b) ∧ ∀ i, τ i ≠ a).card = sc n j := by
  unfold sc; symm
  apply Finset.card_nbij (fun τ' => fun i => a.succAbove (τ' i))
  · intro τ' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at h ⊢
    refine ⟨fun b hb => ?_, fun i => Fin.succAbove_ne a _⟩
    obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hb
    obtain ⟨i, hi⟩ := h z
    exact ⟨i, by rw [hi, hz]⟩
  · intro τ₁ _ τ₂ _ h
    funext i; exact Fin.succAbove_right_injective (congrFun h i)
  · intro τ h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at h
    have hx : ∀ i, ∃ z, a.succAbove z = τ i := fun i => Fin.exists_succAbove_eq (h.2 i)
    choose f hf using hx
    refine ⟨f, ?_, funext hf⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    intro z
    obtain ⟨i, hi⟩ := h.1 (a.succAbove z) (Fin.succAbove_ne a z)
    exact ⟨i, Fin.succAbove_right_injective (by rw [hf, hi])⟩

lemma sc_succ (n j : ℕ) : sc (n + 1) (j + 1) = (j + 1) * (sc n (j + 1) + sc n j) := by
  have e : sc (n + 1) (j + 1) = ∑ a : Fin (j + 1),
      (Finset.univ.filter fun τ : Fin n → Fin (j + 1) => ∀ b, b = a ∨ ∃ i, τ i = b).card := by
    unfold sc
    rw [← Finset.card_sigma]
    refine Finset.card_nbij' (fun σ => ⟨σ 0, fun i => σ i.succ⟩) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · intro σ h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.coe_sigma,
        Set.mem_sigma_iff, Finset.coe_univ, Set.mem_univ] at h ⊢
      intro b; obtain ⟨i, hi⟩ := h b
      refine Fin.cases (fun hi => Or.inl hi.symm) (fun i hi => Or.inr ⟨i, hi⟩) i hi
    · intro p h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.coe_sigma,
        Set.mem_sigma_iff, Finset.coe_univ, Set.mem_univ] at h ⊢
      intro b; rcases h b with hb | ⟨i, hi⟩
      · exact ⟨0, by simp [hb]⟩
      · exact ⟨i.succ, by simp [hi]⟩
    · intro σ _; funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
    · intro p _; simp
  rw [e]
  have e2 : ∀ a : Fin (j + 1),
      (Finset.univ.filter fun τ : Fin n → Fin (j + 1) => ∀ b, b = a ∨ ∃ i, τ i = b).card =
        sc n (j + 1) + sc n j := by
    intro a
    rw [← sc_avoid n j a, sc, ← Finset.card_union_of_disjoint]
    · congr 1; ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h
        by_cases ha : ∃ i, τ i = a
        · left; intro b; rcases h b with rfl | hb
          · exact ha
          · exact hb
        · right; push Not at ha
          exact ⟨fun b hb => (h b).resolve_left hb, ha⟩
      · rintro (h | ⟨h1, _⟩) b
        · exact Or.inr (h b)
        · by_cases hb : b = a
          · exact Or.inl hb
          · exact Or.inr (h1 b hb)
    · rw [Finset.disjoint_left]
      intro τ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨i, hi⟩ := h1 a
      exact h2.2 i hi
  simp [e2]

lemma sc_eq : ∀ n j, sc n j = stirling2 n j * j.factorial
  | 0, 0 => by decide
  | 0, j + 1 => by
      unfold sc; rw [stirling2, zero_mul, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ _ h; exact (h 0).elim (fun i _ => i.elim0)
  | n + 1, 0 => by
      unfold sc; rw [stirling2, zero_mul, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ _ _; exact (σ 0).elim0
  | n + 1, j + 1 => by
      rw [sc_succ, sc_eq n (j + 1), sc_eq n j, stirling2, Nat.factorial_succ]; ring

lemma bip_lt {n j : ℕ} (σ : Fin n → Fin j) (β : Fin j → Bool) (x y : Fin n) :
    (bipRel σ β x y = true ∧ bipRel σ β y x = false) ↔ σ x < σ y := by
  unfold bipRel
  rcases lt_trichotomy (σ x) (σ y) with h | h | h
  · simp [h, h.ne, not_lt.2 h.le, h.ne']
  · simp [h]
  · simp [h, h.ne', not_lt.2 h.le]

lemma rank_eq {n j j' : ℕ} (σ : Fin n → Fin j) (σ' : Fin n → Fin j')
    (hs : Function.Surjective σ) (hs' : Function.Surjective σ')
    (h : ∀ x y, σ x < σ y ↔ σ' x < σ' y) : ∀ x, (σ x).val = (σ' x).val := by
  suffices H : ∀ v, ∀ x, (σ x).val = v → (σ' x).val = v from fun x => (H _ x rfl).symm
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro x hx
    apply le_antisymm
    · by_contra hlt; push Not at hlt
      obtain ⟨y, hy⟩ := hs' ⟨v, by have := (σ' x).isLt; omega⟩
      have h1 : σ' y < σ' x := by rw [hy]; exact Fin.mk_lt_of_lt_val hlt
      have h2 := (h y x).2 h1
      have h3 := ih (σ y) (by rw [← hx]; exact h2) y rfl
      rw [hy] at h3; simp at h3
      have : (σ y).val < (σ x).val := h2
      omega
    · by_contra hlt; push Not at hlt
      obtain ⟨y, hy⟩ := hs ⟨(σ' x).val, by have := (σ x).isLt; omega⟩
      have h1 : σ y < σ x := by rw [hy]; exact Fin.mk_lt_of_lt_val (by omega)
      have h3 := ih (σ y) (by rw [← hx]; exact h1) y rfl
      have h2 := (h y x).1 h1
      have : (σ' y).val < (σ' x).val := h2
      rw [hy] at h3; simp at h3
      omega

lemma bip_inj {n j j' : ℕ} (σ : Fin n → Fin j) (σ' : Fin n → Fin j') (β : Fin j → Bool)
    (β' : Fin j' → Bool) (hs : Function.Surjective σ) (hs' : Function.Surjective σ')
    (h : bipRel σ β = bipRel σ' β') : j = j' ∧ ∀ x, (σ x).val = (σ' x).val := by
  have hlt : ∀ x y, σ x < σ y ↔ σ' x < σ' y := fun x y => by rw [← bip_lt σ β, ← bip_lt σ' β', h]
  have hr := rank_eq σ σ' hs hs' hlt
  refine ⟨le_antisymm ?_ ?_, hr⟩
  · rcases Nat.eq_zero_or_pos j with h0 | h0
    · omega
    obtain ⟨x, hx⟩ := hs ⟨j - 1, by omega⟩
    have := (σ' x).isLt; have := hr x; rw [hx] at this; simp at this; omega
  · rcases Nat.eq_zero_or_pos j' with h0 | h0
    · omega
    obtain ⟨x, hx⟩ := hs' ⟨j' - 1, by omega⟩
    have := (σ x).isLt; have := hr x; rw [hx] at this; simp at this; omega

lemma bip_inj' {n j : ℕ} (σ σ' : Fin n → Fin j) (β β' : Fin j → Bool)
    (hs : Function.Surjective σ) (hs' : Function.Surjective σ')
    (h : bipRel σ β = bipRel σ' β') : σ = σ' ∧ β = β' := by
  have hσ : σ = σ' := funext fun x => Fin.ext ((bip_inj σ σ' β β' hs hs' h).2 x)
  subst hσ
  refine ⟨rfl, funext fun v => ?_⟩
  obtain ⟨x, rfl⟩ := hs v
  have := congrFun (congrFun h x) x
  simpa [bipRel] using this

def blockSet (n j : ℕ) : Finset (Fin n → Fin n → Bool) :=
  ((Finset.univ.filter fun σ : Fin n → Fin j => Function.Surjective σ) ×ˢ
    (Finset.univ : Finset (Fin j → Bool))).image fun p => bipRel p.1 p.2

lemma card_blockSet (n j : ℕ) : (blockSet n j).card = sc n j * 2 ^ j := by
  unfold blockSet
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_univ]
  · simp [sc]
  · rintro ⟨σ, β⟩ h ⟨σ', β'⟩ h' e
    simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_prod,
      Set.mem_setOf_eq, Finset.coe_univ, Set.mem_univ, and_true] at h h'
    obtain ⟨h1, h2⟩ := bip_inj' σ σ' β β' h h' e
    rw [h1, h2]

open Classical in
lemma card_bip (n : ℕ) : Nat.card {R : Fin n → Fin n → Bool // IsBipartitional R} =
    ∑ j ∈ Finset.range (n + 1), stirling2 n j * j.factorial * 2 ^ j := by
  have hset : (Finset.univ.filter fun R : Fin n → Fin n → Bool => IsBipartitional R) =
      (Finset.range (n + 1)).biUnion (blockSet n) := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      blockSet, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨j, σ, β, hs, rfl⟩
      have := Fintype.card_le_of_surjective σ hs
      simp only [Fintype.card_fin] at this
      exact ⟨j, by omega, σ, β, ⟨hs, by simp⟩, rfl⟩
    · rintro ⟨j, -, σ, β, ⟨hs, -⟩, rfl⟩
      exact ⟨j, σ, β, hs, rfl⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [card_blockSet, sc_eq]
  · intro j _ j' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro R h1 h2
    simp only [blockSet, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and, Prod.exists] at h1 h2
    obtain ⟨σ, β, ⟨hs, -⟩, rfl⟩ := h1
    obtain ⟨σ', β', ⟨hs', -⟩, e⟩ := h2
    exact hne (bip_inj σ σ' β β' hs hs' e.symm).1

end OMA.Q004123c2

open OMA.Q004123c2 OMA.S_oeis_a004123_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a004123_c2.main := by
  have hi : (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a (n + Nat.totient k) ≡ a n [MOD k]) ∧
      (∀ (g : ℕ → ℤ) (k : ℕ), 1 ≤ k →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → genSeq g (n + Nat.totient k) ≡ genSeq g n [ZMOD k]) :=
    OMA.P004123c2.main' stirling2 rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  have hii : ∀ n : ℕ, numBip n = a n := fun n => card_bip n
  refine ⟨hi, hii, fun k hk => ?_⟩
  obtain ⟨N, hN⟩ := hi.1 k hk
  exact ⟨N, fun n hn => by rw [hii, hii]; exact hN n hn⟩

import OMAStatements.S_arxiv_2002_10930_c2
import Mathlib

/-
Route. First conjunct: the proof of the earlier edition arxiv-2002.10930 by caa1982 (pull request
83061), copied here with credit (namespace X2B). Second conjunct (source, Lemma 3.3 with Lemma 3.1):
choose a set T of m = floor(0.682325 n) vertices of B by averaging over all m-subsets. A vertex of A
has three neighbours in T for at most a fraction C(m,3)/C(n,3) of them, which is at most 1 - m/n
because m^3 + m n^2 <= n^3. So some T has m vertices of A with at most two neighbours in T, and the
degree-two argument of the earlier proof, run on these m vertices and T, gives a bi-hole of size
ceil(m/2) - 1. Third conjunct: arithmetic from the second with N0 = 600001.
-/

namespace X2B

open OMA.S_arxiv_2002_10930_c2 Finset

theorem down {n : ℕ} (N : Fin n → Finset (Fin n)) (hN : ∀ a, (N a).card ≤ 2) (k : ℕ) :
    ∀ d (X : Finset (Fin n)), X.card = k + d → (X.biUnion N).card ≤ X.card + 1 →
      ∃ X' ⊆ X, X'.card = k ∧ (X'.biUnion N).card ≤ k + 1 := by
  intro d
  induction d with
  | zero => intro X hX h; exact ⟨X, subset_refl _, by omega, by omega⟩
  | succ d ih =>
    intro X hX h
    have key : ∃ e ∈ X, ((X.erase e).biUnion N).card ≤ (X.erase e).card + 1 := by
      have hne : X.Nonempty := by rw [← card_pos]; omega
      by_cases h2 : (X.biUnion N).card ≤ X.card
      · obtain ⟨e, he⟩ := hne
        refine ⟨e, he, ?_⟩
        rw [card_erase_of_mem he]
        have : ((X.erase e).biUnion N).card ≤ (X.biUnion N).card :=
          card_le_card (biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _))
        omega
      · by_contra hcon
        push Not at hcon
        have cov : ∀ v ∈ X.biUnion N, 2 ≤ (X.filter fun e => v ∈ N e).card := by
          intro v hv
          rw [mem_biUnion] at hv
          obtain ⟨e, he, hve⟩ := hv
          by_contra hlt
          push Not at hlt
          have hsing : ∀ e' ∈ X, v ∈ N e' → e' = e := by
            intro e' he' hve'
            by_contra hne'
            have hsub : ({e, e'} : Finset (Fin n)) ⊆ X.filter fun e => v ∈ N e := by
              intro z hz
              rw [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact mem_filter.2 ⟨he, hve⟩
              · exact mem_filter.2 ⟨he', hve'⟩
            have h2' : ({e, e'} : Finset (Fin n)).card = 2 := card_pair (Ne.symm hne')
            have := card_le_card hsub
            omega
          have hsub : (X.erase e).biUnion N ⊆ (X.biUnion N).erase v := by
            intro w hw
            rw [mem_biUnion] at hw
            obtain ⟨e', he', hw'⟩ := hw
            rw [mem_erase] at he' ⊢
            refine ⟨?_, mem_biUnion.2 ⟨e', he'.2, hw'⟩⟩
            rintro rfl
            exact he'.1 (hsing e' he'.2 hw')
          have h3 := card_le_card hsub
          rw [card_erase_of_mem (mem_biUnion.2 ⟨e, he, hve⟩)] at h3
          have h4 := hcon e he
          rw [card_erase_of_mem he] at h4
          omega
        have dc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := X)
          (t := X.biUnion N) (r := fun e v => v ∈ N e)
        have lhs : ∑ e ∈ X, ((X.biUnion N).bipartiteAbove (fun e v => v ∈ N e) e).card ≤
            ∑ _e ∈ X, 2 := by
          apply sum_le_sum
          intro e _
          refine le_trans (card_le_card ?_) (hN e)
          intro v hv
          rw [mem_bipartiteAbove] at hv
          exact hv.2
        have rhs : ∑ _v ∈ X.biUnion N, 2 ≤
            ∑ v ∈ X.biUnion N, (X.bipartiteBelow (fun e v => v ∈ N e) v).card := by
          apply sum_le_sum
          intro v hv
          exact cov v hv
        simp only [sum_const, smul_eq_mul] at lhs rhs
        omega
    obtain ⟨e, he, hb⟩ := key
    obtain ⟨X', hX', h1, h2⟩ := ih (X.erase e) (by rw [card_erase_of_mem he]; omega) hb
    exact ⟨X', hX'.trans (erase_subset _ _), h1, h2⟩

theorem lower (n : ℕ) (hn : 1 ≤ n) (adj : Fin n → Fin n → Prop)
    (hdeg : ∀ a, {b | adj a b}.ncard ≤ 2) : HasBiHole n adj ((n + 1) / 2 - 1) := by
  classical
  let N : Fin n → Finset (Fin n) := fun a => univ.filter (adj a)
  have hN : ∀ a, (N a).card ≤ 2 := by
    intro a
    have h := hdeg a
    rw [Set.ncard_eq_toFinset_card'] at h
    convert h using 2
    ext b
    simp [N]
  have hmn : 2 * ((n + 1) / 2 - 1) + 1 ≤ n := by omega
  obtain ⟨X, -, hXc, hXN⟩ := down N hN ((n + 1) / 2 - 1) (n - ((n + 1) / 2 - 1)) univ
    (by rw [card_univ, Fintype.card_fin]; omega)
    (by
      have := card_le_univ (univ.biUnion N)
      rw [Fintype.card_fin] at this
      rw [card_univ, Fintype.card_fin]
      omega)
  have hcard : (n + 1) / 2 - 1 ≤ (univ \ X.biUnion N).card := by
    have := le_card_sdiff (X.biUnion N) univ
    rw [card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨Y, hY, hYc⟩ := exists_subset_card_eq hcard
  refine ⟨X, Y, hXc, hYc, ?_⟩
  intro x hx y hy hxy
  have h := hY hy
  rw [mem_sdiff] at h
  exact h.2 (mem_biUnion.2 ⟨x, hx, by simp [N, hxy]⟩)

def sc {n : ℕ} (a : Fin n) : Fin n := ⟨(a.val + 1) % n, Nat.mod_lt _ a.pos⟩

theorem orbit {n : ℕ} (X : Finset (Fin n)) (hX : ∀ x ∈ X, sc x ∈ X) (x : Fin n)
    (hx : x ∈ X) : ∀ j : ℕ, (⟨(x.val + j) % n, Nat.mod_lt _ x.pos⟩ : Fin n) ∈ X := by
  intro j
  induction j with
  | zero =>
    convert hx using 1
    ext
    simp [Nat.mod_eq_of_lt x.isLt]
  | succ j ih =>
    have := hX _ ih
    convert this using 1
    ext
    simp only [sc, Nat.mod_add_mod, add_assoc]

theorem all_of_closed {n : ℕ} (X : Finset (Fin n)) (hX : ∀ x ∈ X, sc x ∈ X) (x : Fin n)
    (hx : x ∈ X) (y : Fin n) : y ∈ X := by
  have := orbit X hX x hx (y.val + n - x.val)
  convert this using 1
  ext
  have e1 : x.val + (y.val + n - x.val) = y.val + n := by have := x.isLt; omega
  simp only [e1, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]

theorem upper (n : ℕ) (hn : 1 ≤ n) (k : ℕ)
    (hk : k ∈ {k : ℕ | ∀ adj : Fin n → Fin n → Prop, (∀ a, {b | adj a b}.ncard ≤ 2) →
      HasBiHole n adj k}) : k ≤ (n + 1) / 2 - 1 := by
  classical
  have hdeg : ∀ a : Fin n, {b | b = a ∨ b = sc a}.ncard ≤ 2 := by
    intro a
    have e : {b | b = a ∨ b = sc a} = ({a, sc a} : Set (Fin n)) := by
      ext b
      simp
    rw [e]
    have := Set.ncard_insert_le a ({sc a} : Set (Fin n))
    rw [Set.ncard_singleton] at this
    exact this
  obtain ⟨X, Y, hXc, hYc, hno⟩ := hk (fun a b => b = a ∨ b = sc a) hdeg
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · omega
  have hdisj : Disjoint Y (X ∪ X.image sc) := by
    rw [disjoint_left]
    intro y hy hy'
    rw [mem_union, mem_image] at hy'
    rcases hy' with hyX | ⟨x, hx, rfl⟩
    · exact hno y hyX y hy (Or.inl rfl)
    · exact hno x hx (sc x) hy (Or.inr rfl)
  have hbig : k + 1 ≤ (X ∪ X.image sc).card := by
    by_contra hlt
    push Not at hlt
    have heq : X ∪ X.image sc = X :=
      (eq_of_subset_of_card_le subset_union_left (by omega)).symm
    have hcl : ∀ x ∈ X, sc x ∈ X := by
      intro x hx
      rw [← heq]
      exact mem_union_right _ (mem_image_of_mem _ hx)
    obtain ⟨x0, hx0⟩ : X.Nonempty := by rw [← card_pos]; omega
    obtain ⟨y0, hy0⟩ : Y.Nonempty := by rw [← card_pos]; omega
    exact hno y0 (all_of_closed X hcl x0 hx0 y0) y0 hy0 (Or.inl rfl)
  have hu := card_union_of_disjoint hdisj
  have hle := card_le_univ (Y ∪ (X ∪ X.image sc))
  rw [Fintype.card_fin] at hle
  omega

end X2B

namespace X2D

open OMA.S_arxiv_2002_10930_c2 Finset

theorem down' {α β : Type} [DecidableEq α] [DecidableEq β] (N : α → Finset β) (hN : ∀ a, (N a).card ≤ 2) (k : ℕ) :
    ∀ d (X : Finset α), X.card = k + d → (X.biUnion N).card ≤ X.card + 1 →
      ∃ X' ⊆ X, X'.card = k ∧ (X'.biUnion N).card ≤ k + 1 := by
  intro d
  induction d with
  | zero => intro X hX h; exact ⟨X, subset_refl _, by omega, by omega⟩
  | succ d ih =>
    intro X hX h
    have key : ∃ e ∈ X, ((X.erase e).biUnion N).card ≤ (X.erase e).card + 1 := by
      have hne : X.Nonempty := by rw [← card_pos]; omega
      by_cases h2 : (X.biUnion N).card ≤ X.card
      · obtain ⟨e, he⟩ := hne
        refine ⟨e, he, ?_⟩
        rw [card_erase_of_mem he]
        have : ((X.erase e).biUnion N).card ≤ (X.biUnion N).card :=
          card_le_card (biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _))
        omega
      · by_contra hcon
        push Not at hcon
        have cov : ∀ v ∈ X.biUnion N, 2 ≤ (X.filter fun e => v ∈ N e).card := by
          intro v hv
          rw [mem_biUnion] at hv
          obtain ⟨e, he, hve⟩ := hv
          by_contra hlt
          push Not at hlt
          have hsing : ∀ e' ∈ X, v ∈ N e' → e' = e := by
            intro e' he' hve'
            by_contra hne'
            have hsub : ({e, e'} : Finset α) ⊆ X.filter fun e => v ∈ N e := by
              intro z hz
              rw [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact mem_filter.2 ⟨he, hve⟩
              · exact mem_filter.2 ⟨he', hve'⟩
            have h2' : ({e, e'} : Finset α).card = 2 := card_pair (Ne.symm hne')
            have := card_le_card hsub
            omega
          have hsub : (X.erase e).biUnion N ⊆ (X.biUnion N).erase v := by
            intro w hw
            rw [mem_biUnion] at hw
            obtain ⟨e', he', hw'⟩ := hw
            rw [mem_erase] at he' ⊢
            refine ⟨?_, mem_biUnion.2 ⟨e', he'.2, hw'⟩⟩
            rintro rfl
            exact he'.1 (hsing e' he'.2 hw')
          have h3 := card_le_card hsub
          rw [card_erase_of_mem (mem_biUnion.2 ⟨e, he, hve⟩)] at h3
          have h4 := hcon e he
          rw [card_erase_of_mem he] at h4
          omega
        have dc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := X)
          (t := X.biUnion N) (r := fun e v => v ∈ N e)
        have lhs : ∑ e ∈ X, ((X.biUnion N).bipartiteAbove (fun e v => v ∈ N e) e).card ≤
            ∑ _e ∈ X, 2 := by
          apply sum_le_sum
          intro e _
          refine le_trans (card_le_card ?_) (hN e)
          intro v hv
          rw [mem_bipartiteAbove] at hv
          exact hv.2
        have rhs : ∑ _v ∈ X.biUnion N, 2 ≤
            ∑ v ∈ X.biUnion N, (X.bipartiteBelow (fun e v => v ∈ N e) v).card := by
          apply sum_le_sum
          intro v hv
          exact cov v hv
        simp only [sum_const, smul_eq_mul] at lhs rhs
        omega
    obtain ⟨e, he, hb⟩ := key
    obtain ⟨X', hX', h1, h2⟩ := ih (X.erase e) (by rw [card_erase_of_mem he]; omega) hb
    exact ⟨X', hX'.trans (erase_subset _ _), h1, h2⟩

theorem superset_count {n : ℕ} (U : Finset (Fin n)) (m : ℕ) :
    ((powersetCard m (univ : Finset (Fin n))).filter (fun T => U ⊆ T)).card ≤
      (n - U.card).choose (m - U.card) := by
  classical
  have h := card_le_card_of_injOn (fun T => T \ U)
    (t := powersetCard (m - U.card) (univ \ U))
    (s := (powersetCard m (univ : Finset (Fin n))).filter (fun T => U ⊆ T)) ?_ ?_
  · rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h
    exact h
  · intro T hT
    rw [coe_filter] at hT
    obtain ⟨hT1, hT2⟩ := hT
    rw [mem_powersetCard] at hT1
    rw [mem_coe, mem_powersetCard]
    refine ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩
    rw [card_sdiff_of_subset hT2, hT1.2]
  · intro T hT T' hT' he
    rw [coe_filter] at hT hT'
    have e1 : T = (T \ U) ∪ U := (sdiff_union_of_subset hT.2).symm
    have e2 : T' = (T' \ U) ∪ U := (sdiff_union_of_subset hT'.2).symm
    simp only at he
    rw [e1, e2, he]

theorem arith {n m : ℕ} (h3 : 3 ≤ m) (hmn : m ≤ n) (hc : m ^ 3 + m * n ^ 2 ≤ n ^ 3) :
    n * (n - 3).choose (m - 3) ≤ (n - m) * n.choose m := by
  have hn3 : 3 ≤ n := h3.trans hmn
  have key := Nat.choose_mul (n := n) h3
  have hpos : 0 < n.choose 3 := Nat.choose_pos hn3
  have dm : m.descFactorial 3 = Nat.factorial 3 * m.choose 3 := Nat.descFactorial_eq_factorial_mul_choose m 3
  have dn : n.descFactorial 3 = Nat.factorial 3 * n.choose 3 := Nat.descFactorial_eq_factorial_mul_choose n 3
  have em : m.descFactorial 3 = m * (m - 1) * (m - 2) := by
    simp [Nat.descFactorial]; ring
  have en : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
    simp [Nat.descFactorial]; ring
  -- core inequality n * m(m-1)(m-2) ≤ (n-m) * n(n-1)(n-2)
  have core : n * (m * (m - 1) * (m - 2)) ≤ (n - m) * (n * (n - 1) * (n - 2)) := by
    obtain ⟨a, rfl⟩ : ∃ a, m = a + 3 := ⟨m - 3, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, n = a + 3 + b := ⟨n - (a + 3), by omega⟩
    simp only [show a + 3 - 1 = a + 2 by omega, show a + 3 - 2 = a + 1 by omega,
      show a + 3 + b - (a + 3) = b by omega, show a + 3 + b - 1 = a + b + 2 by omega,
      show a + 3 + b - 2 = a + b + 1 by omega] at hc ⊢
    set N := a + 3 + b with hN
    have s1 : N * (a + 2) ≤ (a + 3) * (a + b + 2) := by rw [hN]; nlinarith
    have s2 : N * (a + 1) ≤ (a + 3) * (a + b + 1) := by rw [hN]; nlinarith
    have s3 : (a + 3) ^ 3 ≤ N ^ 2 * b := by
      have : N ^ 3 = N ^ 2 * (a + 3) + N ^ 2 * b := by rw [hN]; ring
      nlinarith
    have s4 : N * N * ((a + 3) * (a + 2) * (a + 1)) ≤ N * N * (b * ((a + b + 2) * (a + b + 1))) := by
      calc N * N * ((a + 3) * (a + 2) * (a + 1)) = (a + 3) * ((N * (a + 2)) * (N * (a + 1))) := by ring
        _ ≤ (a + 3) * (((a + 3) * (a + b + 2)) * ((a + 3) * (a + b + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul s1 s2)
        _ = (a + 3) ^ 3 * ((a + b + 2) * (a + b + 1)) := by ring
        _ ≤ N ^ 2 * b * ((a + b + 2) * (a + b + 1)) := Nat.mul_le_mul_right _ s3
        _ = N * N * (b * ((a + b + 2) * (a + b + 1))) := by ring
    have hNpos : 0 < N := by rw [hN]; omega
    have s5 := Nat.le_of_mul_le_mul_left s4 (Nat.mul_pos hNpos hNpos)
    calc N * ((a + 3) * (a + 2) * (a + 1)) ≤ N * (b * ((a + b + 2) * (a + b + 1))) :=
          Nat.mul_le_mul_left _ s5
      _ = b * (N * (a + b + 2) * (a + b + 1)) := by ring
  have c1 : n * m.choose 3 ≤ (n - m) * n.choose 3 := by
    have : 6 * (n * m.choose 3) ≤ 6 * ((n - m) * n.choose 3) := by
      have h6 : Nat.factorial 3 = 6 := rfl
      rw [h6] at dm dn
      calc 6 * (n * m.choose 3) = n * m.descFactorial 3 := by rw [dm]; ring
        _ = n * (m * (m - 1) * (m - 2)) := by rw [em]
        _ ≤ (n - m) * (n * (n - 1) * (n - 2)) := core
        _ = (n - m) * n.descFactorial 3 := by rw [en]
        _ = 6 * ((n - m) * n.choose 3) := by rw [dn]; ring
    omega
  have : n * (n - 3).choose (m - 3) * n.choose 3 ≤ (n - m) * n.choose m * n.choose 3 := by
    calc n * (n - 3).choose (m - 3) * n.choose 3 = n * (n.choose m * m.choose 3) := by
          rw [key]; ring
      _ = n.choose m * (n * m.choose 3) := by ring
      _ ≤ n.choose m * ((n - m) * n.choose 3) := Nat.mul_le_mul_left _ c1
      _ = (n - m) * n.choose m * n.choose 3 := by ring
  exact Nat.le_of_mul_le_mul_right this hpos


theorem exists_good {n m : ℕ} (N : Fin n → Finset (Fin n)) (hN : ∀ a, (N a).card ≤ 3)
    (h3 : 3 ≤ m) (hmn : m ≤ n) (hc : m ^ 3 + m * n ^ 2 ≤ n ^ 3) :
    ∃ T : Finset (Fin n), T.card = m ∧
      m ≤ (univ.filter (fun a => (N a ∩ T).card ≤ 2)).card := by
  classical
  set P := powersetCard m (univ : Finset (Fin n)) with hP
  have hne : P.Nonempty := powersetCard_nonempty.2 (by simp [hmn])
  have hbad : ∀ a, (P.filter (fun T => ¬ (N a ∩ T).card ≤ 2)).card ≤
      (n - 3).choose (m - 3) := by
    intro a
    by_cases ha : (N a).card = 3
    · calc _ ≤ (P.filter (fun T => N a ⊆ T)).card := by
            apply card_le_card
            intro T hT
            rw [mem_filter] at hT ⊢
            refine ⟨hT.1, ?_⟩
            have h1 : N a ∩ T ⊆ N a := inter_subset_left
            have h2 := eq_of_subset_of_card_le h1 (by omega)
            rw [← h2]
            exact inter_subset_right
        _ ≤ (n - (N a).card).choose (m - (N a).card) := superset_count _ _
        _ = _ := by rw [ha]
    · have he : P.filter (fun T => ¬ (N a ∩ T).card ≤ 2) = ∅ := by
        rw [filter_eq_empty_iff]
        intro T _ hT
        have := card_le_card (inter_subset_left (s₁ := N a) (s₂ := T))
        have := hN a
        omega
      rw [he, card_empty]
      exact Nat.zero_le _
  have hsum : ∑ T ∈ P, (univ.filter (fun a => (N a ∩ T).card ≤ 2)).card
      = ∑ a, (P.filter (fun T => (N a ∩ T).card ≤ 2)).card := by
    simp only [card_filter]
    exact sum_comm
  have hsplit : ∀ a, (P.filter (fun T => (N a ∩ T).card ≤ 2)).card +
      (P.filter (fun T => ¬ (N a ∩ T).card ≤ 2)).card = P.card :=
    fun a => card_filter_add_card_filter_not _
  have hPc : P.card = n.choose m := by simp [hP]
  have hlow : m * P.card ≤ ∑ a, (P.filter (fun T => (N a ∩ T).card ≤ 2)).card := by
    have e1 : ∑ a : Fin n, ((P.filter (fun T => (N a ∩ T).card ≤ 2)).card +
        (P.filter (fun T => ¬ (N a ∩ T).card ≤ 2)).card) = n * P.card := by
      rw [sum_congr rfl fun a _ => hsplit a]
      simp
    have e2 : ∑ a : Fin n, (P.filter (fun T => ¬ (N a ∩ T).card ≤ 2)).card ≤
        n * (n - 3).choose (m - 3) := by
      calc _ ≤ ∑ _a : Fin n, (n - 3).choose (m - 3) := sum_le_sum fun a _ => hbad a
        _ = _ := by simp
    rw [sum_add_distrib] at e1
    have ar := arith h3 hmn hc
    rw [← hPc] at ar
    have e3 : m * P.card + (n - m) * P.card = n * P.card := by
      rw [← add_mul]
      congr 1
      omega
    linarith
  obtain ⟨T, hT, hTle⟩ := exists_le_of_sum_le hne
    (f := fun _ => m) (g := fun T => (univ.filter (fun a => (N a ∩ T).card ≤ 2)).card)
    (by simp only [sum_const, smul_eq_mul]; rw [hsum]; linarith)
  exact ⟨T, (mem_powersetCard.1 hT).2, hTle⟩

theorem hole {α β : Type} [DecidableEq α] [DecidableEq β] (m : ℕ) (A : Finset α) (T : Finset β)
    (hA : A.card = m) (hT : T.card = m) (N : α → Finset β) (hN : ∀ a ∈ A, (N a ∩ T).card ≤ 2) :
    ∃ X ⊆ A, ∃ Y ⊆ T, X.card = (m + 1) / 2 - 1 ∧ Y.card = (m + 1) / 2 - 1 ∧
      ∀ x ∈ X, ∀ y ∈ Y, y ∉ N x := by
  let N' : α → Finset β := fun a => if a ∈ A then N a ∩ T else ∅
  have hN' : ∀ a, (N' a).card ≤ 2 := by
    intro a
    by_cases h : a ∈ A
    · simp only [N', if_pos h]
      exact hN a h
    · simp [N', h]
  have hsub : A.biUnion N' ⊆ T := by
    intro y hy
    rw [mem_biUnion] at hy
    obtain ⟨a, ha, hy⟩ := hy
    simp only [N', if_pos ha, mem_inter] at hy
    exact hy.2
  have hb := card_le_card hsub
  obtain ⟨X, hXA, hXc, hXN⟩ := down' N' hN' ((m + 1) / 2 - 1) (m - ((m + 1) / 2 - 1)) A
    (by omega) (by omega)
  have hcard : (m + 1) / 2 - 1 ≤ (T \ X.biUnion N').card := by
    have := le_card_sdiff (X.biUnion N') T
    omega
  obtain ⟨Y, hY, hYc⟩ := exists_subset_card_eq hcard
  refine ⟨X, hXA, Y, hY.trans sdiff_subset, hXc, hYc, ?_⟩
  intro x hx y hy hyx
  have h := hY hy
  rw [mem_sdiff] at h
  refine h.2 (mem_biUnion.2 ⟨x, hx, ?_⟩)
  simp only [N', if_pos (hXA hx), mem_inter]
  exact ⟨hyx, h.1⟩

theorem bihole3 (n : ℕ) (adj : Fin n → Fin n → Prop) (hdeg : ∀ a, {b | adj a b}.ncard ≤ 3)
    (m : ℕ) (hmn : m ≤ n) (hc : m ^ 3 + m * n ^ 2 ≤ n ^ 3) :
    HasBiHole n adj ((m + 1) / 2 - 1) := by
  classical
  rcases lt_or_ge m 3 with hm | hm
  · have h0 : (m + 1) / 2 - 1 = 0 := by omega
    rw [h0]
    exact ⟨∅, ∅, rfl, rfl, by simp⟩
  let N : Fin n → Finset (Fin n) := fun a => univ.filter (adj a)
  have hN : ∀ a, (N a).card ≤ 3 := by
    intro a
    have h := hdeg a
    rw [Set.ncard_eq_toFinset_card'] at h
    convert h using 2
    ext b
    simp [N]
  obtain ⟨T, hTc, hgood⟩ := exists_good N hN hm hmn hc
  obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq hgood
  obtain ⟨X, -, Y, -, hXc, hYc, hXY⟩ := hole m A T hAc hTc N
    (fun a ha => (mem_filter.1 (hA ha)).2)
  exact ⟨X, Y, hXc, hYc, fun x hx y hy hxy => hXY x hx y hy (by simp [N, hxy])⟩

theorem f3_ge (n m : ℕ) (hmn : m ≤ n) (hc : m ^ 3 + m * n ^ 2 ≤ n ^ 3) :
    (m + 1) / 2 - 1 ≤ f n 3 := by
  unfold f
  apply le_csSup
  · refine ⟨n, fun k hk => ?_⟩
    obtain ⟨X, Y, hX, -, -⟩ := hk (fun _ _ => False) (by intro a; simp)
    have := card_le_univ X
    rw [Fintype.card_fin] at this
    omega
  · exact fun adj h => bihole3 n adj h m hmn hc

theorem bound (n : ℕ) : (3411625 : ℝ) / 10000000 * n - 3 / 2 ≤ f n 3 := by
  set m := 682325 * n / 1000000 with hm
  have h1 : 1000000 * m ≤ 682325 * n := by omega
  have h2 : 682325 * n < 1000000 * (m + 1) := by omega
  have hmn : m ≤ n := by omega
  have hc : m ^ 3 + m * n ^ 2 ≤ n ^ 3 := by
    have a1 : (1000000 * m) ^ 3 ≤ (682325 * n) ^ 3 := Nat.pow_le_pow_left h1 3
    have a2 : (1000000 * m) * (1000000 * n) ^ 2 ≤ (682325 * n) * (1000000 * n) ^ 2 :=
      Nat.mul_le_mul_right _ h1
    have : 1000000000000000000 * (m ^ 3 + m * n ^ 2) ≤ 1000000000000000000 * n ^ 3 := by
      ring_nf at a1 a2 ⊢
      nlinarith [Nat.zero_le (n ^ 3)]
    exact Nat.le_of_mul_le_mul_left this (by norm_num)
  have hf := f3_ge n m hmn hc
  have hk : m ≤ 2 * ((m + 1) / 2 - 1) + 2 := by omega
  have hfR : (((m + 1) / 2 - 1 : ℕ) : ℝ) ≤ (f n 3 : ℝ) := by exact_mod_cast hf
  have hkR : (m : ℝ) ≤ 2 * (((m + 1) / 2 - 1 : ℕ) : ℝ) + 2 := by exact_mod_cast hk
  have h2R : (682325 : ℝ) * n < 1000000 * ((m : ℝ) + 1) := by exact_mod_cast h2
  linarith

end X2D

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_10930_c2.main := by
  refine ⟨?_, X2D.bound, ⟨600001, fun n hn => ?_⟩⟩
  · intro n hn
    unfold OMA.S_arxiv_2002_10930_c2.f
    apply IsGreatest.csSup_eq
    exact ⟨fun adj h => X2B.lower n hn adj h, fun k hk => X2B.upper n hn k hk⟩
  · have h := X2D.bound n
    have : (600001 : ℝ) ≤ n := by exact_mod_cast hn
    linarith

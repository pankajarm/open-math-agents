import OMAStatements.S_mo_430201
import Mathlib

namespace W241P
open OMA.S_mo_430201

open Classical in
noncomputable def contract (u : List Bool) (b : Bool) (v : List Bool) : List Bool :=
  if u ++ [b] <+: v then u ++ v.drop (u.length + 1) else v

lemma contract_of (u : List Bool) (b : Bool) (r : List Bool) :
    contract u b (u ++ [b] ++ r) = u ++ r := by
  unfold contract
  rw [if_pos (List.prefix_append _ _)]
  simp

lemma contract_of_not (u : List Bool) (b : Bool) (v : List Bool) (h : ¬ u ++ [b] <+: v) :
    contract u b v = v := by
  unfold contract; rw [if_neg h]

lemma contract_count (u : List Bool) (b c : Bool) (v : List Bool) :
    (contract u b v).count c ≤ v.count c := by
  by_cases h : u ++ [b] <+: v
  · obtain ⟨r, rfl⟩ := h
    rw [contract_of]
    simp only [List.count_append]
    omega
  · rw [contract_of_not _ _ _ h]

lemma contract_length (u : List Bool) (b : Bool) (v : List Bool) :
    (contract u b v).length ≤ v.length := by
  by_cases h : u ++ [b] <+: v
  · obtain ⟨r, rfl⟩ := h
    rw [contract_of]
    simp
  · rw [contract_of_not _ _ _ h]

lemma contract_length_lt (u : List Bool) (b : Bool) (v : List Bool) (h : u ++ [b] <+: v) :
    (contract u b v).length < v.length := by
  obtain ⟨r, rfl⟩ := h
  rw [contract_of]
  simp

lemma pf_aux (u : List Bool) (b : Bool) (v : List Bool) (h1 : ¬ u ++ [b] <+: v)
    (h2 : ¬ u ++ [!b] <+: v) (h3 : u <+: v) : v = u := by
  obtain ⟨s, rfl⟩ := h3
  cases s with
  | nil => simp
  | cons c s =>
    exfalso
    cases b <;> cases c <;> simp_all

lemma step {n : ℕ} (code : Fin n → List Bool) (hc : IsCode code) (i : Fin n)
    (u : List Bool) (b : Bool) (hw : u ++ [b] <+: code i) (hlen : 2 ≤ (code i).length)
    (hfree : ∀ j, ¬ u ++ [!b] <+: code j) :
    IsCode (fun j => contract u b (code j)) := by
  have hlu : u.length + 1 ≤ (code i).length := by
    have := hw.length_le; simpa using this
  have notu : ∀ j, code j <+: u → False := by
    intro j hj
    have hji : code j <+: code i := hj.trans ((List.prefix_append u [b]).trans hw)
    have := hc.2 j i hji
    subst this
    have := hj.length_le
    omega
  refine ⟨?_, ?_⟩
  · intro j
    by_cases h : u ++ [b] <+: code j
    · obtain ⟨r, hr⟩ := h
      simp only
      rw [← hr, contract_of]
      intro he
      have hu : u = [] := (List.append_eq_nil_iff.mp he).1
      have hr0 : r = [] := (List.append_eq_nil_iff.mp he).2
      subst hu hr0
      have hji : code j <+: code i := by rw [← hr]; simpa using hw
      have := hc.2 j i hji
      subst this
      rw [← hr] at hlen
      simp at hlen
    · simp only
      rw [contract_of_not _ _ _ h]
      exact hc.1 j
  · intro j k h
    simp only at h
    by_cases hj : u ++ [b] <+: code j <;> by_cases hk : u ++ [b] <+: code k
    · obtain ⟨rj, hrj⟩ := hj
      obtain ⟨rk, hrk⟩ := hk
      rw [← hrj, ← hrk, contract_of, contract_of] at h
      have h' : rj <+: rk := (List.prefix_append_right_inj u).mp h
      apply hc.2 j k
      rw [← hrj, ← hrk]
      exact (List.prefix_append_right_inj _).mpr h'
    · exfalso
      obtain ⟨rj, hrj⟩ := hj
      rw [← hrj, contract_of, contract_of_not _ _ _ hk] at h
      have hu : u <+: code k := (List.prefix_append u rj).trans h
      have := pf_aux u b (code k) hk (hfree k) hu
      exact notu k (by rw [this])
    · exfalso
      obtain ⟨rk, hrk⟩ := hk
      rw [← hrk, contract_of, contract_of_not _ _ _ hj] at h
      rcases List.prefix_or_prefix_of_prefix h (List.prefix_append u rk) with h1 | h1
      · exact notu j h1
      · have := pf_aux u b (code j) hj (hfree j) h1
        exact notu j (by rw [this])
    · rw [contract_of_not _ _ _ hj, contract_of_not _ _ _ hk] at h
      exact hc.2 j k h

lemma idx_aux (w v : List Bool) (k : ℕ) (hk : k < w.length) (c : Bool)
    (h : w.take k ++ [c] <+: v) : ∃ hv : k < v.length, v[k] = c := by
  have hl : k < (w.take k ++ [c]).length := by simp; omega
  refine ⟨lt_of_lt_of_le hl h.length_le, ?_⟩
  rw [← h.getElem hl]
  simp [List.getElem_append_right, Nat.min_eq_left hk.le]

lemma idx_aux2 (w v : List Bool) (k m : ℕ) (hm : m < w.length) (hkm : k < m) (c : Bool)
    (h : w.take m ++ [c] <+: v) : ∃ hv : k < v.length, v[k] = w[k] := by
  have hl : k < (w.take m ++ [c]).length := by simp; omega
  refine ⟨lt_of_lt_of_le hl h.length_le, ?_⟩
  rw [← h.getElem hl]
  rw [List.getElem_append_left (by simp; omega)]
  simp

lemma exists_free {n : ℕ} (code : Fin n → List Bool) (_hc : IsCode code) (i : Fin n)
    (hL : n ≤ (code i).length) :
    ∃ k, ∃ hk : k < (code i).length, ∀ j, ¬ (code i).take k ++ [!((code i)[k])] <+: code j := by
  by_contra hcon
  push Not at hcon
  choose g hg using hcon
  let F : Option (Fin (code i).length) → Fin n := fun o => match o with
    | none => i
    | some k => g k.1 k.2
  have hF : Function.Injective F := by
    intro o1 o2 he
    match o1, o2 with
    | none, none => rfl
    | none, some k =>
      exfalso
      have he' : i = g k.1 k.2 := he
      have h1 := hg k.1 k.2
      rw [← he'] at h1
      obtain ⟨hv, e⟩ := idx_aux _ _ k.1 k.2 _ h1
      simp at e
    | some k, none =>
      exfalso
      have he' : g k.1 k.2 = i := he
      have h1 := hg k.1 k.2
      rw [he'] at h1
      obtain ⟨hv, e⟩ := idx_aux _ _ k.1 k.2 _ h1
      simp at e
    | some k, some m =>
      have he' : g k.1 k.2 = g m.1 m.2 := he
      have h1 := hg k.1 k.2
      have h2 := hg m.1 m.2
      rw [he'] at h1
      rcases lt_trichotomy k.1 m.1 with hkm | hkm | hkm
      · exfalso
        obtain ⟨hv, e1⟩ := idx_aux _ _ k.1 k.2 _ h1
        obtain ⟨hv', e2⟩ := idx_aux2 _ _ k.1 m.1 m.2 hkm _ h2
        rw [e1] at e2
        simp at e2
      · exact congrArg some (Fin.ext hkm)
      · exfalso
        obtain ⟨hv, e1⟩ := idx_aux _ _ m.1 m.2 _ h2
        obtain ⟨hv', e2⟩ := idx_aux2 _ _ m.1 k.1 k.2 hkm _ h1
        rw [e1] at e2
        simp at e2
  have := Fintype.card_le_of_injective F hF
  simp at this
  omega

lemma reduce {n : ℕ} : ∀ N : ℕ, ∀ code : Fin n → List Bool, (∑ i, (code i).length) = N →
    IsCode code → ∃ c' : Fin n → List Bool, IsCode c' ∧ (∀ i, (c' i).length ≤ max 1 (n - 1)) ∧
      ∀ i bit, (c' i).count bit ≤ (code i).count bit := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro code hN hc
  by_cases hall : ∀ i, (code i).length ≤ max 1 (n - 1)
  · exact ⟨code, hc, hall, fun _ _ => le_rfl⟩
  push Not at hall
  obtain ⟨i, hi⟩ := hall
  have hn : n ≤ (code i).length := by
    have := i.2; rcases Nat.lt_or_ge 1 (n-1) with h | h
    · rw [max_eq_right h.le] at hi; omega
    · omega
  have h2 : 2 ≤ (code i).length := by
    have := le_max_left 1 (n - 1); omega
  obtain ⟨k, hk, hfree⟩ := exists_free code hc i hn
  have hw : (code i).take k ++ [(code i)[k]] <+: code i := by
    rw [List.take_append_getElem]; exact List.take_prefix _ _
  have hc' := step code hc i _ _ hw h2 hfree
  have hlt : (∑ j, (contract ((code i).take k) ((code i)[k]) (code j)).length) < N := by
    rw [← hN]
    apply Finset.sum_lt_sum
    · intro j _; exact contract_length _ _ _
    · exact ⟨i, Finset.mem_univ _, contract_length_lt _ _ _ hw⟩
  obtain ⟨c', h1, h2, h3⟩ := ih _ hlt _ rfl hc'
  exact ⟨c', h1, h2, fun j bit => (h3 j bit).trans (contract_count _ _ _ _)⟩

lemma cost_mono (z z' o o' : ℚ) (hz' : 0 ≤ z') (ho' : 0 ≤ o') (hz : z' ≤ z) (ho : o' ≤ o) :
    z' * o' / (z' + o') ≤ z * o / (z + o) := by
  rcases eq_or_lt_of_le (add_nonneg hz' ho') with h | h
  · rw [← h, div_zero]
    apply div_nonneg <;> nlinarith
  · have h' : 0 < z + o := by linarith
    rw [div_le_div_iff₀ h h']
    nlinarith [mul_nonneg (mul_nonneg hz' (le_trans hz' hz)) (sub_nonneg.2 ho),
      mul_nonneg (mul_nonneg ho' (le_trans ho' ho)) (sub_nonneg.2 hz)]

lemma bit_mono {n : ℕ} (p : Fin n → ℕ) (c c' : Fin n → List Bool)
    (h : ∀ i bit, (c' i).count bit ≤ (c i).count bit) (bit : Bool) :
    bitTotal p c' bit ≤ bitTotal p c bit := by
  unfold bitTotal
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (h i bit)

lemma cost_le {n : ℕ} (p : Fin n → ℕ) (c c' : Fin n → List Bool)
    (h : ∀ i bit, (c' i).count bit ≤ (c i).count bit) : cost p c' ≤ cost p c := by
  unfold cost
  simp only
  apply cost_mono
  · positivity
  · positivity
  · exact_mod_cast bit_mono p c c' h false
  · exact_mod_cast bit_mono p c c' h true

lemma base_code (n : ℕ) : IsCode (fun i : Fin n => List.replicate i.1 false ++ [true]) := by
  refine ⟨fun i => by simp, ?_⟩
  intro i j h
  simp only at h
  have hl := h.length_le
  simp at hl
  apply Fin.ext
  by_contra hne
  have hij : i.1 < j.1 := lt_of_le_of_ne hl hne
  have hi : i.1 < (List.replicate i.1 false ++ [true]).length := by simp
  have := h.getElem hi
  simp [List.getElem_append_right, List.getElem_append_left, hij] at this

end W241P

open OMA.S_mo_430201 W241P in
theorem OMA.solution : type_of% @OMA.S_mo_430201.main := by
  intro n _ p _
  let S : Set (Fin n → List Bool) := {c | IsCode c ∧ ∀ i, (c i).length ≤ max 1 (n - 1)}
  have hfin : S.Finite := by
    apply (Set.Finite.pi (t := fun _ : Fin n => {l : List Bool | l.length ≤ max 1 (n - 1)})
      (fun _ => List.finite_length_le Bool _)).subset
    intro c hc
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    exact hc.2
  have hne : S.Nonempty := by
    obtain ⟨c', h1, h2, _⟩ := reduce _ _ rfl (base_code n)
    exact ⟨c', h1, h2⟩
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image S (cost p) hfin hne
  refine ⟨a, ha.1, ha.2, ?_⟩
  intro other hother
  obtain ⟨c', h1, h2, h3⟩ := reduce _ other rfl hother
  exact (hmin c' ⟨h1, h2⟩).trans (cost_le p other c' h3)


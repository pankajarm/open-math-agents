import OMAStatements.S_arxiv_2006_09216
import Mathlib

namespace OMA.W266

def Dn : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, s => (x - s) :: Dn xs (s + 2)

def Up : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, s => (x + s) :: Up xs (s + 2)

def Tt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, s => s + Tt l (s + 2)

theorem Tt_eq : ∀ l s, Tt l s + l = l * s + l * l := by
  intro l
  induction l with
  | zero => intro s; simp [Tt]
  | succ l ih => intro s; simp only [Tt]; have := ih (s + 2); nlinarith

theorem len_Dn : ∀ L s, (Dn L s).length = L.length := by
  intro L; induction L with
  | nil => intro s; rfl
  | cons x xs ih => intro s; simp [Dn, ih]

theorem len_Up : ∀ L s, (Up L s).length = L.length := by
  intro L; induction L with
  | nil => intro s; rfl
  | cons x xs ih => intro s; simp [Up, ih]

theorem sum_Up : ∀ L s, (Up L s).sum = L.sum + Tt L.length s := by
  intro L; induction L with
  | nil => intro s; rfl
  | cons x xs ih => intro s; simp only [Up, List.sum_cons, ih, List.length_cons, Tt]; ring

theorem Dn_Up : ∀ L s, Dn (Up L s) s = L := by
  intro L; induction L with
  | nil => intro s; rfl
  | cons x xs ih => intro s; simp [Up, Dn, ih]

def G2 (a b : ℕ) : Prop := a + 2 ≤ b

theorem Up_Dn : ∀ L s, L.Pairwise G2 → (∀ x ∈ L, s ≤ x) → Up (Dn L s) s = L := by
  intro L; induction L with
  | nil => intro s _ _; rfl
  | cons x xs ih =>
    intro s hp hs
    rw [List.pairwise_cons] at hp
    simp only [Dn, Up]
    have hx := hs x (by simp)
    rw [ih (s + 2) hp.2 (fun z hz => by have := hp.1 z hz; unfold G2 at this; omega)]
    congr 1
    omega

theorem lbDn : ∀ L s a, L.Pairwise G2 → (∀ x ∈ L, a + s ≤ x) → ∀ y ∈ Dn L s, a ≤ y := by
  intro L; induction L with
  | nil => intro s a _ _ y hy; simp [Dn] at hy
  | cons x xs ih =>
    intro s a hp hs y hy
    rw [List.pairwise_cons] at hp
    simp only [Dn, List.mem_cons] at hy
    have hx := hs x (by simp)
    rcases hy with rfl | hy
    · omega
    · exact ih (s + 2) a hp.2 (fun z hz => by have := hp.1 z hz; unfold G2 at this; omega) y hy

theorem pwDn : ∀ L s, L.Pairwise G2 → (∀ x ∈ L, s ≤ x) → (Dn L s).Pairwise (· ≤ ·) := by
  intro L; induction L with
  | nil => intro s _ _; simp [Dn]
  | cons x xs ih =>
    intro s hp hs
    rw [List.pairwise_cons] at hp
    simp only [Dn]
    have hx := hs x (by simp)
    rw [List.pairwise_cons]
    refine ⟨?_, ih (s + 2) hp.2 (fun z hz => by have := hp.1 z hz; unfold G2 at this; omega)⟩
    exact lbDn xs (s + 2) (x - s) hp.2 (fun z hz => by have := hp.1 z hz; unfold G2 at this; omega)

theorem lbUp : ∀ L s a, (∀ x ∈ L, a ≤ x) → ∀ y ∈ Up L s, a + s ≤ y := by
  intro L; induction L with
  | nil => intro s a _ y hy; simp [Up] at hy
  | cons x xs ih =>
    intro s a hs y hy
    simp only [Up, List.mem_cons] at hy
    have hx := hs x (by simp)
    rcases hy with rfl | hy
    · omega
    · have := ih (s + 2) a (fun z hz => hs z (by simp [hz])) y hy
      omega

theorem pwUp : ∀ L s, L.Pairwise (· ≤ ·) → (Up L s).Pairwise G2 := by
  intro L; induction L with
  | nil => intro s _; simp [Up]
  | cons x xs ih =>
    intro s hp
    rw [List.pairwise_cons] at hp
    simp only [Up]
    rw [List.pairwise_cons]
    refine ⟨fun y hy => ?_, ih (s + 2) hp.2⟩
    have := lbUp xs (s + 2) x hp.1 y hy
    unfold G2; omega

theorem noConsec : ∀ L : List ℕ, L.Pairwise G2 → ∀ x ∈ L, x + 1 ∉ L := by
  intro L; induction L with
  | nil => intro _ x hx; simp at hx
  | cons a l ih =>
    intro hp x hx hx1
    rw [List.pairwise_cons] at hp
    simp only [List.mem_cons] at hx hx1
    rcases hx with rfl | hx <;> rcases hx1 with h1 | h1
    · omega
    · have := hp.1 _ h1; unfold G2 at this; omega
    · have := hp.1 _ hx; unfold G2 at this; omega
    · exact ih hp.2 x hx h1

theorem toG2 : ∀ L : List ℕ, L.Pairwise (· ≤ ·) → L.Nodup → (∀ x ∈ L, x + 1 ∉ L) → L.Pairwise G2 := by
  intro L; induction L with
  | nil => intro _ _ _; simp
  | cons a l ih =>
    intro hp hn hc
    rw [List.pairwise_cons] at hp ⊢
    rw [List.nodup_cons] at hn
    refine ⟨fun y hy => ?_, ih hp.2 hn.2 (fun x hx hx1 => hc x (by simp [hx]) (by simp [hx1]))⟩
    have h1 := hp.1 y hy
    have h2 : y ≠ a := fun e => hn.1 (e ▸ hy)
    have h3 : y ≠ a + 1 := fun e => hc a (by simp) (by simp [← e, hy])
    unfold G2; omega

theorem sum_map_add (L : List ℕ) (c : ℕ) : (L.map (· + c)).sum = L.sum + L.length * c := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring

theorem sum_map_sub (L : List ℕ) (c : ℕ) (h : ∀ x ∈ L, c ≤ x) :
    (L.map (· - c)).sum + L.length * c = L.sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := ih (fun z hz => h z (by simp [hz]))
    have hx := h x (by simp)
    have e : (xs.length + 1) * c = xs.length * c + c := by ring
    rw [e]; omega

theorem map_sub_add (L : List ℕ) (c : ℕ) (h : ∀ x ∈ L, c ≤ x) :
    (L.map (· - c)).map (· + c) = L := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id L]
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp, id]
  have := h x hx; omega

theorem sort_coe_eq (L : List ℕ) (h : L.Pairwise (· ≤ ·)) : Multiset.sort (L : Multiset ℕ) = L := by
  rw [Multiset.coe_sort]
  exact List.mergeSort_eq_self _ h

def psiL (m : ℕ) (s : Multiset ℕ) : List ℕ := Up ((Multiset.sort s).map (· - (m - 1))) 0

def phiL (m : ℕ) (s : Multiset ℕ) : List ℕ := (Dn (Multiset.sort s) 0).map (· + (m - 1))

def Cc (k i m : ℕ) (s : Multiset ℕ) : Prop := Multiset.card s = m ∧ ∀ x ∈ s, m + k - i < x

def Bc (k i m : ℕ) (s : Multiset ℕ) : Prop :=
  Multiset.card s = m ∧ (∀ x ∈ s, k ≤ x) ∧ s.count k ≤ i - 1 ∧ s.Nodup ∧ ∀ x ∈ s, x + 1 ∉ s

theorem Tt_m (m : ℕ) : Tt m 0 = m * (m - 1) := by
  have := Tt_eq m 0
  rw [Nat.mul_sub_one]
  simp at this
  omega

theorem P1 (k i m : ℕ) (hk : 1 ≤ k) (hi : i = 1 ∨ i = 2) (s : Multiset ℕ) (h : Cc k i m s) :
    ∀ z ∈ (Multiset.sort s).map (· - (m - 1)), k + 2 - i ≤ z := by
  intro z hz
  rw [List.mem_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [Multiset.mem_sort] at hx
  have := h.2 x hx
  have hm : 1 ≤ m := by
    have := Multiset.card_pos_iff_exists_mem.2 ⟨x, hx⟩
    rw [h.1] at this; omega
  omega

theorem P2 (m : ℕ) (s : Multiset ℕ) :
    ((Multiset.sort s).map (· - (m - 1))).Pairwise (· ≤ ·) :=
  (Multiset.pairwise_sort s _).map _ (fun a b h => Nat.sub_le_sub_right h _)

theorem lenPsi (m : ℕ) (s : Multiset ℕ) : (psiL m s).length = Multiset.card s := by
  simp [psiL, len_Up]

theorem lenPhi (m : ℕ) (s : Multiset ℕ) : (phiL m s).length = Multiset.card s := by
  simp [phiL, len_Dn]

theorem P3 (k i m : ℕ) (hk : 1 ≤ k) (hi : i = 1 ∨ i = 2) (s : Multiset ℕ) (h : Cc k i m s) :
    Bc k i m (psiL m s : Multiset ℕ) := by
  have hlb : ∀ y ∈ psiL m s, k + 2 - i ≤ y := by
    intro y hy
    have := lbUp _ 0 (k + 2 - i) (P1 k i m hk hi s h) y hy
    omega
  have hg : (psiL m s).Pairwise G2 := pwUp _ 0 (P2 m s)
  have hnd : (psiL m s).Nodup := hg.imp (fun {a b} hab => by unfold G2 at hab; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Multiset.coe_card, lenPsi]; exact h.1
  · intro x hx
    have := hlb x (Multiset.mem_coe.1 hx)
    omega
  · rcases hi with rfl | rfl
    · simp only [Nat.sub_self, nonpos_iff_eq_zero, Multiset.count_eq_zero]
      intro hx
      have := hlb k (Multiset.mem_coe.1 hx)
      omega
    · exact (Multiset.nodup_iff_count_le_one.1 (Multiset.coe_nodup.2 hnd)) k
  · exact Multiset.coe_nodup.2 hnd
  · intro x hx hx1
    exact noConsec _ hg x (Multiset.mem_coe.1 hx) (Multiset.mem_coe.1 hx1)

theorem P4 (k i m : ℕ) (hk : 1 ≤ k) (hi : i = 1 ∨ i = 2) (s : Multiset ℕ) (h : Cc k i m s) :
    (psiL m s).sum = s.sum := by
  unfold psiL
  rw [sum_Up, List.length_map, Multiset.length_sort (r := (· ≤ ·)), h.1, Tt_m]
  have := sum_map_sub (Multiset.sort s) (m - 1) (by
    intro x hx
    rw [Multiset.mem_sort] at hx
    have := h.2 x hx
    omega)
  rw [Multiset.length_sort (r := (· ≤ ·)), h.1] at this
  rw [← Multiset.sort_eq (s := s) (r := (· ≤ ·)), Multiset.sum_coe]
  rw [Multiset.sort_eq (s := s) (r := (· ≤ ·))]
  omega

theorem P5 (k i m : ℕ) (hi : i = 1 ∨ i = 2) (s : Multiset ℕ) (h : Bc k i m s) :
    ∀ x ∈ Multiset.sort s, k + 2 - i ≤ x := by
  intro x hx
  rw [Multiset.mem_sort] at hx
  have h1 := h.2.1 x hx
  rcases hi with rfl | rfl
  · have h2 := h.2.2.1
    simp only [Nat.sub_self, nonpos_iff_eq_zero, Multiset.count_eq_zero] at h2
    have : x ≠ k := fun e => h2 (e ▸ hx)
    omega
  · omega

theorem P6 (k i m : ℕ) (s : Multiset ℕ) (h : Bc k i m s) : (Multiset.sort s).Pairwise G2 := by
  apply toG2
  · exact Multiset.pairwise_sort s _
  · have := h.2.2.2.1
    rw [← Multiset.sort_eq (s := s) (r := (· ≤ ·))] at this
    exact Multiset.coe_nodup.1 this
  · intro x hx hx1
    rw [Multiset.mem_sort] at hx hx1
    exact h.2.2.2.2 x hx hx1

theorem P7 (k i m : ℕ) (hk : 1 ≤ k) (hi : i = 1 ∨ i = 2) (s : Multiset ℕ) (h : Bc k i m s) :
    Cc k i m (phiL m s : Multiset ℕ) := by
  refine ⟨?_, ?_⟩
  · rw [Multiset.coe_card, lenPhi]; exact h.1
  · intro x hx
    rw [Multiset.mem_coe] at hx
    have hm : 1 ≤ m := by
      have := List.length_pos_of_mem hx
      rw [lenPhi, h.1] at this
      omega
    unfold phiL at hx
    rw [List.mem_map] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have := lbDn _ 0 (k + 2 - i) (P6 k i m s h) (by
      intro x hx; have := P5 k i m hi s h x hx; omega) z hz
    omega

theorem P8 (k i m : ℕ) (hi : i = 1 ∨ i = 2) (s : Multiset ℕ) (h : Bc k i m s) :
    (phiL m s).sum = s.sum := by
  unfold phiL
  rw [sum_map_add, len_Dn, Multiset.length_sort (r := (· ≤ ·)), h.1]
  have e := Up_Dn (Multiset.sort s) 0 (P6 k i m s h) (fun x _ => Nat.zero_le x)
  have e2 := congrArg List.sum e
  rw [sum_Up, len_Dn, Multiset.length_sort (r := (· ≤ ·)), h.1, Tt_m] at e2
  rw [← Multiset.sort_eq (s := s) (r := (· ≤ ·)), Multiset.sum_coe, Multiset.sort_eq (s := s) (r := (· ≤ ·))]
  omega

theorem P9 (k i m : ℕ) (hk : 1 ≤ k) (hi : i = 1 ∨ i = 2) (s : Multiset ℕ) (h : Cc k i m s) :
    (phiL m (psiL m s : Multiset ℕ) : Multiset ℕ) = s := by
  have hg : (psiL m s).Pairwise G2 := pwUp _ 0 (P2 m s)
  unfold phiL
  rw [sort_coe_eq _ (hg.imp (fun {a b} hab => by unfold G2 at hab; omega))]
  unfold psiL
  rw [Dn_Up, map_sub_add]
  · exact Multiset.sort_eq (s := s) (r := (· ≤ ·))
  · intro x hx
    rw [Multiset.mem_sort] at hx
    have := h.2 x hx
    omega

theorem P10 (k i m : ℕ) (s : Multiset ℕ) (h : Bc k i m s) :
    (psiL m (phiL m s : Multiset ℕ) : Multiset ℕ) = s := by
  have hp := pwDn (Multiset.sort s) 0 (P6 k i m s h) (fun x _ => Nat.zero_le x)
  unfold psiL phiL
  rw [sort_coe_eq _ (hp.map (· + (m - 1)) (fun a b hab => Nat.add_le_add_right hab _))]
  rw [List.map_map]
  have e : ((· - (m - 1)) ∘ (· + (m - 1))) = id := by
    funext x; simp
  rw [e, List.map_id, Up_Dn _ 0 (P6 k i m s h) (fun x _ => Nat.zero_le x)]
  exact Multiset.sort_eq (s := s) (r := (· ≤ ·))

end OMA.W266

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_09216.main := by
  intro n m k i hk hi
  unfold OMA.S_arxiv_2006_09216.c OMA.S_arxiv_2006_09216.b
  refine Finset.card_bij'
    (fun q hq => (⟨(OMA.W266.psiL m q.parts : Multiset ℕ), by
        intro x hx
        have hq' : OMA.W266.Cc k i m q.parts := (Finset.mem_filter.1 hq).2
        have := (OMA.W266.P3 k i m hk hi q.parts hq').2.1 x hx
        omega, by
        have hq' : OMA.W266.Cc k i m q.parts := (Finset.mem_filter.1 hq).2
        rw [Multiset.sum_coe, OMA.W266.P4 k i m hk hi q.parts hq', q.parts_sum]⟩ : n.Partition))
    (fun p hp => (⟨(OMA.W266.phiL m p.parts : Multiset ℕ), by
        intro x hx
        have hp' : OMA.W266.Bc k i m p.parts := (Finset.mem_filter.1 hp).2
        have := (OMA.W266.P7 k i m hk hi p.parts hp').2 x hx
        omega, by
        have hp' : OMA.W266.Bc k i m p.parts := (Finset.mem_filter.1 hp).2
        rw [Multiset.sum_coe, OMA.W266.P8 k i m hi p.parts hp', p.parts_sum]⟩ : n.Partition))
    ?_ ?_ ?_ ?_
  · intro q hq
    have hq' : OMA.W266.Cc k i m q.parts := (Finset.mem_filter.1 hq).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, OMA.W266.P3 k i m hk hi q.parts hq'⟩
  · intro p hp
    have hp' : OMA.W266.Bc k i m p.parts := (Finset.mem_filter.1 hp).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, OMA.W266.P7 k i m hk hi p.parts hp'⟩
  · intro q hq
    have hq' : OMA.W266.Cc k i m q.parts := (Finset.mem_filter.1 hq).2
    exact Nat.Partition.ext (OMA.W266.P9 k i m hk hi q.parts hq')
  · intro p hp
    have hp' : OMA.W266.Bc k i m p.parts := (Finset.mem_filter.1 hp).2
    exact Nat.Partition.ext (OMA.W266.P10 k i m p.parts hp')

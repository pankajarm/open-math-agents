import OMAStatements.S_oeis_a016777_c2
import Mathlib

namespace PfA016777
open OMA.S_oeis_a016777_c2

lemma window (S : Finset ℕ) (a b : ℕ)
    (h : ∀ x ∈ S, ∀ y ∈ S, a ≤ x → x ≤ b → a ≤ y → y ≤ b → x + y ≠ a + b) :
    2 * (S ∩ Finset.Icc a b).card ≤ b + 1 - a := by
  set T := S ∩ Finset.Icc a b with hT
  have hm : ∀ x ∈ T, x ∈ S ∧ a ≤ x ∧ x ≤ b := by
    intro x hx; simpa [hT, Finset.mem_inter, Finset.mem_Icc] using hx
  have hinj : (T.image (fun x => a + b - x)).card = T.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have := hm x hx; have := hm y hy
    have hxy' : a + b - x = a + b - y := hxy
    omega
  have hd : Disjoint T (T.image (fun x => a + b - x)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hx'
    have h1 := hm x hx; have h2 := hm y hy
    exact h x h1.1 y h2.1 h1.2.1 h1.2.2 h2.2.1 h2.2.2 (by omega)
  have hs : T ∪ T.image (fun x => a + b - x) ⊆ Finset.Icc a b := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · have := hm x hx; exact Finset.mem_Icc.2 this.2
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hx
      have := hm y hy
      exact Finset.mem_Icc.2 (by omega)
  have := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd, hinj, Nat.card_Icc] at this
  omega

lemma blocks (A : Finset ℕ) (hP : PropP A) (m : ℕ) (hm : m ∈ A) (h0 : 0 < m) (k : ℕ) :
    2 * (A ∩ Finset.Ico (m+1) ((k+1)*m+1)).card ≤ k * (m-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hw := window A ((k+1)*m+1) ((k+1)*m+(m-1)) (by
      intro x hx y hy h1 _ h2 _ he
      have hkm : m ≤ (k+1)*m := Nat.le_mul_of_pos_left m (by omega)
      refine hP x hx y hy m hm (by omega) (by omega) ?_
      rw [he]; refine ⟨2*(k+1)+1, ?_⟩
      have : (k+1)*m+1+((k+1)*m+(m-1)) = (k+1)*m+(k+1)*m+m := by omega
      rw [this]; ring)
    have hsub : A ∩ Finset.Ico (m+1) ((k+1+1)*m+1) ⊆
        (A ∩ Finset.Ico (m+1) ((k+1)*m+1)) ∪ (A ∩ Finset.Icc ((k+1)*m+1) ((k+1)*m+(m-1))) := by
      intro x hx
      obtain ⟨hxA, hx2⟩ := Finset.mem_inter.1 hx
      rw [Finset.mem_Ico] at hx2
      have he : (k+1+1)*m = (k+1)*m+m := by ring
      rw [he] at hx2
      have hne : x ≠ (k+1)*m+m := by
        intro hxe
        refine hP x hxA x hxA m hm (by omega) (by omega) ?_
        rw [hxe]; exact ⟨2*(k+2), by ring⟩
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_Ico, Finset.mem_Icc]
      by_cases hc : x < (k+1)*m+1
      · left; exact ⟨hxA, by omega, hc⟩
      · right; exact ⟨hxA, by omega, by omega⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (A ∩ Finset.Ico (m+1) ((k+1)*m+1)) (A ∩ Finset.Icc ((k+1)*m+1) ((k+1)*m+(m-1)))
    have h3 : (k+1)*(m-1) = k*(m-1)+(m-1) := by ring
    omega

lemma part1 (n : ℕ) (hn : 1 ≤ n) : PropP (Finset.Icc (2 * n - 1) (3 * n - 2)) := by
  intro x hx y hy z hz h1 h2 hd
  rw [Finset.mem_Icc] at *
  obtain ⟨c, hc⟩ := hd
  have h3 : 2 < c := by
    by_contra h
    have : z * c ≤ z * 2 := Nat.mul_le_mul_left z (by omega)
    omega
  have : z * 3 ≤ z * c := Nat.mul_le_mul_left z h3
  omega

lemma part2 (A : Finset ℕ) (hne : A.Nonempty) (hpos : ∀ a ∈ A, 0 < a) (hP : PropP A)
    (h2 : ∀ x ∈ A, ∀ z ∈ A, x ≤ 2 * z) : 3 * A.card ≤ A.max' hne + 2 := by
  set m := A.min' hne with hmd
  set N := A.max' hne with hNd
  have hm : m ∈ A := A.min'_mem hne
  have hN : N ∈ A := A.max'_mem hne
  have hmin : ∀ a ∈ A, m ≤ a := fun a ha => A.min'_le a ha
  have hmax : ∀ a ∈ A, a ≤ N := fun a ha => A.le_max' a ha
  have h0 := hpos m hm
  have hmN := hmin N hN
  have hN2 : N < 2 * m := by
    rcases (h2 N hN m hm).lt_or_eq with h | h
    · exact h
    · exact absurd ⟨4, by omega⟩ (hP N hN N hN m hm (by omega) (by omega))
  by_cases hc : 2 * N < 3 * m
  · have : A ⊆ Finset.Icc m N := fun a ha => Finset.mem_Icc.2 ⟨hmin a ha, hmax a ha⟩
    have := Finset.card_le_card this
    rw [Nat.card_Icc] at this
    omega
  · have hw := window A (3*m-N) N (by
      intro x hx y hy h1 _ h3 _ he
      exact hP x hx y hy m hm (by omega) (by omega) ⟨3, by omega⟩)
    have hsub : A ⊆ Finset.Icc m (3*m-N-1) ∪ (A ∩ Finset.Icc (3*m-N) N) := by
      intro a ha
      have := hmin a ha; have := hmax a ha
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_Icc]
      by_cases hc : a < 3*m-N
      · left; omega
      · right; exact ⟨ha, by omega, by omega⟩
    have h1 := Finset.card_le_card hsub
    have h3 := Finset.card_union_le (Finset.Icc m (3*m-N-1)) (A ∩ Finset.Icc (3*m-N) N)
    rw [Nat.card_Icc] at h3
    omega

lemma part3 (A : Finset ℕ) (hne : A.Nonempty) (hpos : ∀ a ∈ A, 0 < a) (hP : PropP A) :
    2 * A.card ≤ A.max' hne + 1 := by
  set m := A.min' hne with hmd
  set N := A.max' hne with hNd
  have hm : m ∈ A := A.min'_mem hne
  have hN : N ∈ A := A.max'_mem hne
  have hmin : ∀ a ∈ A, m ≤ a := fun a ha => A.min'_le a ha
  have hmax : ∀ a ∈ A, a ≤ N := fun a ha => A.le_max' a ha
  have h0 := hpos m hm
  have hmN := hmin N hN
  have hk : 1 ≤ N / m := Nat.div_pos hmN h0
  have hb := blocks A hP m hm h0 (N/m)
  have hlt : N < (N/m+1)*m := (Nat.div_lt_iff_lt_mul h0).1 (Nat.lt_succ_self _)
  have hle : N/m*m ≤ N := Nat.div_mul_le_self N m
  have hsub : A ⊆ {m} ∪ (A ∩ Finset.Ico (m+1) ((N/m+1)*m+1)) := by
    intro a ha
    have := hmin a ha; have := hmax a ha
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_Ico, Finset.mem_singleton]
    by_cases hc : a = m
    · left; exact hc
    · right; exact ⟨ha, by omega, by omega⟩
  have h1 := Finset.card_le_card hsub
  have h3 := Finset.card_union_le {m} (A ∩ Finset.Ico (m+1) ((N/m+1)*m+1))
  rw [Finset.card_singleton] at h3
  have h4 : N/m*(m-1) + N/m = N/m*m := by
    obtain ⟨t, ht⟩ : ∃ t, m = t + 1 := ⟨m-1, by omega⟩
    rw [ht]; simp only [Nat.add_sub_cancel]; ring
  omega

end PfA016777

theorem OMA.solution : type_of% @OMA.S_oeis_a016777_c2.main := by
  refine ⟨fun n hn => ⟨by rw [Nat.card_Icc]; omega, fun a ha => by rw [Finset.mem_Icc] at ha; omega,
    PfA016777.part1 n hn⟩, ?_, ?_⟩
  · intro n A hn hc hpos hP h2
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    exact ⟨_, A.max'_mem hne, hc ▸ PfA016777.part2 A hne hpos hP h2⟩
  · intro n A hn hc hpos hP
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    exact ⟨_, A.max'_mem hne, hc ▸ PfA016777.part3 A hne hpos hP⟩

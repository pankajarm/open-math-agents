import OMAStatements.S_oeis_a322069_c2
import Mathlib

/-!
Source https://oeis.org/A322069. Credit for part (i) goes to @tchayen (first Lean proof, PR 38056)
and @StarrySky123123 (inductive construction, PR 352070).
Part (i) is the proof on upstream main (PR 352070, building on PR 38056), copied with its
namespace renamed. Part (ii) runs the same insertion on a closed walk (a list whose first and
last entries agree), with the offset 2 for even N, 4 for N = 1 mod 4 and 8 for N = 3 mod 4.
-/
namespace Q4Paths322069

open Finset

private def arcs : List ℕ → List (ℕ × ℕ)
  | a::b::t => (a,b)::arcs (b::t)
  | _ => []

private def cost (e : ℕ × ℕ) := (1:ℚ) / ((e.1:ℚ)*e.2)
private def adjSum (l : List ℕ) := ((arcs l).map cost).sum

private def offset (j : ℕ) := if j%3=1 then 6 else 3

private abbrev Valid (l : List ℕ) (n : ℕ) :=
  l.length=n ∧ (∀ i < n, i+1 ∈ l) ∧ l.headD 0 < l.getLastD 0 ∧ adjSum l=1

private abbrev Ready (l : List ℕ) (n : ℕ) :=
  ∀ j : ℕ, j ≤ n → n < j+offset j →
    (j,offset j) ∈ arcs l ∨ (offset j,j) ∈ arcs l

private theorem cut (l : List ℕ) {a b : ℕ} (h : (a,b) ∈ arcs l) :
    ∃ p q, l=p++a::b::q := by
  induction l with
  | nil => simp [arcs] at h
  | cons x l ih =>
    cases l with
    | nil => simp [arcs] at h
    | cons y q =>
      rw [arcs,List.mem_cons] at h
      rcases h with e|e
      · rw [Prod.mk.injEq] at e
        exact ⟨[],q,by simp [e.1,e.2]⟩
      obtain ⟨p,t,f⟩ := ih e
      exact ⟨x::p,t,by simp [←f]⟩

private theorem glue (p : List ℕ) (a : ℕ) (q : List ℕ) :
    arcs (p++a::q)=arcs (p++[a]) ++ arcs (a::q) := by
  induction p with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y t => simp only [List.cons_append,arcs] at ih ⊢;rw [ih]

set_option maxHeartbeats 1200000 in
private theorem ready (n : ℕ) (hn : 12≤n) :
    ∃ l, Valid l n ∧ Ready l n := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨[9,2,1,4,5,12,3,11,8,7,6,10],by decide +kernel,by
      intro j hj
      interval_cases j <;> decide +kernel⟩
  | succ n hn ih =>
    obtain ⟨l,⟨len,mem,ends,val⟩,grow⟩ := ih
    let r := n+1-offset (n+1)
    have bound (u : ℕ) : offset u=3 ∨ offset u=6 := by unfold offset;split <;> simp
    have rel : offset r=offset (n+1) := by
      change (if r%3=1 then 6 else 3) = _
      have b := bound (n+1)
      rw [show r%3=(n+1)%3 by unfold r;omega]
      rfl
    have bnd := bound (n+1)
    have next := grow r (by unfold r;omega) (by rw [rel];unfold r;omega)
    rw [rel] at next
    obtain ⟨a,b,e,pa,pb,sum,tag⟩ :
        ∃ a b, (a,b) ∈ arcs l ∧ 0<a ∧ 0<b ∧ a+b=n+1 ∧
          (a=offset (n+1) ∨ b=offset (n+1)) := by
      rcases next with h|h
      · exact ⟨r,_,h,by unfold r;omega,by omega,by unfold r;omega,.inr rfl⟩
      · exact ⟨_,r,h,by omega,by unfold r;omega,by unfold r;omega,.inl rfl⟩
    obtain ⟨p,q,rfl⟩ := cut _ e
    refine ⟨p++a::(n+1)::b::q,⟨?_,?_,?_,?_⟩,?_⟩
    · simp at len ⊢;omega
    · intro i hi
      by_cases h : i=n
      · simp [h]
      have w := mem i (by omega)
      simp only [List.mem_append,List.mem_cons] at w ⊢
      tauto
    · simpa only [List.headD_eq_head?_getD,List.head?_append,List.head?_cons,
        List.getLastD_eq_getLast?,List.getLast?_append,List.getLast?_cons_cons] using ends
    · have split : cost (a,n+1)+cost (n+1,b)=cost (a,b) := by
        rw [←sum]
        unfold cost
        push_cast
        field_simp
        ring
      unfold adjSum at val ⊢
      rw [glue p a,arcs,arcs,List.map_append,List.sum_append] 
      rw [glue p a,arcs,List.map_append,List.sum_append] at val
      simp only [List.map_cons,List.sum_cons] at val ⊢
      rw [←add_assoc (cost (a,n+1)),split]
      exact val
    · intro j hj h
      rw [glue p a,arcs,arcs]
      by_cases now : j=n+1
      · subst j
        simp only [List.mem_append,List.mem_cons,Prod.mk.injEq]
        rcases tag with x|x <;> simp [x]
      have old := grow j (by omega) (by omega)
      rw [glue p a,arcs] at old
      simp only [List.mem_append,List.mem_cons,Prod.mk.injEq] at old ⊢
      have ab : ¬(j=a ∧ offset j=b) := by omega
      have ba : ¬(offset j=a ∧ j=b) := by omega
      simp only [ab,ba,false_or] at old
      exact old.imp (Or.imp_right fun e => .inr (.inr e))
        (Or.imp_right fun e => .inr (.inr e))

private theorem empty : adjSum []=0 := rfl
private theorem single (a : ℕ) : adjSum [a]=0 := rfl
private theorem more (a b : ℕ) (l : List ℕ) :
    adjSum (a::b::l)=(1:ℚ) / ((a:ℚ)*b)+adjSum (b::l) := rfl

private lemma adjSum_eq_finset_sum (l : List ℕ) :
    adjSum l =
      ∑ k ∈ Icc 1 (l.length - 1),
        (1 : ℚ) / ((l.getD (k - 1) 0 : ℚ) * (l.getD k 0 : ℚ)) := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.add_comm 1]
  induction l with
  | nil => simp [empty]
  | cons a t ih =>
    cases t with
    | nil => simp [single]
    | cons b t =>
      simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
      rw [more, ih, sum_range_succ']
      rw [add_comm]
      simp only [List.getD_cons_zero, List.getD_cons_succ]

private theorem base (n : ℕ) (lo : 5<n) : ∃ l, Valid l n := by
  by_cases h : 12≤n
  · obtain ⟨l,g,_⟩ := ready n h
    exact ⟨l,g⟩
  interval_cases n
  · exact ⟨[2,1,3,4,5,6],by decide +kernel⟩
  · exact ⟨[2,1,3,7,4,5,6],by decide +kernel⟩
  · exact ⟨[2,1,3,8,7,6,5,4],by decide +kernel⟩
  · exact ⟨[3,2,1,5,4,9,8,7,6],by decide +kernel⟩
  · exact ⟨[2,1,4,3,5,6,7,8,9,10],by decide +kernel⟩
  · exact ⟨[2,1,4,3,5,11,6,7,8,9,10],by decide +kernel⟩

end Q4Paths322069

open Q4Paths322069 Finset in
theorem Q4Paths322069.part1 : ∀ n : ℕ, 5 < n →
    ∃ f : ℕ → ℕ, Set.BijOn f (Set.Icc 1 n) (Set.Icc 1 n) ∧ f 1 < f n ∧
      ∑ k ∈ Finset.Icc 1 (n - 1), (1 : ℚ) / ((f k : ℚ) * (f (k + 1) : ℚ)) = 1 := by
  intro n hn
  obtain ⟨l,len,mem,ends,val⟩ := base n hn
  let f : ℕ → ℕ := fun k => l.getD (k-1) 0
  have eq : (Icc 1 n).image f = Icc 1 n := by
    symm
    apply eq_of_subset_of_card_le _ card_image_le
    intro x hx
    rw [mem_Icc] at hx
    have h : x ∈ l := by simpa [Nat.sub_add_cancel hx.1] using mem (x-1) (by omega)
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
    exact mem_image.mpr ⟨i+1,mem_Icc.mpr ⟨by omega,by omega⟩,by
      simp [f,List.getD_eq_getElem?_getD,hi]⟩
  have bij : Set.BijOn f (Set.Icc 1 n) (Set.Icc 1 n) := by
    have i : Set.InjOn f (Icc 1 n : Finset ℕ) :=
      card_image_iff.mp (congrArg Finset.card eq)
    have b := i.bijOn_image
    rw [←coe_image,eq,coe_Icc] at b
    exact b
  refine ⟨f,bij,?_,?_⟩
  · rw [List.headD_eq_getD,List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,len] at ends
    simpa only [f,Nat.sub_self,List.getD_eq_getElem?_getD] using ends
  · rw [adjSum_eq_finset_sum,len] at val
    simpa [f] using val

namespace Q4Circ322069

open Q4Paths322069 Finset

private def off (j : ℕ) := if j % 2 = 0 then 2 else if j % 4 = 1 then 4 else 8

private abbrev CV (c : List ℕ) (n : ℕ) :=
  c.length = n + 1 ∧ (∀ i < n, i + 1 ∈ c) ∧ c.headD 0 = c.getLastD 0 ∧ adjSum c = 1

private abbrev CR (c : List ℕ) (n : ℕ) :=
  ∀ j : ℕ, j ≤ n → n < j + off j → (j, off j) ∈ arcs c ∨ (off j, j) ∈ arcs c

set_option maxHeartbeats 1200000 in
private theorem cready (n : ℕ) (hn : 10 ≤ n) : ∃ c, CV c n ∧ CR c n := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨[1,2,10,3,8,7,6,5,9,4,1], by decide +kernel, by
      intro j hj
      interval_cases j <;> decide +kernel⟩
  | succ n hn ih =>
    obtain ⟨l, ⟨len, mem, ends, val⟩, grow⟩ := ih
    let r := n + 1 - off (n + 1)
    have bound (u : ℕ) : off u = 2 ∨ off u = 4 ∨ off u = 8 := by
      unfold off; split_ifs <;> simp
    have rel : off r = off (n + 1) := by
      have b := bound (n + 1)
      unfold off at b ⊢
      unfold r
      unfold off
      split_ifs at b ⊢ <;> omega
    have bnd := bound (n + 1)
    have next := grow r (by unfold r; omega) (by rw [rel]; unfold r; omega)
    rw [rel] at next
    obtain ⟨a, b, e, pa, pb, sum, tag⟩ :
        ∃ a b, (a, b) ∈ arcs l ∧ 0 < a ∧ 0 < b ∧ a + b = n + 1 ∧
          (a = off (n + 1) ∨ b = off (n + 1)) := by
      rcases next with h | h
      · exact ⟨r, _, h, by unfold r; omega, by omega, by unfold r; omega, .inr rfl⟩
      · exact ⟨_, r, h, by omega, by unfold r; omega, by unfold r; omega, .inl rfl⟩
    obtain ⟨p, q, rfl⟩ := cut _ e
    refine ⟨p ++ a :: (n + 1) :: b :: q, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp at len ⊢; omega
    · intro i hi
      by_cases h : i = n
      · simp [h]
      have w := mem i (by omega)
      simp only [List.mem_append, List.mem_cons] at w ⊢
      tauto
    · simpa only [List.headD_eq_head?_getD, List.head?_append, List.head?_cons,
        List.getLastD_eq_getLast?, List.getLast?_append, List.getLast?_cons_cons] using ends
    · have split : cost (a, n + 1) + cost (n + 1, b) = cost (a, b) := by
        rw [← sum]
        unfold cost
        push_cast
        field_simp
        ring
      unfold adjSum at val ⊢
      rw [glue p a, arcs, arcs, List.map_append, List.sum_append]
      rw [glue p a, arcs, List.map_append, List.sum_append] at val
      simp only [List.map_cons, List.sum_cons] at val ⊢
      rw [← add_assoc (cost (a, n + 1)), split]
      exact val
    · intro j hj h
      rw [glue p a, arcs, arcs]
      by_cases now : j = n + 1
      · subst j
        simp only [List.mem_append, List.mem_cons, Prod.mk.injEq]
        rcases tag with x | x <;> simp [x]
      have old := grow j (by omega) (by omega)
      rw [glue p a, arcs] at old
      simp only [List.mem_append, List.mem_cons, Prod.mk.injEq] at old ⊢
      have ab : ¬(j = a ∧ off j = b) := by omega
      have ba : ¬(off j = a ∧ j = b) := by omega
      simp only [ab, ba, false_or] at old
      exact old.imp (Or.imp_right fun e => .inr (.inr e))
        (Or.imp_right fun e => .inr (.inr e))

/-- The function read off a closed walk. -/
private def G (c : List ℕ) (k : ℕ) : ℕ := c.getD (k - 1) 0

private theorem last_eq (c : List ℕ) (n : ℕ) (len : c.length = n + 1) :
    c.getLastD 0 = c.getD n 0 := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, len, List.getD_eq_getElem?_getD]
  simp

private theorem head_eq (c : List ℕ) : c.headD 0 = c.getD 0 0 := by
  cases c <;> rfl

private theorem extract (c : List ℕ) (n : ℕ) (hn : 1 ≤ n) (h : CV c n) :
    Set.BijOn (G c) (Set.Icc 1 n) (Set.Icc 1 n) ∧
    ∑ k ∈ Icc 1 (n - 1), (1 : ℚ) / ((G c k : ℚ) * (G c (k + 1) : ℚ)) +
      (1 : ℚ) / ((G c n : ℚ) * (G c 1 : ℚ)) = 1 ∧
    ∀ a b, (a, b) ∈ arcs c → s(a, b) ∈ OMA.S_oeis_a322069_c2.cycEdges n (G c) := by
  obtain ⟨len, mem, ends, val⟩ := h
  rw [head_eq, last_eq c n len] at ends
  refine ⟨?_, ?_, ?_⟩
  · have eq : (Icc 1 n).image (G c) = Icc 1 n := by
      symm
      apply eq_of_subset_of_card_le _ card_image_le
      intro x hx
      rw [mem_Icc] at hx
      have h : x ∈ c := by simpa [Nat.sub_add_cancel hx.1] using mem (x - 1) (by omega)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
      by_cases hin : i = n
      · subst hin
        refine mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, hn⟩, ?_⟩
        show c.getD 0 0 = _
        rw [ends]
        simp [List.getD_eq_getElem?_getD, hi]
      exact mem_image.mpr ⟨i + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by
        simp [G, List.getD_eq_getElem?_getD, hi]⟩
    have i : Set.InjOn (G c) (Icc 1 n : Finset ℕ) :=
      card_image_iff.mp (congrArg Finset.card eq)
    have b := i.bijOn_image
    rw [← coe_image, eq, coe_Icc] at b
    exact b
  · rw [adjSum_eq_finset_sum, len, Nat.add_sub_cancel] at val
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_Icc_succ_top (by omega)] at val
    have key : ∑ k ∈ Icc 1 (m + 1 - 1), (1 : ℚ) / ((G c k : ℚ) * (G c (k + 1) : ℚ)) =
        ∑ k ∈ Icc 1 m, (1 : ℚ) / ((c.getD (k - 1) 0 : ℚ) * (c.getD k 0 : ℚ)) := by
      rw [Nat.add_sub_cancel]
      apply Finset.sum_congr rfl
      intro k hk
      simp [G]
    have last : G c (m + 1) = c.getD m 0 := by simp [G]
    have first : G c 1 = c.getD (m + 1) 0 := by show c.getD 0 0 = _; exact ends
    rw [Nat.add_sub_cancel] at val
    rw [key, last, first]
    exact val
  · intro a b hab
    obtain ⟨p, q, rfl⟩ := cut _ hab
    simp only [List.length_append, List.length_cons] at len
    unfold OMA.S_oeis_a322069_c2.cycEdges
    have ga : G (p ++ a :: b :: q) (p.length + 1) = a := by
      simp [G]
    by_cases hq : q = []
    · subst hq
      have gb : G (p ++ [a, b]) 1 = b := by
        have e1 : G (p ++ [a, b]) 1 = (p ++ [a, b]).getD 0 0 := by simp [G]
        rw [e1, ends]
        simp at len ⊢
        subst len
        simp
      have hn' : n = p.length + 1 := by simp at len; omega
      rw [hn', gb]
      rw [ga]
      exact Finset.mem_insert_self _ _
    · have hq' : 1 ≤ q.length := by
        cases q with
        | nil => exact absurd rfl hq
        | cons _ _ => simp
      have gb : G (p ++ a :: b :: q) (p.length + 1 + 1) = b := by simp [G]
      apply Finset.mem_insert_of_mem
      refine Finset.mem_image.mpr ⟨p.length + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [ga, gb]

private theorem not_id (n a b : ℕ)
    (h : ¬(b = a + 1 ∨ a = b + 1 ∨ (a = n ∧ b = 1) ∨ (a = 1 ∧ b = n))) :
    s(a, b) ∉ OMA.S_oeis_a322069_c2.cycEdges n id := by
  unfold OMA.S_oeis_a322069_c2.cycEdges
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc, Sym2.eq_iff, id]
  rintro (⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨k, _, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩) <;> omega

private theorem circ (n : ℕ) (hn : 6 < n) : ∃ c, CV c n ∧ ∃ a b, (a, b) ∈ arcs c ∧
    ¬(b = a + 1 ∨ a = b + 1 ∨ (a = n ∧ b = 1) ∨ (a = 1 ∧ b = n)) := by
  by_cases h : 10 ≤ n
  · obtain ⟨c, cv, rd⟩ := cready n h
    have bnd : off n = 2 ∨ off n = 4 ∨ off n = 8 := by
      unfold off; split_ifs <;> simp
    refine ⟨c, cv, ?_⟩
    rcases rd n le_rfl (by omega) with e | e
    · exact ⟨n, off n, e, by omega⟩
    · exact ⟨off n, n, e, by omega⟩
  interval_cases n
  · exact ⟨[1,2,3,7,4,5,6,1], by decide +kernel, 3, 7, by decide +kernel, by omega⟩
  · exact ⟨[1,2,6,7,8,3,4,5,1], by decide +kernel, 2, 6, by decide +kernel, by omega⟩
  · exact ⟨[1,2,3,4,9,5,6,7,8,1], by decide +kernel, 4, 9, by decide +kernel, by omega⟩

theorem part2 : ∀ n : ℕ, 6 < n →
    ∃ g : ℕ → ℕ, Set.BijOn g (Set.Icc 1 n) (Set.Icc 1 n) ∧
      OMA.S_oeis_a322069_c2.cycEdges n g ≠ OMA.S_oeis_a322069_c2.cycEdges n id ∧
        ∑ k ∈ Finset.Icc 1 (n - 1), (1 : ℚ) / ((g k : ℚ) * (g (k + 1) : ℚ)) +
          (1 : ℚ) / ((g n : ℚ) * (g 1 : ℚ)) = 1 := by
  intro n hn
  obtain ⟨c, cv, a, b, hab, hns⟩ := circ n hn
  obtain ⟨bij, sum, edge⟩ := extract c n (by omega) cv
  refine ⟨G c, bij, ?_, sum⟩
  intro heq
  have e := edge a b hab
  rw [heq] at e
  exact not_id n a b hns e

theorem part3 :
    Set.BijOn OMA.S_oeis_a322069_c2.g7 (Set.Icc 1 7) (Set.Icc 1 7) ∧
      OMA.S_oeis_a322069_c2.cycEdges 7 OMA.S_oeis_a322069_c2.g7 ≠
        OMA.S_oeis_a322069_c2.cycEdges 7 id ∧
      ∑ k ∈ Finset.Icc 1 (7 - 1), (1 : ℚ) / ((OMA.S_oeis_a322069_c2.g7 k : ℚ) *
          (OMA.S_oeis_a322069_c2.g7 (k + 1) : ℚ)) +
        (1 : ℚ) / ((OMA.S_oeis_a322069_c2.g7 7 : ℚ) * (OMA.S_oeis_a322069_c2.g7 1 : ℚ)) = 1 := by
  refine ⟨?_, by decide, ?_⟩
  · have cv : CV [3,2,1,6,5,4,7,3] 7 := by decide +kernel
    have b := (extract _ 7 (by omega) cv).1
    refine b.congr ?_
    intro k hk
    simp only [Set.mem_Icc] at hk
    obtain ⟨h1, h2⟩ := hk
    interval_cases k <;> rfl
  · simp [OMA.S_oeis_a322069_c2.g7, Finset.sum_Icc_succ_top]
    norm_num

end Q4Circ322069

theorem OMA.solution : type_of% @OMA.S_oeis_a322069_c2.main :=
  ⟨Q4Paths322069.part1, Q4Circ322069.part2, Q4Circ322069.part3⟩

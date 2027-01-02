import OMAStatements.S_mo_214990_c2

open OMA.S_mo_214990_c2

namespace UnitIdentities
variable {K B : Type} [Field K] [Fintype B] [DecidableEq B]
variable {M : Ops B K} {e : B} (h : Strict M e)
include h

lemma midZero (l i r : List B) (z : B) (he : e ∈ i) (hn : i.length ≠ 2) :
    term M l i r z = 0 := by
  apply Finset.sum_eq_zero
  intro b _
  rw [h.2.2 i he hn,zero_mul]

lemma tailZero (l i r : List B) (z : B) (he : e ∈ l)
    (hn : 2 ≤ l.length) : sweep M l i r z = 0 := by
  have q (j t : List B) : term M l j t z = 0 := by
    apply Finset.sum_eq_zero
    intro b _
    rw [h.2.2 _ (List.mem_append_left _ he) (by simp; omega),mul_zero]
  induction r generalizing i with
  | nil => exact q i []
  | cons a r ih => rw [sweep,q,ih,zero_add]

lemma longZero (l i r : List B) (z : B) (he : e ∈ i) (hn : 3 ≤ i.length) :
    sweep M l i r z = 0 := by
  induction r generalizing i with
  | nil => exact midZero h _ _ _ _ he (by omega)
  | cons a r ih =>
    rw [sweep,midZero h _ _ _ _ he (by omega),zero_add]
    exact ih _ (List.mem_append_left _ he) (by simp; omega)

lemma first (l : List B) (a : B) (r : List B) (z : B) :
    sweep M l [e,a] r z = M (l ++ a::r) z := by
  have t (u : List B) : term M l [e,a] u z = M (l ++ a::u) z := by
    simp [term,h.1]
  cases r with
  | nil => exact t []
  | cons x r => rw [sweep,t,longZero h _ _ _ _ (by simp) (by simp),add_zero]

lemma second (l : List B) (a : B) (r : List B) (z : B) :
    sweep M l [a,e] r z = M (l ++ a::r) z := by
  have t (u : List B) : term M l [a,e] u z = M (l ++ a::u) z := by
    simp [term,h.2.1]
  cases r with
  | nil => exact t []
  | cons x r => rw [sweep,t,longZero h _ _ _ _ (by simp) (by simp),add_zero]

lemma lastTerm (l i v : List B) (z : B) :
    term M l i (e::v) z = if l = [] ∧ v = [] then M i z else 0 := by
  split
  · next ht => obtain ⟨rfl,rfl⟩ := ht; simp [term,h.2.1]
  · next ht =>
    apply Finset.sum_eq_zero
    intro b _
    have hne : (l ++ b :: e :: v).length ≠ 2 := by
      simp only [List.length_append,List.length_cons]
      have : l.length ≠ 0 ∨ v.length ≠ 0 := by simpa only [ne_eq,List.length_eq_zero_iff] using not_and_or.mp ht
      omega
    rw [h.2.2 _ (by simp) hne,mul_zero]

lemma before (l i u v : List B) (z : B) (hi : i ≠ []) :
    sweep M l i (u ++ e::v) z =
      (if l = [] ∧ v = [] then M (i ++ u) z else 0) +
      (if i.length + u.length = 1 then M (l ++ i ++ u ++ v) z else 0) := by
  induction u generalizing i with
  | nil =>
    simp only [List.nil_append,List.append_nil,List.length_nil,add_zero,sweep,lastTerm h]
    cases i with
    | nil => contradiction
    | cons a i =>
      cases i with
      | nil => simp only [List.length_cons,List.length_nil,zero_add,↓reduceIte,
                           List.cons_append,List.nil_append,List.append_assoc, second h]
      | cons b i =>
        rw [longZero h _ _ _ _ (by simp) (by simp)]
        simp
  | cons a u ih =>
    have t : term M l i (a::(u++e::v)) z = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      have hne : (l ++ b :: a :: (u ++ e :: v)).length ≠ 2 := by simp; omega
      rw [h.2.2 _ (by simp) hne,mul_zero]
    rw [List.cons_append,sweep,t,zero_add,ih _ (by simp)]
    have hl : 0 < i.length := List.length_pos_of_ne_nil hi
    simp only [List.append_assoc,List.cons_append,List.nil_append,List.length_cons,
      List.length_append,List.length_nil]
    rw [if_neg (show i.length + (0+1) + u.length ≠ 1 by omega),
      if_neg (show i.length + (u.length+1) ≠ 1 by omega)]


lemma past (l r : List B) (z : B) (he : e ∈ l) (hn : 2 ≤ l.length) :
    total M l r z = 0 := by
  induction r generalizing l with
  | nil => rfl
  | cons a r ih =>
    rw [total,tailZero h _ _ _ _ he hn,zero_add]
    exact ih _ (List.mem_append_left _ he) (by simp; omega)

lemma pastFirst (i r : List B) (z : B) :
    sweep M [e] i r z = M (i ++ r) z := by
  induction r generalizing i with
  | nil => simp [sweep,term,h.1]
  | cons a r ih =>
    have t : term M [e] i (a::r) z = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      rw [h.2.2 ([e] ++ b::a::r) (by simp) (by simp),mul_zero]
    rw [sweep,t,zero_add,ih,List.append_assoc]
    rfl

lemma skipLead (l r : List B) (z : B) (hl : l ≠ []) :
    total M l (e::r) z = if r = [] then 0 else M (l ++ r) z := by
  have hn := List.length_pos_of_ne_nil hl
  rw [total,past h _ _ _ (by simp) (by simp; omega), add_zero]
  cases r with
  | nil => exact midZero h _ [e] _ _ (by simp) (by simp)
  | cons x r =>
    rw [sweep,midZero h _ _ _ _ (by simp) (by simp), zero_add]
    exact first h l x r z

variable [CharP K 2]

lemma headUnit (r : List B) (z : B) : total M [] (e::r) z = 0 := by
  rw [total]
  cases r with
  | nil => rw [sweep,midZero h _ _ _ _ (by simp) (by simp),total,zero_add]
  | cons a r =>
    rw [sweep,midZero h _ _ _ _ (by simp) (by simp),zero_add]
    change sweep M [] [e,a] r z + total M [e] (a::r) z = _
    rw [first h,total,pastFirst h,past h _ _ _ (by simp) (by simp),add_zero]
    exact CharTwo.add_self_eq_zero _


lemma interior (l u v : List B) (z : B) (hl : l ≠ []) (hu : u ≠ []) :
    total M l (u ++ e::v) z = if v = [] then M (l ++ u) z else 0 := by
  induction u generalizing l with
  | nil => contradiction
  | cons a u ih =>
    rw [List.cons_append,total,before h _ _ _ _ _ (by simp)]
    cases u with
    | nil =>
      rw [List.nil_append, skipLead h _ _ _ (by simp)]
      cases v <;> simp [hl,CharTwo.add_self_eq_zero]
    | cons b u =>
      rw [ih _ (by simp) (by simp)]
      simp [hl]

lemma marked (u v : List B) (z : B) : total M [] (u ++ e::v) z = 0 := by
  cases u with
  | nil => exact headUnit h v z
  | cons a u =>
    rw [List.cons_append,total,before h _ _ _ _ _ (by simp)]
    cases u with
    | nil =>
      rw [List.nil_append (e::v),skipLead h _ _ _ (by simp)]
      cases v <;> simp [CharTwo.add_self_eq_zero]
    | cons b u =>
      rw [interior h _ _ _ _ (by simp) (by simp)]
      simp [CharTwo.add_self_eq_zero]

lemma reduced : Stasheff M ↔ ∀ w, e ∉ w → ∀ z, total M [] w z = 0 := by
  refine ⟨fun t w _ z => t w z,?_⟩
  intro t w z
  by_cases he : e ∈ w
  · obtain ⟨u,v,rfl⟩ := List.append_of_mem he
    exact marked h u v z
  exact t w he z

omit h
end UnitIdentities

namespace ThreeDimensions
variable {K : Type} [Field K]

def table (K : Type) [Field K] : Ops (Fin 3) K :=
  fun w z => if w = [0,z] ∨ w = [z,0] ∨ (w = [1,1,1] ∧ z = 2) then 1 else 0

lemma graded : Graded (table K) (fun x => x.val) := by
  refine ⟨by simp [table],?_⟩
  intro w z hn
  unfold table at hn
  split at hn
  · next h =>
    rcases h with rfl | rfl | ⟨rfl,rfl⟩ <;> simp
  · contradiction

lemma strict : Strict (table K) 0 := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    by_cases h : x = y
    · simp [table,h]
    · apply if_neg ?_ |>.trans (if_neg h).symm
      rintro (he|he|⟨he,_⟩) <;> simp at he <;> grind
  · intro x y
    by_cases h : x = y
    · simp [table,h]
    · apply if_neg ?_ |>.trans (if_neg h).symm
      rintro (he|he|⟨he,_⟩) <;> simp at he <;> grind
  · intro w hw hl z
    apply if_neg
    rintro (rfl|rfl|⟨rfl,rfl⟩) <;> simp_all

lemma support (w : List (Fin 3)) (z : Fin 3) (hw : 0 ∉ w) (hn : table K w z ≠ 0) :
    2 ∉ w ∧ z = 2 := by
  unfold table at hn
  split at hn
  · next h =>
    rcases h with rfl|rfl|⟨rfl,rfl⟩ <;> simp_all
  · contradiction


lemma insertion (l i r : List (Fin 3)) (z : Fin 3) (hl : 0 ∉ l) (hi : 0 ∉ i)
    (hr : 0 ∉ r) : term (table K) l i r z = 0 := by
  apply Finset.sum_eq_zero
  intro b _
  by_cases h : table K i b = 0
  · exact mul_eq_zero.mpr (Or.inl h)
  have hb := (support i b hi h).2
  subst b
  apply mul_eq_zero.mpr
  right
  by_contra hn
  exact (support _ z (by simp [hl,hr]) hn).1 (by simp)

lemma insertions (l i r : List (Fin 3)) (z : Fin 3) (hl : 0 ∉ l) (hi : 0 ∉ i)
    (hr : 0 ∉ r) : sweep (table K) l i r z = 0 := by
  induction r generalizing i with
  | nil => exact insertion l i [] z hl hi hr
  | cons a r ih =>
    rw [sweep,insertion _ _ _ _ hl hi hr,zero_add]
    simp only [List.mem_cons,not_or] at hr
    exact ih _ (by simp [hi,hr.1]) hr.2

lemma reduced (l r : List (Fin 3)) (z : Fin 3) (hl : 0 ∉ l) (hr : 0 ∉ r) :
    total (table K) l r z = 0 := by
  induction r generalizing l with
  | nil => rfl
  | cons a r ih =>
    simp only [List.mem_cons,not_or] at hr
    rw [total,insertions _ _ _ _ hl (by simp [hr.1]) hr.2,zero_add]
    exact ih _ (by simp [hl,hr.1]) hr.2

end ThreeDimensions

open ThreeDimensions in
theorem OMA.solution : type_of% @OMA.S_mo_214990_c2.main := by
  intro K _ _
  refine ⟨fun B _ _ M e h => UnitIdentities.reduced h,table K,graded,strict,?_,?_,?_⟩
  · exact (UnitIdentities.reduced strict).mpr (fun w hw z => reduced [] w z (by simp) hw)
  · simp [table]
  · simp [table]


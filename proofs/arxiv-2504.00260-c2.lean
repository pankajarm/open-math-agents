import OMAStatements.S_arxiv_2504_00260_c2
import Mathlib

/-!
Proof for the extremal monomial property of products of fundamental q-characters of type A₂. For each reduced word and
each node, one of the three monomials of `chi` is `T_w(Y_{i,a})` and the other two are explicitly below it. The property
passes to products, and a weight functional that is positive on the twisted root monomials gives coefficient 1.
-/

namespace ExtMon

open OMA.S_arxiv_2504_00260_c2 AddMonoidAlgebra

/-- Nonnegative sums of monomials strictly below `t`. -/
noncomputable def Low (q : ℂˣ) (w : List (Fin 2)) (t : Mon) : AddSubmonoid (AddMonoidAlgebra ℤ Mon) :=
  AddSubmonoid.closure {z | ∃ x, Below q w x t ∧ z = single x 1}

def Good (q : ℂˣ) (w : List (Fin 2)) (t : Mon) (P : AddMonoidAlgebra ℤ Mon) : Prop :=
  ∃ r ∈ Low q w t, P = single t 1 + r

lemma below_add_right {q w x t} (h : Below q w x t) (s : Mon) : Below q w (x + s) (t + s) := by
  obtain ⟨S, h0, h⟩ := h
  exact ⟨S, h0, by rw [← h]; abel⟩

lemma below_add {q w x t y s} (h : Below q w x t) (h' : Below q w y s) : Below q w (x + y) (t + s) := by
  obtain ⟨S, h0, h⟩ := h
  obtain ⟨S', h0', h'⟩ := h'
  exact ⟨S ++ S', by simp [h0], by rw [List.map_append, List.sum_append, ← h, ← h']; abel⟩

lemma low_mul_single {q w t r} (h : r ∈ Low q w t) (s : Mon) : r * single s 1 ∈ Low q w (t + s) := by
  refine AddSubmonoid.closure_induction (motive := fun r _ => r * single s 1 ∈ Low q w (t + s)) ?_ ?_ ?_ h
  · rintro _ ⟨x, hx, rfl⟩
    rw [single_mul_single, mul_one]
    exact AddSubmonoid.subset_closure ⟨_, below_add_right hx s, rfl⟩
  · simp
  · intro a b _ _ ha hb
    rw [add_mul]; exact add_mem ha hb

lemma low_mul_low {q w t r s r'} (h : r ∈ Low q w t) (h' : r' ∈ Low q w s) : r * r' ∈ Low q w (t + s) := by
  refine AddSubmonoid.closure_induction (motive := fun r' _ => r * r' ∈ Low q w (t + s)) ?_ ?_ ?_ h'
  · rintro _ ⟨y, hy, rfl⟩
    refine AddSubmonoid.closure_induction (motive := fun r _ => r * single y 1 ∈ Low q w (t + s)) ?_ ?_ ?_ h
    · rintro _ ⟨x, hx, rfl⟩
      rw [single_mul_single, mul_one]
      exact AddSubmonoid.subset_closure ⟨_, below_add hx hy, rfl⟩
    · simp
    · intro a b _ _ ha hb
      rw [add_mul]; exact add_mem ha hb
  · simp
  · intro a b _ _ ha hb
    rw [mul_add]; exact add_mem ha hb

lemma good_mul {q w t s P P'} (h : Good q w t P) (h' : Good q w s P') : Good q w (t + s) (P * P') := by
  obtain ⟨r, hr, rfl⟩ := h
  obtain ⟨r', hr', rfl⟩ := h'
  refine ⟨r * single s 1 + r' * single t 1 + r * r', add_mem (add_mem (low_mul_single hr s) ?_) (low_mul_low hr hr'), ?_⟩
  · rw [add_comm t s]; exact low_mul_single hr' t
  · have : (single (t + s) 1 : AddMonoidAlgebra ℤ Mon) = single t 1 * single s 1 := by
      rw [single_mul_single, mul_one]
    rw [this]; ring

/-- `Y_{i, a q^k}`. -/
noncomputable def y (q : ℂˣ) (a : ℂˣ) (i : Fin 2) (k : ℤ) : Mon := Y i (a * q ^ k)

lemma A_y (q a : ℂˣ) (i : Fin 2) (k : ℤ) :
    A q i (a * q ^ k) = y q a i (k - 1) + y q a i (k + 1) - y q a (1 - i) k := by
  simp only [A, y, zpow_sub_one, zpow_add_one, mul_assoc]

lemma T_Y (q : ℂˣ) (i j : Fin 2) (b : ℂˣ) :
    T q i (Y j b) = if j = i then Y j b - A q i (b * q) else Y j b := by
  by_cases h : j = i <;> simp [T, Y, h]

lemma T_same (q a : ℂˣ) (i : Fin 2) (k : ℤ) :
    T q i (y q a i k) = y q a (1 - i) (k + 1) - y q a i (k + 2) := by
  have h : a * q ^ k * q = a * q ^ (k + 1) := by rw [zpow_add_one, mul_assoc]
  rw [y, T_Y, if_pos rfl, h, A_y]
  have h1 : k + 1 - 1 = k := by ring
  have h2 : k + 1 + 1 = k + 2 := by ring
  rw [h1, h2]; simp only [y]; abel

lemma T00 (q a : ℂˣ) (k : ℤ) : T q 0 (y q a 0 k) = y q a 1 (k + 1) - y q a 0 (k + 2) := T_same q a 0 k
lemma T11 (q a : ℂˣ) (k : ℤ) : T q 1 (y q a 1 k) = y q a 0 (k + 1) - y q a 1 (k + 2) := T_same q a 1 k
lemma T01 (q a : ℂˣ) (k : ℤ) : T q 0 (y q a 1 k) = y q a 1 k := by rw [y, T_Y, if_neg (by decide)]
lemma T10 (q a : ℂˣ) (k : ℤ) : T q 1 (y q a 0 k) = y q a 0 k := by rw [y, T_Y, if_neg (by decide)]
lemma A0 (q a : ℂˣ) (k : ℤ) : A q 0 (a * q ^ k) = y q a 0 (k - 1) + y q a 0 (k + 1) - y q a 1 k := A_y q a 0 k
lemma A1 (q a : ℂˣ) (k : ℤ) : A q 1 (a * q ^ k) = y q a 1 (k - 1) + y q a 1 (k + 1) - y q a 0 k := A_y q a 1 k

lemma Y_y (q a : ℂˣ) (i : Fin 2) : Y i a = y q a i 0 := by simp [y]

lemma s0 : (1 : Fin 2) - 0 = 1 := by decide
lemma s1 : (1 : Fin 2) - 1 = 0 := by decide

lemma braid (q : ℂˣ) : Tw q [0, 1, 0] = Tw q [1, 0, 1] := by
  refine Finsupp.addHom_ext' fun p => ?_
  obtain ⟨i, a⟩ := p
  ext1
  change Tw q [0, 1, 0] (Y i a) = Tw q [1, 0, 1] (Y i a)
  rw [Y_y q]
  fin_cases i
  · change Tw q [0, 1, 0] (y q a 0 0) = Tw q [1, 0, 1] (y q a 0 0)
    simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
    try norm_num
    try abel
  · change Tw q [0, 1, 0] (y q a 1 0) = Tw q [1, 0, 1] (y q a 1 0)
    simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
    try norm_num
    try abel

lemma chi_y (q a : ℂˣ) (i : Fin 2) : chi q i a = single (y q a i 0) 1 +
    single (y q a (1 - i) 1 - y q a i 2) 1 + single (-y q a (1 - i) 3) 1 := by
  simp only [chi, y, zpow_zero, mul_one, zpow_one]; norm_cast

lemma good_aux {q w t x x'} (h : Below q w x t) (h' : Below q w x' t) :
    Good q w t (single t 1 + (single x 1 + single x' 1)) :=
  ⟨_, add_mem (AddSubmonoid.subset_closure ⟨_, h, rfl⟩) (AddSubmonoid.subset_closure ⟨_, h', rfl⟩), rfl⟩

lemma good0 (q : ℂˣ) (w) (i : Fin 2) (a : ℂˣ) (h : Tw q w (y q a i 0) = y q a i 0)
    (h1 : Below q w (y q a (1 - i) 1 - y q a i 2) (Tw q w (y q a i 0)))
    (h2 : Below q w (-y q a (1 - i) 3) (Tw q w (y q a i 0))) : Good q w (Tw q w (Y i a)) (chi q i a) := by
  rw [chi_y, Y_y q]
  convert good_aux h1 h2 using 1
  rw [h]; abel

lemma good1 (q : ℂˣ) (w) (i : Fin 2) (a : ℂˣ) (h : Tw q w (y q a i 0) = y q a (1 - i) 1 - y q a i 2)
    (h1 : Below q w (y q a i 0) (Tw q w (y q a i 0)))
    (h2 : Below q w (-y q a (1 - i) 3) (Tw q w (y q a i 0))) : Good q w (Tw q w (Y i a)) (chi q i a) := by
  rw [chi_y, Y_y q]
  convert good_aux h1 h2 using 1
  rw [h]; abel

lemma good2 (q : ℂˣ) (w) (i : Fin 2) (a : ℂˣ) (h : Tw q w (y q a i 0) = -y q a (1 - i) 3)
    (h1 : Below q w (y q a i 0) (Tw q w (y q a i 0)))
    (h2 : Below q w (y q a (1 - i) 1 - y q a i 2) (Tw q w (y q a i 0))) :
    Good q w (Tw q w (Y i a)) (chi q i a) := by
  rw [chi_y, Y_y q]
  convert good_aux h1 h2 using 1
  rw [h]; abel

lemma good_chi (q : ℂˣ) (w) (hw : w ∈ reducedWords) (i : Fin 2) (a : ℂˣ) :
    Good q w (Tw q w (Y i a)) (chi q i a) := by
  simp only [reducedWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl)
  · exact good0 q _ 0 a (by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel) ⟨[(0, a * q ^ (1 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩ ⟨[(0, a * q ^ (1 : ℤ)), (1, a * q ^ (2 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩
  · exact good0 q _ 1 a (by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel) ⟨[(1, a * q ^ (1 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩ ⟨[(0, a * q ^ (2 : ℤ)), (1, a * q ^ (1 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩
  · exact good1 q _ 0 a (by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel) ⟨[(0, a * q ^ (-1 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩ ⟨[(0, a * q ^ (1 : ℤ)), (1, a * q ^ (2 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩
  · exact good0 q _ 1 a (by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel) ⟨[(0, a * q ^ (0 : ℤ)), (1, a * q ^ (1 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩ ⟨[(1, a * q ^ (1 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩
  · exact good0 q _ 0 a (by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel) ⟨[(0, a * q ^ (1 : ℤ)), (1, a * q ^ (0 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩ ⟨[(0, a * q ^ (1 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩
  · exact good1 q _ 1 a (by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel) ⟨[(1, a * q ^ (-1 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩ ⟨[(0, a * q ^ (2 : ℤ)), (1, a * q ^ (1 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩
  · exact good1 q _ 0 a (by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel) ⟨[(0, a * q ^ (-1 : ℤ)), (1, a * q ^ (-2 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩ ⟨[(0, a * q ^ (1 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩
  · exact good2 q _ 1 a (by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel) ⟨[(1, a * q ^ (-1 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩ ⟨[(0, a * q ^ (0 : ℤ)), (1, a * q ^ (-1 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩
  · exact good2 q _ 0 a (by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel) ⟨[(0, a * q ^ (-1 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩ ⟨[(0, a * q ^ (-1 : ℤ)), (1, a * q ^ (0 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩
  · exact good1 q _ 1 a (by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel) ⟨[(0, a * q ^ (-2 : ℤ)), (1, a * q ^ (-1 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩ ⟨[(1, a * q ^ (1 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩
  · exact good2 q _ 0 a (by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel) ⟨[(0, a * q ^ (-1 : ℤ)), (1, a * q ^ (-2 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩ ⟨[(0, a * q ^ (-1 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩
  · exact good2 q _ 1 a (by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel) ⟨[(0, a * q ^ (-2 : ℤ)), (1, a * q ^ (-1 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩ ⟨[(1, a * q ^ (-1 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩
  · exact good2 q _ 0 a (by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel) ⟨[(0, a * q ^ (-1 : ℤ)), (1, a * q ^ (-2 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩ ⟨[(0, a * q ^ (-1 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩
  · exact good2 q _ 1 a (by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel) ⟨[(0, a * q ^ (-2 : ℤ)), (1, a * q ^ (-1 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩ ⟨[(1, a * q ^ (-1 : ℤ))], by simp, by
      simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, A0, A1, map_add, map_sub, map_neg, T00, T01, T10, T11, s0, s1]
      try norm_num
      try abel⟩

lemma good_standard (q : ℂˣ) (w) (hw : w ∈ reducedWords) (L : List (Fin 2 × ℂˣ)) :
    Good q w (Tw q w (top L)) (standard q L) := by
  induction L with
  | nil => exact ⟨0, zero_mem _, by simp [standard, top, one_def]⟩
  | cons p L ih =>
    have := good_mul (good_chi q w hw p.1 p.2) ih
    simpa [standard, top] using this

/-- The functional sending `Y_{0,a}` to `u` and `Y_{1,a}` to `v`. -/
noncomputable def ht (u v : ℤ) : Mon →+ ℤ :=
  Finsupp.liftAddHom fun p => zmultiplesHom ℤ (if p.1 = 0 then u else v)

lemma ht_y0 (q a : ℂˣ) (u v k : ℤ) : ht u v (y q a 0 k) = u := by simp [ht, y, Y]
lemma ht_y1 (q a : ℂˣ) (u v k : ℤ) : ht u v (y q a 1 k) = v := by simp [ht, y, Y]

lemma exists_ht (q : ℂˣ) (w) (hw : w ∈ reducedWords) : ∃ h : Mon →+ ℤ, ∀ i a, h (Tw q w (A q i a)) = 1 := by
  have key : ∀ u v : ℤ, (∀ a, ht u v (Tw q w (A q 0 (a * q ^ (0 : ℤ)))) = 1 ∧
      ht u v (Tw q w (A q 1 (a * q ^ (0 : ℤ)))) = 1) → ∃ h : Mon →+ ℤ, ∀ i a, h (Tw q w (A q i a)) = 1 := by
    intro u v H
    refine ⟨ht u v, fun i a => ?_⟩
    have := H a
    rw [zpow_zero, mul_one] at this
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    exacts [this.1, this.2]
  simp only [reducedWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => apply key 1 1
  on_goal 2 => apply key 0 1
  on_goal 3 => apply key 1 0
  on_goal 4 => apply key (-1) 0
  on_goal 5 => apply key 0 (-1)
  on_goal 6 => apply key (-1) (-1)
  on_goal 7 => apply key (-1) (-1)
  all_goals
    intro a
    constructor <;>
    simp only [Tw, List.foldr, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, A0, A1, map_add, map_sub, map_neg,
      T00, T01, T10, T11, ht_y0, ht_y1] <;> norm_num

lemma not_below_self (q : ℂˣ) (w) (hw : w ∈ reducedWords) (t : Mon) : ¬ Below q w t t := by
  rintro ⟨S, h0, h⟩
  obtain ⟨f, hf⟩ := exists_ht q w hw
  have h2 : f (S.map fun p => Tw q w (A q p.1 p.2)).sum = S.length := by
    clear h h0
    induction S with
    | nil => simp
    | cons p S ih => simp [hf, ih, add_comm]
  rw [← h, sub_self, map_zero] at h2
  exact h0 (List.length_eq_zero_iff.1 (by exact_mod_cast h2.symm))

lemma low_coeff {q w t r} (hr : r ∈ Low q w t) (x : Mon) (hx : r.coeff x ≠ 0) : Below q w x t := by
  revert hx
  refine AddSubmonoid.closure_induction (motive := fun r _ => r.coeff x ≠ 0 → Below q w x t) ?_ ?_ ?_ hr
  · rintro _ ⟨z, hz, rfl⟩ h
    rw [coeff_single, Finsupp.single_apply] at h
    split_ifs at h with h'
    · exact h' ▸ hz
    · exact absurd rfl h
  · simp
  · intro a b _ _ ha hb h
    rw [coeff_add, Finsupp.add_apply] at h
    by_cases h' : a.coeff x = 0
    · exact hb (by simpa [h'] using h)
    · exact ha h'

lemma low_multiset {q w t r} (hr : r ∈ Low q w t) :
    ∃ R : Multiset Mon, r = (R.map fun x => single x 1).sum ∧ ∀ x ∈ R, Below q w x t := by
  refine AddSubmonoid.closure_induction (motive := fun r _ => ∃ R : Multiset Mon,
    r = (R.map fun x => single x 1).sum ∧ ∀ x ∈ R, Below q w x t) ?_ ?_ ?_ hr
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨{z}, by simp, by simpa using hz⟩
  · exact ⟨0, by simp, by simp⟩
  · rintro a b _ _ ⟨R, rfl, hR⟩ ⟨R', rfl, hR'⟩
    refine ⟨R + R', by simp, fun x hx => ?_⟩
    rcases Multiset.mem_add.1 hx with h | h
    exacts [hR x h, hR' x h]

lemma adjoin_list (q : ℂˣ) (w) (S : List (Fin 2 × ℂˣ)) :
    (single (-(S.map fun p => Tw q w (A q p.1 p.2)).sum) 1 : AddMonoidAlgebra ℤ Mon) ∈
      Algebra.adjoin ℤ {z : AddMonoidAlgebra ℤ Mon | ∃ j b, z = single (-Tw q w (A q j b)) 1} := by
  induction S with
  | nil =>
    have : (single (0 : Mon) 1 : AddMonoidAlgebra ℤ Mon) = 1 := one_def.symm
    simp only [List.map_nil, List.sum_nil, neg_zero, this]
    exact one_mem _
  | cons p S ih =>
    have := mul_mem (Algebra.subset_adjoin (R := ℤ)
      (s := {z : AddMonoidAlgebra ℤ Mon | ∃ j b, z = single (-Tw q w (A q j b)) 1}) ⟨p.1, p.2, rfl⟩) ih
    rw [single_mul_single, mul_one] at this
    rwa [List.map_cons, List.sum_cons, neg_add]

end ExtMon

open OMA.S_arxiv_2504_00260_c2 AddMonoidAlgebra ExtMon in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00260_c2.main := by
  intro q
  refine ⟨braid q, fun w hw L => ?_⟩
  obtain ⟨r, hr, hP⟩ := good_standard q w hw L
  have hself := not_below_self q w hw (Tw q w (top L))
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨R, rfl, hR⟩ := low_multiset hr
    exact ⟨R, hP, hR⟩
  · have h0 : r.coeff (Tw q w (top L)) = 0 := by
      by_contra h
      exact hself (low_coeff hr _ h)
    rw [hP, coeff_add, Finsupp.add_apply, h0, coeff_single, Finsupp.single_eq_same, add_zero]
  · intro P hsub
    refine ⟨∑ x ∈ P.coeff.support, P.coeff x • single (x - Tw q w (top L)) 1, ?_, ?_⟩
    · refine sum_mem fun x hx => Subalgebra.smul_mem _ ?_ _
      have h1 := hsub x (Finsupp.mem_support_iff.1 hx)
      rw [hP, coeff_add, Finsupp.add_apply, coeff_single, Finsupp.single_apply] at h1
      by_cases h2 : Tw q w (top L) = x
      · rw [← h2, sub_self]
        have : (single (0 : Mon) 1 : AddMonoidAlgebra ℤ Mon) = 1 := one_def.symm
        rw [this]; exact one_mem _
      · rw [if_neg h2, zero_add] at h1
        obtain ⟨S, -, hS⟩ := low_coeff hr x h1
        rw [← neg_sub, hS]
        exact adjoin_list q w S
    · rw [Finset.mul_sum]
      conv_lhs => rw [← sum_coeff_single P]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_smul_comm, single_mul_single, smul_single]
      simp

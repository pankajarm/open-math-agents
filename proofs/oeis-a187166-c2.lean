import OMAStatements.S_oeis_a187166_c2
import Mathlib

open OMA.S_oeis_a187166_c2

namespace OMA.P_oeis_a187166_c2

theorem T (L : List Profile) (m : ℕ) (hm : 4 ≤ m)
    (h : L.all fun w => w.2.1 ≤ 4 ∧ w.2.2.1 ≤ 4 ∧ w.2.2.2 ≤ 4) :
    (L.map (placed (m + 4))).sum = 4 * (L.map (placed (m + 3))).sum -
      6 * (L.map (placed (m + 2))).sum + 4 * (L.map (placed (m + 1))).sum -
      (L.map (placed m)).sum := by
  induction L with
  | nil => simp
  | cons w L ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.map_cons, List.sum_cons, ih h.2, placed, Nat.sub_add_comm (h.1.1.trans hm),
      Nat.sub_add_comm (h.1.2.1.trans hm), Nat.sub_add_comm (h.1.2.2.trans hm)]
    push_cast
    ring

theorem R (k : ℕ) : sequence (k + 8) = 4 * sequence (k + 7) - 6 * sequence (k + 6) +
    4 * sequence (k + 5) - sequence (k + 4) :=
  T shapes (k + 4) (by omega) (by decide +kernel)

theorem parent : (∀ n : ℕ, lag 0 n - 4*lag 1 n + 6*lag 2 n - 4*lag 3 n + lag 4 n = numerator n) ∧
    (∀ k : ℕ, sequence (k+8) = 4*sequence (k+7) - 6*sequence (k+6) + 4*sequence (k+5) - sequence (k+4)) := by
  refine ⟨fun n => ?_, R⟩
  rcases lt_or_ge n 8 with h | h
  · interval_cases n <;> decide +kernel
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    have := R k
    simp [lag, numerator]
    linarith

def dir : Fin 6 → Point := ![(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
abbrev Steps := Fin 6 × Fin 6 × Fin 6 × Fin 6
def stp (d : Steps) : Fin 4 → Fin 6 := ![d.1, d.2.1, d.2.2.1, d.2.2.2]
def path (d : Steps) : Fin 5 → Point :=
  ![0, dir d.1, dir d.1 + dir d.2.1, dir d.1 + dir d.2.1 + dir d.2.2.1,
    dir d.1 + dir d.2.1 + dir d.2.2.1 + dir d.2.2.2]
def hi (c : Fin 5 → ℤ) : ℤ := max (c 0) (max (c 1) (max (c 2) (max (c 3) (c 4))))
def lo (c : Fin 5 → ℤ) : ℤ := min (c 0) (min (c 1) (min (c 2) (min (c 3) (c 4))))
def ext (c : Fin 5 → ℤ) : ℕ := (hi c - lo c).toNat
def sp (d : Steps) : Span :=
  (ext fun k => (path d k).1, ext fun k => (path d k).2.1, ext fun k => (path d k).2.2)
def D : Finset Steps := Finset.univ.filter fun d => Function.Injective (path d)
def mySum (n : ℕ) : ℤ := ∑ d ∈ D, placed n (1, sp d)

theorem spb : ∀ d : Steps, (sp d).1 ≤ 4 ∧ (sp d).2.1 ≤ 4 ∧ (sp d).2.2 ≤ 4 := by decide +kernel

theorem base : ∀ n < 8, mySum n = sequence n := by decide +kernel

theorem mem_side {n : ℕ} {x : ℤ} : x ∈ side n ↔ 0 ≤ x ∧ x < n := by
  simp only [side, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro h; exact ⟨x.toNat, by omega, by omega⟩

theorem adj_iff (p q : Point) : adj p q ↔ ∃ j, q = p + dir j := by
  obtain ⟨a, b, c⟩ := p
  obtain ⟨x, y, z⟩ := q
  simp only [adj]
  constructor
  · intro h
    have key : (x = a + 1 ∧ y = b ∧ z = c) ∨ (x = a + -1 ∧ y = b ∧ z = c) ∨
        (x = a ∧ y = b + 1 ∧ z = c) ∨ (x = a ∧ y = b + -1 ∧ z = c) ∨
        (x = a ∧ y = b ∧ z = c + 1) ∨ (x = a ∧ y = b ∧ z = c + -1) := by
      rcases abs_cases (a - x) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (b - y) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rcases abs_cases (c - z) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
      · rw [h1, h2, h3] at h; omega
    rcases key with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨0, by simp [dir]⟩
    · exact ⟨1, by simp [dir]⟩
    · exact ⟨2, by simp [dir]⟩
    · exact ⟨3, by simp [dir]⟩
    · exact ⟨4, by simp [dir]⟩
    · exact ⟨5, by simp [dir]⟩
  · rintro ⟨j, hj⟩
    fin_cases j <;> simp [dir, Prod.ext_iff] at hj <;> obtain ⟨rfl, rfl, rfl⟩ := hj <;> norm_num

theorem dir_inj : Function.Injective dir := by decide

theorem path_succ (d : Steps) (i : Fin 4) :
    path d i.succ = path d i.castSucc + dir (stp d i) := by
  fin_cases i <;> simp [path, stp]

theorem path_zero (d : Steps) : path d 0 = 0 := rfl

theorem path_inj : Function.Injective path := by
  intro d d' h
  have e : ∀ i, stp d i = stp d' i := by
    intro i
    apply dir_inj
    have h1 := path_succ d i
    have h2 := path_succ d' i
    rw [h] at h1
    exact add_left_cancel (h1.symm.trans h2)
  obtain ⟨a, b, c, f⟩ := d
  obtain ⟨a', b', c', f'⟩ := d'
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  simp [stp] at e0 e1 e2 e3
  simp [e0, e1, e2, e3]

def shape (f : Fin 5 → Point) : Fin 5 → Point := fun k => f k - f 0

theorem shape_mem {n : ℕ} {f : Fin 5 → Point} (hf : f ∈ walks n) : shape f ∈ D.image path := by
  simp only [walks, Finset.mem_filter] at hf
  have hj := fun i => (adj_iff _ _).1 (hf.2.2 i)
  choose j hj using hj
  refine Finset.mem_image.2 ⟨(j 0, j 1, j 2, j 3), ?_⟩
  have hp : ∀ k, path (j 0, j 1, j 2, j 3) k = shape f k := by
    refine Fin.induction ?_ ?_
    · simp [path_zero, shape]
    · intro i ih
      rw [path_succ, ih]
      have : stp (j 0, j 1, j 2, j 3) i = j i := by fin_cases i <;> rfl
      rw [this]
      simp only [shape, hj i]
      abel
  have hpe : path (j 0, j 1, j 2, j 3) = shape f := funext hp
  refine ⟨?_, hpe⟩
  simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, hpe]
  intro a b hab
  exact hf.2.1 (sub_left_inj.mp hab)

def P (n : ℕ) (s : Fin 5 → Point) : Finset Point :=
  (cube n).filter fun p => ∀ k, p + s k ∈ cube n

theorem fiber_card (n : ℕ) (d : Steps) (hd : d ∈ D) :
    ((walks n).filter fun f => shape f = path d).card = (P n (path d)).card := by
  simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hd
  refine Finset.card_bij' (fun f _ => f 0) (fun p _ => fun k => p + path d k) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [walks, Finset.mem_filter, Fintype.mem_piFinset] at hf
    simp only [P, Finset.mem_filter]
    refine ⟨hf.1.1 0, fun k => ?_⟩
    rw [← hf.2, shape]
    simpa using hf.1.1 k
  · intro p hp
    simp only [P, Finset.mem_filter] at hp
    simp only [walks, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨⟨hp.2, fun a b hab => hd (add_left_cancel hab), fun i => ?_⟩, ?_⟩
    · rw [adj_iff, path_succ]
      exact ⟨stp d i, by abel⟩
    · funext k
      simp [shape, path_zero]
  · intro f hf
    simp only [Finset.mem_filter] at hf
    funext k
    rw [← hf.2, shape]
    abel
  · intro p hp
    simp [path_zero]

theorem forall5 (Q : Fin 5 → Prop) : (∀ k, Q k) ↔ Q 0 ∧ Q 1 ∧ Q 2 ∧ Q 3 ∧ Q 4 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ k
    fin_cases k
    exacts [h0, h1, h2, h3, h4]

theorem side_count (n : ℕ) (c : Fin 5 → ℤ) (h0 : c 0 = 0) :
    ((side n).filter fun x => ∀ k, x + c k ∈ side n).card = n - ext c := by
  have : ((side n).filter fun x => ∀ k, x + c k ∈ side n) = Finset.Ico (-lo c) (n - hi c) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, mem_side, forall5, hi, lo]
    omega
  rw [this, Int.card_Ico, ext]
  have a1 : lo c ≤ 0 := h0 ▸ min_le_left _ _
  have a2 : 0 ≤ hi c := h0 ▸ le_max_left _ _
  omega

theorem P_card (n : ℕ) (d : Steps) :
    ((P n (path d)).card : ℤ) = placed n (1, sp d) := by
  have hP : P n (path d) =
      ((side n).filter fun x => ∀ k, x + (path d k).1 ∈ side n) ×ˢ
      ((side n).filter fun x => ∀ k, x + (path d k).2.1 ∈ side n) ×ˢ
      ((side n).filter fun x => ∀ k, x + (path d k).2.2 ∈ side n) := by
    ext ⟨x, y, z⟩
    simp only [P, cube, Finset.mem_filter, Finset.mem_product, Prod.fst_add, Prod.snd_add]
    constructor
    · rintro ⟨⟨hx, hy, hz⟩, h⟩
      exact ⟨⟨hx, fun k => (h k).1⟩, ⟨hy, fun k => (h k).2.1⟩, ⟨hz, fun k => (h k).2.2⟩⟩
    · rintro ⟨⟨hx, h1⟩, ⟨hy, h2⟩, ⟨hz, h3⟩⟩
      exact ⟨⟨hx, hy, hz⟩, fun k => ⟨h1 k, h2 k, h3 k⟩⟩
  rw [hP, Finset.card_product, Finset.card_product, side_count _ _ rfl, side_count _ _ rfl,
    side_count _ _ rfl]
  simp [placed, sp, mul_assoc]

theorem count_eq (n : ℕ) : walkCount n = mySum n := by
  rw [walkCount, Finset.card_eq_sum_card_fiberwise (fun f hf => shape_mem hf),
    Finset.sum_image (fun d _ d' _ h => path_inj h)]
  push_cast
  exact Finset.sum_congr rfl fun d hd => by rw [fiber_card n d hd, P_card]

theorem mySum_rec (m : ℕ) (hm : 4 ≤ m) : mySum (m + 4) = 4 * mySum (m + 3) -
    6 * mySum (m + 2) + 4 * mySum (m + 1) - mySum m := by
  have key : ∀ d ∈ D, placed (m + 4) (1, sp d) = 4 * placed (m + 3) (1, sp d) -
      6 * placed (m + 2) (1, sp d) + 4 * placed (m + 1) (1, sp d) - placed m (1, sp d) := by
    intro d _
    obtain ⟨h1, h2, h3⟩ := spb d
    simp only [placed, Nat.sub_add_comm (h1.trans hm), Nat.sub_add_comm (h2.trans hm),
      Nat.sub_add_comm (h3.trans hm)]
    push_cast
    ring
  rw [mySum, Finset.sum_congr rfl key]
  simp only [mySum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem mySum_eq : ∀ n, mySum n = sequence n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n 8 with h | h
    · exact base n h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
      rw [show k + 8 = (k + 4) + 4 by ring, mySum_rec (k + 4) (by omega), R k]
      rw [ih (k + 4 + 3) (by omega), ih (k + 4 + 2) (by omega), ih (k + 4 + 1) (by omega),
        ih (k + 4) (by omega)]

theorem walk_eq : ∀ n, walkCount n = sequence n := fun n => (count_eq n).trans (mySum_eq n)

theorem lag_eq (d n : ℕ) : walkLag d n = lag d n := by
  simp only [walkLag, lag, walk_eq]

end OMA.P_oeis_a187166_c2

open OMA.P_oeis_a187166_c2
theorem OMA.solution : type_of% @OMA.S_oeis_a187166_c2.main := by
  refine ⟨parent, walk_eq, ?_, ?_⟩
  · intro n
    simp only [lag_eq]
    exact parent.1 n
  · intro k
    simp only [walk_eq]
    exact parent.2 k

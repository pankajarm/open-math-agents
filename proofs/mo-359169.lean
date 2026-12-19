import OMAStatements.S_mo_359169
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_359169

namespace OMA.X359169

theorem cons_congr {G : Groupoid} {n : Nat} {x y : G.Obj} {f f' : G.Mor} (e : f = f')
    (hs : G.src f = x) (ht : G.tgt f = y) (hs' : G.src f' = x) (ht' : G.tgt f' = y)
    (rest : Chain G n x) : Chain.cons f hs ht rest = Chain.cons f' hs' ht' rest := by
  subst e; rfl

theorem FF (G : Groupoid) : ∀ (a n b : Nat) (hab : a ≤ b) (hb : b < n + 1) {y : G.Obj}
    (c : Chain G (n + 2) y),
    faceKeepTgt G n ⟨a, by omega⟩ (faceKeepTgt G (n + 1) ⟨b + 1, by omega⟩ c) =
      faceKeepTgt G n ⟨b, hb⟩ (faceKeepTgt G (n + 1) ⟨a, by omega⟩ c)
  | 0, 0, 0, _, _, _, c => by
    cases c with
    | cons f hs ht rest =>
      cases rest with
      | cons g hs2 ht2 rest2 =>
        cases rest2
        rfl
  | 0, m + 1, 0, _, _, _, c => by
    cases c with
    | cons f hs ht rest =>
      cases rest with
      | cons g hs2 ht2 rest2 =>
        cases rest2 with
        | cons k hs3 ht3 rest3 =>
          apply cons_congr
          exact (G.comp_assoc _ _ _ _ _).symm
  | 0, 0, b + 1, _, hb, _, c => by omega
  | 0, m + 1, b + 1, _, _, _, c => by
    cases c with
    | cons f hs ht rest =>
      cases rest with
      | cons g hs2 ht2 rest2 => rfl
  | a + 1, 0, b, _, hb, _, c => by omega
  | a + 1, m + 1, 0, hab, _, _, c => by omega
  | a + 1, m + 1, b + 1, hab, hb, _, c => by
    cases c with
    | cons f hs ht rest =>
      show Chain.cons f hs ht _ = Chain.cons f hs ht _
      rw [FF G a m b (by omega) (by omega) rest]

theorem face_face (G : Groupoid) (n : Nat) (i : Fin (n + 3)) (j : Fin (n + 2))
    (h : (i : Nat) ≤ j) (σ : Nerve G (n + 2)) :
    face G n (i.castLT (by omega)) (face G (n + 1) j.succ σ) = face G n j (face G (n + 1) i σ) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  obtain ⟨y, c⟩ := σ
  simp only at h
  cases i with
  | zero =>
    cases j with
    | zero =>
      cases c with
      | cons f hs ht rest =>
        cases rest with
        | cons g hs2 ht2 rest2 => rfl
    | succ j =>
      cases c with
      | cons f hs ht rest => rfl
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      exact congrArg (Sigma.mk y) (FF G i n j (by omega) (by omega) c)

theorem dd_abstract {A : Nat → Type} (d : ∀ m, Fin (m + 2) → A (m + 1) → A m)
    (hd : ∀ n (i : Fin (n + 3)) (j : Fin (n + 2)) (h : (i : Nat) ≤ j) (σ : A (n + 2)),
      d n (i.castLT (by omega)) (d (n + 1) j.succ σ) = d n j (d (n + 1) i σ))
    (n : Nat) (c : A n → Int) (σ : A (n + 2)) :
    ∑ i : Fin (n + 3), (-1 : Int) ^ (i : Nat) *
      ∑ j : Fin (n + 2), (-1 : Int) ^ (j : Nat) * c (d n j (d (n + 1) i σ)) = 0 := by
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (fun (i : Fin (n + 3)) (j : Fin (n + 2)) =>
    (-1 : Int) ^ (i : Nat) * ((-1 : Int) ^ (j : Nat) * c (d n j (d (n + 1) i σ))))]
  set T : Fin (n + 3) × Fin (n + 2) → Int := fun p =>
    (-1 : Int) ^ (p.1 : Nat) * ((-1 : Int) ^ (p.2 : Nat) * c (d n p.2 (d (n + 1) p.1 σ))) with hT
  let S : Finset (Fin (n + 3) × Fin (n + 2)) := Finset.univ.filter (fun p => (p.1 : Nat) ≤ p.2)
  rw [← Finset.sum_add_sum_compl S T, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  have hS : ∀ p, p ∈ S ↔ (p.1 : Nat) ≤ p.2 := by
    intro p; simp [S]
  have hSc : ∀ p, p ∈ Sᶜ ↔ ¬ (p.1 : Nat) ≤ p.2 := by
    intro p; simp [S]
  refine Finset.sum_bij' (fun p hp => (p.2.succ, p.1.castLT (by
      have := (hS p).1 hp; have := p.2.2; omega)))
    (fun q hq => (q.2.castSucc, q.1.pred (by
      have := (hSc q).1 hq; intro h0; rw [h0] at this; simp at this))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have := (hS p).1 hp
    rw [hSc]
    simp only [Fin.val_succ, Fin.val_castLT]
    omega
  · intro q hq
    have := (hSc q).1 hq
    rw [hS]
    simp only [Fin.val_castSucc, Fin.val_pred]
    omega
  · intro p hp
    simp
  · intro q hq
    simp
  · intro p hp
    have := (hS p).1 hp
    simp only [hT]
    rw [hd n p.1 p.2 this σ]
    simp only [Fin.val_succ, Fin.val_castLT, pow_succ]
    ring

theorem sumFinInt_eq : ∀ (m : Nat) (f : Fin m → Int), sumFinInt f = ∑ i, f i
  | 0, f => by simp [sumFinInt]
  | m + 1, f => by
    show sumFinInt (fun i => f i.castSucc) + f (Fin.last m) = _
    rw [sumFinInt_eq m, Fin.sum_univ_castSucc]

theorem sumFinRat_eq : ∀ (m : Nat) (f : Fin m → Rat), sumFinRat f = ∑ i, f i
  | 0, f => by simp [sumFinRat]
  | m + 1, f => by
    show sumFinRat (fun i => f i.castSucc) + f (Fin.last m) = _
    rw [sumFinRat_eq m, Fin.sum_univ_castSucc]

theorem altSign_eq (k : Nat) : altSign k = (-1 : Int) ^ k := by
  unfold altSign
  split_ifs with h
  · rw [Even.neg_one_pow (Nat.even_iff.mpr h)]
  · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]

theorem altSignRat_eq (k : Nat) : altSignRat k = (-1 : Rat) ^ k := by
  unfold altSignRat
  split_ifs with h
  · rw [Even.neg_one_pow (Nat.even_iff.mpr h)]
  · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]

theorem nerveDiff_eq (G : Groupoid) (n : Nat) (c : Nerve G n → Int) (σ : Nerve G (n + 1)) :
    nerveDiff G n c σ = ∑ i : Fin (n + 2), (-1 : Int) ^ (i : Nat) * c (face G n i σ) := by
  unfold nerveDiff
  rw [sumFinInt_eq]
  simp only [altSign_eq]

theorem nerveDiffRat_eq (G : Groupoid) (n : Nat) (c : Nerve G n → Rat) (σ : Nerve G (n + 1)) :
    nerveDiffRat G n c σ = ∑ i : Fin (n + 2), (-1 : Rat) ^ (i : Nat) * c (face G n i σ) := by
  unfold nerveDiffRat
  rw [sumFinRat_eq]
  simp only [altSignRat_eq]

theorem dd (G : Groupoid) (n : Nat) (c : Nerve G n → Int) (σ : Nerve G (n + 2)) :
    nerveDiff G (n + 1) (nerveDiff G n c) σ = 0 := by
  simp only [nerveDiff_eq]
  exact dd_abstract (face G) (face_face G) n c σ

theorem cone_face0 {X : Type} (x0 : X) (n : Nat) (σ : Nerve (PairGroupoid X) n) :
    face (PairGroupoid X) n 0 (pairCone x0 n σ) = σ := rfl

theorem cone_face_succ {X : Type} (x0 : X) (n : Nat) (i : Fin (n + 2))
    (σ : Nerve (PairGroupoid X) (n + 1)) :
    face (PairGroupoid X) (n + 1) i.succ (pairCone x0 (n + 1) σ) =
      pairCone x0 n (face (PairGroupoid X) n i σ) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨y, c⟩ := σ
  cases i with
  | zero =>
    cases c with
    | cons f hs ht rest =>
      subst hs
      rfl
  | succ i => rfl

theorem pairA (X : Type) (x0 : X) (n : Nat) (c : Nerve (PairGroupoid X) (n + 1) → Int)
    (σ : Nerve (PairGroupoid X) (n + 1)) :
    nerveDiff (PairGroupoid X) n (pairHomotopy x0 n c) σ +
    pairHomotopy x0 (n + 1) (nerveDiff (PairGroupoid X) (n + 1) c) σ = c σ := by
  show nerveDiff (PairGroupoid X) n (pairHomotopy x0 n c) σ +
    nerveDiff (PairGroupoid X) (n + 1) c (pairCone x0 (n + 1) σ) = c σ
  rw [nerveDiff_eq, nerveDiff_eq, Fin.sum_univ_succ (n := n + 2), cone_face0]
  simp only [cone_face_succ, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, one_mul]
  have e : ∀ i : Fin (n + 2), (-1 : Int) ^ (i : Nat) * -1 * c (pairCone x0 n (face _ n i σ)) =
      -((-1 : Int) ^ (i : Nat) * pairHomotopy x0 n c (face _ n i σ)) := by
    intro i; unfold pairHomotopy; ring
  simp only [e, Finset.sum_neg_distrib]
  ring

theorem diff0 (G : Groupoid) (c : Nerve G 0 → Int) (x y : G.Obj) (f : G.Mor)
    (hs : G.src f = x) (ht : G.tgt f = y) :
    nerveDiff G 0 c ⟨y, Chain.cons f hs ht (Chain.nil x)⟩ =
      c ⟨x, Chain.nil x⟩ - c ⟨y, Chain.nil y⟩ := by
  erw [nerveDiff_eq, Fin.sum_univ_two]
  have h0 : face G 0 0 ⟨y, Chain.cons f hs ht (Chain.nil x)⟩ = ⟨x, Chain.nil x⟩ := rfl
  have h1 : face G 0 1 ⟨y, Chain.cons f hs ht (Chain.nil x)⟩ = ⟨y, Chain.nil y⟩ := rfl
  rw [h0, h1]
  simp
  ring

theorem pairContr : PairContraction := by
  refine ⟨pairA, ?_, ?_⟩
  · intro X x0 n c hc
    refine ⟨pairHomotopy x0 n c, fun σ => ?_⟩
    have := pairA X x0 n c σ
    have h0 : pairHomotopy x0 (n + 1) (nerveDiff (PairGroupoid X) (n + 1) c) σ = 0 :=
      hc (pairCone x0 (n + 1) σ)
    rw [h0, add_zero] at this
    exact this
  · intro X c
    constructor
    · intro h x y
      have := h ⟨x, @Chain.cons (PairGroupoid X) 0 y x (x, y) rfl rfl (@Chain.nil (PairGroupoid X) y)⟩
      have e : c ⟨y, @Chain.nil (PairGroupoid X) y⟩ - c ⟨x, @Chain.nil (PairGroupoid X) x⟩ = 0 :=
        (diff0 (PairGroupoid X) c y x (x, y) rfl rfl).symm.trans this
      exact (sub_eq_zero.mp e).symm
    · intro h τ
      obtain ⟨y, c'⟩ := τ
      cases c' with
      | cons f hs ht rest =>
        cases rest with
        | nil x =>
          exact (diff0 _ c _ _ f hs ht).trans (by rw [sub_eq_zero]; exact h _ _)

def e1 (b : Bool) : Nerve BG_Z2 1 :=
  ⟨(), @Chain.cons BG_Z2 0 () () (b, ()) rfl rfl (@Chain.nil BG_Z2 ())⟩

def e2 (a b : Bool) : Nerve BG_Z2 2 :=
  ⟨(), @Chain.cons BG_Z2 1 () () (a, ()) rfl rfl
    (@Chain.cons BG_Z2 0 () () (b, ()) rfl rfl (@Chain.nil BG_Z2 ()))⟩

def e3 (a b c : Bool) : Nerve BG_Z2 3 :=
  ⟨(), @Chain.cons BG_Z2 2 () () (a, ()) rfl rfl
    (@Chain.cons BG_Z2 1 () () (b, ()) rfl rfl
      (@Chain.cons BG_Z2 0 () () (c, ()) rfl rfl (@Chain.nil BG_Z2 ())))⟩

theorem cover2 (σ : Nerve BG_Z2 2) : ∃ a b, σ = e2 a b := by
  obtain ⟨y, c⟩ := σ
  cases c with
  | cons f hs ht rest =>
    cases rest with
    | cons g hs2 ht2 rest2 =>
      cases rest2
      obtain ⟨a, u⟩ := f
      obtain ⟨b, v⟩ := g
      exact ⟨a, b, rfl⟩

theorem cover3 (σ : Nerve BG_Z2 3) : ∃ a b c, σ = e3 a b c := by
  obtain ⟨y, c⟩ := σ
  cases c with
  | cons f hs ht rest =>
    cases rest with
    | cons g hs2 ht2 rest2 =>
      cases rest2 with
      | cons k hs3 ht3 rest3 =>
        cases rest3
        obtain ⟨a, u⟩ := f
        obtain ⟨b, v⟩ := g
        obtain ⟨c, w⟩ := k
        exact ⟨a, b, c, rfl⟩

theorem diff1 (β : Nerve BG_Z2 1 → Int) (a b : Bool) :
    nerveDiff BG_Z2 1 β (e2 a b) = β (e1 b) - β (e1 (xor a b)) + β (e1 a) := by
  rw [nerveDiff_eq, Fin.sum_univ_three]
  have h0 : face BG_Z2 1 0 (e2 a b) = e1 b := rfl
  have h1 : face BG_Z2 1 1 (e2 a b) = e1 (xor a b) := rfl
  have h2 : face BG_Z2 1 2 (e2 a b) = e1 a := rfl
  rw [h0, h1, h2]
  simp
  ring

theorem diffRat1 (β : Nerve BG_Z2 1 → Rat) (a b : Bool) :
    nerveDiffRat BG_Z2 1 β (e2 a b) = β (e1 b) - β (e1 (xor a b)) + β (e1 a) := by
  rw [nerveDiffRat_eq, Fin.sum_univ_three]
  have h0 : face BG_Z2 1 0 (e2 a b) = e1 b := rfl
  have h1 : face BG_Z2 1 1 (e2 a b) = e1 (xor a b) := rfl
  have h2 : face BG_Z2 1 2 (e2 a b) = e1 a := rfl
  rw [h0, h1, h2]
  simp
  ring

theorem diff2 (z : Nerve BG_Z2 2 → Int) (a b c : Bool) :
    nerveDiff BG_Z2 2 z (e3 a b c) =
      z (e2 b c) - z (e2 (xor a b) c) + z (e2 a (xor b c)) - z (e2 a b) := by
  rw [nerveDiff_eq, Fin.sum_univ_four]
  have h0 : face BG_Z2 2 0 (e3 a b c) = e2 b c := rfl
  have h1 : face BG_Z2 2 1 (e3 a b c) = e2 (xor a b) c := rfl
  have h2 : face BG_Z2 2 2 (e3 a b c) = e2 a (xor b c) := rfl
  have h3 : face BG_Z2 2 3 (e3 a b c) = e2 a b := rfl
  rw [h0, h1, h2, h3]
  simp
  ring

theorem zv (a b : Bool) : z2Cocycle (e2 a b) = if (a && b) then 1 else 0 := by
  cases a <;> cases b <;> rfl

def bQ : Nerve BG_Z2 1 → Rat
  | ⟨_, Chain.cons (true, _) _ _ _⟩ => 1 / 2
  | _ => 0

def bZ : Nerve BG_Z2 1 → Int
  | ⟨_, Chain.cons (true, _) _ _ _⟩ => 1
  | _ => 0

theorem bQv (b : Bool) : bQ (e1 b) = if b then 1 / 2 else 0 := by
  cases b <;> rfl

theorem bZv (b : Bool) : bZ (e1 b) = if b then 1 else 0 := by
  cases b <;> rfl

theorem integral : IntegralClass := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ
    obtain ⟨a, b, c, rfl⟩ := cover3 σ
    rw [diff2]
    cases a <;> cases b <;> cases c <;> simp [zv]
  · rintro ⟨β, hβ⟩
    have h1 := hβ (e2 true true)
    have h2 := hβ (e2 false false)
    rw [diff1, zv] at h1 h2
    simp at h1 h2
    omega
  · refine ⟨bQ, fun σ => ?_⟩
    obtain ⟨a, b, rfl⟩ := cover2 σ
    rw [diffRat1, zv]
    cases a <;> cases b <;> simp [bQv] <;> norm_num

theorem doubled : ∃ β : Nerve BG_Z2 1 → Int,
      ∀ σ : Nerve BG_Z2 2, nerveDiff BG_Z2 1 β σ = 2 * z2Cocycle σ := by
  refine ⟨bZ, fun σ => ?_⟩
  obtain ⟨a, b, rfl⟩ := cover2 σ
  rw [diff1, zv]
  cases a <;> cases b <;> simp [bZv]

theorem sol_aux :
    (∀ (G : Groupoid) (n : Nat) (c : Nerve G n → Int) (σ : Nerve G (n+2)),
       nerveDiff G (n+1) (nerveDiff G n c) σ = 0) ∧
    PairContraction ∧
    IntegralClass ∧
    (∃ β : Nerve BG_Z2 1 → Int,
      ∀ σ : Nerve BG_Z2 2, nerveDiff BG_Z2 1 β σ = 2 * z2Cocycle σ) :=
  ⟨dd, pairContr, integral, doubled⟩

end OMA.X359169

theorem OMA.solution : type_of% @OMA.S_mo_359169.main := OMA.X359169.sol_aux

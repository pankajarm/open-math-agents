import OMAStatements.S_mo_206807
import Mathlib
-- Credit: @pankajarm

namespace OMA.X206807

open OMA.S_mo_206807

def pad (k : ℕ) (x : W) : W := List.replicate ((x.length + 2) ^ k) false ++ ([true] ++ x)

def padOp (k : ℕ) : Op := fun x _ => pad k x

theorem fp_pad (k : ℕ) : FP (padOp k) :=
  FP.seq (f := fun x y => x ++ y) (g := fun x _ => List.replicate ((x.length + 2) ^ k) false)
    (h := fun x _ => [true] ++ x) FP.append (FP.zeros k) (FP.seq FP.append (FP.const [true]) FP.fst)

theorem dropWhile_rep (m : ℕ) (x : W) :
    (List.replicate m false ++ ([true] ++ x)).dropWhile (!·) = true :: x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, List.dropWhile_cons_of_pos (by simp)]
    exact ih

theorem strip_pad (k : ℕ) (x : W) : strip (pad k x) = x := by
  unfold strip pad
  rw [dropWhile_rep]
  rfl

theorem pad_length (k : ℕ) (x : W) : (pad k x).length = (x.length + 2) ^ k + (1 + x.length) := by
  simp [pad]
  omega

theorem poly_comp {f g : W → W} (hf : Poly f) (hg : Poly g) : Poly (fun x => f (g x)) :=
  FP.seq (f := fun x _ => f x) (g := fun x _ => g x) (h := fun x _ => g x) hf hg hg

theorem part1 (A : Lang) (hA : NP A) (hx : ∃ x, A x) (hy : ∃ y, ¬A y) (hc : ¬ Complete A) :
    ∃ L, NP L ∧ ¬ P L := by
  by_contra h
  push Not at h
  apply hc
  refine ⟨hA, fun L hL => ?_⟩
  obtain ⟨d, hd, hdL⟩ := h L hL
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  classical
  refine ⟨fun x => if d x = [true] then a else b, ?_, ?_⟩
  · exact FP.branch (f := fun x _ => d x) hd (FP.const [true]) (FP.const a) (FP.const b)
  · intro x
    rw [hdL x]
    by_cases hx : d x = [true]
    · simp [hx, ha]
    · simp [hx, hb]

def Bset (k : ℕ) (A : Lang) : Lang := fun y => y = pad k (strip y) ∧ A (strip y)

theorem red_pad (k : ℕ) (A : Lang) : Red A (Bset k A) := by
  refine ⟨pad k, fp_pad k, fun x => ?_⟩
  simp only [Bset, strip_pad]
  simp

def vB (k : ℕ) (vA : Op) : Op := fun y w =>
  if padOp k (strip y) (strip y) = y then vA (strip y) w else [false]

theorem fp_vB (k : ℕ) (vA : Op) (h : FP vA) : FP (vB k vA) := by
  classical
  have h1 : FP (fun x y => padOp k (strip x) (strip x)) :=
    FP.seq (fp_pad k) FP.skip FP.skip
  have h2 : FP (fun x y => vA (strip x) y) := FP.seq h FP.skip FP.snd
  exact FP.branch h1 FP.fst h2 (FP.const [false])

theorem vB_true {k : ℕ} {vA : Op} {y w : W} (h : vB k vA y w = [true]) :
    pad k (strip y) = y ∧ vA (strip y) w = [true] := by
  unfold vB at h
  split_ifs at h with h1
  · exact ⟨h1, h⟩
  · simp at h

theorem verifies_vB (k : ℕ) (A : Lang) (vA : Op) (hv : Verifies A vA) :
    Verifies (Bset k A) (vB k vA) := by
  refine ⟨fp_vB k vA hv.1, fun y => ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨w, hw⟩ := (hv.2 _).1 h2
    refine ⟨w, ?_⟩
    unfold vB
    rw [if_pos (by exact h1.symm)]
    exact hw
  · rintro ⟨w, hw⟩
    obtain ⟨h1, h2⟩ := vB_true hw
    exact ⟨h1.symm, (hv.2 _).2 ⟨w, h2⟩⟩

theorem sqrt_bound (d : ℕ) (x : W) :
    (x.length + 2) ^ d ≤ (pad (2 * d + 2) x).length.sqrt := by
  rw [Nat.le_sqrt', pad_length, ← pow_mul]
  have : (x.length + 2) ^ (d * 2) ≤ (x.length + 2) ^ (2 * d + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem vB_bound (d : ℕ) (vA : Op)
    (hd : ∀ x w, vA x w = [true] → w.length ≤ (x.length+2)^d) (y w : W)
    (h : vB (2 * d + 2) vA y w = [true]) : w.length ≤ y.length.sqrt := by
  obtain ⟨h1, h2⟩ := vB_true h
  have := hd _ _ h2
  have hs := sqrt_bound d (strip y)
  rw [h1] at hs
  omega

def words (m : ℕ) : Finset W :=
  (Finset.range (m + 1)).biUnion (fun l => Finset.univ.image (fun v : List.Vector Bool l => v.toList))

theorem mem_words {m : ℕ} {x : W} (h : x.length ≤ m) : x ∈ words m := by
  simp only [words, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
    true_and]
  exact ⟨x.length, by omega, ⟨x, rfl⟩, rfl⟩

theorem geom_lt (N : ℕ) : ∑ l ∈ Finset.range N, 2 ^ l < 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem card_words (m : ℕ) : (words m).card ≤ 2 ^ (m + 1) := by
  unfold words
  refine (Finset.card_biUnion_le).trans ?_
  have : ∀ l ∈ Finset.range (m + 1),
      (Finset.univ.image (fun v : List.Vector Bool l => v.toList)).card ≤ 2 ^ l := by
    intro l _
    refine Finset.card_image_le.trans ?_
    simp [card_vector]
  exact (Finset.sum_le_sum this).trans (geom_lt (m + 1)).le

theorem census (d : ℕ) (A : Lang) (n : ℕ) (S : Finset W)
    (hS : ∀ x ∈ S, Bset (2 * d + 2) A x ∧ x.length ≤ n) :
    S.card ≤ 2 ^ (n.sqrt + 1) := by
  have hinj : Set.InjOn strip S := by
    intro x hx y hy hxy
    rw [(hS x hx).1.1, (hS y hy).1.1]
    exact congrArg _ hxy
  rw [← Finset.card_image_of_injOn hinj]
  refine le_trans (Finset.card_le_card ?_) (card_words _)
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  apply mem_words
  have h1 := (hS y hy).2
  rw [(hS y hy).1.1, pad_length] at h1
  have h2 : (strip y).length + 2 ≤ n.sqrt := by
    rw [Nat.le_sqrt]
    have : ((strip y).length + 2) ^ 2 ≤ ((strip y).length + 2) ^ (2 * d + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  omega

theorem part2 (A : Lang) (hA : Complete A) : ∃ B, Complete B ∧ Red A B ∧
      (∀ n : ℕ, ∀ S : Finset W, (∀ x ∈ S, B x ∧ x.length ≤ n) →
        S.card ≤ 2 ^ (n.sqrt + 1)) ∧
      (∃ v, Verifies B v ∧ ∀ x w, v x w = [true] → w.length ≤ x.length.sqrt) := by
  obtain ⟨⟨vA, hv, d, hd⟩, hred⟩ := hA
  refine ⟨Bset (2 * d + 2) A, ⟨⟨vB (2 * d + 2) vA, verifies_vB _ _ _ hv, 1, ?_⟩, ?_⟩,
    red_pad _ _, census d A, vB (2 * d + 2) vA, verifies_vB _ _ _ hv, vB_bound d vA hd⟩
  · intro y w h
    have := vB_bound d vA hd y w h
    have := Nat.sqrt_le_self y.length
    rw [pow_one]
    omega
  · intro L hL
    obtain ⟨f, hf, hfL⟩ := hred L hL
    obtain ⟨g, hg, hgA⟩ := red_pad (2 * d + 2) A
    exact ⟨fun x => g (f x), poly_comp hg hf, fun x => (hfL x).trans (hgA _)⟩

end OMA.X206807

theorem OMA.solution : type_of% @OMA.S_mo_206807.main :=
  ⟨OMA.X206807.part1, OMA.X206807.part2⟩

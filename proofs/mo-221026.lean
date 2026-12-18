import OMAStatements.S_mo_221026
import Mathlib
-- Credit: @pankajarm

namespace OMA.X244w1C
open OMA.S_mo_221026

def PP (L : List Nat) : Nat := (L.map (· + 1)).prod

theorem PP_cons (d : Nat) (l : List Nat) : PP (d :: l) = (d + 1) * PP l := by
  simp [PP]

theorem PP_pos (L : List Nat) : 0 < PP L := by
  induction L with
  | nil => simp [PP]
  | cons d l ih => rw [PP_cons]; positivity

theorem mem_copies {d m : Nat} {l : List Nat} {e : Nat} (h : e ∈ copies d m l) :
    e = d ∨ e ∈ l := by
  induction m with
  | zero => exact Or.inr h
  | succ m ih =>
    simp only [copies, List.mem_cons] at h
    rcases h with h | h
    · exact Or.inl h
    · exact ih h

theorem sum_copies (d m : Nat) (l : List Nat) : (copies d m l).sum = d * m + l.sum := by
  induction m with
  | zero => simp [copies]
  | succ m ih => simp only [copies, List.sum_cons, ih]; ring

theorem mem_raw (p a : Nat → Nat) (j : Nat) {e : Nat} (h : e ∈ raw p a j) :
    ∃ i < j, e = p i - 1 := by
  induction j with
  | zero => simp [raw] at h
  | succ j ih =>
    simp only [raw] at h
    rcases mem_copies h with h | h
    · exact ⟨j, by omega, h⟩
    · obtain ⟨i, hi, he⟩ := ih h
      exact ⟨i, by omega, he⟩

theorem sum_raw (p a : Nat → Nat) (B : Nat) (j : Nat) (hB : ∀ i < j, a i ≤ B) :
    (raw p a j).sum ≤ budget p j * B := by
  induction j with
  | zero => simp [raw, budget]
  | succ j ih =>
    simp only [raw, budget, sum_copies]
    have h1 := ih (fun i hi => hB i (by omega))
    have h2 : (p j - 1) * a j ≤ (p j - 1) * B := Nat.mul_le_mul_left _ (hB j (by omega))
    nlinarith

theorem betti_eq {T : Type} (cls : List Nat → T) (betti : T → Nat)
    (h0 : betti (cls []) = 1)
    (h1 : ∀ d l, 0 < d → betti (cls (d :: l)) = (d+1) * betti (cls l)) :
    ∀ L : List Nat, (∀ d ∈ L, 0 < d) → betti (cls L) = PP L := by
  intro L
  induction L with
  | nil => intro _; simp [PP, h0]
  | cons d l ih =>
    intro hL
    rw [h1 d l (hL d (by simp)), PP_cons, ih (fun e he => hL e (by simp [he]))]

theorem v_ones (v : Nat → Nat → Nat) (hv2 : ∀ i n, 0 < n → v i (2*n) = v i n)
    (i r : Nat) (l : List Nat) : v i (PP (copies 1 r l)) = v i (PP l) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [copies, PP_cons]
    rw [hv2 _ _ (PP_pos _), ih]

theorem v_copies (p : Nat → Nat) (hp : ∀ i, 2 < p i) (v : Nat → Nat → Nat)
    (hvp : ∀ i j n, 0 < n → v i (p j * n) = v i n + if i = j then 1 else 0)
    (i j m : Nat) (l : List Nat) :
    v i (PP (copies (p j - 1) m l)) = v i (PP l) + if i = j then m else 0 := by
  induction m with
  | zero => simp [copies]
  | succ m ih =>
    simp only [copies, PP_cons]
    have : p j - 1 + 1 = p j := by have := hp j; omega
    rw [this, hvp _ _ _ (PP_pos _), ih]
    split_ifs <;> omega

theorem v_raw (p : Nat → Nat) (hp : ∀ i, 2 < p i) (v : Nat → Nat → Nat)
    (hv1 : ∀ i, v i 1 = 0)
    (hvp : ∀ i j n, 0 < n → v i (p j * n) = v i n + if i = j then 1 else 0)
    (a : Nat → Nat) (i j : Nat) :
    v i (PP (raw p a j)) = if i < j then a i else 0 := by
  induction j with
  | zero => simp [raw, PP, hv1]
  | succ j ih =>
    simp only [raw]
    rw [v_copies p hp v hvp, ih]
    by_cases h1 : i < j
    · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]; simp
    · by_cases h2 : i = j
      · subst h2; simp
      · rw [if_neg h1, if_neg h2, if_neg (by omega)]

theorem solution' : type_of% @OMA.S_mo_221026.main := by
  intro T cls betti p v h0 h1 hp hv1 hv2 hvp k
  refine ⟨budget p k + 1, by omega, fun n => ?_⟩
  set C := budget p k + 1
  let a : (Fin k → Fin (n / C + 1)) → Nat → Nat :=
    fun x j => if h : j < k then (x ⟨j, h⟩ : Nat) else 0
  have hsum : ∀ x, (raw p (a x) k).sum ≤ n := by
    intro x
    have h := sum_raw p (a x) (n / C) k (fun i hi => by
      simp only [a, dif_pos hi]; have := (x ⟨i, hi⟩).isLt; omega)
    have h2 : budget p k * (n / C) ≤ C * (n / C) := Nat.mul_le_mul_right _ (by omega)
    have h3 : C * (n / C) ≤ n := Nat.mul_div_le n C
    omega
  refine ⟨fun x => copies 1 (n - (raw p (a x) k).sum) (raw p (a x) k), fun x => ⟨?_, ?_⟩, ?_⟩
  · rw [sum_copies]; have := hsum x; omega
  · intro d hd
    rcases mem_copies hd with h | h
    · omega
    · obtain ⟨i, _, rfl⟩ := mem_raw p (a x) k h
      have := hp i; omega
  · have hpos : ∀ x, ∀ d ∈ copies 1 (n - (raw p (a x) k).sum) (raw p (a x) k), 0 < d := by
      intro x d hd
      rcases mem_copies hd with h | h
      · omega
      · obtain ⟨i, _, rfl⟩ := mem_raw p (a x) k h
        have := hp i; omega
    intro x y hxy
    have hb := congrArg betti hxy
    rw [betti_eq cls betti h0 h1 _ (hpos x), betti_eq cls betti h0 h1 _ (hpos y)] at hb
    funext i
    have hv := congrArg (v i) hb
    rw [v_ones v hv2, v_ones v hv2, v_raw p hp v hv1 hvp, v_raw p hp v hv1 hvp,
      if_pos i.isLt, if_pos i.isLt] at hv
    simp only [a, dif_pos i.isLt] at hv
    exact Fin.ext hv

end OMA.X244w1C

theorem OMA.solution : type_of% @OMA.S_mo_221026.main := OMA.X244w1C.solution'

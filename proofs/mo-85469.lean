import OMAStatements.S_mo_85469

namespace OMA.P_mo_85469

open OMA.S_mo_85469

/-! ### Bilinearity of `dot` -/

lemma dot_neg_left {d : Nat} (u v : Fin d → Int) : dot (negVec u) v = -dot u v := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h := ih (fun i : Fin d => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i : Fin d => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    unfold negVec at h
    simp only [dot, negVec]
    rw [h]
    ring

lemma dot_neg_right {d : Nat} (u v : Fin d → Int) : dot u (negVec v) = -dot u v := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h := ih (fun i : Fin d => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i : Fin d => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    unfold negVec at h
    simp only [dot, negVec]
    rw [h]
    ring

lemma dot_smul_left {d : Nat} (k : Int) (u v : Fin d → Int) : dot (smulVec k u) v = k * dot u v := by
  induction d with
  | zero => simp [dot]
  | succ d ih =>
    have h := ih (fun i : Fin d => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i : Fin d => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    unfold smulVec at h
    simp only [dot, smulVec]
    rw [h]
    ring

lemma dot_add_left {d : Nat} (u w v : Fin d → Int) : dot (addVec u w) v = dot u v + dot w v := by
  induction d with
  | zero => simp [dot]
  | succ d ih =>
    have h := ih (fun i : Fin d => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i : Fin d => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i : Fin d => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    unfold addVec at h
    simp only [dot, addVec]
    rw [h]
    ring

/-! ### `foldl max` helpers -/

lemma foldl_max_le {α : Type} (f : α → Nat) (L : List α) (a M : Nat)
    (ha : a ≤ M) (hL : ∀ x ∈ L, f x ≤ M) :
    L.foldl (fun acc x => max acc (f x)) a ≤ M := by
  induction L generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    apply ih
    · exact max_le ha (hL x (List.mem_cons_self))
    · intro y hy
      exact hL y (List.mem_cons_of_mem x hy)

lemma le_foldl_max_init {α : Type} (f : α → Nat) (L : List α) (a : Nat) :
    a ≤ L.foldl (fun acc x => max acc (f x)) a := by
  induction L generalizing a with
  | nil => exact Nat.le_refl a
  | cons x xs ih =>
    exact Nat.le_trans (Nat.le_max_left a (f x)) (ih (max a (f x)))

lemma le_foldl_max_of_mem {α : Type} (f : α → Nat) (L : List α) (a : Nat) {x : α} (hx : x ∈ L) :
    f x ≤ L.foldl (fun acc y => max acc (f y)) a := by
  induction L generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    cases hx with
    | head => exact Nat.le_trans (Nat.le_max_right a (f x)) (le_foldl_max_init f ys _)
    | tail _ hmem => exact ih (max a (f y)) hmem

lemma foldl_max_mul {α : Type} (f : α → Nat) (L : List α) (k a : Nat) :
    L.foldl (fun acc x => max acc (k * f x)) (k * a) =
      k * L.foldl (fun acc x => max acc (f x)) a := by
  induction L generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hmax : max (k * a) (k * f x) = k * max a (f x) := by
      by_cases h : a ≤ f x
      · rw [Nat.max_eq_right h, Nat.max_eq_right (Nat.mul_le_mul_left k h)]
      · have h' : f x ≤ a := by omega
        rw [Nat.max_eq_left h', Nat.max_eq_left (Nat.mul_le_mul_left k h')]
    rw [hmax]
    exact ih (max a (f x))

/-! ### Parts 1–5 -/

lemma part2 {d : Nat} (V : List (Fin d → Int)) (u w : Fin d → Int) (k : Int) :
    thurstonNorm V (negVec u) = thurstonNorm V u ∧
    thurstonNorm V (smulVec k u) = k.natAbs * thurstonNorm V u ∧
    thurstonNorm V (addVec u w) ≤ thurstonNorm V u + thurstonNorm V w := by
  refine ⟨?_, ?_, ?_⟩
  · unfold thurstonNorm
    have hcongr : ∀ a : Nat,
        V.foldl (fun acc v => max acc (dot (negVec u) v).natAbs) a =
          V.foldl (fun acc v => max acc (dot u v).natAbs) a := by
      induction V with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro a
        simp only [List.foldl_cons, dot_neg_left, Int.natAbs_neg, ih]
    exact hcongr 0
  · unfold thurstonNorm
    have hcongr :
        V.foldl (fun acc v => max acc (dot (smulVec k u) v).natAbs) 0 =
          V.foldl (fun acc v => max acc (k.natAbs * (dot u v).natAbs)) (k.natAbs * 0) := by
      rw [Nat.mul_zero]
      have hgen : ∀ a : Nat,
          V.foldl (fun acc v => max acc (dot (smulVec k u) v).natAbs) a =
            V.foldl (fun acc v => max acc (k.natAbs * (dot u v).natAbs)) a := by
        induction V with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro a
          simp only [List.foldl_cons, dot_smul_left, Int.natAbs_mul, ih]
      exact hgen 0
    rw [hcongr]
    exact foldl_max_mul (fun v => (dot u v).natAbs) V k.natAbs 0
  · unfold thurstonNorm
    apply foldl_max_le
    · exact Nat.zero_le _
    · intro v hv
      rw [dot_add_left]
      have htri : (dot u v + dot w v).natAbs ≤ (dot u v).natAbs + (dot w v).natAbs :=
        Int.natAbs_add_le _ _
      have hu : (dot u v).natAbs ≤ V.foldl (fun acc x => max acc (dot u x).natAbs) 0 :=
        le_foldl_max_of_mem (fun x => (dot u x).natAbs) V 0 hv
      have hw : (dot w v).natAbs ≤ V.foldl (fun acc x => max acc (dot w x).natAbs) 0 :=
        le_foldl_max_of_mem (fun x => (dot w x).natAbs) V 0 hv
      omega

lemma part3 {d : Nat} (V : List (Fin d → Int)) (v : Fin d → Int)
    (hsym : ∀ w ∈ V, negVec w ∈ V) (hv : v ∈ V) :
    (∀ u : Fin d → Int, FaceCone V v u →
      0 ≤ dot u v ∧ (thurstonNorm V u : Int) = dot u v) ∧
    (∀ u1 u2 : Fin d → Int, FaceCone V v u1 → FaceCone V v u2 →
      FaceCone V v (addVec u1 u2) ∧
      thurstonNorm V (addVec u1 u2) = thurstonNorm V u1 + thurstonNorm V u2) ∧
    (∀ (k : Int) (u : Fin d → Int), 0 ≤ k → FaceCone V v u →
      FaceCone V v (smulVec k u)) := by
  have hcone : ∀ u : Fin d → Int, FaceCone V v u →
      0 ≤ dot u v ∧ (thurstonNorm V u : Int) = dot u v := by
    intro u hu
    have hneg : dot u (negVec v) ≤ dot u v := hu (negVec v) (hsym v hv)
    rw [dot_neg_right] at hneg
    have hnn : 0 ≤ dot u v := by omega
    refine ⟨hnn, ?_⟩
    have hle : thurstonNorm V u ≤ (dot u v).natAbs := by
      unfold thurstonNorm
      apply foldl_max_le _ _ _ _ (Nat.zero_le _)
      intro w hw
      have h1 : dot u w ≤ dot u v := hu w hw
      have h2 : dot u (negVec w) ≤ dot u v := hu (negVec w) (hsym w hw)
      rw [dot_neg_right] at h2
      omega
    have hge : (dot u v).natAbs ≤ thurstonNorm V u :=
      le_foldl_max_of_mem (fun x => (dot u x).natAbs) V 0 hv
    have heq : thurstonNorm V u = (dot u v).natAbs := Nat.le_antisymm hle hge
    rw [heq]
    omega
  refine ⟨hcone, ?_, ?_⟩
  · intro u1 u2 h1 h2
    have hadd : FaceCone V v (addVec u1 u2) := by
      intro w hw
      rw [dot_add_left, dot_add_left]
      have := h1 w hw
      have := h2 w hw
      omega
    refine ⟨hadd, ?_⟩
    have hc1 := (hcone u1 h1).2
    have hc2 := (hcone u2 h2).2
    have hc12 := (hcone (addVec u1 u2) hadd).2
    rw [dot_add_left] at hc12
    omega
  · intro k u hk hu w hw
    rw [dot_smul_left, dot_smul_left]
    exact Int.mul_le_mul_of_nonneg_left (hu w hw) hk

lemma part4 {d : Nat} (V : List (Fin d → Int)) (v u w : Fin d → Int)
    (hu : OpenFaceCone V v u) :
    ∃ N : Nat, ∀ m : Nat, N ≤ m → OpenFaceCone V v (addVec (smulVec (m : Int) u) w) := by
  let N : Nat := V.foldl (fun acc z => max acc (dot w z - dot w v).natAbs) 0 + 1
  refine ⟨N, fun m hm z hz hzv => ?_⟩
  rw [dot_add_left, dot_add_left, dot_smul_left, dot_smul_left]
  have hlt : dot u z < dot u v := hu z hz hzv
  have hbound : (dot w z - dot w v).natAbs ≤ N - 1 := by
    have := le_foldl_max_of_mem (fun x => (dot w x - dot w v).natAbs) V 0 hz
    omega
  have hdiff : 1 ≤ dot u v - dot u z := by omega
  have hmul : (m : Int) * 1 ≤ (m : Int) * (dot u v - dot u z) :=
    Int.mul_le_mul_of_nonneg_left hdiff (Int.natCast_nonneg m)
  have h1 : (m : Int) * (dot u v - dot u z) = (m : Int) * dot u v - (m : Int) * dot u z := by ring
  omega

lemma part5 (u : Fin 2 → Int) :
    thurstonNorm whiteheadVerts u = (u ⟨0, by decide⟩).natAbs + (u ⟨1, by decide⟩).natAbs ∧
    (OpenFaceCone whiteheadVerts (vec2 1 1) u ↔
      0 < u ⟨0, by decide⟩ ∧ 0 < u ⟨1, by decide⟩) := by
  set a := u ⟨0, by decide⟩
  set b := u ⟨1, by decide⟩
  constructor
  · unfold thurstonNorm whiteheadVerts
    simp only [List.foldl_cons, List.foldl_nil, dot, vec2]
    change max (max (max (max 0 (b * 1 + (a * 1 + 0)).natAbs) (b * -1 + (a * 1 + 0)).natAbs)
        (b * 1 + (a * -1 + 0)).natAbs) (b * -1 + (a * -1 + 0)).natAbs = a.natAbs + b.natAbs
    omega
  · constructor
    · intro hopen
      have h1 : dot u (vec2 1 (-1)) < dot u (vec2 1 1) :=
        hopen (vec2 1 (-1)) (by simp [whiteheadVerts]) (fun h => by
          have := congrFun h ⟨1, by decide⟩
          simp [vec2] at this)
      have h2 : dot u (vec2 (-1) 1) < dot u (vec2 1 1) :=
        hopen (vec2 (-1) 1) (by simp [whiteheadVerts]) (fun h => by
          have := congrFun h ⟨0, by decide⟩
          simp [vec2] at this)
      simp only [dot, vec2] at h1 h2
      change b * -1 + (a * 1 + 0) < b * 1 + (a * 1 + 0) at h1
      change b * 1 + (a * -1 + 0) < b * 1 + (a * 1 + 0) at h2
      omega
    · rintro ⟨ha, hb⟩ w hw hne
      simp only [whiteheadVerts, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · simp only [dot, vec2]
        change b * -1 + (a * 1 + 0) < b * 1 + (a * 1 + 0)
        omega
      · simp only [dot, vec2]
        change b * 1 + (a * -1 + 0) < b * 1 + (a * 1 + 0)
        omega
      · simp only [dot, vec2]
        change b * -1 + (a * -1 + 0) < b * 1 + (a * 1 + 0)
        omega

end OMA.P_mo_85469

theorem OMA.solution : type_of% @OMA.S_mo_85469.main :=
  ⟨fun g b => by unfold OMA.S_mo_85469.chiMinus; omega,
   fun V u w k => OMA.P_mo_85469.part2 V u w k,
   fun V v hsym hv => OMA.P_mo_85469.part3 V v hsym hv,
   fun V v u w hu => OMA.P_mo_85469.part4 V v u w hu,
   OMA.P_mo_85469.part5⟩

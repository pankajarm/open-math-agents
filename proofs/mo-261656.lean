import OMAStatements.S_mo_261656
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_261656 Finset

namespace OMA.X261656

theorem finSum_eq {n : ℕ} (f : Fin n → ℤ) : finSum f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    show finSum (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨m, Nat.lt_succ_self m⟩ = _
    rw [ih]
    rfl

theorem finSumNat_eq {n : ℕ} (f : Fin n → ℕ) : finSumNat f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    show finSumNat (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨m, Nat.lt_succ_self m⟩ = _
    rw [ih]
    rfl

theorem dot_eq {d : ℕ} (u v : Vec d) : dot u v = ∑ k, u k * v k := finSum_eq _

theorem dot_sum {d : ℕ} {ι : Type*} (s : Finset ι) (u : ι → Vec d) (v : Vec d) :
    dot (∑ i ∈ s, u i) v = ∑ i ∈ s, dot (u i) v := by
  simp only [dot_eq, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem dot_sum_right {d : ℕ} {ι : Type*} (s : Finset ι) (u : Vec d) (c : ι → ℤ) (v : ι → Vec d) :
    dot u (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i * dot u (v i) := by
  simp only [dot_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro k _; ring

theorem dot_sub_right {d : ℕ} (u v w : Vec d) : dot u (v - w) = dot u v - dot u w := by
  simp only [dot_eq, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem dot_neg {d : ℕ} (u v : Vec d) : dot (-u) v = - dot u v := by
  simp only [dot_eq, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- the standard rays -/
def V (d : ℕ) (s : Fin (d + 1)) : Vec d := standardURays d s

/-- the dual of the standard rays -/
def α (d : ℕ) (t : Fin (d + 1)) : Vec d :=
  fun k => if t.val < d then (if k = t then 1 else 0) else (if k.val = d then 1 else -1)

theorem V_apply (d : ℕ) (s k : Fin (d + 1)) :
    V d s k = (if s.val < d ∧ k = s then 1 else 0) + (if k.val = d then 1 else 0) := by
  unfold V standardURays
  by_cases hs : s.val < d
  · rw [dif_pos hs]
    simp only [ePos, hs, true_and, Fin.ext_iff]
  · rw [dif_neg hs]
    simp [e0, hs]

theorem V_last (d : ℕ) (s : Fin (d + 1)) : V d s (Fin.last d) = 1 := by
  rw [V_apply]
  have : ¬ (s.val < d ∧ Fin.last d = s) := by
    rintro ⟨h1, rfl⟩; simp at h1
  simp [this]

theorem alphaV (d : ℕ) (t s : Fin (d + 1)) : dot (α d t) (V d s) = if t = s then 1 else 0 := by
  rw [dot_eq]
  by_cases ht : t.val < d
  · simp only [α, ht, if_true, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ]
    rw [V_apply]
    have : ¬ t.val = d := by omega
    simp only [this, if_false, add_zero]
    by_cases hts : t = s
    · subst hts; simp [ht]
    · simp [hts, Ne.symm hts]
  · have htl : t = Fin.last d := by ext; simp; omega
    subst htl
    rw [Fin.sum_univ_castSucc]
    simp only [α, Fin.val_last, lt_irrefl, if_false, Fin.val_castSucc, V_apply]
    by_cases hs : s.val < d
    · have hsl : Fin.last d ≠ s := by intro h; rw [← h] at hs; simp at hs
      simp only [hsl, if_false]
      have h1 : ∀ i : Fin d, (if (i : ℕ) = d then (1 : ℤ) else -1) *
          ((if s.val < d ∧ Fin.castSucc i = s then 1 else 0) + (if (i : ℕ) = d then 1 else 0)) =
          if i = ⟨s.val, hs⟩ then -1 else 0 := by
        intro i
        have hi : (i : ℕ) ≠ d := by omega
        simp only [hi, if_false, add_zero, hs, true_and]
        by_cases e : i = ⟨s.val, hs⟩
        · subst e; simp [Fin.ext_iff]
        · have : Fin.castSucc i ≠ s := by
            intro h; apply e; have h2 := congrArg Fin.val h
            simp only [Fin.val_castSucc] at h2
            ext; simpa using h2
          simp [this, e]
      simp only [Fintype.sum_congr _ _ h1, Finset.sum_ite_eq', mem_univ, if_true]
      have : ¬ (s.val < d ∧ Fin.last d = s) := fun h => hsl h.2
      simp [this]
    · have hsl : s = Fin.last d := by ext; simp; omega
      subst hsl
      have hx : ∀ x : Fin d, (x : ℕ) ≠ d := fun x => x.isLt.ne
      simp [hx]

theorem dual_comm {n : ℕ} (u w : Fin n → Fin n → ℤ)
    (h : ∀ i j, ∑ k, u i k * w j k = if i = j then 1 else 0) :
    ∀ k m, ∑ i, w i k * u i m = if k = m then 1 else 0 := by
  have hm : (Matrix.of u) * (Matrix.of fun k j => w j k) = 1 := by
    ext i j; simp [Matrix.mul_apply, h, Matrix.one_apply]
  have := mul_eq_one_comm.1 hm
  intro k m
  have := congrFun (congrFun this k) m
  simpa [Matrix.mul_apply, Matrix.one_apply] using this

theorem decomp_gen {d : ℕ} (r w : Fin (d + 1) → Vec d)
    (h : ∀ k m, ∑ i, r i k * w i m = if k = m then 1 else 0) (x : Vec d) :
    x = ∑ i, (dot (w i) x) • r i := by
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dot_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ m, ∑ i, w i m * x m * r i k = (if k = m then 1 else 0) * x m := by
    intro m
    rw [← h k m, Finset.sum_mul]
    apply sum_congr rfl; intro i _; ring
  simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, if_true]

theorem decompV (d : ℕ) (x : Vec d) : x = ∑ t, (dot (α d t) x) • V d t := by
  apply decomp_gen
  apply dual_comm
  intro i j
  rw [← dot_eq]; exact alphaV d i j

theorem sum_alpha (d : ℕ) (x : Vec d) : ∑ t, dot (α d t) x = height x := by
  have h := congrFun (decompV d x) (Fin.last d)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, V_last, mul_one] at h
  rw [height]; exact h.symm

theorem vec_ext {d : ℕ} (x y : Vec d) (h : ∀ t, dot (α d t) x = dot (α d t) y) : x = y := by
  rw [decompV d x, decompV d y]; simp only [h]


/-- cyclic gap -/
def gp (d : ℕ) (s m : Fin (d + 1)) : ℕ := if s = m then d + 1 else (m - s).val

/-- length of the cyclic interval -/
def Lf (d : ℕ) (S : Finset (Fin (d + 1))) (m : Fin (d + 1)) : ℕ :=
  (insert (d + 1) (S.image (fun s => gp d s m))).min' (insert_nonempty _ _)

/-- the cyclic interval -/
def Iv (d : ℕ) (S : Finset (Fin (d + 1))) (m : Fin (d + 1)) : Finset (Fin (d + 1)) :=
  univ.filter (fun t => (m - t).val < Lf d S m)

/-- rays of the cone -/
def raysOf (d : ℕ) (S : Finset (Fin (d + 1))) (m : Fin (d + 1)) : Vec d :=
  if m ∈ S then V d m else V d (m + 1) - V d m

/-- dual basis of the cone -/
def dualOf (d : ℕ) (S : Finset (Fin (d + 1))) (m : Fin (d + 1)) : Vec d :=
  if m ∈ S then ∑ t ∈ Iv d S m, α d t else -(∑ t ∈ Iv d S m, α d t)

theorem gp_le (d : ℕ) (s m : Fin (d + 1)) : gp d s m ≤ d + 1 := by
  unfold gp; split_ifs
  · exact le_rfl
  · exact (m - s).isLt.le

theorem gp_pos (d : ℕ) (s m : Fin (d + 1)) : 1 ≤ gp d s m := by
  unfold gp; split_ifs with h
  · omega
  · have : m - s ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have : (m - s).val ≠ 0 := fun h' => this (Fin.ext h')
    omega

theorem L_le (d : ℕ) (S : Finset (Fin (d + 1))) (m s : Fin (d + 1)) (hs : s ∈ S) :
    Lf d S m ≤ gp d s m :=
  min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ hs))

theorem L_pos (d : ℕ) (S : Finset (Fin (d + 1))) (m : Fin (d + 1)) : 1 ≤ Lf d S m := by
  apply le_min'
  intro y hy
  rw [mem_insert, mem_image] at hy
  rcases hy with rfl | ⟨s, _, rfl⟩
  · omega
  · exact gp_pos d s m

theorem L_att (d : ℕ) (S : Finset (Fin (d + 1))) (hS : S.Nonempty) (m : Fin (d + 1)) :
    ∃ p ∈ S, gp d p m = Lf d S m := by
  have h := min'_mem (insert (d + 1) (S.image (fun s => gp d s m))) (insert_nonempty _ _)
  rw [mem_insert, mem_image] at h
  rcases h with h | ⟨s, hs, h⟩
  · obtain ⟨s, hs⟩ := hS
    refine ⟨s, hs, ?_⟩
    have h1 := L_le d S m s hs
    have h2 := gp_le d s m
    unfold Lf at h1 ⊢
    omega
  · exact ⟨s, hs, h⟩

theorem mem_Iv (d : ℕ) (S : Finset (Fin (d + 1))) (m t : Fin (d + 1)) :
    t ∈ Iv d S m ↔ (m - t).val < Lf d S m := by
  simp [Iv]

theorem F0 (d : ℕ) (S : Finset (Fin (d + 1))) (m : Fin (d + 1)) : m ∈ Iv d S m := by
  rw [mem_Iv, sub_self]; have := L_pos d S m; simp; omega

theorem F1 (d : ℕ) (S : Finset (Fin (d + 1))) (i j : Fin (d + 1)) (hj : j ∈ S) (hji : j ≠ i) :
    j ∉ Iv d S i := by
  rw [mem_Iv]
  have := L_le d S i j hj
  unfold gp at this; rw [if_neg hji] at this
  omega

theorem F3 (d : ℕ) (S : Finset (Fin (d + 1))) (hS : S.Nonempty) (i j : Fin (d + 1)) (hj : j ∉ S)
    (hji : j ≠ i) : (j + 1 ∈ Iv d S i ↔ j ∈ Iv d S i) := by
  rw [mem_Iv, mem_Iv]
  have hne : i - j ≠ 0 := sub_ne_zero.2 (Ne.symm hji)
  have e1 : i - (j + 1) = (i - j) - 1 := sub_add_eq_sub_sub i j 1
  have e2 : ((i - j) - 1).val = (i - j).val - 1 := by
    rw [Fin.coe_sub_one, if_neg hne]
  rw [e1, e2]
  have hg : (i - j).val ≠ 0 := fun h' => hne (Fin.ext h')
  by_cases hL : (i - j).val = Lf d S i
  · exfalso
    obtain ⟨p, hp, hpL⟩ := L_att d S hS i
    unfold gp at hpL
    split_ifs at hpL with hpi
    · have := (i - j).isLt; omega
    · have : i - p = i - j := Fin.ext (by omega)
      have : p = j := sub_right_injective this
      exact hj (this ▸ hp)
  · omega

theorem F4 (d : ℕ) (S : Finset (Fin (d + 1))) (hS : S.Nonempty) (i : Fin (d + 1)) (hi : i ∉ S) :
    i + 1 ∉ Iv d S i := by
  rw [mem_Iv, sub_add_cancel_left, Fin.coe_neg_one]
  obtain ⟨p, hp, hpL⟩ := L_att d S hS i
  have hpi : p ≠ i := fun h => hi (h ▸ hp)
  unfold gp at hpL; rw [if_neg hpi] at hpL
  have := (i - p).isLt
  omega

theorem dot_alpha_rays (d : ℕ) (S : Finset (Fin (d + 1))) (t m : Fin (d + 1)) :
    dot (α d t) (raysOf d S m) =
      if m ∈ S then (if t = m then 1 else 0) else
        ((if t = m + 1 then 1 else 0) - (if t = m then 1 else 0)) := by
  unfold raysOf
  split_ifs <;> simp_all [dot_sub_right, alphaV]

theorem dot_Iv (d : ℕ) (S : Finset (Fin (d + 1))) (i j : Fin (d + 1)) :
    dot (∑ t ∈ Iv d S i, α d t) (V d j) = if j ∈ Iv d S i then 1 else 0 := by
  rw [dot_sum]
  simp only [alphaV, Finset.sum_ite_eq']

theorem dual_rays_lem (d : ℕ) (S : Finset (Fin (d + 1))) (hS : S.Nonempty) (i j : Fin (d + 1)) :
    dot (dualOf d S i) (raysOf d S j) = if i = j then 1 else 0 := by
  have key : dot (dualOf d S i) (raysOf d S j) =
      (if i ∈ S then 1 else -1) *
        (if j ∈ S then (if j ∈ Iv d S i then 1 else 0) else
          ((if j + 1 ∈ Iv d S i then 1 else 0) - (if j ∈ Iv d S i then 1 else 0))) := by
    unfold dualOf raysOf
    split_ifs <;> simp_all [dot_neg, dot_sub_right, dot_Iv]
  rw [key]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · by_cases hij : i = j
    · subst hij; simp [hi, F0]
    · simp [hi, hj, hij, F1 d S i j hj (Ne.symm hij)]
  · have hij : i ≠ j := fun h => hj (h ▸ hi)
    have hji : j ≠ i := Ne.symm hij
    have := F3 d S hS i j hj hji
    by_cases hm : j ∈ Iv d S i
    · simp [hi, hj, hij, hm, this.2 hm]
    · have hm2 : j + 1 ∉ Iv d S i := fun h => hm (this.1 h)
      simp [hi, hj, hij, hm, hm2]
  · have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [hi, hj, hij, F1 d S i j hj (Ne.symm hij)]
  · by_cases hij : i = j
    · subst hij; simp [hi, F0, F4 d S hS i hi]
    · have hji : j ≠ i := Ne.symm hij
      have := F3 d S hS i j hj hji
      by_cases hm : j ∈ Iv d S i
      · simp [hi, hj, hij, hm, this.2 hm]
      · have hm2 : j + 1 ∉ Iv d S i := fun h => hm (this.1 h)
        simp [hi, hj, hij, hm, hm2]

/-- the cone attached to a nonempty subset -/
def coneOf (d : ℕ) (S : {S : Finset (Fin (d + 1)) // S.Nonempty}) : UnimodularCone d where
  rays := raysOf d S.1
  dual := dualOf d S.1
  dual_rays := dual_rays_lem d S.1 S.2
  rays_dual := by
    intro k m
    rw [finSum_eq]
    apply dual_comm (fun i => dualOf d S.1 i) (fun i => raysOf d S.1 i)
    intro i j
    rw [← dot_eq]; exact dual_rays_lem d S.1 S.2 i j


theorem one_ne_zero_fin (d : ℕ) (hd : 1 ≤ d) : (1 : Fin (d + 1)) ≠ 0 := by
  rw [Ne, Fin.one_eq_zero_iff]; omega

theorem sub_one_ne (d : ℕ) (hd : 1 ≤ d) (t : Fin (d + 1)) : t - 1 ≠ t := by
  intro h
  rw [sub_eq_self] at h
  exact one_ne_zero_fin d hd h

/-- supersolutions -/
def SupP (d : ℕ) (a μ : Fin (d + 1) → ℤ) : Prop :=
  (∀ t, 0 ≤ μ t) ∧ ∀ t, μ (t - 1) - a t ≤ μ t

theorem supP_exists (d : ℕ) (a : Fin (d + 1) → ℤ) (ha : 0 ≤ ∑ t, a t) :
    ∃ μ, SupP d a μ := by
  let P : Fin (d + 1) → ℤ := fun t => ∑ s ∈ univ.filter (fun s => s ≤ t), a s
  let C : ℤ := ∑ s, |a s|
  refine ⟨fun t => C - P t, ?_, ?_⟩
  · intro t
    have h1 : P t ≤ ∑ s ∈ univ.filter (fun s => s ≤ t), |a s| :=
      sum_le_sum (fun s _ => le_abs_self (a s))
    have h2 : ∑ s ∈ univ.filter (fun s => s ≤ t), |a s| ≤ C :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun s _ _ => abs_nonneg _)
    show 0 ≤ C - P t
    linarith
  · intro t
    show C - P (t - 1) - a t ≤ C - P t
    by_cases ht : t = 0
    · subst ht
      have e1 : univ.filter (fun s : Fin (d + 1) => s ≤ 0) = {0} := by
        ext s; simp [nonpos_iff_eq_zero]
      have e2 : univ.filter (fun s : Fin (d + 1) => s ≤ 0 - 1) = univ := by
        ext s; simp only [mem_filter, mem_univ, true_and, iff_true]
        rw [zero_sub, Fin.le_iff_val_le_val, Fin.coe_neg_one]
        exact Nat.lt_succ_iff.1 s.isLt
      have : P 0 = a 0 := by simp only [P, e1, sum_singleton]
      have h2 : P (0 - 1) = ∑ s, a s := by simp only [P, e2]
      rw [this, h2]; linarith
    · have hv : ((t - 1 : Fin (d + 1)) : ℕ) = t.val - 1 := by
        rw [Fin.coe_sub_one, if_neg ht]
      have htv : t.val ≠ 0 := fun h => ht (Fin.ext h)
      have e : univ.filter (fun s => s ≤ t) = insert t (univ.filter (fun s => s ≤ t - 1)) := by
        ext s
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_iff_val_le_val, hv,
          Fin.ext_iff]
        omega
      have hn : t ∉ univ.filter (fun s => s ≤ t - 1) := by
        simp only [mem_filter, mem_univ, true_and, Fin.le_iff_val_le_val, hv]
        omega
      have : P t = a t + P (t - 1) := by
        show ∑ s ∈ univ.filter (fun s => s ≤ t), a s = _
        rw [e, sum_insert hn]
      rw [this]; linarith

theorem flow_exists (d : ℕ) (hd : 1 ≤ d) (a : Fin (d + 1) → ℤ) (ha : 0 ≤ ∑ t, a t) :
    ∃ μ : Fin (d + 1) → ℤ, (∀ t, 0 ≤ μ t) ∧ (∀ t, μ t = max 0 (μ (t - 1) - a t)) ∧
      ∃ s, μ s = 0 := by
  classical
  have hex : ∃ n : ℕ, ∃ μ, SupP d a μ ∧ ∑ t, μ t = (n : ℤ) := by
    obtain ⟨μ, hμ⟩ := supP_exists d a ha
    exact ⟨(∑ t, μ t).toNat, μ, hμ, (Int.toNat_of_nonneg (sum_nonneg (fun t _ => hμ.1 t))).symm⟩
  obtain ⟨μ, ⟨hμ0, hμ1⟩, hsum⟩ := Nat.find_spec hex
  have hmin : ∀ ν, SupP d a ν → (Nat.find hex : ℤ) ≤ ∑ t, ν t := by
    intro ν hν
    have hnn : 0 ≤ ∑ t, ν t := sum_nonneg (fun t _ => hν.1 t)
    have := Nat.find_min' hex ⟨ν, hν, (Int.toNat_of_nonneg hnn).symm⟩
    have h2 : ((∑ t, ν t).toNat : ℤ) = ∑ t, ν t := Int.toNat_of_nonneg hnn
    omega
  refine ⟨μ, hμ0, ?_, ?_⟩
  · intro t
    by_contra hne
    have hgt : max 0 (μ (t - 1) - a t) < μ t := by
      have := hμ1 t; have := hμ0 t
      exact lt_of_le_of_ne (max_le (hμ0 t) (hμ1 t)) (Ne.symm hne)
    let ν : Fin (d + 1) → ℤ := fun s => μ s - if s = t then 1 else 0
    have hν : SupP d a ν := by
      constructor
      · intro s
        show 0 ≤ μ s - if s = t then 1 else 0
        split_ifs with h
        · subst h; have := le_max_left 0 (μ (s - 1) - a s); linarith
        · linarith [hμ0 s]
      · intro s
        show μ (s - 1) - (if s - 1 = t then 1 else 0) - a s ≤ μ s - if s = t then 1 else 0
        by_cases h : s = t
        · subst h
          rw [if_neg (sub_one_ne d hd s), if_pos rfl]
          have := le_max_right 0 (μ (s - 1) - a s)
          linarith
        · rw [if_neg h]
          have := hμ1 s
          split_ifs <;> linarith
    have := hmin ν hν
    have hs : ∑ s, ν s = ∑ s, μ s - 1 := by
      simp only [ν, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
    linarith
  · by_contra hne
    push Not at hne
    let ν : Fin (d + 1) → ℤ := fun s => μ s - 1
    have hν : SupP d a ν := by
      constructor
      · intro s
        show 0 ≤ μ s - 1
        have := hμ0 s; have := hne s; omega
      · intro s
        show μ (s - 1) - 1 - a s ≤ μ s - 1
        linarith [hμ1 s]
    have := hmin ν hν
    have hs : ∑ s, ν s = ∑ s, μ s - (d + 1) := by
      simp only [ν, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; ring
    linarith

theorem coord (d : ℕ) (S : Finset (Fin (d + 1))) (c : Fin (d + 1) → ℤ) (t : Fin (d + 1)) :
    dot (α d t) (∑ m, c m • raysOf d S m) =
      (if t ∈ S then c t else -c t) + (if t - 1 ∈ S then 0 else c (t - 1)) := by
  rw [dot_sum_right]
  simp only [dot_alpha_rays]
  have e : ∀ m : Fin (d + 1), (t = m + 1) ↔ (m = t - 1) := by
    intro m; constructor
    · intro h; rw [h, add_sub_cancel_right]
    · intro h; rw [h, sub_add_cancel]
  have pw : ∀ m, c m * (if m ∈ S then (if t = m then (1 : ℤ) else 0) else
        ((if t = m + 1 then 1 else 0) - (if t = m then 1 else 0))) =
      (if m = t then (if t ∈ S then c t else -c t) else 0) +
        (if m = t - 1 then (if t - 1 ∈ S then 0 else c (t - 1)) else 0) := by
    intro m
    simp only [e m]
    by_cases h1 : m = t
    · subst h1
      by_cases h2 : m = m - 1
      · rw [← h2]; by_cases hm : m ∈ S <;> simp [hm]
      · by_cases hm : m ∈ S <;> simp [hm, h2]
    · have h1' : ¬ t = m := fun h => h1 h.symm
      by_cases h2 : m = t - 1
      · subst h2
        have hd0 : ¬ d = 0 := by intro hd; subst hd; exact h1 (Fin.ext (by omega))
        by_cases hm : t - 1 ∈ S <;> simp [hm, h1', hd0]
      · by_cases hm : m ∈ S <;> simp [hm, h1, h1', h2]
  rw [sum_congr rfl (fun m _ => pw m), sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp

theorem coeff_lem (d : ℕ) (S : Finset (Fin (d + 1))) (hS : S.Nonempty) (c : Fin (d + 1) → ℤ)
    (i : Fin (d + 1)) : dot (dualOf d S i) (∑ m, c m • raysOf d S m) = c i := by
  rw [dot_sum_right]
  simp only [dual_rays_lem d S hS, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]

/-- the fan -/
noncomputable def fan (d : ℕ) : List (UnimodularCone d) :=
  (univ : Finset {S : Finset (Fin (d + 1)) // S.Nonempty}).toList.map (coneOf d)

theorem mem_fan (d : ℕ) (σ : UnimodularCone d) (h : σ ∈ fan d) :
    ∃ S : {S : Finset (Fin (d + 1)) // S.Nonempty}, σ = coneOf d S := by
  unfold fan at h
  rw [List.mem_map] at h
  obtain ⟨S, _, hS⟩ := h
  exact ⟨S, hS.symm⟩

theorem cone_mem_fan (d : ℕ) (S : {S : Finset (Fin (d + 1)) // S.Nonempty}) : coneOf d S ∈ fan d := by
  unfold fan
  rw [List.mem_map]
  exact ⟨S, mem_toList.2 (mem_univ _), rfl⟩

theorem complete (d : ℕ) (hd : 1 ≤ d) : FanComplete d (fan d) := by
  intro x hx
  let a : Fin (d + 1) → ℤ := fun t => dot (α d t) x
  have ha : 0 ≤ ∑ t, a t := by rw [sum_alpha]; exact hx
  obtain ⟨μ, hμ0, hμeq, s, hs⟩ := flow_exists d hd a ha
  let S : Finset (Fin (d + 1)) := univ.filter (fun t => μ t = 0)
  have hS : S.Nonempty := ⟨s, by simp [S, hs]⟩
  let lam : Fin (d + 1) → ℤ := fun t => a t - μ (t - 1) + μ t
  let c : Fin (d + 1) → ℤ := fun m => if m ∈ S then lam m else μ m
  have hmS : ∀ t, t ∈ S ↔ μ t = 0 := fun t => by simp [S]
  have key : ∑ m, c m • raysOf d S m = x := by
    apply vec_ext
    intro t
    rw [coord]
    have e2 : (if t - 1 ∈ S then 0 else c (t - 1)) = μ (t - 1) := by
      split_ifs with h
      · exact ((hmS _).1 h).symm
      · simp only [c, if_neg h]
    rw [e2]
    show _ = a t
    by_cases ht : t ∈ S
    · simp only [c, if_pos ht, lam, (hmS t).1 ht]; ring
    · simp only [c, if_neg ht]
      have hne : μ t ≠ 0 := fun h => ht ((hmS t).2 h)
      have := hμeq t
      have h0 := hμ0 t
      have : μ t = μ (t - 1) - a t := by
        rcases le_total 0 (μ (t - 1) - a t) with h | h
        · rw [max_eq_right h] at this; exact this
        · rw [max_eq_left h] at this; exact absurd this hne
      linarith
  refine ⟨coneOf d ⟨S, hS⟩, cone_mem_fan d _, ?_⟩
  intro i
  show 0 ≤ dot (dualOf d S i) x
  rw [← key, coeff_lem d S hS]
  by_cases hi : i ∈ S
  · simp only [c, if_pos hi, lam]
    have h1 := hμeq i
    rw [(hmS i).1 hi] at h1 ⊢
    have := le_max_right 0 (μ (i - 1) - a i)
    linarith
  · simp only [c, if_neg hi]; exact hμ0 i


theorem uniq_half (d : ℕ) (S : Finset (Fin (d + 1))) (hS : S.Nonempty)
    (l1 m1 l2 m2 : Fin (d + 1) → ℤ) (hl2 : ∀ t, 0 ≤ l2 t) (hm2 : ∀ t, 0 ≤ m2 t)
    (hl1 : ∀ t, t ∉ S → l1 t = 0) (hm1 : ∀ t, t ∈ S → m1 t = 0)
    (h : ∀ t, l1 t + m1 (t - 1) - m1 t = l2 t + m2 (t - 1) - m2 t) : ∀ t, m1 t ≤ m2 t := by
  let f : Fin (d + 1) → ℤ := fun t => max (m1 t - m2 t) 0
  have hf : ∀ t, f t ≤ f (t - 1) := by
    intro t
    show max (m1 t - m2 t) 0 ≤ max (m1 (t - 1) - m2 (t - 1)) 0
    by_cases hpos : 0 < m1 t - m2 t
    · have htS : t ∉ S := by
        intro ht; rw [hm1 t ht] at hpos; linarith [hm2 t]
      have := h t
      rw [hl1 t htS] at this
      have := hl2 t
      rw [max_eq_left hpos.le]
      exact le_trans (by linarith) (le_max_left _ _)
    · rw [max_eq_right (by linarith)]
      exact le_max_right _ _
  have hsum : ∑ t, f t = ∑ t, f (t - 1) :=
    (Equiv.sum_comp (Equiv.subRight (1 : Fin (d + 1))) f).symm
  have heq : ∀ t, f t = f (t - 1) := by
    have := (Finset.sum_eq_sum_iff_of_le (fun t _ => hf t)).1 hsum
    exact fun t => this t (mem_univ _)
  obtain ⟨s, hs⟩ := hS
  have hfs : f s = 0 := by
    show max (m1 s - m2 s) 0 = 0
    rw [hm1 s hs]; have := hm2 s
    exact max_eq_right (by linarith)
  have hconst : ∀ n : ℕ, ∀ t, (s - t).val = n → f t = f s := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have : s - t = 0 := Fin.ext ht
      rw [sub_eq_zero] at this; rw [this]
    | succ n ih =>
      intro t ht
      have hne : s - t ≠ 0 := fun h => by rw [h] at ht; simp at ht
      have e1 : s - (t + 1) = (s - t) - 1 := sub_add_eq_sub_sub s t 1
      have e2 : (s - (t + 1)).val = n := by
        rw [e1, Fin.coe_sub_one, if_neg hne, ht]; rfl
      rw [← ih (t + 1) e2, heq (t + 1), add_sub_cancel_right]
  intro t
  have : f t = 0 := by rw [hconst _ t rfl, hfs]
  have h3 : m1 t - m2 t ≤ f t := le_max_left _ _
  linarith

theorem decomp_cone (d : ℕ) (S : Finset (Fin (d + 1))) (hS : S.Nonempty) (x : Vec d) :
    x = ∑ m, (dot (dualOf d S m) x) • raysOf d S m := by
  apply decomp_gen
  apply dual_comm (fun i => dualOf d S i) (fun i => raysOf d S i)
  intro i j
  rw [← dot_eq]; exact dual_rays_lem d S hS i j

theorem a_formula (d : ℕ) (S : Finset (Fin (d + 1))) (hS : S.Nonempty) (x : Vec d) (t : Fin (d + 1)) :
    dot (α d t) x =
      (if t ∈ S then dot (dualOf d S t) x else 0) +
        (if t - 1 ∈ S then 0 else dot (dualOf d S (t - 1)) x) -
          (if t ∈ S then 0 else dot (dualOf d S t) x) := by
  conv_lhs => rw [decomp_cone d S hS x]
  rw [coord]
  split_ifs <;> ring

theorem compat (d : ℕ) : FanCompatible d (fan d) := by
  intro σ1 h1 σ2 h2 x hx1 hx2 i hi
  obtain ⟨⟨S, hS⟩, rfl⟩ := mem_fan d σ1 h1
  obtain ⟨⟨T, hT⟩, rfl⟩ := mem_fan d σ2 h2
  change ∀ i, 0 ≤ dot (dualOf d S i) x at hx1
  change ∀ i, 0 ≤ dot (dualOf d T i) x at hx2
  change 0 < dot (dualOf d S i) x at hi
  change ∃ j, raysOf d T j = raysOf d S i ∧ dot (dualOf d T j) x = dot (dualOf d S i) x
  let l1 : Fin (d + 1) → ℤ := fun t => if t ∈ S then dot (dualOf d S t) x else 0
  let m1 : Fin (d + 1) → ℤ := fun t => if t ∈ S then 0 else dot (dualOf d S t) x
  let l2 : Fin (d + 1) → ℤ := fun t => if t ∈ T then dot (dualOf d T t) x else 0
  let m2 : Fin (d + 1) → ℤ := fun t => if t ∈ T then 0 else dot (dualOf d T t) x
  have nl1 : ∀ t, 0 ≤ l1 t := fun t => by simp only [l1]; split_ifs; exact hx1 t; exact le_rfl
  have nm1 : ∀ t, 0 ≤ m1 t := fun t => by simp only [m1]; split_ifs; exact le_rfl; exact hx1 t
  have nl2 : ∀ t, 0 ≤ l2 t := fun t => by simp only [l2]; split_ifs; exact hx2 t; exact le_rfl
  have nm2 : ∀ t, 0 ≤ m2 t := fun t => by simp only [m2]; split_ifs; exact le_rfl; exact hx2 t
  have zl1 : ∀ t, t ∉ S → l1 t = 0 := fun t ht => by simp only [l1, if_neg ht]
  have zm1 : ∀ t, t ∈ S → m1 t = 0 := fun t ht => by simp only [m1, if_pos ht]
  have zl2 : ∀ t, t ∉ T → l2 t = 0 := fun t ht => by simp only [l2, if_neg ht]
  have zm2 : ∀ t, t ∈ T → m2 t = 0 := fun t ht => by simp only [m2, if_pos ht]
  have hrel : ∀ t, l1 t + m1 (t - 1) - m1 t = l2 t + m2 (t - 1) - m2 t := by
    intro t
    have e1 := a_formula d S hS x t
    have e2 := a_formula d T hT x t
    simp only [l1, m1, l2, m2]
    rw [← e1, ← e2]
  have hm12 := uniq_half d S hS l1 m1 l2 m2 nl2 nm2 zl1 zm1 hrel
  have hm21 := uniq_half d T hT l2 m2 l1 m1 nl1 nm1 zl2 zm2 (fun t => (hrel t).symm)
  have hm : ∀ t, m1 t = m2 t := fun t => le_antisymm (hm12 t) (hm21 t)
  have hl : ∀ t, l1 t = l2 t := by
    intro t; have := hrel t; rw [hm t, hm (t - 1)] at this; linarith
  refine ⟨i, ?_, ?_⟩
  · by_cases hiS : i ∈ S
    · have hpos : 0 < l1 i := by simp only [l1, if_pos hiS]; exact hi
      have hiT : i ∈ T := by
        by_contra hiT; rw [hl i, zl2 i hiT] at hpos; exact lt_irrefl _ hpos
      simp only [raysOf, if_pos hiS, if_pos hiT]
    · have hpos : 0 < m1 i := by simp only [m1, if_neg hiS]; exact hi
      have hiT : i ∉ T := by
        intro hiT; rw [hm i, zm2 i hiT] at hpos; exact lt_irrefl _ hpos
      simp only [raysOf, if_neg hiS, if_neg hiT]
  · by_cases hiS : i ∈ S
    · have hpos : 0 < l1 i := by simp only [l1, if_pos hiS]; exact hi
      have hiT : i ∈ T := by
        by_contra hiT; rw [hl i, zl2 i hiT] at hpos; exact lt_irrefl _ hpos
      have := hl i
      simp only [l1, l2, if_pos hiS, if_pos hiT] at this
      exact this.symm
    · have hpos : 0 < m1 i := by simp only [m1, if_neg hiS]; exact hi
      have hiT : i ∉ T := by
        intro hiT; rw [hm i, zm2 i hiT] at hpos; exact lt_irrefl _ hpos
      have := hm i
      simp only [m1, m2, if_neg hiS, if_neg hiT] at this
      exact this.symm

theorem height_V (d : ℕ) (s : Fin (d + 1)) : height (V d s) = 1 := V_last d s

theorem height_sub (d : ℕ) (s : Fin (d + 1)) : height (V d (s + 1) - V d s) = 0 := by
  show V d (s + 1) (Fin.last d) - V d s (Fin.last d) = 0
  rw [V_last, V_last]; ring

theorem height_rays (d : ℕ) (S : Finset (Fin (d + 1))) (i : Fin (d + 1)) :
    height (raysOf d S i) = if i ∈ S then 1 else 0 := by
  unfold raysOf; split_ifs
  · exact height_V d i
  · exact height_sub d i

theorem semistable (d : ℕ) (S : {S : Finset (Fin (d + 1)) // S.Nonempty}) :
    ConeSemistable d (coneOf d S) := by
  constructor
  · intro i
    show height (raysOf d S.1 i) = 0 ∨ height (raysOf d S.1 i) = 1
    rw [height_rays]; split_ifs <;> simp
  · obtain ⟨s, hs⟩ := S.2
    exact ⟨s, by show height (raysOf d S.1 s) = 1; rw [height_rays, if_pos hs]⟩

theorem snc_of_semistable (d : ℕ) (σ : UnimodularCone d) (h : ConeSemistable d σ) :
    ChartEqIsSNC d σ := by
  intro k
  rw [finSum_eq]
  have := σ.rays_dual (Fin.last d) k
  rw [finSum_eq] at this
  have pw : ∀ i, (if height (σ.rays i) = 1 then σ.dual i k else 0) =
      σ.rays i (Fin.last d) * σ.dual i k := by
    intro i
    have hh : height (σ.rays i) = σ.rays i (Fin.last d) := rfl
    rcases h.1 i with h0 | h1
    · rw [if_neg (by rw [h0]; norm_num), ← hh, h0, zero_mul]
    · rw [if_pos h1, ← hh, h1, one_mul]
  rw [sum_congr rfl (fun i _ => pw i), this]
  unfold heightDual
  by_cases hk : k.val = d
  · rw [if_pos hk, if_pos (Fin.ext (by simp [hk]))]
  · rw [if_neg hk, if_neg (fun h => hk (by rw [← h]; simp))]

theorem std_in (d : ℕ) : ∃ σ ∈ fan d, σ.rays = standardURays d := by
  refine ⟨coneOf d ⟨univ, univ_nonempty⟩, cone_mem_fan d _, ?_⟩
  funext m
  show raysOf d univ m = standardURays d m
  simp [raysOf, V]

theorem part2 (d : ℕ) (hd : 1 ≤ d) :
    ∃ fan : List (UnimodularCone d),
        (∀ σ ∈ fan, ConeSemistable d σ) ∧
        (∀ σ ∈ fan, ChartEqIsSNC d σ) ∧
        FanComplete d fan ∧
        FanCompatible d fan ∧
        (∃ σ ∈ fan, σ.rays = standardURays d) := by
  have hss : ∀ σ ∈ fan d, ConeSemistable d σ := by
    intro σ h; obtain ⟨S, rfl⟩ := mem_fan d σ h; exact semistable d S
  exact ⟨fan d, hss, fun σ h => snc_of_semistable d σ (hss σ h), complete d hd, compat d, std_in d⟩


theorem part1 : ¬ InMaxIdealSq (naiveHomogChart 1) ∧
    ∀ d : Nat, 2 ≤ d → InMaxIdealSq (naiveHomogChart d) := by
  constructor
  · intro h
    have := h _ List.mem_cons_self (by norm_num)
    revert this
    unfold totalDeg
    rw [finSumNat_eq, Fin.sum_univ_three]
    simp
  · intro d hd t ht hc
    simp only [naiveHomogChart, List.mem_cons, List.not_mem_nil, or_false] at ht
    unfold totalDeg
    rw [finSumNat_eq]
    rcases ht with rfl | rfl
    · simp only
      rw [Fin.sum_univ_eq_sum_range (fun i => if i < d then 1 else 0) (d + 2)]
      have hsub : range 2 ⊆ range (d + 2) := range_subset_range.2 (by omega)
      have := sum_le_sum_of_subset (f := fun i => if i < d then 1 else 0) hsub
      have h2 : ∑ i ∈ range 2, (if i < d then 1 else 0) = 2 := by
        rw [sum_range_succ, sum_range_succ, sum_range_zero, if_pos (by omega), if_pos (by omega)]
      omega
    · simp only
      have := single_le_sum (f := fun i : Fin (d + 2) =>
          if i.val = d then d + 1 else if i.val = d + 1 then 1 else 0)
        (fun i _ => Nat.zero_le _) (mem_univ ⟨d, by omega⟩)
      simp only [if_true] at this
      omega

theorem part3 :
    (∃ fan2 : List (UnimodularCone 2),
      fan2.length = 7 ∧
      (∀ σ ∈ fan2, ConeSemistable 2 σ) ∧
      (∀ σ ∈ fan2, ChartEqIsSNC 2 σ) ∧
      FanComplete 2 fan2 ∧
      FanCompatible 2 fan2 ∧
      (∃ σ ∈ fan2, σ.rays = standardURays 2) ∧
      (∀ σ ∈ fan2, ∀ i : Fin 3, height (σ.rays i) = 1 →
        σ.rays i = e0 2 ∨
        σ.rays i = ePos 2 ⟨0, by decide⟩ ∨
        σ.rays i = ePos 2 ⟨1, by decide⟩) ∧
      (∀ σ ∈ fan2, (∀ i : Fin 3, height (σ.rays i) = 1) →
        ∀ i : Fin 3, ∃ j : Fin 3, σ.rays i = standardURays 2 j)) := by
  have hss : ∀ σ ∈ fan 2, ConeSemistable 2 σ := by
    intro σ h; obtain ⟨S, rfl⟩ := mem_fan 2 σ h; exact semistable 2 S
  refine ⟨fan 2, ?_, hss, fun σ h => snc_of_semistable 2 σ (hss σ h), complete 2 (by norm_num),
    compat 2, std_in 2, ?_, ?_⟩
  · rw [fan, List.length_map, length_toList, card_univ]
    decide
  · intro σ h i hi
    obtain ⟨S, rfl⟩ := mem_fan 2 σ h
    change height (raysOf 2 S.1 i) = 1 at hi
    change raysOf 2 S.1 i = e0 2 ∨ raysOf 2 S.1 i = ePos 2 ⟨0, by decide⟩ ∨
      raysOf 2 S.1 i = ePos 2 ⟨1, by decide⟩
    rw [height_rays] at hi
    by_cases hiS : i ∈ S.1
    · simp only [raysOf, if_pos hiS, V]
      fin_cases i
      · right; left; rfl
      · right; right; rfl
      · left; rfl
    · rw [if_neg hiS] at hi; exact absurd hi (by norm_num)
  · intro σ h hall i
    obtain ⟨S, rfl⟩ := mem_fan 2 σ h
    have hi := hall i
    change height (raysOf 2 S.1 i) = 1 at hi
    rw [height_rays] at hi
    by_cases hiS : i ∈ S.1
    · exact ⟨i, by show raysOf 2 S.1 i = _; simp only [raysOf, if_pos hiS, V]⟩
    · rw [if_neg hiS] at hi; exact absurd hi (by norm_num)

end OMA.X261656

theorem OMA.solution : type_of% @OMA.S_mo_261656.main :=
  ⟨OMA.X261656.part1, OMA.X261656.part2, OMA.X261656.part3⟩

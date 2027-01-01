import OMAStatements.S_oeis_a208428_c2
import Mathlib

-- The former edition's proof of the generating-function conjuncts (from the site), copied with
-- credit; only its namespace opening is adapted.
open OMA.S_oeis_a208428_c2 PowerSeries
namespace KnightColors

def ready (b : Boundary) : Bool := b.seenOne && b.previous.isSome

-- A knight edge has already forced the introduction of color 1 by row three.
lemma first : (boundaries 2).all ready = true := by decide +kernel

lemma stable (b : Boundary) (h : ready b=true) (s : Boundary) (hs : s ∈ extend b) :
    ready s=true := by
  have seen := (Bool.and_eq_true_iff.mp h).1
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hs
  simp [ready,seen]

lemma allReady (n : ℕ) : ∀ b ∈ boundaries (n+2), ready b=true := by
  induction n with
  | zero => exact List.all_eq_true.mp first
  | succ n ih =>
    intro b hb
    obtain ⟨old,h₁,h₂⟩ := List.mem_flatMap.mp hb
    exact stable old (ih old h₁) b h₂

-- Each new cell may use either of the two colors which differ from its
-- knight neighbor. The two choices in a row are independent.
lemma four : ∀ (old cur : Row), (extend ⟨some old,cur,true⟩).length=4 := by decide +kernel

lemma degree (b : Boundary) (h : ready b=true) : (extend b).length=4 := by
  rcases b with ⟨old,cur,seen⟩
  cases old with
  | none => simp [ready] at h
  | some r =>
    cases seen with
    | false => simp [ready] at h
    | true => exact four r cur

lemma countNext (bs : List Boundary) (h : ∀ b ∈ bs, ready b=true) :
    (bs.flatMap extend).length=4*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,
      degree b (h b (by simp)),ih (fun v hv => h v (.tail _ hv))]
    omega

lemma rec (n : ℕ) : a (n+4)=4*a (n+3) := countNext _ (allReady n)

lemma initial : a 0=0 ∧ a 1=2 ∧ a 2=14 ∧ a 3=54 := by decide +kernel

lemma formula (n : ℕ) : a (n+3)=27*2^(2*n+1) := by
  induction n with
  | zero => exact initial.2.2.2
  | succ n ih =>
    rw [rec n,ih,show 2*(n+1)+1=(2*n+1)+2 by omega,pow_add]
    ring

lemma series : (1-4*X)*(PowerSeries.mk (fun n => (a n : ℚ))) =
    2*X*(1+3*X-X^2) := by
  let F := PowerSeries.mk (fun n => (a n : ℚ))
  have h : F-C (4:ℚ)*(F*X)=C (2:ℚ)*X+C (6:ℚ)*X^2-C (2:ℚ)*X^3 := by
    ext k
    by_cases hk : k ≤ 3
    · obtain ⟨z,o,t,th⟩ := initial
      interval_cases k <;> norm_num [F,coeff_C_mul,coeff_succ_mul_X,coeff_X,coeff_X_pow,
        coeff_zero_eq_constantCoeff,z,o,t,th]
    · obtain ⟨j,rfl⟩ : ∃ j, k=j+4 := ⟨k-4,by omega⟩
      have hr : (a (j+4):ℚ)=4*(a (j+3):ℚ) := by exact_mod_cast rec j
      simp [F,coeff_C_mul,coeff_succ_mul_X,coeff_X_pow,hr]
  change (1-4*X)*F=_
  simp only [map_ofNat] at h
  linear_combination h

end KnightColors

/-! Own part (@pankajarm): the arrays of the entry are counted by the former edition's program.
Appending a row `v` to an admissible array `A` keeps it admissible exactly when the program's
boundary of `A` allows the row `(v 0, v 1)`, and the new boundary is the program's successor, so
a weighted count of the admissible arrays of n + 1 rows equals the weighted sum over
`boundaries n`. -/

open scoped Classical

namespace OMA.P208428
open OMA.S_oeis_a208428_c2

abbrev Arr (m : ℕ) := Fin m → Fin 2 → Fin 3

def Valid {m : ℕ} (A : Arr m) : Prop := NewInOrder A ∧ KnightFree A

def rowOf (v : Fin 2 → Fin 3) : Row := (v 0, v 1)

def Seen {m : ℕ} (A : Arr m) : Prop := ∃ i j, A i j = 1

noncomputable def bd {m : ℕ} (A : Arr (m + 1)) : Boundary :=
  ⟨if h : m = 0 then none else some (rowOf (A ⟨m - 1, by omega⟩)), rowOf (A (Fin.last m)),
    decide (Seen A)⟩

def Cond {m : ℕ} (A : Arr m) (v : Fin 2 → Fin 3) : Prop :=
  (m = 0 → v 0 = 0) ∧ (v 0 = 2 → Seen A) ∧ (v 1 = 2 → v 0 = 1 ∨ Seen A) ∧
    ∀ i : Fin m, (i : ℕ) + 2 = m → v 0 ≠ A i 1 ∧ v 1 ≠ A i 0

def sn {m : ℕ} (A : Arr m) (v : Fin 2 → Fin 3) : Arr (m + 1) :=
  Fin.snoc (α := fun _ => Fin 2 → Fin 3) A v

@[simp] lemma sn_cs {m : ℕ} (A : Arr m) v (i : Fin m) : sn A v i.castSucc = A i := by
  simp [sn]

@[simp] lemma sn_last {m : ℕ} (A : Arr m) v : sn A v (Fin.last m) = v := by
  simp [sn]

lemma succ_iff : ∀ x y : Fin 3, ((x : ℕ) + 1 = y) ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) := by
  decide

lemma ne0 : ∀ x : Fin 3, x ≠ 0 ↔ x = 1 ∨ x = 2 := by decide

lemma cs_of_lt {m : ℕ} (i : Fin (m + 1)) (h : (i : ℕ) < m) : ∃ k : Fin m, i = k.castSucc :=
  ⟨⟨i, h⟩, Fin.ext rfl⟩

lemma zero_of {m : ℕ} (A : Arr m) (hA : NewInOrder A) (h : 0 < m) : A ⟨0, h⟩ 0 = 0 := by
  by_contra hne
  obtain ⟨i', j', hlt, -⟩ := hA ⟨0, h⟩ 0 hne
  simp at hlt

lemma knight_sn {m : ℕ} (A : Arr m) v :
    KnightFree (sn A v) ↔ KnightFree A ∧ ∀ i : Fin m, (i : ℕ) + 2 = m → v 0 ≠ A i 1 ∧ v 1 ≠ A i 0 := by
  constructor
  · intro h
    refine ⟨fun i i' j j' hi hj => ?_, fun i hi => ⟨?_, ?_⟩⟩
    · have := h i.castSucc i'.castSucc j j' (by simp [hi]) hj
      simpa using this
    · have := h i.castSucc (Fin.last m) 1 0 (by simp; omega) (by decide)
      simpa using this.symm
    · have := h i.castSucc (Fin.last m) 0 1 (by simp; omega) (by decide)
      simpa using this.symm
  · rintro ⟨h1, h2⟩ i i' j j' hi hj
    obtain ⟨k, rfl⟩ := cs_of_lt i (by omega)
    rcases Fin.eq_castSucc_or_eq_last i' with ⟨k', rfl⟩ | rfl
    · simpa using h1 k k' j j' (by simpa using hi) hj
    · simp only [Fin.val_last, Fin.val_castSucc] at hi
      obtain ⟨a1, a2⟩ := h2 k (by omega)
      simp only [sn_cs, sn_last]
      fin_cases j <;> fin_cases j' <;> simp_all [eq_comm]

lemma rgs_sn {m : ℕ} (A : Arr m) v :
    NewInOrder (sn A v) ↔ NewInOrder A ∧ (m = 0 → v 0 = 0) ∧ (v 0 = 2 → Seen A) ∧
      (v 1 = 2 → v 0 = 1 ∨ Seen A) := by
  constructor
  · intro H
    refine ⟨fun i j h => ?_, fun hm => ?_, fun h2 => ?_, fun h2 => ?_⟩
    · obtain ⟨i', j', hlt, heq⟩ := H i.castSucc j (by simpa using h)
      rcases Fin.eq_castSucc_or_eq_last i' with ⟨k, rfl⟩ | rfl
      · exact ⟨k, j', by simpa using hlt, by simpa using heq⟩
      · simp at hlt; omega
    · subst hm
      by_contra hne
      obtain ⟨i', j', hlt, -⟩ := H (Fin.last 0) 0 (by rw [sn_last]; exact hne)
      simp at hlt
    · obtain ⟨i', j', hlt, heq⟩ := H (Fin.last m) 0 (by simp [h2])
      rcases Fin.eq_castSucc_or_eq_last i' with ⟨k, rfl⟩ | rfl
      · refine ⟨k, j', ?_⟩
        simp only [sn_cs, sn_last, h2] at heq
        rw [succ_iff] at heq; simp at heq; exact heq
      · simp at hlt
    · obtain ⟨i', j', hlt, heq⟩ := H (Fin.last m) 1 (by simp [h2])
      rcases Fin.eq_castSucc_or_eq_last i' with ⟨k, rfl⟩ | rfl
      · refine Or.inr ⟨k, j', ?_⟩
        simp only [sn_cs, sn_last, h2] at heq
        rw [succ_iff] at heq; simp at heq; exact heq
      · left
        have hj : j' = 0 := by
          simp at hlt; ext; simp; omega
        subst hj
        simp only [sn_last, h2] at heq
        rw [succ_iff] at heq; simp at heq; exact heq
  · rintro ⟨H, hm, h2, h3⟩ i j h
    rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
    · obtain ⟨i', j', hlt, heq⟩ := H k j (by simpa using h)
      exact ⟨i'.castSucc, j', by simpa using hlt, by simpa using heq⟩
    · -- a cell holding 0 before position 2 m + j
      have zero_before : ∀ (jj : Fin 2), (m = 0 → jj = 1 ∧ v 0 = 0) →
          ∃ (i' : Fin (m + 1)) (j' : Fin 2), 2 * (i' : ℕ) + j' < 2 * m + jj ∧
            sn A v i' j' = 0 := by
        intro jj hjj
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · obtain ⟨rfl, hv⟩ := hjj h0
          subst h0
          exact ⟨Fin.last 0, 0, by simp, by rw [sn_last]; exact hv⟩
        · refine ⟨(⟨0, h0⟩ : Fin m).castSucc, 0, by simp; omega, ?_⟩
          rw [sn_cs]; exact zero_of A H h0
      have one_before : ∀ (jj : Fin 2), Seen A →
          ∃ (i' : Fin (m + 1)) (j' : Fin 2), 2 * (i' : ℕ) + j' < 2 * m + jj ∧
            sn A v i' j' = 1 := by
        rintro jj ⟨k, j', hk⟩
        refine ⟨k.castSucc, j', ?_, by simpa using hk⟩
        have := k.isLt; have := j'.isLt; simp; omega
      simp only [sn_last, Fin.val_last] at h ⊢
      rcases (ne0 _).mp h with h1 | h1
      · obtain ⟨i', j', hlt, h0⟩ : ∃ (i' : Fin (m + 1)) (j' : Fin 2), 2 * (i' : ℕ) + j' < 2 * m + j ∧
            sn A v i' j' = 0 := by
          fin_cases j
          · apply zero_before 0
            intro hm0; exact absurd (hm hm0) (by simp at h1; simp [h1])
          · by_cases hv : v 0 = 0
            · exact ⟨Fin.last m, 0, by simp, by simpa using hv⟩
            · apply zero_before 1
              intro hm0; exact absurd (hm hm0) hv
        exact ⟨i', j', hlt, by rw [h0, h1]; rfl⟩
      · obtain ⟨i', j', hlt, h0⟩ : ∃ (i' : Fin (m + 1)) (j' : Fin 2), 2 * (i' : ℕ) + j' < 2 * m + j ∧
            sn A v i' j' = 1 := by
          fin_cases j
          · exact one_before 0 (h2 h1)
          · rcases h3 h1 with hv | hs
            · exact ⟨Fin.last m, 0, by simp, by simpa using hv⟩
            · exact one_before 1 hs
        exact ⟨i', j', hlt, by rw [h0, h1]; rfl⟩

lemma valid_sn {m : ℕ} (A : Arr m) v : Valid (sn A v) ↔ Valid A ∧ Cond A v := by
  unfold Valid Cond
  rw [rgs_sn, knight_sn]
  tauto

lemma seen_sn {m : ℕ} (A : Arr m) v : Seen (sn A v) ↔ Seen A ∨ v 0 = 1 ∨ v 1 = 1 := by
  unfold Seen
  rw [Fin.exists_fin_succ']
  simp [Fin.exists_fin_two]

lemma bd_sn {m : ℕ} (A : Arr (m + 1)) v :
    bd (sn A v) = ⟨some (bd A).current, rowOf v,
      (bd A).seenOne || (rowOf v).1 == 1 || (rowOf v).2 == 1⟩ := by
  have hm : (⟨m + 1 - 1, by omega⟩ : Fin (m + 2)) = (Fin.last m).castSucc := Fin.ext (by simp)
  simp only [bd, dif_neg (Nat.succ_ne_zero m), hm, sn_cs, sn_last, Boundary.mk.injEq, true_and]
  rw [Bool.eq_iff_iff]
  simp [seen_sn, rowOf, or_assoc]

lemma cond_iff {m : ℕ} (A : Arr (m + 1)) v : Cond A v ↔ allowed (bd A) (rowOf v) = true := by
  unfold Cond allowed
  rcases m with _ | k
  · simp [bd, rowOf]
    tauto
  · have hk : ∀ i : Fin (k + 2), (i : ℕ) + 2 = k + 1 + 1 ↔ i = ⟨k, by omega⟩ := fun i => by
      constructor
      · intro h; ext; simp; omega
      · rintro rfl; simp
    simp only [bd, dif_neg (Nat.succ_ne_zero k), hk, forall_eq]
    simp [rowOf]
    tauto

lemma sum_sn {m : ℕ} (f : Arr (m + 1) → ℕ) :
    ∑ A' ∈ Finset.univ.filter (fun A' : Arr (m + 1) => Valid A'), f A' =
      ∑ A ∈ Finset.univ.filter (fun A : Arr m => Valid A),
        ∑ v ∈ Finset.univ.filter (fun v => Cond A v), f (sn A v) := by
  let e : Arr m × (Fin 2 → Fin 3) ≃ Arr (m + 1) :=
    { toFun := fun p => sn p.1 p.2
      invFun := fun A => (Fin.init A, A (Fin.last m))
      left_inv := fun p => by simp [sn]
      right_inv := fun A => by simp [sn] }
  rw [Finset.sum_filter, ← Fintype.sum_equiv e (fun p => if Valid (sn p.1 p.2) then f (sn p.1 p.2)
    else 0) _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases hA : Valid A
  · simp [valid_sn, hA, Finset.sum_filter]
  · simp [valid_sn, hA]

lemma rows_nodup : rows.Nodup := by decide

lemma rows_univ : rows.toFinset = Finset.univ := by decide

lemma list_sum (b : Boundary) (h : Row → ℕ) :
    ((rows.filter (allowed b)).map h).sum =
      ∑ r ∈ Finset.univ.filter (fun r => allowed b r = true), h r := by
  rw [← List.sum_toFinset _ (rows_nodup.filter _), List.toFinset_filter, rows_univ]

lemma ext_sum {m : ℕ} (A : Arr (m + 1)) (w : Boundary → ℕ) :
    ((extend (bd A)).map w).sum = ∑ v ∈ Finset.univ.filter (fun v => Cond A v), w (bd (sn A v)) := by
  unfold extend
  rw [List.map_map, list_sum]
  rw [Finset.sum_filter, Finset.sum_filter]
  refine (Fintype.sum_equiv (finTwoArrowEquiv (Fin 3)) _ _ fun v => ?_).symm
  have hr : finTwoArrowEquiv (Fin 3) v = rowOf v := rfl
  rw [hr]
  by_cases hc : Cond A v
  · rw [if_pos hc, if_pos ((cond_iff A v).mp hc), bd_sn]
    rfl
  · rw [if_neg hc, if_neg (fun h => hc ((cond_iff A v).mpr h))]

lemma map_flatMap (l : List Boundary) (w : Boundary → ℕ) :
    ((l.flatMap extend).map w).sum = (l.map fun b => ((extend b).map w).sum).sum := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [List.flatMap_cons, List.sum_append, ih]

lemma base (w : Boundary → ℕ) :
    ((boundaries 0).map w).sum = ∑ A ∈ Finset.univ.filter (fun A : Arr 1 => Valid A), w (bd A) := by
  rw [sum_sn]
  have h0 : Finset.univ.filter (fun A : Arr 0 => Valid A) = {Fin.elim0} := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; funext i; exact i.elim0
    · rintro rfl
      exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  rw [h0, Finset.sum_singleton, Finset.sum_filter]
  rw [← Fintype.sum_equiv (finTwoArrowEquiv (Fin 3)).symm _ _ (fun _ => rfl),
    Fintype.sum_prod_type]
  have hs : ∀ v, bd (sn (Fin.elim0 : Arr 0) v) = ⟨none, rowOf v, decide (v 0 = 1 ∨ v 1 = 1)⟩ := by
    intro v
    have hl : sn (Fin.elim0 : Arr 0) v 0 = v := sn_last _ v
    have hS : Seen (sn (Fin.elim0 : Arr 0) v) ↔ v 0 = 1 ∨ v 1 = 1 := by
      rw [seen_sn]; simp [Seen]
    simp [bd, hl, hS]
  simp only [hs]
  simp [Fin.sum_univ_three, Cond, Seen, rowOf, boundaries]

lemma W (n : ℕ) (w : Boundary → ℕ) :
    ((boundaries n).map w).sum =
      ∑ A ∈ Finset.univ.filter (fun A : Arr (n + 1) => Valid A), w (bd A) := by
  induction n generalizing w with
  | zero => exact base w
  | succ n ih =>
    rw [boundaries, map_flatMap, ih, sum_sn (m := n + 1)]
    exact Finset.sum_congr rfl fun A _ => ext_sum A w

lemma count_eq (n : ℕ) : count (n + 1) = a (n + 1) := by
  have h := W n (fun _ => 1)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, Finset.sum_const] at h
  rw [a, h, count]
  rw [← Set.ncard_coe_finset]
  congr 1
  ext A
  simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  rfl

end OMA.P208428

theorem OMA.solution : type_of% @OMA.S_oeis_a208428_c2.main :=
  ⟨fun n hn => by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact OMA.P208428.count_eq k,
    KnightColors.rec, KnightColors.series, KnightColors.formula⟩

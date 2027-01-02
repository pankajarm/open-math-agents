import OMAStatements.S_mo_54173_c2
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open OMA.S_mo_54173_c2

open Finset
variable {n : ℕ} {K : Complex3} {t e : Facet}

private lemma fresh (h : valid n K) (ht : t ∈ K) : n ∉ t :=
  fun hn => lt_irrefl _ ((h t ht).2 n hn)

private lemma children (h : valid n K) (ht : t ∈ K) :
    Set.InjOn (child n t) (↑t : Set ℕ) := by
  intro i hi j hj eq
  by_contra hne
  have hi' : i ∈ t := hi
  have hx : i ∈ child n t j := mem_insert_of_mem (mem_erase.mpr ⟨hne,hi'⟩)
  rw [← eq] at hx
  exact (h t ht).2 i hi' |>.ne ((mem_insert.mp hx).resolve_right (notMem_erase i t))

private lemma apart (h : valid n K) (_ht : t ∈ K) :
    Disjoint (K.erase t) (t.image (child n t)) := by
  refine disjoint_left.mpr ?_
  intro s hs him
  obtain ⟨v,_,rfl⟩ := mem_image.mp him
  exact fresh h (mem_erase.mp hs).2 (mem_insert_self _ _)

private lemma childEdge (he : ∀ i ∈ e, i < n) (t : Facet) (v : ℕ) :
    e ⊆ child n t v ↔ e ⊆ t ∧ v ∉ e := by
  have trim : e ⊆ child n t v ↔ e ⊆ t.erase v :=
    ⟨fun H i hi => (mem_insert.mp (H hi)).resolve_left (he i hi).ne,
      fun H _ hi => mem_insert_of_mem (H hi)⟩
  exact trim.trans ⟨fun H => ⟨fun _ hi => (mem_erase.mp (H hi)).2,
    fun hv => notMem_erase v t (H hv)⟩,fun ⟨H,hv⟩ i hi =>
      mem_erase.mpr ⟨fun h => hv (h ▸ hi),H hi⟩⟩

private lemma step (h : valid n K) (ht : t ∈ K)
    (c : e.card = 2) (he : ∀ i ∈ e, i < n) :
    valid (n+1) (subdivide n K t) ∧ (subdivide n K t).card = K.card+3 ∧
      valence e (subdivide n K t) = valence e K + if e ⊆ t then 1 else 0 := by
  have ct := (h t ht).1
  have cc := card_pos.mpr (show K.Nonempty from ⟨t,ht⟩)
  constructor
  · intro s hs
    rcases mem_union.mp hs with hu|hu
    · obtain ⟨cs,b⟩ := h s (mem_erase.mp hu).2
      exact ⟨cs,fun i hi => Nat.lt_succ_of_lt (b i hi)⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    have nv : n ∉ t.erase v := fun hn => fresh h ht (mem_erase.mp hn).2
    refine ⟨by rw [child,card_insert_of_notMem nv,card_erase_of_mem hv,ct],?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|hw
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt ((h t ht).2 i (mem_erase.mp hw).2)
  constructor
  · rw [subdivide,card_union_of_disjoint (apart h ht),card_erase_of_mem ht,
      card_image_of_injOn (children h ht),ct]
    omega
  · have ds : Disjoint ((K.erase t).filter fun s => e ⊆ s)
        ((t.image (child n t)).filter fun s => e ⊆ s) :=
      (apart h ht).mono (filter_subset _ _) (filter_subset _ _)
    unfold valence subdivide
    rw [filter_union,card_union_of_disjoint ds,filter_erase,filter_image,
      card_image_of_injOn ((children h ht).mono (filter_subset _ _))]
    by_cases het : e ⊆ t
    · have eq : (t.filter fun v => e ⊆ child n t v) = t \ e := by
        rw [sdiff_eq_filter]
        exact filter_congr fun v _ => by rw [childEdge he]; simp [het]
      have hit : t ∈ K.filter (fun s => e ⊆ s) := mem_filter.mpr ⟨ht,het⟩
      have pos := card_pos.mpr (show (K.filter fun s => e ⊆ s).Nonempty from ⟨t,hit⟩)
      rw [if_pos het,eq,card_sdiff_of_subset het,ct,c,card_erase_of_mem hit]
      omega
    · have eq : (t.filter fun v => e ⊆ child n t v) = ∅ := by
        ext v
        simp [childEdge he,het]
      have miss : t ∉ K.filter (fun s => e ⊆ s) := fun hx => het (mem_filter.mp hx).2
      rw [eq,card_empty,erase_eq_of_notMem miss,if_neg het]

private lemma increment (k d : ℕ) :
    (d : ℚ) * rise k (d+1) = ((d : ℚ)+k) * rise k d := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    rw [rise,rise,Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one]
    calc
      _ = ((d : ℚ) + 1 + k) * ((d : ℚ) * rise k (d+1)) := by ring
      _ = _ := by rw [ih]; ring

private lemma totalStep (K : Complex3) (e : Facet) (k : ℕ) :
    (∑ t ∈ K, rise k (valence e K + if e ⊆ t then 1 else 0)) =
      ((K.card : ℚ)+k)*rise k (valence e K) := by
  let d := valence e K
  have hi := increment k d
  calc
    _ = ∑ t ∈ K, (rise k d + if e ⊆ t then rise k (d+1) - rise k d else 0) := by
      apply sum_congr rfl
      intro t _
      by_cases h : e ⊆ t
      · rw [if_pos h,if_pos h]; change rise k (d+1) = _; ring
      · simp [h,d]
    _ = (K.card : ℚ) * rise k d + d * (rise k (d+1)-rise k d) := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      rfl
    _ = _ := by
      change _ = _ * rise k d
      rw [mul_sub,hi]
      ring

private def multiplier (m k : ℕ) (N : ℚ) :=
  ∏ j ∈ range m, (N+3*j+k) / (N+3*j)

private lemma multNext (m k : ℕ) (N : ℚ) :
    multiplier (m+1) k N = multiplier m k (N+3) * ((N+k)/N) := by
  unfold multiplier
  rw [prod_range_succ']
  congr 1
  · exact prod_congr rfl (fun i _ => by push_cast; ring)
  · simp

private lemma formula (e : Facet) (c : e.card = 2) (m k : ℕ) :
    ∀ n K, valid n K → K.Nonempty → (∀ i ∈ e, i < n) →
      mean (fun L => rise k (valence e L)) m n K =
        rise k (valence e K) * multiplier m k K.card := by
  induction m with
  | zero => intro n K _ _ _; simp [mean,multiplier]
  | succ m ih =>
    intro n K h hn he
    let M := multiplier m k ((K.card : ℚ)+3)
    have eq : ∀ t ∈ K, mean (fun L => rise k (valence e L)) m (n+1) (subdivide n K t) =
        rise k (valence e K + if e ⊆ t then 1 else 0) * M := by
      intro t ht
      obtain ⟨sv,sc,se⟩ := step h ht c he
      have pos : (subdivide n K t).Nonempty := card_pos.mp (by omega)
      rw [ih _ _ sv pos (fun i hi => Nat.lt_succ_of_lt (he i hi)),sc,se]
      simp [M]
    rw [mean,sum_congr rfl eq,← sum_mul,totalStep,multNext]
    dsimp [M]
    ring

private lemma third (N : ℚ) (h : 0 < N) (m : ℕ) :
    multiplier m 3 N = (N+3*m)/N := by
  induction m with
  | zero => simp [multiplier,ne_of_gt h]
  | succ m ih =>
    have hN : N + 3*(m:ℚ) ≠ 0 := by
      have h' : 0 ≤ (m:ℚ) := Nat.cast_nonneg _
      linarith
    unfold multiplier at *
    rw [prod_range_succ,ih]
    push_cast
    field_simp
    ring

theorem OMA.solution : type_of% @OMA.S_mo_54173_c2.main := by
  intro n K e h hn c he
  refine ⟨fun _ ht => step h ht c he,fun m =>
    ⟨fun k => formula e c m k n K h hn he,?_⟩⟩
  have hN : 0 < (K.card : ℚ) := by exact_mod_cast card_pos.mpr hn
  rw [formula e c m 3 n K h hn he,third _ hN,mul_div_assoc]


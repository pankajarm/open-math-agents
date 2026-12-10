import OMAStatements.S_arxiv_1810_05317
import Mathlib

namespace W260

open Polynomial Classical

def pAdj (u v : ℕ) : Prop := u + 1 = v ∨ v + 1 = u

noncomputable def J (adj : ℕ → ℕ → Prop) (s : Finset ℕ) : ℕ[X] :=
  ∑ T ∈ s.powerset.filter (fun T => ∀ u ∈ T, ∀ v ∈ T, ¬ adj u v), X ^ T.card

lemma J_congr {adj adj' : ℕ → ℕ → Prop} {s : Finset ℕ}
    (h : ∀ u ∈ s, ∀ v ∈ s, (adj u v ↔ adj' u v)) : J adj s = J adj' s := by
  unfold J
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext T
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hT, hi⟩
    exact ⟨hT, fun u hu v hv => by rw [← h u (hT hu) v (hT hv)]; exact hi u hu v hv⟩
  · rintro ⟨hT, hi⟩
    exact ⟨hT, fun u hu v hv => by rw [h u (hT hu) v (hT hv)]; exact hi u hu v hv⟩

lemma J_empty (adj : ℕ → ℕ → Prop) : J adj ∅ = 1 := by
  unfold J
  rw [Finset.sum_filter]
  simp

lemma J_delete (adj : ℕ → ℕ → Prop) (hirr : ∀ v, ¬ adj v v)
    (hsym : ∀ u v, adj u v → adj v u)
    (s : Finset ℕ) (v : ℕ) (hv : v ∉ s) :
    J adj (insert v s) = J adj s + X * J adj (s.filter (fun u => ¬ adj v u)) := by
  unfold J
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_powerset_insert hv,
    Finset.mul_sum]
  congr 1
  have h1 : (s.filter (fun u => ¬ adj v u)).powerset ⊆ s.powerset :=
    Finset.powerset_mono.mpr (Finset.filter_subset _ s)
  rw [← Finset.sum_subset h1]
  · refine Finset.sum_congr rfl (fun T hT => ?_)
    rw [Finset.mem_powerset] at hT
    have hvT : v ∉ T := fun h => hv (Finset.filter_subset _ _ (hT h))
    rw [Finset.card_insert_of_notMem hvT]
    by_cases hi : ∀ u ∈ T, ∀ w ∈ T, ¬ adj u w
    · rw [if_pos, if_pos hi, pow_succ, mul_comm]
      intro a ha b hb
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact hirr _
      · exact (Finset.mem_filter.mp (hT hb)).2
      · exact fun h => (Finset.mem_filter.mp (hT ha)).2 (hsym _ _ h)
      · exact hi a ha b hb
    · rw [if_neg, if_neg hi, mul_zero]
      intro h
      exact hi (fun a ha b hb => h a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
  · intro T hT hT'
    rw [Finset.mem_powerset] at hT hT'
    rw [if_neg]
    intro h
    apply hT'
    intro u hu
    rw [Finset.mem_filter]
    exact ⟨hT hu, h v (Finset.mem_insert_self _ _) u (Finset.mem_insert_of_mem hu)⟩

lemma J_union (adj : ℕ → ℕ → Prop) (hirr : ∀ v, ¬ adj v v)
    (hsym : ∀ u v, adj u v → adj v u) (s1 : Finset ℕ) :
    ∀ s2 : Finset ℕ, Disjoint s1 s2 → (∀ u ∈ s1, ∀ v ∈ s2, ¬ adj u v) →
      J adj (s1 ∪ s2) = J adj s1 * J adj s2 := by
  intro s2
  induction s2 using Finset.strongInduction with
  | H s2 ih =>
    intro hd hno
    rcases Finset.eq_empty_or_nonempty s2 with h | ⟨v, hv⟩
    · subst h; simp [J_empty]
    · have hs2 : s2 = insert v (s2.erase v) := (Finset.insert_erase hv).symm
      have hv1 : v ∉ s1 := fun h => Finset.disjoint_left.mp hd h hv
      have hve : v ∉ s2.erase v := Finset.notMem_erase v s2
      have hsub1 : s2.erase v ⊂ s2 := Finset.erase_ssubset hv
      have hsub2 : (s2.erase v).filter (fun u => ¬ adj v u) ⊂ s2 :=
        lt_of_le_of_lt (Finset.filter_subset _ _) hsub1
      have hd1 : Disjoint s1 (s2.erase v) :=
        Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hd
      have hd2 : Disjoint s1 ((s2.erase v).filter (fun u => ¬ adj v u)) :=
        Finset.disjoint_of_subset_right
          ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)) hd
      have hfil : (s1 ∪ s2.erase v).filter (fun u => ¬ adj v u) =
          s1 ∪ (s2.erase v).filter (fun u => ¬ adj v u) := by
        rw [Finset.filter_union]
        congr 1
        apply Finset.filter_true_of_mem
        intro u hu h
        exact hno u hu v hv (hsym _ _ h)
      rw [hs2, Finset.union_insert, J_delete adj hirr hsym _ v (by simp [hv1, hve]),
        J_delete adj hirr hsym _ v hve, hfil,
        ih _ hsub1 hd1 (fun u hu w hw => hno u hu w (Finset.mem_of_mem_erase hw)),
        ih _ hsub2 hd2 (fun u hu w hw => hno u hu w
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hw)))]
      ring


lemma pAdj_irr : ∀ v, ¬ pAdj v v := by intro v h; unfold pAdj at h; omega
lemma pAdj_symm : ∀ u v, pAdj u v → pAdj v u := by intro u v h; unfold pAdj at *; omega

lemma indep_eq_J {n : ℕ} (G : SimpleGraph (Fin n)) (adj : ℕ → ℕ → Prop)
    (h : ∀ u v : Fin n, G.Adj u v ↔ adj u.val v.val) :
    OMA.S_arxiv_1810_05317.indepPoly G = J adj (Finset.range n) := by
  unfold OMA.S_arxiv_1810_05317.indepPoly J
  refine Finset.sum_nbij' (fun S => S.map Fin.valEmbedding)
    (fun T => Finset.univ.filter (fun i : Fin n => i.val ∈ T)) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    replace hS : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by simpa using hS
    simp only [Finset.mem_filter, Finset.mem_powerset]
    simp only [Finset.mem_map, Fin.valEmbedding_apply, forall_exists_index, and_imp]
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      simp
    · rintro _ i hi rfl _ j hj rfl
      rw [← h]
      exact hS i hi j hj
  · intro T hT
    replace hT : T ⊆ Finset.range n ∧ ∀ u ∈ T, ∀ v ∈ T, ¬ adj u v := by simpa using hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi j hj
    rw [h]
    exact hT.2 _ hi _ hj
  · intro S _
    ext i
    simp [Fin.val_inj]
  · intro T hT
    replace hT : T ⊆ Finset.range n ∧ ∀ u ∈ T, ∀ v ∈ T, ¬ adj u v := by simpa using hT
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      exact ⟨⟨x, Finset.mem_range.mp (hT.1 hx)⟩, hx, rfl⟩
  · intro S _
    simp

noncomputable def g : ℕ → ℕ[X]
  | 0 => 1
  | 1 => 1
  | (n+2) => g (n+1) + X * g n

lemma g_add (m : ℕ) : ∀ n, g (m + n + 2) = g (m+1) * g (n+1) + X * g m * g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [g]
    | 1, _ =>
      show g (m + 3) = g (m+1) * g 2 + X * g m * g 1
      simp only [g]
      ring
    | (k+2), ih =>
      have h1 := ih (k+1) (by omega)
      have h0 := ih k (by omega)
      have e : m + (k + 2) + 2 = (m + k + 2) + 2 := by ring
      rw [e]
      show g (m + k + 2 + 1) + X * g (m + k + 2) = _
      have e2 : m + k + 2 + 1 = m + (k+1) + 2 := by ring
      rw [e2, h1, h0]
      show _ = g (m+1) * (g (k+2) + X * g (k+1)) + X * g m * (g (k+1) + X * g k)
      ring

lemma J_path (b : ℕ) : ∀ l, J pAdj (Finset.Ico b (b + l)) = g (l + 1) := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    match l, ih with
    | 0, _ => simp [J_empty, g]
    | 1, _ =>
      have e : Finset.Ico b (b+1) = insert b ∅ := by ext x; simp
      rw [e, J_delete _ pAdj_irr pAdj_symm _ _ (Finset.notMem_empty _)]
      simp [J_empty, g]
    | (k+2), ih =>
      have e : Finset.Ico b (b + (k+2)) = insert (b+k+1) (Finset.Ico b (b + (k+1))) := by
        ext x; simp; omega
      have e2 : (Finset.Ico b (b + (k+1))).filter (fun u => ¬ pAdj (b+k+1) u) =
          Finset.Ico b (b + k) := by
        ext x; simp [pAdj]; omega
      rw [e, J_delete _ pAdj_irr pAdj_symm _ _ (by simp only [Finset.mem_Ico]; omega), e2, ih (k+1) (by omega), ih k (by omega)]
      show _ = g (k + 2) + X * g (k+1)
      rfl

def cAdj (b e u v : ℕ) : Prop :=
  b ≤ u ∧ u < e ∧ b ≤ v ∧ v < e ∧ (pAdj u v ∨ (u = b ∧ v + 1 = e) ∨ (v = b ∧ u + 1 = e))

lemma J_cyc (b a : ℕ) :
    J (cAdj b (b + a + 3)) (Finset.Ico b (b + a + 3)) = g (a + 3) + X * g (a + 1) := by
  have hirr : ∀ v, ¬ cAdj b (b + a + 3) v v := by intro v h; unfold cAdj pAdj at h; omega
  have hsym : ∀ u v, cAdj b (b + a + 3) u v → cAdj b (b + a + 3) v u := by
    intro u v h; unfold cAdj pAdj at *; omega
  have e : Finset.Ico b (b + a + 3) = insert b (Finset.Ico (b+1) ((b+1) + (a+2))) := by
    ext x; simp; omega
  have e2 : (Finset.Ico (b+1) ((b+1) + (a+2))).filter (fun u => ¬ cAdj b (b + a + 3) b u) =
      Finset.Ico (b+2) ((b+2) + a) := by
    ext x; simp [cAdj, pAdj]; omega
  rw [e, J_delete _ hirr hsym _ _ (by simp only [Finset.mem_Ico]; omega), e2]
  rw [J_congr (adj' := pAdj), J_congr (s := Finset.Ico (b+2) ((b+2) + a)) (adj' := pAdj),
    J_path, J_path]
  · intro u hu v hv
    simp only [Finset.mem_Ico] at hu hv
    unfold cAdj pAdj; omega
  · intro u hu v hv
    simp only [Finset.mem_Ico] at hu hv
    unfold cAdj pAdj; omega


def bb : ℕ → ℕ
  | 0 => 1
  | t+1 => 2 * bb t + 2

lemma bb_succ (t : ℕ) : bb (t+1) = 2 * bb t + 2 := rfl

lemma bb_strictMono : StrictMono bb :=
  strictMono_nat_of_lt_succ (fun t => by rw [bb_succ]; omega)

lemma bb_le_iff {s t : ℕ} : bb s ≤ bb t ↔ s ≤ t := bb_strictMono.le_iff_le
lemma bb_lt_iff {s t : ℕ} : bb s < bb t ↔ s < t := bb_strictMono.lt_iff_lt

lemma bb_pos (t : ℕ) : 1 ≤ bb t := by
  induction t with
  | zero => simp [bb]
  | succ t ih => rw [bb_succ]; omega

def gAdj (k t u v : ℕ) : Prop :=
  (u < bb t ∧ v < bb t ∧ pAdj u v) ∨ ∃ s, t ≤ s ∧ s < k ∧ cAdj (bb s) (bb (s+1)) u v

lemma gAdj_irr (k t : ℕ) : ∀ v, ¬ gAdj k t v v := by
  intro v h
  rcases h with ⟨_, _, h⟩ | ⟨s, _, _, h⟩
  · exact pAdj_irr v h
  · have := bb_succ s
    unfold cAdj pAdj at h; omega

lemma gAdj_symm (k t : ℕ) : ∀ u v, gAdj k t u v → gAdj k t v u := by
  intro u v h
  rcases h with ⟨h1, h2, h⟩ | ⟨s, h1, h2, h⟩
  · exact Or.inl ⟨h2, h1, pAdj_symm _ _ h⟩
  · refine Or.inr ⟨s, h1, h2, ?_⟩
    unfold cAdj pAdj at *; omega

lemma J_step (k t : ℕ) (htk : t < k) :
    J (gAdj k t) (Finset.range (bb k)) = J (gAdj k (t+1)) (Finset.range (bb k)) := by
  have hmono : bb (t+1) ≤ bb k := bb_le_iff.mpr htk
  have hsplit : Finset.range (bb k) = Finset.range (bb (t+1)) ∪ Finset.Ico (bb (t+1)) (bb k) := by
    ext x; simp; omega
  have hd : Disjoint (Finset.range (bb (t+1))) (Finset.Ico (bb (t+1)) (bb k)) := by
    rw [Finset.disjoint_left]; intro x hx hx'; simp at hx hx'; omega
  -- no cross edges for gAdj k t' when t' ≤ t+1
  have hcross : ∀ t', t' ≤ t + 1 → ∀ u ∈ Finset.range (bb (t+1)),
      ∀ v ∈ Finset.Ico (bb (t+1)) (bb k), ¬ gAdj k t' u v := by
    intro t' ht' u hu v hv h
    simp only [Finset.mem_range, Finset.mem_Ico] at hu hv
    rcases h with ⟨_, h2, _⟩ | ⟨s, hs1, hs2, h⟩
    · have : bb t' ≤ bb (t+1) := bb_le_iff.mpr ht'
      omega
    · unfold cAdj at h
      rcases Nat.lt_or_ge t s with hst | hst
      · have : bb (t+1) ≤ bb s := bb_le_iff.mpr hst
        omega
      · have : bb (s+1) ≤ bb (t+1) := bb_le_iff.mpr (by omega)
        omega
  have hupper : J (gAdj k t) (Finset.Ico (bb (t+1)) (bb k)) =
      J (gAdj k (t+1)) (Finset.Ico (bb (t+1)) (bb k)) := by
    apply J_congr
    intro u hu v hv
    simp only [Finset.mem_Ico] at hu hv
    unfold gAdj
    constructor
    · rintro (⟨h1, _, _⟩ | ⟨s, hs1, hs2, h⟩)
      · have : bb t ≤ bb (t+1) := bb_le_iff.mpr (by omega)
        omega
      · right
        refine ⟨s, ?_, hs2, h⟩
        rcases Nat.lt_or_ge t s with hst | hst
        · omega
        · have hs : s = t := by omega
          subst hs
          unfold cAdj at h
          omega
    · rintro (⟨h1, _, _⟩ | ⟨s, hs1, hs2, h⟩)
      · omega
      · exact Or.inr ⟨s, by omega, hs2, h⟩
  rw [hsplit, J_union _ (gAdj_irr k t) (gAdj_symm k t) _ _ hd (hcross t (by omega)),
    J_union _ (gAdj_irr k (t+1)) (gAdj_symm k (t+1)) _ _ hd (hcross (t+1) le_rfl), hupper]
  congr 1
  -- lower part
  have hpath1 : J (gAdj k (t+1)) (Finset.range (bb (t+1))) = g (bb (t+1) + 1) := by
    rw [J_congr (adj' := pAdj), Finset.range_eq_Ico, ← J_path 0 (bb (t+1)), zero_add]
    intro u hu v hv
    simp only [Finset.mem_range] at hu hv
    unfold gAdj
    constructor
    · rintro (⟨_, _, h⟩ | ⟨s, hs1, _, h⟩)
      · exact h
      · have : bb (t+1) ≤ bb s := bb_le_iff.mpr hs1
        unfold cAdj at h; omega
    · intro h; exact Or.inl ⟨hu, hv, h⟩
  obtain ⟨a, ha⟩ : ∃ a, bb t = a + 1 := ⟨bb t - 1, by have := bb_pos t; omega⟩
  have hs2 : Finset.range (bb (t+1)) = Finset.range (bb t) ∪ Finset.Ico (bb t) (bb t + a + 3) := by
    ext x; simp [bb_succ]; omega
  have hd2 : Disjoint (Finset.range (bb t)) (Finset.Ico (bb t) (bb t + a + 3)) := by
    rw [Finset.disjoint_left]; intro x hx hx'; simp at hx hx'; omega
  have hcross2 : ∀ u ∈ Finset.range (bb t), ∀ v ∈ Finset.Ico (bb t) (bb t + a + 3),
      ¬ gAdj k t u v := by
    intro u hu v hv h
    simp only [Finset.mem_range, Finset.mem_Ico] at hu hv
    rcases h with ⟨_, h2, _⟩ | ⟨s, hs1, _, h⟩
    · omega
    · have : bb t ≤ bb s := bb_le_iff.mpr hs1
      unfold cAdj at h; omega
  have hp0 : J (gAdj k t) (Finset.range (bb t)) = g (a + 2) := by
    rw [J_congr (adj' := pAdj), Finset.range_eq_Ico, ← zero_add (bb t), J_path 0 (bb t), ha]
    intro u hu v hv
    simp only [Finset.mem_range] at hu hv
    unfold gAdj
    constructor
    · rintro (⟨_, _, h⟩ | ⟨s, hs1, _, h⟩)
      · exact h
      · have : bb t ≤ bb s := bb_le_iff.mpr hs1
        unfold cAdj at h; omega
    · intro h; exact Or.inl ⟨hu, hv, h⟩
  have hc0 : J (gAdj k t) (Finset.Ico (bb t) (bb t + a + 3)) = g (a + 3) + X * g (a + 1) := by
    rw [J_congr (adj' := cAdj (bb t) (bb t + a + 3)), J_cyc]
    intro u hu v hv
    simp only [Finset.mem_Ico] at hu hv
    have hb1 : bb (t+1) = bb t + a + 3 := by rw [bb_succ]; omega
    unfold gAdj
    constructor
    · rintro (⟨h1, _, _⟩ | ⟨s, hs1, _, h⟩)
      · omega
      · rcases Nat.lt_or_ge t s with hst | hst
        · have : bb (t+1) ≤ bb s := bb_le_iff.mpr hst
          unfold cAdj at h; omega
        · have hs : s = t := by omega
          subst hs
          rw [← hb1]; exact h
    · intro h
      exact Or.inr ⟨t, le_rfl, htk, by rw [hb1]; exact h⟩
  rw [hpath1, hs2, J_union _ (gAdj_irr k t) (gAdj_symm k t) _ _ hd2 hcross2, hp0, hc0]
  have e : bb (t+1) + 1 = (a + 2) + (a + 1) + 2 := by rw [bb_succ]; omega
  rw [e, g_add (a+2) (a+1)]
  have e3 : g (a + 2 + 1) = g (a+3) := rfl
  have e4 : g (a + 1 + 1) = g (a+2) := rfl
  rw [e3, e4]
  ring

lemma J_all (k : ℕ) : ∀ d t, t + d = k →
    J (gAdj k t) (Finset.range (bb k)) = J pAdj (Finset.range (bb k)) := by
  intro d
  induction d with
  | zero =>
    intro t ht
    simp only [add_zero] at ht
    subst ht
    apply J_congr
    intro u hu v hv
    simp only [Finset.mem_range] at hu hv
    unfold gAdj
    constructor
    · rintro (⟨_, _, h⟩ | ⟨s, hs1, hs2, _⟩)
      · exact h
      · omega
    · intro h; exact Or.inl ⟨hu, hv, h⟩
  | succ d ih =>
    intro t ht
    rw [J_step k t (by omega), ih (t+1) (by omega)]


def Gr (k t : ℕ) : SimpleGraph (Fin (bb k)) where
  Adj u v := gAdj k t u.val v.val
  symm := ⟨fun u v h => gAdj_symm k t _ _ h⟩
  loopless := ⟨fun u h => gAdj_irr k t _ h⟩

noncomputable def blk (k t u : ℕ) : ℕ := ((Finset.Ico t k).filter (fun s => bb s ≤ u)).card

lemma blk_adj (k t u v : ℕ) (h : gAdj k t u v) : blk k t u = blk k t v := by
  unfold blk
  congr 1
  apply Finset.filter_congr
  intro s hs
  simp only [Finset.mem_Ico] at hs
  rcases h with ⟨h1, h2, _⟩ | ⟨s0, _, _, h⟩
  · have : bb t ≤ bb s := bb_le_iff.mpr hs.1
    constructor <;> intro <;> omega
  · unfold cAdj at h
    obtain ⟨hu1, hu2, hv1, hv2, _⟩ := h
    constructor <;> intro hb
    · have : s < s0 + 1 := bb_lt_iff.mp (by omega)
      have : bb s ≤ bb s0 := bb_le_iff.mpr (by omega)
      omega
    · have : s < s0 + 1 := bb_lt_iff.mp (by omega)
      have : bb s ≤ bb s0 := bb_le_iff.mpr (by omega)
      omega

lemma blk_reach (k t : ℕ) (x y : Fin (bb k)) (h : (Gr k t).Reachable x y) :
    blk k t x.val = blk k t y.val := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h _ ih => exact (blk_adj k t _ _ h).trans ih

lemma blk_mono (k t u w : ℕ) (huw : u ≤ w) : blk k t u ≤ blk k t w := by
  unfold blk
  apply Finset.card_le_card
  intro s hs
  simp only [Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, le_trans hs.2 huw⟩

lemma blk_le (k t u : ℕ) : blk k t u ≤ k - t := by
  unfold blk
  refine le_trans (Finset.card_filter_le _ _) ?_
  simp

lemma step_adj (k t w : ℕ) (hw : w + 1 < bb k) (hb : blk k t w = blk k t (w+1)) :
    gAdj k t w (w+1) := by
  by_cases h1 : w + 1 < bb t
  · exact Or.inl ⟨by omega, h1, Or.inl rfl⟩
  rw [not_lt] at h1
  have htk : t < k := bb_lt_iff.mp (by omega)
  have hts0 : t ≤ Nat.findGreatest (fun s => bb s ≤ w+1) (k-1) := Nat.le_findGreatest (by omega) h1
  have hs0k : Nat.findGreatest (fun s => bb s ≤ w+1) (k-1) ≤ k - 1 := Nat.findGreatest_le _
  have hP : bb (Nat.findGreatest (fun s => bb s ≤ w+1) (k-1)) ≤ w + 1 :=
    Nat.findGreatest_spec (P := fun s => bb s ≤ w+1) (by omega) h1
  generalize hs0 : Nat.findGreatest (fun s => bb s ≤ w+1) (k-1) = s0 at hts0 hs0k hP
  have hne : bb s0 ≠ w + 1 := by
    intro heq
    have : blk k t w < blk k t (w+1) := by
      unfold blk
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨s0, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_Ico]; omega
        · simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      · intro s hs
        simp only [Finset.mem_filter] at hs ⊢
        exact ⟨hs.1, by omega⟩
    omega
  have hup : w + 1 < bb (s0+1) := by
    by_cases hk : s0 + 1 ≤ k - 1
    · have := Nat.findGreatest_is_greatest (P := fun s => bb s ≤ w+1)
        (by rw [hs0]; omega : Nat.findGreatest (fun s => bb s ≤ w+1) (k-1) < s0+1) hk
      simp only [not_le] at this
      exact this
    · have : s0 + 1 = k := by omega
      rw [this]; exact hw
  right
  exact ⟨s0, hts0, by omega, by unfold cAdj pAdj; omega⟩

lemma reach_of_blk (k t : ℕ) : ∀ d (x y : Fin (bb k)), y.val = x.val + d →
    blk k t x.val = blk k t y.val → (Gr k t).Reachable x y := by
  intro d
  induction d with
  | zero =>
    intro x y hxy _
    have : x = y := Fin.ext (by omega)
    subst this
    exact SimpleGraph.Reachable.refl _
  | succ d ih =>
    intro x y hxy hb
    let z : Fin (bb k) := ⟨x.val + d, by omega⟩
    have h1 := blk_mono k t x.val z.val (by simp [z])
    have h2 := blk_mono k t z.val y.val (by simp [z]; omega)
    have hz : blk k t x.val = blk k t z.val := by omega
    have hzy : (Gr k t).Adj z y := by
      show gAdj k t z.val y.val
      rw [hxy]
      exact step_adj k t (x.val + d) (by omega) (by
        have e : x.val + d + 1 = y.val := by omega
        rw [e]; show blk k t z.val = _; omega)
    exact (ih x z rfl hz).trans hzy.reachable

def Q {V : Type} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ f : Fin r → V, ∃ a b, a ≠ b ∧ G.Reachable (f a) (f b)

lemma Q_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {r : ℕ}
    (hH : Q H r) : Q G r := by
  intro f
  obtain ⟨a, b, hab, hr⟩ := hH (fun i => e (f i))
  refine ⟨a, b, hab, ?_⟩
  have := hr.map e.symm.toHom
  simpa using this

lemma Q_mono {V : Type} {G : SimpleGraph V} {r r' : ℕ} (hrr : r ≤ r') (h : Q G r) : Q G r' := by
  intro f
  obtain ⟨a, b, hab, hr⟩ := h (fun i => f (Fin.castLE hrr i))
  exact ⟨_, _, fun e => hab (Fin.castLE_injective hrr e), hr⟩

lemma Q_yes (k t : ℕ) : Q (Gr k t) (k - t + 2) := by
  intro f
  let φ : Fin (k - t + 2) → Fin (k - t + 1) :=
    fun a => ⟨blk k t (f a).val, by have := blk_le k t (f a).val; omega⟩
  obtain ⟨a, b, hab, hφ⟩ := Fintype.exists_ne_map_eq_of_card_lt φ (by simp)
  have hb : blk k t (f a).val = blk k t (f b).val := by
    have := congrArg Fin.val hφ
    simpa [φ] using this
  refine ⟨a, b, hab, ?_⟩
  rcases le_total (f a).val (f b).val with h | h
  · exact reach_of_blk k t ((f b).val - (f a).val) (f a) (f b) (by omega) hb
  · exact (reach_of_blk k t ((f a).val - (f b).val) (f b) (f a) (by omega) hb.symm).symm

lemma Q_no (k t : ℕ) (htk : t ≤ k) : ¬ Q (Gr k t) (k - t + 1) := by
  intro hQ
  let f : Fin (k - t + 1) → Fin (bb k) := fun i =>
    if hi : i.val = 0 then ⟨0, by have := bb_pos k; omega⟩
    else ⟨bb (t + i.val - 1), bb_lt_iff.mpr (by omega)⟩
  have hf : ∀ i, blk k t (f i).val = i.val := by
    intro i
    by_cases hi : i.val = 0
    · simp only [f, hi, dite_true]
      unfold blk
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s _
      have := bb_pos s
      omega
    · simp only [f, hi, dite_false]
      unfold blk
      have : (Finset.Ico t k).filter (fun s => bb s ≤ bb (t + i.val - 1)) =
          Finset.Ico t (t + i.val) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_Ico, bb_le_iff]
        omega
      rw [this]
      simp
  obtain ⟨a, b, hab, hr⟩ := hQ f
  have := blk_reach k t _ _ hr
  rw [hf, hf] at this
  exact hab (Fin.ext this)

lemma not_iso (k t t' : ℕ) (htt : t < t') (ht' : t' ≤ k) (e : Gr k t ≃g Gr k t') : False :=
  Q_no k t (by omega) (Q_iso e (Q_mono (by omega) (Q_yes k t')))

end W260

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_05317.main := by
  intro m
  refine ⟨W260.bb (m+1), ⟨W260.bb m + 1, by rw [W260.bb_succ]; ring⟩,
    fun i => W260.Gr (m+1) i.val, ?_, ?_⟩
  · intro i
    rw [W260.indep_eq_J _ (W260.gAdj (m+1) i.val) (fun u v => Iff.rfl),
      W260.indep_eq_J _ W260.pAdj (fun u v => by simp [SimpleGraph.pathGraph_adj, W260.pAdj])]
    exact W260.J_all (m+1) (m+1 - i.val) i.val (by omega)
  · intro i j hij
    constructor
    intro e
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact W260.not_iso (m+1) i j h (by omega) e
    · exact W260.not_iso (m+1) j i h (by omega) e.symm


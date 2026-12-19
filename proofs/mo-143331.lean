import OMAStatements.S_mo_143331
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_143331

inductive St where
  | lp (v : ℕ)
  | par (u v : ℕ)
  | iso (v : ℕ)
  | ser (u v : ℕ)
  | yd (v a b c : ℕ)
  | dy (a b c : ℕ)

def stepApp (G : MultiGraph) : St → Option MultiGraph
  | .lp v => if h : v < G.n then
      (if 1 ≤ G.mult ⟨v, h⟩ ⟨v, h⟩ then some (removeLoop G ⟨v, h⟩) else none) else none
  | .par u v => if h : u < G.n ∧ v < G.n then
      (if (⟨u, h.1⟩ : Fin G.n) ≠ ⟨v, h.2⟩ ∧ 2 ≤ G.mult ⟨u, h.1⟩ ⟨v, h.2⟩ then
        some (deleteEdge G ⟨u, h.1⟩ ⟨v, h.2⟩) else none) else none
  | .iso v => if h : v < G.n then
      (if deg G ⟨v, h⟩ = 0 then some (deleteVertex G ⟨v, h⟩) else none) else none
  | .ser u v => if h : u < G.n ∧ v < G.n then
      (if (⟨u, h.1⟩ : Fin G.n) ≠ ⟨v, h.2⟩ ∧ 1 ≤ G.mult ⟨u, h.1⟩ ⟨v, h.2⟩ ∧
          (deg G ⟨u, h.1⟩ ≤ 2 ∨ deg G ⟨v, h.2⟩ ≤ 2) then
        some (contractEdge G ⟨u, h.1⟩ ⟨v, h.2⟩) else none) else none
  | .yd v a b c => if h : v < G.n ∧ a < G.n ∧ b < G.n ∧ c < G.n then
      (if (⟨v, h.1⟩ : Fin G.n) ≠ ⟨a, h.2.1⟩ ∧ (⟨v, h.1⟩ : Fin G.n) ≠ ⟨b, h.2.2.1⟩ ∧
          (⟨v, h.1⟩ : Fin G.n) ≠ ⟨c, h.2.2.2⟩ ∧ (⟨a, h.2.1⟩ : Fin G.n) ≠ ⟨b, h.2.2.1⟩ ∧
          (⟨b, h.2.2.1⟩ : Fin G.n) ≠ ⟨c, h.2.2.2⟩ ∧ (⟨c, h.2.2.2⟩ : Fin G.n) ≠ ⟨a, h.2.1⟩ ∧
          G.mult ⟨v, h.1⟩ ⟨v, h.1⟩ = 0 ∧ G.mult ⟨v, h.1⟩ ⟨a, h.2.1⟩ = 1 ∧
          G.mult ⟨v, h.1⟩ ⟨b, h.2.2.1⟩ = 1 ∧ G.mult ⟨v, h.1⟩ ⟨c, h.2.2.2⟩ = 1 ∧
          (∀ x : Fin G.n, x ≠ ⟨a, h.2.1⟩ → x ≠ ⟨b, h.2.2.1⟩ → x ≠ ⟨c, h.2.2.2⟩ →
            G.mult ⟨v, h.1⟩ x = 0) then
        some (yToDelta G ⟨v, h.1⟩ ⟨a, h.2.1⟩ ⟨b, h.2.2.1⟩ ⟨c, h.2.2.2⟩) else none) else none
  | .dy a b c => if h : a < G.n ∧ b < G.n ∧ c < G.n then
      (if (⟨a, h.1⟩ : Fin G.n) ≠ ⟨b, h.2.1⟩ ∧ (⟨b, h.2.1⟩ : Fin G.n) ≠ ⟨c, h.2.2⟩ ∧
          (⟨c, h.2.2⟩ : Fin G.n) ≠ ⟨a, h.1⟩ ∧ 1 ≤ G.mult ⟨a, h.1⟩ ⟨b, h.2.1⟩ ∧
          1 ≤ G.mult ⟨b, h.2.1⟩ ⟨c, h.2.2⟩ ∧ 1 ≤ G.mult ⟨c, h.2.2⟩ ⟨a, h.1⟩ then
        some (deltaToY G ⟨a, h.1⟩ ⟨b, h.2.1⟩ ⟨c, h.2.2⟩) else none) else none

theorem stepApp_sound (G H : MultiGraph) (s : St) (hs : stepApp G s = some H) :
    YDYStep G H := by
  cases s with
  | lp v =>
    simp only [stepApp] at hs
    split_ifs at hs with h1 h2
    cases hs
    exact YDYStep.removeLoop _ _ h2
  | par u v =>
    simp only [stepApp] at hs
    split_ifs at hs with h1 h2
    cases hs
    exact YDYStep.parallelReduce _ _ _ h2.1 h2.2
  | iso v =>
    simp only [stepApp] at hs
    split_ifs at hs with h1 h2
    cases hs
    exact YDYStep.removeIsolated _ _ h2
  | ser u v =>
    simp only [stepApp] at hs
    split_ifs at hs with h1 h2
    cases hs
    exact YDYStep.seriesContract _ _ _ h2.1 h2.2.1 h2.2.2
  | yd v a b c =>
    simp only [stepApp] at hs
    split_ifs at hs with h1 h2
    cases hs
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := h2
    exact YDYStep.yToDelta _ _ _ _ _ q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11
  | dy a b c =>
    simp only [stepApp] at hs
    split_ifs at hs with h1 h2
    cases hs
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := h2
    exact YDYStep.deltaToY _ _ _ _ q1 q2 q3 q4 q5 q6

def runCb (k : ℕ) : MultiGraph → List St → Bool
  | G, [] => decide (G.n ≤ k)
  | G, s :: l => match stepApp G s with
    | some H => runCb k H l
    | none => false

theorem runCb_sound (k : ℕ) (R : ∀ G : MultiGraph, G.n ≤ k → YDYReducible G) :
    ∀ (l : List St) (G : MultiGraph), runCb k G l = true → YDYReducible G := by
  intro l
  induction l with
  | nil => intro G h; exact R G (by simpa [runCb] using h)
  | cons s l ih =>
    intro G h
    simp only [runCb] at h
    split at h
    · rename_i H hH
      exact YDYReducible.step (stepApp_sound G H s hH) (ih H h)
    · exact absurd h (by simp)

def sm (G : MultiGraph) : ℕ := ∑ u : Fin G.n, ∑ v : Fin G.n, G.mult u v

theorem dsum_lt {n : ℕ} (f g : Fin n → Fin n → ℕ) (hle : ∀ i j, f i j ≤ g i j) (i j : Fin n)
    (hlt : f i j < g i j) : ∑ u, ∑ v, f u v < ∑ u, ∑ v, g u v := by
  apply Finset.sum_lt_sum
  · intro u _; exact Finset.sum_le_sum (fun v _ => hle u v)
  · exact ⟨i, Finset.mem_univ _, Finset.sum_lt_sum (fun v _ => hle i v) ⟨j, Finset.mem_univ _, hlt⟩⟩

theorem sm_removeLoop (G : MultiGraph) (v : Fin G.n) (h : 1 ≤ G.mult v v) :
    sm (removeLoop G v) < sm G := by
  unfold sm
  refine dsum_lt (n := G.n) (removeLoop G v).mult G.mult (fun i j => ?_) v v ?_
  · simp only [removeLoop]
    split_ifs with h1
    · rcases h1 with ⟨rfl, rfl⟩; omega
    · exact le_rfl
  · simp only [removeLoop, and_self, if_true]; omega

theorem sm_deleteEdge (G : MultiGraph) (u v : Fin G.n) (_huv : u ≠ v) (h : 2 ≤ G.mult u v) :
    sm (deleteEdge G u v) < sm G := by
  unfold sm
  refine dsum_lt (n := G.n) (deleteEdge G u v).mult G.mult (fun i j => ?_) u v ?_
  · simp only [deleteEdge]
    split_ifs with h1
    · omega
    · exact le_rfl
  · simp only [deleteEdge, and_self, true_or, if_true]; omega

theorem deg_simple (G : MultiGraph) (hl : ∀ v, G.mult v v = 0)
    (hs : ∀ u v, u ≠ v → G.mult u v ≤ 1) (v : Fin G.n) :
    deg G v = (Finset.univ.filter (fun u => G.mult v u = 1)).card := by
  unfold deg
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro u _
  by_cases huv : u = v
  · subst huv; simp [hl]
  · have := hs v u (Ne.symm huv)
    rw [if_neg huv]
    rcases Nat.lt_or_ge (G.mult v u) 1 with h | h
    · have h0 : G.mult v u = 0 := by omega
      simp [h0]
    · have h1 : G.mult v u = 1 := by omega
      simp [h1]

theorem filt_sub (G : MultiGraph) (hl : ∀ v, G.mult v v = 0) (v : Fin G.n) :
    Finset.univ.filter (fun u => G.mult v u = 1) ⊆ Finset.univ.erase v := by
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  rintro rfl
  rw [hl] at hx
  exact absurd hx (by norm_num)

def kc5 : List St := [(.dy 0 1 2), (.yd 0 3 4 5), (.par 2 3), (.yd 0 2 3 4)]

theorem k5_run : runCb 4 (completeGraph 5) kc5 = true := by decide +kernel

theorem K5_red (G : MultiGraph) (hn : G.n = 5) (hK : ∀ u v, u ≠ v → G.mult u v = 1)
    (hl : ∀ v, G.mult v v = 0) (IH : ∀ H : MultiGraph, H.n ≤ 4 → YDYReducible H) :
    YDYReducible G := by
  obtain ⟨n, mult, symm⟩ := G
  simp only at hn
  subst hn
  have hm : mult = (completeGraph 5).mult := by
    funext u v
    simp only [completeGraph]
    split_ifs with h
    · subst h; exact hl u
    · exact hK u v h
  have hG : (⟨5, mult, symm⟩ : MultiGraph) = completeGraph 5 := by
    subst hm; rfl
  rw [hG]
  exact runCb_sound 4 IH kc5 _ k5_run

theorem R5_aux (n : ℕ) (hn : n ≤ 5)
    (IHn : ∀ G : MultiGraph, G.n < n → YDYReducible G) :
    ∀ S, ∀ G : MultiGraph, G.n = n → sm G = S → YDYReducible G := by
  intro S
  induction S using Nat.strong_induction_on with
  | _ S IHS =>
  intro G hGn hGS
  by_cases hL : ∃ v, 1 ≤ G.mult v v
  · obtain ⟨v, hv⟩ := hL
    exact YDYReducible.step (YDYStep.removeLoop G v hv)
      (IHS _ (hGS ▸ sm_removeLoop G v hv) _ hGn rfl)
  by_cases hP : ∃ u v, u ≠ v ∧ 2 ≤ G.mult u v
  · obtain ⟨u, v, huv, h⟩ := hP
    exact YDYReducible.step (YDYStep.parallelReduce G u v huv h)
      (IHS _ (hGS ▸ sm_deleteEdge G u v huv h) _ hGn rfl)
  push Not at hL hP
  have hl : ∀ v, G.mult v v = 0 := fun v => by have := hL v; omega
  have hs : ∀ u v, u ≠ v → G.mult u v ≤ 1 := fun u v h => by have := hP u v h; omega
  by_cases h0 : G.n = 0
  · exact YDYReducible.empty G h0
  by_cases hI : ∃ v, deg G v = 0
  · obtain ⟨v, hv⟩ := hI
    exact YDYReducible.step (YDYStep.removeIsolated G v hv) (IHn _ (by show G.n - 1 < n; omega))
  push Not at hI
  have hdeg := deg_simple G hl hs
  by_cases hS : ∃ v, deg G v ≤ 2
  · obtain ⟨v, hv⟩ := hS
    have hne : (Finset.univ.filter (fun u => G.mult v u = 1)).Nonempty := by
      rw [← Finset.card_pos, ← hdeg]; exact Nat.pos_of_ne_zero (hI v)
    obtain ⟨u, hu⟩ := hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have huv : u ≠ v := by
      rintro rfl; rw [hl] at hu; exact absurd hu (by norm_num)
    exact YDYReducible.step
      (YDYStep.seriesContract G u v huv (by rw [G.symm]; omega) (Or.inr hv))
      (IHn _ (by show G.n - 1 < n; omega))
  push Not at hS
  by_cases h3 : ∃ v, deg G v = 3
  · obtain ⟨v, hv⟩ := h3
    rw [hdeg] at hv
    obtain ⟨a, b, c, hab, hac, hbc, hF⟩ := Finset.card_eq_three.mp hv
    have mem : ∀ x, G.mult v x = 1 ↔ x = a ∨ x = b ∨ x = c := by
      intro x
      have := congrArg (x ∈ ·) hF
      simpa using this
    have hnv : ∀ x, G.mult v x = 1 → v ≠ x := by
      rintro x hx rfl; rw [hl] at hx; exact absurd hx (by norm_num)
    have hother : ∀ x, x ≠ a → x ≠ b → x ≠ c → G.mult v x = 0 := by
      intro x h1 h2 h3
      have hx : G.mult v x ≠ 1 := fun h => by
        rcases (mem x).1 h with h | h | h <;> contradiction
      by_cases hxv : x = v
      · subst hxv; exact hl x
      · have := hs v x (Ne.symm hxv); omega
    have ma := (mem a).2 (Or.inl rfl)
    have mb := (mem b).2 (Or.inr (Or.inl rfl))
    have mc := (mem c).2 (Or.inr (Or.inr rfl))
    exact YDYReducible.step
      (YDYStep.yToDelta G v a b c (hnv a ma) (hnv b mb) (hnv c mc) hab hbc (Ne.symm hac)
        (hl v) ma mb mc hother)
      (IHn _ (by show G.n - 1 < n; omega))
  push Not at h3
  have hle : ∀ v, deg G v ≤ G.n - 1 := by
    intro v; rw [hdeg]
    calc _ ≤ (Finset.univ.erase v).card := Finset.card_le_card (filt_sub G hl v)
      _ = G.n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  have hall4 : ∀ v, deg G v ≥ 4 := fun v => by have := hS v; have := h3 v; omega
  have v0 : Fin G.n := ⟨0, by omega⟩
  have hn5 : G.n = 5 := by have := hle v0; have := hall4 v0; omega
  have hK : ∀ u v, u ≠ v → G.mult u v = 1 := by
    intro u v huv
    have hc : (Finset.univ.erase u).card ≤ (Finset.univ.filter (fun w => G.mult u w = 1)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), ← hdeg]
      have := hle u; have := hall4 u; simp; omega
    have heq := Finset.eq_of_subset_of_card_le (filt_sub G hl u) hc
    have hv : v ∈ Finset.univ.filter (fun w => G.mult u w = 1) := by
      rw [heq]; simp [Ne.symm huv]
    simpa using hv
  exact K5_red G hn5 hK hl (fun H hH => IHn H (by omega))

theorem R5 : ∀ G : MultiGraph, G.n ≤ 5 → YDYReducible G := by
  have key : ∀ n, n ≤ 5 → ∀ G : MultiGraph, G.n = n → YDYReducible G := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
    intro hn G hG
    exact R5_aux n hn (fun H hH => IH H.n hH (by omega) H rfl) _ G hG rfl
  exact fun G h => key G.n h G rfl

theorem iso_trans {G H K : MultiGraph} : GraphIso G H → GraphIso H K → GraphIso G K := by
  rintro ⟨e1, h1⟩ ⟨e2, h2⟩
  exact ⟨e1.trans e2, fun u v => by simp [h1, h2]⟩

theorem deg_iso {G H : MultiGraph} (e : Fin G.n ≃ Fin H.n)
    (he : ∀ u v, H.mult (e u) (e v) = G.mult u v) (v : Fin G.n) : deg H (e v) = deg G v := by
  unfold deg
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro u _
  simp [he]

theorem skipFin_ne {n : ℕ} (v : Fin n) (i : Fin (n - 1)) : skipFin v i ≠ v := by
  intro h
  have := congrArg Fin.val h
  simp only [skipFin] at this
  split_ifs at this <;> omega

theorem skipFin_inj {n : ℕ} (v : Fin n) : Function.Injective (skipFin v) := by
  intro i j h
  have := congrArg Fin.val h
  simp only [skipFin] at this
  ext
  split_ifs at this <;> omega

theorem skipFin_surj {n : ℕ} (v : Fin n) (x : Fin n) (hx : x ≠ v) : ∃ i, skipFin v i = x := by
  have hx' : x.val ≠ v.val := fun h => hx (Fin.ext h)
  have hxn := x.isLt
  by_cases h : x.val < v.val
  · exact ⟨⟨x.val, by omega⟩, Fin.ext (by simp [skipFin, h])⟩
  · refine ⟨⟨x.val - 1, by omega⟩, Fin.ext ?_⟩
    show (if x.val - 1 < v.val then x.val - 1 else x.val - 1 + 1) = x.val
    split_ifs <;> omega

noncomputable def skipEq {n : ℕ} (v : Fin n) : Fin (n - 1) ≃ {x : Fin n // x ≠ v} :=
  Equiv.ofBijective (fun i => ⟨skipFin v i, skipFin_ne v i⟩)
    ⟨fun i j h => skipFin_inj v (congrArg Subtype.val h), by
      rintro ⟨x, hx⟩
      obtain ⟨i, hi⟩ := skipFin_surj v x hx
      exact ⟨i, Subtype.ext hi⟩⟩

noncomputable def subE {n m : ℕ} (e : Fin n ≃ Fin m) (v : Fin n) :
    {x : Fin n // x ≠ v} ≃ {y : Fin m // y ≠ e v} :=
  e.subtypeEquiv (p := fun x => x ≠ v) (q := fun y => y ≠ e v) (fun x => by simp)

noncomputable def liftE {n m : ℕ} (e : Fin n ≃ Fin m) (v : Fin n) : Fin (n - 1) ≃ Fin (m - 1) :=
  (skipEq v).trans ((subE e v).trans (skipEq (e v)).symm)

theorem skipEq_symm_spec {n : ℕ} (w : Fin n) (y : {x : Fin n // x ≠ w}) :
    skipFin w ((skipEq w).symm y) = y.val := by
  have := congrArg Subtype.val ((skipEq w).apply_symm_apply y)
  exact this

theorem liftE_spec {n m : ℕ} (e : Fin n ≃ Fin m) (v : Fin n) (i : Fin (n - 1)) :
    skipFin (e v) (liftE e v i) = e (skipFin v i) :=
  skipEq_symm_spec (e v) (subE e v (skipEq v i))

theorem yd_iso {G H : MultiGraph} (e : Fin G.n ≃ Fin H.n)
    (he : ∀ u v, H.mult (e u) (e v) = G.mult u v) (v a b c : Fin G.n) :
    GraphIso (yToDelta G v a b c) (yToDelta H (e v) (e a) (e b) (e c)) := by
  refine ⟨liftE e v, fun i j => ?_⟩
  simp only [yToDelta]
  erw [liftE_spec e v i, liftE_spec e v j]
  simp only [he, EmbeddingLike.apply_eq_iff_eq]

def extF {n m : ℕ} (e : Fin n ≃ Fin m) (i : Fin (n + 1)) : Fin (m + 1) :=
  if h : i.val < n then Fin.castSucc (e ⟨i.val, h⟩) else Fin.last m

theorem extF_inv {n m : ℕ} (e : Fin n ≃ Fin m) (i : Fin (n + 1)) :
    extF e.symm (extF e i) = i := by
  unfold extF
  by_cases h : i.val < n
  · simp [h]
  · simp [h]
    ext
    simp
    omega

def extE {n m : ℕ} (e : Fin n ≃ Fin m) : Fin (n + 1) ≃ Fin (m + 1) where
  toFun := extF e
  invFun := extF e.symm
  left_inv i := extF_inv e i
  right_inv i := by simpa using extF_inv e.symm i

theorem extE_apply {n m : ℕ} (e : Fin n ≃ Fin m) (i : Fin (n + 1)) : extE e i = extF e i := rfl

theorem dy_iso {G H : MultiGraph} (e : Fin G.n ≃ Fin H.n)
    (he : ∀ u v, H.mult (e u) (e v) = G.mult u v) (a b c : Fin G.n) :
    GraphIso (deltaToY G a b c) (deltaToY H (e a) (e b) (e c)) := by
  refine ⟨extE e, fun (i j : Fin (G.n + 1)) => ?_⟩
  show (deltaToY H (e a) (e b) (e c)).mult (extF e i) (extF e j) = (deltaToY G a b c).mult i j
  by_cases hi : i.val < G.n <;> by_cases hj : j.val < G.n <;>
    simp [deltaToY, extF, hi, hj, he]

abbrev multN (H : MultiGraph) (a b : ℕ) : ℕ :=
  if h : a < H.n ∧ b < H.n then H.mult ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

abbrev isoOK (G H : MultiGraph) (l : List ℕ) : Prop :=
  G.n = H.n ∧ (∀ u : Fin G.n, l.getD u.val 0 < H.n) ∧
  (∀ u v : Fin G.n, l.getD u.val 0 = l.getD v.val 0 → u = v) ∧
  ∀ u v : Fin G.n, multN H (l.getD u.val 0) (l.getD v.val 0) = G.mult u v

theorem isoOK_sound (G H : MultiGraph) (l : List ℕ) (h : isoOK G H l) : GraphIso G H := by
  obtain ⟨hn, hlt, hinj, hm⟩ := h
  let f : Fin G.n → Fin H.n := fun u => ⟨l.getD u.val 0, hlt u⟩
  have finj : Function.Injective f := fun u v huv => hinj u v (congrArg Fin.val huv)
  have fbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨finj, by simp [hn]⟩
  refine ⟨Equiv.ofBijective f fbij, fun u v => ?_⟩
  have := hm u v
  simp only [multN, hlt u, hlt v, and_self, dite_true] at this
  simpa [f] using this

def yT : List (List (ℕ × List ℕ)) := [
  [(0, []), (0, []), (0, []), (0, []), (0, []), (0, [])],
  [(0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, [0, 1, 2, 3, 4, 5])],
  [(5, [0, 1, 2, 3, 4, 5, 6]), (0, []), (0, []), (0, []), (0, []), (0, []), (1, [0, 3, 4, 1, 2, 5, 6]), (1, [0, 1, 2, 3, 4, 5, 6])],
  [(0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (1, [3, 4, 5, 0, 1, 2, 6]), (1, [0, 1, 2, 3, 4, 5, 6])],
  [(2, [7, 1, 6, 3, 5, 4, 2, 0]), (2, [7, 1, 6, 5, 3, 4, 0, 2]), (0, []), (2, [7, 6, 5, 1, 3, 0, 4, 2]), (0, []), (0, []), (2, [1, 3, 5, 0, 2, 4, 6, 7]), (2, [1, 0, 2, 3, 5, 4, 6, 7]), (2, [0, 1, 2, 3, 4, 5, 6, 7])],
  [(0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, [])],
  [(4, [0, 8, 1, 7, 2, 5, 4, 6, 3]), (4, [0, 8, 1, 2, 7, 5, 6, 4, 3]), (4, [0, 8, 2, 1, 7, 5, 6, 3, 4]), (4, [0, 1, 2, 8, 7, 6, 5, 4, 3]), (4, [0, 2, 1, 8, 7, 6, 5, 3, 4]), (4, [2, 0, 1, 8, 7, 6, 3, 5, 4]), (4, [2, 4, 5, 0, 1, 3, 6, 7, 8]), (4, [2, 0, 1, 4, 5, 3, 6, 7, 8]), (4, [0, 2, 1, 4, 3, 5, 6, 7, 8]), (4, [0, 1, 2, 3, 4, 5, 6, 7, 8])]]

def dT : List (List (ℕ × ℕ × ℕ × ℕ × List ℕ)) := [
  [(0, 1, 2, 1, [0, 1, 2, 3, 4, 5, 6]),
    (0, 1, 3, 1, [0, 1, 3, 2, 4, 5, 6]),
    (0, 1, 4, 1, [0, 1, 3, 4, 2, 5, 6]),
    (0, 1, 5, 1, [0, 1, 3, 4, 5, 2, 6]),
    (0, 2, 1, 1, [0, 1, 2, 3, 4, 5, 6]),
    (0, 2, 3, 1, [0, 3, 1, 2, 4, 5, 6]),
    (0, 2, 4, 1, [0, 3, 1, 4, 2, 5, 6]),
    (0, 2, 5, 1, [0, 3, 1, 4, 5, 2, 6]),
    (0, 3, 1, 1, [0, 1, 3, 2, 4, 5, 6]),
    (0, 3, 2, 1, [0, 3, 1, 2, 4, 5, 6]),
    (0, 3, 4, 1, [0, 3, 4, 1, 2, 5, 6]),
    (0, 3, 5, 1, [0, 3, 4, 1, 5, 2, 6]),
    (0, 4, 1, 1, [0, 1, 3, 4, 2, 5, 6]),
    (0, 4, 2, 1, [0, 3, 1, 4, 2, 5, 6]),
    (0, 4, 3, 1, [0, 3, 4, 1, 2, 5, 6]),
    (0, 4, 5, 1, [0, 3, 4, 5, 1, 2, 6]),
    (0, 5, 1, 1, [0, 1, 3, 4, 5, 2, 6]),
    (0, 5, 2, 1, [0, 3, 1, 4, 5, 2, 6]),
    (0, 5, 3, 1, [0, 3, 4, 1, 5, 2, 6]),
    (0, 5, 4, 1, [0, 3, 4, 5, 1, 2, 6]),
    (1, 0, 2, 1, [0, 1, 2, 3, 4, 5, 6]),
    (1, 0, 3, 1, [0, 1, 3, 2, 4, 5, 6]),
    (1, 0, 4, 1, [0, 1, 3, 4, 2, 5, 6]),
    (1, 0, 5, 1, [0, 1, 3, 4, 5, 2, 6]),
    (1, 2, 0, 1, [0, 1, 2, 3, 4, 5, 6]),
    (1, 2, 3, 1, [3, 0, 1, 2, 4, 5, 6]),
    (1, 2, 4, 1, [3, 0, 1, 4, 2, 5, 6]),
    (1, 2, 5, 1, [3, 0, 1, 4, 5, 2, 6]),
    (1, 3, 0, 1, [0, 1, 3, 2, 4, 5, 6]),
    (1, 3, 2, 1, [3, 0, 1, 2, 4, 5, 6]),
    (1, 3, 4, 1, [3, 0, 4, 1, 2, 5, 6]),
    (1, 3, 5, 1, [3, 0, 4, 1, 5, 2, 6]),
    (1, 4, 0, 1, [0, 1, 3, 4, 2, 5, 6]),
    (1, 4, 2, 1, [3, 0, 1, 4, 2, 5, 6]),
    (1, 4, 3, 1, [3, 0, 4, 1, 2, 5, 6]),
    (1, 4, 5, 1, [3, 0, 4, 5, 1, 2, 6]),
    (1, 5, 0, 1, [0, 1, 3, 4, 5, 2, 6]),
    (1, 5, 2, 1, [3, 0, 1, 4, 5, 2, 6]),
    (1, 5, 3, 1, [3, 0, 4, 1, 5, 2, 6]),
    (1, 5, 4, 1, [3, 0, 4, 5, 1, 2, 6]),
    (2, 0, 1, 1, [0, 1, 2, 3, 4, 5, 6]),
    (2, 0, 3, 1, [0, 3, 1, 2, 4, 5, 6]),
    (2, 0, 4, 1, [0, 3, 1, 4, 2, 5, 6]),
    (2, 0, 5, 1, [0, 3, 1, 4, 5, 2, 6]),
    (2, 1, 0, 1, [0, 1, 2, 3, 4, 5, 6]),
    (2, 1, 3, 1, [3, 0, 1, 2, 4, 5, 6]),
    (2, 1, 4, 1, [3, 0, 1, 4, 2, 5, 6]),
    (2, 1, 5, 1, [3, 0, 1, 4, 5, 2, 6]),
    (2, 3, 0, 1, [0, 3, 1, 2, 4, 5, 6]),
    (2, 3, 1, 1, [3, 0, 1, 2, 4, 5, 6]),
    (2, 3, 4, 1, [3, 4, 0, 1, 2, 5, 6]),
    (2, 3, 5, 1, [3, 4, 0, 1, 5, 2, 6]),
    (2, 4, 0, 1, [0, 3, 1, 4, 2, 5, 6]),
    (2, 4, 1, 1, [3, 0, 1, 4, 2, 5, 6]),
    (2, 4, 3, 1, [3, 4, 0, 1, 2, 5, 6]),
    (2, 4, 5, 1, [3, 4, 0, 5, 1, 2, 6]),
    (2, 5, 0, 1, [0, 3, 1, 4, 5, 2, 6]),
    (2, 5, 1, 1, [3, 0, 1, 4, 5, 2, 6]),
    (2, 5, 3, 1, [3, 4, 0, 1, 5, 2, 6]),
    (2, 5, 4, 1, [3, 4, 0, 5, 1, 2, 6]),
    (3, 0, 1, 1, [0, 1, 3, 2, 4, 5, 6]),
    (3, 0, 2, 1, [0, 3, 1, 2, 4, 5, 6]),
    (3, 0, 4, 1, [0, 3, 4, 1, 2, 5, 6]),
    (3, 0, 5, 1, [0, 3, 4, 1, 5, 2, 6]),
    (3, 1, 0, 1, [0, 1, 3, 2, 4, 5, 6]),
    (3, 1, 2, 1, [3, 0, 1, 2, 4, 5, 6]),
    (3, 1, 4, 1, [3, 0, 4, 1, 2, 5, 6]),
    (3, 1, 5, 1, [3, 0, 4, 1, 5, 2, 6]),
    (3, 2, 0, 1, [0, 3, 1, 2, 4, 5, 6]),
    (3, 2, 1, 1, [3, 0, 1, 2, 4, 5, 6]),
    (3, 2, 4, 1, [3, 4, 0, 1, 2, 5, 6]),
    (3, 2, 5, 1, [3, 4, 0, 1, 5, 2, 6]),
    (3, 4, 0, 1, [0, 3, 4, 1, 2, 5, 6]),
    (3, 4, 1, 1, [3, 0, 4, 1, 2, 5, 6]),
    (3, 4, 2, 1, [3, 4, 0, 1, 2, 5, 6]),
    (3, 4, 5, 1, [3, 4, 5, 0, 1, 2, 6]),
    (3, 5, 0, 1, [0, 3, 4, 1, 5, 2, 6]),
    (3, 5, 1, 1, [3, 0, 4, 1, 5, 2, 6]),
    (3, 5, 2, 1, [3, 4, 0, 1, 5, 2, 6]),
    (3, 5, 4, 1, [3, 4, 5, 0, 1, 2, 6]),
    (4, 0, 1, 1, [0, 1, 3, 4, 2, 5, 6]),
    (4, 0, 2, 1, [0, 3, 1, 4, 2, 5, 6]),
    (4, 0, 3, 1, [0, 3, 4, 1, 2, 5, 6]),
    (4, 0, 5, 1, [0, 3, 4, 5, 1, 2, 6]),
    (4, 1, 0, 1, [0, 1, 3, 4, 2, 5, 6]),
    (4, 1, 2, 1, [3, 0, 1, 4, 2, 5, 6]),
    (4, 1, 3, 1, [3, 0, 4, 1, 2, 5, 6]),
    (4, 1, 5, 1, [3, 0, 4, 5, 1, 2, 6]),
    (4, 2, 0, 1, [0, 3, 1, 4, 2, 5, 6]),
    (4, 2, 1, 1, [3, 0, 1, 4, 2, 5, 6]),
    (4, 2, 3, 1, [3, 4, 0, 1, 2, 5, 6]),
    (4, 2, 5, 1, [3, 4, 0, 5, 1, 2, 6]),
    (4, 3, 0, 1, [0, 3, 4, 1, 2, 5, 6]),
    (4, 3, 1, 1, [3, 0, 4, 1, 2, 5, 6]),
    (4, 3, 2, 1, [3, 4, 0, 1, 2, 5, 6]),
    (4, 3, 5, 1, [3, 4, 5, 0, 1, 2, 6]),
    (4, 5, 0, 1, [0, 3, 4, 5, 1, 2, 6]),
    (4, 5, 1, 1, [3, 0, 4, 5, 1, 2, 6]),
    (4, 5, 2, 1, [3, 4, 0, 5, 1, 2, 6]),
    (4, 5, 3, 1, [3, 4, 5, 0, 1, 2, 6]),
    (5, 0, 1, 1, [0, 1, 3, 4, 5, 2, 6]),
    (5, 0, 2, 1, [0, 3, 1, 4, 5, 2, 6]),
    (5, 0, 3, 1, [0, 3, 4, 1, 5, 2, 6]),
    (5, 0, 4, 1, [0, 3, 4, 5, 1, 2, 6]),
    (5, 1, 0, 1, [0, 1, 3, 4, 5, 2, 6]),
    (5, 1, 2, 1, [3, 0, 1, 4, 5, 2, 6]),
    (5, 1, 3, 1, [3, 0, 4, 1, 5, 2, 6]),
    (5, 1, 4, 1, [3, 0, 4, 5, 1, 2, 6]),
    (5, 2, 0, 1, [0, 3, 1, 4, 5, 2, 6]),
    (5, 2, 1, 1, [3, 0, 1, 4, 5, 2, 6]),
    (5, 2, 3, 1, [3, 4, 0, 1, 5, 2, 6]),
    (5, 2, 4, 1, [3, 4, 0, 5, 1, 2, 6]),
    (5, 3, 0, 1, [0, 3, 4, 1, 5, 2, 6]),
    (5, 3, 1, 1, [3, 0, 4, 1, 5, 2, 6]),
    (5, 3, 2, 1, [3, 4, 0, 1, 5, 2, 6]),
    (5, 3, 4, 1, [3, 4, 5, 0, 1, 2, 6]),
    (5, 4, 0, 1, [0, 3, 4, 5, 1, 2, 6]),
    (5, 4, 1, 1, [3, 0, 4, 5, 1, 2, 6]),
    (5, 4, 2, 1, [3, 4, 0, 5, 1, 2, 6]),
    (5, 4, 3, 1, [3, 4, 5, 0, 1, 2, 6])],
  [(0, 3, 4, 2, [0, 1, 2, 3, 4, 5, 6, 7]),
    (0, 3, 5, 2, [0, 1, 2, 3, 5, 4, 6, 7]),
    (0, 4, 3, 2, [0, 1, 2, 3, 4, 5, 6, 7]),
    (0, 4, 5, 2, [0, 1, 2, 5, 3, 4, 6, 7]),
    (0, 5, 3, 2, [0, 1, 2, 3, 5, 4, 6, 7]),
    (0, 5, 4, 2, [0, 1, 2, 5, 3, 4, 6, 7]),
    (1, 3, 4, 2, [1, 0, 2, 3, 4, 5, 6, 7]),
    (1, 3, 5, 2, [1, 0, 2, 3, 5, 4, 6, 7]),
    (1, 4, 3, 2, [1, 0, 2, 3, 4, 5, 6, 7]),
    (1, 4, 5, 2, [1, 0, 2, 5, 3, 4, 6, 7]),
    (1, 5, 3, 2, [1, 0, 2, 3, 5, 4, 6, 7]),
    (1, 5, 4, 2, [1, 0, 2, 5, 3, 4, 6, 7]),
    (2, 3, 4, 2, [1, 2, 0, 3, 4, 5, 6, 7]),
    (2, 3, 5, 2, [1, 2, 0, 3, 5, 4, 6, 7]),
    (2, 4, 3, 2, [1, 2, 0, 3, 4, 5, 6, 7]),
    (2, 4, 5, 2, [1, 2, 0, 5, 3, 4, 6, 7]),
    (2, 5, 3, 2, [1, 2, 0, 3, 5, 4, 6, 7]),
    (2, 5, 4, 2, [1, 2, 0, 5, 3, 4, 6, 7]),
    (3, 0, 4, 2, [0, 1, 2, 3, 4, 5, 6, 7]),
    (3, 0, 5, 2, [0, 1, 2, 3, 5, 4, 6, 7]),
    (3, 1, 4, 2, [1, 0, 2, 3, 4, 5, 6, 7]),
    (3, 1, 5, 2, [1, 0, 2, 3, 5, 4, 6, 7]),
    (3, 2, 4, 2, [1, 2, 0, 3, 4, 5, 6, 7]),
    (3, 2, 5, 2, [1, 2, 0, 3, 5, 4, 6, 7]),
    (3, 4, 0, 2, [0, 1, 2, 3, 4, 5, 6, 7]),
    (3, 4, 1, 2, [1, 0, 2, 3, 4, 5, 6, 7]),
    (3, 4, 2, 2, [1, 2, 0, 3, 4, 5, 6, 7]),
    (3, 4, 5, 3, [0, 1, 2, 3, 4, 5, 6, 7]),
    (3, 5, 0, 2, [0, 1, 2, 3, 5, 4, 6, 7]),
    (3, 5, 1, 2, [1, 0, 2, 3, 5, 4, 6, 7]),
    (3, 5, 2, 2, [1, 2, 0, 3, 5, 4, 6, 7]),
    (3, 5, 4, 3, [0, 1, 2, 3, 4, 5, 6, 7]),
    (4, 0, 3, 2, [0, 1, 2, 3, 4, 5, 6, 7]),
    (4, 0, 5, 2, [0, 1, 2, 5, 3, 4, 6, 7]),
    (4, 1, 3, 2, [1, 0, 2, 3, 4, 5, 6, 7]),
    (4, 1, 5, 2, [1, 0, 2, 5, 3, 4, 6, 7]),
    (4, 2, 3, 2, [1, 2, 0, 3, 4, 5, 6, 7]),
    (4, 2, 5, 2, [1, 2, 0, 5, 3, 4, 6, 7]),
    (4, 3, 0, 2, [0, 1, 2, 3, 4, 5, 6, 7]),
    (4, 3, 1, 2, [1, 0, 2, 3, 4, 5, 6, 7]),
    (4, 3, 2, 2, [1, 2, 0, 3, 4, 5, 6, 7]),
    (4, 3, 5, 3, [0, 1, 2, 3, 4, 5, 6, 7]),
    (4, 5, 0, 2, [0, 1, 2, 5, 3, 4, 6, 7]),
    (4, 5, 1, 2, [1, 0, 2, 5, 3, 4, 6, 7]),
    (4, 5, 2, 2, [1, 2, 0, 5, 3, 4, 6, 7]),
    (4, 5, 3, 3, [0, 1, 2, 3, 4, 5, 6, 7]),
    (5, 0, 3, 2, [0, 1, 2, 3, 5, 4, 6, 7]),
    (5, 0, 4, 2, [0, 1, 2, 5, 3, 4, 6, 7]),
    (5, 1, 3, 2, [1, 0, 2, 3, 5, 4, 6, 7]),
    (5, 1, 4, 2, [1, 0, 2, 5, 3, 4, 6, 7]),
    (5, 2, 3, 2, [1, 2, 0, 3, 5, 4, 6, 7]),
    (5, 2, 4, 2, [1, 2, 0, 5, 3, 4, 6, 7]),
    (5, 3, 0, 2, [0, 1, 2, 3, 5, 4, 6, 7]),
    (5, 3, 1, 2, [1, 0, 2, 3, 5, 4, 6, 7]),
    (5, 3, 2, 2, [1, 2, 0, 3, 5, 4, 6, 7]),
    (5, 3, 4, 3, [0, 1, 2, 3, 4, 5, 6, 7]),
    (5, 4, 0, 2, [0, 1, 2, 5, 3, 4, 6, 7]),
    (5, 4, 1, 2, [1, 0, 2, 5, 3, 4, 6, 7]),
    (5, 4, 2, 2, [1, 2, 0, 5, 3, 4, 6, 7]),
    (5, 4, 3, 3, [0, 1, 2, 3, 4, 5, 6, 7])],
  [(1, 3, 5, 4, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
    (1, 4, 5, 4, [0, 1, 2, 4, 3, 5, 6, 7, 8]),
    (1, 5, 3, 4, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
    (1, 5, 4, 4, [0, 1, 2, 4, 3, 5, 6, 7, 8]),
    (2, 3, 5, 4, [0, 2, 1, 3, 4, 5, 6, 7, 8]),
    (2, 4, 5, 4, [0, 2, 1, 4, 3, 5, 6, 7, 8]),
    (2, 5, 3, 4, [0, 2, 1, 3, 4, 5, 6, 7, 8]),
    (2, 5, 4, 4, [0, 2, 1, 4, 3, 5, 6, 7, 8]),
    (3, 1, 5, 4, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
    (3, 2, 5, 4, [0, 2, 1, 3, 4, 5, 6, 7, 8]),
    (3, 5, 1, 4, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
    (3, 5, 2, 4, [0, 2, 1, 3, 4, 5, 6, 7, 8]),
    (4, 1, 5, 4, [0, 1, 2, 4, 3, 5, 6, 7, 8]),
    (4, 2, 5, 4, [0, 2, 1, 4, 3, 5, 6, 7, 8]),
    (4, 5, 1, 4, [0, 1, 2, 4, 3, 5, 6, 7, 8]),
    (4, 5, 2, 4, [0, 2, 1, 4, 3, 5, 6, 7, 8]),
    (5, 1, 3, 4, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
    (5, 1, 4, 4, [0, 1, 2, 4, 3, 5, 6, 7, 8]),
    (5, 2, 3, 4, [0, 2, 1, 3, 4, 5, 6, 7, 8]),
    (5, 2, 4, 4, [0, 2, 1, 4, 3, 5, 6, 7, 8]),
    (5, 3, 1, 4, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
    (5, 3, 2, 4, [0, 2, 1, 3, 4, 5, 6, 7, 8]),
    (5, 4, 1, 4, [0, 1, 2, 4, 3, 5, 6, 7, 8]),
    (5, 4, 2, 4, [0, 2, 1, 4, 3, 5, 6, 7, 8])],
  [],
  [(2, 4, 5, 6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
    (2, 5, 4, 6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
    (4, 2, 5, 6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
    (4, 5, 2, 6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
    (5, 2, 4, 6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
    (5, 4, 2, 6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])],
  [(0, 2, 4, 2, [7, 1, 6, 3, 5, 4, 2, 0]),
    (0, 3, 4, 2, [7, 1, 3, 6, 5, 4, 2, 0]),
    (0, 4, 2, 2, [7, 1, 6, 3, 5, 4, 2, 0]),
    (0, 4, 3, 2, [7, 1, 3, 6, 5, 4, 2, 0]),
    (0, 4, 5, 2, [7, 1, 3, 4, 5, 6, 2, 0]),
    (0, 5, 4, 2, [7, 1, 3, 4, 5, 6, 2, 0]),
    (1, 2, 4, 2, [1, 7, 6, 3, 5, 4, 2, 0]),
    (1, 3, 4, 2, [1, 7, 3, 6, 5, 4, 2, 0]),
    (1, 4, 2, 2, [1, 7, 6, 3, 5, 4, 2, 0]),
    (1, 4, 3, 2, [1, 7, 3, 6, 5, 4, 2, 0]),
    (1, 4, 5, 2, [1, 7, 3, 4, 5, 6, 2, 0]),
    (1, 5, 4, 2, [1, 7, 3, 4, 5, 6, 2, 0]),
    (2, 0, 4, 2, [7, 1, 6, 3, 5, 4, 2, 0]),
    (2, 1, 4, 2, [1, 7, 6, 3, 5, 4, 2, 0]),
    (2, 4, 0, 2, [7, 1, 6, 3, 5, 4, 2, 0]),
    (2, 4, 1, 2, [1, 7, 6, 3, 5, 4, 2, 0]),
    (2, 4, 6, 2, [1, 2, 6, 3, 5, 4, 7, 0]),
    (2, 6, 4, 2, [1, 2, 6, 3, 5, 4, 7, 0]),
    (3, 0, 4, 2, [7, 1, 3, 6, 5, 4, 2, 0]),
    (3, 1, 4, 2, [1, 7, 3, 6, 5, 4, 2, 0]),
    (3, 4, 0, 2, [7, 1, 3, 6, 5, 4, 2, 0]),
    (3, 4, 1, 2, [1, 7, 3, 6, 5, 4, 2, 0]),
    (3, 4, 6, 2, [1, 2, 3, 6, 5, 4, 7, 0]),
    (3, 6, 4, 2, [1, 2, 3, 6, 5, 4, 7, 0]),
    (4, 0, 2, 2, [7, 1, 6, 3, 5, 4, 2, 0]),
    (4, 0, 3, 2, [7, 1, 3, 6, 5, 4, 2, 0]),
    (4, 0, 5, 2, [7, 1, 3, 4, 5, 6, 2, 0]),
    (4, 1, 2, 2, [1, 7, 6, 3, 5, 4, 2, 0]),
    (4, 1, 3, 2, [1, 7, 3, 6, 5, 4, 2, 0]),
    (4, 1, 5, 2, [1, 7, 3, 4, 5, 6, 2, 0]),
    (4, 2, 0, 2, [7, 1, 6, 3, 5, 4, 2, 0]),
    (4, 2, 1, 2, [1, 7, 6, 3, 5, 4, 2, 0]),
    (4, 2, 6, 2, [1, 2, 6, 3, 5, 4, 7, 0]),
    (4, 3, 0, 2, [7, 1, 3, 6, 5, 4, 2, 0]),
    (4, 3, 1, 2, [1, 7, 3, 6, 5, 4, 2, 0]),
    (4, 3, 6, 2, [1, 2, 3, 6, 5, 4, 7, 0]),
    (4, 5, 0, 2, [7, 1, 3, 4, 5, 6, 2, 0]),
    (4, 5, 1, 2, [1, 7, 3, 4, 5, 6, 2, 0]),
    (4, 5, 6, 2, [1, 2, 3, 4, 5, 6, 7, 0]),
    (4, 6, 2, 2, [1, 2, 6, 3, 5, 4, 7, 0]),
    (4, 6, 3, 2, [1, 2, 3, 6, 5, 4, 7, 0]),
    (4, 6, 5, 2, [1, 2, 3, 4, 5, 6, 7, 0]),
    (5, 0, 4, 2, [7, 1, 3, 4, 5, 6, 2, 0]),
    (5, 1, 4, 2, [1, 7, 3, 4, 5, 6, 2, 0]),
    (5, 4, 0, 2, [7, 1, 3, 4, 5, 6, 2, 0]),
    (5, 4, 1, 2, [1, 7, 3, 4, 5, 6, 2, 0]),
    (5, 4, 6, 2, [1, 2, 3, 4, 5, 6, 7, 0]),
    (5, 6, 4, 2, [1, 2, 3, 4, 5, 6, 7, 0]),
    (6, 2, 4, 2, [1, 2, 6, 3, 5, 4, 7, 0]),
    (6, 3, 4, 2, [1, 2, 3, 6, 5, 4, 7, 0]),
    (6, 4, 2, 2, [1, 2, 6, 3, 5, 4, 7, 0]),
    (6, 4, 3, 2, [1, 2, 3, 6, 5, 4, 7, 0]),
    (6, 4, 5, 2, [1, 2, 3, 4, 5, 6, 7, 0]),
    (6, 5, 4, 2, [1, 2, 3, 4, 5, 6, 7, 0])],
  []]

def cV0 : List (List St) := [[],
  [],
  [],
  [],
  [],
  []]

def cC0 : List (List (List St)) := [[[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []]]

def cE0 : List (List (List St)) := [[[], [(.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.dy 0 1 3), (.yd 0 2 4 6), (.par 1 3), (.yd 0 3 4 5)], [(.dy 0 1 3), (.yd 0 4 5 6), (.par 3 4), (.dy 0 1 3), (.yd 0 4 5 6), (.par 3 4), (.yd 0 1 3 5)], [(.dy 0 1 2), (.yd 0 4 5 6), (.par 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)], [(.dy 0 1 2), (.yd 0 3 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [(.dy 0 1 2), (.yd 0 3 4 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)]],
  [[(.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.dy 0 1 3), (.yd 0 2 4 6), (.par 1 3), (.yd 0 3 4 5)], [], [(.dy 0 1 3), (.yd 1 4 5 6), (.par 3 4), (.dy 0 1 3), (.yd 0 4 5 6), (.par 3 4), (.yd 0 1 3 5)], [(.dy 0 1 2), (.yd 1 4 5 6), (.par 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)], [(.dy 0 1 2), (.yd 1 3 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [(.dy 0 1 2), (.yd 1 3 4 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)]],
  [[(.dy 0 1 3), (.yd 0 4 5 6), (.par 3 4), (.dy 0 1 3), (.yd 0 4 5 6), (.par 3 4), (.yd 0 1 3 5)], [(.dy 0 1 3), (.yd 1 4 5 6), (.par 3 4), (.dy 0 1 3), (.yd 0 4 5 6), (.par 3 4), (.yd 0 1 3 5)], [], [(.dy 0 1 2), (.yd 2 4 5 6), (.par 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)], [(.dy 0 1 2), (.yd 2 3 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [(.dy 0 1 2), (.yd 2 3 4 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)]],
  [[(.dy 0 1 2), (.yd 0 4 5 6), (.par 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)], [(.dy 0 1 2), (.yd 1 4 5 6), (.par 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)], [(.dy 0 1 2), (.yd 2 4 5 6), (.par 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)], [], [(.dy 0 1 3), (.yd 3 2 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [(.dy 0 1 3), (.yd 3 2 4 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)]],
  [[(.dy 0 1 2), (.yd 0 3 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [(.dy 0 1 2), (.yd 1 3 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [(.dy 0 1 2), (.yd 2 3 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [(.dy 0 1 3), (.yd 3 2 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [], [(.dy 0 1 4), (.yd 4 2 3 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)]],
  [[(.dy 0 1 2), (.yd 0 3 4 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [(.dy 0 1 2), (.yd 1 3 4 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [(.dy 0 1 2), (.yd 2 3 4 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [(.dy 0 1 3), (.yd 3 2 4 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [(.dy 0 1 4), (.yd 4 2 3 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], []]]

def cV1 : List (List St) := [[(.ser 0 5)],
  [(.ser 0 5)],
  [(.ser 0 5)],
  [(.yd 0 3 4 5)],
  [(.yd 0 3 4 5)],
  [(.yd 0 3 4 5)],
  [(.yd 0 3 4 5)]]

def cC1 : List (List (List St)) := [[[], [], [], [(.par 0 3), (.par 0 4), (.yd 5 0 1 2)], [(.par 0 3), (.par 0 4), (.yd 5 0 1 2)], [(.par 0 3), (.par 0 4), (.yd 5 0 1 2)], [(.dy 0 1 3), (.yd 1 4 5 6), (.par 3 4), (.dy 0 1 3), (.yd 0 4 5 6), (.par 3 4), (.yd 0 1 3 5)]],
  [[], [], [], [(.par 1 3), (.par 1 4), (.yd 5 0 1 2)], [(.par 1 3), (.par 1 4), (.yd 5 0 1 2)], [(.par 1 3), (.par 1 4), (.yd 5 0 1 2)], [(.dy 0 1 3), (.yd 0 4 5 6), (.par 3 4), (.dy 0 1 3), (.yd 0 4 5 6), (.par 3 4), (.yd 0 1 3 5)]],
  [[], [], [], [(.par 2 3), (.par 2 4), (.yd 5 0 1 2)], [(.par 2 3), (.par 2 4), (.yd 5 0 1 2)], [(.par 2 3), (.par 2 4), (.yd 5 0 1 2)], [(.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.dy 0 1 3), (.yd 0 2 4 6), (.par 1 3), (.yd 0 3 4 5)]],
  [[(.par 2 3), (.par 2 4), (.yd 5 0 1 2)], [(.par 2 3), (.par 2 4), (.yd 5 0 1 2)], [(.par 2 3), (.par 2 4), (.yd 5 0 1 2)], [], [(.par 0 3), (.par 1 3), (.par 2 3), (.par 3 4), (.yd 0 3 4 5)], [(.par 0 3), (.par 1 3), (.par 2 3), (.par 3 4), (.yd 0 3 4 5)], []],
  [[(.par 2 3), (.par 3 4), (.yd 5 0 1 3)], [(.par 2 3), (.par 3 4), (.yd 5 0 1 3)], [(.par 2 3), (.par 3 4), (.yd 5 0 1 3)], [(.par 0 3), (.par 1 3), (.par 2 3), (.par 3 4), (.yd 0 3 4 5)], [], [(.par 0 4), (.par 1 4), (.par 2 4), (.par 3 4), (.yd 0 3 4 5)], []],
  [[(.par 2 4), (.par 3 4), (.yd 5 0 1 4)], [(.par 2 4), (.par 3 4), (.yd 5 0 1 4)], [(.par 2 4), (.par 3 4), (.yd 5 0 1 4)], [(.par 0 4), (.par 1 4), (.par 2 4), (.par 3 4), (.yd 0 3 4 5)], [(.par 0 4), (.par 1 4), (.par 2 4), (.par 3 4), (.yd 0 3 4 5)], [], []],
  [[(.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.dy 0 1 3), (.yd 0 2 4 6), (.par 1 3), (.yd 0 3 4 5)], [(.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.dy 0 1 3), (.yd 0 2 4 6), (.par 1 3), (.yd 0 3 4 5)], [(.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.dy 0 1 3), (.yd 0 2 4 6), (.par 1 3), (.yd 0 3 4 5)], [], [], [], []]]

def cE1 : List (List (List St)) := [[[], [], [], [(.yd 0 4 5 6), (.par 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)], [(.yd 0 3 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [(.yd 0 3 4 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [(.ser 1 6), (.yd 0 3 4 5)]],
  [[], [], [], [(.yd 1 4 5 6), (.par 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)], [(.yd 1 3 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [(.yd 1 3 4 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [(.ser 0 6), (.yd 1 3 4 5)]],
  [[], [], [], [(.yd 2 4 5 6), (.par 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)], [(.yd 2 3 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [(.yd 2 3 4 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [(.ser 0 6), (.yd 2 3 4 5)]],
  [[(.yd 0 4 5 6), (.par 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)], [(.yd 1 4 5 6), (.par 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)], [(.yd 2 4 5 6), (.par 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)], [], [(.yd 6 0 1 2), (.dy 0 1 3), (.yd 3 2 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [(.yd 6 0 1 2), (.dy 0 1 3), (.yd 3 2 4 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], []],
  [[(.yd 0 3 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [(.yd 1 3 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [(.yd 2 3 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [(.yd 6 0 1 2), (.dy 0 1 3), (.yd 3 2 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [], [(.yd 6 0 1 2), (.dy 0 1 4), (.yd 4 2 3 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], []],
  [[(.yd 0 3 4 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [(.yd 1 3 4 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [(.yd 2 3 4 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [(.yd 6 0 1 2), (.dy 0 1 3), (.yd 3 2 4 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [(.yd 6 0 1 2), (.dy 0 1 4), (.yd 4 2 3 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [], []],
  [[(.ser 1 6), (.yd 0 3 4 5)], [(.ser 0 6), (.yd 1 3 4 5)], [(.ser 0 6), (.yd 2 3 4 5)], [], [], [], []]]

def cV2 : List (List St) := [[(.ser 0 5), (.ser 2 5)],
  [(.ser 0 5), (.yd 0 1 4 5)],
  [(.ser 0 5), (.yd 0 1 4 5)],
  [(.ser 0 6), (.yd 0 3 4 5)],
  [(.ser 0 6), (.yd 0 3 4 5)],
  [(.ser 5 0), (.yd 0 2 3 4)],
  [(.ser 5 0), (.yd 0 2 3 4)],
  [(.ser 5 0), (.yd 2 0 1 4)]]

def cC2 : List (List (List St)) := [[[], [], [], [], [], [(.yd 5 0 1 2), (.par 0 1), (.par 0 2), (.yd 5 0 3 4)], [(.yd 6 0 3 4), (.dy 0 1 3), (.yd 1 4 5 6), (.par 3 4), (.dy 0 1 3), (.yd 0 4 5 6), (.par 3 4), (.yd 0 1 3 5)], [(.yd 6 0 1 2), (.dy 0 1 3), (.yd 3 2 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)]],
  [[], [], [], [(.par 1 4), (.yd 5 0 1 2), (.par 1 2), (.yd 5 0 1 3)], [(.par 1 4), (.yd 5 0 1 2), (.par 1 2), (.yd 5 0 1 3)], [(.par 1 3), (.par 1 4), (.yd 0 1 5 6), (.par 0 4), (.yd 2 0 1 5)], [(.yd 0 1 5 6), (.par 0 4), (.dy 0 1 2), (.yd 1 3 4 6), (.par 2 3), (.yd 1 3 4 5)], []],
  [[], [], [], [(.par 2 4), (.yd 5 0 1 2), (.par 1 2), (.yd 5 0 2 3)], [(.par 2 4), (.yd 5 0 1 2), (.par 1 2), (.yd 5 0 2 3)], [(.par 2 3), (.par 2 4), (.yd 0 2 5 6), (.par 1 4), (.yd 2 0 1 5)], [(.yd 0 2 5 6), (.par 1 4), (.dy 0 1 2), (.yd 0 3 4 6), (.par 2 3), (.yd 1 3 4 5)], []],
  [[], [(.par 2 4), (.yd 5 0 1 2), (.par 1 2), (.yd 5 0 2 3)], [(.par 2 4), (.yd 5 0 1 2), (.par 1 2), (.yd 5 0 2 3)], [], [], [(.par 1 3), (.par 2 3), (.yd 0 3 5 6), (.par 2 5), (.yd 0 2 3 4)], [], [(.yd 0 3 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)]],
  [[], [(.par 3 4), (.yd 5 0 1 3), (.par 1 3), (.yd 5 0 2 3)], [(.par 3 4), (.yd 5 0 1 3), (.par 1 3), (.yd 5 0 2 3)], [], [], [(.par 1 4), (.par 2 4), (.yd 0 4 5 6), (.par 3 5), (.yd 0 2 3 4)], [], [(.yd 0 4 5 6), (.par 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)]],
  [[(.yd 5 0 1 4), (.par 0 4), (.par 1 4), (.yd 5 2 3 4)], [(.par 2 4), (.par 3 4), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)], [(.par 2 4), (.par 3 4), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)], [(.par 1 4), (.par 2 4), (.yd 0 4 5 6), (.par 3 5), (.yd 0 2 3 4)], [(.par 1 4), (.par 2 4), (.yd 0 4 5 6), (.par 3 5), (.yd 0 2 3 4)], [], [], []],
  [[(.yd 6 2 3 5), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.dy 0 1 3), (.yd 0 2 4 6), (.par 1 3), (.yd 0 3 4 5)], [(.yd 0 4 5 6), (.par 3 4), (.dy 0 1 3), (.yd 0 2 4 6), (.par 1 3), (.yd 0 3 4 5)], [(.yd 0 4 5 6), (.par 3 4), (.dy 0 1 3), (.yd 0 2 4 6), (.par 1 3), (.yd 0 3 4 5)], [], [], [], [], []],
  [[(.yd 5 0 1 6), (.dy 0 1 2), (.yd 2 4 5 6), (.par 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)], [], [], [(.yd 0 4 5 6), (.par 3 5), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 4 5)], [(.yd 0 4 5 6), (.par 3 5), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 4 5)], [], [], []]]

def cE2 : List (List (List St)) := [[[], [], [], [], [], [(.ser 6 0), (.yd 5 0 1 6), (.dy 0 2 4), (.yd 2 1 5 6), (.par 1 4), (.yd 3 1 2 5)], [(.ser 5 0), (.ser 0 5), (.yd 5 2 3 4)], [(.ser 5 0), (.ser 2 6), (.yd 5 0 1 4)]],
  [[], [], [], [(.yd 0 5 6 7), (.yd 0 3 4 5), (.par 2 3), (.par 3 4), (.yd 1 0 3 5)], [(.yd 0 5 6 7), (.yd 0 2 4 5), (.par 1 3), (.par 3 4), (.yd 2 0 3 5)], [(.yd 1 3 4 6), (.yd 6 0 2 3), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [(.ser 0 6), (.yd 0 2 5 6), (.par 1 4), (.yd 0 2 3 4)], []],
  [[], [], [], [(.yd 0 5 6 7), (.yd 1 3 4 5), (.par 2 3), (.par 3 4), (.yd 1 0 3 5)], [(.yd 0 5 6 7), (.yd 1 2 4 5), (.par 1 3), (.par 3 4), (.yd 2 0 3 5)], [(.yd 2 3 4 6), (.yd 6 0 2 3), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [(.ser 0 6), (.yd 0 1 5 6), (.par 0 4), (.yd 1 2 3 4)], []],
  [[], [(.yd 0 5 6 7), (.yd 0 3 4 5), (.par 2 3), (.par 3 4), (.yd 1 0 3 5)], [(.yd 0 5 6 7), (.yd 1 3 4 5), (.par 2 3), (.par 3 4), (.yd 1 0 3 5)], [], [], [(.yd 3 1 2 7), (.yd 5 0 1 2), (.par 1 2), (.dy 0 1 4), (.yd 0 2 5 6), (.par 1 4), (.yd 3 1 2 5)], [], [(.ser 0 7), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 1 4)]],
  [[], [(.yd 0 5 6 7), (.yd 0 2 4 5), (.par 1 3), (.par 3 4), (.yd 2 0 3 5)], [(.yd 0 5 6 7), (.yd 1 2 4 5), (.par 1 3), (.par 3 4), (.yd 2 0 3 5)], [], [], [(.yd 4 1 2 7), (.yd 5 0 1 2), (.par 1 2), (.dy 0 1 4), (.yd 0 2 5 6), (.par 1 4), (.yd 3 1 2 5)], [], [(.ser 0 7), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 1 4)]],
  [[(.ser 6 0), (.yd 5 0 1 6), (.dy 0 2 4), (.yd 2 1 5 6), (.par 1 4), (.yd 3 1 2 5)], [(.yd 1 3 4 6), (.yd 6 0 2 3), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [(.yd 2 3 4 6), (.yd 6 0 2 3), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [(.yd 3 1 2 7), (.yd 5 0 1 2), (.par 1 2), (.dy 0 1 4), (.yd 0 2 5 6), (.par 1 4), (.yd 3 1 2 5)], [(.yd 4 1 2 7), (.yd 5 0 1 2), (.par 1 2), (.dy 0 1 4), (.yd 0 2 5 6), (.par 1 4), (.yd 3 1 2 5)], [], [], []],
  [[(.ser 5 0), (.ser 0 5), (.yd 5 2 3 4)], [(.ser 0 6), (.yd 0 2 5 6), (.par 1 4), (.yd 0 2 3 4)], [(.ser 0 6), (.yd 0 1 5 6), (.par 0 4), (.yd 1 2 3 4)], [], [], [], [], []],
  [[(.ser 5 0), (.ser 2 6), (.yd 5 0 1 4)], [], [], [(.ser 0 7), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 1 4)], [(.ser 0 7), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 1 4)], [], [], []]]

def cV3 : List (List St) := [[(.ser 0 5), (.yd 2 0 1 5)],
  [(.ser 0 5), (.yd 2 0 1 5)],
  [(.ser 0 5), (.yd 2 0 1 5)],
  [(.ser 3 6), (.yd 0 3 4 5)],
  [(.ser 3 6), (.yd 0 3 4 5)],
  [(.ser 3 6), (.yd 0 3 4 5)],
  [(.yd 0 3 4 5), (.yd 0 2 3 4)],
  [(.yd 3 0 1 2), (.yd 3 0 1 2)]]

def cC3 : List (List (List St)) := [[[], [], [], [(.yd 5 0 1 2), (.par 0 1), (.par 0 2), (.yd 5 0 3 4)], [(.yd 5 0 1 2), (.par 0 1), (.par 0 2), (.yd 5 0 3 4)], [(.yd 5 0 1 2), (.par 0 1), (.par 0 2), (.yd 5 0 3 4)], [(.yd 6 3 4 5), (.dy 0 1 3), (.yd 1 4 5 6), (.par 3 4), (.dy 0 1 3), (.yd 0 4 5 6), (.par 3 4), (.yd 0 1 3 5)], []],
  [[], [], [], [(.yd 5 0 1 2), (.par 0 1), (.par 1 2), (.yd 5 1 3 4)], [(.yd 5 0 1 2), (.par 0 1), (.par 1 2), (.yd 5 1 3 4)], [(.yd 5 0 1 2), (.par 0 1), (.par 1 2), (.yd 5 1 3 4)], [(.yd 6 3 4 5), (.dy 0 1 3), (.yd 0 4 5 6), (.par 3 4), (.dy 0 1 3), (.yd 0 4 5 6), (.par 3 4), (.yd 0 1 3 5)], []],
  [[], [], [], [(.yd 5 0 1 2), (.par 0 2), (.par 1 2), (.yd 5 2 3 4)], [(.yd 5 0 1 2), (.par 0 2), (.par 1 2), (.yd 5 2 3 4)], [(.yd 5 0 1 2), (.par 0 2), (.par 1 2), (.yd 5 2 3 4)], [(.yd 6 3 4 5), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.dy 0 1 3), (.yd 0 2 4 6), (.par 1 3), (.yd 0 3 4 5)], []],
  [[(.yd 5 0 1 2), (.par 0 2), (.par 1 2), (.yd 5 2 3 4)], [(.yd 5 0 1 2), (.par 0 2), (.par 1 2), (.yd 5 2 3 4)], [(.yd 5 0 1 2), (.par 0 2), (.par 1 2), (.yd 5 2 3 4)], [], [], [], [], [(.yd 6 0 1 2), (.dy 0 1 4), (.yd 4 2 3 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)]],
  [[(.yd 5 0 1 3), (.par 0 3), (.par 1 3), (.yd 5 2 3 4)], [(.yd 5 0 1 3), (.par 0 3), (.par 1 3), (.yd 5 2 3 4)], [(.yd 5 0 1 3), (.par 0 3), (.par 1 3), (.yd 5 2 3 4)], [], [], [], [], [(.yd 6 0 1 2), (.dy 0 1 3), (.yd 3 2 4 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)]],
  [[(.yd 5 0 1 4), (.par 0 4), (.par 1 4), (.yd 5 2 3 4)], [(.yd 5 0 1 4), (.par 0 4), (.par 1 4), (.yd 5 2 3 4)], [(.yd 5 0 1 4), (.par 0 4), (.par 1 4), (.yd 5 2 3 4)], [], [], [], [], [(.yd 6 0 1 2), (.dy 0 1 3), (.yd 3 2 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)]],
  [[(.yd 6 2 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.dy 0 1 3), (.yd 0 2 4 6), (.par 1 3), (.yd 0 3 4 5)], [(.yd 6 2 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.dy 0 1 3), (.yd 0 2 4 6), (.par 1 3), (.yd 0 3 4 5)], [(.yd 6 2 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.dy 0 1 3), (.yd 0 2 4 6), (.par 1 3), (.yd 0 3 4 5)], [], [], [], [], []],
  [[], [], [], [(.yd 5 0 1 2), (.dy 0 1 3), (.yd 3 2 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [(.yd 5 0 1 2), (.dy 0 1 3), (.yd 3 2 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [(.yd 5 0 1 2), (.dy 0 1 3), (.yd 3 2 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [], []]]

def cE3 : List (List (List St)) := [[[], [], [], [(.yd 0 4 5 6), (.yd 6 2 3 4), (.par 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)], [(.yd 0 3 5 6), (.yd 6 2 3 4), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [(.yd 0 3 4 6), (.yd 6 2 3 4), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [(.ser 1 6), (.yd 0 3 4 5), (.yd 5 2 3 4)], []],
  [[], [], [], [(.yd 1 4 5 6), (.yd 6 2 3 4), (.par 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)], [(.yd 1 3 5 6), (.yd 6 2 3 4), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [(.yd 1 3 4 6), (.yd 6 2 3 4), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [(.ser 0 6), (.yd 1 3 4 5), (.yd 5 2 3 4)], []],
  [[], [], [], [(.yd 2 4 5 6), (.yd 6 2 3 4), (.par 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)], [(.yd 2 3 5 6), (.yd 6 2 3 4), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [(.yd 2 3 4 6), (.yd 6 2 3 4), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [(.ser 0 6), (.yd 2 3 4 5), (.yd 5 2 3 4)], []],
  [[(.yd 0 4 5 6), (.yd 6 2 3 4), (.par 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)], [(.yd 1 4 5 6), (.yd 6 2 3 4), (.par 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)], [(.yd 2 4 5 6), (.yd 6 2 3 4), (.par 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)], [], [], [], [], [(.ser 4 7), (.yd 3 0 1 2), (.yd 5 0 1 2)]],
  [[(.yd 0 3 5 6), (.yd 6 2 3 4), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [(.yd 1 3 5 6), (.yd 6 2 3 4), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [(.yd 2 3 5 6), (.yd 6 2 3 4), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [], [], [], [], [(.ser 3 7), (.yd 4 0 1 2), (.yd 5 0 1 2)]],
  [[(.yd 0 3 4 6), (.yd 6 2 3 4), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [(.yd 1 3 4 6), (.yd 6 2 3 4), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [(.yd 2 3 4 6), (.yd 6 2 3 4), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [], [], [], [], [(.ser 3 7), (.yd 5 0 1 2), (.yd 5 0 1 2)]],
  [[(.ser 1 6), (.yd 0 3 4 5), (.yd 5 2 3 4)], [(.ser 0 6), (.yd 1 3 4 5), (.yd 5 2 3 4)], [(.ser 0 6), (.yd 2 3 4 5), (.yd 5 2 3 4)], [], [], [], [], []],
  [[], [], [], [(.ser 4 7), (.yd 3 0 1 2), (.yd 5 0 1 2)], [(.ser 3 7), (.yd 4 0 1 2), (.yd 5 0 1 2)], [(.ser 3 7), (.yd 5 0 1 2), (.yd 5 0 1 2)], [], []]]

def cV4 : List (List St) := [[(.ser 0 5), (.ser 2 5), (.yd 0 1 3 5)],
  [(.ser 0 5), (.ser 2 6), (.yd 0 1 4 5)],
  [(.ser 6 2), (.ser 0 4), (.yd 0 1 3 4)],
  [(.ser 0 6), (.ser 1 6), (.yd 0 3 4 5)],
  [(.ser 5 1), (.ser 0 5), (.yd 0 2 3 4)],
  [(.ser 5 0), (.ser 0 6), (.yd 0 2 3 4)],
  [(.ser 5 0), (.ser 3 0), (.yd 0 1 2 3)],
  [(.ser 5 0), (.ser 1 2), (.yd 0 2 4 5)],
  [(.ser 4 1), (.ser 1 2), (.yd 0 3 4 5)]]

def cC4 : List (List (List St)) := [[[], [], [], [], [], [(.yd 5 0 1 2), (.par 0 2), (.yd 5 0 3 4), (.par 0 4), (.yd 5 0 1 3)], [(.yd 1 0 4 7), (.yd 5 0 2 3), (.par 0 3), (.dy 0 1 2), (.yd 1 3 4 6), (.par 2 3), (.yd 1 2 4 5)], [(.yd 3 0 2 7), (.yd 5 0 1 2), (.par 0 2), (.dy 0 1 3), (.yd 1 2 5 6), (.par 1 4), (.yd 2 1 3 5)], []],
  [[], [], [], [], [(.yd 5 0 1 2), (.par 1 2), (.yd 5 0 1 3), (.par 0 1), (.yd 5 1 3 4)], [], [(.yd 0 1 5 6), (.yd 6 0 2 4), (.par 0 4), (.dy 0 1 2), (.yd 1 3 4 6), (.par 2 3), (.yd 1 3 4 5)], [], [(.yd 3 1 2 7), (.yd 5 0 1 2), (.par 1 2), (.dy 0 1 4), (.yd 0 2 5 6), (.par 1 4), (.yd 3 1 2 5)]],
  [[], [], [], [(.yd 5 0 1 2), (.yd 5 0 2 3), (.par 0 2), (.par 2 3), (.yd 5 1 2 4)], [(.par 2 4), (.yd 0 4 5 6), (.yd 0 1 4 6), (.par 0 3), (.yd 1 0 4 5)], [(.par 2 4), (.yd 0 2 5 6), (.par 1 4), (.yd 0 3 4 6), (.yd 1 0 4 5)], [(.yd 0 2 5 6), (.par 1 4), (.yd 0 1 3 6), (.par 0 2), (.yd 1 0 4 5)], [], []],
  [[], [], [(.yd 5 0 1 2), (.yd 5 0 2 3), (.par 0 2), (.par 2 3), (.yd 5 1 2 4)], [], [], [], [], [(.yd 0 3 5 6), (.yd 6 0 2 4), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [(.yd 1 3 4 6), (.yd 6 0 2 3), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)]],
  [[], [(.yd 5 0 1 3), (.par 1 3), (.yd 5 0 2 3), (.par 0 3), (.yd 5 2 3 4)], [(.par 3 4), (.yd 0 4 5 6), (.yd 0 2 4 6), (.par 1 3), (.yd 0 1 4 5)], [], [], [(.par 2 4), (.yd 0 4 5 6), (.par 3 5), (.yd 0 3 4 6), (.par 2 3), (.par 2 5), (.yd 0 1 2 3)], [], [(.yd 0 4 5 6), (.par 3 4), (.yd 0 3 5 6), (.par 2 4), (.yd 1 0 2 5)], []],
  [[(.yd 5 0 1 4), (.par 1 4), (.yd 5 2 3 4), (.par 3 4), (.yd 5 0 2 4)], [], [(.par 3 4), (.yd 0 4 5 6), (.par 3 4), (.yd 0 2 4 6), (.yd 0 2 4 5)], [], [(.par 2 4), (.yd 0 4 5 6), (.par 3 5), (.yd 0 3 4 6), (.par 2 3), (.par 2 5), (.yd 0 1 2 3)], [], [], [], [(.yd 0 5 6 7), (.yd 0 3 4 5), (.par 2 3), (.par 3 4), (.yd 1 0 3 5)]],
  [[(.yd 0 3 5 7), (.yd 5 1 2 4), (.par 2 4), (.dy 0 1 2), (.yd 0 3 4 6), (.par 2 3), (.yd 0 3 4 5)], [(.yd 0 4 5 6), (.yd 6 1 3 4), (.par 3 4), (.dy 0 1 3), (.yd 0 2 4 6), (.par 1 3), (.yd 0 3 4 5)], [(.yd 0 4 5 6), (.par 3 4), (.yd 0 2 4 6), (.par 1 3), (.yd 0 3 4 5)], [], [], [], [], [], []],
  [[(.yd 2 1 6 7), (.yd 4 0 1 5), (.par 1 4), (.dy 0 1 2), (.yd 0 4 5 6), (.par 3 4), (.yd 1 2 3 5)], [], [], [(.yd 0 4 5 6), (.yd 6 0 3 5), (.par 3 5), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 4 5)], [(.yd 0 4 5 6), (.par 3 5), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 4 5)], [], [], [], []],
  [[], [(.yd 2 1 6 7), (.yd 4 0 1 6), (.par 1 5), (.dy 0 1 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 1 4 5)], [], [(.yd 1 3 5 7), (.yd 5 0 2 6), (.par 2 5), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 4 5)], [], [(.yd 0 5 6 7), (.yd 0 3 4 6), (.par 2 5), (.par 3 5), (.yd 1 0 4 5)], [], [], []]]

def cE4 : List (List (List St)) := [[[], [], [], [], [], [(.ser 6 0), (.yd 0 3 5 7), (.yd 1 0 5 6), (.yd 2 0 1 5)], [(.ser 5 0), (.ser 0 5), (.yd 0 1 3 6), (.par 0 2), (.yd 1 0 4 5)], [(.ser 5 0), (.ser 2 6), (.yd 0 3 5 6), (.yd 1 0 2 5)], []],
  [[], [], [], [], [(.ser 6 1), (.yd 0 4 5 6), (.yd 1 0 5 6), (.yd 1 0 2 4)], [], [(.ser 4 1), (.ser 0 5), (.yd 0 1 4 5), (.par 0 3), (.yd 1 0 4 5)], [], [(.ser 4 1), (.ser 2 7), (.yd 0 4 5 6), (.yd 1 0 3 5)]],
  [[], [], [], [(.ser 7 3), (.yd 0 4 5 6), (.yd 0 2 4 6), (.yd 0 1 2 3)], [(.yd 0 5 6 7), (.yd 1 2 4 5), (.par 3 4), (.yd 2 0 3 5), (.par 2 4), (.yd 5 0 1 2)], [(.yd 1 4 6 8), (.yd 1 2 3 5), (.par 2 4), (.yd 3 0 2 6), (.par 2 5), (.yd 4 0 1 2)], [(.ser 0 6), (.yd 0 1 5 6), (.yd 1 2 3 4), (.par 2 3), (.yd 5 0 1 3)], [], []],
  [[], [], [(.ser 7 3), (.yd 0 4 5 6), (.yd 0 2 4 6), (.yd 0 1 2 3)], [], [], [], [], [(.ser 2 3), (.ser 0 6), (.yd 0 3 4 5), (.par 2 3), (.yd 0 2 4 5)], [(.ser 2 3), (.ser 1 7), (.yd 0 4 5 6), (.yd 0 2 3 4)]],
  [[], [(.ser 6 1), (.yd 0 4 5 6), (.yd 1 0 5 6), (.yd 1 0 2 4)], [(.yd 0 5 6 7), (.yd 1 2 4 5), (.par 3 4), (.yd 2 0 3 5), (.par 2 4), (.yd 5 0 1 2)], [], [], [(.yd 3 2 7 8), (.yd 3 1 2 6), (.par 2 5), (.yd 3 0 2 6), (.par 2 5), (.yd 3 0 1 2)], [], [(.ser 0 7), (.yd 0 3 5 6), (.yd 3 0 1 4), (.par 1 3), (.yd 5 0 2 3)], []],
  [[(.ser 6 0), (.yd 0 3 5 7), (.yd 1 0 5 6), (.yd 2 0 1 5)], [], [(.yd 1 4 6 8), (.yd 1 2 3 5), (.par 2 4), (.yd 3 0 2 6), (.par 2 5), (.yd 4 0 1 2)], [], [(.yd 3 2 7 8), (.yd 3 1 2 6), (.par 2 5), (.yd 3 0 2 6), (.par 2 5), (.yd 3 0 1 2)], [], [], [], [(.ser 1 8), (.yd 1 3 4 6), (.yd 4 0 1 3), (.par 1 3), (.yd 5 0 2 3)]],
  [[(.ser 5 0), (.ser 0 5), (.yd 0 1 3 6), (.par 0 2), (.yd 1 0 4 5)], [(.ser 4 1), (.ser 0 5), (.yd 0 1 4 5), (.par 0 3), (.yd 1 0 4 5)], [(.ser 0 6), (.yd 0 1 5 6), (.yd 1 2 3 4), (.par 2 3), (.yd 5 0 1 3)], [], [], [], [], [], []],
  [[(.ser 5 0), (.ser 2 6), (.yd 0 3 5 6), (.yd 1 0 2 5)], [], [], [(.ser 2 3), (.ser 0 6), (.yd 0 3 4 5), (.par 2 3), (.yd 0 2 4 5)], [(.ser 0 7), (.yd 0 3 5 6), (.yd 3 0 1 4), (.par 1 3), (.yd 5 0 2 3)], [], [], [], []],
  [[], [(.ser 4 1), (.ser 2 7), (.yd 0 4 5 6), (.yd 1 0 3 5)], [], [(.ser 2 3), (.ser 1 7), (.yd 0 4 5 6), (.yd 0 2 3 4)], [], [(.ser 1 8), (.yd 1 3 4 6), (.yd 4 0 1 3), (.par 1 3), (.yd 5 0 2 3)], [], [], []]]

def cV5 : List (List St) := [[(.yd 1 0 3 5)],
  [(.yd 1 0 3 5)],
  [(.yd 0 2 3 4)],
  [(.yd 0 2 3 4)],
  [(.yd 0 2 3 4)],
  [(.yd 0 2 3 4)],
  [(.yd 2 0 1 4)]]

def cC5 : List (List (List St)) := [[[], [], [(.par 0 3), (.dy 0 1 2), (.yd 1 3 4 6), (.par 2 3), (.yd 1 2 4 5)], [(.par 0 3), (.dy 0 1 2), (.yd 1 3 4 6), (.par 2 3), (.yd 1 2 4 5)], [(.par 0 2), (.par 0 3), (.par 0 4), (.yd 2 0 1 5)], [(.par 0 4), (.dy 0 1 2), (.yd 1 3 4 6), (.par 2 3), (.yd 1 3 4 5)], []],
  [[], [], [(.par 1 3), (.dy 0 1 2), (.yd 0 3 4 6), (.par 2 3), (.yd 1 2 4 5)], [(.par 1 3), (.dy 0 1 2), (.yd 0 3 4 6), (.par 2 3), (.yd 1 2 4 5)], [(.par 1 2), (.par 1 3), (.par 1 4), (.yd 2 0 1 5)], [(.par 1 4), (.dy 0 1 2), (.yd 0 3 4 6), (.par 2 3), (.yd 1 3 4 5)], []],
  [[(.par 1 3), (.dy 0 1 2), (.yd 0 3 4 6), (.par 2 3), (.yd 1 2 4 5)], [(.par 1 3), (.dy 0 1 2), (.yd 0 3 4 6), (.par 2 3), (.yd 1 2 4 5)], [], [], [(.par 0 2), (.par 1 2), (.par 2 5), (.yd 0 2 3 4)], [], [(.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)]],
  [[(.par 2 3), (.dy 0 1 2), (.yd 0 3 4 6), (.par 2 3), (.yd 0 2 4 5)], [(.par 2 3), (.dy 0 1 2), (.yd 0 3 4 6), (.par 2 3), (.yd 0 2 4 5)], [], [], [(.par 0 3), (.par 1 3), (.par 3 5), (.yd 0 2 3 4)], [], [(.par 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)]],
  [[(.par 1 3), (.par 2 3), (.par 3 4), (.yd 1 0 3 5)], [(.par 1 3), (.par 2 3), (.par 3 4), (.yd 1 0 3 5)], [(.par 0 3), (.par 1 3), (.par 3 5), (.yd 0 2 3 4)], [(.par 0 3), (.par 1 3), (.par 3 5), (.yd 0 2 3 4)], [], [(.par 0 4), (.par 1 4), (.par 4 5), (.yd 0 2 3 4)], [(.par 2 4), (.par 3 4), (.par 4 5), (.yd 2 0 1 4)]],
  [[(.par 3 4), (.dy 0 1 3), (.yd 0 2 4 6), (.par 1 3), (.yd 0 3 4 5)], [(.par 3 4), (.dy 0 1 3), (.yd 0 2 4 6), (.par 1 3), (.yd 0 3 4 5)], [], [], [(.par 0 4), (.par 1 4), (.par 4 5), (.yd 0 2 3 4)], [], [(.par 4 5), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 1 0 4 5)]],
  [[], [], [(.par 3 5), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 4 5)], [(.par 3 5), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 4 5)], [(.par 2 5), (.par 3 5), (.par 4 5), (.yd 2 0 1 5)], [(.par 4 5), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 1 0 4 5)], []]]

def cE5 : List (List (List St)) := [[[], [], [(.yd 0 3 4 5), (.par 2 3), (.par 3 4), (.yd 1 0 3 5)], [(.yd 0 2 4 5), (.par 1 3), (.par 3 4), (.yd 2 0 3 5)], [(.yd 0 2 3 5), (.dy 0 1 2), (.yd 0 3 4 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [(.yd 0 2 3 4), (.par 1 3), (.par 2 3), (.yd 4 0 3 5)], []],
  [[], [], [(.yd 1 3 4 5), (.par 2 3), (.par 3 4), (.yd 1 0 3 5)], [(.yd 1 2 4 5), (.par 1 3), (.par 3 4), (.yd 2 0 3 5)], [(.yd 1 2 3 5), (.dy 0 1 2), (.yd 0 3 4 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [(.yd 1 2 3 4), (.par 1 3), (.par 2 3), (.yd 4 0 3 5)], []],
  [[(.yd 0 3 4 5), (.par 2 3), (.par 3 4), (.yd 1 0 3 5)], [(.yd 1 3 4 5), (.par 2 3), (.par 3 4), (.yd 1 0 3 5)], [], [], [(.yd 2 0 1 6), (.dy 0 1 2), (.yd 2 3 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [], [(.yd 2 0 1 4), (.par 0 3), (.par 1 3), (.yd 5 2 3 4)]],
  [[(.yd 0 2 4 5), (.par 1 3), (.par 3 4), (.yd 2 0 3 5)], [(.yd 1 2 4 5), (.par 1 3), (.par 3 4), (.yd 2 0 3 5)], [], [], [(.yd 3 0 1 6), (.dy 0 1 2), (.yd 2 3 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [], [(.yd 3 0 1 4), (.par 0 3), (.par 1 3), (.yd 5 2 3 4)]],
  [[(.yd 0 2 3 5), (.dy 0 1 2), (.yd 0 3 4 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [(.yd 1 2 3 5), (.dy 0 1 2), (.yd 0 3 4 6), (.par 2 3), (.dy 0 2 4), (.yd 0 3 5 6), (.par 2 4), (.yd 3 0 2 5)], [(.yd 2 0 1 6), (.dy 0 1 2), (.yd 2 3 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [(.yd 3 0 1 6), (.dy 0 1 2), (.yd 2 3 5 6), (.par 2 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 2 0 3 5)], [], [(.yd 5 0 1 6), (.dy 0 1 2), (.yd 2 4 5 6), (.par 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)], [(.yd 6 2 3 5), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.dy 0 1 3), (.yd 0 2 4 6), (.par 1 3), (.yd 0 3 4 5)]],
  [[(.yd 0 2 3 4), (.par 1 3), (.par 2 3), (.yd 4 0 3 5)], [(.yd 1 2 3 4), (.par 1 3), (.par 2 3), (.yd 4 0 3 5)], [], [], [(.yd 5 0 1 6), (.dy 0 1 2), (.yd 2 4 5 6), (.par 3 4), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 3 5)], [], [(.yd 5 0 1 4), (.par 0 4), (.par 1 4), (.yd 5 2 3 4)]],
  [[], [], [(.yd 2 0 1 4), (.par 0 3), (.par 1 3), (.yd 5 2 3 4)], [(.yd 3 0 1 4), (.par 0 3), (.par 1 3), (.yd 5 2 3 4)], [(.yd 6 2 3 5), (.dy 0 2 3), (.yd 0 4 5 6), (.par 3 4), (.dy 0 1 3), (.yd 0 2 4 6), (.par 1 3), (.yd 0 3 4 5)], [(.yd 5 0 1 4), (.par 0 4), (.par 1 4), (.yd 5 2 3 4)], []]]

def cV6 : List (List St) := [[(.ser 7 4), (.ser 0 4), (.ser 2 4), (.yd 0 1 3 4)],
  [(.ser 6 3), (.ser 0 4), (.ser 2 5), (.yd 0 1 3 4)],
  [(.ser 6 2), (.ser 0 4), (.ser 2 6), (.yd 0 1 3 4)],
  [(.ser 5 2), (.ser 0 5), (.ser 1 5), (.yd 0 2 3 4)],
  [(.ser 5 1), (.ser 0 5), (.ser 1 6), (.yd 0 2 3 4)],
  [(.ser 5 0), (.ser 0 6), (.ser 1 6), (.yd 0 2 3 4)],
  [(.ser 5 0), (.ser 3 0), (.ser 1 0), (.yd 0 3 4 5)],
  [(.ser 5 0), (.ser 1 2), (.ser 0 2), (.yd 0 3 4 5)],
  [(.ser 4 1), (.ser 1 2), (.ser 0 3), (.yd 0 3 4 5)],
  [(.ser 3 2), (.ser 1 3), (.ser 0 3), (.yd 0 3 4 5)]]

def cC6 : List (List (List St)) := [[[], [], [], [], [], [(.yd 5 0 1 2), (.yd 5 0 3 4), (.yd 5 0 1 3), (.par 0 1), (.par 0 3), (.yd 5 0 2 4)], [(.yd 1 0 4 7), (.yd 1 0 2 7), (.yd 3 0 5 6), (.par 0 4), (.par 0 5), (.yd 3 0 1 2)], [(.yd 3 0 2 7), (.yd 3 0 1 7), (.yd 3 0 5 6), (.par 0 4), (.par 0 5), (.yd 3 0 1 2)], [], []],
  [[], [], [], [], [(.yd 5 0 1 2), (.yd 5 0 1 3), (.par 0 1), (.yd 5 1 3 4), (.par 1 3), (.yd 5 1 2 4)], [], [(.yd 0 1 5 6), (.yd 1 0 2 7), (.yd 2 0 4 6), (.par 0 3), (.par 0 5), (.yd 4 0 1 2)], [], [(.yd 3 1 2 7), (.yd 3 1 6 7), (.par 1 5), (.yd 3 0 1 6), (.par 1 5), (.yd 3 0 1 2)], []],
  [[], [], [], [(.yd 5 0 1 2), (.yd 5 0 2 3), (.par 0 2), (.yd 5 1 2 4), (.par 1 2), (.yd 5 2 3 4)], [], [], [(.yd 0 2 5 6), (.yd 0 1 3 6), (.yd 1 0 4 5), (.par 0 3), (.par 0 4), (.yd 5 0 1 2)], [], [], [(.yd 3 2 7 8), (.yd 3 1 2 6), (.par 2 5), (.yd 3 0 2 6), (.par 2 5), (.yd 3 0 1 2)]],
  [[], [], [(.yd 5 0 1 2), (.yd 5 0 2 3), (.par 0 2), (.yd 5 1 2 4), (.par 1 2), (.yd 5 2 3 4)], [], [], [], [], [(.yd 0 3 5 6), (.yd 1 2 5 7), (.par 1 4), (.yd 2 0 1 6), (.par 1 5), (.yd 4 0 1 2)], [(.yd 1 3 4 6), (.yd 1 2 5 7), (.par 1 4), (.yd 3 0 1 6), (.par 1 5), (.yd 4 0 1 2)], []],
  [[], [(.yd 5 0 1 3), (.yd 5 0 2 3), (.par 0 3), (.yd 5 2 3 4), (.par 2 3), (.yd 5 1 3 4)], [], [], [], [], [], [(.yd 0 4 5 6), (.yd 0 3 5 6), (.par 2 4), (.yd 1 0 2 5), (.par 1 4), (.yd 5 0 1 2)], [], [(.yd 1 4 6 8), (.yd 1 2 3 5), (.par 2 4), (.yd 3 0 2 6), (.par 2 5), (.yd 4 0 1 2)]],
  [[(.yd 5 0 1 4), (.yd 5 2 3 4), (.yd 5 0 2 4), (.par 0 4), (.par 2 4), (.yd 5 1 3 4)], [], [], [], [], [], [], [], [(.yd 0 5 6 7), (.yd 0 3 4 5), (.par 3 4), (.yd 1 0 3 5), (.par 2 4), (.yd 5 0 1 2)], [(.yd 0 5 6 7), (.yd 1 2 4 5), (.par 3 4), (.yd 2 0 3 5), (.par 2 4), (.yd 5 0 1 2)]],
  [[(.yd 0 3 5 7), (.yd 0 1 4 7), (.yd 2 3 5 6), (.par 2 4), (.par 2 5), (.yd 3 0 1 2)], [(.yd 0 4 5 6), (.yd 0 1 4 7), (.yd 1 3 4 6), (.par 2 3), (.par 2 5), (.yd 4 0 1 2)], [(.yd 0 4 5 6), (.yd 0 2 4 6), (.yd 0 3 4 5), (.par 2 3), (.par 2 4), (.yd 5 0 1 2)], [], [], [], [], [], [], []],
  [[(.yd 2 1 6 7), (.yd 2 0 5 7), (.yd 2 4 5 6), (.par 3 4), (.par 3 5), (.yd 2 0 1 3)], [], [], [(.yd 0 4 5 6), (.yd 1 4 5 7), (.par 3 4), (.yd 1 0 4 6), (.par 3 5), (.yd 4 0 1 3)], [(.yd 0 4 5 6), (.yd 0 4 5 6), (.par 3 4), (.yd 1 0 4 5), (.par 3 4), (.yd 5 0 1 3)], [], [], [], [], []],
  [[], [(.yd 2 1 6 7), (.yd 2 5 6 7), (.par 4 5), (.yd 2 0 5 6), (.par 4 5), (.yd 2 0 1 4)], [], [(.yd 1 3 5 7), (.yd 1 4 6 7), (.par 3 5), (.yd 2 0 5 6), (.par 4 5), (.yd 3 0 1 4)], [], [(.yd 0 5 6 7), (.yd 0 3 4 6), (.par 3 5), (.yd 1 0 4 5), (.par 3 4), (.yd 5 0 1 4)], [], [], [], []],
  [[], [], [(.yd 2 6 7 8), (.yd 2 1 5 7), (.par 4 6), (.yd 2 0 5 6), (.par 4 5), (.yd 2 0 1 5)], [], [(.yd 1 5 7 8), (.yd 1 2 4 7), (.par 3 6), (.yd 2 0 5 6), (.par 4 5), (.yd 3 0 1 5)], [(.yd 0 5 6 8), (.yd 1 2 4 7), (.par 3 6), (.yd 2 0 4 6), (.par 3 5), (.yd 4 0 1 5)], [], [], [], []]]

def cE6 : List (List (List St)) := [[[], [], [], [], [], [(.ser 6 0), (.ser 7 4), (.yd 0 3 4 6), (.yd 0 1 3 6), (.yd 3 0 1 2)], [(.ser 5 0), (.ser 0 5), (.yd 0 1 3 6), (.yd 1 0 4 5), (.par 0 4), (.yd 2 3 4 5)], [(.ser 5 0), (.ser 2 6), (.yd 0 3 5 6), (.yd 0 1 4 6), (.yd 2 3 4 5)], [], []],
  [[], [], [], [], [(.ser 6 1), (.ser 6 3), (.yd 0 3 4 5), (.yd 0 1 3 6), (.yd 4 0 1 2)], [], [(.ser 4 1), (.ser 0 5), (.yd 0 1 4 5), (.yd 1 0 4 5), (.par 0 3), (.yd 1 3 4 5)], [], [(.ser 4 1), (.ser 2 7), (.yd 0 4 5 6), (.yd 0 1 4 6), (.yd 1 3 4 5)], []],
  [[], [], [], [(.ser 6 2), (.ser 6 2), (.yd 0 3 4 5), (.yd 0 1 3 5), (.yd 5 0 1 2)], [], [], [(.ser 3 2), (.ser 0 5), (.yd 0 1 4 5), (.yd 1 4 5 6), (.yd 1 0 3 5)], [], [], [(.ser 3 2), (.ser 3 8), (.yd 0 4 5 6), (.yd 0 2 4 6), (.yd 0 3 4 5)]],
  [[], [], [(.ser 6 2), (.ser 6 2), (.yd 0 3 4 5), (.yd 0 1 3 5), (.yd 5 0 1 2)], [], [], [], [], [(.ser 2 3), (.ser 0 6), (.yd 0 3 4 5), (.yd 0 2 4 5), (.par 1 3), (.yd 0 3 4 5)], [(.ser 2 3), (.ser 1 7), (.yd 0 4 5 6), (.yd 0 2 3 4), (.par 2 3), (.yd 0 3 4 5)], []],
  [[], [(.ser 6 1), (.ser 6 3), (.yd 0 3 4 5), (.yd 0 1 3 6), (.yd 4 0 1 2)], [], [], [], [], [], [(.ser 1 4), (.ser 0 6), (.yd 0 3 4 5), (.yd 0 4 5 6), (.yd 0 1 3 5)], [], [(.ser 1 4), (.ser 2 8), (.yd 0 4 5 6), (.yd 0 4 5 6), (.par 3 4), (.yd 0 1 2 3)]],
  [[(.ser 6 0), (.ser 7 4), (.yd 0 3 4 6), (.yd 0 1 3 6), (.yd 3 0 1 2)], [], [], [], [], [], [], [], [(.ser 0 5), (.ser 1 7), (.yd 0 5 6 7), (.yd 0 2 3 4), (.yd 0 1 3 5)], [(.ser 0 5), (.ser 2 8), (.yd 0 5 6 7), (.yd 0 3 4 6), (.par 3 5), (.yd 0 1 2 3)]],
  [[(.ser 5 0), (.ser 0 5), (.yd 0 1 3 6), (.yd 1 0 4 5), (.par 0 4), (.yd 2 3 4 5)], [(.ser 4 1), (.ser 0 5), (.yd 0 1 4 5), (.yd 1 0 4 5), (.par 0 3), (.yd 1 3 4 5)], [(.ser 3 2), (.ser 0 5), (.yd 0 1 4 5), (.yd 1 4 5 6), (.yd 1 0 3 5)], [], [], [], [], [], [], []],
  [[(.ser 5 0), (.ser 2 6), (.yd 0 3 5 6), (.yd 0 1 4 6), (.yd 2 3 4 5)], [], [], [(.ser 2 3), (.ser 0 6), (.yd 0 3 4 5), (.yd 0 2 4 5), (.par 1 3), (.yd 0 3 4 5)], [(.ser 1 4), (.ser 0 6), (.yd 0 3 4 5), (.yd 0 4 5 6), (.yd 0 1 3 5)], [], [], [], [], []],
  [[], [(.ser 4 1), (.ser 2 7), (.yd 0 4 5 6), (.yd 0 1 4 6), (.yd 1 3 4 5)], [], [(.ser 2 3), (.ser 1 7), (.yd 0 4 5 6), (.yd 0 2 3 4), (.par 2 3), (.yd 0 3 4 5)], [], [(.ser 0 5), (.ser 1 7), (.yd 0 5 6 7), (.yd 0 2 3 4), (.yd 0 1 3 5)], [], [], [], []],
  [[], [], [(.ser 3 2), (.ser 3 8), (.yd 0 4 5 6), (.yd 0 2 4 6), (.yd 0 3 4 5)], [], [(.ser 1 4), (.ser 2 8), (.yd 0 4 5 6), (.yd 0 4 5 6), (.par 3 4), (.yd 0 1 2 3)], [(.ser 0 5), (.ser 2 8), (.yd 0 5 6 7), (.yd 0 3 4 6), (.par 3 5), (.yd 0 1 2 3)], [], [], [], []]]

def cV : List (List (List St)) := [cV0, cV1, cV2, cV3, cV4, cV5, cV6]

def cC : List (List (List (List St))) := [cC0, cC1, cC2, cC3, cC4, cC5, cC6]

def cE : List (List (List (List St))) := [cE0, cE1, cE2, cE3, cE4, cE5, cE6]

def PF (j : ℕ) : MultiGraph := petersenFamily ⟨j % 7, Nat.mod_lt _ (by norm_num)⟩

def lkY (t : List (ℕ × List ℕ)) (v : ℕ) : ℕ × List ℕ := t.getD v (0, [])

def lkD (t : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (a b c : ℕ) : ℕ × List ℕ :=
  match t.find? (fun x => x.1 == a && x.2.1 == b && x.2.2.1 == c) with
  | some x => x.2.2.2
  | none => (0, [])

def lk2 (t : List (List St)) (a : ℕ) : List St := t.getD a []

def lk3 (t : List (List (List St))) (a b : ℕ) : List St := (t.getD a []).getD b []

abbrev YDC (i : Fin 7) : Prop :=
  ∀ v a : Fin (petersenFamily i).n, (petersenFamily i).mult v a = 1 →
  ∀ b : Fin (petersenFamily i).n, (petersenFamily i).mult v b = 1 →
  ∀ c : Fin (petersenFamily i).n, (petersenFamily i).mult v c = 1 →
  a ≠ b → b ≠ c → c ≠ a →
  (∀ x : Fin (petersenFamily i).n, x ≠ a → x ≠ b → x ≠ c → (petersenFamily i).mult v x = 0) →
  isoOK (yToDelta (petersenFamily i) v a b c) (PF (lkY (yT.getD i.val []) v.val).1)
    (lkY (yT.getD i.val []) v.val).2

abbrev DYC (i : Fin 7) : Prop :=
  ∀ a b : Fin (petersenFamily i).n, 1 ≤ (petersenFamily i).mult a b →
  ∀ c : Fin (petersenFamily i).n, 1 ≤ (petersenFamily i).mult b c →
  1 ≤ (petersenFamily i).mult c a → a ≠ b → b ≠ c → c ≠ a →
  isoOK (deltaToY (petersenFamily i) a b c) (PF (lkD (dT.getD i.val []) a.val b.val c.val).1)
    (lkD (dT.getD i.val []) a.val b.val c.val).2

abbrev MINC (i : Fin 7) : Prop :=
  (∀ v : Fin (petersenFamily i).n,
    runCb 5 (deleteVertex (petersenFamily i) v) (lk2 (cV.getD i.val []) v.val) = true) ∧
  ∀ u v : Fin (petersenFamily i).n, u ≠ v → 1 ≤ (petersenFamily i).mult u v →
    runCb 5 (deleteEdge (petersenFamily i) u v) (lk3 (cE.getD i.val []) u.val v.val) = true ∧
    runCb 5 (contractEdge (petersenFamily i) u v) (lk3 (cC.getD i.val []) u.val v.val) = true

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
theorem ydc0 : YDC 0 := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
theorem ydc1 : YDC 1 := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
theorem ydc2 : YDC 2 := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
theorem ydc3 : YDC 3 := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
theorem ydc4 : YDC 4 := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
theorem ydc5 : YDC 5 := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
theorem ydc6 : YDC 6 := by decide +kernel
theorem dyc0 : DYC 0 := by decide +kernel
theorem dyc1 : DYC 1 := by decide +kernel
theorem dyc2 : DYC 2 := by decide +kernel
theorem dyc3 : DYC 3 := by decide +kernel
theorem dyc4 : DYC 4 := by decide +kernel
theorem dyc5 : DYC 5 := by decide +kernel
theorem dyc6 : DYC 6 := by decide +kernel
theorem minc0 : MINC 0 := by decide +kernel
theorem minc1 : MINC 1 := by decide +kernel
theorem minc2 : MINC 2 := by decide +kernel
theorem minc3 : MINC 3 := by decide +kernel
theorem minc4 : MINC 4 := by decide +kernel
theorem minc5 : MINC 5 := by decide +kernel
theorem minc6 : MINC 6 := by decide +kernel

theorem ydc : ∀ i, YDC i := by
  intro i; fin_cases i
  exacts [ydc0, ydc1, ydc2, ydc3, ydc4, ydc5, ydc6]

theorem dyc : ∀ i, DYC i := by
  intro i; fin_cases i
  exacts [dyc0, dyc1, dyc2, dyc3, dyc4, dyc5, dyc6]

theorem minc : ∀ i, MINC i := by
  intro i; fin_cases i
  exacts [minc0, minc1, minc2, minc3, minc4, minc5, minc6]

theorem fam_loop : ∀ i : Fin 7, ∀ v : Fin (petersenFamily i).n,
    (petersenFamily i).mult v v = 0 := by decide +kernel

theorem fam_le1 : ∀ i : Fin 7, ∀ u v : Fin (petersenFamily i).n,
    (petersenFamily i).mult u v ≤ 1 := by decide +kernel

theorem fam_deg : ∀ i : Fin 7, ∀ v : Fin (petersenFamily i).n,
    3 ≤ deg (petersenFamily i) v := by decide +kernel

theorem fam_n : ∀ i : Fin 7, 6 ≤ (petersenFamily i).n := by decide +kernel

def c3 (G : MultiGraph) : ℕ := (Finset.univ.filter (fun v => deg G v = 3)).card

theorem fam_noniso : ∀ i j : Fin 7, (petersenFamily i).n = (petersenFamily j).n →
    c3 (petersenFamily i) = c3 (petersenFamily j) → i = j := by decide +kernel

theorem c3_iso {G H : MultiGraph} (e : Fin G.n ≃ Fin H.n)
    (he : ∀ u v, H.mult (e u) (e v) = G.mult u v) : c3 G = c3 H := by
  unfold c3
  apply Finset.card_bij (fun v _ => e v)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [deg_iso e he]; exact hv
  · intro a _ b _ h; exact e.injective h
  · intro w hw
    refine ⟨e.symm w, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rw [← deg_iso e he]; simpa using hw

theorem closure (i : Fin 7) (G H : MultiGraph) (hG : GraphIso G (petersenFamily i))
    (hs : YDYStep G H) : ∃ j : Fin 7, GraphIso H (petersenFamily j) := by
  obtain ⟨e, he⟩ := hG
  cases hs with
  | removeLoop v h =>
    have h1 := he v v; rw [fam_loop] at h1; omega
  | parallelReduce u v hne h =>
    have h1 := he u v; have h2 := fam_le1 i (e u) (e v); omega
  | removeIsolated v h =>
    have h1 := deg_iso e he v; have h2 := fam_deg i (e v); omega
  | seriesContract u v hne he1 hd =>
    have h1 := deg_iso e he v; have h2 := fam_deg i (e v)
    have h3 := deg_iso e he u; have h4 := fam_deg i (e u)
    omega
  | yToDelta v a b c hva hvb hvc hab hbc hca hloop ha hb hc hother =>
    have key := ydc i (e v) (e a) (by rw [he]; exact ha) (e b) (by rw [he]; exact hb)
      (e c) (by rw [he]; exact hc) (e.injective.ne hab) (e.injective.ne hbc) (e.injective.ne hca)
      (fun x h1 h2 h3 => by
        have h4 := he v (e.symm x)
        rw [e.apply_symm_apply] at h4
        rw [h4]
        apply hother
        · intro h; apply h1; rw [← h]; simp
        · intro h; apply h2; rw [← h]; simp
        · intro h; apply h3; rw [← h]; simp)
    exact ⟨_, iso_trans (yd_iso e he v a b c) (isoOK_sound _ _ _ key)⟩
  | deltaToY a b c hab hbc hca h1 h2 h3 =>
    have key := dyc i (e a) (e b) (by rw [he]; exact h1) (e c) (by rw [he]; exact h2)
      (by rw [he]; exact h3) (e.injective.ne hab) (e.injective.ne hbc) (e.injective.ne hca)
    exact ⟨_, iso_trans (dy_iso e he a b c) (isoOK_sound _ _ _ key)⟩

theorem nonred_aux : ∀ G : MultiGraph, YDYReducible G →
    ∀ i : Fin 7, GraphIso G (petersenFamily i) → False := by
  intro G hG
  induction hG with
  | empty G h =>
    rintro i ⟨e, _⟩
    have h1 := Fintype.card_congr e
    simp only [Fintype.card_fin] at h1
    have h2 := fam_n i
    omega
  | step hs _ ih =>
    intro i hi
    obtain ⟨j, hj⟩ := closure i _ _ hi hs
    exact ih j hj

theorem iso_self (G : MultiGraph) : GraphIso G G := ⟨Equiv.refl _, fun _ _ => rfl⟩

theorem minimal_struct (G : MultiGraph) (hG : IsMinimalForbiddenMinor G) :
    (∀ v : Fin G.n, G.mult v v = 0) ∧ (∀ u v : Fin G.n, u ≠ v → G.mult u v ≤ 1) ∧
    (∀ v : Fin G.n, deg G v ≥ 3) := by
  obtain ⟨hnr, hL, hV, hE⟩ := hG
  have hl : ∀ v, G.mult v v = 0 := by
    intro v
    by_contra h
    exact hnr (YDYReducible.step (YDYStep.removeLoop G v (by omega)) (hL v (by omega)))
  have hs : ∀ u v, u ≠ v → G.mult u v ≤ 1 := by
    intro u v huv
    by_contra h
    exact hnr (YDYReducible.step (YDYStep.parallelReduce G u v huv (by omega))
      (hE u v huv (by omega)).1)
  refine ⟨hl, hs, fun v => ?_⟩
  by_contra h
  by_cases h0 : deg G v = 0
  · exact hnr (YDYReducible.step (YDYStep.removeIsolated G v h0) (hV v))
  · have hdeg := deg_simple G hl hs v
    have hne : (Finset.univ.filter (fun u => G.mult v u = 1)).Nonempty := by
      rw [← Finset.card_pos, ← hdeg]; omega
    obtain ⟨u, hu⟩ := hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have huv : u ≠ v := by
      rintro rfl; rw [hl] at hu; exact absurd hu (by norm_num)
    have hm : G.mult u v ≥ 1 := by rw [G.symm]; omega
    exact hnr (YDYReducible.step (YDYStep.seriesContract G u v huv hm (Or.inr (by omega)))
      (hE u v huv hm).2)

theorem card_symm (n : ℕ) :
    Fintype.card { A : Fin n → Fin n → Bool //
      (∀ u v, A u v = A v u) ∧ (∀ u, A u u = false) } = 2 ^ (n * (n - 1) / 2) := by
  let e : { A : Fin n → Fin n → Bool // (∀ u v, A u v = A v u) ∧ (∀ u, A u u = false) } ≃
      ({z : Sym2 (Fin n) // ¬ z.IsDiag} → Bool) :=
    { toFun := fun A z => Sym2.lift ⟨A.1, A.2.1⟩ z.1
      invFun := fun f => ⟨fun u v => if h : u = v then false else
          f ⟨s(u, v), by rw [Sym2.mk_isDiag_iff]; exact h⟩, by
            constructor
            · intro u v
              by_cases h : u = v
              · subst h; rfl
              · have h' : v ≠ u := Ne.symm h
                simp only [h, h', dite_false]
                congr 2
                exact Sym2.eq_swap
            · intro u; simp⟩
      left_inv := by
        rintro ⟨A, hA1, hA2⟩
        apply Subtype.ext
        funext u v
        by_cases h : u = v
        · subst h; simp [hA2]
        · simp [h, Sym2.lift_mk]
      right_inv := by
        intro f
        funext ⟨z, hz⟩
        induction z using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := by rwa [Sym2.mk_isDiag_iff] at hz
          simp [hab, Sym2.lift_mk] }
  rw [Fintype.card_congr e, Fintype.card_fun, Sym2.card_subtype_not_diag, Fintype.card_bool,
    Fintype.card_fin, Nat.choose_two_right]

theorem solution_aux : type_of% @main := by
  refine ⟨fun n hn => R5 _ hn, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, card_symm⟩
  · rintro i j ⟨e, he⟩
    apply fam_noniso i j
    · simpa using Fintype.card_congr e
    · exact c3_iso e he
  · exact fun i G H hG hs => closure i G H hG hs
  · exact fun i h => nonred_aux _ h i (iso_self _)
  · intro i
    obtain ⟨hV, hE⟩ := minc i
    refine ⟨fun h => nonred_aux _ h i (iso_self _), fun v hv => ?_, fun v => ?_, fun u v huv h => ?_⟩
    · rw [fam_loop] at hv; omega
    · exact runCb_sound 5 R5 _ _ (hV v)
    · exact ⟨runCb_sound 5 R5 _ _ (hE u v huv h).1, runCb_sound 5 R5 _ _ (hE u v huv h).2⟩
  · exact minimal_struct
  · exact fun G hn hG => hG.1 (R5 G hn)
  · intro G hG
    obtain ⟨hl, hs, _⟩ := minimal_struct G hG
    refine ⟨fun u v => decide (G.mult u v = 1), fun u v => by simp [G.symm u v],
      fun u => by simp [hl], fun u v => ?_⟩
    by_cases huv : u = v
    · subst huv; simp [hl]
    · have := hs u v huv
      by_cases h1 : G.mult u v = 1
      · simp [h1]
      · simp [h1]; omega

end OMA.S_mo_143331

theorem OMA.solution : type_of% @OMA.S_mo_143331.main := OMA.S_mo_143331.solution_aux

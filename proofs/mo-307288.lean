import OMAStatements.S_mo_307288
import Mathlib

namespace W21mo307288

open OMA.S_mo_307288

lemma mem_words (n : Nat) (u : List Bool) : u ∈ allWordsUpTo n ↔ u.length ≤ n := by
  induction n generalizing u with
  | zero => simp [allWordsUpTo]
  | succ n ih =>
    simp only [allWordsUpTo, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_nil_iff,
      or_false, ih]
    constructor
    · rintro (h | ⟨w, hw, rfl | rfl⟩)
      · omega
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega
    · intro h
      rcases Nat.lt_or_ge u.length (n + 1) with h1 | h1
      · left; omega
      · right
        obtain ⟨b, w, rfl⟩ : ∃ b w, u = b :: w := by
          cases u with
          | nil => simp at h1
          | cons b w => exact ⟨b, w, rfl⟩
        refine ⟨w, ?_, ?_⟩
        · simp only [List.length_cons] at h h1; omega
        · cases b <;> simp

lemma foldl_le {α : Type} (G : α → Nat) (l : List α) (a B : Nat) :
    l.foldl (fun acc u => max acc (G u)) a ≤ B ↔ a ≤ B ∧ ∀ u ∈ l, G u ≤ B := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp only [max_le_iff, List.forall_mem_cons]
    tauto

lemma foldl_cases {α : Type} (G : α → Nat) (l : List α) (a : Nat) :
    l.foldl (fun acc u => max acc (G u)) a = a ∨
      ∃ u ∈ l, l.foldl (fun acc u => max acc (G u)) a = G u := by
  induction l generalizing a with
  | nil => left; rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases ih (max a (G x)) with h | ⟨u, hu, h⟩
    · rw [h]
      rcases le_total a (G x) with hle | hle
      · right; exact ⟨x, by simp, max_eq_right hle⟩
      · left; exact max_eq_left hle
    · right; exact ⟨u, List.mem_cons_of_mem _ hu, h⟩

lemma first_some (M : NTM) (u : List Bool) (k t : Nat) :
    firstAcceptBelow M u k = some t ↔ MinAcceptTime M u t ∧ t ≤ k := by
  unfold firstAcceptBelow MinAcceptTime
  rw [List.find?_range_eq_some]
  simp only [List.mem_range]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, fun s hs => ?_⟩, by omega⟩
    have := h3 s hs
    simpa using this
  · rintro ⟨⟨h1, h3⟩, h2⟩
    refine ⟨h1, by omega, fun j hj => ?_⟩
    simp [h3 j hj]

lemma first_none_of (M : NTM) (u : List Bool) (k : Nat) (h : firstAcceptBelow M u k = none) :
    ∀ t, t ≤ k → AcceptsIn M u t = false := by
  unfold firstAcceptBelow at h
  rw [List.find?_range_eq_none] at h
  intro t ht
  have := h t (by omega)
  simpa using this

lemma min_unique {M : NTM} {u : List Bool} {t1 t2 : Nat} (h1 : MinAcceptTime M u t1)
    (h2 : MinAcceptTime M u t2) : t1 = t2 := by
  rcases lt_trichotomy t1 t2 with h | h | h
  · have h3 := h2.2 t1 h
    rw [h1.1] at h3
    cases h3
  · exact h
  · have h3 := h1.2 t2 h
    rw [h2.1] at h3
    cases h3

lemma min_exists {M : NTM} {u : List Bool} (h : Accepts M u) : ∃ t, MinAcceptTime M u t := by
  refine ⟨Nat.find h, Nat.find_spec h, fun s hs => ?_⟩
  have := Nat.find_min h hs
  simpa using this

def G (M : NTM) (k : Nat) (u : List Bool) : Nat := (firstAcceptBelow M u k).getD 0

lemma approx_eq (M : NTM) (k n : Nat) :
    approxTimeFn M k n = (allWordsUpTo n).foldl (fun acc u => max acc (G M k u)) 0 := by
  unfold approxTimeFn
  congr 1
  funext acc u
  unfold G
  cases firstAcceptBelow M u k <;> simp

lemma G_mono (M : NTM) (u : List Bool) {k1 k2 : Nat} (hk : k1 ≤ k2) : G M k1 u ≤ G M k2 u := by
  unfold G
  cases h : firstAcceptBelow M u k1 with
  | none => simp
  | some t =>
    rw [first_some] at h
    have h2 : firstAcceptBelow M u k2 = some t := (first_some M u k2 t).2 ⟨h.1, by omega⟩
    rw [h2]

lemma G_cases (M : NTM) (k : Nat) (u : List Bool) :
    (G M k u = 0 ∧ ∀ t, t ≤ k → AcceptsIn M u t = false) ∨
      (MinAcceptTime M u (G M k u) ∧ G M k u ≤ k) := by
  unfold G
  cases h : firstAcceptBelow M u k with
  | none => left; exact ⟨rfl, first_none_of M u k h⟩
  | some t => right; exact (first_some M u k t).1 h

lemma G_of_min (M : NTM) (k : Nat) (u : List Bool) (t : Nat) (h : MinAcceptTime M u t)
    (hk : t ≤ k) : G M k u = t := by
  unfold G
  rw [(first_some M u k t).2 ⟨h, hk⟩]
  rfl

lemma bound_exists (M : NTM) (n : Nat) :
    ∃ B, ∀ u t, u.length ≤ n → MinAcceptTime M u t → t ≤ B := by
  have key : ∀ l : List (List Bool), ∃ B, ∀ u ∈ l, ∀ t, MinAcceptTime M u t → t ≤ B := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons w l ih =>
      obtain ⟨B, hB⟩ := ih
      by_cases hw : Accepts M w
      · obtain ⟨t0, ht0⟩ := min_exists hw
        refine ⟨max B t0, ?_⟩
        intro u hu t ht
        rcases List.mem_cons.1 hu with rfl | hu
        · rw [min_unique ht ht0]; exact le_max_right _ _
        · exact le_trans (hB u hu t ht) (le_max_left _ _)
      · refine ⟨B, ?_⟩
        intro u hu t ht
        rcases List.mem_cons.1 hu with rfl | hu
        · exact (hw ⟨t, ht.1⟩).elim
        · exact hB u hu t ht
  obtain ⟨B, hB⟩ := key (allWordsUpTo n)
  exact ⟨B, fun u t hu ht => hB u ((mem_words n u).2 hu) t ht⟩

lemma part6 (M : NTM) (n B : Nat)
    (hB : ∀ u t, u.length ≤ n → MinAcceptTime M u t → t ≤ B) :
    TimeFnRel M n (approxTimeFn M B n) := by
  have hle : ∀ u ∈ allWordsUpTo n, G M B u ≤ approxTimeFn M B n := by
    rw [approx_eq]; exact ((foldl_le (G M B) _ 0 _).1 le_rfl).2
  have hcases : approxTimeFn M B n = 0 ∨
      ∃ u ∈ allWordsUpTo n, approxTimeFn M B n = G M B u := by
    rw [approx_eq]; exact foldl_cases (G M B) _ 0
  have hupper : ∀ u t, u.length ≤ n → MinAcceptTime M u t → t ≤ approxTimeFn M B n := by
    intro u t hu ht
    have h1 := hle u ((mem_words n u).2 hu)
    rw [G_of_min M B u t ht (hB u t hu ht)] at h1
    exact h1
  refine ⟨?_, hupper⟩
  by_cases hex : ∃ u, u.length ≤ n ∧ Accepts M u
  · right
    obtain ⟨u0, hu0, hacc⟩ := hex
    obtain ⟨t0, ht0⟩ := min_exists hacc
    have hzero : approxTimeFn M B n = 0 →
        ∃ u, u.length ≤ n ∧ MinAcceptTime M u (approxTimeFn M B n) := by
      intro h0
      have h1 := hupper u0 t0 hu0 ht0
      have h2 : t0 = approxTimeFn M B n := by omega
      exact ⟨u0, hu0, by rw [← h2]; exact ht0⟩
    rcases hcases with h | ⟨u, hu, h⟩
    · exact hzero h
    · rcases G_cases M B u with ⟨hg, _⟩ | ⟨hg1, _⟩
      · exact hzero (h.trans hg)
      · exact ⟨u, (mem_words n u).1 hu, by rw [h]; exact hg1⟩
  · left
    push_neg at hex
    refine ⟨?_, fun u hu hacc => hex u hu hacc⟩
    have h0 : approxTimeFn M B n ≤ 0 := by
      rw [approx_eq, foldl_le]
      refine ⟨le_rfl, fun u hu => ?_⟩
      rcases G_cases M B u with ⟨hg, _⟩ | ⟨hg1, _⟩
      · omega
      · exact (hex u ((mem_words n u).1 hu) ⟨_, hg1.1⟩).elim
    omega

lemma part2 (M : NTM) (n y1 y2 : Nat) (h1 : TimeFnRel M n y1) (h2 : TimeFnRel M n y2) :
    y1 = y2 := by
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  rcases h1a with ⟨hy1, hno1⟩ | ⟨u1, hu1, hm1⟩ <;>
    rcases h2a with ⟨hy2, hno2⟩ | ⟨u2, hu2, hm2⟩
  · omega
  · exact (hno1 u2 hu2 ⟨y2, hm2.1⟩).elim
  · exact (hno2 u1 hu1 ⟨y1, hm1.1⟩).elim
  · have := h2b u1 y1 hu1 hm1
    have := h1b u2 y2 hu2 hm2
    omega

lemma flatMap_len (M : NTM) (b : Nat) (hb : ∀ q s, (M.trans q s).length ≤ b) :
    ∀ l : List (Cfg M.numStates), (l.flatMap (stepCfg M)).length ≤ l.length * b := by
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 : (stepCfg M x).length ≤ b := by
      unfold stepCfg; rw [List.length_map]; exact hb _ _
    have h2 : (xs.length + 1) * b = xs.length * b + b := by ring
    omega

def tr (c : Nat) (q : Fin (c + 2)) (s : Option Bool) : List (Fin (c + 2) × Option Bool × Dir) :=
  if q.val = 0 then
    (match s with
     | some _ => [(q, s, Dir.right)]
     | none => [(⟨1, by omega⟩, none, Dir.right)])
  else if h : q.val + 1 < c + 2 then [(⟨q.val + 1, h⟩, s, Dir.right)] else []

def mach (c : Nat) : NTM := ⟨c + 2, 0, Fin.last (c + 1), tr c⟩

def tp : List Bool → Option Bool × List (Option Bool)
  | [] => (none, [])
  | b :: bs => (some b, bs.map some)

lemma reach_succ_single (M : NTM) (u : List Bool) (t : Nat) (cfg : Cfg M.numStates)
    (h : reach M u t = [cfg]) : reach M u (t + 1) = stepCfg M cfg := by
  show (reach M u t).flatMap (stepCfg M) = stepCfg M cfg
  rw [h, List.flatMap_singleton]

lemma acc_single (M : NTM) (u : List Bool) (t : Nat) (cfg : Cfg M.numStates)
    (h : reach M u t = [cfg]) : AcceptsIn M u t = decide (cfg.state = M.accept) := by
  unfold AcceptsIn; rw [h]; simp

lemma phaseA (c : Nat) (u : List Bool) : ∀ t, t ≤ u.length →
    ∃ cfg : Cfg (mach c).numStates, reach (mach c) u t = [cfg] ∧ cfg.state.val = 0 ∧
      cfg.head = (tp (u.drop t)).1 ∧ cfg.right = (tp (u.drop t)).2 := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨initCfg (mach c) u, rfl, ?_⟩
    cases u with
    | nil => refine ⟨?_, rfl, rfl⟩; simp [initCfg, mach]
    | cons b bs => refine ⟨?_, rfl, rfl⟩; simp [initCfg, mach]
  | succ t ih =>
    intro ht
    obtain ⟨cfg, hr, hs, hh, hri⟩ := ih (by omega)
    obtain ⟨b, bs, hd⟩ : ∃ b bs, u.drop t = b :: bs := by
      cases hdt : u.drop t with
      | nil =>
        have := congrArg List.length hdt
        simp at this
        omega
      | cons b bs => exact ⟨b, bs, rfl⟩
    have hd1 : u.drop (t + 1) = bs := by
      rw [← List.tail_drop, hd, List.tail_cons]
    rw [hd] at hh hri
    rw [reach_succ_single _ _ _ _ hr, hd1]
    obtain ⟨st, l, hdd, r⟩ := cfg
    simp only [tp] at hs hh hri
    subst hh hri
    have htr : (mach c).trans st (some b) = [(st, some b, Dir.right)] := by
      show tr c st (some b) = [(st, some b, Dir.right)]
      exact if_pos hs
    cases bs with
    | nil =>
      refine ⟨⟨st, some b :: l, none, []⟩, ?_, hs, rfl, rfl⟩
      unfold stepCfg
      rw [htr]
      rfl
    | cons b' bs' =>
      refine ⟨⟨st, some b :: l, some b', bs'.map some⟩, ?_, hs, rfl, rfl⟩
      unfold stepCfg
      rw [htr]
      rfl

lemma phaseB (c : Nat) (u : List Bool) : ∀ j, j ≤ c →
    ∃ cfg : Cfg (mach c).numStates, reach (mach c) u (u.length + 1 + j) = [cfg] ∧
      cfg.state.val = j + 1 := by
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨cfg, hr, hs, hh, -⟩ := phaseA c u u.length le_rfl
    rw [List.drop_length] at hh
    rw [Nat.add_zero, reach_succ_single _ _ _ _ hr]
    obtain ⟨st, l, hdd, r⟩ := cfg
    simp only [tp] at hs hh
    subst hh
    have htr : (mach c).trans st none =
        [((⟨1, by omega⟩ : Fin (c + 2)), none, Dir.right)] := by
      show tr c st none = [((⟨1, by omega⟩ : Fin (c + 2)), none, Dir.right)]
      simp [tr, hs]
    unfold stepCfg
    rw [htr]
    cases r with
    | nil => exact ⟨_, rfl, rfl⟩
    | cons r0 rs => exact ⟨_, rfl, rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨cfg, hr, hs⟩ := ih (by omega)
    rw [show u.length + 1 + (j + 1) = (u.length + 1 + j) + 1 by omega,
      reach_succ_single _ _ _ _ hr]
    obtain ⟨st, l, hdd, r⟩ := cfg
    simp only at hs
    have h1 : st.val + 1 < c + 2 := by omega
    have htr : (mach c).trans st hdd =
        [((⟨st.val + 1, h1⟩ : Fin (c + 2)), hdd, Dir.right)] := by
      show tr c st hdd = [((⟨st.val + 1, h1⟩ : Fin (c + 2)), hdd, Dir.right)]
      have h0 : st.val ≠ 0 := by omega
      simp [tr, h0, h1]
    unfold stepCfg
    rw [htr]
    cases r with
    | nil => exact ⟨_, rfl, show st.val + 1 = j + 1 + 1 by omega⟩
    | cons r0 rs => exact ⟨_, rfl, show st.val + 1 = j + 1 + 1 by omega⟩

lemma mach_min (c : Nat) (u : List Bool) : MinAcceptTime (mach c) u (u.length + c + 1) := by
  constructor
  · obtain ⟨cfg, hr, hs⟩ := phaseB c u c le_rfl
    rw [show u.length + c + 1 = u.length + 1 + c by omega, acc_single _ _ _ _ hr]
    simp only [decide_eq_true_eq]
    apply Fin.ext
    exact hs
  · intro s hs
    have h2 : ((mach c).accept).val = c + 1 := rfl
    rcases Nat.lt_or_ge u.length s with h | h
    · obtain ⟨j, rfl⟩ : ∃ j, s = u.length + 1 + j := ⟨s - u.length - 1, by omega⟩
      obtain ⟨cfg, hr, hst⟩ := phaseB c u j (by omega)
      rw [acc_single _ _ _ _ hr]
      simp only [decide_eq_false_iff_not]
      intro heq
      have := congrArg Fin.val heq
      rw [hst] at this
      omega
    · obtain ⟨cfg, hr, hst, -, -⟩ := phaseA c u s h
      rw [acc_single _ _ _ _ hr]
      simp only [decide_eq_false_iff_not]
      intro heq
      have := congrArg Fin.val heq
      rw [hst] at this
      omega

end W21mo307288

open OMA.S_mo_307288 W21mo307288 in
theorem OMA.solution : type_of% @OMA.S_mo_307288.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M n
    obtain ⟨B, hB⟩ := bound_exists M n
    exact ⟨_, part6 M n B hB⟩
  · intro M n y1 y2 h1 h2
    exact part2 M n y1 y2 h1 h2
  · intro M m n y1 y2 hmn h1 h2
    rcases h1.1 with ⟨hy, -⟩ | ⟨u, hu, hmu⟩
    · omega
    · exact h2.2 u y1 (le_trans hu hmn) hmu
  · intro M k1 k2 n1 n2 hk hn
    rw [approx_eq M k1 n1, foldl_le]
    refine ⟨Nat.zero_le _, fun u hu => ?_⟩
    have hu2 : u ∈ allWordsUpTo n2 := (mem_words n2 u).2 (le_trans ((mem_words n1 u).1 hu) hn)
    have h1 : G M k2 u ≤ approxTimeFn M k2 n2 := by
      rw [approx_eq]; exact ((foldl_le (G M k2) _ 0 _).1 le_rfl).2 u hu2
    exact le_trans (G_mono M u hk) h1
  · intro M n y
    constructor
    · intro h
      obtain ⟨B, hB⟩ := bound_exists M n
      refine ⟨B, fun k hk => ?_⟩
      have h2 := part6 M n k (fun u t hu ht => le_trans (hB u t hu ht) hk)
      exact part2 M n _ _ h2 h
    · rintro ⟨K, hK⟩
      obtain ⟨B, hB⟩ := bound_exists M n
      have h2 := part6 M n (max K B)
        (fun u t hu ht => le_trans (hB u t hu ht) (le_max_right _ _))
      rw [hK (max K B) (le_max_left _ _)] at h2
      exact h2
  · intro M n B hB
    exact part6 M n B hB
  · intro M b hb u t
    induction t with
    | zero => simp [reach]
    | succ t ih =>
      show ((reach M u t).flatMap (stepCfg M)).length ≤ b ^ (t + 1)
      calc ((reach M u t).flatMap (stepCfg M)).length ≤ (reach M u t).length * b :=
            flatMap_len M b hb _
        _ ≤ b ^ t * b := Nat.mul_le_mul_right _ ih
        _ = b ^ (t + 1) := (pow_succ b t).symm
  · intro c
    refine ⟨mach c, fun n => ⟨Or.inr ⟨List.replicate n false, by simp, ?_⟩, ?_⟩⟩
    · have := mach_min c (List.replicate n false)
      rw [List.length_replicate] at this
      exact this
    · intro u t hu ht
      have := min_unique ht (mach_min c u)
      omega

import OMAStatements.S_oeis_a191792_c2
import Mathlib

namespace OMA.P_oeis_a191792_c2

open OMA.S_oeis_a191792_c2


abbrev Word := List Bool

def joinWords (n : ℕ) (left right : Fin (n+1) → List Word)
    (join : Word → Word → Word) : List Word :=
  (List.finRange (n+1)).flatMap fun i =>
    ((left i).product (right ⟨n-i.val, by omega⟩)).map fun uv => join uv.1 uv.2

def longTail (n : ℕ) (e : Fin (n+1) → List Word) : List Word :=
  joinWords n (fun i => if i.val = 0 then [] else e i) e
    (fun u v => true :: (u ++ false :: v))

def excursions (n : ℕ) : List Word :=
  (if n = 0 then [[]] else []) ++
  (if n = 2 then [[true, false]] else []) ++
  (if h : 2 ≤ n then longTail (n-2) (fun i => excursions i.val) else []) ++
  (if h : 4 ≤ n then
    (longTail (n-4) (fun i => excursions i.val)).map (fun w => true :: false :: w)
   else [])
termination_by n
decreasing_by all_goals have := i.isLt; omega

def prefixes (n : ℕ) : List Word :=
  excursions n ++ (if _h : 1 ≤ n then
    joinWords (n-1) (fun i => excursions i.val) (fun i => prefixes i.val)
      (fun u v => u ++ true :: v)
  else [])
termination_by n
decreasing_by have := i.isLt; omega



def dy : ℕ → List Bool → Bool
  | _, [] => true
  | h, true :: w => dy (h+1) w
  | 0, false :: _ => false
  | h+1, false :: w => dy h w

def fh : ℕ → List Bool → ℕ
  | h, [] => h
  | h, true :: w => fh (h+1) w
  | 0, false :: w => fh 0 w
  | h+1, false :: w => fh h w

@[simp] lemma dy_nil (h : ℕ) : dy h [] = true := by simp [dy]
@[simp] lemma dy_T (h : ℕ) (w) : dy h (true :: w) = dy (h+1) w := by simp [dy]
@[simp] lemma dy_F0 (w) : dy 0 (false :: w) = false := by simp [dy]
@[simp] lemma dy_F (h : ℕ) (w) : dy (h+1) (false :: w) = dy h w := by simp [dy]
@[simp] lemma fh_nil (h : ℕ) : fh h [] = h := by simp [fh]
@[simp] lemma fh_T (h : ℕ) (w) : fh h (true :: w) = fh (h+1) w := by simp [fh]
@[simp] lemma fh_F (h : ℕ) (w) : fh (h+1) (false :: w) = fh h w := by simp [fh]

lemma dy_app : ∀ (u v : List Bool) (h : ℕ), dy h (u ++ v) = (dy h u && dy (fh h u) v)
  | [], v, h => by simp
  | true :: u, v, h => by simp [dy_app u v (h+1)]
  | false :: u, v, 0 => by simp
  | false :: u, v, h+1 => by simp [dy_app u v h]

lemma fh_app : ∀ (u v : List Bool) (h : ℕ), dy h u = true → fh h (u ++ v) = fh (fh h u) v
  | [], v, h, _ => by simp
  | true :: u, v, h, hd => by simp at hd; simp [fh_app u v (h+1) hd]
  | false :: u, v, 0, hd => by simp at hd
  | false :: u, v, h+1, hd => by simp at hd; simp [fh_app u v h hd]

lemma shift : ∀ (u : List Bool) (h k : ℕ), dy h u = true → dy (h+k) u = true ∧ fh (h+k) u = fh h u + k
  | [], h, k, _ => by simp
  | true :: u, h, k, hd => by
      simp at hd ⊢; have := shift u (h+1) k hd; rw [show h + k + 1 = h + 1 + k by omega]; exact this
  | false :: u, 0, k, hd => by simp at hd
  | false :: u, h+1, k, hd => by
      simp at hd ⊢; have := shift u h k hd; rw [show h + 1 + k = h + k + 1 by omega]; simpa using this

/-- An excursion: never below its start, and ends at its start. -/
def Ex (u : List Bool) : Prop := dy 0 u = true ∧ fh 0 u = 0

lemma ex_arch {u v : List Bool} (hu : Ex u) (hv : Ex v) : Ex (true :: (u ++ false :: v)) := by
  obtain ⟨d1, f1⟩ := hu; obtain ⟨d2, f2⟩ := hv
  have s := shift u 0 1 d1
  simp only [zero_add] at s
  refine ⟨?_, ?_⟩
  · simp [dy_app, s.1, s.2, f1, d2]
  · simp [fh_app _ _ _ s.1, s.2, f1, f2]

lemma firstDown : ∀ (n : ℕ) (w : List Bool) (h : ℕ), w.length ≤ n → dy (h+1) w = true → fh (h+1) w ≤ h →
    ∃ u v, w = u ++ false :: v ∧ Ex u ∧ dy h v = true ∧ fh h v = fh (h+1) w := by
  intro n
  induction n with
  | zero => intro w h hl _ hf; cases w with
    | nil => simp at hf
    | cons _ _ => simp at hl
  | succ n ih =>
    intro w h hl hd hf
    match w with
    | [] => simp at hf
    | false :: w' => exact ⟨[], w', by simp, by simp [Ex], by simpa using hd, by simp⟩
    | true :: w' =>
      simp at hd hf hl
      obtain ⟨u1, v1, rfl, e1, d1, f1⟩ := ih w' (h+1) (by omega) hd (by omega)
      have hl' : v1.length ≤ n := by simp at hl; omega
      obtain ⟨u2, v2, rfl, e2, d2, f2⟩ := ih v1 h hl' d1 (by omega)
      refine ⟨true :: (u1 ++ false :: u2), v2, by simp, ex_arch e1 e2, d2, ?_⟩
      simp only [fh_T]; rw [f2, ← f1]

lemma ex_uniq {u v u' v' : List Bool} (hu : Ex u) (hu' : Ex u')
    (e : u ++ false :: v = u' ++ false :: v') : u = u' ∧ v = v' := by
  rcases List.append_eq_append_iff.mp e with ⟨a, rfl, h2⟩ | ⟨c, rfl, h2⟩
  · cases a with
    | nil => simp at h2; simp [h2]
    | cons x a =>
      simp at h2; obtain ⟨rfl, -⟩ := h2
      have := hu'.1; rw [dy_app, hu.2] at this; simp at this
  · cases c with
    | nil => simp at h2; simp [h2]
    | cons x c =>
      simp at h2; obtain ⟨rfl, -⟩ := h2
      have := hu.1; rw [dy_app, hu'.2] at this; simp at this


def B (w : List Bool) : Prop := [true, false, true, false] <:+: w

lemma B_nil : ¬ B [] := by simp [B]

lemma B_cons (a : Bool) (w : List Bool) :
    B (a :: w) ↔ [true, false, true, false] <+: a :: w ∨ B w := by
  unfold B; exact List.infix_cons_iff

lemma B_of_infix {u w : List Bool} (h : u <:+: w) (hb : B u) : B w := hb.trans h

lemma B1 : ∀ (x y : List Bool), (∀ z, y ≠ false :: z) → (∀ z, y ≠ true :: false :: z) →
    (B (x ++ y) ↔ B x ∨ B y)
  | [], y, _, _ => by simp [B_nil]
  | a :: x, y, h1, h2 => by
    rw [List.cons_append, B_cons, B_cons, B1 x y h1 h2]
    have : [true, false, true, false] <+: a :: (x ++ y) ↔ [true, false, true, false] <+: a :: x := by
      rcases x with _ | ⟨b, _ | ⟨c, _ | ⟨d, x⟩⟩⟩
      · rcases y with _ | ⟨e, _ | ⟨f, y⟩⟩ <;> simp_all
      · rcases y with _ | ⟨e, _ | ⟨f, y⟩⟩ <;> simp_all
      · rcases y with _ | ⟨e, y⟩ <;> simp_all
      · simp
    rw [this]; tauto

lemma B2 : ∀ (x v : List Bool), x.getLast? ≠ some true →
    (B (x ++ false :: v) ↔ B x ∨ B v)
  | [], v, _ => by simp [B_nil, B_cons]
  | a :: x, v, hl => by
    have hl' : x.getLast? ≠ some true := by
      rcases x with _ | ⟨b, x⟩
      · simp
      · simpa [List.getLast?_cons_cons] using hl
    rw [List.cons_append, B_cons, B_cons, B2 x v hl']
    have : [true, false, true, false] <+: a :: (x ++ false :: v) ↔ [true, false, true, false] <+: a :: x := by
      rcases x with _ | ⟨b, _ | ⟨c, _ | ⟨d, x⟩⟩⟩
      · simp at hl; simp [hl]
      · simp
      · simp at hl; simp [hl]
      · simp
    rw [this]; tauto

def E (w : List Bool) : Prop := Ex w ∧ ¬ B w
def Pf (w : List Bool) : Prop := dy 0 w = true ∧ ¬ B w

lemma ex_nil : Ex [] := by simp [Ex]

lemma ex_head {u : List Bool} (hu : dy 0 u = true) : ∀ z, u ≠ false :: z := by
  rintro z rfl; simp at hu

lemma ex_last {u : List Bool} (hu : Ex u) : u.getLast? ≠ some true := by
  intro h
  obtain ⟨z, rfl⟩ := List.getLast?_eq_some_iff.mp h
  have d := hu.1; rw [dy_app] at d; simp only [Bool.and_eq_true] at d
  have := hu.2; rw [fh_app _ _ _ d.1] at this; simp at this

lemma B_T {u : List Bool} (hu : dy 0 u = true) : B (true :: u) ↔ B u := by
  rw [B_cons]
  have : ¬ [true, false, true, false] <+: true :: u := by
    intro h; rcases u with _ | ⟨b, u⟩
    · simp at h
    · simp at h; obtain ⟨rfl, -⟩ := h; simp at hu
  tauto

lemma exc_dec (w : List Bool) (hw : E w) : w = [] ∨ w = [true, false] ∨
    (∃ u v, u ≠ [] ∧ E u ∧ E v ∧ w = true :: (u ++ false :: v)) ∨
    (∃ u v, u ≠ [] ∧ E u ∧ E v ∧ w = true :: false :: true :: (u ++ false :: v)) := by
  obtain ⟨⟨hd, hf⟩, hb⟩ := hw
  have arch : ∀ x : List Bool, Ex (true :: x) → ∃ u v, x = u ++ false :: v ∧ Ex u ∧ Ex v := by
    intro x ⟨d, f⟩
    simp only [dy_T, fh_T, zero_add] at d f
    obtain ⟨u, v, rfl, e, d2, f2⟩ := firstDown _ x 0 le_rfl d (by rw [zero_add]; omega)
    exact ⟨u, v, rfl, e, d2, by rw [f2, f]⟩
  rcases w with _ | ⟨a, w⟩
  · left; rfl
  cases a
  · simp at hd
  obtain ⟨u, v, rfl, eu, ev⟩ := arch w ⟨hd, hf⟩
  have hbu : ¬ B u := fun h => hb (B_of_infix ⟨[true], false :: v, by simp⟩ h)
  have hbv : ¬ B v := fun h => hb (B_of_infix ⟨true :: u ++ [false], [], by simp⟩ h)
  by_cases hu : u = []
  · subst hu
    rcases v with _ | ⟨b, v'⟩
    · right; left; rfl
    cases b
    · simp [Ex] at ev
    obtain ⟨u', v'', rfl, eu', ev''⟩ := arch v' ev
    have hbu' : ¬ B u' := fun h => hbv (B_of_infix ⟨[true], false :: v'', by simp⟩ h)
    have hbv'' : ¬ B v'' := fun h => hbv (B_of_infix ⟨true :: u' ++ [false], [], by simp⟩ h)
    right; right; right
    refine ⟨u', v'', ?_, ⟨eu', hbu'⟩, ⟨ev'', hbv''⟩, by simp⟩
    rintro rfl; exact hb ⟨[], v'', by simp⟩
  · right; right; left
    exact ⟨u, v, hu, ⟨eu, hbu⟩, ⟨ev, hbv⟩, rfl⟩

lemma E_nil : E [] := ⟨ex_nil, B_nil⟩

lemma E_TF : E [true, false] := ⟨by simp [Ex], fun h => by simpa using h.length_le⟩

lemma E_arch {u v : List Bool} (hu0 : u ≠ []) (hu : E u) (hv : E v) : E (true :: (u ++ false :: v)) := by
  refine ⟨ex_arch hu.1 hv.1, ?_⟩
  rw [← List.cons_append, B2 _ _ ?_, B_T hu.1.1]
  · exact fun h => h.elim hu.2 hv.2
  · rcases u with _ | ⟨b, u⟩
    · exact absurd rfl hu0
    · rw [List.getLast?_cons_cons]; exact ex_last hu.1

lemma E_TFarch {u v : List Bool} (hu0 : u ≠ []) (hu : E u) (hv : E v) :
    E (true :: false :: true :: (u ++ false :: v)) := by
  have h := E_arch hu0 hu hv
  refine ⟨?_, ?_⟩
  · have := ex_arch ex_nil h.1; simpa using this
  · rw [B_cons, B_cons]
    rintro (h1 | h1 | h1)
    · rcases u with _ | ⟨b, u⟩
      · exact hu0 rfl
      · simp at h1; subst h1; exact absurd hu.1.1 (by simp)
    · simp at h1
    · exact h.2 h1


lemma lastZero (w : List Bool) : dy 0 w = true → 0 < fh 0 w →
    ∃ u v, w = u ++ true :: v ∧ Ex u ∧ dy 0 v = true := by
  induction w using List.reverseRecOn with
  | nil => intro _ h; simp at h
  | append_singleton w a ih =>
    intro hd hf
    rw [dy_app] at hd; simp only [Bool.and_eq_true] at hd
    rw [fh_app _ _ _ hd.1] at hf
    rcases hk : fh 0 w with _ | k
    · rw [hk] at hd hf
      cases a
      · simp at hd
      · exact ⟨w, [], by simp, ⟨hd.1, hk⟩, by simp⟩
    · obtain ⟨u, v, rfl, eu, dv⟩ := ih hd.1 (by omega)
      have s := shift v 0 1 dv
      simp only [zero_add] at s
      have hfw : fh 0 (u ++ true :: v) = fh 0 v + 1 := by
        rw [fh_app _ _ _ eu.1, eu.2, fh_T, s.2]
      rw [hk] at hd hf
      refine ⟨u, v ++ [a], by simp, eu, ?_⟩
      rw [dy_app, dv, Bool.true_and]
      have hv : fh 0 v = k := by omega
      rw [hv]
      cases a
      · rcases k with _ | k
        · simp at hf
        · simp
      · simp

lemma pre_dec (w : List Bool) (hw : Pf w) : E w ∨ ∃ u v, E u ∧ Pf v ∧ w = u ++ true :: v := by
  by_cases h0 : fh 0 w = 0
  · exact Or.inl ⟨⟨hw.1, h0⟩, hw.2⟩
  · obtain ⟨u, v, rfl, eu, dv⟩ := lastZero w hw.1 (by omega)
    right
    refine ⟨u, v, ⟨eu, fun h => hw.2 (B_of_infix ⟨[], true :: v, by simp⟩ h)⟩,
      ⟨dv, fun h => hw.2 (B_of_infix ⟨u ++ [true], [], by simp⟩ h)⟩, rfl⟩

lemma Pf_of_E {w : List Bool} (h : E w) : Pf w := ⟨h.1.1, h.2⟩

lemma Pf_build {u v : List Bool} (hu : E u) (hv : Pf v) : Pf (u ++ true :: v) := by
  have s := shift v 0 1 hv.1
  simp only [zero_add] at s
  refine ⟨?_, ?_⟩
  · rw [dy_app, hu.1.1, hu.1.2]; simpa using s.1
  · rw [B1 _ _ (by simp) ?_, B_T hv.1]
    · exact fun h => h.elim hu.2 hv.2
    · rintro z h; simp at h; subst h; exact absurd hv.1 (by simp)

lemma fh_pos {u v : List Bool} (hu : Ex u) (hv : dy 0 v = true) : fh 0 (u ++ true :: v) = fh 0 v + 1 := by
  have s := shift v 0 1 hv
  simp only [zero_add] at s
  rw [fh_app _ _ _ hu.1, hu.2, fh_T, s.2]

lemma pre_uniq {u v u' v' : List Bool} (hu : Ex u) (hu' : Ex u') (hv : dy 0 v = true) (hv' : dy 0 v' = true)
    (e : u ++ true :: v = u' ++ true :: v') : u = u' ∧ v = v' := by
  rcases List.append_eq_append_iff.mp e with ⟨a, rfl, h2⟩ | ⟨c, rfl, h2⟩
  · cases a with
    | nil => simp at h2; simp [h2]
    | cons x a =>
      simp at h2; obtain ⟨rfl, rfl⟩ := h2
      have da : dy 0 a = true := by rw [dy_app] at hv; simp at hv; exact hv.1
      have := fh_pos hu da; rw [hu'.2] at this; omega
  · cases c with
    | nil => simp at h2; simp [h2]
    | cons x c =>
      simp at h2; obtain ⟨rfl, rfl⟩ := h2
      have dc : dy 0 c = true := by rw [dy_app] at hv'; simp at hv'; exact hv'.1
      have := fh_pos hu' dc; rw [hu.2] at this; omega

lemma mem_join (n : ℕ) (l r : Fin (n+1) → List Word) (j : Word → Word → Word) (w : Word) :
    w ∈ joinWords n l r j ↔ ∃ i : Fin (n+1), ∃ u ∈ l i, ∃ v ∈ r ⟨n - i.val, by omega⟩, w = j u v := by
  simp [joinWords, List.product]
  constructor
  · rintro ⟨i, u, hu, v, hv, rfl⟩; exact ⟨i, u, hu, v, hv, rfl⟩
  · rintro ⟨i, u, hu, v, hv, rfl⟩; exact ⟨i, u, hu, v, hv, rfl⟩


lemma mem_long (m : ℕ) (ih : ∀ i ≤ m, ∀ u, u ∈ excursions i ↔ u.length = i ∧ E u) (w : Word) :
    w ∈ longTail m (fun i => excursions i.val) ↔
      ∃ u v, u ≠ [] ∧ E u ∧ E v ∧ u.length + v.length = m ∧ w = true :: (u ++ false :: v) := by
  rw [longTail, mem_join]
  constructor
  · rintro ⟨i, u, hu, v, hv, rfl⟩
    split_ifs at hu with h0
    · simp at hu
    rw [ih i (by omega)] at hu
    rw [ih _ (by omega)] at hv
    refine ⟨u, v, ?_, hu.2, hv.2, ?_, rfl⟩
    · rintro rfl; simp at hu; omega
    · have := i.isLt; simp only at hv; omega
  · rintro ⟨u, v, hu0, eu, ev, hl, rfl⟩
    have hlen : u.length ≠ 0 := by simpa using hu0
    refine ⟨⟨u.length, by omega⟩, u, ?_, v, ?_, rfl⟩
    · simp only [hlen, if_false]; exact (ih _ (by omega) u).mpr ⟨rfl, eu⟩
    · exact (ih _ (by omega) v).mpr ⟨by simp only; omega, ev⟩

theorem mem_exc (n : ℕ) : ∀ w, w ∈ excursions n ↔ w.length = n ∧ E w := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w
  rw [excursions]
  simp only [List.mem_append]
  constructor
  · rintro (((h | h) | h) | h)
    · split_ifs at h with hn
      · simp at h; subst h; exact ⟨by simp [hn], E_nil⟩
      · simp at h
    · split_ifs at h with hn
      · simp at h; subst h; exact ⟨by simp [hn], E_TF⟩
      · simp at h
    · split_ifs at h with hn
      · rw [mem_long (n-2) (fun i hi => ih i (by omega))] at h
        obtain ⟨u, v, hu0, eu, ev, hl, rfl⟩ := h
        exact ⟨by simp; omega, E_arch hu0 eu ev⟩
      · simp at h
    · split_ifs at h with hn
      · rw [List.mem_map] at h
        obtain ⟨w', hw', rfl⟩ := h
        rw [mem_long (n-4) (fun i hi => ih i (by omega))] at hw'
        obtain ⟨u, v, hu0, eu, ev, hl, rfl⟩ := hw'
        exact ⟨by simp; omega, E_TFarch hu0 eu ev⟩
      · simp at h
  · rintro ⟨rfl, hw⟩
    rcases exc_dec w hw with rfl | rfl | ⟨u, v, hu0, eu, ev, rfl⟩ | ⟨u, v, hu0, eu, ev, rfl⟩
    · left; left; left; simp
    · left; left; right; simp
    · left; right
      have hlen : u.length ≠ 0 := by simpa using hu0
      rw [dif_pos (by simp; omega), mem_long _ (fun i hi => ih i (by simp at hi ⊢; omega))]
      exact ⟨u, v, hu0, eu, ev, by simp, rfl⟩
    · right
      have hlen : u.length ≠ 0 := by simpa using hu0
      rw [dif_pos (by simp; omega), List.mem_map]
      refine ⟨true :: (u ++ false :: v), ?_, rfl⟩
      rw [mem_long _ (fun i hi => ih i (by simp at hi ⊢; omega))]
      exact ⟨u, v, hu0, eu, ev, by simp, rfl⟩

theorem mem_pre (n : ℕ) : ∀ w, w ∈ prefixes n ↔ w.length = n ∧ Pf w := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w
  rw [prefixes]
  simp only [List.mem_append]
  constructor
  · rintro (h | h)
    · rw [mem_exc] at h; exact ⟨h.1, Pf_of_E h.2⟩
    · split_ifs at h with hn
      · rw [mem_join] at h
        obtain ⟨i, u, hu, v, hv, rfl⟩ := h
        rw [mem_exc] at hu
        have := i.isLt
        rw [ih _ (by omega)] at hv
        refine ⟨?_, Pf_build hu.2 hv.2⟩
        simp only at hv; simp; omega
      · simp at h
  · rintro ⟨rfl, hw⟩
    rcases pre_dec w hw with h | ⟨u, v, eu, pv, rfl⟩
    · left; exact (mem_exc _ _).mpr ⟨rfl, h⟩
    · right
      rw [dif_pos (by simp only [List.length_append, List.length_cons]; omega), mem_join]
      refine ⟨⟨u.length, by simp⟩, u, (mem_exc _ _).mpr ⟨rfl, eu⟩, v, ?_, rfl⟩
      show v ∈ prefixes ((u ++ true :: v).length - 1 - u.length)
      rw [ih _ (by simp; omega)]
      exact ⟨by simp, pv⟩


lemma nodup_join (n : ℕ) (l r : Fin (n+1) → List Word) (j : Word → Word → Word)
    (hl : ∀ i, (l i).Nodup) (hr : ∀ i, (r i).Nodup)
    (hinj : ∀ (i i' : Fin (n+1)) (u v u' v' : Word), u ∈ l i → v ∈ r ⟨n - i.val, by omega⟩ →
      u' ∈ l i' → v' ∈ r ⟨n - i'.val, by omega⟩ → j u v = j u' v' → i = i' ∧ u = u' ∧ v = v') :
    (joinWords n l r j).Nodup := by
  unfold joinWords
  rw [List.nodup_flatMap]
  constructor
  · intro i _
    apply List.Nodup.map_on
    · rintro ⟨u, v⟩ hx ⟨u', v'⟩ hy hxy
      simp [List.product] at hx hy
      obtain ⟨-, h2, h3⟩ := hinj i i u v u' v' hx.1 hx.2 hy.1 hy.2 hxy
      simp [h2, h3]
    · exact (hl i).product (hr _)
  · refine List.Nodup.pairwise_of_forall_ne (List.nodup_finRange _) ?_
    intro i _ i' _ hne w hw hw'
    simp [List.product] at hw hw'
    obtain ⟨u, hu, v, hv, rfl⟩ := hw
    obtain ⟨u', hu', v', hv', he⟩ := hw'
    exact hne (hinj i i' u v u' v' hu hv hu' hv' he.symm).1

lemma nodup_long (m : ℕ) (ih : ∀ i ≤ m, (excursions i).Nodup) :
    (longTail m (fun i => excursions i.val)).Nodup := by
  unfold longTail
  apply nodup_join
  · intro i; split_ifs
    · simp
    · exact ih _ (by omega)
  · intro i; exact ih _ (by omega)
  · intro i i' u v u' v' hu hv hu' hv' he
    split_ifs at hu hu' <;> try simp at hu hu'
    rw [mem_exc] at hu hu' hv hv'
    simp only [List.cons.injEq, true_and] at he
    obtain ⟨rfl, rfl⟩ := ex_uniq hu.2.1 hu'.2.1 he
    exact ⟨Fin.ext (hu.1.symm.trans hu'.1), rfl, rfl⟩

lemma long_shape (m : ℕ) (w : Word) (h : w ∈ longTail m (fun i => excursions i.val)) :
    ∃ t, w = true :: true :: t := by
  rw [mem_long m (fun i _ => mem_exc i)] at h
  obtain ⟨u, v, hu0, eu, -, -, rfl⟩ := h
  rcases u with _ | ⟨b, u⟩
  · exact absurd rfl hu0
  · cases b
    · exact absurd eu.1.1 (by simp)
    · exact ⟨u ++ false :: v, rfl⟩

theorem nodup_exc (n : ℕ) : (excursions n).Nodup := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rw [excursions]
  refine List.Nodup.append (List.Nodup.append (List.Nodup.append ?_ ?_ ?_) ?_ ?_) ?_ ?_
  · split_ifs <;> simp
  · split_ifs <;> simp
  · intro a ha hb; split_ifs at ha hb <;> simp_all
  · split_ifs with h
    · exact nodup_long _ (fun i hi => ih i (by omega))
    · simp
  · intro a ha hb
    split_ifs at hb with h
    · obtain ⟨t, rfl⟩ := long_shape _ _ hb
      simp only [List.mem_append] at ha
      rcases ha with ha | ha <;> split_ifs at ha <;> simp at ha
    · simp at hb
  · split_ifs with h
    · refine List.Nodup.map (fun x y hxy => ?_) (nodup_long _ (fun i hi => ih i (by omega)))
      simpa using hxy
    · simp
  · intro a ha hb
    split_ifs at hb with h
    · rw [List.mem_map] at hb
      obtain ⟨w', hw', rfl⟩ := hb
      obtain ⟨t, rfl⟩ := long_shape _ _ hw'
      simp only [List.mem_append] at ha
      rcases ha with (ha | ha) | ha
      · split_ifs at ha <;> simp at ha
      · split_ifs at ha <;> simp at ha
      · split_ifs at ha with h'
        · obtain ⟨t', ht'⟩ := long_shape _ _ ha; simp at ht'
        · simp at ha
    · simp at hb

theorem nodup_pre (n : ℕ) : (prefixes n).Nodup := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rw [prefixes]
  refine List.Nodup.append (nodup_exc n) ?_ ?_
  · split_ifs with h
    · apply nodup_join
      · intro i; exact nodup_exc _
      · intro i; exact ih _ (by omega)
      · intro i i' u v u' v' hu hv hu' hv' he
        rw [mem_exc] at hu hu'
        rw [mem_pre] at hv hv'
        obtain ⟨rfl, rfl⟩ := pre_uniq hu.2.1 hu'.2.1 hv.2.1 hv'.2.1 he
        exact ⟨Fin.ext (hu.1.symm.trans hu'.1), rfl, rfl⟩
    · simp
  · intro a ha hb
    split_ifs at hb with h
    · rw [mem_join] at hb
      obtain ⟨i, u, hu, v, hv, rfl⟩ := hb
      rw [mem_exc] at ha hu
      rw [mem_pre] at hv
      have := fh_pos hu.2.1 hv.2.1
      rw [ha.2.1.2] at this; omega
    · simp at hb


noncomputable section

open PowerSeries

def wordSeries (f : ℕ → List Word) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((f n).length : ℚ)

def excSeries := wordSeries excursions

def prefixSeries := wordSeries prefixes

end

/-! ## The statement's objects are the members of the list `prefixes n` -/

lemma lf_aux : ∀ (w : List Bool) (h : ℕ),
    (∀ k : ℕ, (w.take k).count false ≤ h + (w.take k).count true) ↔ dy h w = true
  | [], h => by simp
  | true :: w, h => by
    rw [dy_T, ← lf_aux w (h+1)]
    constructor
    · intro H k; have := H (k+1); simp at this; omega
    · intro H k; rcases k with _ | k
      · simp
      · have := H k; simp; omega
  | false :: w, 0 => by
    simp only [dy_F0, Bool.false_eq_true, iff_false, not_forall, not_le]
    exact ⟨1, by simp⟩
  | false :: w, h+1 => by
    rw [dy_F, ← lf_aux w h]
    constructor
    · intro H k; have := H (k+1); simp at this; omega
    · intro H k; rcases k with _ | k
      · simp
      · have := H k; simp; omega

lemma lf_iff (w : List Bool) : IsLeftFactor w ↔ dy 0 w = true := by
  rw [IsLeftFactor, ← lf_aux w 0]; simp

lemma count_eq (n : ℕ) : count n = (prefixes n).length := by
  have e1 : Nat.card {w : Fin n → Bool // IsLeftFactor (List.ofFn w) ∧ ¬ HasUDUD (List.ofFn w)} =
      Nat.card {l : List Bool // l ∈ prefixes n} := by
    refine Nat.card_congr (Equiv.ofBijective (fun w => ⟨List.ofFn w.1, (mem_pre n _).mpr
      ⟨by simp, (lf_iff _).mp w.2.1, w.2.2⟩⟩) ⟨?_, ?_⟩)
    · intro x y hxy
      simp only [Subtype.mk.injEq] at hxy
      exact Subtype.ext (List.ofFn_injective hxy)
    · rintro ⟨l, hl⟩
      obtain ⟨hlen, hd, hb⟩ := (mem_pre n l).mp hl
      subst hlen
      refine ⟨⟨l.get, ?_⟩, ?_⟩
      · rw [List.ofFn_get]; exact ⟨(lf_iff l).mpr hd, hb⟩
      · simp only [List.ofFn_get]
  have e2 : Nat.card {l : List Bool // l ∈ prefixes n} = (prefixes n).toFinset.card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun l => List.mem_toFinset.symm))
  rw [count, e1, e2, List.toFinset_card_of_nodup (nodup_pre n)]
noncomputable section
open PowerSeries

lemma ec (n : ℕ) : coeff n excSeries = (excursions n).length := by simp [excSeries,wordSeries]

lemma pc (n : ℕ) : coeff n prefixSeries = (prefixes n).length := by simp [prefixSeries,wordSeries]

lemma jc (n : ℕ) (l r : ℕ → List Word) (j : Word → Word → Word) :
    ((joinWords n (l ·) (r ·) j).length : ℚ) = coeff n (wordSeries l * wordSeries r) := by
  have : (joinWords n (l ·) (r ·) j).length = ∑ i : Fin (n+1), (l i).length * (r (n-i)).length := by
    simp [joinWords, List.length_flatMap, Fin.sum_univ_def, List.product]
  rw [this, Nat.cast_sum, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
  simp [wordSeries]

lemma lc (n : ℕ) : ((longTail n fun i => excursions i).length : ℚ) = coeff n ((excSeries-1)*excSeries) := by
  refine (jc n (fun i => if i = 0 then [] else excursions i) excursions _).trans ?_
  congr 2; ext (_|n)
  · have : excursions 0 = [[]] := by rw [excursions]; rfl
    rw [map_sub, ec, this]; simp [wordSeries]
  · simp [wordSeries, ec]

lemma he : excSeries = (1+X^2) + X^2*(excSeries-1)*(1+X^2)*excSeries := by
  calc _ = (1+X^2) + X^2*((excSeries-1)*excSeries) + X^4*((excSeries-1)*excSeries) := by
        ext n
        simp only [map_add, coeff_X_pow_mul', coeff_one, coeff_X_pow, ec]
        rw [excursions]
        simp only [List.length_append, Nat.cast_add]
        split_ifs <;> simp_all [lc]
    _ = _ := by ring

lemma hp : prefixSeries = excSeries + X*excSeries*prefixSeries := by
  ext (_|n) <;> rw [mul_assoc, map_add, pc, ec, prefixes] <;> simp only [List.length_append, Nat.cast_add]
  · simp [coeff_zero_X_mul]
  · simp only [dif_pos (Nat.le_add_left 1 n), Nat.add_one_sub_one, coeff_succ_X_mul]
    congr 1
    exact jc n excursions prefixes _

abbrev D := derivative ℚ

lemma fo {f : ℚ⟦X⟧} (A B S : Polynomial ℚ) (ha : A ≠ 0) (hs : S ≠ 0) (h : A * D f + B * f = S) : DFinite f := by
  have hd := congr(D $h)
  simp only [map_add, Derivation.leibniz, smul_eq_mul, derivative_coe] at hd
  refine ⟨2, ![S * B.derivative - S.derivative * B, S * (A.derivative + B) - S.derivative * A, S * A], mul_ne_zero hs ha, ?_⟩
  simp [Fin.sum_univ_succ]
  linear_combination (S : ℚ⟦X⟧) * hd - (S.derivative : ℚ⟦X⟧) * h

abbrev G := prefixSeries

lemma ode : X*(1-2*X^2-5*X^4-2*X^6+X^8)*D G + (1-2*X-2*X^2-4*X^3-5*X^4+4*X^5-2*X^6+2*X^7+X^8)*G
    = 1+2*X^2-2*X^4-X^6 := by
  let B : ℚ⟦X⟧ := 1-2*X+X^2-2*X^3+X^4
  let E := B+4*X*(1+X^2)
  let Y := 1+2*X*G
  let t := 1+X*G
  have hQ : B * Y^2 = E := by
    linear_combination 4*X*(t^2*he + (t - X^2*(1+X^2)*(excSeries*t+G-t))*hp)
  have hd := congr(D $hQ)
  simp only [Derivation.leibniz, smul_eq_mul, derivative_pow] at hd
  norm_num at hd
  have hl : 2*B*E*D Y = (B*D E-D B*E)*Y := by
    linear_combination B*Y*hd - (D B*Y+2*B*D Y)*hQ
  simp [E,B,Y,←map_ofNat C] at hl
  simp only [map_ofNat] at hl
  apply mul_left_cancel₀ (a := (4:ℚ⟦X⟧)) fun h => by
    simpa [map_ofNat] using congr(constantCoeff $h)
  linear_combination hl

lemma df : DFinite G := by
  let z := (Polynomial.X : Polynomial ℚ)
  refine fo (z*(1-2*z^2-5*z^4-2*z^6+z^8)) (1-2*z-2*z^2-4*z^3-5*z^4+4*z^5-2*z^6+2*z^7+z^8)
    (1+2*z^2-2*z^4-z^6) (fun h => ?_) (fun h => ?_) ?_
  all_goals try have := congr(Polynomial.eval 2 $h); norm_num [z] at this
  · have c (n : ℕ) [n.AtLeastTwo] : ((OfNat.ofNat n : Polynomial ℚ) : ℚ⟦X⟧) = OfNat.ofNat n :=
      map_natCast (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) n
    simpa [z, c] using ode

end

open PowerSeries in
lemma series_eq : prefixSeries = PowerSeries.mk a := by
  ext n
  simp [prefixSeries, wordSeries, a, count_eq]

end OMA.P_oeis_a191792_c2

open OMA.P_oeis_a191792_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a191792_c2.main := by
  refine ⟨series_eq ▸ df, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have ha : ∀ k, OMA.S_oeis_a191792_c2.a k = coeff k G := by
    intro k; rw [G, series_eq, coeff_mk]
  simp only [ha]
  have hc := congr(coeff (m+8) $ode)
  cases m <;> simp [←map_ofNat C,add_mul,sub_mul,mul_assoc,coeff_C_mul,
    coeff_derivative,coeff_X_pow_mul',add_assoc] at hc ⊢ <;> linarith

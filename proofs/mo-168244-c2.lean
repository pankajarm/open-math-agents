import OMAStatements.S_mo_168244_c2
import Mathlib

namespace SBMc2

open OMA.S_mo_168244_c2 OMA.S_mo_168244_c2.Fml

section sem
variable {W : Type} {R : W → W → Prop} {V : ℕ → W → Prop}

lemma sat_dia (A : Fml) (w : W) : Sat R V A.dia w ↔ ∃ v, R w v ∧ Sat R V A v := by
  simp only [Fml.dia, Fml.neg, Sat]
  constructor
  · intro h
    by_contra hc
    exact h fun v hv hA => hc ⟨v, hv, hA⟩
  · rintro ⟨v, hv, hA⟩ h
    exact h v hv hA

lemma sat_iff (A B : Fml) (w : W) : Sat R V (A.iff B) w ↔ (Sat R V A w ↔ Sat R V B w) := by
  simp only [Fml.iff, Fml.and, Fml.neg, Sat]
  tauto

end sem

/-! ### Frames -/

/-- `w` is reached from the world in `n` steps among the worlds that `w` sees. -/
inductive Back {W : Type} (R : W → W → Prop) (w : W) : ℕ → W → Prop
  | zero : Back R w 0 w
  | succ {n : ℕ} {u v : W} : R w v → R v u → Back R w n u → Back R w (n + 1) v

lemma frame_id {W : Type} {R : W → W → Prop} (hT : ∀ w, R w w)
    (hSB : ∀ (P : W → Prop) (w : W), (∀ v, R w v → (∃ u, R v u ∧ P u) → P v) →
      P w → ∀ v, R w v → P v)
    (hM : ∀ (P : W → Prop) (w : W), (∀ v, R w v → ∃ u, R v u ∧ P u) →
      ∃ v, R w v ∧ ∀ u, R v u → P u)
    (w v : W) (hwv : R w v) : v = w := by
  classical
  by_contra hne
  have hex : ∀ u, R w u → ∃ n, Back R w n u :=
    hSB (fun u => ∃ n, Back R w n u) w
      (fun u hu ⟨x, hux, n, hn⟩ => ⟨n + 1, .succ hu hux hn⟩) ⟨0, .zero⟩
  -- the length of a shortest back path
  let d : W → ℕ := fun u => if h : ∃ n, Back R w n u then Nat.find h else 0
  have hd : ∀ {u} (h : ∃ n, Back R w n u), Back R w (d u) u := by
    intro u h; simp only [d, dif_pos h]; exact Nat.find_spec h
  have hmin : ∀ {u n}, Back R w n u → d u ≤ n := by
    intro u n h
    have h' : ∃ n, Back R w n u := ⟨n, h⟩
    simp only [d, dif_pos h']; exact Nat.find_min' h' h
  have hdw : d w = 0 := Nat.le_zero.1 (hmin .zero)
  have hstep : ∀ (n : ℕ) (u : W), R w u → d u = n + 1 → ∃ x, R w x ∧ R u x ∧ d x = n := by
    intro n u hu hn
    have hb := hd (hex u hu)
    rw [hn] at hb
    cases hb with
    | succ h1 h2 h3 =>
      rename_i x
      have hx : R w x := by
        cases h3 with
        | zero => exact hT w
        | succ h _ _ => exact h
      have hle := hmin h3
      have hge := hmin (Back.succ h1 h2 (hd (hex x hx)))
      exact ⟨x, hx, h2, by omega⟩
  have hone : ∀ (n : ℕ) (u : W), R w u → d u = n + 1 → ∃ x, R w x ∧ d x = 1 := by
    intro n
    induction n with
    | zero => intro u hu h; exact ⟨u, hu, h⟩
    | succ n ih =>
      intro u hu h
      obtain ⟨x, hx, -, hdx⟩ := hstep _ u hu h
      exact ih x hx hdx
  have hdv : d v ≠ 0 := by
    intro h0
    have hb := hd (hex v hwv)
    rw [h0] at hb
    cases hb
    exact hne rfl
  obtain ⟨y, hwy, hdy⟩ := hone (d v - 1) v hwv (by omega)
  -- every world seen by `w` sees worlds of both parities
  have hboth : ∀ u, R w u → (∃ x, R u x ∧ Even (d x)) ∧ ∃ x, R u x ∧ ¬ Even (d x) := by
    intro u hu
    rcases Nat.eq_zero_or_pos (d u) with h0 | hpos
    · have hb := hd (hex u hu)
      rw [h0] at hb
      cases hb
      exact ⟨⟨w, hT w, by simp [hdw]⟩, ⟨y, hwy, by simp [hdy]⟩⟩
    · obtain ⟨x, -, hux, hdx⟩ := hstep (d u - 1) u hu (by omega)
      by_cases he : Even (d u)
      · refine ⟨⟨u, hT u, he⟩, ⟨x, hux, ?_⟩⟩
        rw [Nat.even_iff] at *; omega
      · refine ⟨⟨x, hux, ?_⟩, ⟨u, hT u, he⟩⟩
        rw [Nat.even_iff] at *; omega
  obtain ⟨u, hu, hall⟩ := hM (fun x => Even (d x)) w fun u hu => (hboth u hu).1
  obtain ⟨x, hx, hodd⟩ := (hboth u hu).2
  exact hodd (hall x hx)

lemma isFrame_iff {W : Type} (R : W → W → Prop) :
    IsFrame R ↔ ∀ w v : W, R w v ↔ v = w := by
  constructor
  · intro h w v
    have hT : ∀ w, R w w := fun w => h _ (.axT (var 0)) (fun _ x => R w x) w fun _ hv => hv
    refine ⟨frame_id hT ?_ ?_ w v, fun e => e ▸ hT w⟩
    · intro P w h1 h2
      refine h _ (.axSB (var 0)) (fun _ => P) w ?_ h2
      intro v hv hd
      rw [sat_dia] at hd
      exact h1 v hv hd
    · intro P w h1
      have := h _ (.axM (var 0)) (fun _ => P) w fun v hv => (sat_dia _ _).2 (h1 v hv)
      exact (sat_dia _ _).1 this
  · intro h A hA V
    have hbox : ∀ (B : Fml) (w : W), Sat R V B.box w ↔ Sat R V B w := by
      intro B w
      simp only [Sat, h]
      exact ⟨fun h => h w rfl, fun h v e => e ▸ h⟩
    have hdia : ∀ (B : Fml) (w : W), Sat R V B.dia w ↔ Sat R V B w := by
      intro B w
      rw [sat_dia]; simp [h]
    induction hA with
    | ax1 A B => intro w a _; exact a
    | ax2 A B C => intro w a b c; exact a c (b c)
    | ax3 A => intro w a; exact not_not.1 a
    | axK A B => intro w a b v hv; exact a v hv (b v hv)
    | axT A => intro w a; exact (hbox _ _).1 a
    | axSB A => intro w _ a; exact (hbox _ _).2 a
    | axM A =>
      intro w a
      exact (hdia _ _).2 ((hbox _ _).2 ((hdia _ _).1 ((hbox _ _).1 a)))
    | mp A B _ _ h1 h2 => intro w; exact h1 w (h2 w)
    | nec A _ h1 => intro w v _; exact h1 v

/-! ### The general frame on the natural numbers -/

def Q (m n : ℕ) : Prop := m ≤ n + 1

/-- Finite or cofinite, phrased as eventually constant. -/
def Adm (P : ℕ → Prop) : Prop := (∃ N, ∀ n, N ≤ n → P n) ∨ ∃ N, ∀ n, N ≤ n → ¬ P n

lemma adm_sat {V : ℕ → ℕ → Prop} (hV : ∀ i, Adm (V i)) (A : Fml) : Adm (Sat Q V A) := by
  induction A with
  | var i => exact hV i
  | bot => exact Or.inr ⟨0, fun _ _ h => h⟩
  | imp A B hA hB =>
    rcases hB with ⟨N, hN⟩ | ⟨N, hN⟩
    · exact Or.inl ⟨N, fun n hn _ => hN n hn⟩
    · rcases hA with ⟨M, hM⟩ | ⟨M, hM⟩
      · exact Or.inr ⟨max M N, fun n hn h =>
          hN n (le_of_max_le_right hn) (h (hM n (le_of_max_le_left hn)))⟩
      · exact Or.inl ⟨M, fun n hn h => absurd h (hM n hn)⟩
  | box A hA =>
    rcases hA with ⟨N, hN⟩ | ⟨N, hN⟩
    · refine Or.inl ⟨N + 1, fun n hn v hv => hN v ?_⟩
      have : n ≤ v + 1 := hv
      omega
    · refine Or.inr ⟨0, fun n _ h => hN (max n N) (le_max_right _ _) (h _ ?_)⟩
      have := le_max_left n N
      show n ≤ max n N + 1
      omega

lemma sound {V : ℕ → ℕ → Prop} (hV : ∀ i, Adm (V i)) {A : Fml} (hA : Thm A) :
    ∀ w, Sat Q V A w := by
  induction hA with
  | ax1 A B => intro w a _; exact a
  | ax2 A B C => intro w a b c; exact a c (b c)
  | ax3 A => intro w a; exact not_not.1 a
  | axK A B => intro w a b v hv; exact a v hv (b v hv)
  | axT A => intro w a; exact a w (Nat.le_succ w)
  | axSB A =>
    intro w h ha
    have key : ∀ v u, w ≤ v + 1 → v ≤ u + 1 → Sat Q V A u → Sat Q V A v :=
      fun v u h1 h2 h3 => h v h1 ((sat_dia _ _).2 ⟨u, h2, h3⟩)
    have up : ∀ k, Sat Q V A (w + k) := by
      intro k
      induction k with
      | zero => exact ha
      | succ k ih => exact key _ _ (by omega) (by omega) ih
    intro v hv
    have hv' : w ≤ v + 1 := hv
    rcases Nat.lt_or_ge v w with h1 | h1
    · exact key v w hv' (by omega) ha
    · have := up (v - w)
      rwa [Nat.add_sub_cancel' h1] at this
  | axM A =>
    intro w h
    rcases adm_sat hV A with ⟨N, hN⟩ | ⟨N, hN⟩
    · refine (sat_dia _ _).2 ⟨max w N + 1, ?_, fun v hv => hN v ?_⟩
      · have := le_max_left w N
        show w ≤ max w N + 1 + 1
        omega
      · have h1 : max w N + 1 ≤ v + 1 := hv
        have := le_max_right w N
        omega
    · exfalso
      have h1 := h (max w N + 1) (by
        have := le_max_left w N
        show w ≤ max w N + 1 + 1
        omega)
      obtain ⟨u, hu, hA⟩ := (sat_dia _ _).1 h1
      have h2 : max w N + 1 ≤ u + 1 := hu
      have := le_max_right w N
      exact hN u (by omega) hA
  | mp A B _ _ h1 h2 => intro w; exact h1 w (h2 w)
  | nec A _ h1 => intro w v _; exact h1 v

/-- The valuation true at the world `0` only. -/
def V0 (_ n : ℕ) : Prop := n = 0

lemma V0_adm (i : ℕ) : Adm (V0 i) := Or.inr ⟨1, fun n hn h => by
  have : n = 0 := h
  omega⟩

lemma not_thm_imp (n : ℕ) : ¬ Thm ((var n).imp (var n).box) := by
  intro h
  have h1 : (1 : ℕ) = 0 := sound V0_adm h 0 rfl 1 (Nat.zero_le _)
  exact one_ne_zero h1

lemma not_thm_iff (n : ℕ) : ¬ Thm ((var n).iff (var n).box) := by
  intro h
  have h1 : (1 : ℕ) = 0 := ((sat_iff _ _ _).1 (sound V0_adm h 0)).1 rfl 1 (Nat.zero_le _)
  exact one_ne_zero h1

end SBMc2

theorem OMA.solution : type_of% @OMA.S_mo_168244_c2.main := by
  refine ⟨fun W R => SBMc2.isFrame_iff R,
    fun n => ⟨SBMc2.not_thm_imp n, SBMc2.not_thm_iff n⟩,
    (OMA.S_mo_168244_c2.Fml.var 0).iff (OMA.S_mo_168244_c2.Fml.var 0).box, ?_, SBMc2.not_thm_iff 0⟩
  intro W R h V w
  rw [SBMc2.sat_iff]
  have h' := (SBMc2.isFrame_iff R).1 h
  constructor
  · intro a v hv
    rw [(h' w v).1 hv]; exact a
  · intro a
    exact a w ((h' w w).2 rfl)

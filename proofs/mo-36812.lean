import OMAStatements.S_mo_36812

namespace W31K

open OMA.S_mo_36812

def Runs (p : Prog) (x y s : ℕ) : Prop := ∃ f, evalSteps f p x = some (y, s)

theorem ev_loop (n : ℕ) (b : Prog) (x : ℕ) : evalSteps (n + 1) (Prog.loop b) x =
    match evalSteps n b x with
    | none => none
    | some (v, sb) =>
        if (Nat.unpair v).1 = 0 then
          some ((Nat.unpair v).2, sb + 1)
        else
          match evalSteps n (Prog.loop b) (Nat.unpair v).2 with
          | none => none
          | some (v', sl) => some (v', sb + sl + 1) := by
  simp only [evalSteps]
  rfl

theorem ev_succ : ∀ (f : ℕ) (p : Prog) (x : ℕ) (r : ℕ × ℕ),
    evalSteps f p x = some r → evalSteps (f + 1) p x = some r := by
  intro f
  induction f with
  | zero => intro p x r h; simp [evalSteps] at h
  | succ n ih =>
    intro p x r h
    cases p with
    | zero => simpa [evalSteps] using h
    | succ => simpa [evalSteps] using h
    | id => simpa [evalSteps] using h
    | fst => simpa [evalSteps] using h
    | snd => simpa [evalSteps] using h
    | eq => simpa [evalSteps] using h
    | const k => simpa [evalSteps] using h
    | pair p q =>
      simp only [evalSteps] at h ⊢
      cases h1 : evalSteps n p x with
      | none => rw [h1] at h; simp at h
      | some a =>
        rw [h1] at h
        rw [ih p x a h1]
        obtain ⟨vp, sp⟩ := a
        simp only at h ⊢
        cases h2 : evalSteps n q x with
        | none => rw [h2] at h; simp at h
        | some b =>
          rw [h2] at h
          rw [ih q x b h2]
          exact h
    | comp f g =>
      simp only [evalSteps] at h ⊢
      cases h1 : evalSteps n g x with
      | none => rw [h1] at h; simp at h
      | some a =>
        rw [h1] at h
        rw [ih g x a h1]
        obtain ⟨vg, sg⟩ := a
        simp only at h ⊢
        cases h2 : evalSteps n f vg with
        | none => rw [h2] at h; simp at h
        | some b =>
          rw [h2] at h
          rw [ih f vg b h2]
          exact h
    | ite c t e =>
      simp only [evalSteps] at h ⊢
      cases h1 : evalSteps n c x with
      | none => rw [h1] at h; simp at h
      | some a =>
        rw [h1] at h
        rw [ih c x a h1]
        obtain ⟨vc, sc⟩ := a
        simp only at h ⊢
        by_cases hv : vc = 0
        · rw [if_pos hv] at h ⊢
          cases h2 : evalSteps n t x with
          | none => rw [h2] at h; simp at h
          | some b =>
            rw [h2] at h
            rw [ih t x b h2]
            exact h
        · rw [if_neg hv] at h ⊢
          cases h2 : evalSteps n e x with
          | none => rw [h2] at h; simp at h
          | some b =>
            rw [h2] at h
            rw [ih e x b h2]
            exact h
    | loop b =>
      rw [ev_loop] at h ⊢
      cases h1 : evalSteps n b x with
      | none => rw [h1] at h; simp at h
      | some a =>
        rw [h1] at h
        rw [ih b x a h1]
        obtain ⟨v, sb⟩ := a
        simp only at h ⊢
        by_cases hv : (Nat.unpair v).1 = 0
        · rw [if_pos hv] at h ⊢
          exact h
        · rw [if_neg hv] at h ⊢
          cases h2 : evalSteps n (Prog.loop b) (Nat.unpair v).2 with
          | none => rw [h2] at h; simp at h
          | some c =>
            rw [h2] at h
            rw [ih _ _ c h2]
            exact h

theorem ev_mono {f f' : ℕ} {p : Prog} {x : ℕ} {r : ℕ × ℕ}
    (h : evalSteps f p x = some r) (hf : f ≤ f') : evalSteps f' p x = some r := by
  induction hf with
  | refl => exact h
  | step _ ih => exact ev_succ _ _ _ _ ih

theorem runs_det {p : Prog} {x a sa b sb : ℕ} (h1 : Runs p x a sa) (h2 : Runs p x b sb) :
    a = b ∧ sa = sb := by
  obtain ⟨f1, h1⟩ := h1
  obtain ⟨f2, h2⟩ := h2
  have e1 := ev_mono h1 (Nat.le_max_left f1 f2)
  have e2 := ev_mono h2 (Nat.le_max_right f1 f2)
  rw [e1] at e2
  simpa using e2

theorem runs_cast {p : Prog} {x a b s t : ℕ} (h : Runs p x a s) (ha : a = b) (hs : s = t) :
    Runs p x b t := by
  subst ha
  subst hs
  exact h

theorem runs_const (n x : ℕ) : Runs (Prog.const n) x n 1 := ⟨1, by simp [evalSteps]⟩

theorem runs_id (x : ℕ) : Runs Prog.id x x 1 := ⟨1, by simp [evalSteps]⟩

theorem runs_succ (x : ℕ) : Runs Prog.succ x (x + 1) 1 := ⟨1, by simp [evalSteps]⟩

theorem runs_fst (a b : ℕ) : Runs Prog.fst (Nat.pair a b) a 1 :=
  ⟨1, by simp [evalSteps, Nat.unpair_pair]⟩

theorem runs_snd (a b : ℕ) : Runs Prog.snd (Nat.pair a b) b 1 :=
  ⟨1, by simp [evalSteps, Nat.unpair_pair]⟩

theorem runs_eq (a b : ℕ) : Runs Prog.eq (Nat.pair a b) (if a = b then 0 else 1) 1 :=
  ⟨1, by simp [evalSteps, Nat.unpair_pair]⟩

theorem runs_comp {f g : Prog} {x a sa b sb : ℕ} (h1 : Runs g x a sa) (h2 : Runs f a b sb) :
    Runs (Prog.comp f g) x b (sa + sb + 1) := by
  obtain ⟨f1, h1⟩ := h1
  obtain ⟨f2, h2⟩ := h2
  refine ⟨max f1 f2 + 1, ?_⟩
  simp [evalSteps, ev_mono h1 (Nat.le_max_left f1 f2), ev_mono h2 (Nat.le_max_right f1 f2)]

theorem runs_pair {p q : Prog} {x a sa b sb : ℕ} (h1 : Runs p x a sa) (h2 : Runs q x b sb) :
    Runs (Prog.pair p q) x (Nat.pair a b) (sa + sb + 1) := by
  obtain ⟨f1, h1⟩ := h1
  obtain ⟨f2, h2⟩ := h2
  refine ⟨max f1 f2 + 1, ?_⟩
  simp [evalSteps, ev_mono h1 (Nat.le_max_left f1 f2), ev_mono h2 (Nat.le_max_right f1 f2)]

theorem runs_ite0 {c t e : Prog} {x sc a sa : ℕ} (h1 : Runs c x 0 sc) (h2 : Runs t x a sa) :
    Runs (Prog.ite c t e) x a (sc + sa + 1) := by
  obtain ⟨f1, h1⟩ := h1
  obtain ⟨f2, h2⟩ := h2
  refine ⟨max f1 f2 + 1, ?_⟩
  simp [evalSteps, ev_mono h1 (Nat.le_max_left f1 f2), ev_mono h2 (Nat.le_max_right f1 f2)]

theorem runs_ite1 {c t e : Prog} {x v sc a sa : ℕ} (h1 : Runs c x v sc) (hv : v ≠ 0)
    (h2 : Runs e x a sa) : Runs (Prog.ite c t e) x a (sc + sa + 1) := by
  obtain ⟨f1, h1⟩ := h1
  obtain ⟨f2, h2⟩ := h2
  refine ⟨max f1 f2 + 1, ?_⟩
  simp [evalSteps, ev_mono h1 (Nat.le_max_left f1 f2), ev_mono h2 (Nat.le_max_right f1 f2), hv]

theorem runs_comp_inv {f g : Prog} {x b s : ℕ} (h : Runs (Prog.comp f g) x b s) :
    ∃ a sa sb, Runs g x a sa ∧ Runs f a b sb ∧ s = sa + sb + 1 := by
  obtain ⟨fu, h⟩ := h
  cases fu with
  | zero => simp [evalSteps] at h
  | succ n =>
    simp only [evalSteps] at h
    cases h1 : evalSteps n g x with
    | none => rw [h1] at h; simp at h
    | some a =>
      rw [h1] at h
      obtain ⟨va, sa⟩ := a
      simp only at h
      cases h2 : evalSteps n f va with
      | none => rw [h2] at h; simp at h
      | some c =>
        rw [h2] at h
        obtain ⟨vb, sb⟩ := c
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨va, sa, sb, ⟨n, h1⟩, ⟨n, h2⟩, rfl⟩

theorem dec_enc (p : Prog) : decodeProg (encodeProg p) = p := by
  induction p with
  | zero => rw [encodeProg, decodeProg] <;> first | omega | simp
  | succ => rw [encodeProg, decodeProg] <;> first | omega | simp
  | id => rw [encodeProg, decodeProg] <;> first | omega | simp
  | fst => rw [encodeProg, decodeProg] <;> first | omega | simp
  | snd => rw [encodeProg, decodeProg] <;> first | omega | simp
  | eq => rw [encodeProg, decodeProg] <;> first | omega | simp
  | const k => rw [encodeProg, decodeProg] <;> first | omega | simp [Nat.unpair_pair]
  | pair p q ihp ihq => rw [encodeProg, decodeProg] <;> first | omega | simp [Nat.unpair_pair, ihp, ihq]
  | comp f g ihf ihg => rw [encodeProg, decodeProg] <;> first | omega | simp [Nat.unpair_pair, ihf, ihg]
  | ite c t e ihc iht ihe => rw [encodeProg, decodeProg] <;> first | omega | simp [Nat.unpair_pair, ihc, iht, ihe]
  | loop b ihb => rw [encodeProg, decodeProg] <;> first | omega | simp [Nat.unpair_pair, ihb]

def addK : ℕ → Prog → Prog
  | 0, p => p
  | n + 1, p => Prog.comp Prog.succ (addK n p)

def Out (p : Prog) (x y : ℕ) : Prop := ∃ s, Runs p x y s

theorem out_addK (n : ℕ) {p : Prog} {x v : ℕ} (h : Out p x v) : Out (addK n p) x (v + n) := by
  induction n with
  | zero => simpa [addK] using h
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨_, runs_cast (runs_comp hs (runs_succ _)) (by omega) rfl⟩

theorem out_pair {p q : Prog} {x a b : ℕ} (h1 : Out p x a) (h2 : Out q x b) :
    Out (Prog.pair p q) x (Nat.pair a b) := by
  obtain ⟨s1, h1⟩ := h1
  obtain ⟨s2, h2⟩ := h2
  exact ⟨_, runs_pair h1 h2⟩

theorem out_const (n x : ℕ) : Out (Prog.const n) x n := ⟨_, runs_const n x⟩

theorem out_id (x : ℕ) : Out Prog.id x x := ⟨_, runs_id x⟩

def Dp (G : ℕ) : Prog :=
  addK 6 (Prog.pair (Prog.const 8) (Prog.pair (Prog.const G)
    (addK 6 (Prog.pair (Prog.const 7) (Prog.pair
      (addK 6 (Prog.pair (Prog.const 8)
        (Prog.pair Prog.id (addK 6 (Prog.pair (Prog.const 6) Prog.id)))))
      (Prog.const 2))))))

theorem out_D (G z : ℕ) : Out (Dp G) z
    (Nat.pair 8 (Nat.pair G (Nat.pair 7 (Nat.pair
      (Nat.pair 8 (Nat.pair z (Nat.pair 6 z + 6)) + 6) 2) + 6)) + 6) :=
  out_addK 6 (out_pair (out_const 8 z) (out_pair (out_const G z) (out_addK 6
    (out_pair (out_const 7 z) (out_pair (out_addK 6 (out_pair (out_const 8 z)
      (out_pair (out_id z) (out_addK 6 (out_pair (out_const 6 z) (out_id z))))))
      (out_const 2 z))))))

def Qp (G : ℕ) : Prog := Prog.comp (Dp G) (Prog.const (encodeProg (Dp G)))

def Pp (g : Prog) : Prog := Prog.comp g (Prog.pair (Qp (encodeProg g)) Prog.id)

theorem enc_P (g : Prog) : encodeProg (Pp g) =
    Nat.pair 8 (Nat.pair (encodeProg g) (Nat.pair 7 (Nat.pair
      (Nat.pair 8 (Nat.pair (encodeProg (Dp (encodeProg g)))
        (Nat.pair 6 (encodeProg (Dp (encodeProg g))) + 6)) + 6) 2) + 6)) + 6 := by
  simp only [Pp, Qp, encodeProg]

theorem kleene (g : Prog) : ∃ e K : ℕ,
    (∀ x y s : ℕ,
      Computes (encodeProg g) (Nat.pair e x) y s → Computes e x y (s + K)) ∧
    (∀ x y s : ℕ,
      Computes e x y s →
      ∃ s' : ℕ, Computes (encodeProg g) (Nat.pair e x) y s' ∧ s = s' + K) := by
  obtain ⟨sD, hD⟩ := out_D (encodeProg g) (encodeProg (Dp (encodeProg g)))
  have hQ : ∀ x, Runs (Qp (encodeProg g)) x (encodeProg (Pp g)) (1 + sD + 1) := by
    intro x
    rw [enc_P]
    exact runs_comp (runs_const _ x) hD
  have hPQ : ∀ x, Runs (Prog.pair (Qp (encodeProg g)) Prog.id) x
      (Nat.pair (encodeProg (Pp g)) x) (1 + sD + 1 + 1 + 1) :=
    fun x => runs_cast (runs_pair (hQ x) (runs_id x)) rfl (by omega)
  refine ⟨encodeProg (Pp g), 1 + sD + 1 + 1 + 1 + 1, ?_, ?_⟩
  · intro x y s h
    change Runs (decodeProg (encodeProg g)) _ y s at h
    rw [dec_enc] at h
    change Runs (decodeProg (encodeProg (Pp g))) x y _
    rw [dec_enc]
    exact runs_cast (runs_comp (hPQ x) h) rfl (by omega)
  · intro x y s h
    change Runs (decodeProg (encodeProg (Pp g))) x y s at h
    rw [dec_enc] at h
    obtain ⟨a, sa, sb, h1, h2, hs⟩ := runs_comp_inv h
    obtain ⟨ha, hsa⟩ := runs_det h1 (hPQ x)
    subst ha
    subst hsa
    refine ⟨sb, ?_, by omega⟩
    change Runs (decodeProg (encodeProg g)) _ y sb
    rw [dec_enc]
    exact h2

def Gp (m c : ℕ) : Prog :=
  Prog.ite (Prog.comp Prog.eq (Prog.pair (Prog.comp (decodeProg c) Prog.fst)
      (Prog.comp Prog.fst Prog.snd)))
    (Prog.const 1) (Prog.comp (decodeProg m) Prog.snd)

theorem negc (m : ℕ) (hm : DecidesCoBHP m) : ¬ ∃ c : ℕ, IsHardInputConstructor c := by
  rintro ⟨c, hc1, hc2⟩
  obtain ⟨e, K, hfw, -⟩ := kleene (Gp m c)
  obtain ⟨n', x', sc, hcomp, hnh⟩ := hc1 e
  have hcomp' : Runs (decodeProg c) e (Nat.pair n' x') sc := hcomp
  have hA : ∀ w, Runs (Prog.comp (decodeProg c) Prog.fst) (Nat.pair e w) (Nat.pair n' x')
      (sc + 2) := fun w => runs_cast (runs_comp (runs_fst e w) hcomp') rfl (by omega)
  have hB : ∀ n x t, Runs (Prog.comp Prog.fst Prog.snd) (Nat.pair e (Nat.pair (Nat.pair n x) t))
      (Nat.pair n x) 3 :=
    fun n x t => runs_cast (runs_comp (runs_snd e _) (runs_fst _ t)) rfl (by omega)
  have hT : ∀ n x t, Runs (Prog.comp Prog.eq (Prog.pair (Prog.comp (decodeProg c) Prog.fst)
      (Prog.comp Prog.fst Prog.snd))) (Nat.pair e (Nat.pair (Nat.pair n x) t))
      (if Nat.pair n' x' = Nat.pair n x then 0 else 1) (sc + 8) :=
    fun n x t => runs_cast (runs_comp (runs_pair (hA _) (hB n x t)) (runs_eq _ _)) rfl
      (by omega)
  have hEq : ∀ t, Computes e (Nat.pair (Nat.pair n' x') t) 1 (sc + 10 + K) := by
    intro t
    apply hfw
    change Runs (decodeProg (encodeProg (Gp m c))) _ 1 _
    rw [dec_enc]
    have := hT n' x' t
    rw [if_pos rfl] at this
    exact runs_cast (runs_ite0 this (runs_const 1 _)) rfl (by omega)
  have hdec : DecidesCoBHP e := by
    intro n x t
    by_cases hnx : Nat.pair n' x' = Nat.pair n x
    · obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp hnx
      exact ⟨1, _, hEq t, ⟨fun _ => hnh t, fun _ => rfl⟩, Or.inr rfl⟩
    · obtain ⟨y, s, hy, hiff, h01⟩ := hm n x t
      have hT' := hT n x t
      rw [if_neg hnx] at hT'
      have hg : Computes (encodeProg (Gp m c)) (Nat.pair e (Nat.pair (Nat.pair n x) t)) y
          (sc + s + 11) := by
        change Runs (decodeProg (encodeProg (Gp m c))) _ y _
        rw [dec_enc]
        exact runs_cast (runs_ite1 hT' Nat.one_ne_zero
          (runs_comp (runs_snd e _) (show Runs (decodeProg m) _ y s from hy))) rfl (by omega)
      exact ⟨y, _, hfw _ _ _ hg, hiff, h01⟩
  have hpoly : PolyTimeOnInstance e n' x' := by
    refine ⟨sc + 10 + K, 0, fun t => ⟨1, _, hEq t, ?_⟩⟩
    simp only [Nat.pow_zero, Nat.mul_one]
    omega
  exact hc2 e n' x' sc hdec hcomp hpoly

theorem reach_nil (N : NTM) : ∀ t, reachNTM N t [] = [] := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => simp [reachNTM, ih]

theorem nonhalt : NonHalting (decodeNTM (Nat.pair 0 (Nat.pair 1 0))) (decodeBits 0) := by
  intro t h
  obtain ⟨c, hc, hs⟩ := h
  cases t with
  | zero =>
    simp only [reachNTM, List.mem_singleton] at hc
    subst hc
    simp [initConfig, decodeNTM, Nat.unpair_pair] at hs
  | succ t =>
    simp [reachNTM, stepConfig, initConfig, decodeNTM, Nat.unpair_pair, decodeNth,
      decodeTransList, reach_nil] at hc

theorem halt0 : HaltsWithin (decodeNTM 0) (decodeBits 0) 0 :=
  ⟨initConfig (decodeNTM 0) (decodeBits 0), by simp [reachNTM], by simp [initConfig, decodeNTM]⟩

end W31K

theorem OMA.solution : type_of% @OMA.S_mo_36812.main := by
  refine ⟨fun g => W31K.kleene g, ⟨_, _, W31K.nonhalt⟩, ⟨0, 0, 0, W31K.halt0⟩,
    fun m hm => W31K.negc m hm, fun m hm => ?_⟩
  rintro ⟨c, hc, -⟩
  exact W31K.negc m hm ⟨c, hc⟩

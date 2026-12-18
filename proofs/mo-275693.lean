import OMAStatements.S_mo_275693
import Mathlib.Tactic

namespace OMA.S_mo_275693.Proof

private lemma part1 (X : PointedSet) (p q : ℕ) (hp : 1 ≤ p)
    (htriv : ∀ x : X.carrier, x = X.pt) (z : DpSimplex X p q) :
    z = dpPt X p q := by
  induction z using Quot.ind with
  | _ ws =>
    rcases ws with ⟨w, s⟩
    cases s with
    | none => exact Quot.sound (DpRel.base w (fun _ => Perm.id p))
    | some t => exact absurd (htriv (t.1 ⟨0, by omega⟩)) (t.2 ⟨0, by omega⟩)

private lemma part2 (X : PointedSet) (p q : ℕ) (_hp : 1 ≤ p) :
    ∃ (f : FiltQuot X p q → DpSimplex X p q) (g : DpSimplex X p q → FiltQuot X p q),
      (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) := by
  let f0 : GammaFilt X p q → DpSimplex X p q := fun ⟨k, d⟩ =>
    if h : k.val = p then h ▸ d else dpPt X p q
  have hf_resp : ∀ a b, FiltQuotRel X p q a b → f0 a = f0 b := by
    intro a b hr
    cases hr with
    | collapse_lower _ ha hb =>
      rcases a with ⟨ka, da⟩
      rcases b with ⟨kb, db⟩
      have ha' : ka.val ≠ p := Nat.ne_of_lt ha
      have hb' : kb.val ≠ p := Nat.ne_of_lt hb
      simp [f0, ha', hb']
    | collapse_to_top_pt ha =>
      rcases a with ⟨ka, da⟩
      have ha' : ka.val ≠ p := Nat.ne_of_lt ha
      simp [f0, ha']
  let f : FiltQuot X p q → DpSimplex X p q := Quot.lift f0 hf_resp
  let g : DpSimplex X p q → FiltQuot X p q := fun d =>
    Quot.mk (FiltQuotRel X p q) ⟨⟨p, Nat.lt_succ_self p⟩, d⟩
  refine ⟨f, g, ?_, fun _ => by simp [f, g, f0]⟩
  intro x
  induction x using Quot.ind with
  | _ kd =>
    rcases kd with ⟨k, d⟩
    by_cases hk : k.val = p
    · have hkeq : k = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext hk
      subst hkeq
      simp [f, g, f0]
      rfl
    · have hlt : k.val < p := by have := k.isLt; omega
      simp only [f, g, f0, dif_neg hk]
      exact (Quot.sound (FiltQuotRel.collapse_to_top_pt ⟨k, d⟩ hlt)).symm

private lemma finSum_ge : ∀ {p : ℕ} (f : Fin p → ℕ) (n : ℕ), (∀ i, n ≤ f i) → n * p ≤ finSum f
  | 0, _, _, _ => by simp [finSum]
  | p + 1, f, n, hf => by
    simp only [finSum]
    have h0 : n ≤ f ⟨0, Nat.zero_lt_succ p⟩ := hf ⟨0, Nat.zero_lt_succ p⟩
    have htail : n * p ≤ finSum (fun i : Fin p => f i.succ) :=
      finSum_ge (fun i => f i.succ) n (fun i => hf i.succ)
    have hmul : n * (p + 1) = n + n * p := by ring
    omega

private lemma finSum_const (n : ℕ) : ∀ p : ℕ, finSum (fun _ : Fin p => n) = n * p
  | 0 => by simp [finSum]
  | p + 1 => by
    simp only [finSum, finSum_const n p]
    ring

private lemma part3 (C : PointedCW) (n p : ℕ) (hC : IsReducedAbove C n) :
    IsReducedAbove (cwSmashPow C p) (n * p) ∧
    IsReducedAbove (cwExtendedPower C p) (n * p) := by
  refine ⟨fun e => finSum_ge (fun i => C.dim (e i)) n (fun i => hC (e i)), fun ⟨s, e⟩ => ?_⟩
  have h := finSum_ge (fun i => C.dim (e i)) n (fun i => hC (e i))
  simp only [cwExtendedPower]
  omega

private lemma smash_vanish {n : ℕ} (H : BarrattEcclesHomology n) :
    ∀ p : ℕ, 1 ≤ p → ∀ i : ℕ, i < n * p → H.H_smash p i := by
  intro p hp
  induction p with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro i hi
      exact H.base_vanish i (by simpa using hi)
    | succ k =>
      intro i hi
      refine H.kunneth_step (k + 1) i (by omega) ?_ ?_
      · intro a b hab
        by_cases ha : a < n * (k + 1)
        · exact Or.inl (ih (by omega) a ha)
        · exact Or.inr (H.base_vanish b (by
            have : n * (k + 1 + 1) = n * (k + 1) + n := by ring
            omega))
      · intro a b hab
        by_cases ha : a < n * (k + 1)
        · exact Or.inl (ih (by omega) a ha)
        · exact Or.inr (H.base_vanish b (by
            have : n * (k + 1 + 1) = n * (k + 1) + n := by ring
            omega))

private lemma part4 (n : ℕ) (H : BarrattEcclesHomology n) (p i : ℕ)
    (hp : 1 ≤ p) (hi : i < n * p) : H.H_smash p i ∧ H.H_Dp p i :=
  ⟨smash_vanish H p hp i hi,
   H.serre_converge p i fun s t hst => H.e2_from_coeff p s t (smash_vanish H p hp t (by omega))⟩

private lemma part5 (n : ℕ) (H : BarrattEcclesHomology n) (F : BarrattEcclesFiltration n H.H_Dp)
    (hn : 1 ≤ n) :
    (∀ p i, 1 ≤ p → i < 2 * n → F.H_rel p i) ∧
    (∀ i, i < 2 * n → F.H_inf i) := by
  have hrel : ∀ p i, 1 ≤ p → i < 2 * n → F.H_rel p i := by
    intro p i hp hi
    induction p with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => exact F.rel_base i
      | succ k =>
        have hDp : H.H_Dp (k + 1 + 1) i := (part4 n H (k + 1 + 1) i (by omega) (by nlinarith)).2
        exact F.les_step (k + 1) i (by omega) (ih (by omega)) hDp
  exact ⟨hrel, fun i hi => F.colimit_step i fun p hp => hrel p i hp hi⟩

private lemma part6 (n p : ℕ) :
    IsReducedAbove (sphereCW n) n ∧
    ∃ c : (cwSmashPow (sphereCW n) p).Cell,
      (cwSmashPow (sphereCW n) p).dim c = n * p :=
  ⟨fun _ => le_rfl, fun _ => (), finSum_const n p⟩

end OMA.S_mo_275693.Proof

theorem OMA.solution : type_of% @OMA.S_mo_275693.main :=
  ⟨OMA.S_mo_275693.Proof.part1,
   OMA.S_mo_275693.Proof.part2,
   OMA.S_mo_275693.Proof.part3,
   OMA.S_mo_275693.Proof.part4,
   OMA.S_mo_275693.Proof.part5,
   OMA.S_mo_275693.Proof.part6⟩

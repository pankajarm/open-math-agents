import OMAStatements.S_mo_312399
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_312399

open Finset

theorem cnt {m m' : ℕ} (e0 : Fin m) (eE : {e : Fin m // e ≠ e0} ≃ Fin m')
    (P : Fin m' → Prop) [DecidablePred P] (Q : Fin m → Prop) [DecidablePred Q]
    (h : ∀ e, P (eE e) ↔ Q e.1) :
    (univ.filter P).card + (if Q e0 then 1 else 0) = (univ.filter Q).card := by
  rw [card_filter, card_filter]
  rw [← Equiv.sum_comp eE]
  simp only [h]
  rw [← Finset.sum_subtype (univ.erase e0) (fun x => by simp) (fun e => if Q e then 1 else 0)]
  rw [add_comm]
  exact Finset.add_sum_erase _ (fun e => if Q e then 1 else 0) (mem_univ e0)

theorem deg_sum (G : DualGraph) : ∑ v, G.deg v = 2 * G.m := by
  unfold DualGraph.deg
  rw [sum_add_distrib]
  have h1 : ∑ v, (univ.filter (fun e : Fin G.m => G.s e = v)).card = G.m := by
    rw [← card_eq_sum_card_fiberwise (fun x _ => mem_univ (G.s x))]
    simp
  have h2 : ∑ v, (univ.filter (fun e : Fin G.m => G.t e = v)).card = G.m := by
    rw [← card_eq_sum_card_fiberwise (fun x _ => mem_univ (G.t x))]
    simp
  rw [h1, h2]
  ring

theorem deg_le (G : DualGraph) (v : Fin G.n) : G.deg v ≤ 2 * G.m := by
  unfold DualGraph.deg
  have a := card_le_univ (univ.filter (fun e : Fin G.m => G.s e = v))
  have b := card_le_univ (univ.filter (fun e : Fin G.m => G.t e = v))
  simp only [Fintype.card_fin] at a b
  omega

theorem part1 (g : ℕ) (G : DualGraph) (hG : G.IsStable g) :
    G.n ≤ 2 * g - 2 ∧ G.m ≤ 3 * g - 3 := by
  obtain ⟨hn, -, hgen, hst⟩ := hG
  have hs := deg_sum G
  have A : ∑ v : Fin G.n, 3 ≤ ∑ v, (2 * G.w v + G.deg v) :=
    sum_le_sum fun v _ => hst v
  have B : ∑ v : Fin G.n, (G.deg v + 6) ≤ ∑ v, 3 * (2 * G.w v + G.deg v) :=
    sum_le_sum fun v _ => by have := hst v; omega
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib,
    ← mul_sum] at A B
  rw [hs] at A B
  constructor <;> omega

/-- w ≥ 1 preserved along a single contraction -/
theorem pos_step (G G' : DualGraph) (h : G.ContractsTo G') (hw : ∀ v : Fin G.n, 1 ≤ G.w v) :
    ∀ v : Fin G'.n, 1 ≤ G'.w v := by
  obtain ⟨e0, h⟩ := h
  rcases h with ⟨-, eV, eE, -, hwV⟩ | ⟨hne, q, eE, hq, hqst, -, -, hws, hwo⟩
  · intro v'
    obtain ⟨v, rfl⟩ := eV.surjective v'
    rw [hwV]
    have := hw v
    split_ifs <;> omega
  · intro v'
    obtain ⟨x, rfl⟩ := hq v'
    by_cases h1 : x = G.s e0
    · subst h1; rw [hws]; have := hw (G.s e0); omega
    by_cases h2 : x = G.t e0
    · subst h2; rw [← hqst, hws]; have := hw (G.s e0); omega
    rw [hwo x h1 h2]; exact hw x

theorem part3 (G G' : DualGraph) (h : Relation.ReflTransGen DualGraph.ContractsTo G G')
    (hw : ∀ v : Fin G.n, 1 ≤ G.w v) : ∀ v : Fin G'.n, 1 ≤ G'.w v := by
  induction h with
  | refl => exact hw
  | tail _ hbc ih => exact pos_step _ _ hbc ih

theorem part4 (g : ℕ) (G : DualGraph) (hG : G.IsStable g) (h : ∃ v : Fin G.n, G.w v = 0) :
    2 ≤ G.m := by
  obtain ⟨v, hv⟩ := h
  have := hG.2.2.2 v
  have := deg_le G v
  rw [hv] at *
  omega

def wit5 (g : ℕ) : DualGraph := ⟨2, 2, ![0, 0], ![0, 1], ![0, g - 1]⟩

theorem wit5_deg0 (g : ℕ) : (wit5 g).deg (0 : Fin 2) = 3 := by rfl
theorem wit5_deg1 (g : ℕ) : (wit5 g).deg (1 : Fin 2) = 1 := by rfl

theorem part5 (g : ℕ) (hg : 2 ≤ g) :
    ∃ G : DualGraph, G.IsStable g ∧ G.m = 2 ∧ ∃ v : Fin G.n, G.w v = 0 := by
  refine ⟨wit5 g, ⟨Nat.two_pos, ?_, ?_, ?_⟩, rfl, ⟨(0 : Fin 2), rfl⟩⟩
  · change ∀ u v : Fin 2, Relation.ReflTransGen
        (fun x y : Fin 2 => ∃ e : Fin 2,
          ((![0, 0] : Fin 2 → Fin 2) e = x ∧ (![0, 1] : Fin 2 → Fin 2) e = y) ∨
          ((![0, 0] : Fin 2 → Fin 2) e = y ∧ (![0, 1] : Fin 2 → Fin 2) e = x)) u v
    intro u v
    fin_cases u <;> fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨1, Or.inl ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.single ⟨1, Or.inr ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.refl
  · change 2 + 1 + ∑ v : Fin 2, (![0, g - 1] : Fin 2 → ℕ) v = g + 2
    rw [Fin.sum_univ_two]
    simp
    omega
  · change ∀ v : Fin 2, 2 < 2 * (![0, g - 1] : Fin 2 → ℕ) v + (wit5 g).deg v
    intro v
    fin_cases v
    · have := wit5_deg0 g
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] at this ⊢
      omega
    · have := wit5_deg1 g
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this ⊢
      omega

theorem part6 (g : ℕ) (hg : 2 ≤ g) :
    ∃ G : DualGraph, G.IsStable g ∧ G.m = 0 ∧ ∀ v : Fin G.n, 1 ≤ G.w v := by
  refine ⟨⟨1, 0, Fin.elim0, Fin.elim0, fun _ => g⟩, ⟨Nat.one_pos, ?_, ?_, ?_⟩, rfl, fun v => by
    show 1 ≤ g; omega⟩
  · intro u v
    rw [Subsingleton.elim u v]
  · simp
    omega
  · intro v
    simp [DualGraph.deg]
    omega

theorem card_or {m : ℕ} (A B : Fin m → Prop) [DecidablePred A] [DecidablePred B]
    (h : ∀ e, ¬ (A e ∧ B e)) :
    (univ.filter (fun e => A e ∨ B e)).card = (univ.filter A).card + (univ.filter B).card := by
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  have := h e
  by_cases ha : A e <;> by_cases hb : B e <;> simp_all

theorem m_eq (G G' : DualGraph) (e0 : Fin G.m) (eE : {e : Fin G.m // e ≠ e0} ≃ Fin G'.m) :
    G'.m + 1 = G.m := by
  have := cnt e0 eE (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)
  simpa using this

theorem stable_loop (g : ℕ) (G G' : DualGraph) (hG : G.IsStable g) (e0 : Fin G.m)
    (hl : G.s e0 = G.t e0) (eV : Fin G.n ≃ Fin G'.n) (eE : {e : Fin G.m // e ≠ e0} ≃ Fin G'.m)
    (hst : ∀ e : {e : Fin G.m // e ≠ e0},
        G'.s (eE e) = eV (G.s e.1) ∧ G'.t (eE e) = eV (G.t e.1))
    (hw : ∀ v : Fin G.n, G'.w (eV v) = if v = G.s e0 then G.w v + 1 else G.w v) :
    G'.IsStable g := by
  obtain ⟨hn, hconn, hgen, hstab⟩ := hG
  have hm := m_eq G G' e0 eE
  have hdeg : ∀ v, G'.deg (eV v) + (if v = G.s e0 then 2 else 0) = G.deg v := by
    intro v
    have c1 := cnt e0 eE (fun e' => G'.s e' = eV v) (fun e => G.s e = v)
      (fun e => by rw [(hst e).1]; exact eV.injective.eq_iff)
    have c2 := cnt e0 eE (fun e' => G'.t e' = eV v) (fun e => G.t e = v)
      (fun e => by rw [(hst e).2]; exact eV.injective.eq_iff)
    unfold DualGraph.deg
    by_cases h : v = G.s e0
    · rw [if_pos h]
      rw [if_pos h.symm] at c1
      rw [if_pos (by rw [← hl]; exact h.symm)] at c2
      omega
    · rw [if_neg h]
      rw [if_neg (fun h' => h h'.symm)] at c1
      rw [if_neg (fun h' => h (by rw [hl]; exact h'.symm))] at c2
      omega
  refine ⟨Fin.pos (eV ⟨0, hn⟩), ?_, ?_, ?_⟩
  · intro u' v'
    obtain ⟨u, rfl⟩ := eV.surjective u'
    obtain ⟨v, rfl⟩ := eV.surjective v'
    refine Relation.ReflTransGen.lift' eV (fun a b hab => ?_) u v (hconn u v)
    obtain ⟨e, he⟩ := hab
    by_cases h : e = e0
    · subst h
      have : a = b := by rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2, hl]
      rw [this]
    · refine Relation.ReflTransGen.single ⟨eE ⟨e, h⟩, ?_⟩
      rw [(hst ⟨e, h⟩).1, (hst ⟨e, h⟩).2]
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
      · exact Or.inr ⟨by rw [h1], by rw [h2]⟩
  · have hn' : G'.n = G.n := by simpa using (Fintype.card_congr eV).symm
    have hs : ∑ v', G'.w v' = ∑ v, G.w v + 1 := by
      rw [← Equiv.sum_comp eV]
      simp only [hw]
      have : ∀ v, (if v = G.s e0 then G.w v + 1 else G.w v) =
          G.w v + (if v = G.s e0 then 1 else 0) := by intro v; split_ifs <;> simp
      simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    omega
  · intro v'
    obtain ⟨v, rfl⟩ := eV.surjective v'
    have h1 := hdeg v
    have h2 := hstab v
    rw [hw]
    split_ifs at h1 ⊢ <;> omega

theorem stable_nonloop (g : ℕ) (G G' : DualGraph) (hG : G.IsStable g) (e0 : Fin G.m)
    (hne : G.s e0 ≠ G.t e0) (q : Fin G.n → Fin G'.n) (eE : {e : Fin G.m // e ≠ e0} ≃ Fin G'.m)
    (hq : Function.Surjective q) (hqst : q (G.s e0) = q (G.t e0))
    (hqi : ∀ x y : Fin G.n, q x = q y →
        x = y ∨ (x = G.s e0 ∧ y = G.t e0) ∨ (x = G.t e0 ∧ y = G.s e0))
    (hst : ∀ e : {e : Fin G.m // e ≠ e0},
        G'.s (eE e) = q (G.s e.1) ∧ G'.t (eE e) = q (G.t e.1))
    (hws : G'.w (q (G.s e0)) = G.w (G.s e0) + G.w (G.t e0))
    (hwo : ∀ v : Fin G.n, v ≠ G.s e0 → v ≠ G.t e0 → G'.w (q v) = G.w v) :
    G'.IsStable g := by
  obtain ⟨hn, hconn, hgen, hstab⟩ := hG
  have hm := m_eq G G' e0 eE
  -- fibers of q
  have fib_other : ∀ x a, x ≠ (G.s e0) → x ≠ (G.t e0) → (q a = q x ↔ a = x) := by
    intro x a h1 h2
    constructor
    · intro h
      rcases hqi a x h with h | ⟨-, h⟩ | ⟨-, h⟩
      · exact h
      · exact absurd h h2
      · exact absurd h h1
    · rintro rfl; rfl
  have fib_s : ∀ a, (q a = q (G.s e0) ↔ a = (G.s e0) ∨ a = (G.t e0)) := by
    intro a
    constructor
    · intro h
      rcases hqi a (G.s e0) h with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr h
    · rintro (rfl | rfl)
      · rfl
      · exact hqst.symm
  have deg_other : ∀ x, x ≠ (G.s e0) → x ≠ (G.t e0) → G'.deg (q x) = G.deg x := by
    intro x h1 h2
    have c1 := cnt e0 eE (fun e' => G'.s e' = q x) (fun e => G.s e = x)
      (fun e => by rw [(hst e).1]; exact fib_other x _ h1 h2)
    have c2 := cnt e0 eE (fun e' => G'.t e' = q x) (fun e => G.t e = x)
      (fun e => by rw [(hst e).2]; exact fib_other x _ h1 h2)
    unfold DualGraph.deg
    rw [if_neg (fun h => h1 h.symm)] at c1
    rw [if_neg (fun h => h2 h.symm)] at c2
    omega
  have deg_s : G'.deg (q (G.s e0)) + 2 = G.deg (G.s e0) + G.deg (G.t e0) := by
    have c1 := cnt e0 eE (fun e' => G'.s e' = q (G.s e0)) (fun e => G.s e = (G.s e0) ∨ G.s e = (G.t e0))
      (fun e => by rw [(hst e).1]; exact fib_s _)
    have c2 := cnt e0 eE (fun e' => G'.t e' = q (G.s e0)) (fun e => G.t e = (G.s e0) ∨ G.t e = (G.t e0))
      (fun e => by rw [(hst e).2]; exact fib_s _)
    rw [card_or _ _ (fun e h => hne (h.1.symm.trans h.2))] at c1
    rw [card_or _ _ (fun e h => hne (h.1.symm.trans h.2))] at c2
    unfold DualGraph.deg
    simp only [true_or, or_true, if_true] at c1 c2
    omega
  have hbij : Function.Bijective (fun x : {x : Fin G.n // x ≠ (G.t e0)} => q x.1) := by
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      simp only at h
      rcases hqi a b h with h | ⟨-, h⟩ | ⟨h, -⟩
      · exact Subtype.ext h
      · exact absurd h hb
      · exact absurd h ha
    · intro y
      obtain ⟨x, rfl⟩ := hq y
      by_cases h : x = (G.t e0)
      · exact ⟨⟨(G.s e0), hne⟩, by rw [h]; exact hqst⟩
      · exact ⟨⟨x, h⟩, rfl⟩
  have eqv := Equiv.ofBijective _ hbij
  refine ⟨Fin.pos (q (G.s e0)), ?_, ?_, ?_⟩
  · intro u' v'
    obtain ⟨u, rfl⟩ := hq u'
    obtain ⟨v, rfl⟩ := hq v'
    refine Relation.ReflTransGen.lift' q (fun a b hab => ?_) u v (hconn u v)
    obtain ⟨e, he⟩ := hab
    by_cases h : e = e0
    · rw [h] at he
      have : q a = q b := by
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]; exact hqst
        · rw [← h1, ← h2]; exact hqst.symm
      unfold Function.onFun
      rw [this]
    · refine Relation.ReflTransGen.single ⟨eE ⟨e, h⟩, ?_⟩
      rw [(hst ⟨e, h⟩).1, (hst ⟨e, h⟩).2]
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
      · exact Or.inr ⟨by rw [h1], by rw [h2]⟩
  · have hn' : G'.n = G.n - 1 := by
      have := Fintype.card_congr (Equiv.ofBijective _ hbij)
      simpa using this.symm
    have hn2 : 2 ≤ G.n := by
      have := Fintype.card_le_of_injective (fun b : Bool => if b then (G.s e0) else (G.t e0)) (by
        intro a b h
        cases a <;> cases b <;> simp_all [Ne.symm hne])
      simpa using this
    have hs : ∑ v', G'.w v' = ∑ v, G.w v := by
      rw [← Equiv.sum_comp (Equiv.ofBijective _ hbij)]
      simp only [Equiv.ofBijective_apply]
      rw [← Finset.sum_subtype (univ.erase (G.t e0)) (fun x => by simp) (fun x => G'.w (q x))]
      have h1 := Finset.add_sum_erase univ (fun x => G'.w (q x)) (mem_univ (G.t e0))
      have h2 : ∑ x, G'.w (q x) = ∑ x, (G.w x + ((if x = (G.s e0) then G.w (G.t e0) else 0) +
          (if x = (G.t e0) then G.w (G.s e0) else 0))) := by
        refine sum_congr rfl fun x _ => ?_
        by_cases a : x = (G.s e0)
        · subst a; simp [hws, Ne.symm hne, hne]
        by_cases b : x = (G.t e0)
        · subst b; rw [← hqst, hws]; simp [a]; ring
        · simp [a, b, hwo x a b]
      rw [h2, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq'] at h1
      simp only [mem_univ, if_true, ← hqst, hws] at h1
      omega
    omega
  · intro v'
    obtain ⟨x, rfl⟩ := hq v'
    by_cases a : x = (G.s e0)
    · subst a
      have := hstab (G.s e0)
      have := hstab (G.t e0)
      rw [hws]
      omega
    by_cases b : x = (G.t e0)
    · rw [b, ← hqst, hws]
      have := hstab (G.s e0)
      have := hstab (G.t e0)
      omega
    · rw [deg_other x a b, hwo x a b]
      exact hstab x

theorem succAbove_symm {k : ℕ} (e0 : Fin (k + 1)) (e : {x : Fin (k + 1) // x ≠ e0}) :
    e0.succAbove ((finSuccAboveEquiv e0).symm e) = e.1 := by
  have := congrArg Subtype.val ((finSuccAboveEquiv e0).apply_symm_apply e)
  rwa [finSuccAboveEquiv_apply] at this

theorem exists_contr (G : DualGraph) (e0 : Fin G.m) : ∃ G' : DualGraph, G.ContractsAt e0 G' := by
  obtain ⟨n, m, s, t, w⟩ := G
  change Fin m at e0
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have : 0 < m := e0.pos; omega⟩
  by_cases hl : s e0 = t e0
  · refine ⟨⟨n, k, fun e' => s (e0.succAbove e'), fun e' => t (e0.succAbove e'),
      fun v => if v = s e0 then w v + 1 else w v⟩, Or.inl ⟨hl, Equiv.refl _,
      (finSuccAboveEquiv e0).symm, fun e => ?_, fun v => rfl⟩⟩
    simp only [succAbove_symm, Equiv.refl_apply]
    exact ⟨trivial, trivial⟩
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have : 0 < n := (s e0).pos; omega⟩
    set s0 := s e0 with hs0
    set t0 := t e0 with ht0
    let φ := (finSuccAboveEquiv t0).symm
    let q : Fin (j + 1) → Fin j := fun x => if h : x = t0 then φ ⟨s0, hl⟩ else φ ⟨x, h⟩
    have hq_t : q t0 = φ ⟨s0, hl⟩ := by simp [q]
    have hq_o : ∀ x (h : x ≠ t0), q x = φ ⟨x, h⟩ := by intro x h; simp [q, h]
    refine ⟨⟨j, k, fun e' => q (s (e0.succAbove e')), fun e' => q (t (e0.succAbove e')),
      fun y => if (φ.symm y).1 = s0 then w s0 + w t0 else w (φ.symm y).1⟩,
      Or.inr ⟨hl, q, (finSuccAboveEquiv e0).symm, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro y
      refine ⟨(φ.symm y).1, ?_⟩
      rw [hq_o _ (φ.symm y).2]
      simp
    · rw [hq_t, hq_o _ hl]
    · intro x y hxy
      by_cases hx : x = t0 <;> by_cases hy : y = t0
      · exact Or.inl (hx.trans hy.symm)
      · rw [hx, hq_t, hq_o _ hy] at hxy
        have := congrArg Subtype.val (φ.injective hxy)
        simp only at this
        exact Or.inr (Or.inr ⟨hx, this.symm⟩)
      · rw [hy, hq_t, hq_o _ hx] at hxy
        have := congrArg Subtype.val (φ.injective hxy)
        simp only at this
        exact Or.inr (Or.inl ⟨this, hy⟩)
      · rw [hq_o _ hx, hq_o _ hy] at hxy
        have := congrArg Subtype.val (φ.injective hxy)
        exact Or.inl this
    · intro e
      simp only [succAbove_symm]
      exact ⟨trivial, trivial⟩
    · show (if (φ.symm (q s0)).1 = s0 then w s0 + w t0 else w (φ.symm (q s0)).1) = w s0 + w t0
      rw [hq_o _ hl]
      simp
    · intro v h1 h2
      show (if (φ.symm (q v)).1 = s0 then w s0 + w t0 else w (φ.symm (q v)).1) = w v
      rw [hq_o _ h2]
      simp only [Equiv.symm_apply_apply]
      rw [if_neg h1]

theorem part2 (g : ℕ) (G : DualGraph) (hG : G.IsStable g) :
    (∀ e₀ : Fin G.m, ∃ G' : DualGraph, G.ContractsAt e₀ G') ∧
    (∀ G' : DualGraph, G.ContractsTo G' → G'.IsStable g ∧ G'.m + 1 = G.m) := by
  refine ⟨exists_contr G, ?_⟩
  rintro G' ⟨e0, h⟩
  rcases h with ⟨hl, eV, eE, hst, hw⟩ | ⟨hne, q, eE, hq, hqst, hqi, hst, hws, hwo⟩
  · exact ⟨stable_loop g G G' hG e0 hl eV eE hst hw, m_eq G G' e0 eE⟩
  · exact ⟨stable_nonloop g G G' hG e0 hne q eE hq hqst hqi hst hws hwo, m_eq G G' e0 eE⟩

theorem all312 : type_of% @OMA.S_mo_312399.main := fun g hg =>
  ⟨fun G hG => part1 g G hG, fun G hG => part2 g G hG,
    fun G G' _ h hw => part3 G G' h hw, fun G hG h => part4 g G hG h, part5 g hg, part6 g hg⟩

end OMA.S_mo_312399

theorem OMA.solution : type_of% @OMA.S_mo_312399.main := OMA.S_mo_312399.all312

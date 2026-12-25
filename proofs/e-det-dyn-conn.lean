import OMAStatements.S_e_det_dyn_conn
import Mathlib

namespace OMA_H_S
open OMA.S_e_det_dyn_conn

variable {n : ℕ}

lemma csymm (G : DynGraph n) {a b : Fin n} (h : Connected G a b) : Connected G b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih => exact Relation.ReflTransGen.head (by rw [G.symm]; exact e) ih

lemma ctr (G : DynGraph n) {a b c : Fin n} (h : Connected G a b) (k : Connected G b c) : Connected G a c :=
  Relation.ReflTransGen.trans h k

lemma mono (G H : DynGraph n) (hh : ∀ a b, G.adj a b = true → Connected H a b) {a b : Fin n}
    (h : Connected G a b) : Connected H a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih => exact ctr H ih (hh _ _ e)

lemma ins (G : DynGraph n) (u v a b : Fin n) : Connected (G.insertEdge u v) a b ↔
    Connected G a b ∨ (Connected G a u ∧ Connected G v b) ∨ (Connected G a v ∧ Connected G u b) := by
  have up : ∀ x y, Connected G x y → Connected (G.insertEdge u v) x y := by
    intro x y h
    refine mono G _ (fun c d e => Relation.ReflTransGen.single ?_) h
    have : c ≠ d := by
      rintro rfl
      rw [G.irrefl] at e
      exact Bool.false_ne_true e
    simp [DynGraph.insertEdge, this, e]
  have uv : Connected (G.insertEdge u v) u v := by
    by_cases h : u = v
    · subst h; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [DynGraph.insertEdge, h])
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | @tail c d _ e ih =>
      have r : Connected G c c := Relation.ReflTransGen.refl
      have : G.adj c d = true ∨ (c = u ∧ d = v) ∨ (c = v ∧ d = u) := by
        simp only [DynGraph.insertEdge] at e
        split at e
        · exact absurd e Bool.false_ne_true
        · simpa [or_assoc] using e
      rcases this with e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have s : Connected G c d := Relation.ReflTransGen.single e
        rcases ih with h | ⟨h, k⟩ | ⟨h, k⟩
        · exact Or.inl (ctr G h s)
        · exact Or.inr (Or.inl ⟨h, ctr G k s⟩)
        · exact Or.inr (Or.inr ⟨h, ctr G k s⟩)
      · rcases ih with h | ⟨h, k⟩ | ⟨h, k⟩
        · exact Or.inr (Or.inl ⟨h, Relation.ReflTransGen.refl⟩)
        · exact Or.inr (Or.inl ⟨h, Relation.ReflTransGen.refl⟩)
        · exact Or.inl h
      · rcases ih with h | ⟨h, k⟩ | ⟨h, k⟩
        · exact Or.inr (Or.inr ⟨h, Relation.ReflTransGen.refl⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨h, Relation.ReflTransGen.refl⟩)
  · rintro (h | ⟨h, k⟩ | ⟨h, k⟩)
    · exact up _ _ h
    · exact ctr _ (up _ _ h) (ctr _ uv (up _ _ k))
    · exact ctr _ (up _ _ h) (ctr _ (csymm _ uv) (up _ _ k))

structure Inv (G : DynGraph n) (S : DSUState n) (r : Fin n → Fin n) (h : Fin n → ℕ) : Prop where
  root : ∀ x, S.parent x = x → r x = x ∧ h x = 0
  step : ∀ x, S.parent x ≠ x → r (S.parent x) = r x ∧ h x = h (S.parent x) + 1
  idem : ∀ x, r (r x) = r x
  proot : ∀ x, S.parent (r x) = r x
  size : ∀ z, r z = z → S.sz z = (Finset.univ.filter (fun x => r x = z)).card
  dep : ∀ x, 2^(h x) ≤ S.sz (r x)
  conn : ∀ a b, Connected G a b ↔ r a = r b

lemma hlog {G : DynGraph n} {S r h} (I : Inv G S r h) (x : Fin n) : h x ≤ Nat.log 2 n := by
  refine Nat.le_log_of_pow_le (by norm_num) ((I.dep x).trans ?_)
  rw [I.size _ (I.idem x)]
  exact (Finset.card_le_univ _).trans (by simp)

lemma find {G : DynGraph n} {S r h} (I : Inv G S r h) (x : Fin n) : S.find x = (r x, h x) := by
  have aux : ∀ f x, h x ≤ f → findRootFuel S.parent f x = (r x, h x) := by
    intro f
    induction f with
    | zero =>
      intro x hx
      have p : S.parent x = x := by
        by_contra c
        have := (I.step x c).2
        omega
      have := I.root x p
      simp [findRootFuel, this.1, this.2]
    | succ f ih =>
      intro x hx
      unfold findRootFuel
      split
      · rename_i p
        have := I.root x p
        rw [this.1, this.2]
      · rename_i p
        have s := I.step x p
        rw [ih _ (by omega)]
        simp [s.1, s.2]
  exact aux n x ((hlog I x).trans (Nat.log_le_self _ _))

lemma link {G G' : DynGraph n} {S r h} (I : Inv G S r h) (a b : Fin n) (ha : r a = a) (hb : r b = b)
    (ne : a ≠ b) (le : S.sz a ≤ S.sz b)
    (hG : ∀ x y, Connected G' x y ↔ r x = r y ∨ (r x = a ∧ r y = b) ∨ (r x = b ∧ r y = a)) :
    ∃ r' h', Inv G' ⟨fun x => if x = a then b else S.parent x,
      fun x => if x = b then S.sz b + S.sz a else S.sz x⟩ r' h' := by
  have pa : S.parent a = a := by have := I.proot a; rwa [ha] at this
  have pb : S.parent b = b := by have := I.proot b; rwa [hb] at this
  refine ⟨fun x => if r x = a then b else r x, fun x => if r x = a then h x + 1 else h x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    dsimp only at hx ⊢
    by_cases c : x = a
    · rw [if_pos c] at hx; exact absurd (hx.trans c).symm ne
    · rw [if_neg c] at hx
      have := I.root x hx
      have c' : r x ≠ a := by rw [this.1]; exact c
      rw [if_neg c', if_neg c']
      exact this
  · intro x hx
    dsimp only at hx ⊢
    by_cases c : x = a
    · subst c
      rw [if_pos rfl]
      have h1 := (I.root x pa).2
      have h2 := (I.root b pb).2
      have nb : r b ≠ x := by rw [hb]; exact ne.symm
      rw [if_neg nb, if_pos ha, if_neg nb, if_pos ha, hb]
      exact ⟨rfl, by omega⟩
    · rw [if_neg c] at hx ⊢
      have s := I.step x hx
      rw [s.1]
      refine ⟨rfl, ?_⟩
      split_ifs <;> omega
  · intro x
    try dsimp only
    by_cases c : r x = a
    · rw [if_pos c, hb, if_neg ne.symm]
    · rw [if_neg c, I.idem, if_neg c]
  · intro x
    dsimp only
    by_cases c : r x = a
    · rw [if_pos c, if_neg ne.symm]; exact pb
    · rw [if_neg c, if_neg c]; exact I.proot x
  · intro z hz
    dsimp only at hz ⊢
    have za : z ≠ a := by
      intro e
      subst e
      split_ifs at hz with c
      · exact ne hz.symm
    have rz : r z = z := by
      split_ifs at hz with c
      · rw [← hz]; exact hb
      · exact hz
    by_cases zb : z = b
    · subst zb
      rw [if_pos rfl, I.size _ hb, I.size _ ha, ← Finset.card_union_of_disjoint]
      · congr 1
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases c : r x = a
        · simp [c]
        · simp [c]
      · rw [Finset.disjoint_filter]
        intro x _ e1 e2
        exact ne (e2.symm.trans e1)
    · rw [if_neg zb, I.size _ rz]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases c : r x = a
      · rw [if_pos c, c]
        constructor
        · intro e; exact absurd e.symm za
        · intro e; exact absurd e.symm zb
      · rw [if_neg c]
  · intro x
    dsimp only
    have d := I.dep x
    by_cases c : r x = a
    · rw [if_pos c, if_pos c, if_pos rfl, pow_succ]
      rw [c] at d
      omega
    · rw [if_neg c, if_neg c]
      split_ifs with e
      · rw [e] at d; omega
      · exact d
  · intro x y
    rw [hG]
    try dsimp only
    have nb := ne.symm
    by_cases c : r x = a <;> by_cases d : r y = a <;> simp [c, d, ne, nb, eq_comm] <;> (intro k; first | exact absurd k.symm c | exact absurd k.symm d | exact absurd k c | exact absurd k d)

lemma union {G : DynGraph n} {S r h} (I : Inv G S r h) (u v : Fin n) :
    (∃ r' h', Inv (G.insertEdge u v) (S.union u v).1 r' h') ∧ (S.union u v).2 ≤ 2 * Nat.log 2 n + 1 := by
  have hu := hlog I u
  have hv := hlog I v
  have hG : ∀ x y, Connected (G.insertEdge u v) x y ↔
      r x = r y ∨ (r x = r u ∧ r y = r v) ∨ (r x = r v ∧ r y = r u) := by
    intro x y
    rw [ins, I.conn, I.conn, I.conn, I.conn, I.conn, eq_comm (a := r v), eq_comm (a := r u) (b := r y)]
  unfold DSUState.union
  rw [find I u, find I v]
  dsimp only
  split_ifs with e le
  · refine ⟨⟨r, h, I.root, I.step, I.idem, I.proot, I.size, I.dep, fun x y => ?_⟩, by dsimp only; omega⟩
    rw [hG, e]
    constructor
    · rintro (k | ⟨k, l⟩ | ⟨k, l⟩)
      · exact k
      · exact k.trans l.symm
      · exact k.trans l.symm
    · exact Or.inl
  · exact ⟨link I _ _ (I.idem u) (I.idem v) e le hG, by dsimp only; omega⟩
  · refine ⟨link I _ _ (I.idem v) (I.idem u) (Ne.symm e) (by omega) (fun x y => ?_), by dsimp only; omega⟩
    rw [hG]
    tauto

lemma query {G : DynGraph n} {S r h} (I : Inv G S r h) (u v : Fin n) :
    ((S.query u v).1 = true ↔ Connected G u v) ∧ (S.query u v).2 ≤ 2 * Nat.log 2 n + 1 := by
  have hu := hlog I u
  have hv := hlog I v
  unfold DSUState.query
  rw [find I u, find I v]
  refine ⟨?_, by dsimp only; omega⟩
  dsimp only
  rw [beq_iff_eq, I.conn]

lemma run (σ : List (IncOp n)) : ∀ (G : DynGraph n) (S : DSUState n) r h, Inv G S r h →
    (runDSU G S σ).2.2 ∧ (runDSU G S σ).2.1 ≤ 2 * Nat.log 2 n + 1 ∧
    ∃ r' h', Inv (applyIncGraph G σ) (runDSU G S σ).1 r' h' := by
  induction σ with
  | nil =>
    intro G S r h I
    exact ⟨trivial, Nat.zero_le _, r, h, I⟩
  | cons op rest ih =>
    intro G S r h I
    cases op with
    | insert u v =>
      obtain ⟨⟨r', h', I'⟩, c⟩ := union I u v
      obtain ⟨a, b, d⟩ := ih _ _ _ _ I'
      exact ⟨a, max_le c b, d⟩
    | query u v =>
      obtain ⟨q, c⟩ := query I u v
      obtain ⟨a, b, d⟩ := ih _ _ _ _ I
      exact ⟨⟨q, a⟩, max_le c b, d⟩

lemma init (n : ℕ) : Inv (DynGraph.empty n) (DSUState.init n) id (fun _ => 0) := by
  refine ⟨fun x _ => ⟨rfl, rfl⟩, fun x h => absurd rfl h, fun _ => rfl, fun _ => rfl, ?_, fun _ => le_refl _, ?_⟩
  · intro z _
    simp [DSUState.init, Finset.filter_eq']
  · intro a b
    constructor
    · intro h
      induction h with
      | refl => rfl
      | tail _ e _ => exact absurd e Bool.false_ne_true
    · intro h
      cases h
      exact Relation.ReflTransGen.refl

end OMA_H_S

open OMA.S_e_det_dyn_conn in
theorem OMA.solution : type_of% @OMA.S_e_det_dyn_conn.main := by
  refine ⟨?_, ?_⟩
  · intro n σ
    obtain ⟨a, b, r, h, I⟩ := OMA_H_S.run σ _ _ _ _ (OMA_H_S.init n)
    exact ⟨a, b, fun u v => (OMA_H_S.query I u v).1, fun u v => (OMA_H_S.query I u v).2⟩
  · intro n G u v
    have del : Connected (G.deleteEdge u v) u v →
        ∀ a b : Fin n, Connected (G.deleteEdge u v) a b ↔ Connected G a b := by
      intro huv a b
      constructor
      · refine OMA_H_S.mono _ _ (fun c d e => Relation.ReflTransGen.single ?_)
        simp only [DynGraph.deleteEdge, Bool.and_eq_true] at e
        exact e.1
      · refine OMA_H_S.mono _ _ (fun c d e => ?_)
        by_cases k : (c = u ∧ d = v) ∨ (c = v ∧ d = u)
        · rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv
          · exact OMA_H_S.csymm _ huv
        · refine Relation.ReflTransGen.single ?_
          rw [not_or] at k
          simp [DynGraph.deleteEdge, e]
          tauto
    refine ⟨?_, del, ?_⟩
    · intro huv a b
      rw [OMA_H_S.ins]
      constructor
      · rintro (h | ⟨h, k⟩ | ⟨h, k⟩)
        · exact h
        · exact OMA_H_S.ctr _ h (OMA_H_S.ctr _ huv k)
        · exact OMA_H_S.ctr _ h (OMA_H_S.ctr _ (OMA_H_S.csymm _ huv) k)
      · exact Or.inl
    · rintro ⟨a, b, h, k⟩ c
      exact k ((del c a b).mpr h)

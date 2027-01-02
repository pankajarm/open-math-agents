import OMAStatements.S_mse_1542692_c2
import Mathlib

namespace OMAProof.S_mse_1542692_c2

open OMA.S_mse_1542692_c2

/-- The two boxes do not overlap. -/
def Sep (b c : Box) : Prop :=
  b.x + b.w ≤ c.x ∨ c.x + c.w ≤ b.x ∨ b.y + b.h ≤ c.y ∨ c.y + c.h ≤ b.y

theorem Sep.symm {b c : Box} (h : Sep b c) : Sep c b := by unfold Sep at *; omega

def Good (D : ℕ) (L : List Box) : Prop := L.Pairwise Sep ∧ ∀ b ∈ L, b.x + b.w ≤ D ∧ b.y + b.h ≤ D

theorem Good.subperm {D : ℕ} {L M : List Box} (h : Good D L) (hM : M.Subperm L) : Good D M := by
  obtain ⟨M', hp, hs⟩ := hM
  exact ⟨(hp.pairwise_iff fun h => Sep.symm h).1 (h.1.sublist hs), fun b hb => h.2 b (hs.subset (hp.mem_iff.2 hb))⟩

def Sub (t b : Box) : Prop := b.x ≤ t.x ∧ b.y ≤ t.y ∧ t.x + t.w ≤ b.x + b.w ∧ t.y + t.h ≤ b.y + b.h

theorem Sub.sep {t b c : Box} (h : Sub t b) (h2 : Sep b c) : Sep t c := by
  unfold Sub at h; unfold Sep at *; omega

theorem good_cut {D : ℕ} {b s t₁ t₂ : Box} {R : List Box} (h : Good D (b :: R)) (h0 : Sub s b) (h1 : Sub t₁ b)
    (h2 : Sub t₂ b) (h01 : Sep s t₁) (h02 : Sep s t₂) (h12 : Sep t₁ t₂) : Good D (s :: t₁ :: t₂ :: R) := by
  obtain ⟨hp, hi⟩ := h
  rw [List.pairwise_cons] at hp
  have hb := hi b (by simp)
  refine ⟨?_, ?_⟩
  · simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨h01, h02, fun c hc => h0.sep (hp.1 c hc)⟩, ⟨h12, fun c hc => h1.sep (hp.1 c hc)⟩,
      fun c hc => h2.sep (hp.1 c hc), hp.2⟩
  · simp only [List.mem_cons, forall_eq_or_imp]
    unfold Sub at h0 h1 h2
    refine ⟨by omega, by omega, by omega, fun c hc => hi c (by simp [hc])⟩

theorem insertDesc_perm (t : Box) : ∀ l, (insertDesc t l).Perm (t :: l)
  | [] => List.Perm.refl _
  | b :: l => by
    unfold insertDesc
    split_ifs
    · exact ((insertDesc_perm t l).cons b).trans (List.Perm.swap t b l)
    · exact List.Perm.refl _

theorem insertAsc_perm (t : Box) : ∀ l, (insertAsc t l).Perm (t :: l)
  | [] => List.Perm.refl _
  | b :: l => by
    unfold insertAsc
    split_ifs
    · exact ((insertAsc_perm t l).cons b).trans (List.Perm.swap t b l)
    · exact List.Perm.refl _

theorem put_subperm (lim a : ℕ) (t : Box) (F : List Box × List Box) :
    ((put lim a t F).1 ++ (put lim a t F).2).Subperm (t :: (F.1 ++ F.2)) := by
  unfold put
  split_ifs
  · exact (List.sublist_cons_self _ _).subperm
  · exact ((insertDesc_perm t F.1).append_right F.2).subperm
  · exact (((insertAsc_perm t F.2).append_left F.1).trans List.perm_middle).subperm

theorem put_big {lim a : ℕ} {t : Box} {F : List Box × List Box} (h : ∀ b ∈ F.2, a ≤ b.short) :
    ∀ b ∈ (put lim a t F).2, a ≤ b.short := by
  unfold put
  split_ifs with h1 h2
  · exact h
  · exact h
  · intro b hb
    rcases List.mem_cons.1 ((insertAsc_perm t F.2).mem_iff.1 hb) with rfl | hb
    · omega
    · exact h b hb

theorem shift_perm (a : ℕ) : ∀ F B, ((shift a F B).1 ++ (shift a F B).2).Perm (F ++ B)
  | [], B => List.Perm.refl _
  | f :: F, B => by
    unfold shift
    split_ifs
    · exact (shift_perm a F (f :: B)).trans List.perm_middle
    · exact List.Perm.refl _

theorem shift_big (a : ℕ) : ∀ F B, (∀ b ∈ B, a ≤ b.short) → ∀ b ∈ (shift a F B).2, a ≤ b.short
  | [], B, h => h
  | f :: F, B, h => by
    unfold shift
    split_ifs with h1
    · refine shift_big a F (f :: B) ?_
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h1
      · exact h b hb
    · exact h

theorem up_spec {D k : ℕ} (hk : 0 < k) : D ≤ k * up D k := by
  unfold up
  have := Nat.div_add_mod (D + k - 1) k
  have := Nat.mod_lt (D + k - 1) hk
  omega

theorem up_anti {D k : ℕ} (hD : 0 < D) (hk : 0 < k) : up D (k + 1) ≤ up D k := by
  have h := up_spec (D := D) hk
  have h1 : 0 < up D k := by
    rcases Nat.eq_zero_or_pos (up D k) with q | q
    · rw [q] at h; omega
    · exact q
  unfold up at h h1 ⊢
  set u := (D + k - 1) / k
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
  have : (u + 1) * (k + 1) = k * u + u + k + 1 := by ring
  rw [Nat.succ_eq_add_one, this]
  omega

/-- The box that is reserved for a placed rectangle. -/
def slot (D : ℕ) (p : Placed) : Box :=
  if p.tall then ⟨p.x, p.y, up D (p.k + 1), up D p.k⟩ else ⟨p.x, p.y, up D p.k, up D (p.k + 1)⟩

theorem loop_ok {D lim : ℕ} (hD : 0 < D) : ∀ (n k : ℕ) (F : List Box × List Box) (acc out : List Placed), 0 < k →
    (∀ b ∈ F.2, up D k ≤ b.short) → Good D (acc.map (slot D) ++ (F.1 ++ F.2)) → loop D lim n k F acc = some out →
    Good D (out.map (slot D)) ∧ ∃ rest : List Placed, out = acc.reverse ++ rest ∧ rest.map Placed.k = List.range' k n
  | 0, k, F, acc, out, _, _, hG, h => by
    simp only [loop, Option.some.injEq] at h
    subst h
    refine ⟨hG.subperm ?_, [], by simp, by simp⟩
    rw [List.map_reverse]
    exact (List.reverse_perm _).subperm.trans (List.sublist_append_left _ _).subperm
  | n + 1, k, F, acc, out, hk, hB, hG, h => by
    unfold loop at h
    have hp := shift_perm (up D k) F.1 F.2
    have hb := shift_big (up D k) F.1 F.2 hB
    rcases hs : shift (up D k) F.1 F.2 with ⟨F₁, _ | ⟨b, F₂⟩⟩
    · rw [hs] at h; simp at h
    rw [hs] at h hp hb
    simp only at h hp hb
    have hfit := hb b (by simp)
    have hF2 : ∀ c ∈ F₂, up D k ≤ c.short := fun c hc => hb c (by simp [hc])
    have han := up_anti hD hk
    have hG' : Good D (b :: (acc.map (slot D) ++ (F₁ ++ F₂))) := by
      refine hG.subperm (List.Perm.subperm ?_)
      refine List.Perm.trans ?_ (hp.append_left _)
      refine List.perm_middle.symm.trans (List.Perm.append_left _ ?_)
      exact List.perm_middle.symm
    have key : ∀ (p : Placed) (t₁ t₂ : Box), p.k = k → Sub (slot D p) b → Sub t₁ b → Sub t₂ b → Sep (slot D p) t₁ →
        Sep (slot D p) t₂ → Sep t₁ t₂ →
        loop D lim n (k + 1) (put lim (up D k) t₁ (put lim (up D k) t₂ (F₁, F₂))) (p :: acc) = some out →
        Good D (out.map (slot D)) ∧ ∃ rest : List Placed, out = acc.reverse ++ rest ∧
          rest.map Placed.k = List.range' k (n + 1) := by
      intro p t₁ t₂ hpk h0 h1 h2 h01 h02 h12 hl
      have hc := good_cut hG' h0 h1 h2 h01 h02 h12
      have big : ∀ c ∈ (put lim (up D k) t₁ (put lim (up D k) t₂ (F₁, F₂))).2, up D (k + 1) ≤ c.short :=
        fun c hc => han.trans (put_big (put_big hF2) c hc)
      have s1 := put_subperm lim (up D k) t₂ (F₁, F₂)
      have s2 := put_subperm lim (up D k) t₁ (put lim (up D k) t₂ (F₁, F₂))
      have s3 := s2.trans ((List.subperm_cons t₁).2 s1)
      have hG2 : Good D ((p :: acc).map (slot D) ++ ((put lim (up D k) t₁ (put lim (up D k) t₂ (F₁, F₂))).1 ++
          (put lim (up D k) t₁ (put lim (up D k) t₂ (F₁, F₂))).2)) := by
        refine hc.subperm ?_
        rw [List.map_cons, List.cons_append]
        refine (List.subperm_cons _).2 (((List.subperm_append_left _).2 s3).trans (List.Perm.subperm ?_))
        refine List.perm_middle.trans (List.Perm.cons _ ?_)
        exact List.perm_middle
      obtain ⟨g, rest, e1, e2⟩ := loop_ok hD n (k + 1) _ (p :: acc) out (by omega) big hG2 hl
      exact ⟨g, p :: rest, by simp [e1], by simp [e2, hpk, List.range'_succ]⟩
    have hfit' : up D k ≤ b.w ∧ up D k ≤ b.h := le_min_iff.1 hfit
    split_ifs at h with hwh
    · refine key _ _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ h <;> simp only [slot, Sub, Sep, Bool.false_eq_true, if_false] <;> omega
    · refine key _ _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ h <;> simp only [slot, Sub, Sep, if_true] <;> omega

theorem side {D k : ℕ} (hD : 0 < D) (hk : 0 < k) : 1 / (k : ℝ) ≤ (up D k : ℝ) / D := by
  have h : (D : ℝ) ≤ k * up D k := by exact_mod_cast up_spec (D := D) hk
  have h1 : (0 : ℝ) < D := by exact_mod_cast hD
  have h2 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_le_div_iff₀ h2 h1]
  linarith

theorem sides {D : ℕ} (hD : 0 < D) {p : Placed} (hk : 0 < p.k) :
    p.width ≤ ((slot D p).w : ℝ) / D ∧ p.height ≤ ((slot D p).h : ℝ) / D := by
  have h1 := side hD hk
  have h2 := side hD (Nat.succ_pos p.k)
  simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at h2
  unfold Placed.width Placed.height slot
  cases p.tall
  · simp only [Bool.false_eq_true, if_false]; exact ⟨h1, h2⟩
  · simp only [if_true]; exact ⟨h2, h1⟩

theorem slot_xy (D : ℕ) (p : Placed) : (slot D p).x = p.x ∧ (slot D p).y = p.y := by
  unfold slot; split_ifs <;> exact ⟨rfl, rfl⟩

theorem ends {D : ℕ} (hD : 0 < D) {p : Placed} (hk : 0 < p.k) :
    (p.x : ℝ) / D + p.width ≤ ((slot D p).x + (slot D p).w : ℕ) / D ∧
      (p.y : ℝ) / D + p.height ≤ ((slot D p).y + (slot D p).h : ℕ) / D := by
  obtain ⟨h1, h2⟩ := sides hD hk
  obtain ⟨e1, e2⟩ := slot_xy D p
  rw [e1, e2]
  push_cast
  rw [add_div, add_div]
  constructor <;> linarith

theorem pack_ok (D N : ℕ) (out : List Placed) (hD : 0 < D) (h : pack D N = some out) : Valid D N out := by
  unfold pack at h
  have hG : Good D (([] : List Placed).map (slot D) ++ (([] : List Box) ++ [(⟨0, 0, D, D⟩ : Box)])) := by
    simp [Good]
  have h0 : ∀ b ∈ [(⟨0, 0, D, D⟩ : Box)], up D 1 ≤ b.short := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    simp [up, Box.short]
  obtain ⟨⟨g1, g2⟩, rest, e1, e2⟩ := loop_ok hD N 1 _ [] out one_pos h0 hG h
  simp only [List.reverse_nil, List.nil_append] at e1
  subst e1
  have hpos : ∀ p ∈ out, 0 < p.k := by
    intro p hp
    have : p.k ∈ List.range' 1 N := by rw [← e2]; exact List.mem_map_of_mem hp
    rw [List.mem_range'_1] at this; omega
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨e2, ?_, ?_⟩
  · rintro p hp ⟨u, v⟩ ⟨⟨a1, a2⟩, a3, a4⟩
    obtain ⟨i1, i2⟩ := g2 _ (List.mem_map_of_mem hp)
    obtain ⟨f1, f2⟩ := ends hD (hpos p hp)
    have j1 : (((slot D p).x + (slot D p).w : ℕ) : ℝ) / D ≤ 1 := by
      rw [div_le_one hD']; exact_mod_cast i1
    have j2 : (((slot D p).y + (slot D p).h : ℕ) : ℝ) / D ≤ 1 := by
      rw [div_le_one hD']; exact_mod_cast i2
    have k1 : (0 : ℝ) ≤ (p.x : ℝ) / D := by positivity
    have k2 : (0 : ℝ) ≤ (p.y : ℝ) / D := by positivity
    simp only at a1 a2 a3 a4
    exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith, by simp only; linarith⟩
  · rw [List.pairwise_map] at g1
    refine g1.imp_of_mem ?_
    intro p q hp hq hs
    obtain ⟨f1, f2⟩ := ends hD (hpos p hp)
    obtain ⟨f3, f4⟩ := ends hD (hpos q hq)
    obtain ⟨e1, e2⟩ := slot_xy D p
    obtain ⟨e3, e4⟩ := slot_xy D q
    rw [Set.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    unfold Placed.region at h1 h2
    rw [interior_prod_eq, interior_Icc, interior_Icc] at h1 h2
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h1
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := h2
    simp only at a1 a2 a3 a4 b1 b2 b3 b4
    have tr : ∀ {m n : ℕ}, m ≤ n → (m : ℝ) / D ≤ (n : ℝ) / D := fun h => by gcongr
    unfold Sep at hs
    rcases hs with hs | hs | hs | hs
    · have := tr hs; rw [e3] at this; linarith
    · have := tr hs; rw [e1] at this; linarith
    · have := tr hs; rw [e4] at this; linarith
    · have := tr hs; rw [e2] at this; linarith

theorem run : (pack (10 ^ 8) 10000).isSome = true := by decide +kernel

end OMAProof.S_mse_1542692_c2

theorem OMA.solution : type_of% @OMA.S_mse_1542692_c2.main := by
  refine ⟨OMAProof.S_mse_1542692_c2.pack_ok, ?_⟩
  obtain ⟨out, h⟩ := Option.isSome_iff_exists.1 OMAProof.S_mse_1542692_c2.run
  exact ⟨out, h, OMAProof.S_mse_1542692_c2.pack_ok _ _ _ (Nat.pow_pos (Nat.succ_pos 9)) h⟩

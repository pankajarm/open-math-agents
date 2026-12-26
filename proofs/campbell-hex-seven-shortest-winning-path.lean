import OMAStatements.S_campbell_hex_seven_shortest_winning_path
import Mathlib

namespace OMA_H_O
open OMA.S_campbell_hex_seven_shortest_winning_path Relation

/-! No-draw property, by majority reduction in the game of Y. -/

abbrev P := ℕ × ℕ

def A (p q : P) : Prop :=
  (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (p.1 = q.1 + 1 ∧ q.2 = p.2) ∨
  (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 ∧ p.2 = q.2 + 1) ∨
  (q.1 = p.1 + 1 ∧ p.2 = q.2 + 1) ∨ (p.1 = q.1 + 1 ∧ q.2 = p.2 + 1)

def St (n : ℕ) (f : P → Bool) (b : Bool) (p q : P) : Prop :=
  f p = b ∧ f q = b ∧ p.1 + p.2 ≤ n ∧ q.1 + q.2 ≤ n ∧ A p q

def maj (f : P → Bool) (t : P) : Bool :=
  (f t && f (t.1 + 1, t.2)) || (f t && f (t.1, t.2 + 1)) || (f (t.1 + 1, t.2) && f (t.1, t.2 + 1))

def In (t p : P) : Prop := p = t ∨ p = (t.1 + 1, t.2) ∨ p = (t.1, t.2 + 1)

lemma same_tri {n : ℕ} {f : P → Bool} {b : Bool} {t p q : P} (ht : t.1 + t.2 ≤ n)
    (hp : In t p) (hq : In t q) (fp : f p = b) (fq : f q = b) :
    ReflTransGen (St (n + 1) f b) p q := by
  by_cases h : p = q
  · subst h; exact .refl
  · refine .single ⟨fp, fq, ?_, ?_, ?_⟩
    · rcases hp with rfl | rfl | rfl <;> (try simp only) <;> omega
    · rcases hq with rfl | rfl | rfl <;> (try simp only) <;> omega
    · rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        first
        | exact (h rfl).elim
        | (simp [A]; done)
        | (simp [A]; omega)

lemma link {f : P → Bool} {b : Bool} {s t : P} (hs : maj f s = b) (ht : maj f t = b)
    (h : A s t) : ∃ p q, In s p ∧ In t q ∧ f p = b ∧ f q = b ∧ (p = q ∨ A p q) := by
  have key : ∀ i j i' j' : ℕ, (i', j') = (i + 1, j) ∨ (i', j') = (i, j + 1) ∨
      (i' + 1, j') = (i, j + 1) → maj f (i, j) = b → maj f (i', j') = b →
      ∃ p q, In (i, j) p ∧ In (i', j') q ∧ f p = b ∧ f q = b ∧ (p = q ∨ (A p q ∧ A q p)) := by
    intro i j i' j' h h1 h2
    simp only [Prod.mk.injEq] at h
    simp only [maj] at h1 h2
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases hv : f (i + 1, j') = b
      · exact ⟨_, _, Or.inr (Or.inl rfl), Or.inl rfl, hv, hv, Or.inl rfl⟩
      · refine ⟨(i, j' + 1), (i + 1, j' + 1), Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), ?_, ?_,
          Or.inr ⟨by simp [A], by simp [A]⟩⟩
        · revert h1 hv; cases b <;> cases f (i + 1, j') <;> simp <;> tauto
        · revert h2 hv; cases b <;> cases f (i + 1, j') <;> simp <;> tauto
    · by_cases hv : f (i', j + 1) = b
      · exact ⟨_, _, Or.inr (Or.inr rfl), Or.inl rfl, hv, hv, Or.inl rfl⟩
      · refine ⟨(i' + 1, j), (i' + 1, j + 1), Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), ?_, ?_,
          Or.inr ⟨by simp [A], by simp [A]⟩⟩
        · revert h1 hv; cases b <;> cases f (i', j + 1) <;> simp <;> tauto
        · revert h2 hv; cases b <;> cases f (i', j + 1) <;> simp <;> tauto
    · by_cases hv : f (i' + 1, j + 1) = b
      · exact ⟨_, _, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), hv, hv, Or.inl rfl⟩
      · refine ⟨(i' + 1, j), (i', j + 1), Or.inl rfl, Or.inl rfl, ?_, ?_,
          Or.inr ⟨by simp [A], by simp [A]⟩⟩
        · revert h1 hv; cases b <;> cases f (i' + 1, j + 1) <;> simp <;> tauto
        · revert h2 hv; cases b <;> cases f (i' + 1, j + 1) <;> simp <;> tauto
  obtain ⟨i, j⟩ := s
  obtain ⟨i', j'⟩ := t
  have hc : ((i', j') = (i + 1, j) ∨ (i', j') = (i, j + 1) ∨ (i' + 1, j') = (i, j + 1)) ∨
      ((i, j) = (i' + 1, j') ∨ (i, j) = (i', j' + 1) ∨ (i + 1, j) = (i', j' + 1)) := by
    simp only [A] at h
    simp only [Prod.mk.injEq]
    omega
  rcases hc with hc | hc
  · obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := key _ _ _ _ hc hs ht
    exact ⟨p, q, h1, h2, h3, h4, h5.imp id And.left⟩
  · obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := key _ _ _ _ hc ht hs
    exact ⟨q, p, h2, h1, h4, h3, h5.imp Eq.symm And.right⟩

lemma In_le {n : ℕ} {t p : P} (ht : t.1 + t.2 ≤ n) (hp : In t p) : p.1 + p.2 ≤ n + 1 := by
  rcases hp with rfl | rfl | rfl <;> (try simp only) <;> omega

lemma lift {n : ℕ} {f : P → Bool} {b : Bool} {s t : P} (hs : s.1 + s.2 ≤ n)
    (h : ReflTransGen (St n (maj f) b) s t) :
    ∀ p q, In s p → In t q → f p = b → f q = b → ReflTransGen (St (n + 1) f b) p q := by
  induction h with
  | refl => intro p q hp hq fp fq; exact same_tri hs hp hq fp fq
  | tail _ hst ih =>
    intro p q hp hq fp fq
    obtain ⟨m1, m2, l1, l2, ha⟩ := hst
    obtain ⟨u, v, hu, hv, fu, fv, huv⟩ := link m1 m2 ha
    refine (ih p u hp hu fp fu).trans (ReflTransGen.trans ?_ (same_tri l2 hv hq fv fq))
    rcases huv with rfl | huv
    · exact .refl
    · exact .single ⟨fu, fv, In_le l1 hu, In_le l2 hv, huv⟩

lemma yThm (n : ℕ) : ∀ f : P → Bool, ∃ b x y z, f x = b ∧ x.1 = 0 ∧ x.2 ≤ n ∧
    f y = b ∧ y.2 = 0 ∧ y.1 ≤ n ∧ f z = b ∧ z.1 + z.2 = n ∧
    ReflTransGen (St n f b) x y ∧ ReflTransGen (St n f b) x z := by
  induction n with
  | zero => intro f; exact ⟨f (0, 0), (0, 0), (0, 0), (0, 0), by simp, rfl, le_refl _, by simp, rfl,
      le_refl _, by simp, rfl, .refl, .refl⟩
  | succ n ih =>
    intro f
    obtain ⟨b, ⟨x1, x2⟩, ⟨y1, y2⟩, ⟨z1, z2⟩, fx, hx, lx, fy, hy, ly, fz, hz, r1, r2⟩ := ih (maj f)
    simp only at hx lx hy ly hz
    subst hx hy
    have ex : ∃ x, In (0, x2) x ∧ f x = b ∧ x.1 = 0 := by
      by_cases h : f (0, x2) = b
      · exact ⟨_, Or.inl rfl, h, rfl⟩
      · refine ⟨(0, x2 + 1), Or.inr (Or.inr rfl), ?_, rfl⟩
        simp only [maj] at fx
        revert fx h; cases b <;> cases f (0, x2) <;> simp <;> tauto
    have ey : ∃ x, In (y1, 0) x ∧ f x = b ∧ x.2 = 0 := by
      by_cases h : f (y1, 0) = b
      · exact ⟨_, Or.inl rfl, h, rfl⟩
      · refine ⟨(y1 + 1, 0), Or.inr (Or.inl rfl), ?_, rfl⟩
        simp only [maj] at fy
        revert fy h; cases b <;> cases f (y1, 0) <;> simp <;> tauto
    have ez : ∃ x, In (z1, z2) x ∧ f x = b ∧ x.1 + x.2 = n + 1 := by
      by_cases h : f (z1 + 1, z2) = b
      · exact ⟨_, Or.inr (Or.inl rfl), h, by simp only; omega⟩
      · refine ⟨(z1, z2 + 1), Or.inr (Or.inr rfl), ?_, by simp only; omega⟩
        simp only [maj] at fz
        revert fz h; cases b <;> cases f (z1 + 1, z2) <;> simp <;> tauto
    obtain ⟨x, ix, fx', hx'⟩ := ex
    obtain ⟨y, iy, fy', hy'⟩ := ey
    obtain ⟨z, iz, fz', hz'⟩ := ez
    have l0 : (0, x2).1 + (0, x2).2 ≤ n := by simp only; omega
    have := In_le l0 ix
    have := In_le (n := n) (t := (y1, 0)) (by simp only; omega) iy
    exact ⟨b, x, y, z, fx', hx', by omega, fy', hy', by omega, fz', hz',
      lift l0 r1 x y ix iy fx' fy', lift l0 r2 x z ix iz fx' fz'⟩

/-- step inside the seven by seven board -/
def Sg (g : P → Prop) (p q : P) : Prop :=
  g p ∧ g q ∧ p.1 ≤ 6 ∧ p.2 ≤ 6 ∧ q.1 ≤ 6 ∧ q.2 ≤ 6 ∧ A p q

lemma extract {r : P → P → Prop} {g : P → Prop} {x z : P}
    (hr : ∀ p q, r p q → g p ∧ g q ∧ A p q)
    (hg : ∀ p, g p → p.1 ≤ 6 → p.2 ≤ 6) (gx : g x) (hx : x.1 = 0) (hz : z.1 + z.2 = 12)
    (h : ReflTransGen r x z) :
    ∃ v, g v ∧ v.1 = 6 ∧ v.2 ≤ 6 ∧ ReflTransGen (Sg g) x v := by
  have key : (g z ∧ z.1 ≤ 6 ∧ ReflTransGen (Sg g) x z) ∨
      ∃ v, g v ∧ v.1 = 6 ∧ v.2 ≤ 6 ∧ ReflTransGen (Sg g) x v := by
    clear hz
    induction h with
    | refl => exact Or.inl ⟨gx, by omega, .refl⟩
    | @tail p q _ hpq ih =>
      rcases ih with ⟨gp, lp, rp⟩ | ih
      · obtain ⟨_, gq, ha⟩ := hr _ _ hpq
        by_cases h6 : p.1 = 6
        · exact Or.inr ⟨p, gp, h6, hg _ gp lp, rp⟩
        · have lq : q.1 ≤ 6 := by simp only [A] at ha; omega
          exact Or.inl ⟨gq, lq, rp.tail ⟨gp, gq, lp, hg _ gp lp, lq, hg _ gq lq, ha⟩⟩
      · exact Or.inr ih
  rcases key with ⟨gz, lz, rz⟩ | h
  · have := hg _ gz lz
    exact ⟨z, gz, by omega, this, rz⟩
  · exact h

def Cr (g : P → Prop) : Prop :=
  ∃ u v, g u ∧ g v ∧ u.1 = 0 ∧ u.2 ≤ 6 ∧ v.1 = 6 ∧ v.2 ≤ 6 ∧ ReflTransGen (Sg g) u v

lemma A_swap {p q : P} (h : A p q) : A p.swap q.swap := by
  simp only [A, Prod.fst_swap, Prod.snd_swap] at *; omega

lemma noDraw (g : P → Prop) [DecidablePred g] :
    Cr (fun p => p.1 ≤ 6 ∧ p.2 ≤ 6 → g p) ∨ Cr (fun p => p.1 ≤ 6 ∧ p.2 ≤ 6 → ¬ g p.swap) := by
  let f : P → Bool := fun p => if p.1 ≤ 6 then (if p.2 ≤ 6 then decide (g p) else false) else true
  obtain ⟨b, x, y, z, fx, hx, lx, fy, hy, ly, fz, hz, r1, r2⟩ := yThm 12 f
  have mono : ∀ g₁ g₂ : P → Prop, (∀ p, p.1 ≤ 6 → p.2 ≤ 6 → g₁ p → g₂ p) → Cr g₁ → Cr g₂ := by
    rintro g₁ g₂ h ⟨u, v, gu, gv, a, b, c, d, r⟩
    refine ⟨u, v, h _ (by omega) b gu, h _ (by omega) d gv, a, b, c, d, ReflTransGen.mono ?_ _ _ r⟩
    rintro p q ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h _ h3 h4 h1, h _ h5 h6 h2, h3, h4, h5, h6, h7⟩
  cases b with
  | true =>
    left
    have hg : ∀ p, f p = true → p.1 ≤ 6 → p.2 ≤ 6 := by
      intro p hp h1
      by_contra h2
      simp [f, h1, h2] at hp
    obtain ⟨v, gv, h1, h2, r⟩ := extract (g := fun p => f p = true)
      (fun p q h => ⟨h.1, h.2.1, h.2.2.2.2⟩) hg fx hx hz r2
    refine mono (fun p => f p = true) _ ?_ ⟨x, v, fx, gv, hx, hg _ fx (by omega), h1, h2, r⟩
    intro p a b h _
    simpa [f, a, b] using h
  | false =>
    right
    have hg : ∀ p : P, f p.swap = false → p.1 ≤ 6 → p.2 ≤ 6 := by
      intro p hp h1
      by_contra h2
      simp [f, h2] at hp
    have r3 : ReflTransGen (St 12 f false) y z := by
      refine ReflTransGen.trans ?_ r2
      refine ReflTransGen.mono ?_ _ _ (ReflTransGen.swap _ _ r1)
      rintro p q ⟨a, b, c, d, e⟩
      exact ⟨b, a, d, c, by simp only [A] at *; omega⟩
    have r4 : ReflTransGen (fun p q : P => St 12 f false p.swap q.swap) y.swap z.swap :=
      r3.lift Prod.swap (fun p q h => by simpa [Function.onFun] using h)
    have fy' : f y.swap.swap = false := by simpa using fy
    obtain ⟨v, gv, h1, h2, r⟩ := extract (g := fun p : P => f p.swap = false)
      (fun p q h => ⟨h.1, h.2.1, by simpa using A_swap h.2.2.2.2⟩) hg fy' (by simpa using hy)
      (by simp only [Prod.fst_swap, Prod.snd_swap]; omega) r4
    refine mono (fun p : P => f p.swap = false) _ ?_
      ⟨y.swap, v, fy', gv, by simpa using hy, hg _ fy' (by simp [hy]), h1, h2, r⟩
    intro p a b h _
    simpa [f, a, b] using h

/-! Passing to walks. -/

def W (B : Finset Cell) : Prop := HasShortCrossing B.card B

lemma W_mono {B C : Finset Cell} (h : B ⊆ C) (w : W B) : W C := by
  obtain ⟨u, v, p, h1, h2, h3, h4, h5⟩ := w
  exact ⟨u, v, p, h1, h2, h3, fun x hx => h (h4 x hx), h5.trans (Finset.card_le_card h)⟩

def toC (p : P) : Cell := (Fin.ofNat 7 p.1, Fin.ofNat 7 p.2)

lemma toC_adj {p q : P} (h1 : p.1 ≤ 6) (h2 : p.2 ≤ 6) (h3 : q.1 ≤ 6) (h4 : q.2 ≤ 6)
    (h : A p q) : hexGraph.Adj (toC p) (toC q) := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp only at h1 h2 h3 h4
  have e : ∀ n ≤ 6, n % 7 = n := fun n hn => Nat.mod_eq_of_lt (by omega)
  have ha : hexAdj (toC (a, b)) (toC (c, d)) := by
    simp only [hexAdj, toC, Fin.ofNat, e a h1, e b h2, e c h3, e d h4]
    simp only [A] at h
    omega
  rw [hexGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ha⟩
  intro hh
  rw [hh] at ha
  simp [hexAdj] at ha

lemma W_of_Cr {g : P → Prop} {B : Finset Cell}
    (hB : ∀ p : P, p.1 ≤ 6 → p.2 ≤ 6 → g p → toC p ∈ B) (h : Cr g) : W B := by
  obtain ⟨u, v, gu, gv, a, b, c, d, r⟩ := h
  have key : ∃ w : hexGraph.Walk (toC u) (toC v), ∀ x ∈ w.support, x ∈ B := by
    clear gv c d
    induction r with
    | refl => exact ⟨.nil, by simpa using hB u (by omega) b gu⟩
    | @tail p q _ hpq ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨g1, g2, h1, h2, h3, h4, ha⟩ := hpq
      refine ⟨w.concat (toC_adj h1 h2 h3 h4 ha), ?_⟩
      intro x hx
      rw [SimpleGraph.Walk.support_concat] at hx
      simp only [List.concat_eq_append, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hw x hx
      · exact hB q h3 h4 g2
  obtain ⟨w, hw⟩ := key
  classical
  have hs : ∀ x ∈ w.bypass.support, x ∈ B := fun x hx => hw x (w.support_bypass_subset hx)
  refine ⟨_, _, w.bypass, w.bypass_isPath, by simp [toC, a], by simp [toC, c], hs, ?_⟩
  rw [← List.toFinset_card_of_nodup w.bypass_isPath.support_nodup]
  exact Finset.card_le_card (fun x hx => hs x (by simpa using hx))

/-- a full board has a Blue crossing or the mirrored complement has one -/
lemma full {B C : Finset Cell} (h : ∀ c : Cell, c ∉ B → c.swap ∈ C) : W B ∨ W C := by
  classical
  rcases noDraw (fun p => toC p ∈ B) with h1 | h1
  · exact Or.inl (W_of_Cr (fun p a b hp => hp ⟨a, b⟩) h1)
  · exact Or.inr (W_of_Cr (fun p a b hp => h (toC p.swap) (hp ⟨a, b⟩)) h1)

/-! Strategy stealing. -/

def G : ℕ → Bool → Finset Cell → Finset Cell → Prop
  | 0, _, B, _ => W B
  | k + 1, true, B, R => ∃ c : Cell, c ∉ B ∧ c ∉ R ∧ G k false (insert c B) R
  | k + 1, false, B, R =>
      (∃ c : Cell, c ∉ B ∧ c ∉ R) ∧ ∀ c : Cell, c ∉ B → c ∉ R → G k true B (insert c R)

lemma G_BF (k : ℕ) : ∀ t B R, B.card + (k + cond t 1 0) / 2 ≤ 25 → G k t B R →
    BlueForces 25 k t B R := by
  induction k with
  | zero =>
    intro t B R hc h
    obtain ⟨u, v, p, h1, h2, h3, h4, h5⟩ := h
    have : HasShortCrossing 25 B := ⟨u, v, p, h1, h2, h3, h4, by omega⟩
    cases t <;> exact this
  | succ k ih =>
    intro t B R hc h
    cases t with
    | true =>
      obtain ⟨c, h1, h2, h3⟩ := h
      refine Or.inr ⟨c, h1, h2, ih _ _ _ ?_ h3⟩
      rw [Finset.card_insert_of_notMem h1]
      simp only [cond_true, cond_false] at *; omega
    | false =>
      refine Or.inr ⟨h.1, fun c h1 h2 => ih _ _ _ ?_ (h.2 c h1 h2)⟩
      simp only [cond_true, cond_false] at *; omega

lemma exists_empty {B R : Finset Cell} (h : B.card + R.card < 49) : ∃ c, c ∉ B ∧ c ∉ R := by
  have h1 : (B ∪ R).card < (Finset.univ : Finset Cell).card :=
    lt_of_le_of_lt (Finset.card_union_le _ _) (by simpa using h)
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
  exact ⟨c, by simpa using hc⟩

lemma steal (m : ℕ) : ∀ (B R B' R' : Finset Cell) (x : Cell),
    B.card + R.card + 2 * m = 49 → B'.card + R'.card + 2 * m = 48 →
    (∀ c, c ∈ R ↔ c.swap ∈ B') → (∀ c, c ∈ B ↔ c.swap ∈ R' ∨ c = x) → x ∉ R → x.swap ∉ R' → Disjoint B' R' →
    ¬ G (2 * m + 1) true B' R' → G (2 * m) false B R := by
  induction m with
  | zero =>
    intro B R B' R' x _ _ hR hB hx hx' hd hG
    have hxB : x.swap ∉ B' := fun h => hx ((hR x).2 h)
    have h1 : ¬ W (insert x.swap B') := fun h => hG ⟨x.swap, hxB, hx', h⟩
    refine (full (B := insert x.swap B') (C := B) ?_).resolve_left h1
    intro c hc
    rw [Finset.mem_insert, not_or] at hc
    by_contra hcB
    have hcR : c ∉ R' := fun h => hcB ((hB _).2 (Or.inl (by simpa using h)))
    -- the virtual board has 49 cells
    have hcard : (insert c (insert x.swap (B' ∪ R'))).card ≤ 49 := by
      simpa using Finset.card_le_univ (insert c (insert x.swap (B' ∪ R')))
    rw [Finset.card_insert_of_notMem (by simp [hc.1, hc.2, hcR]),
      Finset.card_insert_of_notMem (by simp [hxB, hx']), Finset.card_union_of_disjoint hd] at hcard
    omega
  | succ m ih =>
    intro B R B' R' x c1 c2 hR hB hx hx' hd hG
    refine ⟨exists_empty (by omega), fun c hcB hcR => ?_⟩
    have hc1 : c.swap ∉ B' := fun h => hcR ((hR c).2 h)
    have hc2 : c.swap ∉ R' := fun h => hcB ((hB c).2 (Or.inl h))
    have hcx : c ≠ x := fun h => hcB ((hB c).2 (Or.inr h))
    have h1 : ¬ G (2 * m + 1 + 1) false (insert c.swap B') R' := fun h => hG ⟨_, hc1, hc2, h⟩
    have h2 : ∃ d, d ∉ insert c.swap B' ∧ d ∉ R' ∧
        ¬ G (2 * m + 1) true (insert c.swap B') (insert d R') := by
      by_contra hh
      push Not at hh
      refine h1 ⟨exists_empty ?_, hh⟩
      rw [Finset.card_insert_of_notMem hc1]; omega
    obtain ⟨d, hd1, hd2, hd3⟩ := h2
    rw [Finset.mem_insert, not_or] at hd1
    have hd' : Disjoint (insert c.swap B') (insert d R') := by
      rw [Finset.disjoint_insert_right, Finset.disjoint_insert_left, Finset.mem_insert, not_or]
      exact ⟨hd1, hc2, hd⟩
    have k1 : (insert c R).card = R.card + 1 := Finset.card_insert_of_notMem hcR
    have k2 : (insert c.swap B').card = B'.card + 1 := Finset.card_insert_of_notMem hc1
    have k3 : (insert d R').card = R'.card + 1 := Finset.card_insert_of_notMem hd2
    have hR2 : ∀ a, a ∈ insert c R ↔ a.swap ∈ insert c.swap B' := by
      intro a
      rw [Finset.mem_insert, Finset.mem_insert, hR, Prod.swap_inj]
    by_cases hdx : d.swap = x
    · obtain ⟨y, hy1, hy2⟩ := exists_empty (B := B) (R := insert c R) (by omega)
      refine ⟨y, hy1, hy2, ih _ _ (insert c.swap B') (insert d R') y ?_ (by omega) hR2 ?_ hy2 ?_ hd' hd3⟩
      · rw [Finset.card_insert_of_notMem hy1]; omega
      · intro a
        rw [Finset.mem_insert, Finset.mem_insert, hB, ← hdx]
        have : a = d.swap ↔ a.swap = d := by
          constructor <;> rintro rfl <;> simp
        rw [this]; tauto
      · rw [Finset.mem_insert, not_or]
        refine ⟨?_, fun h => hy1 ((hB y).2 (Or.inl h))⟩
        rintro rfl
        exact hy1 ((hB y).2 (Or.inr (by simpa using hdx)))
    · have hy1 : d.swap ∉ B := by
        rw [hB, Prod.swap_swap]; tauto
      have hy2 : d.swap ∉ insert c R := by
        rw [hR2, Prod.swap_swap, Finset.mem_insert]; tauto
      refine ⟨d.swap, hy1, hy2, ih _ _ (insert c.swap B') (insert d R') x ?_ (by omega) hR2 ?_ ?_ ?_ hd' hd3⟩
      · rw [Finset.card_insert_of_notMem hy1]; omega
      · intro a
        rw [Finset.mem_insert, Finset.mem_insert, hB]
        have : a = d.swap ↔ a.swap = d := by
          constructor <;> rintro rfl <;> simp
        rw [this]; tauto
      · rw [Finset.mem_insert, not_or]; exact ⟨fun h => hcx h.symm, hx⟩
      · rw [Finset.mem_insert, not_or]; exact ⟨fun h => hdx (by rw [← h]; simp), hx'⟩

lemma upper : BlueWinsCapped 25 := by
  refine G_BF 49 true ∅ ∅ (by simp) ?_
  by_contra h
  refine h ⟨(0, 0), by simp, by simp, ?_⟩
  exact steal 24 _ _ ∅ ∅ (0, 0) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) h

/-! Lower bound: a pairing strategy for Red. -/

def tab : List (List Cell) := [
  [(1, 0), (4, 0), (2, 0), (1, 3), (2, 3), (1, 4), (6, 0)],
  [(0, 0), (2, 1), (3, 0), (0, 3), (0, 5), (1, 5), (6, 1)],
  [(0, 2), (1, 1), (3, 2), (0, 4), (3, 3), (3, 5), (4, 5)],
  [(1, 2), (5, 0), (2, 2), (2, 4), (4, 3), (2, 5), (4, 6)],
  [(0, 1), (5, 1), (5, 2), (3, 4), (6, 3), (2, 6), (3, 6)],
  [(3, 1), (4, 1), (4, 2), (6, 2), (6, 4), (5, 5), (6, 6)],
  [(0, 6), (1, 6), (5, 3), (4, 4), (5, 4), (6, 5), (5, 6)]]

def pr (c : Cell) : Cell := (tab.getD c.1.val []).getD c.2.val (0, 0)

lemma pr_pr : ∀ c, pr (pr c) = c := by decide +kernel

/-- the cell below, and the cell below on the left -/
def dn (a b : Cell) : Prop := b.1.val = a.1.val + 1 ∧ (b.2 = a.2 ∨ a.2.val = b.2.val + 1)

instance : DecidableRel dn := fun a b => by unfold dn; infer_instance

def chk : ℕ → Cell → List Cell → Bool
  | 0, c, acc => acc.any (fun d => pr d == c && d != c)
  | n + 1, c, acc => acc.any (fun d => pr d == c && d != c) ||
      (List.finRange 7).all (fun j =>
        !(decide (j = c.2) || decide (c.2.val = j.val + 1)) ||
          chk n (Fin.ofNat 7 (c.1.val + 1), j) (c :: acc))

lemma chk_all : ∀ j : Fin 7, chk 6 (0, j) [] = true := by decide +kernel

def Safe (B : Finset Cell) : Prop := ∀ c ∈ B, pr c ≠ c → pr c ∉ B

lemma any_false {B : Finset Cell} (hB : Safe B) {c : Cell} {acc : List Cell} (hc : c ∈ B)
    (ha : ∀ d ∈ acc, d ∈ B) : acc.any (fun d => pr d == c && d != c) = false := by
  rw [List.any_eq_false]
  intro d hd h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  exact hB d (ha d hd) (by rw [h.1]; exact h.2.symm) (h.1 ▸ hc)

lemma adj_row {a b : Cell} (h : hexGraph.Adj a b) : b.1.val ≤ a.1.val + 1 ∧
    (b.1.val = a.1.val + 1 → b.2 = a.2 ∨ a.2.val = b.2.val + 1) := by
  rw [hexGraph, SimpleGraph.fromRel_adj] at h
  simp only [hexAdj, Fin.ext_iff] at *
  omega

lemma walk_len {u v : Cell} (p : hexGraph.Walk u v) (hv : v.1 = 6) :
    7 ≤ p.support.length + u.1.val := by
  induction p with
  | nil => simp [hv]
  | cons h p ih =>
    have := ih hv
    have := (adj_row h).1
    simp only [SimpleGraph.Walk.support_cons, List.length_cons]
    omega

lemma walk_chk {B : Finset Cell} (hB : Safe B) {u v : Cell} (p : hexGraph.Walk u v)
    (hv : v.1 = 6) (hp : ∀ x ∈ p.support, x ∈ B) : ∀ (n : ℕ) (acc : List Cell),
    n + u.1.val = 6 → p.support.length ≤ n + 1 → (∀ d ∈ acc, d ∈ B) → chk n u acc = false := by
  induction p with
  | nil =>
    intro n acc h1 h2 ha
    rw [hv] at h1
    obtain rfl : n = 0 := by simpa using h1
    exact any_false hB (hp _ (by simp)) ha
  | @cons a b c h p ih =>
    intro n acc h1 h2 ha
    have l := walk_len p hv
    obtain ⟨r1, r2⟩ := adj_row h
    simp only [SimpleGraph.Walk.support_cons, List.length_cons] at h2
    have hb : b.1.val = a.1.val + 1 := by omega
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have haB : a ∈ B := hp _ (by simp)
    have hi := ih hv (fun x hx => hp x (by simp [hx])) n (a :: acc) (by omega) (by omega)
      (by simpa [haB] using ha)
    have eb : (Fin.ofNat 7 (a.1.val + 1), b.2) = b := by
      ext
      · simp only [Fin.ofNat]; omega
      · rfl
    rw [chk, any_false hB haB ha, Bool.false_or, List.all_eq_false]
    refine ⟨b.2, List.mem_finRange _, ?_⟩
    rw [eb, hi]
    have := r2 hb
    rcases this with h | h <;> simp [h]

lemma safe_no {B : Finset Cell} (hB : Safe B) {l : ℕ} (hl : l ≤ 7) : ¬ HasShortCrossing l B := by
  rintro ⟨u, v, p, _, hu, hv, hp, hlen⟩
  have h := walk_chk hB p hv hp 6 [] (by simp [hu]) (by omega) (by simp)
  have : u = (0, u.2) := by rw [← hu]
  rw [this, chk_all] at h
  cases h

def Inv (B R : Finset Cell) : Prop := ∀ c ∈ B, pr c ≠ c → pr c ∈ R

lemma red_holds {l : ℕ} (hl : l ≤ 7) (k : ℕ) : ∀ B R : Finset Cell, Disjoint B R → Inv B R →
    (¬ BlueForces l k true B R) ∧
    (∀ c, c ∉ B → c ∉ R → ¬ BlueForces l k false (insert c B) R) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro B R hd hI
    have hS : Safe B := fun c hc h hh => Finset.disjoint_left.1 hd hh (hI c hc h)
    have hS' : ∀ c, c ∉ B → c ∉ R → Safe (insert c B) := by
      intro c h1 h2 a ha hne hh
      rw [Finset.mem_insert] at ha hh
      rcases ha with rfl | ha
      · rcases hh with hh | hh
        · exact hne hh
        · exact h2 (by simpa [pr_pr] using hI _ hh (by rw [pr_pr]; exact fun e => hne e.symm))
      · rcases hh with hh | hh
        · exact h2 (hh ▸ hI a ha hne)
        · exact hS a ha hne hh
    cases k with
    | zero => exact ⟨safe_no hS hl, fun c h1 h2 => safe_no (hS' c h1 h2) hl⟩
    | succ k =>
      constructor
      · rintro (h | ⟨c, h1, h2, h3⟩)
        · exact safe_no hS hl h
        · exact (ih k (by omega) B R hd hI).2 c h1 h2 h3
      · intro c h1 h2 h
        rcases h with h | ⟨⟨e, he1, he2⟩, h⟩
        · exact safe_no (hS' c h1 h2) hl h
        · have go : ∀ r, r ∉ insert c B → r ∉ R → (pr c ≠ c → pr c ∈ insert r R) → False := by
            intro r hr1 hr2 hr3
            refine (ih k (by omega) (insert c B) (insert r R) ?_ ?_).1 (h r hr1 hr2)
            · rw [Finset.disjoint_insert_right, Finset.disjoint_insert_left]
              exact ⟨hr1, h2, hd⟩
            · intro a ha hne
              rw [Finset.mem_insert] at ha
              rcases ha with rfl | ha
              · exact hr3 hne
              · exact Finset.mem_insert_of_mem (hI a ha hne)
          by_cases h4 : pr c ≠ c ∧ pr c ∉ R
          · exact go (pr c) (hS' c h1 h2 c (Finset.mem_insert_self _ _) h4.1) h4.2
              (fun _ => Finset.mem_insert_self _ _)
          · refine go e he1 he2 (fun h5 => Finset.mem_insert_of_mem ?_)
            by_contra h6
            exact h4 ⟨h5, h6⟩

lemma result : 8 ≤ lambdaSeven ∧ lambdaSeven ≤ 25 := by
  have hu : 25 ∈ {l : ℕ | BlueWinsCapped l} := upper
  refine ⟨?_, Nat.sInf_le hu⟩
  refine le_csInf ⟨_, hu⟩ (fun l hl => ?_)
  by_contra h
  exact (red_holds (l := l) (by omega) 49 ∅ ∅ (by simp) (by simp [Inv])).1 hl

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_campbell_hex_seven_shortest_winning_path.main :=
  OMA_H_O.result

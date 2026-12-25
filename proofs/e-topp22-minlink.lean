import OMAStatements.S_e_topp22_minlink
import Mathlib

namespace OMA_H_O
open OMA.S_e_topp22_minlink

lemma vis_symm {D : Set Pt} {p q : Pt} (h : Visible D p q) : Visible D q p := by
  rintro r ⟨t, h0, h1, hx, hy⟩
  exact h ⟨1 - t, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩

lemma vis_right {D : Set Pt} {p q : Pt} (h : Visible D p q) : q ∈ D :=
  h ⟨1, by norm_num, by norm_num, by ring, by ring⟩

lemma vis_self {D : Set Pt} {p : Pt} (h : p ∈ D) : Visible D p p := by
  rintro r ⟨t, h0, h1, hx, hy⟩
  have : r = p := Prod.ext (by rw [hx]; ring) (by rw [hy]; ring)
  rw [this]; exact h

lemma path_right {D : Set Pt} {s : Pt} : ∀ {k : ℕ} {t : Pt}, HasLinkPath D k s t → t ∈ D
  | 0, _, h => h.1 ▸ h.2
  | _ + 1, _, ⟨_, _, h⟩ => vis_right h

lemma path_succ {D : Set Pt} {s t : Pt} {k : ℕ} (h : HasLinkPath D k s t) :
    HasLinkPath D (k + 1) s t := ⟨t, h, vis_self (path_right h)⟩

lemma path_mono {D : Set Pt} {s t : Pt} {k l : ℕ} (hkl : k ≤ l) (h : HasLinkPath D k s t) :
    HasLinkPath D l s t := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact path_succ ih

lemma path_one {D : Set Pt} {s t : Pt} (h : Visible D s t) : HasLinkPath D 1 s t :=
  ⟨s, ⟨rfl, vis_right (vis_symm h)⟩, h⟩

lemma path_app {D : Set Pt} {s t : Pt} {a : ℕ} (h : HasLinkPath D a s t) :
    ∀ (b : ℕ) (u : Pt), HasLinkPath D b t u → HasLinkPath D (a + b) s u
  | 0, u, h' => by
      have e : t = u := h'.1
      subst e; exact h
  | b + 1, u, ⟨w, h1, h2⟩ => ⟨w, path_app h b w h1, h2⟩

lemma path_symm {D : Set Pt} {s : Pt} :
    ∀ (k : ℕ) (t : Pt), HasLinkPath D k s t → HasLinkPath D k t s
  | 0, t, h => by
      have e : s = t := h.1
      subst e; exact h
  | k + 1, t, ⟨w, h1, h2⟩ => by
      have := path_app (path_one (vis_symm h2)) k s (path_symm k w h1)
      rwa [Nat.add_comm] at this

lemma ld_le {D : Set Pt} {s t : Pt} {k : ℕ} (h : HasLinkPath D k s t) :
    linkDist D s t ≤ (k : ENat) := sInf_le ⟨k, rfl, h⟩

lemma ld_iff {D : Set Pt} {s t : Pt} {k : ℕ} :
    linkDist D s t ≤ (k : ENat) ↔ HasLinkPath D k s t := by
  refine ⟨fun h => ?_, ld_le⟩
  by_contra hn
  have h2 : ((k + 1 : ℕ) : ENat) ≤ linkDist D s t := by
    refine le_sInf ?_
    rintro _ ⟨m, rfl, hm⟩
    rw [Nat.cast_le]
    by_contra hc
    exact hn (path_mono (by omega) hm)
  have h3 := h2.trans h
  rw [Nat.cast_le] at h3
  omega

lemma ld_mono {D D' : Set Pt} {s t s' t' : Pt}
    (h : ∀ k, HasLinkPath D k s t → HasLinkPath D' k s' t') :
    linkDist D' s' t' ≤ linkDist D s t := by
  refine le_sInf ?_
  rintro _ ⟨m, rfl, hm⟩
  exact ld_le (h m hm)

lemma path_sub {D D' : Set Pt} (hD : D ⊆ D') {s : Pt} :
    ∀ (k : ℕ) (t : Pt), HasLinkPath D k s t → HasLinkPath D' k s t
  | 0, _, h => ⟨h.1, hD h.2⟩
  | k + 1, _, ⟨w, h1, h2⟩ => ⟨w, path_sub hD k w h1, h2.trans hD⟩

lemma reg_iff {D : Set Pt} {s : Pt} :
    ∀ (k : ℕ) (t : Pt), t ∈ visRegion D s k ↔ HasLinkPath D k s t
  | 0, t => ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩
  | k + 1, t => ⟨fun ⟨w, h1, h2⟩ => ⟨w, (reg_iff k w).1 h1, h2⟩,
      fun ⟨w, h1, h2⟩ => ⟨w, (reg_iff k w).2 h1, h2⟩⟩

lemma walk {n : ℕ} {D : Set Pt} {V : Fin n → Pt} {i : Fin n} :
    ∀ (k : ℕ) (j : Fin n), VisGraphWalk D V k i j → HasLinkPath D k (V i) (V j)
  | 0, j, h => ⟨congrArg V h.1, h.2⟩
  | k + 1, j, ⟨r, h1, h2⟩ => ⟨V r, walk k r h1, h2⟩

lemma cross {k : ℕ} {p q : Pt} (h : Visible (combDomain k) p q) (c : ℝ)
    (h1 : p.1 < c) (h2 : c ≤ q.1) :
    (c, p.2 + (c - p.1) * ((q.2 - p.2) / (q.1 - p.1))) ∈ combDomain k := by
  have hd : 0 < q.1 - p.1 := by linarith
  refine h ⟨(c - p.1) / (q.1 - p.1), div_nonneg (by linarith) hd.le,
    (div_le_one hd).2 (by linarith), ?_, ?_⟩
  · dsimp only
    field_simp
    ring
  · dsimp only
    field_simp
    ring

lemma lower {k : ℕ} : ∀ (m : ℕ) (t : Pt), HasLinkPath (combDomain k) m (0, 0) t →
    k ≤ 2 * m ∨ t.1 < 2 * m + 1
  | 0, t, h => by
      right
      have e : ((0, 0) : Pt) = t := h.1
      rw [← e]; norm_num
  | m + 1, t, ⟨w, h1, h2⟩ => by
      by_cases hk : k ≤ 2 * (m + 1)
      · exact Or.inl hk
      right
      by_contra hc
      push_cast at hc
      have hw := (lower m w h1).resolve_left (by omega)
      have a := (cross h2 (2 * m + 1) (by linarith) (by linarith) (2 * m) (by omega)
        (by push_cast; ring)).1 ⟨m, by ring⟩
      have b := (cross h2 (2 * m + 2) (by linarith) (by linarith) (2 * m + 1) (by omega)
        (by push_cast; ring)).2 ⟨m, by ring⟩
      have c := (cross h2 (2 * m + 3) (by linarith) (by linarith) (2 * m + 2) (by omega)
        (by push_cast; ring)).1 ⟨m + 1, by ring⟩
      dsimp only at a b c
      generalize (t.2 - w.2) / (t.1 - w.1) = z at a b c
      nlinarith

lemma lower' {k m : ℕ} (h : HasLinkPath (combDomain k) m (0, 0) ((k + 1 : ℝ), 0)) :
    k ≤ 2 * m := by
  rcases lower m _ h with h | h
  · exact h
  · dsimp only at h
    have : (k : ℝ) < ((2 * m : ℕ) : ℝ) := by push_cast; linarith
    exact (Nat.cast_lt.1 this).le

lemma strip {k a : ℕ} {p q : Pt} (hp : p ∈ combDomain k) (hq : q ∈ combDomain k)
    (h1 : p.1 = a) (h2 : q.1 = a + 1) : Visible (combDomain k) p q := by
  rintro r ⟨t, h0, ht, hx, hy⟩
  by_cases e0 : t = 0
  · have : r = p := Prod.ext (by rw [hx, e0]; ring) (by rw [hy, e0]; ring)
    rw [this]; exact hp
  by_cases e1 : t = 1
  · have : r = q := Prod.ext (by rw [hx, e1]; ring) (by rw [hy, e1]; ring)
    rw [this]; exact hq
  have h0' : 0 < t := lt_of_le_of_ne h0 (Ne.symm e0)
  have h1' : t < 1 := lt_of_le_of_ne ht e1
  intro j _ hj
  exfalso
  have hr : r.1 = a + t := by rw [hx, h1, h2]; ring
  have l1 : (a : ℝ) < ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
  have l2 : ((j + 1 : ℕ) : ℝ) < ((a + 1 : ℕ) : ℝ) := by push_cast; linarith
  rw [Nat.cast_lt] at l1 l2
  omega

lemma upper (k : ℕ) : ∀ i : ℕ, ∃ y : ℝ, HasLinkPath (combDomain k) i (0, 0) ((i : ℝ), y)
  | 0 => ⟨0, by simp, fun j _ hj => by
      exfalso
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      dsimp only at hj
      linarith⟩
  | i + 1 => by
      obtain ⟨y, hy⟩ := upper k i
      have key : ∃ z : ℝ, (((i + 1 : ℕ) : ℝ), z) ∈ combDomain k := by
        rcases Nat.even_or_odd i with hi | hi
        · refine ⟨2, fun j _ hj => ?_⟩
          have e : i = j := by
            dsimp only at hj; push_cast at hj
            exact_mod_cast (add_right_cancel hj)
          subst e
          exact ⟨fun _ => by norm_num, fun ho => absurd hi (Nat.not_even_iff_odd.2 ho)⟩
        · refine ⟨-1, fun j _ hj => ?_⟩
          have e : i = j := by
            dsimp only at hj; push_cast at hj
            exact_mod_cast (add_right_cancel hj)
          subst e
          exact ⟨fun ho => absurd ho (Nat.not_even_iff_odd.2 hi), fun _ => by norm_num⟩
      obtain ⟨z, hz⟩ := key
      exact ⟨z, _, hy, strip (path_right hy) hz rfl (by push_cast; rfl)⟩

lemma upper' (k : ℕ) : HasLinkPath (combDomain k) (k + 1) (0, 0) ((k + 1 : ℝ), 0) := by
  obtain ⟨y, hy⟩ := upper k k
  refine ⟨_, hy, strip (path_right hy) ?_ rfl rfl⟩
  intro j hj h
  exfalso
  have : (k : ℝ) = j := add_right_cancel h
  rw [Nat.cast_inj] at this
  omega

end OMA_H_O

open OMA.S_e_topp22_minlink OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_e_topp22_minlink.main := by
  refine ⟨fun D p q => ⟨vis_symm, vis_symm⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro D s hs
    have h : linkDist D s s ≤ ((0 : ℕ) : ENat) := ld_le ⟨rfl, hs⟩
    exact le_antisymm (by simpa using h) bot_le
  · intro D s t
    exact le_antisymm (ld_mono fun k => path_symm k s) (ld_mono fun k => path_symm k t)
  · intro D s t u
    rcases eq_or_ne (linkDist D s t) ⊤ with h | h
    · rw [h, top_add]; exact le_top
    rcases eq_or_ne (linkDist D t u) ⊤ with h' | h'
    · rw [h', add_top]; exact le_top
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 h
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 h'
    rw [← ha, ← hb, ← Nat.cast_add]
    exact ld_le (path_app (ld_iff.1 ha.ge) b u (ld_iff.1 hb.ge))
  · intro D₁ D₂ s t h
    exact ld_mono fun k => path_sub h k t
  · intro D
    constructor
    · intro h s hs t ht
      exact_mod_cast ld_le (path_one (h s hs t ht))
    · intro h s hs t ht
      have h1 : linkDist D s t ≤ ((1 : ℕ) : ENat) := by exact_mod_cast h s hs t ht
      obtain ⟨w, ⟨e, _⟩, h2⟩ := ld_iff.1 h1
      rw [e]; exact h2
  · intro D c hc h s hs t ht
    have h2 : HasLinkPath D 2 s t := ⟨c, path_one (vis_symm (h s hs)), h t ht⟩
    exact_mod_cast ld_le h2
  · intro D s t k
    exact ⟨reg_iff k t, fun x hx => (reg_iff (k+1) x).2 (path_succ ((reg_iff k x).1 hx)),
      ld_iff.trans (reg_iff k t).symm⟩
  · intro n k D V i j h
    exact ld_le (walk k j h)
  · intro k
    refine ⟨fun m => lower', upper' k, ?_, ld_le (upper' k)⟩
    refine le_sInf ?_
    rintro _ ⟨m, rfl, hm⟩
    have := lower' hm
    rw [Nat.cast_le]
    omega

import OMAStatements.S_opg_generalized_path_connectedness_in_proximity_spaces_c2
import Mathlib

namespace OMA.P_opg_gpc_c2

open OMA.S_opg_generalized_path_connectedness_in_proximity_spaces_c2

/-- Lexicographic comparison helper. -/
lemma lexle {α β : Type*} [LinearOrder α] [LinearOrder β] (u v : α) (s t : β) (h1 : u ≤ v)
    (h2 : u = v → s ≤ t) : toLex (u, s) ≤ toLex (v, t) := by
  rcases h1.lt_or_eq with h | h
  · exact Prod.Lex.toLex_le_toLex.2 (Or.inl h)
  · exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨h, h2 h⟩)

lemma lexlt {α β : Type} [LinearOrder α] [LinearOrder β] (u v : α) (s t : β) (h1 : u < v) :
    toLex (u, s) < toLex (v, t) :=
  Prod.Lex.toLex_lt_toLex.2 (Or.inl h1)

/-- Facts about a cut of `P` for the order pulled back along an injective map. -/
lemma cut_facts {A L : Type} [LinearOrder L] (κ : A → L) (hκ : Function.Injective κ)
    (P X Y : Set A) (hX : X.Nonempty) (hXY : X ∪ Y = P)
    (hlt : ∀ x ∈ X, ∀ y ∈ Y, κ x ≤ κ y ∧ x ≠ y) :
    (∀ a ∈ P, (∀ p ∈ P, κ a ≤ κ p) → a ∈ X) ∧
    (∀ c ∈ P, ∀ e ∈ X, κ c < κ e → c ∈ X) := by
  refine ⟨fun a ha hmin => ?_, fun c hc e he hce => ?_⟩
  · rw [← hXY] at ha
    rcases ha with ha | ha
    · exact ha
    · obtain ⟨x, hx⟩ := hX
      have hxP : x ∈ P := hXY ▸ Or.inl hx
      have h1 := hlt x hx a ha
      exact absurd (hκ (le_antisymm h1.1 (hmin x hxP))) h1.2
  · rw [← hXY] at hc
    rcases hc with hc | hc
    · exact hc
    · exact absurd (hlt e he c hc).1 (not_le.2 hce)

lemma ivt {A : Type} (X Y : Set A) (g : ℕ → A) :
    ∀ N : ℕ, g 0 ∈ X → g (N + 1) ∈ Y → (∀ k, k ≤ N + 1 → g k ∈ X ∨ g k ∈ Y) →
      ∃ k, g k ∈ X ∧ g (k + 1) ∈ Y := by
  intro N
  induction N with
  | zero => intro h0 h1 _; exact ⟨0, h0, h1⟩
  | succ n ih =>
    intro h0 h1 hall
    rcases hall (n + 1) (by omega) with h | h
    · exact ⟨n + 1, h, h1⟩
    · exact ih h0 h (fun k hk => hall k (by omega))

lemma grid_dist (x0 s d : ℝ) (k : ℕ) :
    dist ((x0 + (k : ℝ) * d, s) : ℝ × ℝ) (x0 + ((k + 1 : ℕ) : ℝ) * d, s) = |d| := by
  rw [Prod.dist_eq, dist_self, Real.dist_eq]
  push_cast
  rw [max_eq_left (abs_nonneg _), show x0 + k * d - (x0 + (k + 1) * d) = -d by ring, abs_neg]

lemma small (C ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, C / ((N : ℝ) + 1) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  refine ⟨N, ?_⟩
  have hM : (0 : ℝ) < N + 1 := by positivity
  rw [div_lt_iff₀ hM]
  rw [div_lt_iff₀ hε] at hN
  nlinarith

/-- The metric proximity of the plane. -/
def dl (X Y : Set (ℝ × ℝ)) : Prop := ∀ ε > 0, ∃ x ∈ X, ∃ y ∈ Y, dist x y < ε

lemma grid_near (P X Y : Set (ℝ × ℝ)) (hXY : X ∪ Y = P) (x0 s D : ℝ)
    (hmem : ∀ N : ℕ, ∀ k : ℕ, k ≤ N + 1 → ((x0 + (k : ℝ) * (D / ((N : ℝ) + 1)), s) : ℝ × ℝ) ∈ P)
    (h0 : ((x0, s) : ℝ × ℝ) ∈ X) (h1 : ((x0 + D, s) : ℝ × ℝ) ∈ Y) : dl X Y := by
  intro ε hε
  obtain ⟨N, hN⟩ := small |D| ε hε
  set d := D / ((N : ℝ) + 1)
  let g : ℕ → ℝ × ℝ := fun k => (x0 + (k : ℝ) * d, s)
  have hg0 : g 0 ∈ X := by simpa [g] using h0
  have hgN : g (N + 1) ∈ Y := by
    have hM : ((N : ℝ) + 1) ≠ 0 := by positivity
    have e : g (N + 1) = (x0 + D, s) := by
      show ((x0 + ((N + 1 : ℕ) : ℝ) * (D / ((N : ℝ) + 1)), s) : ℝ × ℝ) = _
      congr 1
      push_cast
      field_simp
    rw [e]; exact h1
  have hall : ∀ k, k ≤ N + 1 → g k ∈ X ∨ g k ∈ Y := fun k hk => by
    have := hmem N k hk
    rw [← hXY] at this
    exact this
  obtain ⟨k, hkX, hkY⟩ := ivt X Y g N hg0 hgN hall
  refine ⟨g k, hkX, g (k + 1), hkY, ?_⟩
  rw [grid_dist]
  have hM : (0 : ℝ) < N + 1 := by positivity
  simp only [d, abs_div, abs_of_pos hM]
  exact hN

lemma dl_prox : IsProximity dl := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y h ε hε
    obtain ⟨x, hx, y, hy, hd⟩ := h ε hε
    exact ⟨y, hy, x, hx, by rw [dist_comm]; exact hd⟩
  · intro X Y h
    obtain ⟨x, hx, _⟩ := h 1 one_pos
    exact ⟨x, hx⟩
  · rintro X Y ⟨z, hzX, hzY⟩ ε hε
    exact ⟨z, hzX, z, hzY, by rw [dist_self]; exact hε⟩
  · intro X Y Z
    constructor
    · intro h
      by_contra hc
      rw [not_or] at hc
      obtain ⟨h1, h2⟩ := hc
      simp only [dl, not_forall, not_exists] at h1 h2
      obtain ⟨ε1, hε1, H1⟩ := h1
      obtain ⟨ε2, hε2, H2⟩ := h2
      obtain ⟨x, hx, y, hy, hd⟩ := h (min ε1 ε2) (lt_min hε1 hε2)
      rcases hy with hy | hy
      · exact H1 x ⟨hx, y, hy, lt_of_lt_of_le hd (min_le_left _ _)⟩
      · exact H2 x ⟨hx, y, hy, lt_of_lt_of_le hd (min_le_right _ _)⟩
    · rintro (h | h) ε hε
      · obtain ⟨x, hx, y, hy, hd⟩ := h ε hε
        exact ⟨x, hx, y, Or.inl hy, hd⟩
      · obtain ⟨x, hx, y, hy, hd⟩ := h ε hε
        exact ⟨x, hx, y, Or.inr hy, hd⟩
  · intro X Y h
    by_contra hc
    simp only [dl, not_forall, not_exists] at hc
    obtain ⟨r, hr, H⟩ := hc
    let E : Set (ℝ × ℝ) := {z | ∃ y ∈ Y, dist z y < r / 2}
    rcases h E with h1 | h1
    · obtain ⟨x, hx, e, ⟨y, hy, hey⟩, hxe⟩ := h1 (r / 2) (by positivity)
      have := dist_triangle x e y
      exact H x ⟨hx, y, hy, by linarith⟩
    · obtain ⟨y, hy, z, hz, hyz⟩ := h1 (r / 2) (by positivity)
      exact hz ⟨y, hy, by rw [dist_comm]; exact hyz⟩

lemma dl_sep : IsSeparated dl := by
  intro x y h
  by_contra hne
  obtain ⟨x', hx', y', hy', hd⟩ := h (dist x y) (dist_pos.2 hne)
  rw [Set.mem_singleton_iff] at hx' hy'
  subst hx' hy'
  exact lt_irrefl _ hd

/-- The two parallel lines `y = 0` and `y = 1`. -/
def U0 : Set (ℝ × ℝ) := {p | p.2 = 0 ∨ p.2 = 1}

lemma not_conn : ¬ ConnectedRegarding dl U0 := by
  intro h
  have := h {p | p.2 = 0} {p | p.2 = 1} ⟨(0, 0), rfl⟩ ⟨(0, 1), rfl⟩ (Set.ext fun p => Iff.rfl)
  obtain ⟨x, hx, y, hy, hd⟩ := this 1 one_pos
  have h2 : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  rw [Real.dist_eq] at h2
  simp only [Set.mem_setOf_eq] at hx hy
  rw [hx, hy] at h2
  norm_num at h2
  linarith

lemma path_same (a1 b1 s : ℝ) (hs : s = 0 ∨ s = 1) (hne : a1 ≠ b1) :
    ∃ (P : Set (ℝ × ℝ)) (le : ℝ × ℝ → ℝ × ℝ → Prop),
    P ⊆ U0 ∧
    (∀ x ∈ P, le x x) ∧
    (∀ x ∈ P, ∀ y ∈ P, le x y → le y x → x = y) ∧
    (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, le x y → le y z → le x z) ∧
    (∀ x ∈ P, ∀ y ∈ P, le x y ∨ le y x) ∧
    (a1, s) ∈ P ∧ (b1, s) ∈ P ∧ (∀ p ∈ P, le (a1, s) p ∧ le p (b1, s)) ∧
    ∀ X Y : Set (ℝ × ℝ), X.Nonempty → Y.Nonempty → X ∪ Y = P →
      (∀ x ∈ X, ∀ y ∈ Y, le x y ∧ x ≠ y) → dl X Y := by
  set D := b1 - a1 with hD
  have hD0 : D ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  let key : ℝ × ℝ → ℝ := fun x => (x.1 - a1) * D
  let κ : ℝ × ℝ → ℝ ×ₗ ℝ := fun x => toLex (key x, x.2)
  have hκ : Function.Injective κ := by
    intro x y hxy
    simp only [κ, toLex_inj, Prod.mk.injEq, key] at hxy
    obtain ⟨h1, h2⟩ := hxy
    have := mul_right_cancel₀ hD0 h1
    exact Prod.ext (by linarith) h2
  let P : Set (ℝ × ℝ) := {x | x.2 = s ∧ 0 ≤ key x ∧ key x ≤ D * D}
  have hkeya : key (a1, s) = 0 := by simp [key]
  have hkeyb : key (b1, s) = D * D := by simp [key, hD]
  refine ⟨P, fun x y => κ x ≤ κ y, ?_, fun x _ => le_rfl,
    fun x _ y _ h1 h2 => hκ (le_antisymm h1 h2), fun x _ y _ z _ h1 h2 => h1.trans h2,
    fun x _ y _ => le_total _ _, ?_, ?_, ?_, ?_⟩
  · intro x hx
    show x.2 = 0 ∨ x.2 = 1
    rw [hx.1]; exact hs
  · exact ⟨rfl, hkeya.ge, by rw [hkeya]; exact mul_self_nonneg D⟩
  · exact ⟨rfl, by rw [hkeyb]; exact mul_self_nonneg D, hkeyb.le⟩
  · intro p hp
    refine ⟨lexle _ _ _ _ (by rw [hkeya]; exact hp.2.1) (fun _ => hp.1.ge),
      lexle _ _ _ _ (by rw [hkeyb]; exact hp.2.2) (fun _ => hp.1.le)⟩
  · intro X Y hX hY hXY hlt
    have hc := cut_facts κ hκ P X Y hX hXY hlt
    have haX : ((a1, s) : ℝ × ℝ) ∈ X := hc.1 _ ⟨rfl, hkeya.ge, by rw [hkeya]; exact mul_self_nonneg D⟩
      (fun p hp => lexle _ _ _ _ (by rw [hkeya]; exact hp.2.1) (fun _ => hp.1.ge))
    have hbY : ((b1, s) : ℝ × ℝ) ∈ Y := by
      have hbP : ((b1, s) : ℝ × ℝ) ∈ P := ⟨rfl, by rw [hkeyb]; exact mul_self_nonneg D, hkeyb.le⟩
      rw [← hXY] at hbP
      rcases hbP with hb | hb
      · exfalso
        obtain ⟨y, hy⟩ := hY
        have hyP : y ∈ P := hXY ▸ Or.inr hy
        have h1 := hlt _ hb y hy
        exact h1.2 (hκ (le_antisymm h1.1
          (lexle _ _ _ _ (by rw [hkeyb]; exact hyP.2.2) (fun _ => hyP.1.le))))
      · exact hb
    refine grid_near P X Y hXY a1 s D ?_ haX (by rw [hD, add_sub_cancel]; exact hbY)
    intro N k hk
    have hM : (0 : ℝ) < N + 1 := by positivity
    have hkM : (k : ℝ) ≤ N + 1 := by exact_mod_cast hk
    have hkey : key (a1 + (k : ℝ) * (D / ((N : ℝ) + 1)), s) = (k / ((N : ℝ) + 1)) * (D * D) := by
      simp only [key]; ring
    refine ⟨rfl, ?_, ?_⟩
    · rw [hkey]; exact mul_nonneg (by positivity) (mul_self_nonneg D)
    · rw [hkey]
      exact mul_le_of_le_one_left (mul_self_nonneg D) (div_le_one_of_le₀ hkM hM.le)

lemma path_diff (a1 a2 b1 b2 : ℝ) (ha : a2 = 0 ∨ a2 = 1) (hb : b2 = 0 ∨ b2 = 1) (hne : a2 ≠ b2) :
    ∃ (P : Set (ℝ × ℝ)) (le : ℝ × ℝ → ℝ × ℝ → Prop),
    P ⊆ U0 ∧
    (∀ x ∈ P, le x x) ∧
    (∀ x ∈ P, ∀ y ∈ P, le x y → le y x → x = y) ∧
    (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, le x y → le y z → le x z) ∧
    (∀ x ∈ P, ∀ y ∈ P, le x y ∨ le y x) ∧
    (a1, a2) ∈ P ∧ (b1, b2) ∈ P ∧ (∀ p ∈ P, le (a1, a2) p ∧ le p (b1, b2)) ∧
    ∀ X Y : Set (ℝ × ℝ), X.Nonempty → Y.Nonempty → X ∪ Y = P →
      (∀ x ∈ X, ∀ y ∈ Y, le x y ∧ x ≠ y) → dl X Y := by
  let key : ℝ × ℝ → ℝ := fun x => if x.2 = a2 then x.1 - a1 else x.1 - b1 + 3
  let κ : ℝ × ℝ → ℝ ×ₗ ℝ := fun x => toLex (key x, x.2)
  have hκ : Function.Injective κ := by
    intro x y hxy
    simp only [κ, toLex_inj, Prod.mk.injEq, key] at hxy
    obtain ⟨h1, h2⟩ := hxy
    rw [h2] at h1
    refine Prod.ext ?_ h2
    split_ifs at h1 <;> linarith
  have hka : ∀ t : ℝ, key (t, a2) = t - a1 := fun t => by simp [key]
  have hkb : ∀ t : ℝ, key (t, b2) = t - b1 + 3 := fun t => by simp [key, Ne.symm hne]
  let P : Set (ℝ × ℝ) := {x | (x.2 = a2 ∧ 0 ≤ x.1 - a1 ∧ x.1 - a1 ≤ 2) ∨
    (x.2 = b2 ∧ 1 ≤ x.1 - b1 + 3 ∧ x.1 - b1 + 3 ≤ 3)}
  have hPkey : ∀ p ∈ P, (p.2 = a2 ∧ 0 ≤ key p ∧ key p ≤ 2) ∨ (p.2 = b2 ∧ 1 ≤ key p ∧ key p ≤ 3) := by
    rintro ⟨p1, p2⟩ (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩)
    · left; simp only at h; subst h; rw [hka]; exact ⟨rfl, h1, h2⟩
    · right; simp only at h; subst h; rw [hkb]; exact ⟨rfl, h1, h2⟩
  have haP : ((a1, a2) : ℝ × ℝ) ∈ P := Or.inl ⟨rfl, by simp, by simp⟩
  have hbP : ((b1, b2) : ℝ × ℝ) ∈ P := Or.inr ⟨rfl, by norm_num, by norm_num⟩
  have hmin : ∀ p ∈ P, κ (a1, a2) ≤ κ p := by
    intro p hp
    refine lexle _ _ _ _ ?_ ?_
    · rw [hka, sub_self]
      rcases hPkey p hp with h | h
      · exact h.2.1
      · linarith [h.2.1]
    · intro he
      rw [hka, sub_self] at he
      rcases hPkey p hp with h | h
      · exact h.1.ge
      · linarith [h.2.1]
  have hmax : ∀ p ∈ P, κ p ≤ κ (b1, b2) := by
    intro p hp
    refine lexle _ _ _ _ ?_ ?_
    · rw [hkb, sub_self, zero_add]
      rcases hPkey p hp with h | h
      · linarith [h.2.2]
      · exact h.2.2
    · intro he
      rw [hkb, sub_self, zero_add] at he
      rcases hPkey p hp with h | h
      · linarith [h.2.2]
      · exact h.1.le
  refine ⟨P, fun x y => κ x ≤ κ y, ?_, fun x _ => le_rfl,
    fun x _ y _ h1 h2 => hκ (le_antisymm h1 h2), fun x _ y _ z _ h1 h2 => h1.trans h2,
    fun x _ y _ => le_total _ _, haP, hbP, fun p hp => ⟨hmin p hp, hmax p hp⟩, ?_⟩
  · rintro x (⟨h, _⟩ | ⟨h, _⟩)
    · show x.2 = 0 ∨ x.2 = 1
      rw [h]; exact ha
    · show x.2 = 0 ∨ x.2 = 1
      rw [h]; exact hb
  · intro X Y hX hY hXY hlt
    have hc := cut_facts κ hκ P X Y hX hXY hlt
    have haX : ((a1, a2) : ℝ × ℝ) ∈ X := hc.1 _ haP hmin
    have hbY : ((b1, b2) : ℝ × ℝ) ∈ Y := by
      have hb' := hbP
      rw [← hXY] at hb'
      rcases hb' with hb' | hb'
      · exfalso
        obtain ⟨y, hy⟩ := hY
        have hyP : y ∈ P := hXY ▸ Or.inr hy
        have h1 := hlt _ hb' y hy
        exact h1.2 (hκ (le_antisymm h1.1 (hmax y hyP)))
      · exact hb'
    have heP : ((a1 + 2, a2) : ℝ × ℝ) ∈ P := Or.inl ⟨rfl, by norm_num, by norm_num⟩
    have hcP : ((b1 - 2, b2) : ℝ × ℝ) ∈ P := Or.inr ⟨rfl, by norm_num, by norm_num⟩
    have he' := heP
    rw [← hXY] at he'
    rcases he' with he | he
    · have hcX : ((b1 - 2, b2) : ℝ × ℝ) ∈ X := hc.2 _ hcP _ he
        (lexlt _ _ _ _ (by rw [hka, hkb]; norm_num))
      refine grid_near P X Y hXY (b1 - 2) b2 2 ?_ hcX (by rw [sub_add_cancel]; exact hbY)
      intro N k hk
      have hM : (0 : ℝ) < N + 1 := by positivity
      have hkM : (k : ℝ) ≤ N + 1 := by exact_mod_cast hk
      have h01 : (k : ℝ) * (2 / ((N : ℝ) + 1)) ≤ 2 := by
        rw [mul_div_assoc', div_le_iff₀ hM]; nlinarith
      refine Or.inr ⟨rfl, ?_, ?_⟩
      · have : 0 ≤ (k : ℝ) * (2 / ((N : ℝ) + 1)) := by positivity
        simp only; linarith
      · simp only; linarith
    · refine grid_near P X Y hXY a1 a2 2 ?_ haX he
      intro N k hk
      have hM : (0 : ℝ) < N + 1 := by positivity
      have hkM : (k : ℝ) ≤ N + 1 := by exact_mod_cast hk
      have h01 : (k : ℝ) * (2 / ((N : ℝ) + 1)) ≤ 2 := by
        rw [mul_div_assoc', div_le_iff₀ hM]; nlinarith
      refine Or.inl ⟨rfl, ?_, ?_⟩
      · have : 0 ≤ (k : ℝ) * (2 / ((N : ℝ) + 1)) := by positivity
        simp only; linarith
      · simp only; linarith

lemma path_U0 : OrderedPathCondition dl U0 := by
  rintro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb
  change a2 = 0 ∨ a2 = 1 at ha
  change b2 = 0 ∨ b2 = 1 at hb
  by_cases h2 : a2 = b2
  · subst h2
    by_cases h1 : a1 = b1
    · subst h1
      refine ⟨{(a1, a2)}, fun x y => x = y, ?_, fun x _ => rfl, fun x _ y _ h _ => h,
        fun x _ y _ z _ h1 h2 => h1.trans h2, ?_, rfl, rfl, ?_, ?_⟩
      · intro x hx
        rw [Set.mem_singleton_iff] at hx
        rw [hx]; exact ha
      · intro x hx y hy
        rw [Set.mem_singleton_iff] at hx hy
        left; rw [hx, hy]
      · intro p hp
        rw [Set.mem_singleton_iff] at hp
        exact ⟨hp.symm, hp⟩
      · intro X Y hX hY hXY hlt
        exfalso
        obtain ⟨x, hx⟩ := hX
        obtain ⟨y, hy⟩ := hY
        have hx' : x ∈ ({(a1, a2)} : Set (ℝ × ℝ)) := hXY ▸ Or.inl hx
        have hy' : y ∈ ({(a1, a2)} : Set (ℝ × ℝ)) := hXY ▸ Or.inr hy
        rw [Set.mem_singleton_iff] at hx' hy'
        exact (hlt x hx y hy).2 (hx'.trans hy'.symm)
    · exact path_same a1 b1 a2 ha h1
  · exact path_diff a1 a2 b1 b2 ha hb h2

lemma part1 (A : Type) (δ : Set A → Set A → Prop) (U : Set A) (h : ConnectedRegarding δ U) :
    OrderedPathCondition δ U := by
  classical
  intro a ha b hb
  by_cases hab : a = b
  · subst hab
    refine ⟨{a}, fun x y => x = y, ?_, fun x _ => rfl, fun x _ y _ h _ => h,
      fun x _ y _ z _ h1 h2 => h1.trans h2, ?_, rfl, rfl, ?_, ?_⟩
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]; exact ha
    · intro x hx y hy
      rw [Set.mem_singleton_iff] at hx hy
      left; rw [hx, hy]
    · intro p hp
      rw [Set.mem_singleton_iff] at hp
      exact ⟨hp.symm, hp⟩
    · intro X Y hX hY hXY hlt
      exfalso
      obtain ⟨x, hx⟩ := hX
      obtain ⟨y, hy⟩ := hY
      have hx' : x ∈ ({a} : Set A) := hXY ▸ Or.inl hx
      have hy' : y ∈ ({a} : Set A) := hXY ▸ Or.inr hy
      rw [Set.mem_singleton_iff] at hx' hy'
      exact (hlt x hx y hy).2 (hx'.trans hy'.symm)
  · let r : A → ℕ := fun x => if x = a then 0 else if x = b then 2 else 1
    let κ : A → ℕ ×ₗ Cardinal := fun x => toLex (r x, embeddingToCardinal x)
    have hκ : Function.Injective κ := by
      intro x y hxy
      simp only [κ, toLex_inj, Prod.mk.injEq] at hxy
      exact embeddingToCardinal.injective hxy.2
    have hra : r a = 0 := by simp [r]
    have hrb : r b = 2 := by simp [r, Ne.symm hab]
    have hr : ∀ x, r x ≤ 2 := fun x => by
      simp only [r]; split_ifs <;> omega
    refine ⟨U, fun x y => κ x ≤ κ y, le_rfl, fun x _ => le_rfl,
      fun x _ y _ h1 h2 => hκ (le_antisymm h1 h2), fun x _ y _ z _ h1 h2 => h1.trans h2,
      fun x _ y _ => le_total _ _, ha, hb, ?_, ?_⟩
    · intro p _
      show κ a ≤ κ p ∧ κ p ≤ κ b
      refine ⟨lexle (r a) (r p) _ _ (by rw [hra]; omega) ?_,
        lexle (r p) (r b) _ _ (by rw [hrb]; exact hr p) ?_⟩
      · intro he
        rw [hra] at he
        have : p = a := by
          by_contra hpa
          simp only [r, if_neg hpa] at he
          split_ifs at he
        rw [this]
      · intro he
        rw [hrb] at he
        have : p = b := by
          by_contra hpb
          simp only [r, if_neg hpb] at he
          split_ifs at he <;> omega
        rw [this]
    · intro X Y hX hY hXY _
      exact h X Y hX hY hXY

end OMA.P_opg_gpc_c2

theorem OMA.solution : type_of% @OMA.S_opg_generalized_path_connectedness_in_proximity_spaces_c2.main :=
  ⟨OMA.P_opg_gpc_c2.part1, ⟨ℝ × ℝ, OMA.P_opg_gpc_c2.dl, OMA.P_opg_gpc_c2.U0,
    OMA.P_opg_gpc_c2.dl_prox, OMA.P_opg_gpc_c2.dl_sep, OMA.P_opg_gpc_c2.path_U0,
    OMA.P_opg_gpc_c2.not_conn⟩⟩

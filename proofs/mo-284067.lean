import OMAStatements.S_mo_284067

namespace OMA.P_mo_284067

open OMA.S_mo_284067 Function Order

universe u

/-- Relativize a formula to a set stored at variable `r` (assumed not to appear in `p`). -/
def relativize (r : ℕ) : Formula → Formula
  | .mem i j => .mem i j
  | .eq i j => .eq i j
  | .and p q => .and (relativize r p) (relativize r q)
  | .or p q => .or (relativize r p) (relativize r q)
  | .imp p q => .imp (relativize r p) (relativize r q)
  | .iff p q => .iff (relativize r p) (relativize r q)
  | .neg p => .neg (relativize r p)
  | .all i p => .all i (.imp (.mem i r) (relativize r p))
  | .ex i p => .ex i (.and (.mem i r) (relativize r p))

def maxVar : Formula → ℕ
  | .mem i j => max i j
  | .eq i j => max i j
  | .and p q => max (maxVar p) (maxVar q)
  | .or p q => max (maxVar p) (maxVar q)
  | .imp p q => max (maxVar p) (maxVar q)
  | .iff p q => max (maxVar p) (maxVar q)
  | .neg p => maxVar p
  | .all i p => max i (maxVar p)
  | .ex i p => max i (maxVar p)

lemma holds_congr {s : ZFSet.{u}} {v w : ℕ → ZFSet.{u}} {p : Formula}
    (h : ∀ i ≤ maxVar p, v i = w i) : p.Holds s v ↔ p.Holds s w := by
  induction p generalizing v w with
  | mem i j =>
    simp only [Formula.Holds, h i (le_max_left _ _), h j (le_max_right _ _)]
  | eq i j =>
    simp only [Formula.Holds, h i (le_max_left _ _), h j (le_max_right _ _)]
  | and p q ihp ihq =>
    exact and_congr (ihp fun i hi => h i (le_trans hi (le_max_left _ _)))
      (ihq fun i hi => h i (le_trans hi (le_max_right _ _)))
  | or p q ihp ihq =>
    exact or_congr (ihp fun i hi => h i (le_trans hi (le_max_left _ _)))
      (ihq fun i hi => h i (le_trans hi (le_max_right _ _)))
  | imp p q ihp ihq =>
    exact imp_congr (ihp fun i hi => h i (le_trans hi (le_max_left _ _)))
      (ihq fun i hi => h i (le_trans hi (le_max_right _ _)))
  | iff p q ihp ihq =>
    exact iff_congr (ihp fun i hi => h i (le_trans hi (le_max_left _ _)))
      (ihq fun i hi => h i (le_trans hi (le_max_right _ _)))
  | neg p ih =>
    exact not_congr (ih h)
  | all i p ih =>
    refine forall₂_congr fun x _ => ih fun k hk => ?_
    by_cases hki : k = i
    · subst hki; simp
    · simp only [update_of_ne hki]; exact h k (le_trans hk (le_max_right _ _))
  | ex i p ih =>
    refine exists_congr fun x => and_congr_right fun _ => ih fun k hk => ?_
    by_cases hki : k = i
    · subst hki; simp
    · simp only [update_of_ne hki]; exact h k (le_trans hk (le_max_right _ _))

lemma holds_relativize {s t : ZFSet.{u}} (ht : ∀ x ∈ t, x ∈ s) {r : ℕ} {p : Formula}
    (hr : maxVar p < r) {v : ℕ → ZFSet.{u}} (hvr : v r = t) :
    (relativize r p).Holds s v ↔ p.Holds t v := by
  induction p generalizing v with
  | mem i j => rfl
  | eq i j => rfl
  | and p q ihp ihq =>
    exact and_congr (ihp (lt_of_le_of_lt (le_max_left _ _) hr) hvr)
      (ihq (lt_of_le_of_lt (le_max_right _ _) hr) hvr)
  | or p q ihp ihq =>
    exact or_congr (ihp (lt_of_le_of_lt (le_max_left _ _) hr) hvr)
      (ihq (lt_of_le_of_lt (le_max_right _ _) hr) hvr)
  | imp p q ihp ihq =>
    exact imp_congr (ihp (lt_of_le_of_lt (le_max_left _ _) hr) hvr)
      (ihq (lt_of_le_of_lt (le_max_right _ _) hr) hvr)
  | iff p q ihp ihq =>
    exact iff_congr (ihp (lt_of_le_of_lt (le_max_left _ _) hr) hvr)
      (ihq (lt_of_le_of_lt (le_max_right _ _) hr) hvr)
  | neg p ih =>
    exact not_congr (ih hr hvr)
  | all i p ih =>
    have hir : i ≠ r := ne_of_lt (lt_of_le_of_lt (le_max_left _ _) hr)
    have hpr : maxVar p < r := lt_of_le_of_lt (le_max_right _ _) hr
    simp only [relativize, Formula.Holds, update_self, update_of_ne hir.symm, hvr]
    constructor
    · intro h x hxt
      exact (ih hpr (by simp [hir.symm, hvr])).mp (h x (ht x hxt) hxt)
    · intro h x _ hxt
      exact (ih hpr (by simp [hir.symm, hvr])).mpr (h x hxt)
  | ex i p ih =>
    have hir : i ≠ r := ne_of_lt (lt_of_le_of_lt (le_max_left _ _) hr)
    have hpr : maxVar p < r := lt_of_le_of_lt (le_max_right _ _) hr
    simp only [relativize, Formula.Holds, update_self, update_of_ne hir.symm, hvr]
    constructor
    · rintro ⟨x, _, hxt, hp⟩
      exact ⟨x, hxt, (ih hpr (by simp [hir.symm, hvr])).mp hp⟩
    · rintro ⟨x, hxt, hp⟩
      exact ⟨x, ht x hxt, hxt, (ih hpr (by simp [hir.symm, hvr])).mpr hp⟩

lemma elementary_restrict {s t s' t' : ZFSet.{u}} {j : ZFSet.{u} → ZFSet.{u}}
    (hj : Elementary s t j) (hs' : s' ∈ s) (hs'sub : ∀ x ∈ s', x ∈ s)
    (ht'sub : ∀ x ∈ t', x ∈ t) (hjs' : j s' = t') :
    Elementary s' t' j := by
  constructor
  · intro x hx
    have h := (hj.2 (.mem 0 1) (fun k => if k = 0 then x else s') (fun k => by
      split_ifs <;> [exact hs'sub x hx; exact hs'])).mp hx
    simpa [Formula.Holds, hjs'] using h
  · intro p v hv
    let r := maxVar p + 1
    have hr : maxVar p < r := Nat.lt_succ_self _
    let v' : ℕ → ZFSet.{u} := update v r s'
    have hv' : ∀ i, v' i ∈ s := fun i => by
      by_cases hir : i = r
      · subst hir; simp [v', hs']
      · simp [v', hir, hs'sub _ (hv i)]
    have h1 : p.Holds s' v ↔ p.Holds s' v' :=
      holds_congr fun i hi => by simp [v', ne_of_lt (lt_of_le_of_lt hi hr)]
    have h2 : p.Holds t' (j ∘ v) ↔ p.Holds t' (j ∘ v') :=
      holds_congr fun i hi => by simp [v', ne_of_lt (lt_of_le_of_lt hi hr)]
    rw [h1, h2, ← holds_relativize hs'sub hr (by simp [v']),
      ← holds_relativize ht'sub hr (by simp [v', hjs'])]
    exact hj.2 (relativize r p) v' hv'

lemma mem_vonNeumann_trans {θ : Ordinal.{u}} {x y : ZFSet.{u}}
    (hx : x ∈ ZFSet.vonNeumann θ) (hy : y ∈ x) : y ∈ ZFSet.vonNeumann θ :=
  ZFSet.mem_vonNeumann.mpr (lt_trans (ZFSet.rank_lt_of_mem hy) (ZFSet.mem_vonNeumann.mp hx))

lemma vonNeumann_subset {α β : Ordinal.{u}} (h : α ≤ β) {x : ZFSet.{u}}
    (hx : x ∈ ZFSet.vonNeumann α) : x ∈ ZFSet.vonNeumann β :=
  ZFSet.mem_vonNeumann.mpr (lt_of_lt_of_le (ZFSet.mem_vonNeumann.mp hx) h)

lemma mem_toZFSet_exists {α : Ordinal.{u}} {x : ZFSet.{u}} (h : x ∈ α.toZFSet) :
    ∃ β < α, β.toZFSet = x := by
  exact Ordinal.mem_toZFSet_iff.mp h

lemma mem_toZFSet_iff {α β : Ordinal.{u}} : α.toZFSet ∈ β.toZFSet ↔ α < β := by
  simpa using Ordinal.mem_toZFSet_iff (x := α.toZFSet) (o := β)

lemma rank_le_of_forall_mem_rank_lt {x : ZFSet.{u}} {α : Ordinal.{u}}
    (h : ∀ y ∈ x, ZFSet.rank y < α) : ZFSet.rank x ≤ α := by
  have hx : x ∈ ZFSet.vonNeumann (succ α) := by
    rw [ZFSet.vonNeumann_succ, ZFSet.mem_powerset]
    intro y hy
    exact ZFSet.mem_vonNeumann.mpr (h y hy)
  exact Order.le_of_lt_succ (ZFSet.mem_vonNeumann.mp hx)

lemma rank_toZFSet (α : Ordinal.{u}) : ZFSet.rank α.toZFSet = α := by
  induction α using Ordinal.induction with
  | h α ih =>
    apply le_antisymm
    · apply rank_le_of_forall_mem_rank_lt
      intro y hy
      rcases mem_toZFSet_exists hy with ⟨β, hβα, rfl⟩
      rwa [ih β hβα]
    · by_contra hlt
      have h1 : ZFSet.rank α.toZFSet < α := not_le.mp hlt
      have h2 : (ZFSet.rank α.toZFSet).toZFSet ∈ α.toZFSet := mem_toZFSet_iff.mpr h1
      have h3 := ZFSet.rank_lt_of_mem h2
      rw [ih _ h1] at h3
      exact lt_irrefl _ h3

lemma toZFSet_mem_vonNeumann {α θ : Ordinal.{u}} :
    α.toZFSet ∈ ZFSet.vonNeumann θ ↔ α < θ := by
  rw [ZFSet.mem_vonNeumann, rank_toZFSet]

lemma elementary_mono_ord {θ η : Ordinal.{u}} {j : ZFSet.{u} → ZFSet.{u}}
    (hj : Elementary (ZFSet.vonNeumann θ) (ZFSet.vonNeumann η) j)
    {α β : Ordinal.{u}} (hα : α < θ) (hβ : β < θ) (h : α < β) :
    j α.toZFSet ∈ j β.toZFSet := by
  have hmem : α.toZFSet ∈ β.toZFSet := mem_toZFSet_iff.mpr h
  have := (hj.2 (.mem 0 1) (fun k => if k = 0 then α.toZFSet else β.toZFSet) fun k => by
    split_ifs <;> exact toZFSet_mem_vonNeumann.mpr (by assumption)).mp hmem
  simpa [Formula.Holds] using this

lemma seq_strictMono {n : ℕ} {κ θ η : Ordinal.{u}} {j : ZFSet.{u} → ZFSet.{u}}
    {a : ℕ → Ordinal.{u}} (hw : Witness n κ θ η j a) :
    ∀ i ≤ n, a i < a (i + 1) := by
  intro i hi
  induction i with
  | zero =>
    have h0 : a 0 = κ := hw.2.2.1
    have h1 : j κ.toZFSet = (a 1).toZFSet := by rw [← h0]; exact (hw.2.2.2 0 (Nat.zero_le n)).2
    have hne : a 1 ≠ κ := by
      intro heq
      apply hw.2.1.1
      rw [h1, heq]
    by_contra hle
    rw [h0] at hle
    have hlt : a 1 < κ := lt_of_le_of_ne (not_lt.mp hle) hne
    have hfix : j (a 1).toZFSet = (a 1).toZFSet := hw.2.1.2 (a 1) hlt
    have ha1_lt : a 1 < θ := lt_trans hlt (h0 ▸ (hw.2.2.2 0 (Nat.zero_le n)).1)
    have hκ_lt : κ < θ := h0 ▸ (hw.2.2.2 0 (Nat.zero_le n)).1
    have heq : (a 1).toZFSet = κ.toZFSet := by
      have hiff := (hw.1.2 (.eq 0 1) (fun k => if k = 0 then (a 1).toZFSet else κ.toZFSet) fun k => by
        split_ifs <;> exact toZFSet_mem_vonNeumann.mpr (by assumption)).mpr
      have harg : (Formula.eq 0 1).Holds (ZFSet.vonNeumann η)
          (j ∘ fun k => if k = 0 then (a 1).toZFSet else κ.toZFSet) := by
        simp [Formula.Holds, hfix, h1]
      simpa [Formula.Holds] using hiff harg
    exact hne (Ordinal.toZFSet_injective heq)
  | succ k ih =>
    have hk : a k < a (k + 1) := ih (Nat.le_of_succ_le hi)
    have hmem : j (a k).toZFSet ∈ j (a (k + 1)).toZFSet :=
      elementary_mono_ord hw.1 (hw.2.2.2 k (Nat.le_of_succ_le hi)).1 (hw.2.2.2 (k + 1) hi).1 hk
    rw [(hw.2.2.2 k (Nat.le_of_succ_le hi)).2, (hw.2.2.2 (k + 1) hi).2] at hmem
    exact mem_toZFSet_iff.mp hmem

lemma seq_le_n {n : ℕ} {κ θ η : Ordinal.{u}} {j : ZFSet.{u} → ZFSet.{u}}
    {a : ℕ → Ordinal.{u}} (hw : Witness n κ θ η j a) :
    ∀ i ≤ n, a i ≤ a n := by
  have hstep : ∀ k i, i + k ≤ n → a i ≤ a (i + k) := by
    intro k
    induction k with
    | zero => intro i _; exact le_rfl
    | succ k ih =>
      intro i hik
      exact le_trans (ih i (by omega)) (le_of_lt (seq_strictMono hw (i + k) (by omega)))
  intro i hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  exact hstep k i le_rfl

/-- Formula expressing that variable `x` is a von Neumann ordinal (transitive and ∈-linear). -/
def fIsOrd (x u v : ℕ) : Formula :=
  .and
    (.all u (.imp (.mem u x) (.all v (.imp (.mem v u) (.mem v x)))))
    (.all u (.imp (.mem u x) (.all v (.imp (.mem v x)
      (.or (.mem u v) (.or (.eq u v) (.mem v u)))))))

lemma eq_rank_toZFSet_of_trans_linear (x : ZFSet.{u})
    (htrans : ∀ u ∈ x, ∀ w ∈ u, w ∈ x)
    (hlin : ∀ u ∈ x, ∀ w ∈ x, u ∈ w ∨ u = w ∨ w ∈ u) :
    x = (ZFSet.rank x).toZFSet := by
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    have hmem_eq : ∀ u ∈ x, u = (ZFSet.rank u).toZFSet := fun u hu => by
      refine ih u hu ?_ ?_
      · intro a ha b hb
        have hax : a ∈ x := htrans u hu a ha
        have hbx : b ∈ x := htrans a hax b hb
        rcases hlin b hbx u hu with hbu | rfl | hub
        · exact hbu
        · exact absurd (lt_trans (ZFSet.rank_lt_of_mem hb) (ZFSet.rank_lt_of_mem ha)) (lt_irrefl _)
        · exact absurd (lt_trans (ZFSet.rank_lt_of_mem hub)
            (lt_trans (ZFSet.rank_lt_of_mem hb) (ZFSet.rank_lt_of_mem ha))) (lt_irrefl _)
      · intro a ha b hb
        exact hlin a (htrans u hu a ha) b (htrans u hu b hb)
    ext z
    constructor
    · intro hz
      rw [hmem_eq z hz]
      exact mem_toZFSet_iff.mpr (ZFSet.rank_lt_of_mem hz)
    · intro hz
      rcases mem_toZFSet_exists hz with ⟨γ, hγ, rfl⟩
      have hex : ∃ u ∈ x, γ ≤ ZFSet.rank u := by
        by_contra hall
        push_neg at hall
        exact not_le_of_gt hγ (rank_le_of_forall_mem_rank_lt hall)
      rcases hex with ⟨u, hu, hγu⟩
      rcases eq_or_lt_of_le hγu with rfl | hlt
      · rwa [← hmem_eq u hu]
      · have hmem : γ.toZFSet ∈ u := by
          rw [hmem_eq u hu]
          exact mem_toZFSet_iff.mpr hlt
        exact htrans u hu _ hmem

lemma holds_fIsOrd_iff {θ : Ordinal.{u}} {v : ℕ → ZFSet.{u}}
    (hv0 : v 0 ∈ ZFSet.vonNeumann θ) :
    (fIsOrd 0 1 2).Holds (ZFSet.vonNeumann θ) v ↔ v 0 = (ZFSet.rank (v 0)).toZFSet := by
  simp only [fIsOrd, Formula.Holds, update_self, update_of_ne (by decide : (0 : ℕ) ≠ 1),
    update_of_ne (by decide : (0 : ℕ) ≠ 2), update_of_ne (by decide : (1 : ℕ) ≠ 2)]
  constructor
  · rintro ⟨ht, hl⟩
    refine eq_rank_toZFSet_of_trans_linear (v 0) ?_ ?_
    · intro u hu w hw
      exact ht u (mem_vonNeumann_trans hv0 hu) hu w
        (mem_vonNeumann_trans (mem_vonNeumann_trans hv0 hu) hw) hw
    · intro u hu w hw
      exact hl u (mem_vonNeumann_trans hv0 hu) hu w (mem_vonNeumann_trans hv0 hw) hw
  · intro heq
    rw [heq]
    constructor
    · intro x _ hx y _ hy
      rcases mem_toZFSet_exists hx with ⟨β, hβα, rfl⟩
      rcases mem_toZFSet_exists hy with ⟨γ, hγβ, rfl⟩
      exact mem_toZFSet_iff.mpr (lt_trans hγβ hβα)
    · intro x _ hx y _ hy
      rcases mem_toZFSet_exists hx with ⟨β, _, rfl⟩
      rcases mem_toZFSet_exists hy with ⟨γ, _, rfl⟩
      rcases lt_trichotomy β γ with h | rfl | h
      · exact Or.inl (mem_toZFSet_iff.mpr h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (mem_toZFSet_iff.mpr h))

lemma case_eq_succ {n : ℕ} {κ θ η : Ordinal.{u}} {j : ZFSet.{u} → ZFSet.{u}}
    {a : ℕ → Ordinal.{u}} (hw : Witness n κ θ η j a) (hθ : θ = succ (a n)) :
    η = succ (a (n + 1)) := by
  apply le_antisymm
  · by_contra hgt
    have hlt : succ (a (n + 1)) < η := not_le.mp hgt
    let φ : Formula := .all 0 (.imp (fIsOrd 0 1 2) (.or (.mem 0 3) (.eq 0 3)))
    have hhold_θ : φ.Holds (ZFSet.vonNeumann θ) (fun _ => (a n).toZFSet) := by
      intro x hx hord
      simp only [Formula.Holds, update_self, update_of_ne (by decide : (3 : ℕ) ≠ 0)]
      have heq : x = (ZFSet.rank x).toZFSet :=
        (holds_fIsOrd_iff (v := update (fun _ => (a n).toZFSet) 0 x) (by simp [hx])).mp hord
      have hle : ZFSet.rank x ≤ a n := by
        have := ZFSet.mem_vonNeumann.mp hx
        rw [hθ] at this
        exact Order.le_of_lt_succ this
      rcases lt_or_eq_of_le hle with h | h
      · left; rw [heq]; exact mem_toZFSet_iff.mpr h
      · right; rw [heq, h]
    have hhold_η : φ.Holds (ZFSet.vonNeumann η) (j ∘ fun _ => (a n).toZFSet) :=
      (hw.1.2 φ (fun _ => (a n).toZFSet) (fun _ =>
        toZFSet_mem_vonNeumann.mpr (hw.2.2.2 n le_rfl).1)).mp hhold_θ
    have hmem_succ : (succ (a (n + 1))).toZFSet ∈ ZFSet.vonNeumann η :=
      toZFSet_mem_vonNeumann.mpr hlt
    have hord_succ : (fIsOrd 0 1 2).Holds (ZFSet.vonNeumann η)
        (update (j ∘ fun _ => (a n).toZFSet) 0 (succ (a (n + 1))).toZFSet) :=
      (holds_fIsOrd_iff (v := update (j ∘ fun _ => (a n).toZFSet) 0 (succ (a (n + 1))).toZFSet)
        (by rw [update_self]; exact hmem_succ)).mpr (by rw [update_self, rank_toZFSet])
    have hres := hhold_η (succ (a (n + 1))).toZFSet hmem_succ hord_succ
    simp only [Formula.Holds, update_self, update_of_ne (by decide : (3 : ℕ) ≠ 0),
      Function.comp_apply, (hw.2.2.2 n le_rfl).2] at hres
    rcases hres with hmem | heq
    · exact not_lt_of_ge (Order.le_succ (a (n + 1))) (mem_toZFSet_iff.mp hmem)
    · exact ne_of_gt (Order.lt_succ (a (n + 1))) (Ordinal.toZFSet_injective heq)
  · have hmem : (a (n + 1)).toZFSet ∈ ZFSet.vonNeumann η := by
      rw [← (hw.2.2.2 n le_rfl).2]
      exact hw.1.1 _ (toZFSet_mem_vonNeumann.mpr (hw.2.2.2 n le_rfl).1)
    exact Order.succ_le_of_lt (toZFSet_mem_vonNeumann.mp hmem)

/-- Kuratowski ordered pair `{{a, a}, {a, b}}`. -/
def kpair (a b : ZFSet.{u}) : ZFSet.{u} :=
  ({({a, a} : ZFSet.{u}), ({a, b} : ZFSet.{u})} : ZFSet.{u})

lemma rank_pair (a b : ZFSet.{u}) :
    ZFSet.rank ({a, b} : ZFSet.{u}) = succ (max (ZFSet.rank a) (ZFSet.rank b)) := by
  apply le_antisymm
  · apply rank_le_of_forall_mem_rank_lt
    intro y hy
    rw [ZFSet.mem_pair] at hy
    rcases hy with rfl | rfl
    · exact lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ _)
    · exact lt_of_le_of_lt (le_max_right _ _) (Order.lt_succ _)
  · apply Order.succ_le_of_lt
    exact max_lt (ZFSet.rank_lt_of_mem (ZFSet.mem_pair.mpr (Or.inl rfl)))
      (ZFSet.rank_lt_of_mem (ZFSet.mem_pair.mpr (Or.inr rfl)))

lemma rank_kpair (a b : ZFSet.{u}) :
    ZFSet.rank (kpair a b) = succ (succ (max (ZFSet.rank a) (ZFSet.rank b))) := by
  rw [kpair, rank_pair, rank_pair, rank_pair, max_self]
  congr 1
  exact max_eq_right (Order.succ_le_succ (le_max_left (ZFSet.rank a) (ZFSet.rank b)))

/-- Formula `z = {a, b}` (using bound variable `t` distinct from `z, a, b`). -/
def fIsPair (z a b t : ℕ) : Formula :=
  .all t (.iff (.mem t z) (.or (.eq t a) (.eq t b)))

/-- Formula `p = kpair a b` (using bound variables `s1, s2, t`). -/
def fIsKPair (p a b s1 s2 t : ℕ) : Formula :=
  .ex s1 (.ex s2 (.and (fIsPair s1 a a t) (.and (fIsPair s2 a b t) (fIsPair p s1 s2 t))))

lemma holds_fIsPair {θ : Ordinal.{u}} {z a b t : ℕ} (htz : t ≠ z) (hta : t ≠ a) (htb : t ≠ b)
    {v : ℕ → ZFSet.{u}} (hvz : v z ∈ ZFSet.vonNeumann θ)
    (hva : v a ∈ ZFSet.vonNeumann θ) (hvb : v b ∈ ZFSet.vonNeumann θ) :
    (fIsPair z a b t).Holds (ZFSet.vonNeumann θ) v ↔ v z = ({v a, v b} : ZFSet.{u}) := by
  simp only [fIsPair, Formula.Holds, update_self, update_of_ne htz.symm,
    update_of_ne hta.symm, update_of_ne htb.symm]
  constructor
  · intro h
    ext w
    rw [ZFSet.mem_pair]
    constructor
    · intro hw; exact (h w (mem_vonNeumann_trans hvz hw)).mp hw
    · rintro (rfl | rfl)
      · exact (h (v a) hva).mpr (Or.inl rfl)
      · exact (h (v b) hvb).mpr (Or.inr rfl)
  · intro heq w _
    rw [heq, ZFSet.mem_pair]

lemma holds_fIsKPair {θ : Ordinal.{u}} {p a b s1 s2 t : ℕ}
    (hp : p ≠ s1 ∧ p ≠ s2 ∧ p ≠ t) (ha : a ≠ s1 ∧ a ≠ s2 ∧ a ≠ t)
    (hb : b ≠ s1 ∧ b ≠ s2 ∧ b ≠ t) (hs : s1 ≠ s2 ∧ s1 ≠ t ∧ s2 ≠ t)
    {v : ℕ → ZFSet.{u}} (hvp : v p ∈ ZFSet.vonNeumann θ)
    (hva : v a ∈ ZFSet.vonNeumann θ) (hvb : v b ∈ ZFSet.vonNeumann θ) :
    (fIsKPair p a b s1 s2 t).Holds (ZFSet.vonNeumann θ) v ↔ v p = kpair (v a) (v b) := by
  simp only [fIsKPair, Formula.Holds]
  constructor
  · rintro ⟨x1, hx1, x2, hx2, h1, h2, h3⟩
    have e1 := (holds_fIsPair hs.2.1.symm ha.2.2.symm ha.2.2.symm
      (v := update (update v s1 x1) s2 x2) (by simp [hs.1, hx1])
      (by simp [ha.1, ha.2.1, hva]) (by simp [ha.1, ha.2.1, hva])).mp h1
    have e2 := (holds_fIsPair hs.2.2.symm ha.2.2.symm hb.2.2.symm
      (v := update (update v s1 x1) s2 x2) (by simp [hx2])
      (by simp [ha.1, ha.2.1, hva]) (by simp [hb.1, hb.2.1, hvb])).mp h2
    have e3 := (holds_fIsPair hp.2.2.symm hs.2.1.symm hs.2.2.symm
      (v := update (update v s1 x1) s2 x2) (by simp [hp.1, hp.2.1, hvp])
      (by simp [hs.1, hx1]) (by simp [hx2])).mp h3
    simp only [update_self, update_of_ne hs.1, update_of_ne ha.1, update_of_ne ha.2.1,
      update_of_ne hb.1, update_of_ne hb.2.1, update_of_ne hp.1, update_of_ne hp.2.1] at e1 e2 e3
    rw [e3, e1, e2, kpair]
  · intro heq
    have hs1_mem : ({v a, v a} : ZFSet.{u}) ∈ ZFSet.vonNeumann θ :=
      mem_vonNeumann_trans hvp (by rw [heq, kpair]; exact ZFSet.mem_pair.mpr (Or.inl rfl))
    have hs2_mem : ({v a, v b} : ZFSet.{u}) ∈ ZFSet.vonNeumann θ :=
      mem_vonNeumann_trans hvp (by rw [heq, kpair]; exact ZFSet.mem_pair.mpr (Or.inr rfl))
    refine ⟨({v a, v a} : ZFSet.{u}), hs1_mem, ({v a, v b} : ZFSet.{u}), hs2_mem, ?_, ?_, ?_⟩
    · exact (holds_fIsPair hs.2.1.symm ha.2.2.symm ha.2.2.symm
        (v := update (update v s1 ({v a, v a} : ZFSet.{u})) s2 ({v a, v b} : ZFSet.{u}))
        (by rw [update_of_ne hs.1, update_self]; exact hs1_mem)
        (by simp [ha.1, ha.2.1, hva]) (by simp [ha.1, ha.2.1, hva])).mpr
        (by simp [hs.1, ha.1, ha.2.1])
    · exact (holds_fIsPair hs.2.2.symm ha.2.2.symm hb.2.2.symm
        (v := update (update v s1 ({v a, v a} : ZFSet.{u})) s2 ({v a, v b} : ZFSet.{u}))
        (by rw [update_self]; exact hs2_mem)
        (by simp [ha.1, ha.2.1, hva]) (by simp [hb.1, hb.2.1, hvb])).mpr
        (by simp [ha.1, ha.2.1, hb.1, hb.2.1])
    · exact (holds_fIsPair hp.2.2.symm hs.2.1.symm hs.2.2.symm
        (v := update (update v s1 ({v a, v a} : ZFSet.{u})) s2 ({v a, v b} : ZFSet.{u}))
        (by simp [hp.1, hp.2.1, hvp])
        (by rw [update_of_ne hs.1, update_self]; exact hs1_mem)
        (by rw [update_self]; exact hs2_mem)).mpr
        (by rw [update_of_ne hp.2.1, update_of_ne hp.1, update_of_ne hs.1, update_self, update_self, heq, kpair])

/-- Formula: `x ∈ V_{succ α}` (free vars: `0 = x`, `1 = α`).
    `∀ y ∈ x, ∃ β ∈ α, ∀ w ∈ y, ∃ f, (∃ g ∈ β, ∃ p ∈ f, p = (w, g)) ∧
       (∀ p ∈ f, ∀ u g, p = (u, g) → ∀ v ∈ u, ∃ d ∈ g, ∃ q ∈ f, q = (v, d))` -/
def fMemVSucc : Formula :=
  .all 2 (.imp (.mem 2 0)
    (.ex 3 (.and (.mem 3 1)
      (.all 4 (.imp (.mem 4 2)
        (.ex 5 (.and
          (.ex 6 (.and (.mem 6 3) (.ex 7 (.and (.mem 7 5) (fIsKPair 7 4 6 12 13 14)))))
          (.all 7 (.imp (.mem 7 5)
            (.all 8 (.all 9 (.imp (fIsKPair 7 8 9 12 13 14)
              (.all 10 (.imp (.mem 10 8)
                (.ex 11 (.and (.mem 11 9)
                  (.ex 15 (.and (.mem 15 5) (fIsKPair 15 10 11 12 13 14)))))))))))))))))))

lemma kpair_inj {a b c d : ZFSet.{u}} (h : kpair a b = kpair c d) : a = c ∧ b = d := by
  have h1 : ({a, a} : ZFSet.{u}) ∈ kpair c d := by
    rw [← h, kpair]; exact ZFSet.mem_pair.mpr (Or.inl rfl)
  have h2 : ({a, b} : ZFSet.{u}) ∈ kpair c d := by
    rw [← h, kpair]; exact ZFSet.mem_pair.mpr (Or.inr rfl)
  have h3 : ({c, d} : ZFSet.{u}) ∈ kpair a b := by
    rw [h, kpair]; exact ZFSet.mem_pair.mpr (Or.inr rfl)
  rw [kpair, ZFSet.mem_pair] at h1 h2 h3
  have hac : a = c := by
    rcases h1 with heq | heq
    · have : a ∈ ({c, c} : ZFSet.{u}) := by rw [← heq]; exact ZFSet.mem_pair.mpr (Or.inl rfl)
      rcases ZFSet.mem_pair.mp this with rfl | rfl <;> rfl
    · have hc : c ∈ ({a, a} : ZFSet.{u}) := by rw [heq]; exact ZFSet.mem_pair.mpr (Or.inl rfl)
      rcases ZFSet.mem_pair.mp hc with rfl | rfl <;> rfl
  subst hac
  refine ⟨rfl, ?_⟩
  rcases h2 with heq | heq
  · have hb : b ∈ ({a, a} : ZFSet.{u}) := by rw [← heq]; exact ZFSet.mem_pair.mpr (Or.inr rfl)
    have hba : b = a := by rcases ZFSet.mem_pair.mp hb with rfl | rfl <;> rfl
    subst hba
    rcases h3 with heq3 | heq3
    · have hd : d ∈ ({b, b} : ZFSet.{u}) := by rw [← heq3]; exact ZFSet.mem_pair.mpr (Or.inr rfl)
      rcases ZFSet.mem_pair.mp hd with rfl | rfl <;> rfl
    · have hd : d ∈ ({b, b} : ZFSet.{u}) := by rw [← heq3]; exact ZFSet.mem_pair.mpr (Or.inr rfl)
      rcases ZFSet.mem_pair.mp hd with rfl | rfl <;> rfl
  · have hb : b ∈ ({a, d} : ZFSet.{u}) := by rw [← heq]; exact ZFSet.mem_pair.mpr (Or.inr rfl)
    rcases ZFSet.mem_pair.mp hb with rfl | hbd
    · have hd : d ∈ ({b, b} : ZFSet.{u}) := by rw [heq]; exact ZFSet.mem_pair.mpr (Or.inr rfl)
      rcases ZFSet.mem_pair.mp hd with rfl | rfl <;> rfl
    · exact hbd

/-- Rank-witness set `{(u, rank u) | u ∈ V_{succ (rank w)}}`. -/
noncomputable def rankFn (w : ZFSet.{u}) : ZFSet.{u} :=
  (ZFSet.vonNeumann (succ (succ (succ (ZFSet.rank w))))).sep fun p =>
    ∃ u ∈ ZFSet.vonNeumann (succ (ZFSet.rank w)), p = kpair u (ZFSet.rank u).toZFSet

lemma mem_rankFn {w p : ZFSet.{u}} :
    p ∈ rankFn w ↔ ∃ u ∈ ZFSet.vonNeumann (succ (ZFSet.rank w)), p = kpair u (ZFSet.rank u).toZFSet := by
  rw [rankFn, ZFSet.mem_sep]
  constructor
  · exact And.right
  · rintro ⟨u, hu, rfl⟩
    refine ⟨?_, u, hu, rfl⟩
    rw [ZFSet.mem_vonNeumann, rank_kpair, rank_toZFSet, max_self]
    have hru : ZFSet.rank u ≤ ZFSet.rank w := Order.le_of_lt_succ (ZFSet.mem_vonNeumann.mp hu)
    exact Order.lt_succ_of_le (Order.succ_le_succ (Order.succ_le_succ hru))

lemma holds_fMemVSucc_iff {θ α : Ordinal.{u}} (hαθ : succ α < θ)
    {v : ℕ → ZFSet.{u}} (hv0 : v 0 ∈ ZFSet.vonNeumann θ) (hv1 : v 1 = α.toZFSet) :
    fMemVSucc.Holds (ZFSet.vonNeumann θ) v ↔ v 0 ∈ ZFSet.vonNeumann (succ α) := by
  have h1mem : v 1 ∈ ZFSet.vonNeumann θ := by
    rw [hv1]; exact toZFSet_mem_vonNeumann.mpr (lt_trans (Order.lt_succ α) hαθ)
  constructor
  · intro h
    rw [ZFSet.mem_vonNeumann]
    apply Order.lt_succ_of_le
    apply rank_le_of_forall_mem_rank_lt
    intro y hy
    have hyθ : y ∈ ZFSet.vonNeumann θ := mem_vonNeumann_trans hv0 hy
    have h2 := h y hyθ (by simp [Formula.Holds, hy])
    rcases h2 with ⟨b, hbθ, hbα, h3⟩
    simp only [Formula.Holds, update_self, update_of_ne (by decide : (1 : ℕ) ≠ 2),
      update_of_ne (by decide : (1 : ℕ) ≠ 3), hv1] at hbα
    rcases mem_toZFSet_exists hbα with ⟨β, hβα, rfl⟩
    refine lt_of_le_of_lt ?_ hβα
    apply rank_le_of_forall_mem_rank_lt
    intro w hw
    have hwθ : w ∈ ZFSet.vonNeumann θ := mem_vonNeumann_trans hyθ hw
    have h4 := h3 w hwθ (by simp [Formula.Holds, hw])
    rcases h4 with ⟨f, hfθ, hinit, hstep⟩
    rcases hinit with ⟨g, hgθ, hgβ, p, hpθ, hpf, hpk⟩
    simp only [Formula.Holds, update_self, update_of_ne (by decide : (3 : ℕ) ≠ 4),
      update_of_ne (by decide : (3 : ℕ) ≠ 5), update_of_ne (by decide : (3 : ℕ) ≠ 6)] at hgβ
    rcases mem_toZFSet_exists hgβ with ⟨γ, hγβ, rfl⟩
    have hpeq : p = kpair w γ.toZFSet := by
      have := (holds_fIsKPair (by decide) (by decide) (by decide) (by decide)
        (by simp [hpθ]) (by simp [hwθ]) (by simp [hgθ])).mp hpk
      simpa using this
    have hpf' : kpair w γ.toZFSet ∈ f := by
      rw [← hpeq]
      simpa [Formula.Holds] using hpf
    have hkey : ∀ u, ∀ δ : Ordinal.{u}, kpair u δ.toZFSet ∈ f → ZFSet.rank u ≤ δ := by
      intro u
      induction u using ZFSet.mem_wf.induction with
      | h u ih =>
        intro δ hmem
        apply rank_le_of_forall_mem_rank_lt
        intro z hz
        have hmemθ : kpair u δ.toZFSet ∈ ZFSet.vonNeumann θ := mem_vonNeumann_trans hfθ hmem
        have huθ : u ∈ ZFSet.vonNeumann θ :=
          mem_vonNeumann_trans (mem_vonNeumann_trans hmemθ (ZFSet.mem_pair.mpr (Or.inr rfl)))
            (ZFSet.mem_pair.mpr (Or.inl rfl))
        have hδθ : δ.toZFSet ∈ ZFSet.vonNeumann θ :=
          mem_vonNeumann_trans (mem_vonNeumann_trans hmemθ (ZFSet.mem_pair.mpr (Or.inr rfl)))
            (ZFSet.mem_pair.mpr (Or.inr rfl))
        have hzθ : z ∈ ZFSet.vonNeumann θ := mem_vonNeumann_trans huθ hz
        have hk : (fIsKPair 7 8 9 12 13 14).Holds (ZFSet.vonNeumann θ)
            (update (update (update (update (update (update (update v 2 y) 3 β.toZFSet) 4 w) 5 f)
              7 (kpair u δ.toZFSet)) 8 u) 9 δ.toZFSet) :=
          (holds_fIsKPair (by decide) (by decide) (by decide) (by decide)
            (by simp [hmemθ]) (by simp [huθ]) (by simp [hδθ])).mpr (by simp)
        have hres := hstep (kpair u δ.toZFSet) hmemθ (by simp [Formula.Holds, hmem]) u huθ δ.toZFSet hδθ hk z hzθ
          (by simp [Formula.Holds, hz])
        rcases hres with ⟨d, hdθ, hdδ, q, hqθ, hqf, hqk⟩
        simp only [Formula.Holds, update_self, update_of_ne (by decide : (9 : ℕ) ≠ 10),
          update_of_ne (by decide : (9 : ℕ) ≠ 11)] at hdδ
        rcases mem_toZFSet_exists hdδ with ⟨ε, hεδ, rfl⟩
        have hqeq : q = kpair z ε.toZFSet := by
          have := (holds_fIsKPair (by decide) (by decide) (by decide) (by decide)
            (by simp [hqθ]) (by simp [hzθ]) (by simp [hdθ])).mp hqk
          simpa using this
        have hqf' : kpair z ε.toZFSet ∈ f := by
          rw [← hqeq]
          simpa [Formula.Holds] using hqf
        exact lt_of_le_of_lt (ih z hz ε hqf') hεδ
    exact lt_of_le_of_lt (hkey w γ hpf') hγβ
  · intro hx
    have hrankx : ZFSet.rank (v 0) ≤ α := Order.le_of_lt_succ (ZFSet.mem_vonNeumann.mp hx)
    intro y hyθ hy
    simp only [Formula.Holds, update_self, update_of_ne (by decide : (0 : ℕ) ≠ 2)] at hy
    have hranky : ZFSet.rank y < α := lt_of_lt_of_le (ZFSet.rank_lt_of_mem hy) hrankx
    refine ⟨(ZFSet.rank y).toZFSet, toZFSet_mem_vonNeumann.mpr (lt_trans hranky (lt_trans (Order.lt_succ α) hαθ)), ?_, ?_⟩
    · simp only [Formula.Holds, update_self, update_of_ne (by decide : (1 : ℕ) ≠ 2),
        update_of_ne (by decide : (1 : ℕ) ≠ 3), hv1]
      exact mem_toZFSet_iff.mpr hranky
    · intro w hwθ hw
      simp only [Formula.Holds, update_self, update_of_ne (by decide : (2 : ℕ) ≠ 3),
        update_of_ne (by decide : (2 : ℕ) ≠ 4)] at hw
      have hrankw : ZFSet.rank w < ZFSet.rank y := ZFSet.rank_lt_of_mem hw
      have hfwθ : rankFn w ∈ ZFSet.vonNeumann θ := by
        rw [ZFSet.mem_vonNeumann]
        refine lt_of_le_of_lt ?_ hαθ
        apply rank_le_of_forall_mem_rank_lt
        intro p hp
        rw [mem_rankFn] at hp
        rcases hp with ⟨u, hu, rfl⟩
        have hru : ZFSet.rank u ≤ ZFSet.rank w := Order.le_of_lt_succ (ZFSet.mem_vonNeumann.mp hu)
        rw [rank_kpair, rank_toZFSet, max_self]
        have h1 : succ (ZFSet.rank u) ≤ ZFSet.rank y := Order.succ_le_of_lt (lt_of_le_of_lt hru hrankw)
        have h2 : succ (succ (ZFSet.rank u)) ≤ α := Order.succ_le_of_lt (lt_of_le_of_lt h1 hranky)
        exact lt_of_le_of_lt h2 (Order.lt_succ α)
      refine ⟨rankFn w, hfwθ, ?_, ?_⟩
      · have hpw : kpair w (ZFSet.rank w).toZFSet ∈ rankFn w :=
          mem_rankFn.mpr ⟨w, ZFSet.mem_vonNeumann.mpr (Order.lt_succ _), rfl⟩
        have hpwθ : kpair w (ZFSet.rank w).toZFSet ∈ ZFSet.vonNeumann θ :=
          mem_vonNeumann_trans hfwθ hpw
        have hrwθ : (ZFSet.rank w).toZFSet ∈ ZFSet.vonNeumann θ :=
          toZFSet_mem_vonNeumann.mpr (lt_trans hrankw (lt_trans hranky (lt_trans (Order.lt_succ α) hαθ)))
        refine ⟨(ZFSet.rank w).toZFSet, hrwθ, ?_, kpair w (ZFSet.rank w).toZFSet, hpwθ, ?_, ?_⟩
        · simp only [Formula.Holds, update_self, update_of_ne (by decide : (3 : ℕ) ≠ 4),
            update_of_ne (by decide : (3 : ℕ) ≠ 5), update_of_ne (by decide : (3 : ℕ) ≠ 6)]
          exact mem_toZFSet_iff.mpr hrankw
        · simpa [Formula.Holds] using hpw
        · exact (holds_fIsKPair (by decide) (by decide) (by decide) (by decide)
            (by simp [hpwθ]) (by simp [hwθ]) (by simp [hrwθ])).mpr (by simp)
      · intro p hpθ hpf u huθ g hgθ hpk z hzθ hzu
        simp only [Formula.Holds, update_self, update_of_ne (by decide : (5 : ℕ) ≠ 7)] at hpf
        simp only [Formula.Holds, update_self, update_of_ne (by decide : (8 : ℕ) ≠ 9),
          update_of_ne (by decide : (8 : ℕ) ≠ 10)] at hzu
        have hpeq : p = kpair u g := by
          have := (holds_fIsKPair (by decide) (by decide) (by decide) (by decide)
            (by simp [hpθ]) (by simp [huθ]) (by simp [hgθ])).mp hpk
          simpa using this
        rw [mem_rankFn] at hpf
        rcases hpf with ⟨u', hu', hpu'⟩
        have hpair_eq : kpair u' (ZFSet.rank u').toZFSet = kpair u g := hpu'.symm.trans hpeq
        rcases kpair_inj hpair_eq with ⟨rfl, rfl⟩
        have hrz_lt : ZFSet.rank z < ZFSet.rank u' := ZFSet.rank_lt_of_mem hzu
        have hz_mem : z ∈ ZFSet.vonNeumann (succ (ZFSet.rank w)) :=
          mem_vonNeumann_trans hu' hzu
        have hqz : kpair z (ZFSet.rank z).toZFSet ∈ rankFn w :=
          mem_rankFn.mpr ⟨z, hz_mem, rfl⟩
        have hqzθ : kpair z (ZFSet.rank z).toZFSet ∈ ZFSet.vonNeumann θ :=
          mem_vonNeumann_trans hfwθ hqz
        have hrzθ : (ZFSet.rank z).toZFSet ∈ ZFSet.vonNeumann θ :=
          mem_vonNeumann_trans hgθ (mem_toZFSet_iff.mpr hrz_lt)
        refine ⟨(ZFSet.rank z).toZFSet, hrzθ, ?_, kpair z (ZFSet.rank z).toZFSet, hqzθ, ?_, ?_⟩
        · simp only [Formula.Holds, update_self, update_of_ne (by decide : (9 : ℕ) ≠ 10),
            update_of_ne (by decide : (9 : ℕ) ≠ 11)]
          exact mem_toZFSet_iff.mpr hrz_lt
        · simpa [Formula.Holds] using hqz
        · exact (holds_fIsKPair (by decide) (by decide) (by decide) (by decide)
            (by simp [hqzθ]) (by simp [hzθ]) (by simp [hrzθ])).mpr (by simp)

lemma case_lt_succ {n : ℕ} {κ θ η : Ordinal.{u}} {j : ZFSet.{u} → ZFSet.{u}}
    {a : ℕ → Ordinal.{u}} (hw : Witness n κ θ η j a) (hθ : succ (a n) < θ) :
    j (ZFSet.vonNeumann (succ (a n))) = ZFSet.vonNeumann (succ (a (n + 1))) ∧
    succ (a (n + 1)) < η := by
  have hη : succ (a (n + 1)) < η := by
    have hs_mem : (succ (a n)).toZFSet ∈ ZFSet.vonNeumann θ :=
      toZFSet_mem_vonNeumann.mpr hθ
    have hjs_mem : j (succ (a n)).toZFSet ∈ ZFSet.vonNeumann η :=
      hw.1.1 _ hs_mem
    have hord_θ : (fIsOrd 0 1 2).Holds (ZFSet.vonNeumann θ) (fun _ => (succ (a n)).toZFSet) :=
      (holds_fIsOrd_iff (v := fun _ => (succ (a n)).toZFSet) hs_mem).mpr (by rw [rank_toZFSet])
    have hord_η : (fIsOrd 0 1 2).Holds (ZFSet.vonNeumann η) (j ∘ fun _ => (succ (a n)).toZFSet) :=
      (hw.1.2 (fIsOrd 0 1 2) (fun _ => (succ (a n)).toZFSet) (fun _ => hs_mem)).mp hord_θ
    have heq : j (succ (a n)).toZFSet = (ZFSet.rank (j (succ (a n)).toZFSet)).toZFSet :=
      (holds_fIsOrd_iff (v := j ∘ fun _ => (succ (a n)).toZFSet) hjs_mem).mp hord_η
    have hmem : (a (n + 1)).toZFSet ∈ j (succ (a n)).toZFSet := by
      rw [← (hw.2.2.2 n le_rfl).2]
      exact elementary_mono_ord hw.1 (hw.2.2.2 n le_rfl).1 hθ (Order.lt_succ _)
    rw [heq] at hmem
    have hlt : a (n + 1) < ZFSet.rank (j (succ (a n)).toZFSet) := mem_toZFSet_iff.mp hmem
    exact lt_of_le_of_lt (Order.succ_le_of_lt hlt) (ZFSet.mem_vonNeumann.mp hjs_mem)
  refine ⟨?_, hη⟩
  have hV_mem : ZFSet.vonNeumann (succ (a n)) ∈ ZFSet.vonNeumann θ := by
    rw [ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
    exact hθ
  have hα_mem : (a n).toZFSet ∈ ZFSet.vonNeumann θ :=
    toZFSet_mem_vonNeumann.mpr (hw.2.2.2 n le_rfl).1
  -- Formula: ∀ x, x ∈ V ↔ fMemVSucc(x, α)  (free vars: 1 = α, 16 = V)
  let ψ : Formula := .all 0 (.iff (.mem 0 16) fMemVSucc)
  let v0 : ℕ → ZFSet.{u} := fun k => if k = 16 then ZFSet.vonNeumann (succ (a n)) else (a n).toZFSet
  have hv0 : ∀ k, v0 k ∈ ZFSet.vonNeumann θ := fun k => by
    dsimp [v0]; split_ifs <;> [exact hV_mem; exact hα_mem]
  have hψ_θ : ψ.Holds (ZFSet.vonNeumann θ) v0 := by
    intro x hx
    simp only [Formula.Holds, update_self, update_of_ne (by decide : (16 : ℕ) ≠ 0), v0]
    exact (holds_fMemVSucc_iff hθ (v := update v0 0 x) (by simp [hx]) (by simp [v0])).symm
  have hψ_η : ψ.Holds (ZFSet.vonNeumann η) (j ∘ v0) :=
    (hw.1.2 ψ v0 hv0).mp hψ_θ
  have hjV_mem : j (ZFSet.vonNeumann (succ (a n))) ∈ ZFSet.vonNeumann η :=
    hw.1.1 _ hV_mem
  ext x
  constructor
  · intro hx
    have hxη : x ∈ ZFSet.vonNeumann η := mem_vonNeumann_trans hjV_mem hx
    have hiff := hψ_η x hxη
    simp only [Formula.Holds, update_self, update_of_ne (by decide : (16 : ℕ) ≠ 0),
      Function.comp_apply, v0] at hiff
    have hhold := hiff.mp hx
    exact (holds_fMemVSucc_iff hη (v := update (j ∘ v0) 0 x) (by simp [hxη])
      (by simp [v0, (hw.2.2.2 n le_rfl).2])).mp hhold
  · intro hx
    have hxη : x ∈ ZFSet.vonNeumann η := vonNeumann_subset (le_of_lt hη) hx
    have hiff := hψ_η x hxη
    simp only [Formula.Holds, update_self, update_of_ne (by decide : (16 : ℕ) ≠ 0),
      Function.comp_apply, v0] at hiff
    exact hiff.mpr ((holds_fMemVSucc_iff hη (v := update (j ∘ v0) 0 x) (by simp [hxη])
      (by simp [v0, (hw.2.2.2 n le_rfl).2])).mpr hx)

end OMA.P_mo_284067

theorem OMA.solution : type_of% @OMA.S_mo_284067.main := by
  intro n κ
  constructor
  · rintro ⟨θ, η, j, a, hw⟩
    refine ⟨j, a, ?_, hw.2.1, hw.2.2.1, ?_⟩
    · have hle : Order.succ (a n) ≤ θ := Order.succ_le_of_lt (hw.2.2.2 n le_rfl).1
      rcases eq_or_lt_of_le hle with hθ | hθ
      · have hη := OMA.P_mo_284067.case_eq_succ hw hθ.symm
        rw [hθ, ← hη]
        exact hw.1
      · rcases OMA.P_mo_284067.case_lt_succ hw hθ with ⟨hjV, hη⟩
        refine OMA.P_mo_284067.elementary_restrict hw.1 ?_ ?_ ?_ hjV
        · rw [ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]; exact hθ
        · intro x hx; exact OMA.P_mo_284067.vonNeumann_subset (le_of_lt hθ) hx
        · intro x hx; exact OMA.P_mo_284067.vonNeumann_subset (le_of_lt hη) hx
    · intro i hi
      refine ⟨Order.lt_succ_of_le (OMA.P_mo_284067.seq_le_n hw i hi), (hw.2.2.2 i hi).2⟩
  · rintro ⟨j, a, hw⟩
    exact ⟨Order.succ (a n), Order.succ (a (n + 1)), j, a, hw⟩

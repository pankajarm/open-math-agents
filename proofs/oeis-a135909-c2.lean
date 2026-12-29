import OMAStatements.S_oeis_a135909_c2
import Mathlib

/-!
Proof of the corrected edition of A135909.

Plan. (1) Two integer functions: F (largest order of an abelian subgroup of
the symmetric group) and m (the same inside the alternating group), with the
inequalities between them that the induction needs. (2) For an abelian group
G of permutations moving only points of a finite set T: an orbit O of G and
the subgroup K of G fixing a point of O satisfy |G| = |O| |K|, and K fixes O
pointwise, so K moves only points of T minus O. Induction on |T| gives
|G| ≤ F |T|, and |G| ≤ m |T| when G is even; an orbit of size two of an even
group is handled by passing to a group on the other points that is twice as
large as K. (3) Even commuting sets of size m n are built from the cases
n ≤ 5 by products. (4) Hence a n = m n - 1, and the claims are arithmetic.
-/

open Equiv

namespace OMA.P_oeis_a135909_c2

open OMA.S_oeis_a135909_c2


def F : ℕ → ℕ
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4
  | (n+5) => 3 * F (n+2)

def m : ℕ → ℕ
  | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 9 | 7 => 12 | 8 => 16
  | (n+9) => 3 * m (n+6)

lemma F_step (j : ℕ) (h : 2 ≤ j) : F (j + 3) = 3 * F j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  rfl

lemma m_step (j : ℕ) (h : 6 ≤ j) : m (j + 3) = 3 * m j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 6 := ⟨j - 6, by omega⟩
  rfl

lemma ind3 (P : ℕ → Prop) (base : ∀ j, j < 9 → P j) (step : ∀ j, 6 ≤ j → P j → P (j + 3)) :
    ∀ j, P j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases lt_or_ge j 9 with h | h
    · exact base j h
    · have := step (j - 3) (by omega) (ih (j - 3) (by omega))
      rwa [show j - 3 + 3 = j by omega] at this

lemma F_pos (j : ℕ) : 0 < F j := by
  refine ind3 (fun j => 0 < F j) (fun j hj => by interval_cases j <;> decide) (fun j hj ih => ?_) j
  show 0 < F (j + 3)
  rw [F_step j (by omega)]; omega

lemma m_pos (j : ℕ) : 0 < m j := by
  refine ind3 (fun j => 0 < m j) (fun j hj => by interval_cases j <;> decide) (fun j hj ih => ?_) j
  show 0 < m (j + 3)
  rw [m_step j hj]; omega

lemma F_small (s : ℕ) (hs : 1 ≤ s) (hs4 : s ≤ 4) (j : ℕ) : s * F j ≤ F (j + s) := by
  refine ind3 (fun j => s * F j ≤ F (j + s)) (fun j hj => ?_) (fun j hj ih => ?_) j
  · have hs' : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
    rcases hs' with rfl | rfl | rfl | rfl <;> interval_cases j <;> decide
  show s * F (j + 3) ≤ F (j + 3 + s)
  have ih' : s * F j ≤ F (j + s) := ih
  rw [show j + 3 + s = (j + s) + 3 by omega, F_step j (by omega), F_step (j + s) (by omega)]
  nlinarith

lemma F_all (s : ℕ) (hs : 1 ≤ s) (j : ℕ) : s * F j ≤ F (j + s) := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    rcases le_or_gt s 4 with h | h
    · exact F_small s hs h j
    · have h1 := ih (s - 3) (by omega) (by omega)
      have h2 := F_small 3 (by omega) (by omega) (j + (s - 3))
      rw [show j + (s - 3) + 3 = j + s by omega] at h2
      have h3 : s ≤ 3 * (s - 3) := by omega
      have := F_pos j
      nlinarith

lemma m_mono (j : ℕ) : m j ≤ m (j + 1) := by
  refine ind3 (fun j => m j ≤ m (j + 1)) (fun j hj => by interval_cases j <;> decide) (fun j hj ih => ?_) j
  show m (j + 3) ≤ m (j + 3 + 1)
  have ih' : m j ≤ m (j + 1) := ih
  rw [show j + 3 + 1 = (j + 1) + 3 by omega, m_step j hj, m_step (j + 1) (by omega)]
  omega

lemma F_le_m (j : ℕ) : F j ≤ m (j + 2) := by
  refine ind3 (fun j => F j ≤ m (j + 2)) (fun j hj => by interval_cases j <;> decide) (fun j hj ih => ?_) j
  show F (j + 3) ≤ m (j + 3 + 2)
  have ih' : F j ≤ m (j + 2) := ih
  rw [show j + 3 + 2 = (j + 2) + 3 by omega, F_step j (by omega), m_step (j + 2) (by omega)]
  omega

lemma m_small (s : ℕ) (hs : 3 ≤ s) (hs5 : s ≤ 5) (j : ℕ) : s * m j ≤ m (j + s) := by
  refine ind3 (fun j => s * m j ≤ m (j + s)) (fun j hj => ?_) (fun j hj ih => ?_) j
  · have hs' : s = 3 ∨ s = 4 ∨ s = 5 := by omega
    rcases hs' with rfl | rfl | rfl <;> interval_cases j <;> decide
  show s * m (j + 3) ≤ m (j + 3 + s)
  have ih' : s * m j ≤ m (j + s) := ih
  rw [show j + 3 + s = (j + s) + 3 by omega, m_step j hj, m_step (j + s) (by omega)]
  nlinarith

lemma m_all (s : ℕ) (hs : 3 ≤ s) (j : ℕ) : s * m j ≤ m (j + s) := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    rcases le_or_gt s 5 with h | h
    · exact m_small s hs h j
    · have h1 := ih (s - 3) (by omega) (by omega)
      have h2 := m_small 3 (by omega) (by omega) (j + (s - 3))
      rw [show j + (s - 3) + 3 = j + s by omega] at h2
      have h3 : s ≤ 3 * (s - 3) := by omega
      have := m_pos j
      nlinarith

variable {α : Type*} [DecidableEq α] [Fintype α]

def Sup (G : Subgroup (Perm α)) (T : Finset α) : Prop := ∀ g ∈ G, ∀ x, x ∉ T → g x = x
def Ab (G : Subgroup (Perm α)) : Prop := ∀ g ∈ G, ∀ h ∈ G, g * h = h * g
def Ev (G : Subgroup (Perm α)) : Prop := ∀ g ∈ G, Perm.sign g = 1

open Classical in
lemma split (G : Subgroup (Perm α)) (hab : Ab G) (T : Finset α) (hs : Sup G T) (a : α)
    (ha : a ∈ T) :
    ∃ (K : Subgroup (Perm α)) (O : Finset α), a ∈ O ∧ O ⊆ T ∧ K ≤ G ∧ Sup K (T \ O) ∧
      Nat.card G = O.card * Nat.card K ∧ (∀ g ∈ G, ∀ x ∈ O, g x ∈ O) ∧
      (∀ x ∈ O, ∃ g ∈ G, g a = x) := by
  let O : Finset α := Finset.univ.filter (fun x => ∃ g ∈ G, g a = x)
  let K : Subgroup (Perm α) := G ⊓ MulAction.stabilizer (Perm α) a
  have hO : ∀ x, x ∈ O ↔ ∃ g ∈ G, g a = x := by intro x; simp [O]
  have hK : ∀ g, g ∈ K ↔ g ∈ G ∧ g a = a := by
    intro g; simp [K, Subgroup.mem_inf, MulAction.mem_stabilizer_iff]
  refine ⟨K, O, (hO a).2 ⟨1, G.one_mem, rfl⟩, ?_, inf_le_left, ?_, ?_, ?_, fun x hx => (hO x).1 hx⟩
  · intro x hx
    obtain ⟨g, hg, rfl⟩ := (hO x).1 hx
    by_contra hT
    have h1 := hs g⁻¹ (G.inv_mem hg) _ hT
    have h2 : a = g a := by
      have := congrArg g h1
      simpa using this
    exact hT (h2 ▸ ha)
  · intro g hg x hx
    rw [Finset.mem_sdiff, not_and_or, not_not] at hx
    rcases hx with hx | hx
    · exact hs g ((hK g).1 hg).1 x hx
    · obtain ⟨h, hh, rfl⟩ := (hO x).1 hx
      have := hab g ((hK g).1 hg).1 h hh
      calc g (h a) = (g * h) a := rfl
        _ = (h * g) a := by rw [this]
        _ = h a := by rw [Perm.mul_apply, ((hK g).1 hg).2]
  · have h1 := Subgroup.card_mul_index (MulAction.stabilizer G a)
    have h2 := MulAction.index_stabilizer G a
    have h3 : (MulAction.orbit G a) = (O : Set α) := by
      ext x
      simp only [MulAction.mem_orbit_iff, Finset.mem_coe, hO]
      constructor
      · rintro ⟨g, rfl⟩; exact ⟨g.1, g.2, rfl⟩
      · rintro ⟨g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩
    have h4 : Nat.card K = Nat.card (MulAction.stabilizer G a) := by
      refine Nat.card_congr
        { toFun := fun k => ⟨⟨k.1, ((hK k.1).1 k.2).1⟩, ?_⟩
          invFun := fun k => ⟨k.1.1, (hK _).2 ⟨k.1.2, ?_⟩⟩
          left_inv := fun k => rfl
          right_inv := fun k => rfl }
      · rw [MulAction.mem_stabilizer_iff]; exact ((hK k.1).1 k.2).2
      · have := k.2; rw [MulAction.mem_stabilizer_iff] at this; exact this
    rw [h3, Set.ncard_coe_finset] at h2
    rw [h4, ← h1, h2, mul_comm]
  · intro g hg x hx
    obtain ⟨h, hh, rfl⟩ := (hO x).1 hx
    exact (hO _).2 ⟨g * h, G.mul_mem hg hh, rfl⟩

lemma sup_closure (X : Set (Perm α)) (T : Finset α) (h : ∀ g ∈ X, ∀ x, x ∉ T → g x = x) :
    Sup (Subgroup.closure X) T := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => intro x _; rfl
  | mul g g' _ _ ih ih' => intro x hx; rw [Perm.mul_apply, ih' x hx, ih x hx]
  | inv g _ ih => intro x hx; rw [Perm.inv_eq_iff_eq]; exact (ih x hx).symm

lemma ab_closure (X : Set (Perm α)) (h : ∀ g ∈ X, ∀ g' ∈ X, g * g' = g' * g) :
    Ab (Subgroup.closure X) := by
  intro g hg g' hg'
  have := (Subgroup.closureCommGroupOfComm h).mul_comm ⟨g, hg⟩ ⟨g', hg'⟩
  exact congrArg Subtype.val this

theorem bound : ∀ t, ∀ (T : Finset α) (G : Subgroup (Perm α)), T.card = t → Ab G → Sup G T →
    Nat.card G ≤ F t ∧ (Ev G → Nat.card G ≤ m t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro T G hT hab hsup
    rcases Finset.eq_empty_or_nonempty T with hE | ⟨a, ha⟩
    · subst hE
      have hbot : G = ⊥ := by
        rw [Subgroup.eq_bot_iff_forall]
        intro g hg
        ext x
        exact hsup g hg x (Finset.notMem_empty x)
      subst hbot
      simp at hT; subst hT
      simp [F, m]
    · obtain ⟨K, O, haO, hOT, hKG, hKs, hcard, hpres, htrans⟩ := split G hab T hsup a ha
      have hKab : Ab K := fun g hg h hh => hab g (hKG hg) h (hKG hh)
      have hs1 : 1 ≤ O.card := Finset.card_pos.2 ⟨a, haO⟩
      have hst : O.card ≤ t := hT ▸ Finset.card_le_card hOT
      have hT' : (T \ O).card = t - O.card := by rw [Finset.card_sdiff_of_subset hOT, hT]
      have hK := ih (t - O.card) (by omega) (T \ O) K hT' hKab hKs
      constructor
      · have := F_all O.card hs1 (t - O.card)
        rw [show t - O.card + O.card = t by omega] at this
        rw [hcard]; nlinarith [hK.1]
      · intro hev
        have hKev : Ev K := fun g hg => hev g (hKG hg)
        have hK2 := hK.2 hKev
        rcases Nat.lt_or_ge O.card 3 with h3 | h3
        · rcases (show O.card = 1 ∨ O.card = 2 by omega) with h1 | h2
          · rw [hcard, h1, one_mul]
            rw [h1] at hK2
            have := m_mono (t - 1)
            rw [show t - 1 + 1 = t by omega] at this
            omega
          · obtain ⟨x, y, hxy, hO⟩ := Finset.card_eq_two.1 h2
            obtain ⟨b, hba, hOb⟩ : ∃ b, b ≠ a ∧ O = {a, b} := by
              rw [hO] at haO
              simp only [Finset.mem_insert, Finset.mem_singleton] at haO
              rcases haO with rfl | rfl
              · exact ⟨y, hxy.symm, hO⟩
              · exact ⟨x, hxy, by rw [hO, Finset.pair_comm]⟩
            have hbO : b ∈ O := by rw [hOb]; simp
            obtain ⟨g0, hg0, hg0a⟩ := htrans b hbO
            have hg0b : g0 b = a := by
              have := hpres g0 hg0 b hbO
              rw [hOb] at this
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with h | h
              · exact h
              · exact absurd (g0.injective (h.trans hg0a.symm)) hba
            have hKfix : ∀ k ∈ K, k a = a ∧ k b = b := by
              intro k hk
              refine ⟨hKs k hk a ?_, hKs k hk b ?_⟩ <;> simp [haO, hbO]
            let h := g0 * swap a b
            have hh_sign : Perm.sign h = -1 := by
              show Perm.sign (g0 * swap a b) = -1
              rw [map_mul, hev g0 hg0, Perm.sign_swap hba.symm, one_mul]
            have hh_fix : ∀ x, x ∉ T \ O → h x = x := by
              intro x hx
              rw [Finset.mem_sdiff, not_and_or, not_not] at hx
              by_cases hxa : x = a
              · subst hxa; simp [h, hg0b]
              by_cases hxb : x = b
              · subst hxb; simp [h, hg0a]
              have hxO : x ∉ O := by rw [hOb]; simp [hxa, hxb]
              simp only [h, Perm.mul_apply, swap_apply_of_ne_of_ne hxa hxb]
              exact hsup g0 hg0 x (by tauto)
            have hcomm : ∀ k ∈ K, k * h = h * k := by
              intro k hk
              have e1 := hab k (hKG hk) g0 hg0
              have e2 : k * swap a b = swap a b * k := by
                have := swap_apply_apply k a b
                rw [(hKfix k hk).1, (hKfix k hk).2] at this
                calc k * swap a b = k * swap a b * k⁻¹ * k := by group
                  _ = swap a b * k := by rw [← this]
              calc k * h = (k * g0) * swap a b := by simp only [h, mul_assoc]
                _ = g0 * (k * swap a b) := by rw [e1, mul_assoc]
                _ = h * k := by rw [e2]; simp only [h, mul_assoc]
            let H := Subgroup.closure ((K : Set (Perm α)) ∪ {h})
            have hHab : Ab H := by
              apply ab_closure
              intro g hg g' hg'
              rcases hg with hg | hg <;> rcases hg' with hg' | hg'
              · exact hKab g hg g' hg'
              · rw [Set.mem_singleton_iff] at hg'; subst hg'; exact hcomm g hg
              · rw [Set.mem_singleton_iff] at hg; subst hg; exact (hcomm g' hg').symm
              · rw [Set.mem_singleton_iff] at hg hg'; rw [hg, hg']
            have hHs : Sup H (T \ O) := by
              apply sup_closure
              intro g hg
              rcases hg with hg | hg
              · exact hKs g hg
              · rw [Set.mem_singleton_iff] at hg; subst hg; exact hh_fix
            have hKH : K ≤ H := fun k hk => Subgroup.subset_closure (Or.inl hk)
            have hhH : h ∈ H := Subgroup.subset_closure (Or.inr rfl)
            have hH := (ih (t - O.card) (by omega) (T \ O) H hT' hHab hHs).1
            have hdvd := Subgroup.card_dvd_of_le hKH
            obtain ⟨c, hc⟩ := hdvd
            have hHpos : 0 < Nat.card H := Nat.card_pos
            have hc2 : 2 ≤ c := by
              by_contra hlt
              have hc1 : c = 1 := by
                rcases (show c = 0 ∨ c = 1 by omega) with h0 | h1
                · rw [h0] at hc; omega
                · exact h1
              rw [hc1, mul_one] at hc
              have := Subgroup.eq_of_le_of_card_ge hKH (le_of_eq hc)
              have hhK : h ∈ K := this ▸ hhH
              have := hKev h hhK
              rw [hh_sign] at this
              exact absurd this (by decide)
            have := F_le_m (t - 2)
            rw [show t - 2 + 2 = t by omega] at this
            rw [h2] at hH
            rw [hcard, h2]
            nlinarith
        · have := m_all O.card h3 (t - O.card)
          rw [show t - O.card + O.card = t by omega] at this
          rw [hcard]; nlinarith


/-- There is a set of k pairwise commuting even permutations of α. -/
def Q (α : Type) [DecidableEq α] [Fintype α] (k : ℕ) : Prop :=
  ∃ S : Finset (Perm α), S.card = k ∧ (∀ x ∈ S, Perm.sign x = 1) ∧
    ∀ x ∈ S, ∀ y ∈ S, x * y = y * x

lemma Q_one (α : Type) [DecidableEq α] [Fintype α] : Q α 1 :=
  ⟨{1}, by simp, by simp, by simp⟩

lemma Q_prod {α β : Type} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β] {p q : ℕ}
    (h1 : Q α p) (h2 : Q β q) : Q (α ⊕ β) (p * q) := by
  obtain ⟨S, hS, hSe, hSc⟩ := h1
  obtain ⟨T, hT, hTe, hTc⟩ := h2
  refine ⟨(S ×ˢ T).image (fun z => Perm.sumCongr z.1 z.2), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective, Finset.card_product, hS, hT]
    intro z w h
    exact Perm.sumCongrHom_injective (α := α) (β := β) h
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    rw [Perm.sign_sumCongr, hSe _ (Finset.mem_product.1 hz).1, hTe _ (Finset.mem_product.1 hz).2,
      mul_one]
  · intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    rw [Perm.sumCongr_mul, Perm.sumCongr_mul,
      hSc _ (Finset.mem_product.1 hz).1 _ (Finset.mem_product.1 hw).1,
      hTc _ (Finset.mem_product.1 hz).2 _ (Finset.mem_product.1 hw).2]

lemma Q_congr {α β : Type} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β] {k : ℕ}
    (e : α ≃ β) (h : Q α k) : Q β k := by
  obtain ⟨S, hS, hSe, hSc⟩ := h
  refine ⟨S.image e.permCongr, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ e.permCongr.injective, hS]
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    rw [Perm.sign_permCongr, hSe _ hz]
  · intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    rw [← Equiv.permCongr_mul, ← Equiv.permCongr_mul, hSc _ hz _ hw]

lemma Q3 : Q (Fin 3) 3 :=
  ⟨Finset.univ.filter (fun g => Perm.sign g = 1), by decide +kernel,
    fun x hx => (Finset.mem_filter.1 hx).2, by decide +kernel⟩

lemma Q4 : Q (Fin 4) 4 :=
  ⟨Finset.univ.filter (fun g => Perm.sign g = 1 ∧ g * g = 1), by decide +kernel,
    fun x hx => (Finset.mem_filter.1 hx).2.1, by decide +kernel⟩

lemma Q5 : Q (Fin 5) 5 :=
  ⟨Finset.univ.filter (fun g => g * finRotate 5 = finRotate 5 * g), by decide +kernel,
    by decide +kernel, by decide +kernel⟩

lemma Qm : ∀ n, Q (Fin n) (m n) := by
  refine ind3 (fun n => Q (Fin n) (m n)) (fun j hj => ?_) (fun j hj ih => ?_)
  · interval_cases j
    · exact Q_one _
    · exact Q_one _
    · exact Q_one _
    · exact Q3
    · exact Q4
    · exact Q5
    · exact (Q_congr finSumFinEquiv (Q_prod Q3 Q3) : Q (Fin (3 + 3)) (3 * 3))
    · exact (Q_congr finSumFinEquiv (Q_prod Q4 Q3) : Q (Fin (4 + 3)) (4 * 3))
    · exact (Q_congr finSumFinEquiv (Q_prod Q4 Q4) : Q (Fin (4 + 4)) (4 * 4))
  · show Q (Fin (j + 3)) (m (j + 3))
    have ih' : Q (Fin j) (m j) := ih
    rw [m_step j hj, mul_comm]
    exact Q_congr finSumFinEquiv (Q_prod ih' Q3)

lemma clique_le (n k : ℕ) (h : IsCliqueSize n k) : k + 1 ≤ m n := by
  obtain ⟨S, hk, h1, hc⟩ := h
  let X : Set (Perm (Fin n)) :=
    (fun x : alternatingGroup (Fin n) => (x : Perm (Fin n))) '' (S : Set (alternatingGroup (Fin n)))
  have hXc : ∀ g ∈ X, ∀ g' ∈ X, g * g' = g' * g := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact congrArg Subtype.val (hc x hx y hy)
  have hle : Subgroup.closure X ≤ alternatingGroup (Fin n) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hev : Ev (Subgroup.closure X) := fun g hg => Perm.mem_alternatingGroup.1 (hle hg)
  have hb := (bound n Finset.univ (Subgroup.closure X) (by simp) (ab_closure X hXc)
    (fun g _ x hx => absurd (Finset.mem_univ x) hx)).2 hev
  have h1X : (1 : Perm (Fin n)) ∉ X := by
    rintro ⟨x, hx, hx1⟩
    have : x = 1 := Subtype.ext hx1
    exact h1 (this ▸ hx)
  have hsub : insert 1 X ⊆ ((Subgroup.closure X : Subgroup (Perm (Fin n))) : Set (Perm (Fin n))) := by
    intro g hg
    rcases hg with rfl | hg
    · exact (Subgroup.closure X).one_mem
    · exact Subgroup.subset_closure hg
  have hXn : X.ncard = k := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset, hk]
  have h3 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem h1X (Set.toFinite _), hXn] at h3
  have h4 : Nat.card (Subgroup.closure X) =
      ((Subgroup.closure X : Subgroup (Perm (Fin n))) : Set (Perm (Fin n))).ncard :=
    Nat.card_coe_set_eq _
  omega

lemma clique_ex (n : ℕ) : IsCliqueSize n (m n - 1) := by
  classical
  obtain ⟨S, hS, he, hc⟩ := Qm n
  obtain ⟨S', hS', hc', h1⟩ : ∃ S' ⊆ S, S'.card = m n - 1 ∧ (1 : Perm (Fin n)) ∉ S' := by
    by_cases h : (1 : Perm (Fin n)) ∈ S
    · exact ⟨S.erase 1, Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem h, hS],
        Finset.notMem_erase _ _⟩
    · have hpos : 0 < S.card := hS ▸ m_pos n
      obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
      exact ⟨S.erase x, Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem hx, hS],
        fun h' => h (Finset.mem_of_mem_erase h')⟩
  refine ⟨S'.subtype (fun g => g ∈ alternatingGroup (Fin n)), ?_, ?_, ?_⟩
  · rw [Finset.card_subtype, Finset.filter_true_of_mem, hc']
    intro x hx
    exact Perm.mem_alternatingGroup.2 (he x (hS' hx))
  · rw [Finset.mem_subtype]
    exact h1
  · intro x hx y hy
    rw [Finset.mem_subtype] at hx hy
    exact Subtype.ext (hc _ (hS' hx) _ (hS' hy))

lemma a_eq (n : ℕ) : a n = m n - 1 :=
  IsGreatest.csSup_eq ⟨clique_ex n, fun k hk => by have := clique_le n k hk; omega⟩

lemma az (n : ℕ) : (a n : ℤ) = (m n : ℤ) - 1 := by
  rw [a_eq]
  have := m_pos n
  omega

lemma recur (j : ℕ) : (a (j + 10) : ℤ) = a (j + 9) + 3 * a (j + 7) - 3 * a (j + 6) := by
  rw [az, az, az, az, m_step (j + 7) (by omega), m_step (j + 6) (by omega)]
  push_cast
  ring

open PowerSeries in
lemma gf : PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) * (3 * X ^ 3 - 1)) =
    (- X ^ 3 * (X ^ 6 - X ^ 5 + 2 * X ^ 3 - X ^ 2 - X - 2) : PowerSeries ℤ) := by
  rw [show ((X - 1) * (3 * X ^ 3 - 1) : ℤ⟦X⟧) =
      1 - X ^ 1 - X ^ 3 - X ^ 3 - X ^ 3 + X ^ 4 + X ^ 4 + X ^ 4 by ring,
    show (-X ^ 3 * (X ^ 6 - X ^ 5 + 2 * X ^ 3 - X ^ 2 - X - 2) : ℤ⟦X⟧) =
      X ^ 8 - X ^ 9 - X ^ 6 - X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 3 by ring]
  ext n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
  rcases lt_or_ge n 10 with h | h
  · interval_cases n <;> simp [az, m]
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 10 := ⟨n - 10, by omega⟩
    have r := recur j
    rw [if_pos (show 1 ≤ j + 10 by omega), if_pos (show 3 ≤ j + 10 by omega),
      if_pos (show 4 ≤ j + 10 by omega), show j + 10 - 1 = j + 9 by omega,
      show j + 10 - 3 = j + 7 by omega, show j + 10 - 4 = j + 6 by omega,
      if_neg (show ¬ j + 10 = 8 by omega), if_neg (show ¬ j + 10 = 9 by omega),
      if_neg (show ¬ j + 10 = 6 by omega), if_neg (show ¬ j + 10 = 5 by omega),
      if_neg (show ¬ j + 10 = 4 by omega), if_neg (show ¬ j + 10 = 3 by omega)]
    linarith

theorem main_proof : type_of% @OMA.S_oeis_a135909_c2.main := by
  refine ⟨gf, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 10 := ⟨n - 10, by omega⟩
    exact recur j
  · simp [az, m]
  · simp [az, m]
  · simp [az, m]

end OMA.P_oeis_a135909_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a135909_c2.main := OMA.P_oeis_a135909_c2.main_proof

import OMAStatements.S_mo_234209
import Mathlib

namespace OMA_H_S
open OMA.S_mo_234209 Cardinal Ordinal

variable {Z : Type} {F : Filter Z}

lemma pos_mono {S T : Set Z} (h : Pos F S) (hs : S ⊆ T) : Pos F T :=
  Filter.Frequently.mono h (fun _ hz => hs hz)

lemma forces_iff (a : Ordinal.{0}) (S : Set Z) (f : Z → Ordinal.{0}) : Forces F a S f ↔
  (∀ b, ∀ _ : b < a, ∀ T ⊆ S, Pos F T →
    ∃ U ⊆ T, Pos F U ∧ ∃ g, LtOn F U g f ∧ Forces F b U g) ∧
  (∀ g, ∀ T ⊆ S, Pos F T → LtOn F T g f →
    ∃ U ⊆ T, Pos F U ∧ ∃ b, ∃ _ : b < a, Forces F b U g) := by
  rw [Forces]

lemma forces_mono {a : Ordinal.{0}} {S T : Set Z} {f} (h : Forces F a S f) (hs : T ⊆ S) :
    Forces F a T f := by
  rw [forces_iff] at h ⊢
  exact ⟨fun b hb U hU => h.1 b hb U (hU.trans hs), fun g U hU => h.2 g U (hU.trans hs)⟩

lemma ltOn_mono {S T : Set Z} {g f} (h : LtOn F S g f) (hs : T ⊆ S) : LtOn F T g f :=
  h.mono (fun _ hz hT => hz (hs hT))

/- forced values of functions that agree a.e. on S are equal -/
lemma uniq (a : Ordinal.{0}) : ∀ (b : Ordinal.{0}) (S : Set Z) (f f' : Z → Ordinal.{0}),
    Pos F S → (∀ᶠ z in F, z ∈ S → f z = f' z) → Forces F a S f → Forces F b S f' → a = b := by
  induction a using WellFoundedLT.induction with
  | ind a IH =>
    intro b S f f' hS he ha hb
    rcases lt_trichotomy a b with h | h | h
    · exfalso
      rw [forces_iff] at ha hb
      obtain ⟨U, hUS, hU, g, hg, hga⟩ := hb.1 a h S subset_rfl hS
      have hgf : LtOn F U g f := by
        filter_upwards [hg, he] with z h1 h2 hz
        rw [h2 (hUS hz)]; exact h1 hz
      obtain ⟨V, hVU, hV, c, hc, hgc⟩ := ha.2 g U hUS hU hgf
      have := IH c hc a V g g hV (Filter.Eventually.of_forall (fun _ _ => rfl)) hgc (forces_mono hga hVU)
      exact hc.ne this
    · exact h
    · exfalso
      rw [forces_iff] at ha hb
      obtain ⟨U, hUS, hU, g, hg, hgb⟩ := ha.1 b h S subset_rfl hS
      have hgf : LtOn F U g f' := by
        filter_upwards [hg, he] with z h1 h2 hz
        rw [← h2 (hUS hz)]; exact h1 hz
      obtain ⟨V, hVU, hV, c, hc, hgc⟩ := hb.2 g U hUS hU hgf
      have := IH b h c V g g hV (Filter.Eventually.of_forall (fun _ _ => rfl)) (forces_mono hgb hVU) hgc
      exact hc.ne this.symm

lemma bound (S : Set Z) (a : Ordinal.{0}) (k : Cardinal.{0}) [Infinite Z]
    (hS : Pos F S) (h : Forces F a S fun _ => (ℵ₁ : Cardinal.{0}).ord) :
    a.card ≤ 2 ^ #Z := by
  classical
  have key : ∀ b : Set.Iio a, ∃ p : Set Z × (Z → Set.Iio (ℵ₁ : Cardinal.{0}).ord),
      p.1 ⊆ S ∧ Pos F p.1 ∧ Forces F b.1 p.1 (fun z => (p.2 z).1) := by
    intro b
    rw [forces_iff] at h
    obtain ⟨U, hUS, hU, g, hg, hgb⟩ := h.1 b.1 b.2 S subset_rfl hS
    have h0 : (0 : Ordinal) < (ℵ₁ : Cardinal.{0}).ord := by
      rw [Cardinal.lt_ord]; simpa using aleph_pos 1
    let g' : Z → Set.Iio (ℵ₁ : Cardinal.{0}).ord := fun z =>
      if hz : g z < (ℵ₁ : Cardinal.{0}).ord then ⟨g z, hz⟩ else ⟨0, h0⟩
    refine ⟨(U, g'), hUS, hU, ?_⟩
    have he : ∀ᶠ z in F, z ∈ U → g z = (g' z).1 := by
      filter_upwards [hg] with z h1 hz
      simp only [g', dif_pos (h1 hz)]
    rw [forces_iff] at hgb ⊢
    constructor
    · intro c hc T hT hTp
      obtain ⟨V, hVT, hV, e, he1, he2⟩ := hgb.1 c hc T hT hTp
      refine ⟨V, hVT, hV, e, ?_, he2⟩
      filter_upwards [he1, he] with z h1 h2 hz
      rw [← h2 (hT (hVT hz))]; exact h1 hz
    · intro e T hT hTp hlt
      refine hgb.2 e T hT hTp ?_
      filter_upwards [hlt, he] with z h1 h2 hz
      rw [h2 (hT hz)]; exact h1 hz
  choose p hpS hpP hpF using key
  have inj : Function.Injective p := by
    intro b c hbc
    have h1 := hpF b
    have h2 := hpF c
    rw [← hbc] at h2
    exact Subtype.ext (uniq b.1 c.1 _ _ _ (hpP b) (Filter.Eventually.of_forall (fun _ _ => rfl)) h1 h2)
  have hle := Cardinal.mk_le_of_injective inj
  rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_prod, Cardinal.mk_set, Cardinal.mk_arrow] at hle
  simp only [Cardinal.mk_Iio_ordinal, Cardinal.card_ord, Cardinal.lift_lift, Cardinal.lift_power,
    Cardinal.lift_aleph, Ordinal.lift_one, Cardinal.lift_two, Cardinal.lift_id'] at hle
  have hZ : ℵ₀ ≤ #Z := Cardinal.aleph0_le_mk Z
  have h1 : (ℵ₁ : Cardinal.{1}) ^ Cardinal.lift.{1} #Z ≤ 2 ^ Cardinal.lift.{1} #Z := by
    have hZ' : ℵ₀ ≤ Cardinal.lift.{1} #Z := by simpa using hZ
    have : (ℵ₁ : Cardinal.{1}) ≤ 2 ^ Cardinal.lift.{1} #Z := by
      have e : (ℵ₁ : Cardinal.{1}) ≤ 2 ^ ℵ₀ := by
        rw [← succ_aleph0]
        exact Order.succ_le_of_lt (Cardinal.cantor ℵ₀)
      exact e.trans (Cardinal.power_le_power_left two_ne_zero hZ')
    refine (Cardinal.power_le_power_right this).trans ?_
    rw [← Cardinal.power_mul, Cardinal.mul_eq_self hZ']
  have h2 : Cardinal.lift.{1} a.card ≤ Cardinal.lift.{1} (2 ^ #Z) := by
    refine hle.trans ?_
    rw [Cardinal.lift_power, Cardinal.lift_two]
    refine (mul_le_mul' le_rfl h1).trans ?_
    have : ℵ₀ ≤ (2 : Cardinal.{1}) ^ Cardinal.lift.{1} #Z :=
      (by simpa using hZ : ℵ₀ ≤ Cardinal.lift.{1} #Z).trans (Cardinal.cantor _).le
    rw [Cardinal.mul_eq_self this]
  exact Cardinal.lift_le.1 h2

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_234209.main := by
  open OMA.S_mo_234209 Cardinal Ordinal in
  have h3 : ∀ (F : Filter (ℵ₁ : Cardinal.{0}).ord.ToType) (S) (n : ℕ),
      Pos F S → ForcesJ F S (ℵ_ n).ord → ℵ_ n ≤ (2 : Cardinal.{0}) ^ (ℵ₁ : Cardinal.{0}) := by
    intro F S n hS h
    have : Infinite (ℵ₁ : Cardinal.{0}).ord.ToType := by
      rw [Cardinal.infinite_iff, Cardinal.mk_toType, Cardinal.card_ord]
      exact aleph0_le_aleph 1
    have := OMA_H_S.bound S _ 0 hS h
    rwa [Cardinal.card_ord, Cardinal.mk_toType, Cardinal.card_ord] at this
  refine ⟨?_, ?_, h3, ?_⟩
  · intro Z F S f a b hS ha hb
    exact OMA_H_S.uniq a b S f f hS (Filter.Eventually.of_forall (fun _ _ => rfl)) ha hb
  · intro Z _ F S a hS h
    exact OMA_H_S.bound S a 0 hS h
  · rintro h2 ⟨F, S, n, _, hS, hn, h⟩
    have := h3 F S n hS h
    rw [h2, Cardinal.aleph_le_aleph] at this
    have : n ≤ 2 := by exact_mod_cast this
    omega

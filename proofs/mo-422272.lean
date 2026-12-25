import OMAStatements.S_mo_422272
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_422272.main := by
  intro κ μ hκ hunc P _ p0 C hcl hden hC A a ha hA hB
  classical
  let K := κ.ord.ToType
  have wf : WellFounded (fun x y : K => x < y) := wellFounded_lt
  let R : Set K → (y : K) → (∀ z, z < y → P × K) → P × K → Prop := fun t y rec v =>
    v.1 ≤ p0 ∧ (∀ z (h : z < y), z ∈ t → v.1 ≤ (rec z h).1) ∧ y < v.2 ∧ C v.1 v.2
  let f : Set K → K → P × K := fun t => wf.fix (fun y rec =>
    @Classical.epsilon (P × K) ⟨(p0, y)⟩ (R t y rec))
  have feq : ∀ t y, f t y = @Classical.epsilon (P × K) ⟨(p0, y)⟩ (R t y (fun z _ => f t z)) := by
    intro t y
    exact wf.fix_eq _ y
  have congr : ∀ t u : Set K, ∀ y, (∀ z < y, (z ∈ t ↔ z ∈ u)) → f t y = f u y := by
    intro t u y
    induction y using wf.induction with
    | h y ih =>
      intro htu
      rw [feq t, feq u]
      have : R t y (fun z _ => f t z) = R u y (fun z _ => f u z) := by
        funext v
        apply propext
        have key : ∀ z, z < y → f t z = f u z := fun z hz =>
          ih z hz (fun w hw => htu w (hw.trans hz))
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨h1, fun z hz hzu => ?_, h3, h4⟩
          show v.1 ≤ (f u z).1
          rw [← key z hz]
          exact h2 z hz ((htu z hz).2 hzu)
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨h1, fun z hz hzt => ?_, h3, h4⟩
          show v.1 ≤ (f t z).1
          rw [key z hz]
          exact h2 z hz ((htu z hz).1 hzt)
      rw [this]
  have : NoMaxOrder K := Cardinal.noMaxOrder hκ.aleph0_le
  have bdd : ∀ α : K, ∃ x : K, ∀ y ∈ a α, (f (a α) y).2 < x := by
    intro α
    obtain ⟨b, hb⟩ := ha α
    have h1 : Cardinal.mk (a α) < κ :=
      lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset (show a α ⊆ Set.Iio b from hb))
        (Cardinal.mk_Iio_ord_toType b)
    by_contra hcon
    push Not at hcon
    have hc : IsCofinal ((fun y => (f (a α) y).2) '' a α) := by
      intro x
      obtain ⟨y, hy, hxy⟩ := hcon x
      exact ⟨_, ⟨y, hy, rfl⟩, hxy⟩
    have h2 := Order.cof_le hc
    have h3 : Order.cof K = κ := by
      show Order.cof κ.ord.ToType = κ
      rw [Ordinal.cof_toType, hκ.cof_ord]
    rw [h3] at h2
    exact absurd (h2.trans Cardinal.mk_image_le) (not_le.2 h1)
  choose h hh using bdd
  obtain ⟨g, hgA, hg⟩ := hA h
  obtain ⟨B, hne, hcard, hlt, hcof, hseg⟩ := hB g hgA
  have small : ∀ y ∈ B, (f B y).2 < g := by
    intro y hy
    obtain ⟨b, hbB, hyb⟩ := hcof y (hlt y hy)
    obtain ⟨α, hα, haα⟩ := hseg b (hlt b hbB)
    have hya : y ∈ a α := by rw [haα]; exact ⟨hy, hyb⟩
    have : f B y = f (a α) y := by
      apply congr
      intro z hz
      rw [haα]
      exact ⟨fun hzB => ⟨hzB, hz.trans hyb⟩, fun h => h.1⟩
    rw [this]
    exact (hh α y hya).trans (hg α hα)
  have good : ∀ y, y ∈ B → R B y (fun z _ => f B z) (f B y) := by
    intro y
    induction y using wf.induction with
    | h y ih =>
      intro hy
      rw [feq B y]
      apply Classical.epsilon_spec (p := R B y (fun z _ => f B z))
      let s : Set K := B ∩ Set.Iio y
      have hs : Cardinal.mk s ≤ μ :=
        (Cardinal.mk_le_mk_of_subset Set.inter_subset_left).trans hcard
      have anti : Antitone (fun i : s => (f B i.1).1) := by
        intro i j hij
        rcases eq_or_lt_of_le hij with e | e
        · rw [e]
        · exact (ih j.1 j.2.2 j.2.1).2.1 i.1 e i.2.1
      obtain ⟨q, hq0, hq⟩ := hcl s hs _ anti (fun i => (ih i.1 i.2.2 i.2.1).1)
      obtain ⟨q', g', hq', hyg, hCq⟩ := hden q hq0 y
      exact ⟨(q', g'), hq'.trans hq0, fun z hz hzB => hq'.trans (hq ⟨z, hzB, hz⟩), hyg, hCq⟩
  have anti : Antitone (fun i : B => (f B i.1).1) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with e | e
    · rw [e]
    · exact (good j.1 j.2).2.1 i.1 e i.2
  obtain ⟨q, hq0, hq⟩ := hcl B hcard _ anti (fun i => (good i.1 i.2).1)
  refine ⟨q, g, hq0, hgA, hC q g hq0 (fun x hx => ?_)⟩
  obtain ⟨y, hyB, hxy⟩ := hcof x hx
  exact ⟨(f B y).2, (f B y).1, hxy.trans (good y hyB).2.2.1, small y hyB,
    (good y hyB).2.2.2, hq ⟨y, hyB⟩⟩

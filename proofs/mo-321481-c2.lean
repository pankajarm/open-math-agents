import OMAStatements.S_mo_321481_c2
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Fintype.EquivFin

open OMA.S_mo_321481_c2 Filter Ultrafilter

theorem OMA.solution : type_of% @OMA.S_mo_321481_c2.main := by
  classical
  intro J _ x e
  have uniq : ∀ u, point u → proj u = x → sigma u →
      ∀ a, @MeasurableSet _ (baire J) a → (u a ↔ e a) := by
    intro u pt px su a ha
    change u a ↔ x ∈ a
    refine MeasurableSpace.generateFrom_induction _ (fun a _ => u a ↔ x ∈ a) ?_ ?_ ?_ ?_ a ha
    · rintro a ⟨i,rfl⟩ _
      exact show i ∈ proj u ↔ i ∈ x from px ▸ Iff.rfl
    · exact iff_of_false pt.1 (Set.notMem_empty x)
    · intro a hm ih
      exact (pt.2.1 a hm).trans (not_congr ih)
    · intro f hm ih
      rw [su f hm, Set.mem_iUnion]
      exact exists_congr ih
  refine ⟨⟨⟨Set.notMem_empty x, fun _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩,
    rfl, fun _ _ => Set.mem_iUnion⟩, uniq, ?_⟩
  let j := Infinite.natEmbedding J
  let y : ℕ → Set J := fun n => {i | if j n = i then i ∉ x else i ∈ x}
  let u : Set (Set J) → Prop := fun a => y ⁻¹' a ∈ hyperfilter ℕ
  have pt : point u := by
    refine ⟨?_, fun _ _ => compl_mem_iff_notMem, fun _ _ _ _ => inter_mem_iff⟩
    intro h
    obtain ⟨n,hn⟩ := Ultrafilter.nonempty_of_mem (show y ⁻¹' ∅ ∈ hyperfilter ℕ from h)
    exact hn
  have px : proj u = x := by
    ext i
    have large : {n | j n ≠ i} ∈ (hyperfilter ℕ : Filter ℕ) :=
      ((Set.finite_singleton i).preimage_embedding j).compl_mem_hyperfilter
    change y ⁻¹' cylinder i ∈ (hyperfilter ℕ : Filter ℕ) ↔ i ∈ x
    constructor
    · intro h
      obtain ⟨n,hy,hn⟩ := Filter.nonempty_of_mem (inter_mem h large)
      have h' : (if j n = i then i ∉ x else i ∈ x) := hy
      rw [if_neg (show j n ≠ i from hn)] at h'
      exact h'
    · intro h
      exact mem_of_superset large fun n hn =>
        show (if j n = i then i ∉ x else i ∈ x) from by rw [if_neg (show j n ≠ i from hn)]; exact h
  let f : ℕ → Set (Set J) := fun n =>
    if j n ∈ x then (cylinder (j n))ᶜ else cylinder (j n)
  have mf (n) : @MeasurableSet _ (baire J) (f n) := by
    have h : @MeasurableSet _ (baire J) (cylinder (j n)) :=
      MeasurableSpace.measurableSet_generateFrom ⟨j n,rfl⟩
    unfold f
    split
    · exact h.compl
    · exact h
  have mx : @MeasurableSet _ (baire J) (⋃ n, f n) := MeasurableSet.iUnion mf
  have ux : u (⋃ n, f n) := by
    change y ⁻¹' (⋃ n, f n) ∈ (hyperfilter ℕ : Filter ℕ)
    apply mem_of_superset univ_mem
    intro n _
    apply Set.mem_iUnion.mpr
    refine ⟨n, ?_⟩
    by_cases h : j n ∈ x <;> simp [f,h,cylinder,y]
  have ex : ¬e (⋃ n, f n) := by
    intro h
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
    by_cases hx : j n ∈ x <;> simp [f,hx,cylinder] at hn
  exact ⟨u,pt,px,fun su => ex ((uniq _ pt px su _ mx).mp ux),_,mx,ux,ex⟩

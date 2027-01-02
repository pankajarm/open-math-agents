import OMAStatements.S_opg_a_diagram_about_funcoids_and_reloids_c2
import Mathlib

namespace OMAProof.S_opg_a_diagram_about_funcoids_and_reloids_c2

open OMA.S_opg_a_diagram_about_funcoids_and_reloids_c2
open Filter Set

variable {A B : Type*}

theorem le_def (f g : Funcoid A B) : f ≤ g ↔ ∀ X Y, f.rel X Y → g.rel X Y := Iff.rfl

theorem fext {f g : Funcoid A B} (h : ∀ X Y, f.rel X Y ↔ g.rel X Y) : f = g :=
  le_antisymm (fun X Y q => (h X Y).1 q) (fun X Y q => (h X Y).2 q)

theorem mono_left (f : Funcoid A B) {X X' : Set A} {Y : Set B} (h : X ⊆ X') (hf : f.rel X Y) : f.rel X' Y := by
  rw [← union_eq_self_of_subset_left h, f.union_left]; exact Or.inl hf

theorem mono_right (f : Funcoid A B) {X : Set A} {Y Y' : Set B} (h : Y ⊆ Y') (hf : f.rel X Y) : f.rel X Y' := by
  rw [← union_eq_self_of_subset_left h, f.union_right]; exact Or.inl hf

/-- The relations above `f`. -/
def Up (f : Funcoid A B) : Set (Set (A × B)) := {R | ∀ X Y, f.rel X Y → (X ×ˢ Y ∩ R).Nonempty}

theorem mem_of_up {f : Funcoid A B} {R : Set (A × B)} (h : R ∈ Up f) : R ∈ rldOut f :=
  mem_iInf_of_mem R (mem_iInf_of_mem h (mem_principal_self R))

theorem rldOut_eq (f : Funcoid A B) : rldOut f = generate (Up f) := by
  refine le_antisymm (le_generate_iff.2 fun R hR => mem_of_up hR) ?_
  exact le_iInf₂ fun R hR => le_principal_iff.2 (mem_generate_of_mem hR)

theorem point_right {f : Funcoid A B} {b : B} {S : Set (A × B)} (hS : S ∈ rldOut f) :
    ∀ X, f.rel X {b} → f.rel {a ∈ X | (a, b) ∈ S} {b} := by
  rw [rldOut_eq] at hS
  induction hS with
  | @basic R hR =>
    intro X hX
    by_contra hn
    have e : X = {a ∈ X | (a, b) ∈ R} ∪ {a ∈ X | (a, b) ∉ R} := by
      ext a; simp only [mem_union, mem_ofPred_eq]; tauto
    rw [e, f.union_left] at hX
    obtain ⟨⟨a, y⟩, ⟨h1, h2⟩, h3⟩ := hR _ _ (hX.resolve_left hn)
    simp only [mem_singleton_iff] at h2
    subst h2
    exact h1.2 h3
  | univ => intro X hX; simpa using hX
  | superset _ hst ih => exact fun X hX => mono_left f (fun a ha => ⟨ha.1, hst ha.2⟩) (ih X hX)
  | inter _ _ h1 h2 => exact fun X hX => mono_left f (fun a ha => ⟨ha.1.1, ha.1.2, ha.2⟩) (h2 _ (h1 X hX))

theorem point_left {f : Funcoid A B} {a : A} {S : Set (A × B)} (hS : S ∈ rldOut f) :
    ∀ Y, f.rel {a} Y → f.rel {a} {b ∈ Y | (a, b) ∈ S} := by
  rw [rldOut_eq] at hS
  induction hS with
  | @basic R hR =>
    intro Y hY
    by_contra hn
    have e : Y = {b ∈ Y | (a, b) ∈ R} ∪ {b ∈ Y | (a, b) ∉ R} := by
      ext b; simp only [mem_union, mem_ofPred_eq]; tauto
    rw [e, f.union_right] at hY
    obtain ⟨⟨x, b⟩, ⟨h1, h2⟩, h3⟩ := hR _ _ (hY.resolve_left hn)
    simp only [mem_singleton_iff] at h1
    subst h1
    exact h2.2 h3
  | univ => intro X hX; simpa using hX
  | superset _ hst ih => exact fun X hX => mono_right f (fun a ha => ⟨ha.1, hst ha.2⟩) (ih X hX)
  | inter _ _ h1 h2 => exact fun X hX => mono_right f (fun a ha => ⟨ha.1.1, ha.1.2, ha.2⟩) (h2 _ (h1 X hX))

theorem fin_right (f : Funcoid A B) (X : Set A) {Y : Set B} (hY : Y.Finite) : f.rel X Y → ∃ b ∈ Y, f.rel X {b} := by
  induction Y, hY using Set.Finite.induction_on with
  | empty => exact fun h => absurd h (f.empty_right X)
  | @insert b Y _ _ ih =>
    intro h
    rw [insert_eq, f.union_right] at h
    rcases h with h | h
    · exact ⟨b, mem_insert _ _, h⟩
    · obtain ⟨c, hc, hc'⟩ := ih h
      exact ⟨c, mem_insert_of_mem _ hc, hc'⟩

theorem fin_left (f : Funcoid A B) (Y : Set B) {X : Set A} (hX : X.Finite) : f.rel X Y → ∃ a ∈ X, f.rel {a} Y := by
  induction X, hX using Set.Finite.induction_on with
  | empty => exact fun h => absurd h (f.empty_left Y)
  | @insert b X _ _ ih =>
    intro h
    rw [insert_eq, f.union_left] at h
    rcases h with h | h
    · exact ⟨b, mem_insert _ _, h⟩
    · obtain ⟨c, hc, hc'⟩ := ih h
      exact ⟨c, mem_insert_of_mem _ hc, hc'⟩

theorem ne_left (f : Funcoid A B) {X : Set A} {Y : Set B} (h : f.rel X Y) : X.Nonempty := by
  rw [nonempty_iff_ne_empty]; rintro rfl; exact f.empty_left Y h

theorem ne_right (f : Funcoid A B) {X : Set A} {Y : Set B} (h : f.rel X Y) : Y.Nonempty := by
  rw [nonempty_iff_ne_empty]; rintro rfl; exact f.empty_right X h

theorem upper {f : Funcoid A B} {r : Filter (A × B)} (h : rldOut f ≤ r) : f ≤ other r := by
  intro X Y hXY
  by_cases hY : Y.Finite
  · obtain ⟨b, hb, hX⟩ := fin_right f X hY hXY
    refine Or.inl fun S hS => ?_
    obtain ⟨a, ha⟩ := ne_left f (point_right (h hS) X hX)
    exact ⟨(a, b), ⟨ha.1, hb⟩, ha.2⟩
  by_cases hX : X.Finite
  · obtain ⟨a, ha, hY⟩ := fin_left f Y hX hXY
    refine Or.inl fun S hS => ?_
    obtain ⟨b, hb⟩ := ne_right f (point_left (h hS) Y hY)
    exact ⟨(a, b), ⟨ha, hb.1⟩, hb.2⟩
  · exact Or.inr ⟨hX, hY⟩

theorem out_fcd (r : Filter (A × B)) : rldOut (fcd r) ≤ r := fun S hS => mem_of_up fun _ _ h => h S hS

/-- The funcoid of sets with infinite traces on two sequences. -/
def tr (i : ℕ → A) (j : ℕ → B) : Funcoid A B where
  rel X Y := {n | i n ∈ X}.Infinite ∧ {n | j n ∈ Y}.Infinite
  empty_left Y h := h.1 (by simp)
  empty_right X h := h.2 (by simp)
  union_left X X' Y := by
    have : {n | i n ∈ X ∪ X'} = {n | i n ∈ X} ∪ {n | i n ∈ X'} := rfl
    rw [this, infinite_union]; tauto
  union_right X Y Y' := by
    have : {n | j n ∈ Y ∪ Y'} = {n | j n ∈ Y} ∪ {n | j n ∈ Y'} := rfl
    rw [this, infinite_union]; tauto

theorem out_tr {i : ℕ → A} {j : ℕ → B} (hi : Function.Injective i) (hj : Function.Injective j) :
    rldOut (tr i j) = ⊥ := by
  have h1 : {z | ∃ m n, m < n ∧ z = (i m, j n)} ∈ Up (tr i j) := by
    rintro X Y ⟨hX, hY⟩
    obtain ⟨m, hm⟩ := hX.nonempty
    obtain ⟨n, hn, hmn⟩ := hY.exists_gt m
    exact ⟨(i m, j n), ⟨hm, hn⟩, m, n, hmn, rfl⟩
  have h2 : {z | ∃ m n, n ≤ m ∧ z = (i m, j n)} ∈ Up (tr i j) := by
    rintro X Y ⟨hX, hY⟩
    obtain ⟨n, hn⟩ := hY.nonempty
    obtain ⟨m, hm, hmn⟩ := hX.exists_gt n
    exact ⟨(i m, j n), ⟨hm, hn⟩, m, n, hmn.le, rfl⟩
  rw [← empty_mem_iff_bot]
  convert inter_mem (mem_of_up h1) (mem_of_up h2)
  symm
  rw [eq_empty_iff_forall_notMem]
  rintro z ⟨⟨m, n, h, rfl⟩, m', n', h', e⟩
  rw [Prod.mk.injEq] at e
  have := hi e.1
  have := hj e.2
  omega

theorem value (r : Filter (A × B)) : IsLUB {f : Funcoid A B | rldOut f ≤ r} (other r) := by
  refine ⟨fun f hf => upper hf, fun g hg X Y h => ?_⟩
  rcases h with h | ⟨hX, hY⟩
  · exact hg (out_fcd r) X Y h
  · have hm : tr (fun n => (hX.natEmbedding X n).1) (fun n => (hY.natEmbedding Y n).1) ∈
        {f : Funcoid A B | rldOut f ≤ r} := by
      rw [mem_ofPred_eq, out_tr]
      · exact bot_le
      · exact Subtype.val_injective.comp (hX.natEmbedding X).injective
      · exact Subtype.val_injective.comp (hY.natEmbedding Y).injective
    refine hg hm X Y ⟨?_, ?_⟩
    · convert infinite_univ (α := ℕ); simp
    · convert infinite_univ (α := ℕ); simp

theorem cof : other (cofinite : Filter (A × B)) = fcd cofinite := by
  refine fext fun X Y => ⟨?_, Or.inl⟩
  rintro (h | ⟨hX, hY⟩)
  · exact h
  · intro S hS
    have h1 : (X ×ˢ Y).Infinite := hX.prod_left hY.nonempty
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    refine h1 ((mem_cofinite.1 hS).subset fun z hz hz' => ?_)
    have : z ∈ X ×ˢ Y ∩ S := ⟨hz, hz'⟩
    rw [hn] at this; exact this

theorem guess (r : Filter (A × B)) : other r = topFuncoid A B ↔ r = ⊤ := by
  constructor
  · intro h
    rw [← top_le_iff]
    intro S hS
    rw [mem_top, eq_univ_iff_forall]
    rintro ⟨a, b⟩
    have h1 : (other r).rel {a} {b} := by rw [h]; exact ⟨singleton_nonempty a, singleton_nonempty b⟩
    rcases h1 with h1 | h1
    · obtain ⟨⟨x, y⟩, ⟨h2, h3⟩, h4⟩ := h1 S hS
      simp only [mem_singleton_iff] at h2 h3
      subst h2; subst h3; exact h4
    · exact absurd (finite_singleton a) h1.1
  · rintro rfl
    refine fext fun X Y => ⟨fun h => ⟨ne_left _ h, ne_right _ h⟩, ?_⟩
    rintro ⟨⟨a, ha⟩, b, hb⟩
    refine Or.inl fun S hS => ?_
    rw [mem_top] at hS
    subst hS
    exact ⟨(a, b), ⟨ha, hb⟩, mem_univ _⟩

/-- The adjunction between `(FCD)` and `(RLD)_in`. -/
theorem adj (f : Funcoid A B) (r : Filter (A × B)) : fcd r ≤ f ↔ r ≤ rldIn f := by
  constructor
  · intro h
    rw [le_iff_ultrafilter]
    intro u hu
    have hp : ∀ X ∈ u.map Prod.fst, ∀ Y ∈ u.map Prod.snd, f.rel X Y := by
      intro X hX Y hY
      refine h X Y fun S hS => ?_
      have h1 : X ×ˢ Y ∈ u := inter_mem hX hY
      exact u.neBot.nonempty_of_mem (inter_mem h1 (hu hS))
    have h1 : (u : Filter (A × B)) ≤ (u.map Prod.fst : Filter A) ×ˢ (u.map Prod.snd : Filter B) := by
      intro S hS
      obtain ⟨X, hX, Y, hY, hS⟩ := mem_prod_iff.1 hS
      exact mem_of_superset (inter_mem hX hY : X ×ˢ Y ∈ u) hS
    refine h1.trans ?_
    unfold rldIn
    exact le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le hp le_rfl))
  · intro h X Y hXY
    by_contra hn
    have h1 : (X ×ˢ Y)ᶜ ∈ rldIn f := by
      unfold rldIn
      simp only [mem_iSup]
      intro p q hpq
      by_cases hX : X ∈ p
      · have hY : Y ∉ q := fun hY => hn (hpq X hX Y hY)
        have hY' : Yᶜ ∈ q := Ultrafilter.compl_mem_iff_notMem.2 hY
        exact mem_of_superset (prod_mem_prod univ_mem hY') fun z hz hz' => hz.2 hz'.2
      · have hX' : Xᶜ ∈ p := Ultrafilter.compl_mem_iff_notMem.2 hX
        exact mem_of_superset (prod_mem_prod hX' univ_mem) fun z hz hz' => hz.1 hz'.1
    obtain ⟨z, hz, hz'⟩ := hXY _ (h h1)
    exact hz' hz

theorem other_le (f : Funcoid A B) (r : Filter (A × B)) : other r ≤ f ↔ fcd r ≤ f ∧ Omega A B ≤ f :=
  ⟨fun h => ⟨fun X Y q => h X Y (Or.inl q), fun X Y q => h X Y (Or.inr q)⟩,
    fun h X Y q => q.elim (h.1 X Y) (h.2 X Y)⟩

theorem second (f : Funcoid A B) :
    IsLUB {r : Filter (A × B) | other r ≤ f} (next f) := by
  unfold next
  split_ifs with h
  · refine ⟨fun r hr => (adj f r).1 ((other_le f r).1 hr).1, fun s hs => hs ?_⟩
    exact (other_le f _).2 ⟨(adj f _).2 le_rfl, h⟩
  · exact ⟨fun r hr => absurd ((other_le f r).1 hr).2 h, fun s _ => bot_le⟩

theorem third [Countable A] [Countable B] (f : Funcoid A B) :
    IsGLB {r : Filter (A × B) | f ≤ other r} (rldOut f) := by
  refine ⟨fun r hr S hS => ?_, fun s hs => hs (upper le_rfl)⟩
  obtain ⟨i, hi⟩ := exists_injective_nat A
  obtain ⟨j, hj⟩ := exists_injective_nat B
  have h1 : S ∪ {z | i z.1 < j z.2} ∈ Up f := by
    intro X Y hXY
    rcases hr X Y hXY with h | ⟨hX, hY⟩
    · exact (h S hS).mono fun z hz => ⟨hz.1, Or.inl hz.2⟩
    · obtain ⟨a, ha⟩ := hX.nonempty
      obtain ⟨_, ⟨b, hb, rfl⟩, h⟩ := (hY.image hj.injOn).exists_gt (i a)
      exact ⟨(a, b), ⟨ha, hb⟩, Or.inr h⟩
  have h2 : S ∪ {z | j z.2 ≤ i z.1} ∈ Up f := by
    intro X Y hXY
    rcases hr X Y hXY with h | ⟨hX, hY⟩
    · exact (h S hS).mono fun z hz => ⟨hz.1, Or.inl hz.2⟩
    · obtain ⟨b, hb⟩ := hY.nonempty
      obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := (hX.image hi.injOn).exists_gt (j b)
      exact ⟨(a, b), ⟨ha, hb⟩, Or.inr h.le⟩
  refine mem_of_superset (inter_mem (mem_of_up h1) (mem_of_up h2)) ?_
  rintro z ⟨h3 | h3, h4 | h4⟩
  · exact h3
  · exact h3
  · exact h4
  · simp only [mem_ofPred_eq] at h3 h4; omega

end OMAProof.S_opg_a_diagram_about_funcoids_and_reloids_c2

theorem OMA.solution : type_of% @OMA.S_opg_a_diagram_about_funcoids_and_reloids_c2.main := by
  intro A B
  refine ⟨OMAProof.S_opg_a_diagram_about_funcoids_and_reloids_c2.value,
    OMAProof.S_opg_a_diagram_about_funcoids_and_reloids_c2.cof,
    OMAProof.S_opg_a_diagram_about_funcoids_and_reloids_c2.guess,
    OMAProof.S_opg_a_diagram_about_funcoids_and_reloids_c2.second, ?_⟩
  intro hA hB f
  exact OMAProof.S_opg_a_diagram_about_funcoids_and_reloids_c2.third f

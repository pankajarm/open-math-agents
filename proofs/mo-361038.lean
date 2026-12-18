import OMAStatements.S_mo_361038

namespace OMA_mo_361038

open OMA.S_mo_361038

universe u

private lemma set_ext {E : Type u} {X Y : E → Prop} (h : ∀ a, X a ↔ Y a) : X = Y :=
  funext fun a => propext (h a)

private lemma cech_mono {E : Type u} {φ : (E → Prop) → (E → Prop)}
    (hadd : ∀ X Y, φ (unionSet X Y) = unionSet (φ X) (φ Y))
    {X Y : E → Prop} (hXY : SubSet X Y) : SubSet (φ X) (φ Y) := by
  have hun : unionSet X Y = Y := set_ext fun a => ⟨fun h => h.elim (hXY a) id, Or.inr⟩
  intro a ha
  have h1 : φ Y a := by
    rw [← hun, hadd]
    exact Or.inl ha
  exact h1

private lemma surj_cech_empty {E : Type u} {φ : (E → Prop) → (E → Prop)}
    (hφ : IsSurjectiveCech φ) : φ emptySet = emptySet := by
  obtain ⟨hext, _, hsurj⟩ := hφ
  obtain ⟨X, hX⟩ := hsurj emptySet
  have hXe : X = emptySet := set_ext fun a => ⟨fun ha => by
    have := hext X a ha
    rw [hX] at this
    exact this, False.elim⟩
  rw [hXe] at hX
  exact hX

private lemma surj_cech_singleton {E : Type u} (lem : LEM) {φ : (E → Prop) → (E → Prop)}
    (hφ : IsSurjectiveCech φ) (a : E) : φ (fun x => x = a) = (fun x => x = a) := by
  have ⟨hext, _, hsurj⟩ := hφ
  obtain ⟨X, hX⟩ := hsurj (fun x => x = a)
  rcases lem (X a) with hXa | hnXa
  · have hXs : X = (fun x => x = a) := set_ext fun x =>
      ⟨fun hx => by have := hext X x hx; rw [hX] at this; exact this,
       fun hx => hx ▸ hXa⟩
    rw [hXs] at hX
    exact hX
  · have hXe : X = emptySet := set_ext fun x =>
      ⟨fun hx => by
        have hxa : x = a := by have := hext X x hx; rw [hX] at this; exact this
        exact hnXa (hxa ▸ hx),
       False.elim⟩
    rw [hXe, surj_cech_empty hφ] at hX
    have : emptySet a := by rw [hX]
    exact False.elim this

private lemma surj_cech_finite {E : Type u} (lem : LEM) {φ : (E → Prop) → (E → Prop)}
    (hφ : IsSurjectiveCech φ) (F : E → Prop) (hF : IsFiniteSet F) : φ F = F := by
  obtain ⟨L, hL⟩ := hF
  have hFeq : F = (fun a => a ∈ L) := set_ext hL
  rw [hFeq]
  clear F hL hFeq
  induction L with
  | nil =>
    have : (fun a : E => a ∈ ([] : List E)) = emptySet :=
      set_ext fun _ => ⟨(fun h => by cases h), False.elim⟩
    rw [this, surj_cech_empty hφ]
  | cons a tl ih =>
    have hun : (fun x => x ∈ a :: tl) = unionSet (fun x => x = a) (fun x => x ∈ tl) :=
      set_ext fun x => List.mem_cons
    rw [hun, hφ.2.1, surj_cech_singleton lem hφ a, ih]

private lemma isFiniteSet_subset_list {E : Type u} (lem : LEM) (L : List E) :
    ∀ (X : E → Prop), (∀ a, X a → a ∈ L) → IsFiniteSet X := by
  induction L with
  | nil =>
    intro X hX
    refine ⟨[], fun a => ⟨fun ha => hX a ha, fun ha => by cases ha⟩⟩
  | cons b tl ih =>
    intro X hX
    let X' : E → Prop := fun a => X a ∧ a ≠ b
    have hX' : ∀ a, X' a → a ∈ tl := fun a ⟨ha, hne⟩ => by
      rcases List.mem_cons.mp (hX a ha) with rfl | hmem
      · exact False.elim (hne rfl)
      · exact hmem
    obtain ⟨L', hL'⟩ := ih X' hX'
    rcases lem (X b) with hXb | hnXb
    · refine ⟨b :: L', fun a => ?_⟩
      constructor
      · intro ha
        rcases lem (a = b) with rfl | hne
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem b ((hL' a).mp ⟨ha, hne⟩)
      · intro ha
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact hXb
        · exact ((hL' a).mpr hmem).1
    · refine ⟨L', fun a => ?_⟩
      constructor
      · intro ha
        have hne : a ≠ b := fun h => hnXb (h ▸ ha)
        exact (hL' a).mp ⟨ha, hne⟩
      · intro ha
        exact ((hL' a).mpr ha).1

private lemma isFiniteSet_subset {E : Type u} (lem : LEM) {X Y : E → Prop}
    (hXY : SubSet X Y) (hY : IsFiniteSet Y) : IsFiniteSet X := by
  obtain ⟨L, hL⟩ := hY
  exact isFiniteSet_subset_list lem L X (fun a ha => (hL a).mp (hXY a ha))

private lemma list_nat_bound (L : List Nat) : ∃ N : Nat, ∀ n, n ∈ L → n < N := by
  induction L with
  | nil => exact ⟨0, fun _ h => by cases h⟩
  | cons a tl ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max (a + 1) N, fun n hn => ?_⟩
    rcases List.mem_cons.mp hn with rfl | hmem
    · omega
    · have := hN n hmem; omega

private lemma not_isFiniteSet_compl_singleton (a : Nat) :
    ¬ IsFiniteSet (fun n : Nat => n ≠ a) := by
  rintro ⟨L, hL⟩
  obtain ⟨N, hN⟩ := list_nat_bound L
  let m := max N (a + 1)
  have hm_ne : m ≠ a := by omega
  have hm_lt : m < N := hN m ((hL m).mp hm_ne)
  omega

private lemma part1 (lem : LEM) (E : Type u) (φ : (E → Prop) → (E → Prop))
    (hφ : IsSurjectiveCech φ) :
    IsCechClosure φ ∧
    (∀ X Y : E → Prop, SubSet X Y → SubSet (φ X) (φ Y)) ∧
    (∀ F : E → Prop, IsFiniteSet F → φ F = F) ∧
    (IsFiniteType E → ¬ IsNontrivial φ) := by
  refine ⟨⟨hφ.1, surj_cech_empty hφ, hφ.2.1⟩, fun X Y h => cech_mono hφ.2.1 h,
    fun F hF => surj_cech_finite lem hφ F hF, ?_⟩
  rintro ⟨L, hL⟩ ⟨X, hX⟩
  have hfin : IsFiniteSet X := isFiniteSet_subset_list lem L X (fun a _ => hL a)
  exact hX (surj_cech_finite lem hφ X hfin)

private lemma part2 (lem : LEM) (E : Type u) (φ : (E → Prop) → (E → Prop))
    (hφ : IsSurjectiveCech φ) (hnt : IsNontrivial φ) :
    (¬ ∀ X : E → Prop, φ (φ X) = φ X) ∧ (¬ Function.Injective φ) := by
  constructor
  · intro hidem
    obtain ⟨X, hX⟩ := hnt
    obtain ⟨Z, hZ⟩ := hφ.2.2 X
    have : φ X = X := by rw [← hZ, hidem Z]
    exact hX this
  · intro hinj
    obtain ⟨X, hX⟩ := hnt
    have hex : ∃ a : E, φ X a ∧ ¬ X a := by
      rcases lem (∃ a : E, φ X a ∧ ¬ X a) with h | h
      · exact h
      · exfalso
        apply hX
        apply set_ext
        intro a
        constructor
        · intro ha
          rcases lem (X a) with hXa | hnXa
          · exact hXa
          · exact False.elim (h ⟨a, ha, hnXa⟩)
        · exact hφ.1 X a
    obtain ⟨a, ha_phi, ha_notX⟩ := hex
    let Y : E → Prop := unionSet X (fun x => x = a)
    have hφY : φ Y = φ X := by
      rw [hφ.2.1, surj_cech_singleton lem hφ a]
      exact set_ext fun x => ⟨fun hx => hx.elim id (fun hxa => hxa ▸ ha_phi), Or.inl⟩
    have hYX : Y = X := hinj hφY
    have hYa : Y a := Or.inr rfl
    rw [hYX] at hYa
    exact ha_notX hYa

private lemma part3 (lem : LEM) (φ : (Nat → Prop) → (Nat → Prop))
    (hφ : IsSurjectiveCech φ) (hnt : IsNontrivial φ) :
    ∃ F : (Nat → Prop) → Prop,
      IsProperFilter F ∧
      (∀ X : Nat → Prop, IsCofinite X → F X) ∧
      (∃ X : Nat → Prop, F X ∧ ¬ IsCofinite X) := by
  obtain ⟨X₀, hX₀⟩ := hnt
  have hex : ∃ a : Nat, φ X₀ a ∧ ¬ X₀ a := by
    rcases lem (∃ a : Nat, φ X₀ a ∧ ¬ X₀ a) with h | h
    · exact h
    · exfalso
      apply hX₀
      apply set_ext
      intro a
      constructor
      · intro ha
        rcases lem (X₀ a) with hXa | hnXa
        · exact hXa
        · exact False.elim (h ⟨a, ha, hnXa⟩)
      · exact hφ.1 X₀ a
  obtain ⟨a, ha_phi, ha_notX₀⟩ := hex
  let F : (Nat → Prop) → Prop := fun A => ¬ φ (fun n => ¬ A n ∧ n ≠ a) a
  refine ⟨F, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · -- ¬ F emptySet
      intro hFe
      apply hFe
      have hsub : SubSet X₀ (fun n => ¬ emptySet n ∧ n ≠ a) := fun n hn =>
        ⟨False.elim, fun hna => ha_notX₀ (hna ▸ hn)⟩
      exact cech_mono hφ.2.1 hsub a ha_phi
    · -- F univSet
      have heq : (fun n : Nat => ¬ univSet n ∧ n ≠ a) = emptySet :=
        set_ext fun _ => ⟨fun ⟨h, _⟩ => h trivial, False.elim⟩
      show ¬ φ (fun n => ¬ univSet n ∧ n ≠ a) a
      rw [heq, surj_cech_empty hφ]
      exact False.elim
    · -- upward closed
      intro X Y hXY hFX hFY
      apply hFX
      have hsub : SubSet (fun n => ¬ Y n ∧ n ≠ a) (fun n => ¬ X n ∧ n ≠ a) :=
        fun n ⟨hnY, hne⟩ => ⟨fun hX => hnY (hXY n hX), hne⟩
      exact cech_mono hφ.2.1 hsub a hFY
    · -- intersection
      intro X Y hFX hFY hFXY
      have hun : (fun n => ¬ interSet X Y n ∧ n ≠ a) =
          unionSet (fun n => ¬ X n ∧ n ≠ a) (fun n => ¬ Y n ∧ n ≠ a) := by
        apply set_ext
        intro n
        constructor
        · intro ⟨hnot, hne⟩
          rcases lem (X n) with hX | hnX
          · exact Or.inr ⟨fun hY => hnot ⟨hX, hY⟩, hne⟩
          · exact Or.inl ⟨hnX, hne⟩
        · intro h
          rcases h with ⟨hnX, hne⟩ | ⟨hnY, hne⟩
          · exact ⟨fun ⟨hX, _⟩ => hnX hX, hne⟩
          · exact ⟨fun ⟨_, hY⟩ => hnY hY, hne⟩
      rw [hun, hφ.2.1] at hFXY
      exact hFXY.elim hFX hFY
  · -- contains every cofinite set
    intro X hX
    have hfin : IsFiniteSet (fun n => ¬ X n ∧ n ≠ a) :=
      isFiniteSet_subset lem (fun _ h => h.1) hX
    show ¬ φ (fun n => ¬ X n ∧ n ≠ a) a
    rw [surj_cech_finite lem hφ _ hfin]
    exact fun ⟨_, hne⟩ => hne rfl
  · -- strictly extends Frechet
    let Y : Nat → Prop := fun n => n ≠ a
    obtain ⟨Z, hZ⟩ := hφ.2.2 Y
    let B : Nat → Prop := fun n => ¬ Z n
    refine ⟨B, ?_, ?_⟩
    · -- F B
      have hZeq : (fun n => ¬ B n ∧ n ≠ a) = Z := by
        apply set_ext
        intro n
        constructor
        · intro ⟨hnnZ, _⟩
          rcases lem (Z n) with hZn | hnZn
          · exact hZn
          · exact False.elim (hnnZ hnZn)
        · intro hZn
          have hYn : Y n := by rw [← hZ]; exact hφ.1 Z n hZn
          exact ⟨fun hn => hn hZn, hYn⟩
      show ¬ φ (fun n => ¬ B n ∧ n ≠ a) a
      rw [hZeq, hZ]
      exact fun h => h rfl
    · -- ¬ IsCofinite B
      intro hB
      have hZeq : (fun n => ¬ B n) = Z := set_ext fun n =>
        ⟨fun hnnZ => (lem (Z n)).elim id (fun hn => False.elim (hnnZ hn)),
         fun hZn hn => hn hZn⟩
      rw [IsCofinite, hZeq] at hB
      have hYZ : Y = Z := by rw [← hZ, surj_cech_finite lem hφ Z hB]
      rw [← hYZ] at hB
      exact not_isFiniteSet_compl_singleton a hB

private lemma part4 (dc : DependentChoice0) (lem : LEM) (φ : (Nat → Prop) → (Nat → Prop))
    (hφ : IsSurjectiveCech φ) (X₀ : Nat → Prop) (hX₀ : φ X₀ ≠ X₀) :
    ∃ seq : Nat → (Nat → Prop),
      seq 0 = X₀ ∧
      (∀ n : Nat, φ (seq (n + 1)) = seq n) ∧
      (∀ n : Nat, SubSet (seq (n + 1)) (seq n) ∧ seq (n + 1) ≠ seq n) ∧
      (∀ n : Nat, ¬ IsFiniteSet (seq n)) := by
  let α : Type 0 := { X : Nat → Prop // φ X ≠ X }
  let R : α → α → Prop := fun A B => φ B.1 = A.1
  have htot : ∀ A : α, ∃ B : α, R A B := by
    intro A
    obtain ⟨Y, hY⟩ := hφ.2.2 A.1
    have hYne : φ Y ≠ Y := fun heq => by
      have : Y = A.1 := heq.symm.trans hY
      exact A.2 (this ▸ hY)
    exact ⟨⟨Y, hYne⟩, hY⟩
  obtain ⟨f, hf0, hfstep⟩ := dc α R htot ⟨X₀, hX₀⟩
  refine ⟨fun n => (f n).1, congrArg Subtype.val hf0, hfstep, ?_, ?_⟩
  · intro n
    refine ⟨fun a ha => ?_, fun heq => (f (n + 1)).2 ((hfstep n).trans heq.symm)⟩
    dsimp only
    rw [← hfstep n]
    exact hφ.1 (f (n + 1)).1 a ha
  · intro n hfin
    exact (f n).2 (surj_cech_finite lem hφ (f n).1 hfin)

private lemma part5 (lem : LEM) :
    ∃ φ : (Nat → Prop) → (Nat → Prop),
      IsCechClosure φ ∧
      IsNontrivial φ ∧
      (∀ X : Nat → Prop, φ (φ X) = φ X) := by
  let φ : (Nat → Prop) → (Nat → Prop) := fun X n => X n ∨ ¬ IsFiniteSet X
  have hfin_union : ∀ X Y : Nat → Prop,
      IsFiniteSet (unionSet X Y) ↔ IsFiniteSet X ∧ IsFiniteSet Y := by
    intro X Y
    constructor
    · intro h
      exact ⟨isFiniteSet_subset lem (fun _ => Or.inl) h,
             isFiniteSet_subset lem (fun _ => Or.inr) h⟩
    · rintro ⟨⟨LX, hLX⟩, ⟨LY, hLY⟩⟩
      exact ⟨LX ++ LY, fun n => by
        rw [List.mem_append, ← hLX n, ← hLY n]; rfl⟩
  refine ⟨φ, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro X n hn; exact Or.inl hn
  · apply set_ext
    intro n
    have hfin_e : IsFiniteSet (emptySet (E := Nat)) := ⟨[], fun _ => ⟨False.elim, fun h => by cases h⟩⟩
    exact ⟨fun h => h.elim id (fun hn => False.elim (hn hfin_e)), Or.inl⟩
  · intro X Y
    apply set_ext
    intro n
    rcases lem (IsFiniteSet X) with hX | hnX <;> rcases lem (IsFiniteSet Y) with hY | hnY
    · have hXY : IsFiniteSet (unionSet X Y) := (hfin_union X Y).mpr ⟨hX, hY⟩
      simp [φ, unionSet, hX, hY, hXY]
    · have hnXY : ¬ IsFiniteSet (unionSet X Y) := fun h => hnY ((hfin_union X Y).mp h).2
      simp [φ, unionSet, hX, hnY, hnXY]
    · have hnXY : ¬ IsFiniteSet (unionSet X Y) := fun h => hnX ((hfin_union X Y).mp h).1
      simp [φ, unionSet, hnX, hY, hnXY]
    · have hnXY : ¬ IsFiniteSet (unionSet X Y) := fun h => hnX ((hfin_union X Y).mp h).1
      simp [φ, unionSet, hnX, hnY, hnXY]
  · refine ⟨fun n => n ≠ 0, fun heq => ?_⟩
    have h0 : φ (fun n => n ≠ 0) 0 := Or.inr (not_isFiniteSet_compl_singleton 0)
    rw [heq] at h0
    exact h0 rfl
  · intro X
    rcases lem (IsFiniteSet X) with hX | hnX
    · have hφX : φ X = X := set_ext fun n => ⟨fun h => h.elim id (fun hn => False.elim (hn hX)), Or.inl⟩
      rw [hφX, hφX]
    · have hφX : φ X = univSet := set_ext fun n => ⟨fun _ => trivial, fun _ => Or.inr hnX⟩
      have hnu : ¬ IsFiniteSet (univSet (E := Nat)) := fun h =>
        not_isFiniteSet_compl_singleton 0 (isFiniteSet_subset lem (fun _ _ => trivial) h)
      rw [hφX]
      exact set_ext fun n => ⟨fun _ => trivial, fun _ => Or.inr hnu⟩

end OMA_mo_361038

theorem OMA.solution : type_of% @OMA.S_mo_361038.main :=
  ⟨OMA_mo_361038.part1, OMA_mo_361038.part2, OMA_mo_361038.part3,
   OMA_mo_361038.part4, OMA_mo_361038.part5⟩

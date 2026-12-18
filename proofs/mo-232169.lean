import OMAStatements.S_mo_232169

namespace OMA_mo_232169

open OMA.S_mo_232169

-- Part 1: Concrete symmetric-power filtration & direct-sum decomposition
private lemma part1a (r₁ r₂ n : ℕ) (m : SymMono (r₁ + r₂) n) :
    symFiltDeg r₁ r₂ n m ≤ n := by
  have h := m.2
  rw [Fin.sum_univ_add] at h
  dsimp [symFiltDeg]
  omega

private lemma part1b (r₁ r₂ n p : ℕ) (hp : p ≤ n) :
    ∃ (f : SymSlice r₁ r₂ n p → SymMono r₁ p × SymMono r₂ (n - p))
      (g : SymMono r₁ p × SymMono r₂ (n - p) → SymSlice r₁ r₂ n p),
      (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) := by
  let f : SymSlice r₁ r₂ n p → SymMono r₁ p × SymMono r₂ (n - p) := fun x =>
    (⟨fun i => x.1.1 (Fin.castAdd r₂ i), x.2⟩,
     ⟨fun j => x.1.1 (Fin.natAdd r₁ j), by
       have h1 := x.1.2
       rw [Fin.sum_univ_add] at h1
       have h2 := x.2
       dsimp [symFiltDeg] at h2 ⊢
       omega⟩)
  let g : SymMono r₁ p × SymMono r₂ (n - p) → SymSlice r₁ r₂ n p := fun y =>
    ⟨⟨Fin.addCases y.1.1 y.2.1, by
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, y.1.2, y.2.2]
      omega⟩,
     by simp only [symFiltDeg, Fin.addCases_left, y.1.2]⟩
  refine ⟨f, g, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [f, g]
    · simp [f, g]
  · intro ⟨a, b⟩
    apply Prod.ext
    · apply Subtype.ext; funext i; simp [f, g]
    · apply Subtype.ext; funext j; simp [f, g]

private lemma part1c (r₁ r₂ n : ℕ) :
    ∃ (f : SymMono (r₁ + r₂) n → Σ p : Fin (n + 1), SymMono r₁ p.1 × SymMono r₂ (n - p.1))
      (g : (Σ p : Fin (n + 1), SymMono r₁ p.1 × SymMono r₂ (n - p.1)) → SymMono (r₁ + r₂) n),
      (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) := by
  let f : SymMono (r₁ + r₂) n → Σ p : Fin (n + 1), SymMono r₁ p.1 × SymMono r₂ (n - p.1) := fun x =>
    ⟨⟨symFiltDeg r₁ r₂ n x, Nat.lt_succ_of_le (part1a r₁ r₂ n x)⟩,
     (⟨fun i => x.1 (Fin.castAdd r₂ i), rfl⟩,
      ⟨fun j => x.1 (Fin.natAdd r₁ j), by
        have h1 := x.2
        rw [Fin.sum_univ_add] at h1
        dsimp [symFiltDeg]
        omega⟩)⟩
  let g : (Σ p : Fin (n + 1), SymMono r₁ p.1 × SymMono r₂ (n - p.1)) → SymMono (r₁ + r₂) n := fun y =>
    ⟨Fin.addCases y.2.1.1 y.2.2.1, by
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, y.2.1.2, y.2.2.2]
      have := y.1.2
      omega⟩
  refine ⟨f, g, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [f, g]
    · simp [f, g]
  · intro ⟨p, a, b⟩
    have hsigma : ∀ (q : Fin (n + 1)) (hq : q = p) (x : SymMono r₁ q.1 × SymMono r₂ (n - q.1)),
        x.1.1 = a.1 → x.2.1 = b.1 →
        (⟨q, x⟩ : Σ k : Fin (n + 1), SymMono r₁ k.1 × SymMono r₂ (n - k.1)) = ⟨p, a, b⟩ := by
      rintro _ rfl ⟨⟨ax, _⟩, ⟨bx, _⟩⟩ h1 h2
      congr 1
      apply Prod.ext
      · exact Subtype.ext h1
      · exact Subtype.ext h2
    exact hsigma _ (Fin.ext (by simp [f, g, symFiltDeg, a.2])) _
      (by funext i; simp [f, g]) (by funext j; simp [f, g])

-- Helper: uniform bound over finitely many indices k < K
private lemma exists_uniform_bound (K : ℕ) (P : ℕ → ℕ → Prop)
    (h : ∀ k < K, ∃ N : ℕ, ∀ n, N ≤ n → P k n) :
    ∃ M : ℕ, ∀ k < K, ∀ n, M ≤ n → P k n := by
  induction K with
  | zero => exact ⟨0, fun k hk => by omega⟩
  | succ m ih =>
    obtain ⟨M₁, hM₁⟩ := ih (fun k hk => h k (by omega))
    obtain ⟨M₂, hM₂⟩ := h m (by omega)
    refine ⟨max M₁ M₂, fun k hk n hn => ?_⟩
    by_cases hkm : k < m
    · exact hM₁ k hkm n (le_trans (le_max_left _ _) hn)
    · have : k = m := by omega
      subst this
      exact hM₂ n (le_trans (le_max_right _ _) hn)

-- Core direct-sum backward direction (used in both Part 2 and Part 3)
private lemma direct_sum_ample {Obj : Type} (O_X : Obj)
    (tens : Obj → Obj → Obj) (sym : ℕ → Obj → Obj) (IsGlobGen : Obj → Prop)
    (E' E'' Esum : Obj)
    (htens : ∀ A B, IsGlobGen A → IsGlobGen B → IsGlobGen (tens A B))
    (hsym : ∀ A B C, IsGlobGen (tens (tens A B) C) ↔ IsGlobGen (tens (tens A C) B))
    (hOX : ∀ A, IsGlobGen (tens O_X A) ↔ IsGlobGen A)
    (hdecomp : ∀ F n, IsGlobGen (tens F (sym n Esum)) ↔
      ∀ p : ℕ, p ≤ n → IsGlobGen (tens (tens F (sym p E')) (sym (n - p) E'')))
    (hE' : IsHartshorneAmple tens sym IsGlobGen E')
    (hE'' : IsHartshorneAmple tens sym IsGlobGen E'') :
    IsHartshorneAmple tens sym IsGlobGen Esum := by
  intro F
  obtain ⟨N₂, hN₂⟩ := hE' F
  obtain ⟨M₁, hM₁⟩ := hE'' O_X
  obtain ⟨N₁, hN₁⟩ := exists_uniform_bound M₁
    (fun q p => IsGlobGen (tens (tens F (sym q E'')) (sym p E')))
    (fun q _ => hE' (tens F (sym q E'')))
  let P0 := max N₂ N₁
  obtain ⟨M₂, hM₂⟩ := exists_uniform_bound P0
    (fun p q => IsGlobGen (tens (tens F (sym p E')) (sym q E'')))
    (fun p _ => hE'' (tens F (sym p E')))
  refine ⟨P0 + max M₁ M₂, fun n hn => (hdecomp F n).mpr (fun p hp => ?_)⟩
  by_cases hpP : p < P0
  · exact hM₂ p hpP (n - p) (by omega)
  · have hpN2 : N₂ ≤ p := le_trans (le_max_left N₂ N₁) (by omega)
    have hpN1 : N₁ ≤ p := le_trans (le_max_right N₂ N₁) (by omega)
    by_cases hqM : n - p < M₁
    · exact (hsym F (sym p E') (sym (n - p) E'')).mpr (hN₁ (n - p) hqM p hpN1)
    · have h1 : IsGlobGen (tens F (sym p E')) := hN₂ p hpN2
      have h2 : IsGlobGen (sym (n - p) E'') := (hOX _).mp (hM₁ (n - p) (by omega))
      exact htens _ _ h1 h2

-- Part 2: Hartshorne Prop. 2.2
private lemma part2 (Obj : Type) (O_X : Obj) (tens : Obj → Obj → Obj) (sym : ℕ → Obj → Obj)
    (IsGlobGen : Obj → Prop) (E' E'' Esum : Obj)
    (htens : ∀ A B, IsGlobGen A → IsGlobGen B → IsGlobGen (tens A B))
    (hsym : ∀ A B C, IsGlobGen (tens (tens A B) C) ↔ IsGlobGen (tens (tens A C) B))
    (hOX : ∀ A, IsGlobGen (tens O_X A) ↔ IsGlobGen A)
    (hdecomp : ∀ F n, IsGlobGen (tens F (sym n Esum)) ↔
      ∀ p : ℕ, p ≤ n → IsGlobGen (tens (tens F (sym p E')) (sym (n - p) E'')))
    (hsym0'' : ∀ F n, IsGlobGen (tens (tens F (sym n E')) (sym 0 E'')) ↔ IsGlobGen (tens F (sym n E')))
    (hsym0' : ∀ F n, IsGlobGen (tens (tens F (sym 0 E')) (sym n E'')) ↔ IsGlobGen (tens F (sym n E''))) :
    IsHartshorneAmple tens sym IsGlobGen Esum ↔
      IsHartshorneAmple tens sym IsGlobGen E' ∧ IsHartshorneAmple tens sym IsGlobGen E'' := by
  constructor
  · intro hsum
    refine ⟨fun F => ?_, fun F => ?_⟩
    · obtain ⟨N, hN⟩ := hsum F
      refine ⟨N, fun n hn => ?_⟩
      have h := (hdecomp F n).mp (hN n hn) n (le_refl n)
      rw [Nat.sub_self] at h
      exact (hsym0'' F n).mp h
    · obtain ⟨N, hN⟩ := hsum F
      refine ⟨N, fun n hn => ?_⟩
      have h := (hdecomp F n).mp (hN n hn) 0 (Nat.zero_le n)
      rw [Nat.sub_zero] at h
      exact (hsym0' F n).mp h
  · rintro ⟨hE', hE''⟩
    exact direct_sum_ample O_X tens sym IsGlobGen E' E'' Esum htens hsym hOX hdecomp hE' hE''

-- Part 3: Filtration induction helpers
private lemma vanish_of_filtration {Obj : Type} (SES : Obj → Obj → Obj → Prop) (zeroObj : Obj)
    (Vanish : ℕ → Obj → Prop)
    (hV0 : ∀ i, 1 ≤ i → Vanish i zeroObj)
    (hVSES : ∀ A B C, SES A B C → ∀ i, 1 ≤ i → Vanish i A → Vanish i C → Vanish i B)
    (k : ℕ) (Q : Fin k → Obj) (B : Obj)
    (hfilt : HasFiltration SES zeroObj k Q B)
    (i : ℕ) (hi : 1 ≤ i) (hQ : ∀ j : Fin k, Vanish i (Q j)) :
    Vanish i B := by
  induction k generalizing B with
  | zero =>
    rw [hfilt]; exact hV0 i hi
  | succ m ih =>
    obtain ⟨A, hA, hses⟩ := hfilt
    exact hVSES A B (Q 0) hses i hi (ih (fun j => Q j.succ) A hA (fun j => hQ j.succ)) (hQ 0)

private lemma globGen_of_filtration {Obj : Type} (SES : Obj → Obj → Obj → Prop) (zeroObj : Obj)
    (IsGlobGen : Obj → Prop) (Vanish : ℕ → Obj → Prop)
    (hG0 : IsGlobGen zeroObj)
    (hV0 : ∀ i, 1 ≤ i → Vanish i zeroObj)
    (hVSES : ∀ A B C, SES A B C → ∀ i, 1 ≤ i → Vanish i A → Vanish i C → Vanish i B)
    (hGSES : ∀ A B C, SES A B C → IsGlobGen A → IsGlobGen C → Vanish 1 A → IsGlobGen B)
    (k : ℕ) (Q : Fin k → Obj) (B : Obj)
    (hfilt : HasFiltration SES zeroObj k Q B)
    (hQG : ∀ j : Fin k, IsGlobGen (Q j))
    (hQV : ∀ j : Fin k, Vanish 1 (Q j)) :
    IsGlobGen B := by
  induction k generalizing B with
  | zero =>
    rw [hfilt]; exact hG0
  | succ m ih =>
    obtain ⟨A, hA, hses⟩ := hfilt
    have hGA : IsGlobGen A := ih (fun j => Q j.succ) A hA (fun j => hQG j.succ) (fun j => hQV j.succ)
    have hVA : Vanish 1 A := vanish_of_filtration SES zeroObj Vanish hV0 hVSES m (fun j => Q j.succ) A hA 1 (le_refl 1) (fun j => hQV j.succ)
    exact hGSES A B (Q 0) hses hGA (hQG 0) hVA

-- Part 3: Hartshorne Prop. 3.4
private lemma part3 (Obj : Type) (O_X zeroObj : Obj) (tens : Obj → Obj → Obj) (sym : ℕ → Obj → Obj)
    (SES : Obj → Obj → Obj → Prop) (IsGlobGen : Obj → Prop) (Vanish : ℕ → Obj → Prop)
    (hG0 : IsGlobGen zeroObj)
    (hV0 : ∀ i, 1 ≤ i → Vanish i zeroObj)
    (hVSES : ∀ A B C, SES A B C → ∀ i, 1 ≤ i → Vanish i A → Vanish i C → Vanish i B)
    (hGSES : ∀ A B C, SES A B C → IsGlobGen A → IsGlobGen C → Vanish 1 A → IsGlobGen B)
    (htens : ∀ A B, IsGlobGen A → IsGlobGen B → IsGlobGen (tens A B))
    (hsym : ∀ A B C, IsGlobGen (tens (tens A B) C) ↔ IsGlobGen (tens (tens A C) B))
    (hOX : ∀ A, IsGlobGen (tens O_X A) ↔ IsGlobGen A)
    (hsum_ex : ∀ E' E'', ∃ Esum : Obj,
      (∀ F n, IsGlobGen (tens F (sym n Esum)) ↔
        ∀ p : ℕ, p ≤ n → IsGlobGen (tens (tens F (sym p E')) (sym (n - p) E''))) ∧
      (∀ F n i, 1 ≤ i → Vanish i (tens F (sym n Esum)) →
        ∀ p : ℕ, p ≤ n → Vanish i (tens (tens F (sym p E')) (sym (n - p) E''))))
    (hThm33 : ∀ E, IsHartshorneAmple tens sym IsGlobGen E → IsCohAmple tens sym Vanish E) :
    (∀ E' E E'',
      IsHartshorneAmple tens sym IsGlobGen E' →
      IsHartshorneAmple tens sym IsGlobGen E'' →
      IsBundleExt tens sym SES zeroObj E' E E'' →
      IsHartshorneAmple tens sym IsGlobGen E ∧ IsCohAmple tens sym Vanish E) ∧
    (∀ (m : ℕ) (hm : 1 ≤ m) (Q : Fin m → Obj) (E : Obj),
      (∀ k : Fin m, IsHartshorneAmple tens sym IsGlobGen (Q k)) →
      IsIteratedExt tens sym SES zeroObj m Q E →
      IsHartshorneAmple tens sym IsGlobGen E ∧ IsCohAmple tens sym Vanish E) := by
  have h3a : ∀ E' E E'',
      IsHartshorneAmple tens sym IsGlobGen E' →
      IsHartshorneAmple tens sym IsGlobGen E'' →
      IsBundleExt tens sym SES zeroObj E' E E'' →
      IsHartshorneAmple tens sym IsGlobGen E ∧ IsCohAmple tens sym Vanish E := by
    intro E' E E'' hE' hE'' hext
    obtain ⟨Esum, hsumG, hsumV⟩ := hsum_ex E' E''
    have hsumA : IsHartshorneAmple tens sym IsGlobGen Esum :=
      direct_sum_ample O_X tens sym IsGlobGen E' E'' Esum htens hsym hOX hsumG hE' hE''
    have hsumC : IsCohAmple tens sym Vanish Esum := hThm33 Esum hsumA
    constructor
    · intro F
      obtain ⟨N₁, hN₁⟩ := hsumA F
      obtain ⟨N₂, hN₂⟩ := hsumC F
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      have hGpieces : ∀ p : Fin (n + 1), IsGlobGen (tens (tens F (sym p.1 E')) (sym (n - p.1) E'')) :=
        fun p => (hsumG F n).mp (hN₁ n (le_trans (le_max_left _ _) hn)) p.1 (Nat.lt_succ_iff.mp p.2)
      have hVpieces : ∀ p : Fin (n + 1), Vanish 1 (tens (tens F (sym p.1 E')) (sym (n - p.1) E'')) :=
        fun p => hsumV F n 1 (le_refl 1) (hN₂ n (le_trans (le_max_right _ _) hn) 1 (le_refl 1)) p.1 (Nat.lt_succ_iff.mp p.2)
      exact globGen_of_filtration SES zeroObj IsGlobGen Vanish hG0 hV0 hVSES hGSES
        (n + 1) _ (tens F (sym n E)) (hext F n) hGpieces hVpieces
    · intro F
      obtain ⟨N₂, hN₂⟩ := hsumC F
      refine ⟨N₂, fun n hn i hi => ?_⟩
      have hVpieces : ∀ p : Fin (n + 1), Vanish i (tens (tens F (sym p.1 E')) (sym (n - p.1) E'')) :=
        fun p => hsumV F n i hi (hN₂ n hn i hi) p.1 (Nat.lt_succ_iff.mp p.2)
      exact vanish_of_filtration SES zeroObj Vanish hV0 hVSES
        (n + 1) _ (tens F (sym n E)) (hext F n) i hi hVpieces
  refine ⟨h3a, ?_⟩
  intro m _hm
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro Q E hQ hiter
      rw [show E = Q 0 from hiter]
      exact ⟨hQ 0, hThm33 (Q 0) (hQ 0)⟩
    | succ r =>
      intro Q E hQ hiter
      obtain ⟨E', hiter', hext⟩ := hiter
      have hE' := (ih (by omega) (fun j => Q j.castSucc) E' (fun j => hQ j.castSucc) hiter').1
      exact h3a E' E (Q (Fin.last (r + 1))) hE' (hQ (Fin.last (r + 1))) hext

end OMA_mo_232169

theorem OMA.solution : type_of% @OMA.S_mo_232169.main := by
  refine ⟨fun r₁ r₂ n => ⟨OMA_mo_232169.part1a r₁ r₂ n, OMA_mo_232169.part1b r₁ r₂ n,
    OMA_mo_232169.part1c r₁ r₂ n⟩, OMA_mo_232169.part2, OMA_mo_232169.part3⟩

import OMAStatements.S_mo_419707
import Mathlib

namespace OMA_H_O
open FirstOrder OMA.S_mo_419707

def Lim {M : Type} (V : Ultrafilter M) : (n : ℕ) → ((Fin n → M) → Prop) → Prop
  | 0, P => P Fin.elim0
  | n+1, P => ∀ᶠ x in (V : Filter M), Lim V n (fun s => P (Fin.cons x s))

theorem lim_iff {M : Type} (V : Ultrafilter M) (Q : Prop) : ∀ (n : ℕ) (P : (Fin n → M) → Prop),
    Lim V n (fun v => P v ↔ Q) ↔ (Lim V n P ↔ Q) := by
  intro n
  induction n with
  | zero => intro P; exact Iff.rfl
  | succ n ih =>
    intro P
    simp only [Lim, ih]
    by_cases hQ : Q
    · simp [hQ]
    · simp only [hQ, iff_false]
      exact Ultrafilter.eventually_not

def sh {M : Type} (x : M) : (Σ n : ℕ, ((Fin n → M) → Prop)) → (Σ n : ℕ, ((Fin n → M) → Prop))
  | ⟨0, P⟩ => ⟨0, P⟩
  | ⟨n+1, P⟩ => ⟨n, fun s => P (Fin.cons x s)⟩

theorem pick {M : Type} [Nonempty M] (V : Ultrafilter M) {I : Type} [LinearOrder I] (J : Finset I) :
    ∀ F : Set (Σ n : ℕ, ((Fin n → M) → Prop)), F.Finite → (∀ p ∈ F, Lim V p.1 p.2) →
    ∃ c : I → M, ∀ p ∈ F, ∀ s : Fin p.1 → I, StrictMono s → (∀ i, s i ∈ J) → p.2 (c ∘ s) := by
  classical
  induction J using Finset.induction_on_min with
  | empty =>
    intro F _ hL
    refine ⟨fun _ => Classical.arbitrary M, ?_⟩
    rintro ⟨n, P⟩ hp s _ hJ
    cases n with
    | zero =>
      have h := hL _ hp
      simp only [Lim] at h
      convert h using 1
    | succ n => exact absurd (hJ 0) (by simp)
  | insert a J ha ih =>
    intro F hF hL
    have h1 : ∀ᶠ x in (V : Filter M), ∀ p ∈ F, Lim V (sh x p).1 (sh x p).2 := by
      rw [Filter.eventually_all_finite hF]
      rintro ⟨n, P⟩ hp
      cases n with
      | zero => exact Filter.Eventually.of_forall fun x => hL _ hp
      | succ n => exact hL _ hp
    obtain ⟨x, hx⟩ := h1.exists
    obtain ⟨c, hc⟩ := ih (F ∪ sh x '' F) (hF.union (hF.image _)) (by
      rintro p (hp | ⟨q, hq, rfl⟩)
      · exact hL _ hp
      · exact hx _ hq)
    refine ⟨Function.update c a x, ?_⟩
    rintro ⟨n, P⟩ hp s hs hJ
    have key : (∀ i, s i ≠ a) → P (Function.update c a x ∘ s) := by
      intro hne
      have h := hc _ (Or.inl hp) s hs (fun i => (Finset.mem_insert.1 (hJ i)).resolve_left (hne i))
      convert h using 1
      funext i
      simp [Function.update_of_ne (hne i)]
    cases n with
    | zero => exact key (fun i => i.elim0)
    | succ n =>
      by_cases h0 : s 0 = a
      · have hne : ∀ i : Fin n, s i.succ ≠ a := fun i h => by
          have := hs (Fin.succ_pos i)
          rw [h0, h] at this
          exact lt_irrefl _ this
        have h := hc _ (Or.inr ⟨_, hp, rfl⟩) (fun i : Fin n => s i.succ)
          (fun i j hij => hs (Fin.succ_lt_succ_iff.2 hij))
          (fun i => (Finset.mem_insert.1 (hJ i.succ)).resolve_left (hne i))
        change P (Fin.cons x (c ∘ fun i : Fin n => s i.succ)) at h
        convert h using 1
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [h0]
        · simp [Function.update_of_ne (hne i)]
      · refine key fun i hi => ?_
        have h2 := ha _ ((Finset.mem_insert.1 (hJ 0)).resolve_left h0)
        have h3 := hs.monotone (Fin.zero_le i)
        rw [hi] at h3
        exact absurd h2 (not_lt.2 h3)

theorem seq (M : Type) [memLang.Structure M] (h : Basic M) :
    ∃ d : ℕ → M, (∀ n, Ord (d n)) ∧ ∀ i j, i < j → Mem (d i) (d j) ∧ d i ≠ d j := by
  obtain ⟨⟨z, hz⟩, hs⟩ := h
  choose S hS using hs
  let d : ℕ → M := fun n => Nat.rec z (fun _ a => S a) n
  have d1 : ∀ n x, Mem x (d (n+1)) ↔ Mem x (d n) ∨ x = d n := fun n x => hS (d n) x
  have ho : ∀ n, Ord (d n) := by
    intro n
    induction n with
    | zero => exact ⟨fun b c hb _ => absurd hb (hz b), fun b hb => absurd hb (hz b)⟩
    | succ n ih =>
      constructor
      · intro b c hb hc
        rw [d1] at hb ⊢
        rcases hb with hb | rfl
        · exact Or.inl (ih.1 b c hb hc)
        · exact Or.inl hc
      · intro b hb
        rw [d1] at hb
        rcases hb with hb | rfl
        · exact ih.2 b hb
        · exact ih.1
  have hself : ∀ n, Mem (d n) (d (n+1)) := fun n => (d1 n _).2 (Or.inr rfl)
  have hi : ∀ n, ¬ Mem (d n) (d n) := by
    intro n
    induction n with
    | zero => exact hz _
    | succ n ih =>
      intro h
      rcases (d1 n _).1 h with h | h
      · exact ih ((ho n).1 _ _ h (hself n))
      · have := hself n
        rw [h] at this
        exact ih this
  have hm : ∀ i j, i < j → Mem (d i) (d j) := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      rw [d1]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
      · exact Or.inl (ih h)
      · exact Or.inr (by rw [h])
  exact ⟨d, ho, fun i j hij => ⟨hm i j hij, fun h => hi j (by have := hm i j hij; rwa [h] at this)⟩⟩

def mf : memLang.Formula (Fin 2) := Language.Relations.formula (L := memLang) (n := 2) MemRel.mem
      (fun i : Fin 2 => Language.Term.var i)

theorem mf_iff {K : Type} [memLang.Structure K] (v : Fin 2 → K) :
    mf.Realize v ↔ Mem (v 0) (v 1) := by
  have h : ![v 0, v 1] = v := by
    funext i
    fin_cases i <;> rfl
  unfold Mem
  rw [h]
  exact Language.Formula.realize_rel (L := memLang)

theorem mem_cast {A M : Type} [memLang.Structure M] [Nonempty M] (u : Ultrafilter A) (x y : A → M) :
    Mem (M := (u : Filter A).Product (fun _ => M)) (Quotient.mk _ x) (Quotient.mk _ y) ↔
      ∀ᶠ a in (u : Filter A), Mem (x a) (y a) := by
  have h := Language.Ultraproduct.realize_formula_cast (L := memLang) (u := u) (M := fun _ => M)
    (φ := mf) (x := ![x, y])
  exact (mf_iff (K := (u : Filter A).Product (fun _ => M)) _).symm.trans
    (h.trans (Filter.eventually_congr (Filter.Eventually.of_forall fun a => mf_iff _)))

theorem trans_cast {A M : Type} [memLang.Structure M] [Nonempty M] (u : Ultrafilter A) (x : A → M)
    (h : ∀ᶠ a in (u : Filter A), Trans (x a)) :
    Trans (M := (u : Filter A).Product (fun _ => M)) (Quotient.mk _ x) := by
  intro b c
  refine Quotient.inductionOn₂ b c fun b c hb hc => ?_
  have hb := (mem_cast u _ _).1 hb
  have hc := (mem_cast u _ _).1 hc
  refine (mem_cast u _ _).2 ?_
  filter_upwards [h, hb, hc] with a h1 h2 h3 using h1 _ _ h2 h3

theorem part1 (M : Type) [memLang.Structure M] (hB : Basic M) (I : Type) [LinearOrder I] :
      ∃ (N : Type) (_ : memLang.Structure N), memLang.ElementarilyEquivalent M N ∧
        ∃ c : I → N, Indiscernibles c := by
  classical
  obtain ⟨d, ho, hd⟩ := seq M hB
  haveI : Nonempty M := ⟨d 0⟩
  let V : Ultrafilter M := (Filter.hyperfilter ℕ).map d
  have hV : ∀ P : M → Prop, (∃ k, ∀ n, k < n → P (d n)) → ∀ᶠ x in (V : Filter M), P x := by
    rintro P ⟨k, hk⟩
    change ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), P (d n)
    apply Filter.Eventually.filter_mono Filter.hyperfilter_le_cofinite
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_gt_atTop k] with n hn using hk n hn
  let A := Finset (Σ n : ℕ, memLang.Formula (Fin n)) × Finset I
  let G : (Σ n : ℕ, memLang.Formula (Fin n)) → (Σ n : ℕ, ((Fin n → M) → Prop)) :=
    fun p => ⟨p.1, fun v => p.2.Realize v ↔ Lim V p.1 p.2.Realize⟩
  let p1 : (Σ n : ℕ, ((Fin n → M) → Prop)) := ⟨1, fun v => Ord (v 0)⟩
  let p2 : (Σ n : ℕ, ((Fin n → M) → Prop)) := ⟨2, fun v => Mem (v 0) (v 1) ∧ v 0 ≠ v 1⟩
  have hp1 : Lim V p1.1 p1.2 := by
    change ∀ᶠ x in (V : Filter M), Ord x
    exact hV _ ⟨0, fun n _ => ho n⟩
  have hp2 : Lim V p2.1 p2.2 := by
    change ∀ᶠ x in (V : Filter M), ∀ᶠ y in (V : Filter M), Mem x y ∧ x ≠ y
    exact hV _ ⟨0, fun n _ => hV _ ⟨n, fun m hm => hd n m hm⟩⟩
  have hc : ∀ a : A, ∃ c : I → M, ∀ p ∈ (G '' (a.1 : Set _) ∪ {p1, p2}),
      ∀ s : Fin p.1 → I, StrictMono s → (∀ i, s i ∈ a.2) → p.2 (c ∘ s) := by
    intro a
    apply pick V a.2
    · exact (a.1.finite_toSet.image _).union (by simp)
    · rintro p (⟨q, _, rfl⟩ | rfl | rfl)
      · exact (lim_iff V _ _ _).2 Iff.rfl
      · exact hp1
      · exact hp2
  choose c hc using hc
  let u : Ultrafilter A := Ultrafilter.of Filter.atTop
  have hu : ∀ a0 : A, ∀ᶠ a in (u : Filter A), a0 ≤ a := fun a0 =>
    (Filter.eventually_ge_atTop a0).filter_mono (Ultrafilter.of_le _)
  have hOrd : ∀ i, ∀ᶠ a in (u : Filter A), Ord (c a i) := by
    intro i
    filter_upwards [hu (∅, {i})] with a ha
    exact hc a p1 (by simp) (fun _ => i) (Subsingleton.strictMono _)
      (fun _ => ha.2 (Finset.mem_singleton_self i))
  have hMem : ∀ i j, i < j → ∀ᶠ a in (u : Filter A), Mem (c a i) (c a j) ∧ c a i ≠ c a j := by
    intro i j hij
    filter_upwards [hu (∅, {i, j})] with a ha
    refine hc a p2 (by simp) ![i, j] ?_ ?_
    · intro k l hkl
      fin_cases k <;> fin_cases l <;> simp_all
    · intro k
      apply ha.2
      fin_cases k <;> simp
  refine ⟨(u : Filter A).Product (fun _ => M), inferInstance, ?_,
    fun i => Quotient.mk _ (fun a => c a i), ?_, ?_, ?_⟩
  · rw [Language.elementarilyEquivalent_iff]
    intro φ
    rw [Language.Ultraproduct.sentence_realize]
    simp
  · intro i
    refine ⟨trans_cast u _ ((hOrd i).mono fun a h => h.1), fun b => ?_⟩
    refine Quotient.inductionOn b fun b hb => ?_
    have hb := (mem_cast u _ _).1 hb
    apply trans_cast
    filter_upwards [hb, hOrd i] with a h1 h2 using h2.2 _ h1
  · intro i j hij
    refine ⟨(mem_cast u _ _).2 ((hMem i j hij).mono fun a h => h.1), fun h => ?_⟩
    have h := Quotient.exact h
    have h : ∀ᶠ a in (u : Filter A), c a i = c a j := h
    obtain ⟨a, h1, h2⟩ := (h.and (hMem i j hij)).exists
    exact h2.2 h1
  · intro n φ s t hs ht
    have e : ∀ s : Fin n → I, φ.Realize
        ((fun i => (Quotient.mk _ (fun a => c a i) : (u : Filter A).Product (fun _ => M))) ∘ s) ↔
        ∀ᶠ a in (u : Filter A), φ.Realize (c a ∘ s) := fun s =>
      Language.Ultraproduct.realize_formula_cast (L := memLang) (u := u) (M := fun _ => M)
        (φ := φ) (x := fun k a => c a (s k))
    refine (e s).trans (Iff.trans ?_ (e t).symm)
    apply Filter.eventually_congr
    filter_upwards [hu ({⟨n, φ⟩}, Finset.univ.image s ∪ Finset.univ.image t)] with a ha
    have hG : G ⟨n, φ⟩ ∈ (G '' (a.1 : Set _) ∪ {p1, p2}) :=
      Or.inl ⟨_, ha.1 (Finset.mem_singleton_self _), rfl⟩
    have h1 := hc a _ hG s hs (fun i => ha.2 (by simp))
    have h2 := hc a _ hG t ht (fun i => ha.2 (by simp))
    exact Iff.trans h1 (Iff.symm h2)

end OMA_H_O

open FirstOrder OMA.S_mo_419707 in
theorem OMA.solution : type_of% @OMA.S_mo_419707.main := by
  refine ⟨fun M _ hB I _ => OMA_H_O.part1 M hB I, ?_, ?_⟩
  · intro T hT I _
    constructor
    · rintro ⟨M⟩
      obtain ⟨N, iN, hE, c, hc⟩ := OMA_H_O.part1 M (hT M M.is_model) I
      haveI := M.is_model
      exact ⟨N, iN, hE.nonempty_iff.1 M.nonempty', hE.theory_model_iff.1 M.is_model, c, hc⟩
    · rintro ⟨N, iN, hN, hm, -⟩
      haveI := hN
      haveI := hm
      exact Language.Theory.Model.isSatisfiable N
  · intro N _ I _ _ c hc i ⟨φ, hφ⟩
    obtain ⟨j, hj⟩ := exists_ne i
    have h := hc.2.2 1 φ (fun _ => i) (fun _ => j) (Subsingleton.strictMono _)
      (Subsingleton.strictMono _)
    have e : ∀ k, (c ∘ fun _ : Fin 1 => k) = ![c k] := by
      intro k; funext l; fin_cases l; rfl
    rw [e, e, hφ, hφ] at h
    have h := h.1 rfl
    rcases lt_or_gt_of_ne hj with h1 | h1
    · exact (hc.2.1 _ _ h1).2 h
    · exact (hc.2.1 _ _ h1).2 h.symm

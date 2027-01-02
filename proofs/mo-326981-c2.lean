import OMAStatements.S_mo_326981_c2
import Mathlib

namespace T5Q326981

open Cardinal OMA.S_mo_326981_c2

abbrev X := ℕ → OnePoint ℕ

lemma fω_inj : Function.Injective fω := by
  intro a b h
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · have h' : 0 = b + 1 := h
    omega
  · have h' : a + 1 = 0 := h
    omega
  · have h' : a + 1 = b + 1 := h
    have : a = b := by omega
    rw [this]

lemma fω_surj : Function.Surjective fω := by
  intro n
  cases n with
  | zero => exact ⟨OnePoint.infty, rfl⟩
  | succ m => exact ⟨(m : OnePoint ℕ), rfl⟩

/-- One diagonal step: a cylinder extending `s` on `[0,k)` whose points all avoid `A`. -/
lemma step (A : Set X) (hA : Continuous (fun p : A => P p.1)) (s : X) (k : ℕ) :
    ∃ s' : X, ∃ k', k < k' ∧ (∀ i < k, s' i = s i) ∧
      ∀ z : X, (∀ i < k', z i = s' i) → z ∉ A := by
  by_cases h : ∃ y ∈ A, (∀ i < k, y i = s i) ∧ y k = OnePoint.infty
  · obtain ⟨y, hyA, hys, hyk⟩ := h
    have hc : Continuous (fun p : A => P p.1 k) := (continuous_apply k).comp hA
    have hopen : IsOpen ((fun p : A => P p.1 k) ⁻¹' {P y k}) :=
      hc.isOpen_preimage _ (isOpen_discrete _)
    obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp hopen
    have hyV : y ∈ V := by
      have : (⟨y, hyA⟩ : A) ∈ (Subtype.val ⁻¹' V : Set A) := by rw [hVeq]; rfl
      exact this
    obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hV y hyV
    have hN : ∃ N : ℕ, k ∈ I → (N : OnePoint ℕ) ∈ u k := by
      by_cases hk : k ∈ I
      · obtain ⟨hok, hyk'⟩ := hu k hk
        obtain ⟨N, hN⟩ := OnePoint.denseRange_coe.exists_mem_open hok ⟨y k, hyk'⟩
        exact ⟨N, fun _ => hN⟩
      · exact ⟨0, fun h => absurd h hk⟩
    obtain ⟨N, hN⟩ := hN
    refine ⟨Function.update y k (N : OnePoint ℕ), I.sup id + k + 1, by omega, ?_, ?_⟩
    · intro i hi
      rw [Function.update_of_ne (by omega)]
      exact hys i hi
    · intro z hz hzA
      have hzV : z ∈ V := by
        apply hIu
        intro a ha
        have hale : a ≤ I.sup id := Finset.le_sup (f := id) ha
        rw [hz a (by omega)]
        by_cases hak : a = k
        · subst hak; rw [Function.update_self]; exact hN ha
        · rw [Function.update_of_ne hak]; exact (hu a ha).2
      have hmem : (⟨z, hzA⟩ : A) ∈ (Subtype.val ⁻¹' V : Set A) := hzV
      rw [hVeq] at hmem
      have hPk : fω (z k) = fω (y k) := hmem
      have hzk : z k = y k := fω_inj hPk
      rw [hz k (by omega), Function.update_self, hyk] at hzk
      exact OnePoint.coe_ne_infty N hzk
  · simp only [not_exists, not_and] at h
    refine ⟨Function.update s k OnePoint.infty, k + 1, by omega, ?_, ?_⟩
    · intro i hi
      rw [Function.update_of_ne (by omega)]
    · intro z hz hzA
      have h1 : ∀ i < k, z i = s i := by
        intro i hi
        rw [hz i (by omega), Function.update_of_ne (by omega)]
      have h2 : z k = OnePoint.infty := by
        rw [hz k (by omega), Function.update_self]
      exact h z hzA h1 h2

lemma univ_not_mem : (Set.univ : Set X) ∉ IP := by
  rintro ⟨C, hC, hcont⟩
  choose S K hK hagree hkill using fun n s k => step (C n) (hcont n) s k
  let seq : ℕ → X × ℕ := fun n =>
    Nat.rec (motive := fun _ => X × ℕ) ((fun _ => OnePoint.infty), 0)
      (fun m p => (S m p.1 p.2, K m p.1 p.2)) n
  have hseq : ∀ n, seq (n + 1) = (S n (seq n).1 (seq n).2, K n (seq n).1 (seq n).2) :=
    fun n => rfl
  have hinc : ∀ n, (seq n).2 < (seq (n + 1)).2 := by
    intro n; rw [hseq]; exact hK _ _ _
  have hmono : StrictMono (fun n => (seq n).2) := strictMono_nat_of_lt_succ hinc
  have hge : ∀ n, n ≤ (seq n).2 := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ m ih => have := hinc m; omega
  have hag : ∀ n m, n ≤ m → ∀ i < (seq n).2, (seq m).1 i = (seq n).1 i := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => intro i _; rfl
    | succ m hnm ih =>
      intro i hi
      have hlt : i < (seq m).2 := lt_of_lt_of_le hi (hmono.monotone hnm)
      rw [hseq]
      simp only
      rw [hagree _ _ _ i hlt]
      exact ih i hi
  let x : X := fun i => (seq (i + 1)).1 i
  have hx : ∀ n, ∀ i < (seq (n + 1)).2, x i = (seq (n + 1)).1 i := by
    intro n i hi
    show (seq (i + 1)).1 i = (seq (n + 1)).1 i
    rcases le_total (i + 1) (n + 1) with h | h
    · exact (hag (i + 1) (n + 1) h i (by have := hge (i + 1); omega)).symm
    · exact hag (n + 1) (i + 1) h i hi
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hC (Set.mem_univ x))
  have hx' := hx n
  simp only [hseq] at hx'
  exact hkill n (seq n).1 (seq n).2 x hx' hn

lemma iUnion_mem (U : ℕ → Set X) (hU : ∀ k, U k ∈ IP) : (⋃ k, U k) ∈ IP := by
  choose C hC hcont using hU
  refine ⟨fun m => C (Nat.unpair m).1 (Nat.unpair m).2, ?_, fun m => hcont _ _⟩
  intro x hx
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hC k hk)
  exact Set.mem_iUnion.mpr ⟨Nat.pair k n, by simpa [Nat.unpair_pair] using hn⟩

lemma singleton_mem (y : X) : ({y} : Set X) ∈ IP := by
  refine ⟨fun _ => {y}, fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩, fun _ => ?_⟩
  apply continuous_of_const
  intro a b
  rw [Subsingleton.elim a b]

lemma sUnion_mem (F : Set (Set X)) (hF : F.Countable) (hFI : F ⊆ IP) : ⋃₀ F ∈ IP := by
  rcases F.eq_empty_or_nonempty with h | hne
  · subst h
    obtain ⟨C, hC, hcont⟩ := singleton_mem (fun _ => OnePoint.infty)
    exact ⟨C, by simp, hcont⟩
  · obtain ⟨g, rfl⟩ := hF.exists_eq_range hne
    rw [Set.sUnion_range]
    exact iUnion_mem g (fun k => hFI ⟨k, rfl⟩)

lemma countable_mem (Y : Set X) (hY : Y.Countable) : Y ∈ IP := by
  have h := sUnion_mem ((fun y => ({y} : Set X)) '' Y) (hY.image _)
    (by rintro _ ⟨y, _, rfl⟩; exact singleton_mem y)
  obtain ⟨C, hC, hcont⟩ := h
  refine ⟨C, fun x hx => hC ?_, hcont⟩
  exact ⟨{x}, ⟨x, hx, rfl⟩, rfl⟩

lemma aleph0_lt_of {α : Type} (s : Set α) (h : ¬ s.Countable) : ℵ₀ < #s :=
  lt_of_not_ge (fun h' => h (Cardinal.le_aleph0_iff_set_countable.mp h'))

lemma lt_sInf' (S : Set Cardinal) (hne : S.Nonempty) (h : ∀ κ ∈ S, ℵ₀ < κ) : ℵ₀ < sInf S :=
  h _ (csInf_mem hne)

lemma singles_sUnion : ⋃₀ Set.range (fun y : X => ({y} : Set X)) = Set.univ := by
  ext x; simp

end T5Q326981

open T5Q326981 in
theorem OMA.solution : type_of% @OMA.S_mo_326981_c2.main := by
  refine ⟨⟨fω_inj, fω_surj⟩, univ_not_mem, ?_, ?_, ?_, ?_⟩
  · apply lt_sInf'
    · exact ⟨_, Set.range (fun y : X => ({y} : Set X)),
        (by rintro _ ⟨y, rfl⟩; exact singleton_mem y), by rw [singles_sUnion]; exact univ_not_mem, rfl⟩
    · rintro κ ⟨F, hFI, hU, rfl⟩
      exact aleph0_lt_of F (fun hc => hU (sUnion_mem F hc hFI))
  · apply lt_sInf'
    · exact ⟨_, Set.range (fun y : X => ({y} : Set X)),
        (by rintro _ ⟨y, rfl⟩; exact singleton_mem y), singles_sUnion, rfl⟩
    · rintro κ ⟨F, hFI, hU, rfl⟩
      exact aleph0_lt_of F (fun hc => univ_not_mem (hU ▸ sUnion_mem F hc hFI))
  · apply lt_sInf'
    · exact ⟨_, Set.univ, univ_not_mem, rfl⟩
    · rintro κ ⟨Y, hY, rfl⟩
      exact aleph0_lt_of Y (fun hc => hY (countable_mem Y hc))
  · apply lt_sInf'
    · exact ⟨_, OMA.S_mo_326981_c2.IP, subset_rfl, fun Y hY => ⟨Y, hY, subset_rfl⟩, rfl⟩
    · rintro κ ⟨F, hFI, hcof, rfl⟩
      refine aleph0_lt_of F (fun hc => ?_)
      have hU := sUnion_mem F hc hFI
      have hne : ⋃₀ F ≠ Set.univ := fun h => univ_not_mem (h ▸ hU)
      obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
      obtain ⟨B, hB, hxB⟩ := hcof {x} (singleton_mem x)
      exact hx ⟨B, hB, hxB rfl⟩

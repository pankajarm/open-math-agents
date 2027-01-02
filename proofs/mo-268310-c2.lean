import OMAStatements.S_mo_268310_c2

open OMA.S_mo_268310_c2 Cardinal Ordinal Filter
variable {β : Type}

private noncomputable def en (n : ℕ) (x : X β) : β :=
  ((Classical.choice (Cardinal.eq.mp (mk_nat.trans x.property.symm))) n).val

private lemma en_range (x : X β) : Set.range (fun n => en n x) = x.val := by
  let e : ℕ ≃ x.val := Classical.choice (Cardinal.eq.mp (mk_nat.trans x.property.symm))
  ext a
  constructor
  · rintro ⟨n,rfl⟩
    exact (e n).property
  · intro ha
    exact ⟨e.symm ⟨a,ha⟩, congrArg Subtype.val (e.apply_symm_apply ⟨a,ha⟩)⟩

private lemma coding (_hb : #β = ℵ_ 2) (hc : #β < 𝔠) : Nonempty (X β ↪ Set ℕ) := by
  have he : Function.Injective (fun x : X β => fun n => en n x) := by
    intro x y h
    exact Subtype.ext (by rw [← en_range x, ← en_range y]; exact congrArg Set.range h)
  apply (Cardinal.le_def _ _).mp
  apply (mk_le_of_injective he).trans
  rw [← power_def, mk_set, mk_nat, two_power_aleph0]
  exact (power_le_power_right hc.le).trans_eq continuum_power_aleph0

private lemma large_row (hb : #β = ℵ_ 2) (A : ℕ → Set β) (h : ∀ a, ∃ n, a ∈ A n) :
    ∃ n, #(A n) = ℵ_ 2 := by
  by_contra! hn
  have hlt (n : ℕ) : #(A n) < ℵ_ 2 :=
    lt_of_le_of_ne ((mk_set_le _).trans_eq hb) (hn n)
  have reg : Cardinal.IsRegular (ℵ_ 2 : Cardinal.{0}) := by
    rw [← one_add_one_eq_two]
    apply isRegular_aleph_add_one
  have lt : ℵ₀ < (ℵ_ 2 : Cardinal.{0}) := by simp
  have hu : (⋃ n, A n) = Set.univ := Set.eq_univ_of_forall (fun a => Set.mem_iUnion.mpr (h a))
  have bad : #(⋃ n, A n) < ℵ_ 2 := mk_iUnion_le_sum_mk.trans_lt <|
    (sum_le_mk_mul_iSup _).trans_lt <| mul_lt_of_lt lt.le (mk_nat.trans_lt lt)
      (iSup_lt_of_lt_cof_ord (by rw [reg.cof_ord,mk_nat];exact lt) hlt)
  rw [hu, mk_univ, hb] at bad
  exact lt_irrefl _ bad

private lemma spill {F : Filter (X β)} [CountableInterFilter F]
    (sm : ∀ A : Set (X β), #A < 𝔠 → ∀ᶠ x in F, x ∉ A) (c : X β ↪ Set ℕ)
    (A : Set (X β)) (hA : positive F A) :
    ∃ n, positive F (A ∩ {x | n ∈ c x}) ∧ positive F (A \ {x | n ∈ c x}) := by
  classical
  by_contra h
  have decideBit (n : ℕ) : ∃ b : Prop, ∀ᶠ x in F, x ∈ A → (n ∈ c x ↔ b) := by
    by_cases k : positive F (A ∩ {x | n ∈ c x})
    · have hh : ¬positive F (A \ {x | n ∈ c x}) := fun t => h ⟨n,k,t⟩
      exact ⟨True,(not_frequently.mp hh).mono fun x hx ha =>
        iff_true_intro (by by_contra h'; exact hx ⟨ha,h'⟩)⟩
    · exact ⟨False,(not_frequently.mp k).mono fun x hx ha =>
        iff_false_intro (fun h' => hx ⟨ha,h'⟩)⟩
  choose b hb using decideBit
  let T : Set (X β) := {x | c x = {n | b n}}
  have hs : T.Subsingleton := fun _ hx _ hy => c.injective (Eq.trans hx (Eq.symm hy))
  have hh := sm T ((le_aleph0_iff_set_countable.mpr hs.countable).trans_lt aleph0_lt_continuum)
  obtain ⟨x,hx,h1,h2⟩ := (hA.and_eventually ((eventually_countable_forall.mpr hb).and hh)).exists
  exact h2 (Set.ext fun n => h1 n hx)

private lemma chain {F : Filter (X β)} [F.NeBot] (s : ℕ → Set (X β))
    (hs : ∀ A, positive F A → ∃ n, positive F (A ∩ s n) ∧ positive F (A \ s n))
    (D : Set (Set (X β))) (_hd : ∀ A ∈ D, positive F A)
    (dense : ∀ A, positive F A → ∃ B ∈ D, below F B A) :
    ∃ f : ℕ → Set (X β), (∀ n, f n ∈ D ∧ below F (f (n+1)) (f n)) ∧
      ¬ ∃ B, positive F B ∧ ∀ n, below F B (f n) := by
  classical
  have step (n : ℕ) (A : D) :
      ∃ B : D, below F B.val A.val ∧ (below F B.val (s n) ∨ below F B.val (s n)ᶜ) := by
    by_cases h : positive F (A.val ∩ s n)
    · obtain ⟨B,hB,k⟩ := dense _ h
      exact ⟨⟨B,hB⟩, k.mono fun _ ht x => (ht x).1,
        Or.inl (k.mono fun _ ht x => (ht x).2)⟩
    · refine ⟨A, Eventually.of_forall (fun _ => id), Or.inr ?_⟩
      exact (not_frequently.mp h).mono fun _ hx ht hu => hx ⟨ht,hu⟩
  choose nextStep hnext using step
  obtain ⟨B,hB,-⟩ := dense Set.univ (Eventually.frequently (Eventually.of_forall
    fun x : X β => Set.mem_univ x))
  let f : ℕ → D := Nat.rec (motive := fun _ => D) ⟨B,hB⟩ nextStep
  refine ⟨fun n => (f n).val, fun n => ⟨(f n).property,(hnext n (f n)).1⟩, ?_⟩
  rintro ⟨C,hC,hf⟩
  obtain ⟨n,h1,h2⟩ := hs C hC
  have k : below F (f (n+1)).val (s n) ∨ below F (f (n+1)).val (s n)ᶜ :=
    (hnext n (f n)).2
  rcases k with k | k
  · obtain ⟨x,⟨ha,hb⟩,h3,h4⟩ := (h2.and_eventually ((hf (n+1)).and k)).exists
    exact hb (h4 (h3 ha))
  · obtain ⟨x,⟨ha,hb⟩,h3,h4⟩ := (h1.and_eventually ((hf (n+1)).and k)).exists
    exact h4 (h3 ha) hb

theorem OMA.solution : type_of% @OMA.S_mo_268310_c2.main := by
  intro β hb hc F _ _ fine sm
  obtain ⟨c⟩ := coding hb hc
  let s : ℕ → Set (X β) := fun n => {x | n ∈ c x}
  refine ⟨⟨en,en_range,?_⟩, ⟨s,spill sm c⟩, chain s (spill sm c)⟩
  intro A hA
  have h (a : β) : ∃ n, positive F (A ∩ {x | en n x = a}) := by
    by_contra hn
    have he : ∀ᶠ x in F, ∀ n, x ∉ A ∩ {y | en n y = a} :=
      eventually_countable_forall.mpr (fun n => not_frequently.mp fun h => hn ⟨n,h⟩)
    obtain ⟨x,hx,h1,h2⟩ := (hA.and_eventually ((fine a).and he)).exists
    rw [← en_range x] at h1
    obtain ⟨n,hn⟩ := h1
    exact h2 n ⟨hx,hn⟩
  exact ⟨h,large_row hb (fun n => {a | positive F (A ∩ {x | en n x = a})}) h⟩

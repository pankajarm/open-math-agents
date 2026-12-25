import OMAStatements.S_mo_451695
import Mathlib

namespace OMA_H_S
open OMA.S_mo_451695 FirstOrder Ordinal

theorem mem_Refl (x a : Ordinal.{0}) : a ∈ Refl x ↔ ∀ y, y < x → Reflects a (Refl y) := by
  rw [Refl]; rfl

theorem mono {a : Ordinal.{0}} {C D : Set Ordinal.{0}} (h : C ⊆ D) (hr : Reflects a C) : Reflects a D := by
  intro n φ p hp
  obtain ⟨b, hb, h1, h2⟩ := hr n φ p hp
  exact ⟨b, h hb, h1, h2⟩

theorem succ_iff (x a : Ordinal.{0}) : a ∈ Refl (x + 1) ↔ Reflects a (Refl x) := by
  rw [mem_Refl]
  constructor
  · intro h
    exact h x (by simp)
  · intro h y hy
    have hy' : y ≤ x := by simpa using hy
    refine mono ?_ h
    intro b hb
    rw [mem_Refl] at hb ⊢
    exact fun z hz => hb z (lt_of_lt_of_le hz hy')

theorem mem_L (a : Ordinal.{0}) (x : ZFSet.{0}) : x ∈ L a ↔ ∃ b, b < a ∧ x ∈ Def (L b) := by
  rw [L]; simp

instance : Countable (Σ n, setLang.Relations n) := by
  have : Function.Injective (fun s : Σ n, setLang.Relations n => s.1) := by
    rintro ⟨n, r⟩ ⟨m, s⟩ h
    cases r; cases s; rfl
  exact this.countable

instance : Countable (Σ n, soLang.Relations n) := by
  have : Function.Injective (fun s : Σ n, soLang.Relations n =>
      (show ℕ × ℕ from match s with
        | ⟨_, .mem⟩ => (0, 0)
        | ⟨_, .var i n⟩ => (i+1, n))) := by
    rintro ⟨n, r⟩ ⟨m, s⟩ h
    cases r <;> cases s <;> simp at h
    · rfl
    · obtain ⟨rfl, rfl⟩ := h; rfl
  exact this.countable

instance : ∀ n, IsEmpty (setLang.Functions n) := fun _ => inferInstanceAs (IsEmpty Empty)
instance : ∀ n, IsEmpty (soLang.Functions n) := fun _ => inferInstanceAs (IsEmpty Empty)

theorem cnt (Lg : FirstOrder.Language.{0,0}) [∀ n, IsEmpty (Lg.Functions n)] [Countable (Σ n, Lg.Relations n)]
    (α : Type) [Countable α] : Countable (Σ n, Lg.BoundedFormula α n) := by
  have : ∀ k : ℕ, Countable (Lg.Term (α ⊕ Fin k)) := by
    intro k
    have : Function.Surjective (fun v : α ⊕ Fin k => (Language.Term.var v : Lg.Term (α ⊕ Fin k))) := by
      intro t
      cases t with
      | var v => exact ⟨v, rfl⟩
      | func f _ => exact isEmptyElim f
    exact this.countable
  exact (Language.BoundedFormula.listEncode_sigma_injective (L := Lg) (α := α)).countable

theorem cntF (Lg : FirstOrder.Language.{0,0}) [∀ n, IsEmpty (Lg.Functions n)] [Countable (Σ n, Lg.Relations n)]
    (n : ℕ) : Countable (Lg.Formula (Fin n)) := by
  have := cnt Lg (Fin n)
  have h : Function.Injective (fun φ : Lg.Formula (Fin n) => (⟨0, φ⟩ : Σ k, Lg.BoundedFormula (Fin n) k)) := by
    intro a b h
    exact eq_of_heq (Sigma.mk.inj h).2
  exact h.countable

theorem cDef (X : Set ZFSet.{0}) (hX : X.Countable) : (Def X).Countable := by
  have := hX.to_subtype
  have := fun n => cntF setLang (n+1)
  let F : (Σ n, setLang.Formula (Fin (n + 1)) × (Fin n → X)) → Set ZFSet.{0} := fun s =>
    {x | ∀ y, y ∈ x ↔ ∃ h : y ∈ X, s.2.1.Realize (Fin.cons ⟨y, h⟩ s.2.2)}
  have hF : ∀ s, (F s).Subsingleton := by
    intro s x hx z hz
    ext y
    exact (hx y).trans (hz y).symm
  refine (Set.countable_iUnion fun s => (hF s).countable).mono (?_ : Def X ⊆ ⋃ s, F s)
  rintro x ⟨n, φ, p, h⟩
  exact Set.mem_iUnion.2 ⟨⟨n, φ, p⟩, h⟩

theorem ctIio (a : Ordinal.{0}) (ha : a < ω_ 1) : (Set.Iio a).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
  rw [← Cardinal.lt_aleph_one_iff, ← Cardinal.lt_ord, Cardinal.ord_aleph]
  exact ha

theorem cL (a : Ordinal.{0}) : a < ω_ 1 → (L a).Countable := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro ha
    have : L a = ⋃ b ∈ Set.Iio a, Def (L b) := by
      ext x; simp [mem_L]
    rw [this]
    exact (ctIio a ha).biUnion fun b hb => cDef _ (ih b hb (lt_trans hb ha))

theorem bdd {ι : Type 1} [Countable ι] (f : ι → Ordinal.{0}) (hf : ∀ i, f i < ω_ 1) : (⨆ i, f i) < ω_ 1 := by
  cases isEmpty_or_nonempty ι
  · rw [ciSup_of_empty, Ordinal.bot_eq_zero]
    exact Ordinal.omega_pos 1
  · obtain ⟨g, hg⟩ := exists_surjective_nat ι
    have : (⨆ i, f i) = ⨆ n, f (g n) := (hg.iSup_comp f).symm
    rw [this]
    exact Ordinal.iSup_lt_omega_one fun n => hf (g n)

theorem club (f : Ordinal.{0} → Ordinal.{0}) (hf : ∀ c, c < ω_ 1 → f c < ω_ 1) :
    IsClub {a : Set.Iio (ω_ 1 : Ordinal.{0}) | 0 < a.1 ∧ ∀ c, c < a.1 → f c < a.1} := by
  refine ⟨?_, ?_⟩
  · intro d hd hne hdir a ha
    refine ⟨?_, ?_⟩
    · obtain ⟨e, he⟩ := hne
      exact lt_of_lt_of_le (hd he).1 (ha.1 he)
    intro c hc
    have : ∃ e ∈ d, c < e.1 := by
      by_contra h
      push Not at h
      have : a ≤ ⟨c, lt_trans hc a.2⟩ := ha.2 (fun e he => h e he)
      exact absurd hc (not_lt.2 this)
    obtain ⟨e, he, hce⟩ := this
    exact lt_of_lt_of_le ((hd he).2 c hce) (ha.1 he)
  · intro x
    have hg : ∀ c, c < ω_ 1 → (⨆ e : Set.Iio c, max (f e.1) (c+1)) < ω_ 1 := by
      intro c hc
      have := (ctIio c hc).to_subtype
      exact bdd _ fun e => max_lt (hf _ (lt_trans e.2 hc)) ((Cardinal.isSuccLimit_omega 1).succ_lt hc)
    let g : Ordinal.{0} → Ordinal.{0} := fun c => max (c+1) (⨆ e : Set.Iio (c+1), f e.1)
    have hs : ∀ c, c < ω_ 1 → c + 1 < ω_ 1 := fun c hc => (Cardinal.isSuccLimit_omega 1).succ_lt hc
    have hg' : ∀ c, c < ω_ 1 → g c < ω_ 1 := by
      intro c hc
      have := (ctIio _ (hs c hc)).to_subtype
      exact max_lt (hs c hc) (bdd _ fun e => hf _ (lt_trans e.2 (hs c hc)))
    let s : ℕ → Ordinal.{0} := fun n => g^[n] (max x.1 1)
    have hsω : ∀ n, s n < ω_ 1 := by
      intro n
      induction n with
      | zero => exact max_lt x.2 (by simpa using hs 0 (Ordinal.omega_pos 1))
      | succ n ih =>
        simp only [s, Function.iterate_succ_apply']
        exact hg' _ ih
    refine ⟨⟨⨆ n, s n, Ordinal.iSup_lt_omega_one hsω⟩, ?_, ?_⟩
    refine ⟨?_, ?_⟩
    · exact lt_of_lt_of_le zero_lt_one (le_trans (le_max_right x.1 1) (Ordinal.le_iSup s 0))
    · intro c hc
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hc
      have h1 : f c ≤ s (n+1) := by
        have := (ctIio _ (hs _ (hsω n))).to_subtype
        have h2 : f c ≤ ⨆ e : Set.Iio (s n + 1), f e.1 :=
          Ordinal.le_iSup (fun e : Set.Iio (s n + 1) => f e.1) ⟨c, lt_trans hn (by simp)⟩
        have h5 : s (n+1) = g (s n) := Function.iterate_succ_apply' _ _ _
        rw [h5]
        exact le_trans h2 (le_max_right _ _)
      have h3 : s (n+1) < s (n+2) := by
        have : s (n+2) = g (s (n+1)) := Function.iterate_succ_apply' _ _ _
        rw [this]
        exact lt_of_lt_of_le (by simp) (le_max_left _ _)
      have h4 : f c < s (n+2) := lt_of_le_of_lt h1 h3
      exact lt_of_lt_of_le h4 (Ordinal.le_iSup s (n+2))
    · show x.1 ≤ ⨆ n, s n
      exact le_trans (le_max_left x.1 1) (Ordinal.le_iSup s 0)

theorem closure (D : Ordinal.{0} → Set Ordinal.{0}) :
    ∃ C : Set (Set.Iio (ω_ 1 : Ordinal.{0})), IsClub C ∧ ∀ a ∈ C, 0 < a.1 ∧ ∀ y < a.1, ∀ (n : ℕ) (φ : soLang.Formula (Fin n))
      (p : Fin n → ZFSet.{0}), Holds a.1 φ p → a.1 ∈ D y → ∃ b ∈ D y, b < a.1 ∧ Holds b φ p := by
  classical
  let W : Ordinal.{0} → (n : ℕ) → soLang.Formula (Fin n) → (Fin n → ZFSet.{0}) → Ordinal.{0} → Prop :=
    fun y n φ p b => b < ω_ 1 ∧ b ∈ D y ∧ Holds b φ p
  let w := fun y n φ p => if h : ∃ b, W y n φ p b then Classical.choose h else 0
  have hw : ∀ y n φ p, w y n φ p < ω_ 1 := by
    intro y n φ p
    simp only [w]
    split
    next h => exact (Classical.choose_spec h).1
    next => exact Ordinal.omega_pos 1
  let I : Ordinal.{0} → Type 1 := fun c =>
    Set.Iio (c+1) × Σ n, soLang.Formula (Fin n) × (Fin n → L c)
  have hs : ∀ c, c < ω_ 1 → c + 1 < ω_ 1 := fun c hc => (Cardinal.isSuccLimit_omega 1).succ_lt hc
  let T : Ordinal.{0} → Set Ordinal.{0} := fun c =>
    ⋃ y ∈ Set.Iio (c+1), ⋃ n : ℕ, ⋃ φ : soLang.Formula (Fin n),
      (fun p : Fin n → L c => w y n φ (fun k => (p k).1)) '' Set.univ
  have hT : ∀ c, c < ω_ 1 → (T c).Countable := by
    intro c hc
    have := (cL c hc).to_subtype
    have := cntF soLang
    exact (ctIio _ (hs c hc)).biUnion fun y _ => Set.countable_iUnion fun n =>
      Set.countable_iUnion fun φ => Set.countable_univ.image _
  have hTω : ∀ c, ∀ t ∈ T c, t < ω_ 1 := by
    intro c t ht
    simp only [T, Set.mem_iUnion, Set.mem_image] at ht
    obtain ⟨y, _, n, φ, p, _, rfl⟩ := ht
    exact hw _ _ _ _
  let f : Ordinal.{0} → Ordinal.{0} := fun c => max (c+1) (⨆ t : T c, t.1)
  have hf : ∀ c, c < ω_ 1 → f c < ω_ 1 := by
    intro c hc
    have := (hT c hc).to_subtype
    have : Small.{0} (T c) := inferInstance
    exact max_lt (hs c hc) (bdd _ fun t => hTω c t.1 t.2)
  refine ⟨_, club f hf, ?_⟩
  intro a ha
  refine ⟨ha.1, ?_⟩
  intro y hy n φ p hp haD
  replace ha := ha.2
  have hlim : ∀ c < a.1, c + 1 < a.1 := fun c hc => lt_of_le_of_lt (le_max_left _ _) (ha c hc)
  have hmono : ∀ b c : Ordinal.{0}, b ≤ c → L b ⊆ L c := by
    intro b c h x hx
    rw [mem_L] at hx ⊢
    obtain ⟨d, hd, hx⟩ := hx
    exact ⟨d, lt_of_lt_of_le hd h, hx⟩
  obtain ⟨hpL, _⟩ := id hp
  have : ∀ k, ∃ c < a.1, p k ∈ L c := by
    intro k
    obtain ⟨b, hb, h⟩ := (mem_L _ _).1 (hpL k)
    exact ⟨b+1, hlim b hb, (mem_L _ _).2 ⟨b, by simp, h⟩⟩
  choose g hg hgp using this
  obtain ⟨c, hc, hyc, hpc⟩ : ∃ c < a.1, y < c + 1 ∧ ∀ k, p k ∈ L c := by
    refine ⟨max y (Finset.univ.sup g), max_lt hy ?_, ?_, ?_⟩
    · exact (Finset.sup_lt_iff (lt_of_le_of_lt (zero_le) hy)).2 fun k _ => hg k
    · exact lt_of_le_of_lt (le_max_left _ _) (Order.lt_add_one_iff.2 le_rfl)
    · intro k
      exact hmono _ _ (le_trans (Finset.le_sup (Finset.mem_univ k)) (le_max_right _ _)) (hgp k)
  have hex : ∃ b, W y n φ p b := ⟨a.1, a.2, haD, hp⟩
  have hspec := Classical.choose_spec hex
  have hwT : w y n φ p ∈ T c := by
    simp only [T, Set.mem_iUnion, Set.mem_image]
    exact ⟨y, hyc, n, φ, fun k => ⟨p k, hpc k⟩, Set.mem_univ _, rfl⟩
  have hle : w y n φ p ≤ f c := by
    have := (hT c (lt_trans hc a.2)).to_subtype
    exact le_trans (Ordinal.le_iSup (fun t : T c => t.1) ⟨_, hwT⟩) (le_max_right _ _)
  have hlt := lt_of_le_of_lt hle (ha c hc)
  simp only [w, dif_pos hex] at hlt
  exact ⟨_, hspec.2.1, hlt, hspec.2.2⟩

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_451695.main := by
  open OMA_H_S OMA.S_mo_451695 in
  have h0 : Refl 0 = Set.univ := by
    ext a
    rw [mem_Refl]
    simp
  refine ⟨?_, OMA_H_S.succ_iff, ?_, ?_, ?_, ?_⟩
  · intro a
    have := OMA_H_S.succ_iff 0 a
    rwa [zero_add, h0] at this
  · intro x a
    induction a using WellFoundedLT.induction generalizing x with
    | ind a ih =>
      intro ha
      by_contra hlt
      push Not at hlt
      have hr := (OMA_H_S.mem_Refl x a).1 ha a hlt
      have htop : Holds a (⊤ : soLang.Formula (Fin 0)) Fin.elim0 :=
        ⟨fun k => k.elim0, fun V => by simp [FirstOrder.Language.Formula.Realize]⟩
      obtain ⟨b, hb, hba, _⟩ := hr 0 ⊤ Fin.elim0 htop
      exact absurd (ih b hba a hb) (not_le.2 hba)
  · obtain ⟨C, hC, h⟩ := OMA_H_S.closure Refl
    refine ⟨C, hC, fun a ha => ?_⟩
    have key : ∀ y, y ≤ a.1 → a.1 ∈ Refl y := by
      intro y
      induction y using WellFoundedLT.induction with
      | ind y ih =>
        intro hy
        rw [OMA_H_S.mem_Refl]
        intro z hz n φ p hp
        have hza := lt_of_lt_of_le hz hy
        exact (h a ha).2 z hza n φ p hp (ih z hz hza.le)
    exact key _ le_rfl
  · intro x y a ha hy n φ p hp
    have hr := (OMA_H_S.mem_Refl x a).1 ha y hy
    have hne : {b | b ∈ Refl y ∧ b < a ∧ Holds b φ p}.Nonempty := hr n φ p hp
    obtain ⟨b, ⟨hb, hba, hbh⟩, hmin⟩ := wellFounded_lt.has_min _ hne
    refine ⟨b, ⟨hb, fun hb' => ?_⟩, hba, hbh⟩
    obtain ⟨c, hc, hcb, hch⟩ := (OMA_H_S.succ_iff y b).1 hb' n φ p hbh
    exact hmin c ⟨hc, lt_trans hcb hba, hch⟩ hcb
  · intro D
    obtain ⟨C, hC, h⟩ := OMA_H_S.closure (fun _ => D)
    refine ⟨C, hC, fun a ha haD n φ p hp => ?_⟩
    exact (h a ha).2 0 (h a ha).1 n φ p hp haD

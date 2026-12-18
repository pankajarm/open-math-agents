import OMAStatements.S_mo_476742
import Mathlib.SetTheory.Ordinal.Principal

namespace OMA.S_mo_476742_Proof

open OMA.S_mo_476742

private lemma signSeq_ext {s t : SignSeq} (hlen : s.len = t.len)
    (hval : ∀ (ξ : Ordinal.{0}) (hs : ξ < s.len) (ht : ξ < t.len), s.val ξ hs = t.val ξ ht) :
    s = t := by
  cases s with
  | mk l1 v1 =>
    cases t with
    | mk l2 v2 =>
      dsimp only at hlen hval
      subst hlen
      congr 1
      funext ξ hξ
      exact hval ξ hξ hξ

private lemma signSeq_val_eq {A B : SignSeq} (h : A = B) (ξ : Ordinal.{0})
    (hA : ξ < A.len) (hB : ξ < B.len) : A.val ξ hA = B.val ξ hB := by
  subst h; rfl

-- Epsilon number properties
private lemma eps_gt_omega {α : Ordinal.{0}} (hα : Ordinal.omega0 ^ α = α) :
    Ordinal.omega0 < α := by
  have h1 : (1 : Ordinal.{0}) < Ordinal.omega0 := Ordinal.one_lt_omega0
  by_contra hle
  push_neg at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · have : Ordinal.omega0 < Ordinal.omega0 ^ Ordinal.omega0 :=
      calc Ordinal.omega0 = Ordinal.omega0 ^ (1 : Ordinal.{0}) := (Ordinal.opow_one _).symm
        _ < Ordinal.omega0 ^ Ordinal.omega0 :=
          (Ordinal.isNormal_opow h1).strictMono h1
    rw [hα] at this
    exact lt_irrefl _ this
  · have hlt' : α < Ordinal.omega0 ^ α := by
      rcases eq_or_lt_of_le (zero_le : 0 ≤ α) with rfl | hpos
      · simp
      · have h1le : (1 : Ordinal.{0}) ≤ α := by
          rw [show (1 : Ordinal.{0}) = Order.succ 0 by rw [Order.succ_eq_add_one, zero_add]]
          exact Order.succ_le_of_lt hpos
        calc α < Ordinal.omega0 := hlt
          _ = Ordinal.omega0 ^ (1 : Ordinal.{0}) := (Ordinal.opow_one _).symm
          _ ≤ Ordinal.omega0 ^ α := Ordinal.opow_le_opow_right Ordinal.omega0_pos h1le
    rw [hα] at hlt'
    exact lt_irrefl _ hlt'

private lemma eps_add_lt {α β γ : Ordinal.{0}} (hα : Ordinal.omega0 ^ α = α)
    (hβ : β < α) (hγ : γ < α) : β + γ < α := by
  rw [← hα] at hβ hγ ⊢
  exact Ordinal.principal_add_omega0_opow α hβ hγ

private lemma eps_add_eq {α β : Ordinal.{0}} (hα : Ordinal.omega0 ^ α = α)
    (hβ : β < α) : β + α = α := by
  apply le_antisymm
  · exact le_of_not_gt fun h => by
      have h1 : α < β + α := h
      have hsub : β + (α - β) = α := Ordinal.add_sub_cancel_of_le (le_of_lt hβ)
      have h2 : α - β < α := by
        by_contra hge
        push_neg at hge
        have : α - β = α := le_antisymm (Ordinal.sub_le_self α β) hge
        rw [this] at hsub
        exact ne_of_lt h1 hsub.symm
      exact not_lt_of_ge (le_of_eq hsub.symm) (eps_add_lt hα hβ h2)
  · exact le_add_self

private lemma eps_opow_lt {α β : Ordinal.{0}} (hα : Ordinal.omega0 ^ α = α)
    (hβ : β < α) : Ordinal.omega0 ^ β < α := by
  rw [← hα]
  exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hβ

private lemma eps_mul_lt {α β γ : Ordinal.{0}} (hα : Ordinal.omega0 ^ α = α)
    (hβ : β < α) (hγ : γ < α) : β * γ < α := by
  have h1 : β < Ordinal.omega0 ^ α := by rwa [hα]
  have h2 : γ < Ordinal.omega0 ^ α := by rwa [hα]
  have h1' : β ≤ Ordinal.omega0 ^ β := Ordinal.right_le_opow β Ordinal.one_lt_omega0
  have h2' : γ ≤ Ordinal.omega0 ^ γ := Ordinal.right_le_opow γ Ordinal.one_lt_omega0
  calc β * γ ≤ Ordinal.omega0 ^ β * Ordinal.omega0 ^ γ := mul_le_mul' h1' h2'
    _ = Ordinal.omega0 ^ (β + γ) := (Ordinal.opow_add Ordinal.omega0 β γ).symm
    _ < α := eps_opow_lt hα (eps_add_lt hα hβ hγ)

-- cumLen properties
private lemma cumLen_zero (f : Ordinal.{0} → SignSeq) : cumLen f 0 = 0 := by
  unfold cumLen; exact Ordinal.limitRecOn_zero _ _ _

private lemma cumLen_succ (f : Ordinal.{0} → SignSeq) (ι : Ordinal.{0}) :
    cumLen f (Order.succ ι) = cumLen f ι + (f ι).len := by
  unfold cumLen
  rw [Order.succ_eq_add_one]
  exact Ordinal.limitRecOn_add_one _ _ _ _

private lemma cumLen_limit (f : Ordinal.{0} → SignSeq) {μ : Ordinal.{0}} (hμ : Order.IsSuccLimit μ) :
    cumLen f μ = ⨆ ι : Set.Iio μ, cumLen f ι.1 := by
  unfold cumLen
  exact Ordinal.limitRecOn_limit _ _ _ _ hμ

private lemma cumLen_mono (f : Ordinal.{0} → SignSeq) : Monotone (cumLen f) := by
  intro a b hab
  induction b using Ordinal.limitRecOn with
  | zero =>
    have ha : a = 0 := le_antisymm hab zero_le
    rw [ha]
  | add_one b ih =>
    rw [← Order.succ_eq_add_one] at hab ⊢
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · rw [cumLen_succ]
      have hle : a ≤ b := (Order.lt_succ_iff (a := a) (b := b)).1 hlt
      exact le_trans (ih hle) (le_self_add : cumLen f b ≤ cumLen f b + (f b).len)
  | limit μ hμ ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · rw [cumLen_limit f hμ]
      exact le_ciSup (f := fun ι : Set.Iio μ => cumLen f ι.1) Ordinal.bddAbove_of_small ⟨a, hlt⟩

private lemma cumLen_congr {f g : Ordinal.{0} → SignSeq} {γ : Ordinal.{0}}
    (h : ∀ ι < γ, (f ι).len = (g ι).len) :
    ∀ β ≤ γ, cumLen f β = cumLen g β := by
  intro β hβ
  induction β using Ordinal.limitRecOn with
  | zero => rw [cumLen_zero, cumLen_zero]
  | add_one β ih =>
    rw [← Order.succ_eq_add_one] at hβ ⊢
    have hβlt : β < γ := lt_of_lt_of_le (Order.lt_succ β) hβ
    rw [cumLen_succ, cumLen_succ, ih (le_of_lt hβlt), h β hβlt]
  | limit μ hμ ih =>
    rw [cumLen_limit f hμ, cumLen_limit g hμ]
    congr 1; funext ⟨ι, hι⟩
    exact ih ι hι (le_trans (le_of_lt hι) hβ)

private lemma cumLen_le_mul (f : Ordinal.{0} → SignSeq) (M : Ordinal.{0}) (γ : Ordinal.{0})
    (hM : ∀ ι < γ, (f ι).len ≤ M) :
    cumLen f γ ≤ M * γ := by
  induction γ using Ordinal.limitRecOn with
  | zero => rw [cumLen_zero, mul_zero]
  | add_one β ih =>
    rw [← Order.succ_eq_add_one, cumLen_succ, Order.succ_eq_add_one, mul_add_one]
    exact add_le_add (ih (fun ι hι => hM ι (lt_trans hι (Order.lt_succ β)))) (hM β (Order.lt_succ β))
  | limit μ hμ ih =>
    haveI : Nonempty (Set.Iio μ) := ⟨⟨0, hμ.bot_lt⟩⟩
    rw [cumLen_limit f hμ]
    apply ciSup_le
    rintro ⟨ι, hι⟩
    exact le_trans (ih ι hι (fun ζ hζ => hM ζ (lt_trans hζ hι)))
      (mul_le_mul' le_rfl (le_of_lt hι))

private lemma le_cumLen_of_one_le (f : Ordinal.{0} → SignSeq) (γ : Ordinal.{0})
    (h1 : ∀ ι < γ, 1 ≤ (f ι).len) :
    γ ≤ cumLen f γ := by
  induction γ using Ordinal.limitRecOn with
  | zero => rw [cumLen_zero]
  | add_one β ih =>
    rw [← Order.succ_eq_add_one, cumLen_succ, Order.succ_eq_add_one]
    exact add_le_add (ih (fun ι hι => h1 ι (lt_trans hι (Order.lt_succ β)))) (h1 β (Order.lt_succ β))
  | limit μ hμ ih =>
    rw [cumLen_limit f hμ]
    conv_lhs => rw [← hμ.sSup_Iio]
    apply csSup_le ⟨0, hμ.bot_lt⟩
    intro ι hι
    exact le_trans (ih ι hι (fun ζ hζ => h1 ζ (lt_trans hζ hι)))
      (le_ciSup (f := fun ι : Set.Iio μ => cumLen f ι.1) Ordinal.bddAbove_of_small ⟨ι, hι⟩)

private lemma exists_blockIdx {f : Ordinal.{0} → SignSeq} {γ ξ : Ordinal.{0}}
    (hξ : ξ < cumLen f γ) :
    blockIdx f ξ < γ ∧ cumLen f (blockIdx f ξ) ≤ ξ ∧ ξ < cumLen f (Order.succ (blockIdx f ξ)) := by
  have hne : {ι : Ordinal.{0} | ξ < cumLen f (Order.succ ι)}.Nonempty := by
    induction γ using Ordinal.limitRecOn with
    | zero => rw [cumLen_zero] at hξ; exact (not_lt_of_ge zero_le hξ).elim
    | add_one β ih =>
      rw [← Order.succ_eq_add_one] at hξ
      by_cases h : ξ < cumLen f β
      · exact ih h
      · exact ⟨β, hξ⟩
    | limit μ hμ ih =>
      have : Nonempty (Set.Iio μ) := ⟨⟨0, hμ.bot_lt⟩⟩
      rw [cumLen_limit f hμ] at hξ
      rcases (lt_ciSup_iff Ordinal.bddAbove_of_small).1 hξ with ⟨⟨ι, hι⟩, hξ'⟩
      exact ih ι hι hξ'
  have hmem : ξ < cumLen f (Order.succ (blockIdx f ξ)) := csInf_mem hne
  have hle_ξ : cumLen f (blockIdx f ξ) ≤ ξ := by
    by_contra hgt
    push_neg at hgt
    have hlt_ex : ∃ ι < blockIdx f ξ, ξ < cumLen f (Order.succ ι) := by
      suffices ∀ β : Ordinal.{0}, ξ < cumLen f β → ∃ ι < β, ξ < cumLen f (Order.succ ι) from
        this (blockIdx f ξ) hgt
      intro β
      induction β using Ordinal.limitRecOn with
      | zero => intro h; rw [cumLen_zero] at h; exact (not_lt_of_ge zero_le h).elim
      | add_one δ _ =>
        intro h
        rw [← Order.succ_eq_add_one] at h ⊢
        exact ⟨δ, Order.lt_succ δ, h⟩
      | limit μ hμ ih =>
        intro h
        have : Nonempty (Set.Iio μ) := ⟨⟨0, hμ.bot_lt⟩⟩
        rw [cumLen_limit f hμ] at h
        rcases (lt_ciSup_iff Ordinal.bddAbove_of_small).1 h with ⟨⟨ι, hι⟩, h'⟩
        rcases ih ι hι h' with ⟨ζ, hζ, hζ'⟩
        exact ⟨ζ, lt_trans hζ hι, hζ'⟩
    rcases hlt_ex with ⟨ι, hι, hι'⟩
    have hle_ι : blockIdx f ξ ≤ ι := csInf_le (OrderBot.bddBelow _) hι'
    exact not_lt_of_ge hle_ι hι
  have hlt_γ : blockIdx f ξ < γ := by
    by_contra hge
    push_neg at hge
    have := cumLen_mono f hge
    exact not_lt_of_ge (le_trans this hle_ξ) hξ
  exact ⟨hlt_γ, hle_ξ, hmem⟩

private lemma blockIdx_eq_of_bounds {f : Ordinal.{0} → SignSeq} {ξ β : Ordinal.{0}}
    (h1 : cumLen f β ≤ ξ) (h2 : ξ < cumLen f (Order.succ β)) :
    blockIdx f ξ = β := by
  apply le_antisymm
  · exact csInf_le (OrderBot.bddBelow _) h2
  · by_contra hlt
    push_neg at hlt
    have hsucc : Order.succ (blockIdx f ξ) ≤ β := Order.succ_le_of_lt hlt
    have hmem : ξ < cumLen f (Order.succ (blockIdx f ξ)) :=
      csInf_mem (s := {ι : Ordinal.{0} | ξ < cumLen f (Order.succ ι)}) ⟨β, h2⟩
    have := le_trans (cumLen_mono f hsucc) h1
    exact not_lt_of_ge this hmem

-- posCount properties
private lemma posCount_zero (s : SignSeq) : posCount s 0 = 0 := by
  unfold posCount; exact Ordinal.limitRecOn_zero _ _ _

private lemma posCount_succ (s : SignSeq) (ζ : Ordinal.{0}) :
    posCount s (Order.succ ζ) =
      if h : ζ < s.len then (if s.val ζ h then posCount s ζ + 1 else posCount s ζ)
      else posCount s ζ := by
  unfold posCount
  rw [Order.succ_eq_add_one]
  exact Ordinal.limitRecOn_add_one _ _ _ _

private lemma posCount_limit (s : SignSeq) {μ : Ordinal.{0}} (hμ : Order.IsSuccLimit μ) :
    posCount s μ = ⨆ ζ : Set.Iio μ, posCount s ζ.1 := by
  unfold posCount
  exact Ordinal.limitRecOn_limit _ _ _ _ hμ

private lemma posCount_le (s : SignSeq) (η : Ordinal.{0}) : posCount s η ≤ η := by
  induction η using Ordinal.limitRecOn with
  | zero => rw [posCount_zero]
  | add_one ζ ih =>
    rw [← Order.succ_eq_add_one, posCount_succ, Order.succ_eq_add_one]
    split
    · split
      · exact add_le_add ih le_rfl
      · exact le_trans ih le_self_add
    · exact le_trans ih le_self_add
  | limit μ hμ ih =>
    haveI : Nonempty (Set.Iio μ) := ⟨⟨0, hμ.bot_lt⟩⟩
    rw [posCount_limit s hμ]
    apply ciSup_le
    rintro ⟨ζ, hζ⟩
    exact le_trans (ih ζ hζ) (le_of_lt hζ)

private lemma posCount_trunc (α : Ordinal.{0}) (s : SignSeq) :
    ∀ η ≤ α, posCount (trunc α s) η = posCount s η := by
  intro η hη
  induction η using Ordinal.limitRecOn with
  | zero => rw [posCount_zero, posCount_zero]
  | add_one ζ ih =>
    rw [← Order.succ_eq_add_one] at hη ⊢
    have hζlt : ζ < α := lt_of_lt_of_le (Order.lt_succ ζ) hη
    rw [posCount_succ, posCount_succ, ih (le_of_lt hζlt)]
    by_cases hζs : ζ < s.len <;> simp [trunc, hζlt, hζs] <;> rfl
  | limit μ hμ ih =>
    rw [posCount_limit _ hμ, posCount_limit _ hμ]
    congr 1; funext ⟨ζ, hζ⟩
    exact ih ζ hζ (le_trans (le_of_lt hζ) hη)

private lemma trunc_eq_self_of_le {α : Ordinal.{0}} {s : SignSeq} (h : s.len ≤ α) :
    trunc α s = s := by
  apply signSeq_ext
  · exact min_eq_right h
  · intro _ _ _; rfl

-- Part 1: single term truncation
private lemma part1 (α : Ordinal.{0}) (hα : Ordinal.omega0 ^ α = α)
    (sgn : Bool) (tail s : SignSeq) (htail : tail.len ≤ Ordinal.omega0) :
    (s.len < α →
      (termSignSeq sgn tail s).len < α ∧
      trunc α (termSignSeq sgn tail s) = termSignSeq sgn tail s) ∧
    (α ≤ s.len →
      α ≤ (termSignSeq sgn tail s).len ∧
      trunc α (termSignSeq sgn tail s) = termSignSeq sgn emptySignSeq (trunc α s)) := by
  have hωα : Ordinal.omega0 < α := eps_gt_omega hα
  have h1α : (1 : Ordinal.{0}) < α := lt_trans Ordinal.one_lt_omega0 hωα
  constructor
  · intro hslen
    have hbody_lt : (omegaBody sgn s).len < α := by
      simp only [omegaBody, concatFamily]
      have hM : ∀ η < s.len, (constSignSeq (Ordinal.omega0 ^ (posCount s η + 1))
          (if h : η < s.len then (if sgn then s.val η h else !(s.val η h)) else sgn)).len ≤
          Ordinal.omega0 ^ s.len := by
        intro η hη
        simp only [constSignSeq]
        apply Ordinal.opow_le_opow_right Ordinal.omega0_pos
        have h1 : posCount s η ≤ η := posCount_le s η
        exact Order.succ_le_of_lt (lt_of_le_of_lt h1 hη)
      have hle := cumLen_le_mul _ (Ordinal.omega0 ^ s.len) s.len hM
      exact lt_of_le_of_lt hle (eps_mul_lt hα (eps_opow_lt hα hslen) hslen)
    have htail_lt : (realTail s tail).len < α := by
      simp only [realTail, concatFamily]
      have hM : ∀ k < tail.len, (constSignSeq (Ordinal.omega0 ^ posCount s s.len)
          (if h : k < tail.len then tail.val k h else true)).len ≤
          Ordinal.omega0 ^ s.len := by
        intro _ _
        simp only [constSignSeq]
        exact Ordinal.opow_le_opow_right Ordinal.omega0_pos (posCount_le s s.len)
      have hle := cumLen_le_mul _ (Ordinal.omega0 ^ s.len) tail.len hM
      exact lt_of_le_of_lt hle
        (eps_mul_lt hα (eps_opow_lt hα hslen) (lt_of_le_of_lt htail hωα))
    have hterm_lt : (termSignSeq sgn tail s).len < α := by
      simp only [termSignSeq, append, constSignSeq]
      exact eps_add_lt hα (eps_add_lt hα h1α hbody_lt) htail_lt
    exact ⟨hterm_lt, trunc_eq_self_of_le (le_of_lt hterm_lt)⟩
  · intro hαs
    let f1 : Ordinal.{0} → SignSeq := fun η =>
      constSignSeq (Ordinal.omega0 ^ (posCount s η + 1))
        (if h : η < s.len then (if sgn then s.val η h else !(s.val η h)) else sgn)
    let f2 : Ordinal.{0} → SignSeq := fun η =>
      constSignSeq (Ordinal.omega0 ^ (posCount (trunc α s) η + 1))
        (if h : η < (trunc α s).len then (if sgn then (trunc α s).val η h else !((trunc α s).val η h)) else sgn)
    have hf_eq : ∀ η < α, f1 η = f2 η := by
      intro η hη
      have hηs : η < s.len := lt_of_lt_of_le hη hαs
      have hηt : η < (trunc α s).len := by simp [trunc, hη, hηs]
      simp only [f1, f2, posCount_trunc α s η (le_of_lt hη), hηs, hηt, ↓reduceDIte]
      rfl
    have hcum_eq : ∀ β ≤ α, cumLen f1 β = cumLen f2 β :=
      cumLen_congr (fun η hη => congrArg SignSeq.len (hf_eq η hη))
    have hcum_lt : ∀ β < α, cumLen f1 β < α := by
      intro β hβ
      have hM : ∀ η < β, (f1 η).len ≤ Ordinal.omega0 ^ β := by
        intro η hη
        simp only [f1, constSignSeq]
        apply Ordinal.opow_le_opow_right Ordinal.omega0_pos
        exact Order.succ_le_of_lt (lt_of_le_of_lt (posCount_le s η) hη)
      exact lt_of_le_of_lt (cumLen_le_mul f1 (Ordinal.omega0 ^ β) β hM)
        (eps_mul_lt hα (eps_opow_lt hα hβ) hβ)
    have h1le : ∀ η < α, 1 ≤ (f1 η).len := by
      intro η _
      simp only [f1, constSignSeq]
      rw [show (1 : Ordinal.{0}) = Order.succ 0 by rw [Order.succ_eq_add_one, zero_add]]
      exact Order.succ_le_of_lt (Ordinal.opow_pos _ Ordinal.omega0_pos)
    have hcum_α : cumLen f1 α = α := by
      apply le_antisymm
      · have hlim : Order.IsSuccLimit α :=
          ⟨fun h => not_lt_of_ge (h zero_le) (lt_trans Ordinal.omega0_pos hωα),
           fun β hβ => hβ.2 (Order.lt_succ β) (by rw [Order.succ_eq_add_one]; exact eps_add_lt hα hβ.1 h1α)⟩
        haveI : Nonempty (Set.Iio α) := ⟨⟨0, hlim.bot_lt⟩⟩
        rw [cumLen_limit f1 hlim]
        exact ciSup_le (fun ⟨β, hβ⟩ => le_of_lt (hcum_lt β hβ))
      · exact le_cumLen_of_one_le f1 α h1le
    have hbody_ge : α ≤ (omegaBody sgn s).len := by
      change α ≤ cumLen f1 s.len
      rw [← hcum_α]
      exact cumLen_mono f1 hαs
    have hterm_ge : α ≤ (termSignSeq sgn tail s).len := by
      simp only [termSignSeq, append, constSignSeq]
      exact le_trans hbody_ge (le_trans le_add_self le_self_add)
    have htrunc_len : (trunc α s).len = α := min_eq_left hαs
    have hrhs_len : (termSignSeq sgn emptySignSeq (trunc α s)).len = α := by
      simp only [termSignSeq, append, constSignSeq, realTail, emptySignSeq, concatFamily,
        cumLen_zero, add_zero]
      change 1 + cumLen f2 (trunc α s).len = α
      rw [htrunc_len, ← hcum_eq α le_rfl, hcum_α]
      exact eps_add_eq hα h1α
    refine ⟨hterm_ge, ?_⟩
    apply signSeq_ext
    · rw [hrhs_len]
      exact min_eq_left hterm_ge
    · intro ξ hξ1 hξ2
      have hξα : ξ < α := by rwa [hrhs_len] at hξ2
      change (termSignSeq sgn tail s).val ξ (lt_of_lt_of_le hξα hterm_ge) =
        (termSignSeq sgn emptySignSeq (trunc α s)).val ξ hξ2
      simp only [termSignSeq, append, constSignSeq]
      by_cases hξ0 : ξ < 1
      · have hlt1 : ξ < 1 + (omegaBody sgn s).len := lt_of_lt_of_le hξ0 le_self_add
        have hlt2 : ξ < 1 + (omegaBody sgn (trunc α s)).len := lt_of_lt_of_le hξ0 le_self_add
        simp [hξ0, hlt1, hlt2]
      · have hξsub : ξ - 1 < α := lt_of_le_of_lt (Ordinal.sub_le_self ξ 1) hξα
        have hlt_lhs : ξ < 1 + (omegaBody sgn s).len := by
          have h1s : 1 + (ξ - 1) = ξ := Ordinal.add_sub_cancel_of_le (not_lt.1 hξ0)
          rw [← h1s]
          exact add_lt_add_right (lt_of_lt_of_le hξsub hbody_ge) 1
        have hlt_rhs : ξ < 1 + (omegaBody sgn (trunc α s)).len := by
          change ξ < 1 + cumLen f2 (trunc α s).len
          rw [htrunc_len, ← hcum_eq α le_rfl, hcum_α, eps_add_eq hα h1α]
          exact hξα
        have hsub_lhs : ξ - 1 < (omegaBody sgn s).len := lt_of_lt_of_le hξsub hbody_ge
        have hsub_rhs : ξ - 1 < (omegaBody sgn (trunc α s)).len := by
          change ξ - 1 < cumLen f2 (trunc α s).len
          rw [htrunc_len, ← hcum_eq α le_rfl, hcum_α]
          exact hξsub
        simp only [hlt_lhs, hlt_rhs, hξ0, hsub_lhs, hsub_rhs, ↓reduceDIte]
        change (concatFamily s.len f1).val (ξ - 1) hsub_lhs =
          (concatFamily (trunc α s).len f2).val (ξ - 1) hsub_rhs
        have hξ_cum : ξ - 1 < cumLen f1 α := by rwa [hcum_α]
        rcases exists_blockIdx hξ_cum with ⟨hι_lt, hι_le, hι_gt⟩
        have hidx1 : blockIdx f2 (ξ - 1) = blockIdx f1 (ξ - 1) := by
          apply blockIdx_eq_of_bounds
          · rw [← hcum_eq _ (le_of_lt hι_lt)]; exact hι_le
          · rw [← hcum_eq _ (Order.succ_le_of_lt hι_lt)]; exact hι_gt
        simp only [concatFamily, hidx1, ← hcum_eq _ (le_of_lt hι_lt), ← hf_eq _ hι_lt]

-- Part 2: general Hahn series truncation
private lemma part2 (α : Ordinal.{0}) (hα : Ordinal.omega0 ^ α = α)
    (γ : Ordinal.{0}) (sgn : Ordinal.{0} → Bool) (tail s : Ordinal.{0} → SignSeq)
    (htail : ∀ ι < γ, (tail ι).len ≤ Ordinal.omega0) :
    let terms := fun ι => termSignSeq (sgn ι) (tail ι) (s ι)
    let X := concatFamily γ terms
    (X.len ≤ α → trunc α X = X) ∧
    (α < X.len →
      ∃! β : Ordinal.{0}, β < γ ∧
        cumLen terms β ≤ α ∧ α < cumLen terms (Order.succ β) ∧
        (cumLen terms β = α → trunc α X = concatFamily β terms) ∧
        (cumLen terms β < α →
          α ≤ (s β).len ∧
          trunc α X =
            append (concatFamily β terms)
              (termSignSeq (sgn β) emptySignSeq (trunc α (s β))))) := by
  intro terms X
  refine ⟨fun hle => trunc_eq_self_of_le hle, fun hαX => ?_⟩
  rcases exists_blockIdx (f := terms) (γ := γ) (ξ := α) hαX with ⟨hβγ, hβle, hβgt⟩
  refine ⟨blockIdx terms α, ⟨hβγ, hβle, hβgt, ?_, ?_⟩, ?_⟩
  · intro hβeq
    apply signSeq_ext
    · simp only [trunc, concatFamily, min_eq_left (le_of_lt hαX), hβeq]
    · intro ξ _ _
      rfl
  · intro hβlt
    have hterm_ge : α ≤ (terms (blockIdx terms α)).len := by
      by_contra hlt
      push_neg at hlt
      rw [cumLen_succ] at hβgt
      exact not_lt_of_ge (le_of_lt (eps_add_lt hα hβlt hlt)) hβgt
    have hs_ge : α ≤ (s (blockIdx terms α)).len := by
      by_contra hlt
      push_neg at hlt
      have := ((part1 α hα (sgn (blockIdx terms α)) (tail (blockIdx terms α))
        (s (blockIdx terms α)) (htail _ hβγ)).1 hlt).1
      exact not_lt_of_ge hterm_ge this
    have hp1 := (part1 α hα (sgn (blockIdx terms α)) (tail (blockIdx terms α))
      (s (blockIdx terms α)) (htail _ hβγ)).2 hs_ge
    refine ⟨hs_ge, ?_⟩
    have hrhs_term_len : (termSignSeq (sgn (blockIdx terms α)) emptySignSeq
        (trunc α (s (blockIdx terms α)))).len = α := by
      rw [← hp1.2]
      exact min_eq_left hp1.1
    apply signSeq_ext
    · change min α (cumLen terms γ) = cumLen terms (blockIdx terms α) +
        (termSignSeq (sgn (blockIdx terms α)) emptySignSeq (trunc α (s (blockIdx terms α)))).len
      have hαcum : α ≤ cumLen terms γ := le_of_lt hαX
      rw [min_eq_left hαcum, hrhs_term_len]
      exact (eps_add_eq hα hβlt).symm
    · intro ξ hξ1 hξ2
      have hξα : ξ < α := lt_of_lt_of_le hξ1 (min_le_left _ _)
      change (concatFamily γ terms).val ξ (lt_trans hξα hαX) =
        (append (concatFamily (blockIdx terms α) terms)
          (termSignSeq (sgn (blockIdx terms α)) emptySignSeq (trunc α (s (blockIdx terms α))))).val ξ hξ2
      simp only [append, concatFamily]
      by_cases hξβ : ξ < cumLen terms (blockIdx terms α)
      · simp only [hξβ, ↓reduceDIte]
      · have hξsub : ξ - cumLen terms (blockIdx terms α) < α :=
          lt_of_le_of_lt (Ordinal.sub_le_self _ _) hξα
        have hξsub_t : ξ - cumLen terms (blockIdx terms α) <
            (termSignSeq (sgn (blockIdx terms α)) emptySignSeq
              (trunc α (s (blockIdx terms α)))).len := by
          rwa [hrhs_term_len]
        simp only [hξβ, hξsub_t, ↓reduceDIte]
        have hidx : blockIdx terms ξ = blockIdx terms α :=
          blockIdx_eq_of_bounds (not_lt.1 hξβ) (lt_trans hξα hβgt)
        have hξsub_orig : ξ - cumLen terms (blockIdx terms α) < (terms (blockIdx terms α)).len :=
          lt_of_lt_of_le hξsub hterm_ge
        simp only [hidx, hξsub_orig, ↓reduceDIte]
        exact signSeq_val_eq hp1.2 (ξ - cumLen terms (blockIdx terms α))
          (by simp [trunc, hξsub]; exact hξsub_orig) hξsub_t
  · intro β' ⟨_, h1, h2, _, _⟩
    exact (blockIdx_eq_of_bounds h1 h2).symm

end OMA.S_mo_476742_Proof

theorem OMA.solution : type_of% @OMA.S_mo_476742.main :=
  fun α hα => ⟨OMA.S_mo_476742_Proof.part1 α hα, OMA.S_mo_476742_Proof.part2 α hα⟩

import OMAStatements.S_mo_376403_c2

/-!
# Proof of `mo-376403-c2`

Credit: @pankajarm; question asked on MathOverflow by Tim Campion (2020); parent statement
`statements/mo-376403.lean` by @marcusbuffett (PR #83065); parent proof `proofs/mo-376403.lean`
by @Interne52105110 (PR #143018; no shorter-proof records on main).

Conjunct (1) reuses the running-maximum construction of @Interne52105110 (PR #143018): a countable
limit ordinal `α` has a monotone cofinal sequence `a : ℕ → Ordinal.{0}` below `α`, and setting
`f β = 0` when `β ≤ a 0` and `f β = a (N - 1)` for the least `N` with `β ≤ a N` yields a weakly
increasing regressive function with cofinal image.

For conjunct (2), let `α` be a countable limit ordinal:
* If `f` is regressive on the limit ordinals `< α` with image cofinal in `α`, then for every
  `δ < α` there is a limit ordinal `γ < α` with `δ ≤ f γ < γ`, so the limit ordinals `< α` are
  cofinal in `α`.
* Conversely, if the limit ordinals `< α` are cofinal in `α`, the same function `fn a` restricts
  to a weakly increasing regressive function on limit ordinals `< α`; given `δ < α`, pick `k` with
  `δ ≤ a k` and a limit ordinal `γ < α` with `Order.succ (a k) ≤ γ`, so `a k < γ` forces
  `k < Nat.find ...` and hence `δ ≤ a k ≤ fn a γ`.
* Finally, if `α = β + ω`, then every limit ordinal `γ < α` satisfies `γ ≤ β` (any ordinal in
  `(β, β + ω)` is of the form `β + (n + 1)` and hence a successor), so `β + 1 < α` has no limit
  ordinal `γ < α` above it. Conversely, if `α` is a limit ordinal not of the form `β + ω`, then
  for every `δ < α` we have `δ + n < α` for all `n : ℕ`, hence `δ + ω ≤ α`, hence `δ + ω < α`,
  giving a limit ordinal `< α` above `δ`.
-/

namespace MO376403C2

open Ordinal Cardinal

private theorem exists_seq (α : Ordinal.{0}) (hα : Order.IsSuccLimit α) (hc : α.card ≤ ℵ₀) :
    ∃ a : ℕ → Ordinal.{0}, Monotone a ∧ (∀ n, a n < α) ∧ ∀ δ < α, ∃ n, δ ≤ a n := by
  have hpos : (0 : Ordinal.{0}) < α := pos_iff_ne_zero.mpr hα.ne_bot
  have hcount : (Set.Iio α).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
    exact hc
  obtain ⟨e, he⟩ := hcount.exists_eq_range ⟨0, hpos⟩
  have hlt : ∀ n, e n < α := by
    intro n
    have h : e n ∈ Set.Iio α := by
      rw [he]
      exact Set.mem_range_self n
    exact h
  refine ⟨fun n => (Finset.range (n + 1)).sup e, ?_, ?_, ?_⟩
  · intro m n hmn
    exact Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hmn))
  · intro n
    exact (Finset.sup_lt_iff (by simpa using hpos)).mpr fun k _ => hlt k
  · intro δ hδ
    have h : δ ∈ Set.range e := by
      rw [← he]
      exact hδ
    obtain ⟨k, rfl⟩ := h
    exact ⟨k, Finset.le_sup (f := e) (Finset.self_mem_range_succ k)⟩

open Classical in
/-- The regressive function attached to a sequence. -/
private noncomputable def fn (a : ℕ → Ordinal.{0}) (β : Ordinal.{0}) : Ordinal.{0} :=
  if h : ∃ n, β ≤ a n then (if Nat.find h = 0 then 0 else a (Nat.find h - 1)) else 0

open Classical in
private theorem fn_eq (a : ℕ → Ordinal.{0}) (β : Ordinal.{0}) (h : ∃ n, β ≤ a n) :
    fn a β = if Nat.find h = 0 then 0 else a (Nat.find h - 1) := by
  unfold fn
  rw [dif_pos h]

private theorem add_nat_lt_of_isSuccLimit {α δ : Ordinal.{0}} (hα : Order.IsSuccLimit α)
    (hδ : δ < α) : ∀ n : ℕ, δ + (n : Ordinal.{0}) < α := by
  intro n
  induction n with
  | zero => simpa using hδ
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]
    exact hα.succ_lt ih

private theorem add_omega0_le_of_isSuccLimit {α δ : Ordinal.{0}} (hα : Order.IsSuccLimit α)
    (hδ : δ < α) : δ + Ordinal.omega0 ≤ α := by
  have hbdd : BddAbove (Set.range (Nat.cast : ℕ → Ordinal.{0})) :=
    ⟨Ordinal.omega0, by rintro _ ⟨n, rfl⟩; exact le_of_lt (Ordinal.natCast_lt_omega0 n)⟩
  have hsup : δ + Ordinal.omega0 = ⨆ n : ℕ, (δ + (n : Ordinal.{0})) := by
    rw [← Ordinal.iSup_natCast, (Ordinal.isNormal_add_right δ).map_iSup hbdd]
  rw [hsup]
  exact ciSup_le fun n => le_of_lt (add_nat_lt_of_isSuccLimit hα hδ n)

private theorem le_of_isSuccLimit_lt_add_omega0 {β γ : Ordinal.{0}} (hγ : Order.IsSuccLimit γ)
    (hlt : γ < β + Ordinal.omega0) : γ ≤ β := by
  by_contra h
  have hβγ : β < γ := not_le.mp h
  have hcancel : β + (γ - β) = γ := Ordinal.add_sub_cancel_of_le (le_of_lt hβγ)
  have hsub_ne : γ - β ≠ 0 := by
    intro hz
    rw [hz, add_zero] at hcancel
    exact absurd hcancel (ne_of_lt hβγ)
  have hsub_lt : γ - β < Ordinal.omega0 :=
    (Ordinal.isNormal_add_right β).strictMono.lt_iff_lt.mp (by rwa [hcancel])
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hsub_lt
  cases n with
  | zero =>
    rw [Nat.cast_zero] at hn
    exact hsub_ne hn
  | succ k =>
    have hγ_eq : γ = Order.succ (β + (k : Ordinal.{0})) := by
      calc
        γ = β + (γ - β) := hcancel.symm
        _ = β + ((k + 1 : ℕ) : Ordinal.{0}) := by rw [hn]
        _ = β + (k : Ordinal.{0}) + 1 := by rw [Nat.cast_succ, add_assoc]
        _ = Order.succ (β + (k : Ordinal.{0})) := (Order.succ_eq_add_one _).symm
    have hlt_succ : β + (k : Ordinal.{0}) < γ := by
      rw [hγ_eq]
      exact Order.lt_succ _
    have hsucc_lt : Order.succ (β + (k : Ordinal.{0})) < γ := hγ.succ_lt hlt_succ
    rw [← hγ_eq] at hsucc_lt
    exact lt_irrefl _ hsucc_lt

private theorem isSuccLimit_add_omega0 (δ : Ordinal.{0}) :
    Order.IsSuccLimit (δ + Ordinal.omega0) := by
  have hδlt : δ < δ + Ordinal.omega0 := by
    have h := (Ordinal.isNormal_add_right δ).strictMono Ordinal.omega0_pos
    simp only [add_zero] at h
    exact h
  refine ⟨?_, ?_⟩
  · rw [isMin_iff_eq_bot]
    intro hbot
    exact absurd hbot (ne_of_gt (lt_of_le_of_lt zero_le hδlt))
  · intro x hx
    have hlt : x < δ + Ordinal.omega0 := hx.lt
    have hsucc : Order.succ x < δ + Ordinal.omega0 := by
      by_cases hδx : δ ≤ x
      · have hcancel : δ + (x - δ) = x := Ordinal.add_sub_cancel_of_le hδx
        have hsub_lt : x - δ < Ordinal.omega0 :=
          (Ordinal.isNormal_add_right δ).strictMono.lt_iff_lt.mp (by rwa [hcancel])
        have hsucc_sub : Order.succ (x - δ) < Ordinal.omega0 :=
          Ordinal.isSuccLimit_omega0.succ_lt hsub_lt
        have hsucc_eq : Order.succ x = δ + Order.succ (x - δ) := by
          rw [Order.succ_eq_add_one, Order.succ_eq_add_one, ← add_assoc, hcancel]
        rw [hsucc_eq]
        exact (Ordinal.isNormal_add_right δ).strictMono hsucc_sub
      · exact lt_of_le_of_lt (Order.succ_le_of_lt (not_le.mp hδx)) hδlt
    exact hx.2 (Order.lt_succ x) hsucc

end MO376403C2

open Ordinal Cardinal Classical in
theorem OMA.solution : type_of% @OMA.S_mo_376403_c2.main := by
  refine ⟨?_, ?_⟩
  · intro α hα hc
    obtain ⟨a, hmono, hlt, hcof⟩ := MO376403C2.exists_seq α hα hc
    have hpos : (0 : Ordinal.{0}) < α := pos_iff_ne_zero.mpr hα.ne_bot
    refine ⟨MO376403C2.fn a, ?_, ?_, ?_, ?_⟩
    · intro β hβ
      rw [MO376403C2.fn_eq a β (hcof β hβ)]
      split_ifs
      · exact hpos
      · exact hlt _
    · intro β hβ0 hβ
      rw [MO376403C2.fn_eq a β (hcof β hβ)]
      split_ifs with h0
      · exact hβ0
      · exact not_le.mp (Nat.find_min (hcof β hβ) (by omega))
    · intro β γ hβγ hγ
      have hβ : β < α := lt_of_le_of_lt hβγ hγ
      have hle : Nat.find (hcof β hβ) ≤ Nat.find (hcof γ hγ) :=
        Nat.find_min' (hcof β hβ) (le_trans hβγ (Nat.find_spec (hcof γ hγ)))
      rw [MO376403C2.fn_eq a β (hcof β hβ), MO376403C2.fn_eq a γ (hcof γ hγ)]
      split_ifs with h1 h2 h2
      · exact le_refl _
      · exact zero_le
      · omega
      · exact hmono (Nat.sub_le_sub_right hle 1)
    · intro δ hδ
      obtain ⟨k, hk⟩ := hcof δ hδ
      have hs : Order.succ (a k) < α := hα.succ_lt (hlt k)
      refine ⟨Order.succ (a k), hs, ?_⟩
      have hspec := Nat.find_spec (hcof _ hs)
      have hkN : k < Nat.find (hcof _ hs) := by
        by_contra hcon
        have h1 : a (Nat.find (hcof _ hs)) ≤ a k := hmono (not_lt.mp hcon)
        exact absurd (lt_of_lt_of_le (Order.lt_succ (a k)) (le_trans hspec h1)) (lt_irrefl _)
      rw [MO376403C2.fn_eq a _ (hcof _ hs), if_neg (by omega)]
      exact le_trans hk (hmono (by omega))
  · intro α hα hc
    refine ⟨?_, ?_⟩
    · constructor
      · rintro ⟨f, _, hreg, _, hf_cof⟩ δ hδ
        obtain ⟨γ, hγα, hγlim, hδf⟩ := hf_cof δ hδ
        exact ⟨γ, hγα, hγlim, le_trans hδf (le_of_lt (hreg γ hγα hγlim))⟩
      · intro hlim_cof
        obtain ⟨a, hmono, hlt, hcof⟩ := MO376403C2.exists_seq α hα hc
        have hpos : (0 : Ordinal.{0}) < α := pos_iff_ne_zero.mpr hα.ne_bot
        refine ⟨MO376403C2.fn a, ?_, ?_, ?_, ?_⟩
        · intro β hβ _
          rw [MO376403C2.fn_eq a β (hcof β hβ)]
          split_ifs
          · exact hpos
          · exact hlt _
        · intro β hβ hβlim
          have hβ0 : (0 : Ordinal.{0}) < β := pos_iff_ne_zero.mpr hβlim.ne_bot
          rw [MO376403C2.fn_eq a β (hcof β hβ)]
          split_ifs with h0
          · exact hβ0
          · exact not_le.mp (Nat.find_min (hcof β hβ) (by omega))
        · intro β γ _ _ hβγ hγ
          have hβ : β < α := lt_of_le_of_lt hβγ hγ
          have hle : Nat.find (hcof β hβ) ≤ Nat.find (hcof γ hγ) :=
            Nat.find_min' (hcof β hβ) (le_trans hβγ (Nat.find_spec (hcof γ hγ)))
          rw [MO376403C2.fn_eq a β (hcof β hβ), MO376403C2.fn_eq a γ (hcof γ hγ)]
          split_ifs with h1 h2 h2
          · exact le_refl _
          · exact zero_le
          · omega
          · exact hmono (Nat.sub_le_sub_right hle 1)
        · intro δ hδ
          obtain ⟨k, hk⟩ := hcof δ hδ
          have hs : Order.succ (a k) < α := hα.succ_lt (hlt k)
          obtain ⟨γ, hγα, hγlim, hsγ⟩ := hlim_cof (Order.succ (a k)) hs
          refine ⟨γ, hγα, hγlim, ?_⟩
          have hspec := Nat.find_spec (hcof γ hγα)
          have hkN : k < Nat.find (hcof γ hγα) := by
            by_contra hcon
            have h1 : a (Nat.find (hcof γ hγα)) ≤ a k := hmono (not_lt.mp hcon)
            have h2 : Order.succ (a k) ≤ a k := le_trans hsγ (le_trans hspec h1)
            exact absurd (lt_of_lt_of_le (Order.lt_succ (a k)) h2) (lt_irrefl _)
          rw [MO376403C2.fn_eq a γ (hcof γ hγα), if_neg (by omega)]
          exact le_trans hk (hmono (by omega))
    · constructor
      · rintro hlim_cof ⟨β, rfl⟩
        have hβ1 : Order.succ β < β + Ordinal.omega0 := by
          rw [Order.succ_eq_add_one]
          exact (Ordinal.isNormal_add_right β).strictMono Ordinal.one_lt_omega0
        obtain ⟨γ, hγα, hγlim, hle⟩ := hlim_cof (Order.succ β) hβ1
        have hγβ : γ ≤ β := MO376403C2.le_of_isSuccLimit_lt_add_omega0 hγlim hγα
        exact absurd (lt_of_lt_of_le (Order.lt_succ β) (le_trans hle hγβ)) (lt_irrefl _)
      · intro hne δ hδ
        have hle : δ + Ordinal.omega0 ≤ α := MO376403C2.add_omega0_le_of_isSuccLimit hα hδ
        have hlt : δ + Ordinal.omega0 < α := lt_of_le_of_ne hle fun heq => hne ⟨δ, heq.symm⟩
        refine ⟨δ + Ordinal.omega0, hlt, MO376403C2.isSuccLimit_add_omega0 δ, ?_⟩
        exact le_self_add

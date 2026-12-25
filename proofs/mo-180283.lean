import OMAStatements.S_mo_180283
import Mathlib
namespace OMA_H_S
open OMA.S_mo_180283 Ordinal
universe u

theorem cm_mono {Q : Type u} [Preorder Q] {p q : Q} {d a : Ordinal.{0}} (h : q ≤ p) (c : CofMap p d a) :
    CofMap q d a := by
  obtain ⟨R, h1, h2, h3, h4⟩ := c
  exact ⟨R, h1, fun x hx => h2 x (hx.trans h), fun ξ hξ x hx => h3 ξ hξ x (hx.trans h),
    fun b hb x hx => h4 b hb x (hx.trans h)⟩

theorem cm_id {Q : Type u} [Preorder Q] (p : Q) (a : Ordinal.{0}) : CofMap p a a := by
  refine ⟨fun _ x y => x = y ∧ x < a, fun _ _ _ _ _ h => h, ?_, ?_, ?_⟩
  · rintro q _ x x' y y' hx _ ⟨rfl, _⟩ ⟨rfl, h⟩
    exact ⟨hx, h⟩
  · intro x hx q _
    exact ⟨q, le_rfl, x, rfl, hx⟩
  · intro b hb q _
    exact ⟨q, le_rfl, b, hb, b, le_rfl, rfl, hb⟩

theorem cm_comp {Q : Type u} [Preorder Q] {p : Q} {e d a : Ordinal.{0}}
    (c1 : CofMap p e d) (c2 : CofMap p d a) : CofMap p e a := by
  obtain ⟨R, a1, a2, a3, a4⟩ := c1
  obtain ⟨S, b1, b2, b3, b4⟩ := c2
  refine ⟨fun q x y => ∃ z < d, R q x z ∧ S q z y, ?_, ?_, ?_, ?_⟩
  · rintro q r x y h ⟨z, hz, u, v⟩
    exact ⟨z, hz, a1 _ _ _ _ h u, b1 _ _ _ _ h v⟩
  · rintro q hq x x' y y' hx hx' ⟨z, _, u, v⟩ ⟨z', hz', u', v'⟩
    have := a2 q hq x x' z z' hx hx' u u'
    exact b2 q hq z z' y y' this.1 this.2 v v'
  · intro x hx q hq
    obtain ⟨r, hr, z, u⟩ := a3 x hx q hq
    have hz : z < d := (a2 r (hr.trans hq) x x z z le_rfl hx u u).2
    obtain ⟨r', hr', y, v⟩ := b3 z hz r (hr.trans hq)
    exact ⟨r', hr'.trans hr, y, z, hz, a1 _ _ _ _ hr' u, v⟩
  · intro β hβ q hq
    obtain ⟨r, hr, z, hz, y, hy, v⟩ := b4 β hβ q hq
    obtain ⟨r1, hr1, x, hx, z', hz', u⟩ := a4 z hz r (hr.trans hq)
    have hr1p := hr1.trans (hr.trans hq)
    have hz'd : z' < d := (a2 r1 hr1p x x z' z' le_rfl hx u u).2
    obtain ⟨r2, hr2, y', v'⟩ := b3 z' hz'd r1 hr1p
    have := b2 r2 (hr2.trans hr1p) z z' y y' hz' hz'd (b1 _ _ _ _ (hr2.trans hr1) v) v'
    exact ⟨r2, hr2.trans (hr1.trans hr), x, hx, y', hy.trans this.1, z', hz'd, a1 _ _ _ _ hr2 u, v'⟩

theorem cm_omega {Q : Type u} [Preorder Q] {p : Q} {d a : Ordinal.{0}} (ha : Order.IsSuccLimit a)
    (c : CofMap p d a) : ω ≤ d := by
  obtain ⟨R, h1, h2, h3, h4⟩ := c
  by_contra h
  obtain ⟨n, rfl⟩ := lt_omega0.1 (not_le.1 h)
  cases n with
  | zero =>
    have h0 : (0 : Ordinal) < a := bot_lt_iff_ne_bot.2 (fun e => ha.not_isMin (e ▸ isMin_bot))
    obtain ⟨r, _, ξ, hξ, _⟩ := h4 0 h0 p le_rfl
    rw [Nat.cast_zero] at hξ
    exact not_lt_zero hξ
  | succ m =>
    have hm : (m : Ordinal) < ((m+1 : ℕ) : Ordinal) := by exact_mod_cast Nat.lt_succ_self m
    obtain ⟨r, hr, η, u⟩ := h3 _ hm p le_rfl
    have hη := (h2 r hr _ _ _ _ le_rfl hm u u).2
    obtain ⟨r', hr', ξ, hξ, η', hη', v⟩ := h4 _ (ha.succ_lt hη) r hr
    have hξm : ξ ≤ (m : Ordinal) := by
      rw [Nat.cast_succ, ← Order.succ_eq_add_one, Order.lt_succ_iff] at hξ
      exact hξ
    have := (h2 r' (hr'.trans hr) _ _ _ _ hξm hm v (h1 _ _ _ _ hr' u)).1
    exact absurd (hη'.trans this) (not_le.2 (Order.lt_succ η))

theorem cm_up {α : Ordinal.{0}} {P : Ordinal.{0} → Type u} [∀ i, Preorder (P i)]
    {ρ : ∀ i j, P j → P i} (I : Iter α P ρ) {i j : Ordinal.{0}} (hij : i ≤ j) (hj : j ≤ α)
    {q : P i} {s : P j} (h : ρ i j s ≤ q) {d a : Ordinal.{0}} (c : CofMap q d a) : CofMap s d a := by
  obtain ⟨R, h1, h2, h3, h4⟩ := c
  have m : ∀ x y : P j, x ≤ y → ρ i j x ≤ ρ i j y := I.mono i j hij hj
  refine ⟨fun x ξ η => R (ρ i j x) ξ η, fun x y ξ η hxy u => h1 _ _ _ _ (m _ _ hxy) u,
    fun x hx => h2 _ ((m _ _ hx).trans h), ?_, ?_⟩
  · intro ξ hξ x hx
    obtain ⟨r, hr, η, u⟩ := h3 ξ hξ _ ((m _ _ hx).trans h)
    obtain ⟨y, hy, hy'⟩ := I.lift i j hij hj x r hr
    exact ⟨y, hy, η, h1 _ _ _ _ hy' u⟩
  · intro β hβ x hx
    obtain ⟨r, hr, ξ, hξ, η, hη, u⟩ := h4 β hβ _ ((m _ _ hx).trans h)
    obtain ⟨y, hy, hy'⟩ := I.lift i j hij hj x r hr
    exact ⟨y, hy, ξ, hξ, η, hη, h1 _ _ _ _ hy' u⟩

end OMA_H_S

open OMA.S_mo_180283 OMA_H_S Ordinal in
theorem OMA.solution : type_of% @OMA.S_mo_180283.main := by
  classical
  intro α hα P _ ρ I
  let D : ∀ γ, Set (P γ) := fun γ => {p | Good α P ρ γ p ∧
    ∀ β < γ, ∀ p' : P β, Good α P ρ β p' → ∀ r ≤ p, ¬ ρ β γ r ≤ p'}
  have hopen : ∀ γ, ∀ p ∈ D γ, ∀ q ≤ p, q ∈ D γ := by
    intro γ p hp q hq
    exact ⟨fun x hx => hp.1 x (hx.trans hq), fun β hβ p' g r hr => hp.2 β hβ p' g r (hr.trans hq)⟩
  have good : ∀ i < α, ∀ p : P i, ∃ k, i ≤ k ∧ k < α ∧ ∃ q : P k, ρ i k q ≤ p ∧ Good α P ρ k q := by
    intro i hi p
    let S : Set Ordinal.{0} := {d | ∃ k, i ≤ k ∧ k < α ∧ ∃ q : P k, ρ i k q ≤ p ∧ CofMap q d α}
    have ne : S.Nonempty := ⟨α, i, le_rfl, hi, p, (I.id i hi.le p).le, cm_id _ _⟩
    obtain ⟨k, hik, hk, q, hq, c⟩ := csInf_mem ne
    refine ⟨k, hik, hk, q, hq, ?_⟩
    intro q' hq' δ hδ
    have c' := cm_mono hq' c
    have e1 : δ ≤ sInf S := not_lt.1 (fun h => hδ.2 _ h q' le_rfl c')
    have e2 : sInf S ≤ δ :=
      csInf_le' ⟨k, hik, hk, q', (I.mono i k hik hk.le _ _ hq').trans hq, hδ.1⟩
    have e : δ = sInf S := le_antisymm e1 e2
    by_cases hω : δ = ω
    · exact Or.inl hω
    refine Or.inr fun k' hkk' hk' r hr => ⟨lt_of_le_of_ne (cm_omega hα hδ.1) (Ne.symm hω), ?_⟩
    intro δ' hδ' s hs cs
    have hr' : ρ k k' r ≤ q := hr.trans hq'
    have cα : CofMap s δ α := by
      rw [e]
      exact cm_up I hkk'.le hk'.le ((I.mono k k' hkk'.le hk'.le _ _ hs).trans hr') c
    have hρ : ρ i k' s ≤ p := by
      rw [← I.comp i k k' hik hkk'.le hk'.le]
      exact (I.mono i k hik hk.le _ _ ((I.mono k k' hkk'.le hk'.le _ _ hs).trans hr')).trans hq
    have : sInf S ≤ δ' := csInf_le' ⟨k', hik.trans hkk'.le, hk', s, hρ, cm_comp cs cα⟩
    exact absurd (e ▸ hδ') (not_lt.2 this)
  have dense : ∀ i < α, ∀ p : P i, ∃ k γ, i ≤ k ∧ γ ≤ k ∧ k < α ∧
      ∃ q : P k, ρ i k q ≤ p ∧ ρ γ k q ∈ D γ := by
    intro i hi p
    let T : Set Ordinal.{0} := {γ | ∃ k, i ≤ k ∧ γ ≤ k ∧ k < α ∧
      ∃ q : P k, ρ i k q ≤ p ∧ Good α P ρ γ (ρ γ k q)}
    have ne : T.Nonempty := by
      obtain ⟨k, hik, hk, q, hq, g⟩ := good i hi p
      exact ⟨k, k, hik, le_rfl, hk, q, hq, by rw [I.id k hk.le]; exact g⟩
    obtain ⟨k, hik, hγk, hk, q, hq, g⟩ := csInf_mem ne
    refine ⟨k, sInf T, hik, hγk, hk, q, hq, g, ?_⟩
    intro β hβ p' g' r hr hr'
    obtain ⟨q', hq', hq''⟩ := I.lift _ k hγk hk.le q r hr
    have : sInf T ≤ β := by
      refine csInf_le' ⟨k, hik, hβ.le.trans hγk, hk, q', (I.mono i k hik hk.le _ _ hq').trans hq, ?_⟩
      intro x hx
      refine g' x (hx.trans ?_)
      rw [← I.comp β (sInf T) k hβ.le hγk hk.le]
      exact (I.mono β _ hβ.le (hγk.trans hk.le) _ _ hq'').trans hr'
    exact absurd hβ (not_lt.2 this)
  refine ⟨D, fun γ _ => hopen γ, ?_, dense, ?_, ?_⟩
  · intro γ γ' h _ p hp q hq r hr
    exact hq.2 γ h p hp.1 r hr
  · rintro p ⟨i, hi, hb⟩
    obtain ⟨k, γ, hik, hγk, hk, q, hq, hD⟩ := dense i hi (ρ i α p)
    obtain ⟨s, hs, hs'⟩ := hb k hik hk q hq
    refine ⟨γ, hγk.trans_lt hk, s, hs, ?_⟩
    rw [← I.comp γ k α hγk hk.le le_rfl]
    exact hopen γ _ hD _ (I.mono γ k hγk hk.le _ _ hs')
  · intro γ hγ p hp q hq δ hδ
    by_cases hω : δ = ω
    · exact Or.inl hω
    have h1 : γ ≤ γ + 1 := le_self_add
    have h2 : γ + 1 ≤ α := (hα.succ_lt hγ).le
    refine Or.inr fun k hk hkα r hr => ?_
    have key : ∀ x : P k, x ≤ r → ∃ y ≤ x, RegUnc y δ := by
      intro x hx
      have hx' : ρ γ k x ≤ q := (I.mono γ k hk.le hkα.le _ _ hx).trans hr
      obtain ⟨p', hp', hp''⟩ := I.lift γ (γ+1) h1 h2 p (ρ γ k x) (hx'.trans hq)
      obtain ⟨s, hs, hsD⟩ := hp p' hp'
      have ht : ρ γ (γ+1) s ≤ ρ γ k x := (I.mono γ _ h1 h2 _ _ hs).trans hp''
      obtain ⟨y, hy, hy'⟩ := I.lift γ k hk.le hkα.le x _ ht
      have htq := ht.trans hx'
      have ce : CofEq (ρ γ (γ+1) s) α δ :=
        ⟨cm_mono htq hδ.1, fun d hd z hz => hδ.2 d hd z (hz.trans htq)⟩
      rcases hsD.1 _ le_rfl δ ce with h | h
      · exact absurd h hω
      · exact ⟨y, hy, h k hk hkα y hy'⟩
    obtain ⟨y, _, hy⟩ := key r le_rfl
    refine ⟨hy.1, fun d hd s hs cs => ?_⟩
    obtain ⟨z, hz, hz'⟩ := key s hs
    exact hz'.2 d hd z le_rfl (cm_mono hz cs)

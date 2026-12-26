import OMAStatements.S_mo_221438
import Mathlib

open OMA.S_mo_221438

namespace OMA_H_S

variable {V Q : Type} [AddCommGroup V] [Module K V]

theorem fin_sub (P : Submodule K V) [FiniteDimensional K P] : (P : Set V).Finite := by
  have : Finite P := Module.finite_of_finite K
  exact Set.toFinite (P : Set V)

theorem outside [Infinite V] (P : Submodule K V) [FiniteDimensional K P] : ∃ x, x ∉ P := by
  obtain ⟨x, hx⟩ := (fin_sub P).exists_notMem
  exact ⟨x, hx⟩

theorem det {M : Machine Q V} {W1 W2 : Submodule K V} {q t b1 b2}
    (h1 : Run M W1 q t b1) (h2 : Run M W2 q t b2) : b1 = b2 := by
  induction h1 with
  | halt h =>
    cases h2 with
    | halt h' => rw [h] at h'; exact Sum.inl.inj h'
    | move h' _ _ => rw [h] at h'; cases h'
  | move h _ _ ih =>
    cases h2 with
    | halt h' => rw [h] at h'; cases h'
    | move h' _ r =>
      rw [h] at h'
      cases Sum.inr.inj h'
      exact ih r

theorem sim {M : Machine Q V} {W S U : Submodule K V} (φ : V →ₗ[K] V)
    (hP : ∀ q, M.parameter q ∈ W → M.parameter q ∈ U) (hUS : U ≤ S)
    (hfix : ∀ u ∈ U, φ u = u) (hinj : ∀ s ∈ S, φ s = 0 → s = 0)
    {q t b} (h : Run M W q t b) (ht : ∀ i, t i ∈ S) : Run M ⊤ q (fun i => φ (t i)) b := by
  induction h with
  | halt h => exact .halt h
  | @move q t b a h hp _ ih =>
    have hc := hP q hp
    refine .move h Submodule.mem_top ?_
    have hj : jump a (M.parameter q) (fun i => φ (t i)) = jump a (M.parameter q) t := by
      have : (φ (t a.left) = φ (t a.right) + M.parameter q) ↔
          (t a.left = t a.right + M.parameter q) := by
        constructor
        · intro e
          have := hinj (t a.left - (t a.right + M.parameter q))
            (S.sub_mem (ht _) (S.add_mem (ht _) (hUS hc)))
            (by rw [map_sub, map_add, hfix _ hc, e, sub_self])
          exact sub_eq_zero.1 this
        · intro e
          rw [e, map_add, hfix _ hc]
      unfold jump
      classical exact if_congr this rfl rfl
    have hu : update a (M.parameter q) (fun i => φ (t i)) =
        fun i => φ (update a (M.parameter q) t i) := by
      funext i
      unfold update
      cases a.store with
      | none => rfl
      | some s =>
        obtain ⟨k, l, r⟩ := s
        dsimp only
        split_ifs
        · rw [map_add, map_add, hfix _ hc]
        · rfl
    rw [hj, hu]
    refine ih (fun i => ?_)
    unfold update
    cases a.store with
    | none => exact ht _
    | some s =>
      obtain ⟨k, l, r⟩ := s
      dsimp only
      split_ifs
      · exact S.add_mem (S.add_mem (ht _) (ht _)) (hUS hc)
      · exact ht _

theorem down [Infinite V] (d : ℕ) (f : V → Bool) (h : Level d f) : Exceptional d f := by
  obtain ⟨Q, _, M, hM⟩ := h
  set P := Submodule.span K (Set.range M.parameter) with hPdef
  have : FiniteDimensional K P := FiniteDimensional.span_of_finite K (Set.finite_range _)
  obtain ⟨x0, hx0⟩ := outside P
  obtain ⟨W, hW, hd, hxW, hr⟩ := hM x0
  set U := W ⊓ P with hU
  have hUW : U ≤ W := inf_le_left
  have : FiniteDimensional K U := Submodule.finiteDimensional_of_le hUW
  have hx0U : x0 ∉ U := fun h => hx0 h.2
  have hlt : U < W := lt_of_le_of_ne hUW (fun e => hx0U (e ▸ hxW))
  refine ⟨U, f x0, inferInstance, lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hlt) hd, ?_⟩
  intro x hx
  obtain ⟨g, hg, hgU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx0U inferInstance
  have two : ∀ a : K, a ≠ 0 → a = 1 := by decide
  have hg1 : g x0 = 1 := two _ hg
  have hg0 : ∀ u ∈ U, g u = 0 := fun u hu => by
    have : g u ∈ U.map g := Submodule.mem_map_of_mem hu
    rwa [hgU, Submodule.mem_bot] at this
  let φ : V →ₗ[K] V := LinearMap.id + g.smulRight (x - x0)
  have hφ : ∀ v, φ v = v + g v • (x - x0) := fun v => rfl
  have hfix : ∀ u ∈ U, φ u = u := fun u hu => by rw [hφ, hg0 u hu, zero_smul, add_zero]
  have hφx : φ x0 = x := by rw [hφ, hg1, one_smul]; abel
  have hinj : ∀ s ∈ U ⊔ Submodule.span K {x0}, φ s = 0 → s = 0 := by
    intro s hs h0
    obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.1 hs
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [map_add, map_smul, hfix u hu, hφx] at h0
    by_cases ha : a = 0
    · subst ha
      rw [zero_smul, add_zero] at h0
      rw [h0, zero_smul, add_zero]
    · rw [two a ha, one_smul] at h0
      have : x = -u := eq_neg_of_add_eq_zero_right h0
      exact absurd (this ▸ U.neg_mem hu) hx
  have hs := sim (M := M) (W := W) (S := U ⊔ Submodule.span K {x0}) (U := U) φ
    (fun q hq => ⟨hq, Submodule.subset_span ⟨q, rfl⟩⟩) le_sup_left hfix hinj hr (fun i => by
      unfold initial
      split_ifs
      · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · exact Submodule.zero_mem _)
  have e : (fun i => φ (initial x0 i)) = initial x := by
    funext i
    unfold initial
    split_ifs
    · exact hφx
    · exact map_zero _
  rw [e] at hs
  obtain ⟨W', _, _, _, hr'⟩ := hM x
  exact det hr' hs

theorem up (d : ℕ) (f : V → Bool) (U : Submodule K V) [FiniteDimensional K U] (b : Bool)
    (hf : ∀ x, x ∉ U → f x = b)
    (hd : ∀ x, Module.finrank K (U ⊔ Submodule.span K {x} : Submodule K V) ≤ d) : Level d f := by
  classical
  have := (fin_sub U).fintype
  let e := Fintype.equivFin (U : Set V)
  set n := Fintype.card (U : Set V) with hn
  let u : Fin n → V := fun k => (e.symm k).1
  let M : Machine (Fin (n+1) ⊕ Bool) V :=
    { start := .inl 0
      parameter := fun q => match q with
        | .inl k => if h : k.val < n then u ⟨k.val, h⟩ else 0
        | .inr _ => 0
      code := fun q => match q with
        | .inl k => if h : k.val < n then
            .inr ⟨0, 1, none, 0, .inr (f (u ⟨k.val, h⟩)), .inl ⟨k.val+1, by omega⟩⟩
          else .inl b
        | .inr c => .inl c }
  refine ⟨_, inferInstance, M, fun x => ?_⟩
  refine ⟨U ⊔ Submodule.span K {x}, inferInstance, hd x,
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _), ?_⟩
  have key : ∀ m (k : ℕ) (hk : k < n+1), n - k = m →
      (∀ j : Fin n, j.val < k → u j ≠ x) →
      Run M (U ⊔ Submodule.span K {x}) (.inl ⟨k, hk⟩) (initial x) (f x) := by
    intro m
    induction m with
    | zero =>
      intro k hk hm hne
      have hkn : ¬ k < n := by omega
      have hxU : x ∉ U := by
        intro hx
        have h1 : u (e ⟨x, hx⟩) = x := by simp [u]
        exact hne _ (by have := (e ⟨x, hx⟩).isLt; omega) h1
      rw [hf x hxU]
      exact .halt (by simp [M, hkn])
    | succ m ih =>
      intro k hk hm hne
      have hkn : k < n := by omega
      have hc : M.code (.inl ⟨k, hk⟩) = .inr ⟨0, 1, none, 0, .inr (f (u ⟨k, hkn⟩)),
          .inl ⟨k+1, by omega⟩⟩ := by simp [M, hkn]
      have hp : M.parameter (.inl ⟨k, hk⟩) = u ⟨k, hkn⟩ := by simp [M, hkn]
      refine .move hc (by rw [hp]; exact Submodule.mem_sup_left (e.symm ⟨k, hkn⟩).2) ?_
      rw [hp]
      have hup : update (V := V) (Q := Fin (n+1) ⊕ Bool) ⟨0, 1, none, 0, .inr (f (u ⟨k, hkn⟩)),
          .inl ⟨k+1, by omega⟩⟩ (u ⟨k, hkn⟩) (initial x) = initial x := by
        funext i; simp [update]
      rw [hup]
      by_cases hx : x = u ⟨k, hkn⟩
      · have : jump (V := V) (Q := Fin (n+1) ⊕ Bool) ⟨0, 1, none, 0, .inr (f (u ⟨k, hkn⟩)),
            .inl ⟨k+1, by omega⟩⟩ (u ⟨k, hkn⟩) (initial x) = .inr (f x) := by
          simp [jump, initial, ← hx]
        rw [this]
        exact .halt rfl
      · have : jump (V := V) (Q := Fin (n+1) ⊕ Bool) ⟨0, 1, none, 0, .inr (f (u ⟨k, hkn⟩)),
            .inl ⟨k+1, by omega⟩⟩ (u ⟨k, hkn⟩) (initial x) = .inl ⟨k+1, by omega⟩ := by
          simp [jump, initial, hx]
        rw [this]
        refine ih (k+1) (by omega) (by omega) (fun j hj => ?_)
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
        · exact hne j h
        · have : j = ⟨k, hkn⟩ := Fin.ext h
          rw [this]; exact fun h => hx h.symm
  exact key _ 0 (by omega) rfl (fun j hj => absurd hj (Nat.not_lt_zero _))

theorem sup_le' (U : Submodule K V) [FiniteDimensional K U] (x : V) :
    Module.finrank K (U ⊔ Submodule.span K {x} : Submodule K V) ≤ Module.finrank K U + 1 := by
  refine le_trans (Submodule.finrank_add_le_finrank_add_finrank _ _) (Nat.add_le_add_left ?_ _)
  exact le_trans (finrank_span_le_card ({x} : Set V)) (by simp)

theorem up' (d : ℕ) (f : V → Bool) (h : Exceptional d f) : Level d f := by
  obtain ⟨U, b, hU, hd, hf⟩ := h
  exact up d f U b hf (fun x => le_trans (sup_le' U x) hd)

theorem dims [Infinite V] (d : ℕ) : ∃ U : Submodule K V, FiniteDimensional K U ∧
    Module.finrank K U = d := by
  induction d with
  | zero => exact ⟨⊥, inferInstance, finrank_bot _ _⟩
  | succ d ih =>
    obtain ⟨U, hU, hd⟩ := ih
    obtain ⟨y, hy⟩ := outside U
    refine ⟨U ⊔ Submodule.span K {y}, inferInstance, le_antisymm (hd ▸ sup_le' U y) ?_⟩
    have : U < U ⊔ Submodule.span K {y} := lt_of_le_of_ne le_sup_left (fun e =>
      hy (by rw [e]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
    have := Submodule.finrank_lt_finrank_of_lt this
    omega

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_221438.main := by
  classical
  refine ⟨fun V _ _ _ => ⟨fun d f => ⟨down d f, up' d f⟩, fun d => ?_⟩, fun f => ?_⟩
  · obtain ⟨U, hU, hd⟩ := dims (V := V) d
    refine ⟨fun x => decide (x ∈ U), up' _ _ ⟨U, false, hU, by omega, fun x hx => by simp [hx]⟩,
      fun h => ?_⟩
    obtain ⟨U', b, hU', hd', hf⟩ := down _ _ h
    obtain ⟨y, hy⟩ := outside (U ⊔ U')
    have hb : b = false := by
      rw [← hf y (fun h => hy (Submodule.mem_sup_right h))]
      exact decide_eq_false (fun h => hy (Submodule.mem_sup_left h))
    have : ¬ U ≤ U' := fun h => by
      have := Submodule.finrank_mono h
      omega
    obtain ⟨x, hxU, hxU'⟩ := SetLike.not_le_iff_exists.1 this
    have := hf x hxU'
    rw [hb] at this
    exact of_decide_eq_false this hxU
  · refine up 1 f ⊤ false (fun x hx => absurd Submodule.mem_top hx) (fun x => ?_)
    exact le_trans (Submodule.finrank_le _) (le_of_eq (Module.finrank_self K))

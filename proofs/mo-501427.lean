import OMAStatements.S_mo_501427
import Mathlib.Tactic

namespace OMA.S_mo_501427.Proof

/-! ### Part 1: Ribbon-graph plumbing -/

private lemma part1 :
    (∀ x y : Fin 4, ∃ k : ℕ, k < 4 ∧ iterPerm boundaryPerm k x = y) ∧
    (∀ x : Fin 4, iterPerm boundaryPerm 4 x = x) ∧
    (∀ k : ℕ, 0 < k → k < 4 → ∀ x : Fin 4, iterPerm boundaryPerm k x ≠ x) ∧
    (∀ g : ℕ, g ≥ 1 → closedSurfaceEuler g - (1 - 2) + 1 = closedSurfaceEuler (g - 1)) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro k hk1 hk4 x
    interval_cases k <;> fin_cases x <;> decide
  · intro g hg
    simp only [closedSurfaceEuler]
    omega

/-! ### Part 2: Handleslide elimination on intersection matrices -/

private lemma part2 (g : ℕ) (hg : g ≥ 1) (M : Fin g → Fin g → ℤ)
    (h00 : M ⟨0, hg⟩ ⟨0, hg⟩ = 1 ∨ M ⟨0, hg⟩ ⟨0, hg⟩ = -1) :
    ∃ (cs ds : Fin g → ℤ),
      let M' := applyColSlides (applyRowSlides M cs) ds
      M' ⟨0, hg⟩ ⟨0, hg⟩ = M ⟨0, hg⟩ ⟨0, hg⟩ ∧
      (∀ j : Fin g, j.val ≠ 0 → M' ⟨0, hg⟩ j = 0) ∧
      (∀ i : Fin g, i.val ≠ 0 → M' i ⟨0, hg⟩ = 0) := by
  let ε := M ⟨0, hg⟩ ⟨0, hg⟩
  refine ⟨fun i => -ε * M i ⟨0, hg⟩, fun j => -ε * M ⟨0, hg⟩ j, ?_, ?_, ?_⟩
  · simp [applyColSlides, applyRowSlides]
  · intro j hj
    simp only [applyColSlides, applyRowSlides, if_neg hj, ↓reduceIte]
    rcases h00 with h | h <;> simp only [ε, h] <;> ring
  · intro i hi
    simp only [applyColSlides, applyRowSlides, ↓reduceIte, if_neg hi]
    rcases h00 with h | h <;> simp only [ε, h] <;> ring

/-! ### Part 3: Symplectic lattice splitting & destabilized curves -/

private lemma ω_add_right {d : ℕ} (L : SympLattice d) (u v w : Fin d → ℤ) :
    L.ω u (zVecAdd v w) = L.ω u v + L.ω u w := by
  rw [L.ω_skew u (zVecAdd v w), L.ω_add_left, L.ω_skew v u, L.ω_skew w u]
  ring

private lemma ω_smul_right {d : ℕ} (L : SympLattice d) (c : ℤ) (u v : Fin d → ℤ) :
    L.ω u (zVecSmul c v) = c * L.ω u v := by
  rw [L.ω_skew u (zVecSmul c v), L.ω_smul_left, L.ω_skew v u]
  ring

private lemma zVecSum_eval {d : ℕ} :
    ∀ (k : ℕ) (f : Fin k → (Fin d → ℤ)) (t : Fin d),
      zVecSum k f t = ∑ i : Fin k, f i t
  | 0, _, _ => by simp [zVecSum, zVecZero]
  | k + 1, f, t => by
    simp only [zVecSum, zVecAdd, Fin.sum_univ_castSucc]
    rw [zVecSum_eval k]
    rfl

private lemma part3 (d g : ℕ) (hg : g ≥ 1) (L : SympLattice d) (α β : Fin g → (Fin d → ℤ))
    (hω : L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) = 1 ∨ L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) = -1)
    (hα : ∀ i j : Fin g, L.ω (α i) (α j) = 0)
    (hβ : ∀ i j : Fin g, L.ω (β i) (β j) = 0) :
    (∀ x : Fin d → ℤ,
      ∃ (a b : ℤ) (y : Fin d → ℤ),
        x = zVecAdd (zVecAdd (zVecSmul a (α ⟨0, hg⟩)) (zVecSmul b (β ⟨0, hg⟩))) y ∧
        L.ω y (α ⟨0, hg⟩) = 0 ∧ L.ω y (β ⟨0, hg⟩) = 0 ∧
        (∀ (a' b' : ℤ) (y' : Fin d → ℤ),
          x = zVecAdd (zVecAdd (zVecSmul a' (α ⟨0, hg⟩)) (zVecSmul b' (β ⟨0, hg⟩))) y' →
          L.ω y' (α ⟨0, hg⟩) = 0 → L.ω y' (β ⟨0, hg⟩) = 0 →
          a' = a ∧ b' = b ∧ y' = y)) ∧
    (∃ (α' β' : Fin (g - 1) → (Fin d → ℤ)),
      (∀ i : Fin (g - 1),
        L.ω (α' i) (α ⟨0, hg⟩) = 0 ∧ L.ω (α' i) (β ⟨0, hg⟩) = 0 ∧
        L.ω (β' i) (α ⟨0, hg⟩) = 0 ∧ L.ω (β' i) (β ⟨0, hg⟩) = 0) ∧
      (∀ i j : Fin (g - 1), L.ω (α' i) (α' j) = 0 ∧ L.ω (β' i) (β' j) = 0) ∧
      (ZLinIndep g α → ZLinIndep (g - 1) α') ∧
      (ZLinIndep g β → ZLinIndep (g - 1) β')) := by
  let α0 := α ⟨0, hg⟩
  let β0 := β ⟨0, hg⟩
  let ε := L.ω α0 β0
  have hε2 : ε * ε = 1 := by rcases hω with h | h <;> simp only [ε, α0, β0, h] <;> ring
  have hβα : L.ω β0 α0 = -ε := by rw [L.ω_skew]
  constructor
  · intro x
    let a : ℤ := ε * L.ω x β0
    let b : ℤ := -ε * L.ω x α0
    let y : Fin d → ℤ := zVecAdd x (zVecAdd (zVecSmul (-a) α0) (zVecSmul (-b) β0))
    have hx_eq : x = zVecAdd (zVecAdd (zVecSmul a α0) (zVecSmul b β0)) y := by
      funext t
      simp only [zVecAdd, zVecSmul, y]
      ring
    have hyα : L.ω y α0 = 0 := by
      simp only [y, L.ω_add_left, L.ω_smul_left, α0, β0, hα, hβα, b]
      linear_combination -(L.ω x (α ⟨0, hg⟩)) * hε2
    have hyβ : L.ω y β0 = 0 := by
      simp only [y, L.ω_add_left, L.ω_smul_left, α0, β0, hβ, a]
      change L.ω x (β ⟨0, hg⟩) + (-(ε * L.ω x (β ⟨0, hg⟩)) * ε + -(-ε * L.ω x (α ⟨0, hg⟩)) * 0) = 0
      linear_combination -(L.ω x (β ⟨0, hg⟩)) * hε2
    refine ⟨a, b, y, hx_eq, hyα, hyβ, fun a' b' y' hx' hy'α hy'β => ?_⟩
    have ha' : a' = a := by
      have h := congr_arg (fun v => L.ω v β0) hx'
      simp only [L.ω_add_left, L.ω_smul_left, β0, hβ, hy'β, mul_zero, add_zero] at h
      change L.ω x β0 = a' * ε at h
      have : a' = ε * L.ω x β0 := by linear_combination -ε * h - a' * hε2
      exact this
    have hb' : b' = b := by
      have h := congr_arg (fun v => L.ω v α0) hx'
      simp only [L.ω_add_left, L.ω_smul_left, α0, hα, hy'α, mul_zero, zero_add, add_zero] at h
      have h' : L.ω x α0 = b' * (-ε) := by simpa only [α0, β0, hβα] using h
      have : b' = -ε * L.ω x α0 := by linear_combination ε * h' - b' * hε2
      exact this
    refine ⟨ha', hb', ?_⟩
    funext t
    have h1 := congr_fun hx_eq t
    have h2 := congr_fun hx' t
    simp only [zVecAdd, zVecSmul, ha', hb'] at h1 h2
    linarith
  · let α' : Fin (g - 1) → (Fin d → ℤ) := fun i =>
      zVecAdd (α ⟨i.val + 1, by omega⟩) (zVecSmul (-ε * L.ω (α ⟨i.val + 1, by omega⟩) β0) α0)
    let β' : Fin (g - 1) → (Fin d → ℤ) := fun i =>
      zVecAdd (β ⟨i.val + 1, by omega⟩) (zVecSmul (ε * L.ω (β ⟨i.val + 1, by omega⟩) α0) β0)
    refine ⟨α', β', ?_, ?_, ?_, ?_⟩
    · intro i
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [α', L.ω_add_left, L.ω_smul_left, α0, hα]
        ring
      · simp only [α', L.ω_add_left, L.ω_smul_left]
        change L.ω (α ⟨i.val + 1, by omega⟩) β0 + -ε * L.ω (α ⟨i.val + 1, by omega⟩) β0 * ε = 0
        linear_combination -(L.ω (α ⟨i.val + 1, by omega⟩) β0) * hε2
      · simp only [β', L.ω_add_left, L.ω_smul_left]
        change L.ω (β ⟨i.val + 1, by omega⟩) α0 + ε * L.ω (β ⟨i.val + 1, by omega⟩) α0 * L.ω β0 α0 = 0
        rw [hβα]
        linear_combination -(L.ω (β ⟨i.val + 1, by omega⟩) α0) * hε2
      · simp only [β', L.ω_add_left, L.ω_smul_left, β0, hβ]
        ring
    · intro i j
      constructor
      · simp only [α', L.ω_add_left, ω_add_right, L.ω_smul_left, ω_smul_right, α0, hα]
        ring
      · simp only [β', L.ω_add_left, ω_add_right, L.ω_smul_left, ω_smul_right, β0, hβ]
        ring
    · intro hind c hsum i
      let c' : Fin g → ℤ := fun j =>
        if hj : j.val = 0 then
          ∑ k : Fin (g - 1), c k * (-ε * L.ω (α ⟨k.val + 1, by omega⟩) β0)
        else
          c ⟨j.val - 1, by omega⟩
      have hsum' : zVecSum g (fun j => zVecSmul (c' j) (α j)) = zVecZero d := by
        funext t
        have h0 := congr_fun hsum t
        rw [zVecSum_eval] at h0 ⊢
        simp only [zVecZero] at h0 ⊢
        have hsplit : ∑ j : Fin g, zVecSmul (c' j) (α j) t =
            zVecSmul (c' ⟨0, hg⟩) (α ⟨0, hg⟩) t +
            ∑ k : Fin (g - 1), zVecSmul (c' ⟨k.val + 1, by omega⟩) (α ⟨k.val + 1, by omega⟩) t := by
          have hg_eq : g = (g - 1) + 1 := by omega
          -- Reindex via Fin.sum_univ_succ
          let e : Fin g ≃ Fin ((g - 1) + 1) := finCongr hg_eq
          rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
          rfl
        rw [hsplit]
        simp only [c', ↓reduceDIte, zVecSmul, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, Finset.sum_mul]
        rw [← Finset.sum_add_distrib]
        convert h0 using 1
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [α', zVecAdd, zVecSmul, α0]
        ring
      have hc' := hind c' hsum' ⟨i.val + 1, by omega⟩
      simpa [c'] using hc'
    · intro hind c hsum i
      let c' : Fin g → ℤ := fun j =>
        if hj : j.val = 0 then
          ∑ k : Fin (g - 1), c k * (ε * L.ω (β ⟨k.val + 1, by omega⟩) α0)
        else
          c ⟨j.val - 1, by omega⟩
      have hsum' : zVecSum g (fun j => zVecSmul (c' j) (β j)) = zVecZero d := by
        funext t
        have h0 := congr_fun hsum t
        rw [zVecSum_eval] at h0 ⊢
        simp only [zVecZero] at h0 ⊢
        have hsplit : ∑ j : Fin g, zVecSmul (c' j) (β j) t =
            zVecSmul (c' ⟨0, hg⟩) (β ⟨0, hg⟩) t +
            ∑ k : Fin (g - 1), zVecSmul (c' ⟨k.val + 1, by omega⟩) (β ⟨k.val + 1, by omega⟩) t := by
          have hg_eq : g = (g - 1) + 1 := by omega
          let e : Fin g ≃ Fin ((g - 1) + 1) := finCongr hg_eq
          rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
          rfl
        rw [hsplit]
        simp only [c', ↓reduceDIte, zVecSmul, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, Finset.sum_mul]
        rw [← Finset.sum_add_distrib]
        convert h0 using 1
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [β', zVecAdd, zVecSmul, β0]
        ring
      have hc' := hind c' hsum' ⟨i.val + 1, by omega⟩
      simpa [c'] using hc'

/-! ### Part 4: Connectedness of destabilized curve complements -/

private lemma part4 (V : ℕ) (G : RegionGraph V) (inRest onBdry : Fin V → Bool)
    (hbdry : ∀ u v : Fin V, inRest u = true → inRest v = false → G.adj u v → onBdry u = true)
    (hconn : ∀ u v : Fin V, Reachable G.adj u v)
    (u v : Fin V) (hu : inRest u = true) (hv : inRest v = true) :
    Reachable (cappedAdj G inRest onBdry) (some u) (some v) := by
  have hind : ∀ {x y : Fin V}, Reachable G.adj x y → inRest y = true →
      (inRest x = true → Reachable (cappedAdj G inRest onBdry) (some x) (some y)) ∧
      (inRest x = false → Reachable (cappedAdj G inRest onBdry) none (some y)) := by
    intro x y p
    induction p with
    | refl x =>
      intro hx
      exact ⟨fun _ => Reachable.refl (some x), fun h => by rw [hx] at h; exact absurd h (by decide)⟩
    | @step x w y hxw _ ih =>
      intro hy
      rcases ih hy with ⟨ih_t, ih_f⟩
      constructor
      · intro hx
        cases hw : inRest w
        · exact Reachable.step (y := none) ⟨hx, hbdry x w hx hw hxw⟩ (ih_f hw)
        · exact Reachable.step (y := some w) ⟨hx, hw, hxw⟩ (ih_t hw)
      · intro hx
        cases hw : inRest w
        · exact ih_f hw
        · exact Reachable.step (y := some w) ⟨hw, hbdry w x hw hx (G.symm x w hxw)⟩ (ih_t hw)
  exact (hind (hconn u v) hv).1 hu

end OMA.S_mo_501427.Proof

theorem OMA.solution : type_of% @OMA.S_mo_501427.main :=
  ⟨OMA.S_mo_501427.Proof.part1,
   OMA.S_mo_501427.Proof.part2,
   OMA.S_mo_501427.Proof.part3,
   OMA.S_mo_501427.Proof.part4⟩

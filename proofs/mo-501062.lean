import OMAStatements.S_mo_501062
import Mathlib

namespace OMA.W292

universe u

theorem core {W : Type u} [LinearOrder W] [WellFoundedLT W] [OrderTop W] :
    ∃ h : W → W → ℕ, (∀ a b, h a b = h b a) ∧
      ∀ A : Set W, A.Infinite → ∃ γ, ∀ B : ℕ, ∃ a ∈ A, B < h γ a := by
  classical
  let G : W → Prop := fun γ => ∃ s : ℕ → W, StrictMono s ∧ (∀ n, s n < γ) ∧ ∀ a < γ, ∃ n, a < s n
  let S : W → ℕ → W := fun γ => if hγ : G γ then hγ.choose else fun _ => γ
  let h0 : W → W → ℕ := fun γ a => if hh : ∃ n, a < S γ n then Nat.find hh else 0
  refine ⟨fun a b => h0 (max a b) (min a b), fun a b => by simp only [max_comm, min_comm], ?_⟩
  intro A hA
  let g : ℕ → W := fun n => (hA.natEmbedding A n : W)
  have gA : ∀ n, g n ∈ A := fun n => (hA.natEmbedding A n).2
  have ginj : Function.Injective g := fun m n hmn =>
    (hA.natEmbedding A).injective (Subtype.ext hmn)
  obtain ⟨φ, hφ | hφ⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) g
  swap
  · exfalso
    obtain ⟨n, hn⟩ := WellFounded.not_rel_apply_succ (r := (· < ·)) (fun n => g (φ n))
    apply hn
    have h1 := hφ n (n + 1) (Nat.lt_succ_self n)
    have h2 : g (φ (n + 1)) ≠ g (φ n) := fun e => by
      have := φ.injective (ginj e); omega
    exact lt_of_le_of_ne (not_lt.1 h1) h2
  let f : ℕ → W := fun n => g (φ n)
  have fmono : StrictMono f := strictMono_nat_of_lt_succ fun n => hφ n (n + 1) (Nat.lt_succ_self n)
  have hne : ({u | ∀ n, f n ≤ u} : Set W).Nonempty := ⟨⊤, fun _ => le_top⟩
  let γ := WellFounded.min wellFounded_lt {u | ∀ n, f n ≤ u} hne
  have hub : ∀ n, f n ≤ γ := WellFounded.min_mem wellFounded_lt _ hne
  have hlt : ∀ n, f n < γ := fun n => lt_of_lt_of_le (fmono (Nat.lt_succ_self n)) (hub (n + 1))
  have hcof : ∀ a < γ, ∃ n, a < f n := by
    intro a ha
    by_contra hc
    push_neg at hc
    exact (WellFounded.not_lt_min wellFounded_lt {u | ∀ n, f n ≤ u} hc) ha
  have hG : G γ := ⟨f, fmono, hlt, hcof⟩
  have hS : S γ = hG.choose := dif_pos hG
  obtain ⟨smono, slt, scof⟩ := hG.choose_spec
  refine ⟨γ, fun B => ?_⟩
  obtain ⟨k, hk⟩ := hcof _ (slt B)
  refine ⟨f k, gA _, ?_⟩
  have e1 : max γ (f k) = γ := max_eq_left (hlt k).le
  have e2 : min γ (f k) = f k := min_eq_right (hlt k).le
  simp only [e1, e2]
  have smono' : StrictMono (S γ) := hS ▸ smono
  have hh : ∃ n, f k < S γ n := hS ▸ scof _ (hlt k)
  simp only [h0, dif_pos hh]
  by_contra hc
  push_neg at hc
  have h1 := Nat.find_spec hh
  have h2 := smono'.monotone hc
  have h3 : S γ B = hG.choose B := by rw [hS]
  exact absurd (lt_of_lt_of_le h1 h2) (not_lt.2 (h3 ▸ hk.le))

theorem prodP {W : Type u} (h : W → W → ℕ) (hs : ∀ a b, h a b = h b a)
    (hcore : ∀ A : Set W, A.Infinite → ∃ γ, ∀ B : ℕ, ∃ a ∈ A, B < h γ a) :
    ∃ c : W × ℕ → W × ℕ → ℕ, (∀ x y, c x y = c y x) ∧
      ∀ F : Set (W × ℕ), F.Infinite → (∃ z, z ∉ F) → ∃ x ∉ F, ∀ B : ℕ, ∃ y ∈ F, B < c x y := by
  refine ⟨fun x y => max (max x.2 y.2) (h x.1 y.1), fun x y => by
    simp only [max_comm x.2 y.2, hs x.1 y.1], ?_⟩
  intro F hF ⟨z, hz⟩
  by_cases hlev : ∀ B : ℕ, ∃ y ∈ F, B < y.2
  · refine ⟨z, hz, fun B => ?_⟩
    obtain ⟨y, hy, hB⟩ := hlev B
    exact ⟨y, hy, lt_of_lt_of_le hB (le_trans (le_max_right _ _) (le_max_left _ _))⟩
  push_neg at hlev
  obtain ⟨m, hm⟩ := hlev
  have hA : (Prod.fst '' F).Infinite := by
    intro hfin
    apply hF
    apply (hfin.prod (Set.finite_Iic m)).subset
    intro y hy
    exact ⟨⟨y, hy, rfl⟩, hm y hy⟩
  obtain ⟨γ, hγ⟩ := hcore _ hA
  refine ⟨(γ, m + 1), fun hmem => by have := hm _ hmem; simp at this, fun B => ?_⟩
  obtain ⟨a, ⟨y, hy, rfl⟩, hB⟩ := hγ B
  exact ⟨y, hy, lt_of_lt_of_le hB (le_max_right _ _)⟩

theorem ofColor {Y : Type u} [TopologicalSpace Y]
    (hopen : ∀ U : Set Y, IsOpen U ↔ (U.Nonempty → Uᶜ.Finite)) (c : Y → Y → ℕ) (hc : ∀ x y, c x y = c y x)
    (hP : ∀ F : Set Y, F.Infinite → (∃ z, z ∉ F) → ∃ x ∉ F, ∀ B : ℕ, ∃ y ∈ F, B < c x y) :
    ∃ d : Y → Y → ℝ,
    (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
    ∀ U : Set (Y), IsOpen U ↔
      ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ {y | d x y < ε} ⊆ U := by
  classical
  let d : Y → Y → ℝ := fun x y =>
    if x = y then 0 else 1 / ((c x y : ℝ) + 1)
  have dne : ∀ x y, x ≠ y → d x y = 1 / ((c x y : ℝ) + 1) := fun x y h => if_neg h
  refine ⟨d, fun x y => ?_, fun x y => ?_, fun x y => ?_, fun U => ?_⟩
  · by_cases h : x = y
    · simp [d, h]
    · rw [dne x y h]; positivity
  · by_cases h : x = y
    · simp [d, h]
    · rw [dne x y h]; simp only [h, iff_false]; positivity
  · by_cases h : x = y
    · subst h; rfl
    · rw [dne x y h, dne y x (Ne.symm h), hc]
  · constructor
    · intro hU x hx
      have hfin : Uᶜ.Finite := (hopen U).1 hU ⟨x, hx⟩
      let M : ℕ := hfin.toFinset.sup (fun y => c x y)
      refine ⟨1 / ((M : ℝ) + 2), by positivity, fun y hy => ?_⟩
      by_contra hyU
      have hxy : x ≠ y := fun e => hyU (e ▸ hx)
      have hle : c x y ≤ M := Finset.le_sup (f := fun y => c x y) (by simpa using hyU)
      simp only [Set.mem_setOf_eq, dne x y hxy] at hy
      have : (c x y : ℝ) ≤ M := by exact_mod_cast hle
      have h1 : 1 / ((M : ℝ) + 2) < 1 / ((c x y : ℝ) + 1) := by
        apply one_div_lt_one_div_of_lt <;> [positivity; linarith]
      linarith
    · intro hball
      rw [hopen U]
      rintro ⟨x0, hx0⟩
      by_contra hinf
      obtain ⟨x, hx, hun⟩ := hP Uᶜ hinf ⟨x0, by simpa using hx0⟩
      have hxU : x ∈ U := by simpa using hx
      obtain ⟨ε, hε, hsub⟩ := hball x hxU
      obtain ⟨B, hB⟩ := exists_nat_one_div_lt hε
      obtain ⟨y, hy, hBy⟩ := hun B
      have hxy : x ≠ y := fun e => hy (e ▸ hxU)
      apply hy
      apply hsub
      simp only [Set.mem_setOf_eq, dne x y hxy]
      have : (B : ℝ) + 1 ≤ (c x y : ℝ) + 1 := by
        have : (B : ℝ) < c x y := by exact_mod_cast hBy
        linarith
      calc 1 / ((c x y : ℝ) + 1) ≤ 1 / ((B : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) this
        _ < ε := hB

theorem aux.{v} : ∀ (X : Type v), ∃ d : CofiniteTopology X → CofiniteTopology X → ℝ,
    (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
    ∀ U : Set (CofiniteTopology X), IsOpen U ↔
      ∀ x ∈ U, ∃ ε : ℝ, 0 < ε ∧ {y | d x y < ε} ⊆ U := by
  intro X
  rcases finite_or_infinite X with hX | hX
  · have : Finite (CofiniteTopology X) := Finite.of_equiv X CofiniteTopology.of
    exact ofColor (fun U => CofiniteTopology.isOpen_iff) (fun _ _ => 0) (fun _ _ => rfl)
      (fun F hF _ => absurd (Set.toFinite F) hF)
  · obtain ⟨lo, wf⟩ := exists_wellFoundedLT X
    obtain ⟨h, hs, hcore⟩ := core (W := WithTop X)
    obtain ⟨c, hc, hP⟩ := prodP h hs hcore
    have hcard : Cardinal.mk X = Cardinal.mk (WithTop X × ℕ) := by
      have h0 : Cardinal.aleph0 ≤ Cardinal.mk X := Cardinal.infinite_iff.1 hX
      simp only [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat,
        Cardinal.lift_aleph0]
      have : Cardinal.mk (WithTop X) = Cardinal.mk X := by
        rw [show Cardinal.mk (WithTop X) = Cardinal.mk (Option X) from rfl,
          Cardinal.mk_option, Cardinal.add_one_eq h0]
      rw [this, Cardinal.mul_aleph0_eq h0]
    obtain ⟨e0⟩ := Cardinal.eq.1 hcard
    let e : CofiniteTopology X ≃ WithTop X × ℕ := CofiniteTopology.of.symm.trans e0
    refine ofColor (fun U => CofiniteTopology.isOpen_iff)
      (fun x y => c (e x) (e y)) (fun x y => hc _ _) ?_
    intro F hF ⟨z, hz⟩
    have hF' : (e '' F).Infinite := hF.image e.injective.injOn
    obtain ⟨x, hx, hun⟩ := hP _ hF' ⟨e z, fun ⟨w, hw, he⟩ => hz (e.injective he ▸ hw)⟩
    refine ⟨e.symm x, fun hmem => hx ⟨_, hmem, by simp⟩, fun B => ?_⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hB⟩ := hun B
    exact ⟨y, hy, by simpa using hB⟩

end OMA.W292

theorem OMA.solution : type_of% @OMA.S_mo_501062.main := OMA.W292.aux

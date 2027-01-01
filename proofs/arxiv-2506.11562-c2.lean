import OMAStatements.S_arxiv_2506_11562_c2
import Mathlib

namespace Tak
open OMA.S_arxiv_2506_11562_c2

section
variable {g : Type} [LieRing g] [LieAlgebra ℂ g]

lemma mem_cent {x : ℕ → g} {m : ℕ} {y : Fin (m + 1) → g} :
    y ∈ cent x m ↔ ∀ i : Fin (m + 1), ∑ j : Fin (m + 1), (if j ≤ i then ⁅x (i - j), y j⁆ else 0) = 0 := Iff.rfl

/-- the truncation of `x` centralizes itself -/
lemma self_mem (x : ℕ → g) (m : ℕ) : (fun i : Fin (m + 1) => x i) ∈ cent x m := by
  intro i
  have h1 : ∑ j : Fin (m + 1), (if j ≤ i then ⁅x (i - j), x j⁆ else 0) =
      ∑ j ∈ Finset.range (i.val + 1), ⁅x (i - j), x j⁆ := by
    rw [Finset.sum_fin_eq_sum_range, ← Finset.sum_subset (Finset.range_mono i.2)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rw [dif_pos (by omega), if_pos (by rw [Fin.le_def]; simp only; omega)]
    · intro j _ hj
      have hj' : ¬ j < i.val + 1 := fun h => hj (Finset.mem_range.2 h)
      split_ifs with h2 h3
      · exact absurd h3 (by rw [Fin.le_def]; simp only; omega)
      · rfl
      · rfl
  have h2 : ∑ j ∈ Finset.range (i.val + 1), ⁅x (i - j), x j⁆ =
      - ∑ j ∈ Finset.range (i.val + 1), ⁅x (i - j), x j⁆ := by
    conv_lhs => rw [← Finset.sum_range_reflect]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [lie_skew, show i.val - (i.val + 1 - 1 - j) = j by omega, show i.val + 1 - 1 - j = i.val - j by omega]
  rw [h1]
  have h3 : (2 : ℂ) • ∑ j ∈ Finset.range (i.val + 1), ⁅x (i - j), x j⁆ = 0 := by
    rw [two_smul]; nth_rewrite 1 [h2]; simp
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

lemma shift_mem {x : ℕ → g} {m : ℕ} {y : Fin (m + 1) → g} (hy : y ∈ cent x m) :
    (Fin.cons 0 y : Fin (m + 2) → g) ∈ cent x (m + 1) := by
  intro i
  rw [Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · have := hy i
    simpa [Fin.succ_le_succ_iff] using this

lemma cons_zero_mem {x : ℕ → g} {m : ℕ} {y : Fin (m + 1) → g} {z : g} (hx : x 0 = 0) :
    (Fin.snoc y z : Fin (m + 2) → g) ∈ cent x (m + 1) ↔ y ∈ cent (fun i => x (i + 1)) m := by
  have hterm : ∀ i : Fin (m + 1), ∑ j : Fin (m + 2), (if j ≤ i.succ then
      ⁅x (i.succ - j), (Fin.snoc y z : Fin (m + 2) → g) j⁆ else 0) =
      ∑ j : Fin (m + 1), (if j ≤ i then ⁅x ((i - j) + 1), y j⁆ else 0) := by
    intro i
    rw [Fin.sum_univ_castSucc]
    have h0 : (if Fin.last (m + 1) ≤ i.succ then
        ⁅x (i.succ - (Fin.last (m + 1) : Fin (m + 2))), (Fin.snoc y z : Fin (m + 2) → g) (Fin.last (m + 1))⁆ else 0) = 0 := by
      split_ifs with h
      · rw [show ((i.succ : Fin (m + 2)) : ℕ) - ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) = 0 by
          simp; omega, hx, zero_lie]
      · rfl
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.snoc_castSucc]
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
    by_cases h : j.val ≤ i.val
    · rw [if_pos h, if_pos (by omega), show i.val + 1 - j.val = i.val - j.val + 1 by omega]
    · rw [if_neg h]
      split_ifs with h2
      · rw [show i.val + 1 - j.val = 0 by omega, hx, zero_lie]
      · rfl
  constructor
  · intro h i
    rw [← hterm]; exact h i.succ
  · intro h i
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h2
      · rw [show (((0 : Fin (m + 2)) : ℕ) - (j : ℕ)) = 0 by simp, hx, zero_lie]
      · rfl
    · rw [hterm]; exact h i

variable [FiniteDimensional ℂ g]

lemma centDim_shift {x : ℕ → g} (m : ℕ) (hx : x 0 = 0) :
    centDim x (m + 1) = centDim (fun i => x (i + 1)) m + Module.finrank ℂ g := by
  unfold centDim
  rw [← Module.finrank_prod]
  refine (LinearEquiv.finrank_eq ?_).symm
  exact
    { toFun := fun p => ⟨Fin.snoc p.1.1 p.2, (cons_zero_mem hx).2 p.1.2⟩
      map_add' := by
        intro p q
        apply Subtype.ext
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      map_smul' := by
        intro c p
        apply Subtype.ext
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      invFun := fun y => (⟨fun i => y.1 i.castSucc, (cons_zero_mem (z := y.1 (Fin.last _)) hx).1 (by
        have : (Fin.snoc (fun i : Fin (m + 1) => y.1 i.castSucc) (y.1 (Fin.last _)) : Fin (m + 2) → g) = y.1 :=
          Fin.snoc_init_self y.1
        rw [this]; exact y.2)⟩, y.1 (Fin.last _))
      left_inv := by
        intro p
        refine Prod.ext (Subtype.ext ?_) ?_
        · funext i; simp
        · simp
      right_inv := by
        intro y
        apply Subtype.ext
        exact Fin.snoc_init_self y.1 }

lemma centDim_zero_zero {x : ℕ → g} (hx : x 0 = 0) : centDim x 0 = Module.finrank ℂ g := by
  have : cent x 0 = ⊤ := by
    rw [eq_top_iff]
    intro y _ i
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs
    · rw [show ((i : ℕ) - (j : ℕ)) = 0 by omega, hx, zero_lie]
    · rfl
  unfold centDim
  rw [this, finrank_top]
  exact (LinearEquiv.funUnique (Fin 1) ℂ g).finrank_eq

lemma centDim_succ_ge {x : ℕ → g} (m : ℕ) (hx : x 0 ≠ 0) : centDim x m + 1 ≤ centDim x (m + 1) := by
  let S : cent x m →ₗ[ℂ] cent x (m + 1) :=
    { toFun := fun y => ⟨Fin.cons 0 y.1, shift_mem y.2⟩
      map_add' := by
        intro p q
        apply Subtype.ext
        funext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp
      map_smul' := by
        intro c p
        apply Subtype.ext
        funext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp }
  have hinj : Function.Injective S := by
    intro p q h
    apply Subtype.ext
    have h1 := congrArg Subtype.val h
    have h2 : (Fin.cons 0 p.1 : Fin (m + 2) → g) = Fin.cons 0 q.1 := h1
    exact (Fin.cons_injective2 h2).2
  have h1 : Module.finrank ℂ (LinearMap.range S) = centDim x m := LinearMap.finrank_range_of_inj hinj
  have h2 : LinearMap.range S < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    have : (⟨_, self_mem x (m + 1)⟩ : cent x (m + 1)) ∈ LinearMap.range S := by rw [h]; trivial
    obtain ⟨y, hy⟩ := this
    have h3 := congrFun (congrArg Subtype.val hy) 0
    exact hx (by simpa [S] using h3.symm)
  have h3 := Submodule.finrank_lt_finrank_of_lt h2
  rw [finrank_top, h1] at h3
  exact h3

/-- every nonzero element has a one-dimensional centralizer, seen by a linear form -/
def Lines (g : Type) [LieRing g] [LieAlgebra ℂ g] : Prop :=
  ∀ x : g, x ≠ 0 → ∃ φ : g →ₗ[ℂ] ℂ, ∀ y, ⁅x, y⁆ = 0 → φ y = 0 → y = 0

lemma centDim_le (hL : Lines g) {x : ℕ → g} (m : ℕ) (hx : x 0 ≠ 0) : centDim x m ≤ m + 1 := by
  obtain ⟨φ, hφ⟩ := hL _ hx
  let S : cent x m →ₗ[ℂ] (Fin (m + 1) → ℂ) := (φ.compLeft _).comp (cent x m).subtype
  have hinj : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨y, hy⟩ h
    apply Subtype.ext
    have h1 : ∀ i, φ (y i) = 0 := fun i => congrFun h i
    have h2 : ∀ n, ∀ i : Fin (m + 1), i.val = n → y i = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro i hi
        refine hφ _ ?_ (h1 i)
        have h3 := hy i
        rw [Finset.sum_eq_single i] at h3
        · simpa using h3
        · intro j _ hj
          split_ifs with h4
          · have h5 : j.val < n := by
              rw [← hi]; exact lt_of_le_of_ne h4 (fun h => hj (Fin.ext h))
            rw [ih _ h5 j rfl, lie_zero]
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
    funext i
    exact h2 _ i rfl
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [centDim] using this

lemma one_le [Nontrivial g] (x : ℕ → g) (m : ℕ) : 1 ≤ centDim x m := by
  have key : ∀ (m : ℕ) (x : ℕ → g), x 0 ≠ 0 → 1 ≤ centDim x m := by
    intro m x hx
    have : Nontrivial (cent x m) :=
      ⟨⟨_, self_mem x m⟩, 0, fun h => hx (by simpa using congrFun (congrArg Subtype.val h) 0)⟩
    exact Module.finrank_pos
  by_cases hx : x 0 = 0
  · have hd : 1 ≤ Module.finrank ℂ g := Module.finrank_pos
    cases m with
    | zero => rw [centDim_zero_zero hx]; exact hd
    | succ m => rw [centDim_shift m hx]; omega
  · exact key m x hx

lemma step_ge [Nontrivial g] (m : ℕ) : ∀ x : ℕ → g, centDim x m + 1 ≤ centDim x (m + 1) := by
  induction m with
  | zero =>
    intro x
    by_cases hx : x 0 = 0
    · rw [centDim_shift 0 hx, centDim_zero_zero hx]
      have := one_le (fun i => x (i + 1)) 0
      omega
    · exact centDim_succ_ge 0 hx
  | succ m ih =>
    intro x
    by_cases hx : x 0 = 0
    · rw [centDim_shift _ hx, centDim_shift _ hx]
      have := ih (fun i => x (i + 1))
      omega
    · exact centDim_succ_ge _ hx

lemma lower [Nontrivial g] (x : ℕ → g) (m k : ℕ) : centDim x m + k ≤ centDim x (m + k) := by
  induction k with
  | zero => simp
  | succ k ih => have := step_ge (m + k) x; rw [← add_assoc, ← add_assoc]; omega

lemma centDim_congr {x y : ℕ → g} {m : ℕ} (h : ∀ i ≤ m, y i = x i) : centDim y m = centDim x m := by
  have : cent y m = cent x m := by
    ext z
    refine forall_congr' fun i => ?_
    rw [Finset.sum_congr rfl fun j _ => ?_]
    rw [h _ (by omega)]
  unfold centDim; rw [this]

lemma upper (hL : Lines g) [Nontrivial g] (m : ℕ) : ∀ (x : ℕ → g) (k : ℕ),
    ∃ y : ℕ → g, (∀ i ≤ m, y i = x i) ∧ centDim y (m + k) ≤ centDim x m + k := by
  have case0 : ∀ (m : ℕ) (x : ℕ → g) (k : ℕ), x 0 ≠ 0 →
      ∃ y : ℕ → g, (∀ i ≤ m, y i = x i) ∧ centDim y (m + k) ≤ centDim x m + k := by
    intro m x k hx
    refine ⟨x, fun _ _ => rfl, ?_⟩
    have h1 := centDim_le hL (m + k) hx
    have h2 := lower x 0 m
    have h3 := one_le x 0
    rw [zero_add] at h2
    omega
  induction m with
  | zero =>
    intro x k
    by_cases hx : x 0 = 0
    · obtain ⟨z, hz⟩ := exists_ne (0 : g)
      cases k with
      | zero => exact ⟨x, fun _ _ => rfl, le_rfl⟩
      | succ k =>
        refine ⟨fun i => if i = 0 then 0 else z, fun i hi => ?_, ?_⟩
        · obtain rfl : i = 0 := by omega
          simp [hx]
        · rw [zero_add, centDim_shift k (by simp), centDim_zero_zero hx]
          have := centDim_le hL (x := fun i => if i + 1 = 0 then 0 else z) k (by simpa using hz)
          omega
    · exact case0 _ x k hx
  | succ m ih =>
    intro x k
    by_cases hx : x 0 = 0
    · obtain ⟨y, hy, hyk⟩ := ih (fun i => x (i + 1)) k
      refine ⟨fun i => Nat.casesOn i 0 y, fun i hi => ?_, ?_⟩
      · cases i with
        | zero => exact hx.symm
        | succ i => exact hy i (by omega)
      · rw [show m + 1 + k = (m + k) + 1 by ring, centDim_shift _ rfl, centDim_shift _ hx]
        change centDim y (m + k) + _ ≤ _
        omega
    · exact case0 _ x k hx

/-- a workable form of the equality -/
lemma equality_iff : ModalityEquality g ↔ ∀ (x : ℕ → g) (m k : ℕ),
    (∀ y : ℕ → g, (∀ i ≤ m, y i = x i) → centDim x m + k * index g ≤ centDim y (m + k)) ∧
    ∃ y : ℕ → g, (∀ i ≤ m, y i = x i) ∧ centDim y (m + k) = centDim x m + k * index g := by
  constructor
  · intro h x m k
    have h1 := h x m (m + k) (Nat.le_add_right _ _)
    unfold modality at h1
    have hne : {c : ℕ | ∃ y : ℕ → g, (∀ i ≤ m, y i = x i) ∧ c = centDim y (m + k)}.Nonempty :=
      ⟨_, x, fun _ _ => rfl, rfl⟩
    have h2 : sInf {c : ℕ | ∃ y : ℕ → g, (∀ i ≤ m, y i = x i) ∧ c = centDim y (m + k)} =
        centDim x m + k * index g := by
      generalize sInf {c : ℕ | ∃ y : ℕ → g, (∀ i ≤ m, y i = x i) ∧ c = centDim y (m + k)} = M at h1
      push_cast at h1
      zify
      linear_combination h1
    refine ⟨fun y hy => ?_, ?_⟩
    · rw [← h2]; exact Nat.sInf_le ⟨y, hy, rfl⟩
    · obtain ⟨y, hy, hyc⟩ := Nat.sInf_mem hne
      exact ⟨y, hy, by rw [← hyc, h2]⟩
  · intro h x m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    obtain ⟨h1, y, hy, hyc⟩ := h x m k
    have h2 : sInf {c : ℕ | ∃ y : ℕ → g, (∀ i ≤ m, y i = x i) ∧ c = centDim y (m + k)} =
        centDim x m + k * index g := by
      apply le_antisymm
      · exact Nat.sInf_le ⟨y, hy, hyc.symm⟩
      · refine le_csInf (show Set.Nonempty _ from ⟨_, y, hy, rfl⟩) ?_
        rintro c ⟨z, hz, rfl⟩
        exact h1 z hz
    unfold modality
    rw [h2]
    push_cast; ring

lemma ker_ad_eq (x : ℕ → g) : Module.finrank ℂ (LinearMap.ker (LieAlgebra.ad ℂ g (x 0))) = centDim x 0 := by
  have h : ∀ y : Fin 1 → g, y ∈ cent x 0 ↔ ⁅x 0, y 0⁆ = 0 := by
    intro y
    rw [mem_cent]
    simp
  refine LinearEquiv.finrank_eq ?_
  exact
    { toFun := fun y => ⟨fun _ => y.1, (h _).2 (LinearMap.mem_ker.1 y.2)⟩
      map_add' := fun p q => rfl
      map_smul' := fun c p => rfl
      invFun := fun y => ⟨y.1 0, LinearMap.mem_ker.2 ((h _).1 y.2)⟩
      left_inv := fun y => rfl
      right_inv := fun y => by
        apply Subtype.ext; funext i
        rw [show i = 0 from Fin.ext (by omega)] }

lemma index_le (x : ℕ → g) : index g ≤ centDim x 0 := Nat.sInf_le ⟨x 0, (ker_ad_eq x).symm⟩

lemma index_attained : ∃ x : ℕ → g, centDim x 0 = index g := by
  have hne : {c : ℕ | ∃ z : g, c = Module.finrank ℂ (LinearMap.ker (LieAlgebra.ad ℂ g z))}.Nonempty :=
    ⟨_, 0, rfl⟩
  obtain ⟨z, hz⟩ := Nat.sInf_mem hne
  exact ⟨fun _ => z, by rw [← ker_ad_eq]; exact hz.symm⟩

lemma eq_lines (hL : Lines g) [Nontrivial g] : ModalityEquality g := by
  have hi : index g = 1 := by
    apply le_antisymm
    · obtain ⟨z, hz⟩ := exists_ne (0 : g)
      exact (index_le fun _ => z).trans (centDim_le hL 0 hz)
    · obtain ⟨x, hx⟩ := index_attained (g := g)
      rw [← hx]; exact one_le x 0
  rw [equality_iff]
  intro x m k
  rw [hi, mul_one]
  have h1 : ∀ y : ℕ → g, (∀ i ≤ m, y i = x i) → centDim x m + k ≤ centDim y (m + k) := fun y hy => by
    rw [← centDim_congr hy]; exact lower y m k
  obtain ⟨y, hy, hyk⟩ := upper hL m x k
  exact ⟨h1, y, hy, le_antisymm hyk (h1 y hy)⟩

lemma eq_abelian [IsLieAbelian g] : ModalityEquality g := by
  have h0 : ∀ (x : ℕ → g) m, centDim x m = (m + 1) * Module.finrank ℂ g := by
    intro x m
    have : cent x m = ⊤ := by
      rw [eq_top_iff]
      intro y _ i
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs
      · exact trivial_lie_zero _ _ _ _
      · rfl
    unfold centDim
    rw [this, finrank_top, Module.finrank_pi_fintype]
    simp
  have hi : index g = Module.finrank ℂ g := by
    obtain ⟨x, hx⟩ := index_attained (g := g)
    rw [← hx, h0]; ring
  rw [equality_iff]
  intro x m k
  simp only [h0, hi]
  exact ⟨fun y _ => le_of_eq (by ring), x, fun _ _ => rfl, by ring⟩

end

section prod
variable {N : ℕ} {g : Fin N → Type} [∀ i, LieRing (g i)] [∀ i, LieAlgebra ℂ (g i)]
  [∀ i, FiniteDimensional ℂ (g i)]

lemma centDim_pi (x : ℕ → ∀ i, g i) (m : ℕ) : centDim x m = ∑ i, centDim (fun n => x n i) m := by
  unfold centDim
  rw [← Module.finrank_pi_fintype]
  have h : ∀ y : Fin (m + 1) → ∀ i, g i, y ∈ cent x m ↔ ∀ i, (fun n => y n i) ∈ cent (fun n => x n i) m := by
    intro y
    simp only [mem_cent]
    rw [forall_comm]
    refine forall_congr' fun i => ?_
    rw [funext_iff]
    refine forall_congr' fun k => ?_
    rw [Finset.sum_apply]
    refine Eq.congr (Finset.sum_congr rfl fun j _ => ?_) rfl
    split_ifs <;> rfl
  refine LinearEquiv.finrank_eq ?_
  exact
    { toFun := fun y i => ⟨fun n => y.1 n i, (h _).1 y.2 i⟩
      map_add' := fun p q => rfl
      map_smul' := fun c p => rfl
      invFun := fun y => ⟨fun n i => (y i).1 n, (h _).2 fun i => (y i).2⟩
      left_inv := fun y => rfl
      right_inv := fun y => rfl }

lemma index_pi : index (∀ i, g i) = ∑ i, index (g i) := by
  apply le_antisymm
  · choose z hz using fun i => index_attained (g := g i)
    refine (index_le fun n i => z i n).trans (le_of_eq ?_)
    rw [centDim_pi]
    exact Finset.sum_congr rfl fun i _ => hz i
  · obtain ⟨x, hx⟩ := index_attained (g := ∀ i, g i)
    rw [← hx, centDim_pi]
    exact Finset.sum_le_sum fun i _ => index_le _

lemma eq_pi (h : ∀ i, ModalityEquality (g i)) : ModalityEquality (∀ i, g i) := by
  rw [equality_iff]
  intro x m k
  have h' := fun i => equality_iff.1 (h i) (fun n => x n i) m k
  have hR : centDim x m + k * index (∀ i, g i) =
      ∑ i, (centDim (fun n => x n i) m + k * index (g i)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, index_pi, centDim_pi]
  rw [hR]
  constructor
  · intro y hy
    rw [centDim_pi]
    exact Finset.sum_le_sum fun i _ => (h' i).1 _ fun n hn => by rw [hy n hn]
  · choose y hy hyc using fun i => (h' i).2
    refine ⟨fun n i => y i n, fun n hn => funext fun i => hy i n hn, ?_⟩
    rw [centDim_pi]
    exact Finset.sum_congr rfl fun i _ => hyc i

end prod

abbrev sl2 := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ

lemma lines_sl2 : Lines sl2 := by
  intro x hx
  have tr : ∀ y : sl2, y.1 1 1 = - y.1 0 0 := by
    intro y
    have h := (show Matrix.trace y.1 = 0 from y.2)
    rw [Matrix.trace_fin_two] at h
    linear_combination h
  have br : ∀ y : sl2, ⁅x, y⁆ = 0 →
      x.1 0 1 * y.1 1 0 = y.1 0 1 * x.1 1 0 ∧ x.1 0 0 * y.1 0 1 = y.1 0 0 * x.1 0 1 ∧
      x.1 0 0 * y.1 1 0 = y.1 0 0 * x.1 1 0 := by
    intro y h
    have h1 : x.1 * y.1 - y.1 * x.1 = 0 := by
      have := congrArg Subtype.val h
      simpa [LieSubalgebra.coe_bracket, Ring.lie_def] using this
    have e : ∀ i j, (x.1 * y.1 - y.1 * x.1) i j = 0 := fun i j => by rw [h1]; rfl
    have e1 := e 0 0
    have e2 := e 0 1
    have e3 := e 1 0
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, tr] at e1 e2 e3
    refine ⟨by linear_combination e1, by linear_combination e2 / 2, by linear_combination -e3 / 2⟩
  have ext0 : ∀ y : sl2, y.1 0 0 = 0 → y.1 0 1 = 0 → y.1 1 0 = 0 → y = 0 := by
    intro y h1 h2 h3
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact h1
    · exact h2
    · exact h3
    · change y.1 1 1 = 0
      rw [tr, h1, neg_zero]
  let ent : Fin 2 → Fin 2 → sl2 →ₗ[ℂ] ℂ := fun i j =>
    { toFun := fun y => y.1 i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  by_cases ha : x.1 0 0 = 0
  · by_cases hb : x.1 0 1 = 0
    · by_cases hc : x.1 1 0 = 0
      · exact absurd (ext0 x ha hb hc) hx
      · refine ⟨ent 1 0, fun y hy h => ?_⟩
        replace h : y.1 1 0 = 0 := h
        obtain ⟨e1, e2, e3⟩ := br y hy
        rw [h, mul_zero] at e1 e3
        exact ext0 y ((mul_eq_zero.1 e3.symm).resolve_right hc) ((mul_eq_zero.1 e1.symm).resolve_right hc) h
    · refine ⟨ent 0 1, fun y hy h => ?_⟩
      replace h : y.1 0 1 = 0 := h
      obtain ⟨e1, e2, e3⟩ := br y hy
      rw [h, zero_mul] at e1
      rw [h, mul_zero] at e2
      exact ext0 y ((mul_eq_zero.1 e2.symm).resolve_right hb) h ((mul_eq_zero.1 e1).resolve_left hb)
  · refine ⟨ent 0 0, fun y hy h => ?_⟩
    replace h : y.1 0 0 = 0 := h
    obtain ⟨e1, e2, e3⟩ := br y hy
    rw [h, zero_mul] at e2 e3
    exact ext0 y h ((mul_eq_zero.1 e2).resolve_left ha) ((mul_eq_zero.1 e3).resolve_left ha)

lemma lines_of_equiv {g : Type} [LieRing g] [LieAlgebra ℂ g] (e : g ≃ₗ⁅ℂ⁆ sl2) : Lines g := by
  intro x hx
  obtain ⟨φ, hφ⟩ := lines_sl2 (e x) (fun h => hx (by simpa using h))
  refine ⟨φ.comp (e.toLinearEquiv : g →ₗ[ℂ] sl2), fun y hy h => ?_⟩
  have h1 : e y = 0 := hφ _ (by rw [← LieEquiv.map_lie, hy]; exact e.toLinearEquiv.map_zero) h
  simpa using h1

lemma nontriv {g : Type} [LieRing g] [LieAlgebra ℂ g] (e : g ≃ₗ⁅ℂ⁆ sl2) : Nontrivial g := by
  have h : Nontrivial sl2 := by
    refine ⟨⟨!![1, 0; 0, -1], ?_⟩, 0, fun h => ?_⟩
    · change Matrix.trace (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) = 0; simp [Matrix.trace_fin_two]
    · have := congrFun (congrFun (congrArg Subtype.val h) 0) 0
      simp at this
  exact e.toLinearEquiv.toEquiv.nontrivial

end Tak

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_11562_c2.main := by
  refine ⟨?_, ?_⟩
  · intro N g _ _ _ h
    apply Tak.eq_pi
    intro i
    rcases h i with ⟨⟨e⟩⟩ | h
    · have := Tak.nontriv e
      exact Tak.eq_lines (Tak.lines_of_equiv e)
    · exact Tak.eq_abelian
  · intro N g _ _ _ h
    exact Tak.eq_pi h

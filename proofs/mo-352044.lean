import OMAStatements.S_mo_352044
import Mathlib

namespace OMA.S_mo_352044.Pf

theorem approx {N : Type} [Fintype N] (z : N → ℝ) (U : Set (N → ℝ)) (hU : IsOpen U)
    (hz : z ∈ U) : ∃ φ : ℝ →ₗ[ℚ] ℝ, (fun j => φ (z j)) ∈ U ∧ ∀ j, ∃ q : ℚ, φ (z j) = q := by
  let V := Submodule.span ℚ (Set.range z)
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range z)
  let b := Module.finBasis ℚ V
  have hmem : ∀ j, z j ∈ V := fun j => Submodule.subset_span ⟨j, rfl⟩
  let c : N → Fin (Module.finrank ℚ V) → ℚ := fun j i => b.equivFun ⟨z j, hmem j⟩ i
  let F : (Fin (Module.finrank ℚ V) → ℝ) → (N → ℝ) := fun q j => ∑ i, (c j i : ℝ) * q i
  have hF : Continuous F := by
    apply continuous_pi; intro j
    apply continuous_finsetSum; intro i _
    exact continuous_const.mul (continuous_apply i)
  have hF0 : F (fun i => ((b i : V) : ℝ)) = z := by
    funext j
    have h := b.sum_equivFun ⟨z j, hmem j⟩
    have h2 := congrArg (fun v : V => (v : ℝ)) h
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    rw [← h2]
    apply Finset.sum_congr rfl
    intro i _
    rw [Rat.smul_def]
  have hW : IsOpen (F ⁻¹' U) := hU.preimage hF
  have hd : DenseRange (Pi.map (fun _ : Fin (Module.finrank ℚ V) => ((↑) : ℚ → ℝ))) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q, hq⟩ := hd.exists_mem_open hW ⟨_, show _ ∈ F ⁻¹' U by rw [Set.mem_preimage, hF0]; exact hz⟩
  let ψ : V →ₗ[ℚ] ℝ := b.constr ℚ (fun i => (q i : ℝ))
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ψ
  have key : ∀ j, φ (z j) = F (Pi.map (fun _ => ((↑) : ℚ → ℝ)) q) j := by
    intro j
    have : φ (z j) = ψ ⟨z j, hmem j⟩ := by rw [← hφ]; rfl
    rw [this, Module.Basis.constr_apply_fintype]
    apply Finset.sum_congr rfl
    intro i _
    rw [Rat.smul_def]; rfl
  refine ⟨φ, ?_, ?_⟩
  · have : (fun j => φ (z j)) = F (Pi.map (fun _ => ((↑) : ℚ → ℝ)) q) := funext key
    rw [this]; exact hq
  · intro j
    refine ⟨∑ i, c j i * q i, ?_⟩
    rw [key]
    push_cast
    rfl

end OMA.S_mo_352044.Pf
namespace OMA.S_mo_352044.Pf
open OMA.S_mo_352044

def mapT {K L : Type*} {n : ℕ} (f : K → L) (T : Tiles K n) : Tiles L n :=
  fun i => (f (T i).1, f (T i).2)

theorem tileW_map {K L : Type*} {n : ℕ} (f : K → L) (T : Tiles K n) (g : Diagram n) (i : Fin n) :
    tileW (mapT f T) g i = f (tileW T g i) := by
  unfold tileW mapT; split_ifs <;> rfl

theorem tileH_map {K L : Type*} {n : ℕ} (f : K → L) (T : Tiles K n) (g : Diagram n) (i : Fin n) :
    tileH (mapT f T) g i = f (tileH T g i) := by
  unfold tileH mapT; split_ifs <;> rfl

theorem rim_map {K L : Type*} [AddCommMonoid K] [AddCommMonoid L] {n : ℕ} (f : K →+ L)
    (T : Tiles K n) (g : Diagram n) : rim (mapT f T) g = f (rim T g) := by
  unfold rim
  rw [map_nsmul, map_add, map_sum, map_sum]
  congr 2
  · apply Finset.sum_congr rfl; intro i _; split_ifs
    · exact tileW_map f T g i
    · simp
  · apply Finset.sum_congr rfl; intro i _; split_ifs
    · exact tileH_map f T g i
    · simp

theorem fits_map {K L : Type*} [AddCommMonoid K] [AddCommMonoid L] [LT K] [LT L] {n : ℕ}
    (f : K →+ L) {T : Tiles K n} {g : Diagram n} {x y : Gap n → K} (h : Fits T g x y)
    (hp : ∀ j, 0 < f (x j) ∧ 0 < f (y j)) : Fits (mapT f T) g (fun j => f (x j)) (fun j => f (y j)) := by
  refine ⟨h.1, hp, fun i => ⟨?_, ?_⟩⟩
  · rw [tileW_map, ← (h.2.2 i).1, map_sum]
  · rw [tileH_map, ← (h.2.2 i).2, map_sum]

theorem fits_nat {n : ℕ} (I : Tiles ℕ n) (g : Diagram n) (x y : Gap n → ℕ)
    (h : Fits (mapT (Nat.cast : ℕ → ℝ) I) g (fun j => (x j : ℝ)) (fun j => (y j : ℝ))) :
    Fits I g x y := by
  refine ⟨h.1, fun j => ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · have h1 : (0:ℝ) < (x j : ℝ) := (h.2.1 j).1
    exact_mod_cast h1
  · have h1 : (0:ℝ) < (y j : ℝ) := (h.2.1 j).2
    exact_mod_cast h1
  · have h1 : ∑ j ∈ cols g i, (x j : ℝ) = ((tileW I g i : ℕ) : ℝ) := by
      rw [← tileW_map (Nat.cast : ℕ → ℝ)]; exact (h.2.2 i).1
    exact_mod_cast h1
  · have h1 : ∑ j ∈ rows g i, (y j : ℝ) = ((tileH I g i : ℕ) : ℝ) := by
      rw [← tileH_map (Nat.cast : ℕ → ℝ)]; exact (h.2.2 i).2
    exact_mod_cast h1

theorem rim_formula {n : ℕ} (T : Tiles ℝ n) (g : Diagram n) (x y : Gap n → ℝ)
    (h : Fits T g x y) : rim T g = 2 * ((∑ j, x j) + (∑ j, y j)) := by
  classical
  have hc := h.1.2
  have A : (∑ i, if (0 : Gap n) ∈ rows g i then tileW T g i else 0) = ∑ j, x j := by
    calc _ = ∑ i, ∑ j, (if j ∈ cols g i ∧ (0 : Gap n) ∈ rows g i then x j else 0) := by
          apply Finset.sum_congr rfl; intro i _
          split_ifs with h0
          · rw [← (h.2.2 i).1]
            simp [h0, Finset.sum_ite_mem]
          · simp [h0]
      _ = ∑ j, ∑ i, (if j ∈ cols g i ∧ (0 : Gap n) ∈ rows g i then x j else 0) := Finset.sum_comm
      _ = ∑ j, x j := by
          apply Finset.sum_congr rfl; intro j _
          obtain ⟨i0, hi0, hu⟩ := hc j 0
          rw [Finset.sum_eq_single i0]
          · rw [if_pos hi0]
          · intro b _ hb; rw [if_neg (fun hb' => hb (hu b hb'))]
          · simp
  have B : (∑ i, if (0 : Gap n) ∈ cols g i then tileH T g i else 0) = ∑ j, y j := by
    calc _ = ∑ i, ∑ j, (if (0 : Gap n) ∈ cols g i ∧ j ∈ rows g i then y j else 0) := by
          apply Finset.sum_congr rfl; intro i _
          split_ifs with h0
          · rw [← (h.2.2 i).2]
            simp [h0, Finset.sum_ite_mem]
          · simp [h0]
      _ = ∑ j, ∑ i, (if (0 : Gap n) ∈ cols g i ∧ j ∈ rows g i then y j else 0) := Finset.sum_comm
      _ = ∑ j, y j := by
          apply Finset.sum_congr rfl; intro j _
          obtain ⟨i0, hi0, hu⟩ := hc 0 j
          rw [Finset.sum_eq_single i0]
          · rw [if_pos hi0]
          · intro b _ hb; rw [if_neg (fun hb' => hb (hu b hb'))]
          · simp
  unfold rim
  rw [A, B, two_nsmul]; ring

theorem rim_code {n : ℕ} (T : Tiles ℚ n) (g : Diagram n) : rim T g = 2 • ∑ i,
    ((if (¬ (g i).1 = true ∧ (0 : Gap n) ∈ rows g i) ∨ ((g i).1 = true ∧ (0 : Gap n) ∈ cols g i)
      then (T i).1 else 0) +
     (if ((g i).1 = true ∧ (0 : Gap n) ∈ rows g i) ∨ (¬ (g i).1 = true ∧ (0 : Gap n) ∈ cols g i)
      then (T i).2 else 0)) := by
  unfold rim
  rw [← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  unfold tileW tileH
  by_cases hb : (g i).1 = true <;> by_cases hr : (0 : Gap n) ∈ rows g i <;>
    by_cases hc : (0 : Gap n) ∈ cols g i <;> simp [hb, hr, hc, add_comm]

theorem prog_le (n : ℕ) : program n ≤ 4 ^ n := by
  classical
  unfold program
  apply Finset.sup_le
  intro C hC
  have hj : joint C := (Finset.mem_filter.mp hC).2
  obtain ⟨T, _, _, hinj⟩ := hj
  let code : Diagram n → Fin n → Prop × Prop := fun g i =>
    ((¬ (g i).1 = true ∧ (0 : Gap n) ∈ rows g i) ∨ ((g i).1 = true ∧ (0 : Gap n) ∈ cols g i),
     ((g i).1 = true ∧ (0 : Gap n) ∈ rows g i) ∨ (¬ (g i).1 = true ∧ (0 : Gap n) ∈ cols g i))
  let codeB : Diagram n → Fin n → Bool × Bool := fun g i => (decide (code g i).1, decide (code g i).2)
  have hinj2 : Set.InjOn codeB C := by
    intro g hg g' hg' he
    apply hinj hg hg'
    rw [rim_code, rim_code]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    have h1 := congrArg (fun f => (f i).1) he
    have h2 := congrArg (fun f => (f i).2) he
    simp only [codeB, decide_eq_decide] at h1 h2
    simp only [code] at h1 h2
    rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  have := Finset.card_le_card_of_injOn codeB (t := Finset.univ) (fun _ _ => Finset.mem_univ _) hinj2
  simpa using this

end OMA.S_mo_352044.Pf
namespace OMA.S_mo_352044.Pf
open OMA.S_mo_352044

theorem lreal {n : ℕ} (T : Tiles ℝ n) (hT : Positive T) (C : Finset (Diagram n))
    (hfit : ∀ g ∈ C, ∃ x y, Fits T g x y) (hinj : Set.InjOn (rim T) C) :
    ∃ I : Tiles ℕ n, Positive I ∧ (∀ g ∈ C, ∃ x y : Gap n → ℕ, Fits I g x y) ∧
      Set.InjOn (rim I) C := by
  classical
  choose xs ys hxy using fun g : C => hfit g.1 g.2
  let zP : ((Fin n ⊕ Fin n) ⊕ ((C × Gap n) ⊕ (C × Gap n))) → ℝ :=
    Sum.elim (Sum.elim (fun i => (T i).1) (fun i => (T i).2))
      (Sum.elim (fun p => xs p.1 p.2) (fun p => ys p.1 p.2))
  let z : ((Fin n ⊕ Fin n) ⊕ ((C × Gap n) ⊕ (C × Gap n))) ⊕ C → ℝ :=
    Sum.elim zP (fun g => rim T g.1)
  let U : Set (((Fin n ⊕ Fin n) ⊕ ((C × Gap n) ⊕ (C × Gap n))) ⊕ C → ℝ) :=
    (⋂ a, {v | 0 < v (Sum.inl a)}) ∩
      ⋂ g : C, ⋂ g' : C, {v | g ≠ g' → v (Sum.inr g) ≠ v (Sum.inr g')}
  have hU : IsOpen U := by
    refine (isOpen_iInter_of_finite fun a => isOpen_lt continuous_const (continuous_apply _)).inter
      (isOpen_iInter_of_finite fun g => isOpen_iInter_of_finite fun g' => ?_)
    by_cases hg : g = g'
    · have : {v : ((Fin n ⊕ Fin n) ⊕ ((C × Gap n) ⊕ (C × Gap n))) ⊕ C → ℝ |
          g ≠ g' → v (Sum.inr g) ≠ v (Sum.inr g')} = Set.univ := by
        ext v; simp [hg]
      rw [this]; exact isOpen_univ
    · have : {v : ((Fin n ⊕ Fin n) ⊕ ((C × Gap n) ⊕ (C × Gap n))) ⊕ C → ℝ |
          g ≠ g' → v (Sum.inr g) ≠ v (Sum.inr g')} = {v | v (Sum.inr g) ≠ v (Sum.inr g')} := by
        ext v; simp [hg]
      rw [this]; exact isOpen_ne_fun (continuous_apply _) (continuous_apply _)
  have hz : z ∈ U := by
    refine ⟨Set.mem_iInter.mpr fun a => ?_, Set.mem_iInter.mpr fun g => Set.mem_iInter.mpr fun g' => ?_⟩
    · rcases a with (i | i) | (p | p)
      · exact (hT i).1
      · exact (hT i).2
      · exact ((hxy p.1).2.1 p.2).1
      · exact ((hxy p.1).2.1 p.2).2
    · intro hne heq
      exact hne (Subtype.ext (hinj g.2 g'.2 heq))
  obtain ⟨φ, hφU, hφq⟩ := approx z U hU hz
  choose q hq using hφq
  let D : ℕ := ∏ a, (q a).den
  have hDpos : 0 < D := Finset.prod_pos (fun a _ => (q a).den_pos)
  let ψ : ℝ →ₗ[ℚ] ℝ := (D : ℚ) • φ
  have hψ : ∀ r, ψ r = (D : ℝ) * φ r := by
    intro r
    simp only [ψ, LinearMap.smul_apply, Rat.smul_def]
    push_cast; rfl
  have hint : ∀ a, ∃ k : ℤ, ψ (z a) = k := by
    intro a
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun a => (q a).den) (Finset.mem_univ a)
    refine ⟨(q a).num * m, ?_⟩
    have h1 : (q a : ℝ) * ((q a).den : ℝ) = ((q a).num : ℝ) := by
      exact_mod_cast Rat.mul_den_eq_num (q a)
    rw [hψ, hq a]
    show ((∏ a, (q a).den : ℕ) : ℝ) * _ = _
    rw [hm]; push_cast
    rw [← h1]; ring
  have hU1 := Set.mem_iInter.mp hφU.1
  have hpos : ∀ a, 0 < ψ (z (Sum.inl a)) := by
    intro a; rw [hψ]; exact mul_pos (by exact_mod_cast hDpos) (hU1 a)
  have hnat : ∀ a, ∃ k : ℕ, ψ (z (Sum.inl a)) = k := by
    intro a
    obtain ⟨k, hk⟩ := hint (Sum.inl a)
    have hk0 : 0 ≤ k := by
      have := hpos a; rw [hk] at this; exact_mod_cast this.le
    refine ⟨k.toNat, ?_⟩
    rw [hk]
    have : ((k.toNat : ℤ) : ℝ) = (k : ℝ) := by rw [Int.toNat_of_nonneg hk0]
    rw [← this]; rfl
  choose k hk using hnat
  let I : Tiles ℕ n := fun i => (k (Sum.inl (Sum.inl i)), k (Sum.inl (Sum.inr i)))
  have hI : mapT (Nat.cast : ℕ → ℝ) I = mapT ψ T := by
    funext i
    simp only [mapT, I]
    rw [← hk, ← hk]; rfl
  have hrim : ∀ g, ((rim I g : ℕ) : ℝ) = ψ (rim T g) := by
    intro g
    have e1 := rim_map (Nat.castAddMonoidHom ℝ) I g
    have e2 := rim_map ψ.toAddMonoidHom T g
    simp only [Nat.coe_castAddMonoidHom, LinearMap.toAddMonoidHom_coe] at e1 e2
    rw [← e1, hI, e2]
  refine ⟨I, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · have := hpos (Sum.inl (Sum.inl i)); rw [hk] at this; exact_mod_cast this
  · have := hpos (Sum.inl (Sum.inr i)); rw [hk] at this; exact_mod_cast this
  · intro g hg
    refine ⟨fun j => k (Sum.inr (Sum.inl (⟨g, hg⟩, j))),
      fun j => k (Sum.inr (Sum.inr (⟨g, hg⟩, j))), ?_⟩
    apply fits_nat
    rw [hI]
    have hf := fits_map ψ.toAddMonoidHom (hxy ⟨g, hg⟩)
      (fun j => ⟨hpos (Sum.inr (Sum.inl (⟨g, hg⟩, j))), hpos (Sum.inr (Sum.inr (⟨g, hg⟩, j)))⟩)
    have ex : (fun j => ((k (Sum.inr (Sum.inl (⟨g, hg⟩, j))) : ℕ) : ℝ)) =
        fun j => ψ.toAddMonoidHom (xs ⟨g, hg⟩ j) := by funext j; rw [← hk]; rfl
    have ey : (fun j => ((k (Sum.inr (Sum.inr (⟨g, hg⟩, j))) : ℕ) : ℝ)) =
        fun j => ψ.toAddMonoidHom (ys ⟨g, hg⟩ j) := by funext j; rw [← hk]; rfl
    rw [ex, ey]
    exact hf
  · intro g hg g' hg' he
    by_contra hne
    have h2 := Set.mem_iInter.mp (Set.mem_iInter.mp hφU.2 ⟨g, hg⟩) ⟨g', hg'⟩
      (fun h => hne (congrArg Subtype.val h))
    apply h2
    have h3 : ((rim I g : ℕ) : ℝ) = ((rim I g' : ℕ) : ℝ) := by rw [he]
    rw [hrim, hrim, hψ, hψ] at h3
    have hD : (D : ℝ) ≠ 0 := by exact_mod_cast hDpos.ne'
    exact mul_left_cancel₀ hD h3

theorem card_le_of {n : ℕ} (T : Tiles ℝ n) (C : Finset (Diagram n))
    (hfit : ∀ g ∈ C, ∃ x y, Fits T g x y) (hinj : Set.InjOn (rim T) C) :
    C.card ≤ (perimeters T).card := by
  classical
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro r hr
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hr
  unfold perimeters
  exact Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfit g hg⟩, rfl⟩

theorem perim_to_C {n : ℕ} (T : Tiles ℝ n) : ∃ C : Finset (Diagram n),
    (∀ g ∈ C, ∃ x y, Fits T g x y) ∧ Set.InjOn (rim T) C ∧ C.card = (perimeters T).card := by
  classical
  have hs : Set.SurjOn (rim T) {g | ∃ x y, Fits T g x y} (perimeters T : Set ℝ) := by
    intro r hr
    unfold perimeters at hr
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr)
    exact ⟨g, (Finset.mem_filter.mp hg).2, rfl⟩
  obtain ⟨u, hu, hinj, himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hs
  refine ⟨u, fun g hg => hu hg, hinj, ?_⟩
  rw [← himg, Finset.card_image_of_injOn hinj]

theorem le_program {n : ℕ} (C : Finset (Diagram n)) (hj : joint C) : C.card ≤ program n := by
  classical
  unfold program
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hj⟩)

theorem real_le_program {n : ℕ} (T : Tiles ℝ n) (hT : Positive T) :
    (perimeters T).card ≤ program n := by
  obtain ⟨C, hfit, hinj, hc⟩ := perim_to_C T
  obtain ⟨I, hIp, hIf, hIi⟩ := lreal T hT C hfit hinj
  rw [← hc]
  apply le_program
  refine ⟨mapT (Nat.cast : ℕ → ℚ) I, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · show (0:ℚ) < ((I i).1 : ℚ); exact_mod_cast (hIp i).1
  · show (0:ℚ) < ((I i).2 : ℚ); exact_mod_cast (hIp i).2
  · intro g hg
    obtain ⟨x, y, hf⟩ := hIf g hg
    exact ⟨_, _, fits_map (Nat.castAddMonoidHom ℚ) hf
      (fun j => ⟨by simpa using (hf.2.1 j).1, by simpa using (hf.2.1 j).2⟩)⟩
  · intro g hg g' hg' he
    have e := rim_map (Nat.castAddMonoidHom ℚ) I g
    have e' := rim_map (Nat.castAddMonoidHom ℚ) I g'
    simp only [Nat.coe_castAddMonoidHom] at e e'
    rw [e, e'] at he
    exact hIi hg hg' (by exact_mod_cast he)

theorem program_attained (n : ℕ) : ∃ I : Tiles ℕ n, Positive I ∧
    program n ≤ (perimeters (integerTiles I)).card := by
  classical
  have hne : ((Finset.univ : Finset (Diagram n)).powerset.filter joint).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩⟩
    refine ⟨fun _ => (1, 1), fun _ => ⟨one_pos, one_pos⟩, by simp, by simp⟩
  obtain ⟨C, hC, hsup⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  have hj : joint C := (Finset.mem_filter.mp hC).2
  obtain ⟨Tq, hTq, hfq, hiq⟩ := hj
  let f : ℚ →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom
  have hfpos : ∀ a : ℚ, 0 < a → 0 < f a := fun a ha => by simpa [f] using ha
  have hfit : ∀ g ∈ C, ∃ x y, Fits (mapT f Tq) g x y := by
    intro g hg
    obtain ⟨x, y, hf⟩ := hfq g hg
    exact ⟨_, _, fits_map f hf (fun j => ⟨hfpos _ (hf.2.1 j).1, hfpos _ (hf.2.1 j).2⟩)⟩
  have hinj : Set.InjOn (rim (mapT f Tq)) C := by
    intro g hg g' hg' he
    rw [rim_map, rim_map] at he
    exact hiq hg hg' (by simpa [f] using he)
  have hpos : Positive (mapT f Tq) := fun i => ⟨hfpos _ (hTq i).1, hfpos _ (hTq i).2⟩
  obtain ⟨I, hIp, hIf, hIi⟩ := lreal _ hpos C hfit hinj
  refine ⟨I, hIp, ?_⟩
  have unfoldI : integerTiles I = mapT (Nat.castAddMonoidHom ℝ) I := rfl
  have hp : program n = C.card := by unfold program; convert hsup
  rw [hp, unfoldI]
  apply card_le_of
  · intro g hg
    obtain ⟨x, y, hf⟩ := hIf g hg
    exact ⟨_, _, fits_map (Nat.castAddMonoidHom ℝ) hf
      (fun j => ⟨by simpa using (hf.2.1 j).1, by simpa using (hf.2.1 j).2⟩)⟩
  · intro g hg g' hg' he
    rw [rim_map, rim_map] at he
    exact hIi hg hg' (by simpa using he)

end OMA.S_mo_352044.Pf

theorem OMA.solution : type_of% @OMA.S_mo_352044.main := by
  intro n _
  obtain ⟨I, hIp, hle⟩ := OMA.S_mo_352044.Pf.program_attained n
  have hpos : OMA.S_mo_352044.Positive (OMA.S_mo_352044.integerTiles I) := fun i =>
    ⟨by show (0:ℝ) < ((I i).1 : ℝ); exact_mod_cast (hIp i).1,
     by show (0:ℝ) < ((I i).2 : ℝ); exact_mod_cast (hIp i).2⟩
  have hge := OMA.S_mo_352044.Pf.real_le_program _ hpos
  refine ⟨fun T g x y h => OMA.S_mo_352044.Pf.rim_formula T g x y h,
    ⟨I, hpos, le_antisymm hge hle, fun T hT => (OMA.S_mo_352044.Pf.real_le_program T hT).trans hle⟩,
    OMA.S_mo_352044.Pf.prog_le n⟩

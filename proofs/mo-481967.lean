import OMAStatements.S_mo_481967
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Subsingleton
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MO481967Proof

open OMA.S_mo_481967
open scoped BigOperators

-- Relate finSum to Finset.sum
private lemma finSum_eq_sum : ∀ {m : Nat} (f : Fin m → Int),
    finSum f = ∑ i : Fin m, f i
  | 0, _ => rfl
  | m + 1, f => by
    rw [finSum, finSum_eq_sum (fun i => f i.castSucc), Fin.sum_univ_castSucc]
    rfl

-- Relate countFin to Finset.card of filter
private lemma countFin_eq_card : ∀ {m : Nat} (P : Fin m → Bool),
    countFin P = (Finset.univ.filter (fun i : Fin m => P i = true)).card
  | 0, _ => rfl
  | m + 1, P => by
    rw [countFin, countFin_eq_card (fun i => P i.castSucc)]
    have hcard : ∀ (f : Fin (m + 1) → Nat),
        ∑ i : Fin (m + 1), f i = (∑ i : Fin m, f i.castSucc) + f (Fin.last m) :=
      fun f => Fin.sum_univ_castSucc f
    have h1 : (Finset.univ.filter (fun i : Fin (m + 1) => P i = true)).card =
        ∑ i : Fin (m + 1), if P i = true then 1 else 0 := by
      simp [Finset.sum_boole]
    have h2 : (Finset.univ.filter (fun i : Fin m => P i.castSucc = true)).card =
        ∑ i : Fin m, if P i.castSucc = true then 1 else 0 := by
      simp [Finset.sum_boole]
    rw [h1, h2, hcard]
    rfl

-- Extend an Int-linear OriRevIsometry T to a ℚ-linear map on (Fin m → ℚ).
private def basisInt {m : Nat} (j : Fin m) : Fin m → Int :=
  fun i => if i = j then 1 else 0

private lemma ori_map_sum {m : Nat} {d : Fin m → Int} (T : OriRevIsometry d)
    {α : Type*} (s : Finset α) (f : α → Fin m → Int) (i : Fin m) :
    T.toFun (fun j => ∑ a ∈ s, f a j) i = ∑ a ∈ s, T.toFun (f a) i := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact congrFun T.map_zero i
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [T.map_add, ih]

private lemma ori_apply_eq_sum {m : Nat} {d : Fin m → Int} (T : OriRevIsometry d)
    (v : Fin m → Int) (i : Fin m) :
    T.toFun v i = ∑ j : Fin m, v j * T.toFun (basisInt j) i := by
  have hv : v = fun k => ∑ j : Fin m, v j * basisInt j k := by
    funext k
    simp [basisInt]
  conv_lhs => rw [hv]
  rw [ori_map_sum T]
  refine Finset.sum_congr rfl fun j _ => T.map_smul (v j) (basisInt j) i

private def extQ {m : Nat} {d : Fin m → Int} (T : OriRevIsometry d) :
    (Fin m → ℚ) →ₗ[ℚ] (Fin m → ℚ) where
  toFun v i := ∑ j : Fin m, v j * (T.toFun (basisInt j) i : ℚ)
  map_add' u v := by
    funext i
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    simp [mul_assoc, Finset.mul_sum]

private lemma extQ_int {m : Nat} {d : Fin m → Int} (T : OriRevIsometry d)
    (v : Fin m → Int) (i : Fin m) :
    extQ T (fun j => (v j : ℚ)) i = (T.toFun v i : ℚ) := by
  simp only [extQ, LinearMap.coe_mk, AddHom.coe_mk]
  rw [ori_apply_eq_sum T v i]
  push_cast
  rfl

-- Clearing denominators for a vector v : Fin m → ℚ.
private lemma exists_denom_mul {m : Nat} (v : Fin m → ℚ) :
    ∃ (D : Nat) (w : Fin m → Int), 0 < D ∧ ∀ j, (D : ℚ) * v j = (w j : ℚ) := by
  let D : Nat := ∏ j : Fin m, (v j).den
  have hD : 0 < D := Finset.prod_pos fun j _ => (v j).pos
  have hdvd : ∀ j : Fin m, (v j).den ∣ D := fun j =>
    Finset.dvd_prod_of_mem (fun k => (v k).den) (Finset.mem_univ j)
  let w : Fin m → Int := fun j => (v j).num * ((D / (v j).den : Nat) : Int)
  refine ⟨D, w, hD, fun j => ?_⟩
  have hden0 : ((v j).den : ℚ) ≠ 0 := by exact_mod_cast (v j).pos.ne'
  have hmul : (D : ℚ) = ((D / (v j).den : Nat) : ℚ) * ((v j).den : ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel (hdvd j)).symm
  rw [hmul, mul_assoc, Rat.den_mul_eq_num]
  simp only [w, Int.cast_mul, Int.cast_natCast]
  ring

private lemma extQ_injective {m : Nat} {d : Fin m → Int} (T : OriRevIsometry d) :
    Function.Injective (extQ T) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨D, w, hD, hDw⟩ := exists_denom_mul v
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hTw : ∀ i, T.toFun w i = 0 := by
    intro i
    have h1 : (T.toFun w i : ℚ) = 0 := by
      rw [← extQ_int T w i]
      have hw : (fun j => (w j : ℚ)) = (D : ℚ) • v := by
        funext j; simp [hDw j]
      rw [hw, map_smul, hv, smul_zero]
      rfl
    exact_mod_cast h1
  have hw0 := T.inj w hTw
  funext j
  have h1 : (D : ℚ) * v j = 0 := by rw [hDw j, hw0 j]; simp
  exact (mul_eq_zero.mp h1).resolve_left hD0

private def quadFormQ {m : Nat} (d : Fin m → Int) (v : Fin m → ℚ) : ℚ :=
  ∑ i : Fin m, (d i : ℚ) * (v i * v i)

private lemma extQ_rev_quad {m : Nat} {d : Fin m → Int} (T : OriRevIsometry d)
    (v : Fin m → ℚ) :
    quadFormQ d (extQ T v) = - quadFormQ d v := by
  obtain ⟨D, w, hD, hDw⟩ := exists_denom_mul v
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hD2 : (D : ℚ) * (D : ℚ) ≠ 0 := mul_ne_zero hD0 hD0
  have hw : (fun j => (w j : ℚ)) = (D : ℚ) • v := by
    funext j; simp [hDw j]
  have hTw : extQ T (fun j => (w j : ℚ)) = (D : ℚ) • extQ T v := by
    rw [hw, map_smul]
  have hscale : ∀ u : Fin m → ℚ, quadFormQ d ((D : ℚ) • u) = ((D : ℚ) * (D : ℚ)) * quadFormQ d u := by
    intro u
    unfold quadFormQ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hint : quadFormQ d (fun j => (T.toFun w j : ℚ)) = - quadFormQ d (fun j => (w j : ℚ)) := by
    have hq := T.rev_quad w
    unfold quadForm at hq
    rw [finSum_eq_sum, finSum_eq_sum] at hq
    have hqQ : ((∑ i : Fin m, d i * (T.toFun w i * T.toFun w i) : Int) : ℚ) =
        -((∑ i : Fin m, d i * (w i * w i) : Int) : ℚ) := by
      exact_mod_cast hq
    unfold quadFormQ
    push_cast at hqQ
    exact hqQ
  have h1 : ((D : ℚ) * (D : ℚ)) * quadFormQ d (extQ T v) =
      ((D : ℚ) * (D : ℚ)) * (- quadFormQ d v) := by
    calc ((D : ℚ) * (D : ℚ)) * quadFormQ d (extQ T v)
        = quadFormQ d ((D : ℚ) • extQ T v) := (hscale _).symm
      _ = quadFormQ d (extQ T (fun j => (w j : ℚ))) := by rw [hTw]
      _ = quadFormQ d (fun j => (T.toFun w j : ℚ)) := by
            congr 1; funext i; exact extQ_int T w i
      _ = - quadFormQ d (fun j => (w j : ℚ)) := hint
      _ = - quadFormQ d ((D : ℚ) • v) := by rw [hw]
      _ = - (((D : ℚ) * (D : ℚ)) * quadFormQ d v) := by rw [hscale]
      _ = ((D : ℚ) * (D : ℚ)) * (- quadFormQ d v) := by ring
  exact mul_left_cancel₀ hD2 h1

-- Coordinate subspace {v : Fin m → ℚ | ∀ i, ¬ P i → v i = 0} has finrank = card {i | P i}.
private def coordSubspace {m : Nat} (P : Fin m → Prop) : Submodule ℚ (Fin m → ℚ) where
  carrier := { v | ∀ i, ¬ P i → v i = 0 }
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' i _ := rfl
  smul_mem' c _ ha i hi := by simp [ha i hi]

private lemma finrank_coordSubspace {m : Nat} (P : Fin m → Prop) [DecidablePred P] :
    Module.finrank ℚ (coordSubspace P) = (Finset.univ.filter P).card := by
  let S := Finset.univ.filter P
  let e : coordSubspace P ≃ₗ[ℚ] (S → ℚ) :=
    { toFun := fun v i => v.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w => ⟨fun i => if hi : i ∈ S then w ⟨i, hi⟩ else 0, by
        intro i hi
        have hnot : i ∉ S := by simp [S, hi]
        simp [hnot]⟩
      left_inv := fun v => by
        ext i
        by_cases hi : i ∈ S
        · simp [hi]
        · have hnot : ¬ P i := by simpa [S] using hi
          simp [hi, v.2 i hnot]
      right_inv := fun w => by
        funext ⟨i, hi⟩
        simp [hi] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

private lemma finrank_add_le_of_inf_eq_bot {m : Nat}
    (U W : Submodule ℚ (Fin m → ℚ)) (h : U ⊓ W = ⊥) :
    Module.finrank ℚ U + Module.finrank ℚ W ≤ m := by
  let f : U × W →ₗ[ℚ] (Fin m → ℚ) := U.subtype.comp (LinearMap.fst ℚ U W) +
    W.subtype.comp (LinearMap.snd ℚ U W)
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, w⟩ huw
    have h1 : u.1 = -w.1 := eq_neg_of_add_eq_zero_left huw
    have huW : u.1 ∈ U ⊓ W := ⟨u.2, by rw [h1]; exact W.neg_mem w.2⟩
    rw [h, Submodule.mem_bot] at huW
    have hw0 : w.1 = 0 := by rw [huW] at h1; exact neg_eq_zero.mp h1.symm
    exact Prod.ext (Subtype.ext huW) (Subtype.ext hw0)
  calc Module.finrank ℚ U + Module.finrank ℚ W
      = Module.finrank ℚ (U × W) := (Module.finrank_prod).symm
    _ ≤ Module.finrank ℚ (Fin m → ℚ) := LinearMap.finrank_le_finrank_of_injective hf
    _ = m := by rw [Module.finrank_pi, Fintype.card_fin]

-- Sylvester inertia obstruction: signature d = 0.
theorem part1 (m : Nat) (d : Fin m → Int) (hT : Nonempty (OriRevIsometry d)) :
    signature d = 0 := by
  rcases hT with ⟨T⟩
  have hle1 : posCount d ≤ negCount d := by
    let Vpos := coordSubspace (fun i : Fin m => 0 < d i)
    let Wnonneg := coordSubspace (fun i : Fin m => ¬ (d i < 0))
    have hdisj : Vpos.map (extQ T) ⊓ Wnonneg = ⊥ := by
      rw [eq_bot_iff]
      intro w ⟨⟨v, hvV, hvw⟩, hwW⟩
      rw [Submodule.mem_bot]
      by_contra hw0
      have hv0 : v ≠ 0 := by
        intro hvz
        rw [hvz, map_zero] at hvw
        exact hw0 hvw.symm
      have hQv_pos : 0 < quadFormQ d v := by
        unfold quadFormQ
        have hex : ∃ i : Fin m, v i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hv0 (funext hall)
        rcases hex with ⟨i₀, hi₀⟩
        have hdi₀ : 0 < d i₀ := by
          by_contra hle
          exact hi₀ (hvV i₀ hle)
        refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
        · by_cases hi : 0 < d i
          · have hdi : (0 : ℚ) < (d i : ℚ) := by exact_mod_cast hi
            exact mul_nonneg hdi.le (mul_self_nonneg (v i))
          · rw [hvV i hi]; simp
        · have hdi : (0 : ℚ) < (d i₀ : ℚ) := by exact_mod_cast hdi₀
          have hv2 : 0 < v i₀ * v i₀ := mul_self_pos.mpr hi₀
          exact mul_pos hdi hv2
      have hQw_neg : quadFormQ d w < 0 := by
        rw [← hvw, extQ_rev_quad]
        linarith
      have hQw_nonneg : 0 ≤ quadFormQ d w := by
        unfold quadFormQ
        refine Finset.sum_nonneg fun i _ => ?_
        by_cases hi : d i < 0
        · rw [hwW i (by simp [hi])]; simp
        · have hdi : (0 : ℚ) ≤ (d i : ℚ) := by exact_mod_cast (show 0 ≤ d i by omega)
          exact mul_nonneg hdi (mul_self_nonneg (w i))
      linarith
    have hle_m : Module.finrank ℚ (Vpos.map (extQ T)) + Module.finrank ℚ Wnonneg ≤ m :=
      finrank_add_le_of_inf_eq_bot _ _ hdisj
    have hmap : Module.finrank ℚ (Vpos.map (extQ T)) = Module.finrank ℚ Vpos := by
      have hr : Vpos.map (extQ T) = LinearMap.range ((extQ T).comp Vpos.subtype) := by
        ext w; simp [LinearMap.mem_range, Submodule.mem_map]
      rw [hr]
      exact (LinearEquiv.ofInjective ((extQ T).comp Vpos.subtype)
        ((extQ_injective T).comp Subtype.val_injective)).finrank_eq.symm
    rw [hmap, finrank_coordSubspace, finrank_coordSubspace] at hle_m
    have hpos : posCount d = (Finset.univ.filter (fun i : Fin m => 0 < d i)).card := by
      unfold posCount; rw [countFin_eq_card]; simp
    have hneg : negCount d = (Finset.univ.filter (fun i : Fin m => d i < 0)).card := by
      unfold negCount; rw [countFin_eq_card]; simp
    have hcomp : (Finset.univ.filter (fun i : Fin m => ¬ (d i < 0))).card +
        (Finset.univ.filter (fun i : Fin m => d i < 0)).card = m := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
      have hunion : Finset.univ.filter (fun i : Fin m => ¬ (d i < 0)) ∪
          Finset.univ.filter (fun i : Fin m => d i < 0) = Finset.univ := by
        ext i; simp; omega
      rw [hunion, Finset.card_fin]
    omega
  have hle2 : negCount d ≤ posCount d := by
    let Vneg := coordSubspace (fun i : Fin m => d i < 0)
    let Wnonpos := coordSubspace (fun i : Fin m => ¬ (0 < d i))
    have hdisj : Vneg.map (extQ T) ⊓ Wnonpos = ⊥ := by
      rw [eq_bot_iff]
      intro w ⟨⟨v, hvV, hvw⟩, hwW⟩
      rw [Submodule.mem_bot]
      by_contra hw0
      have hv0 : v ≠ 0 := by
        intro hvz
        rw [hvz, map_zero] at hvw
        exact hw0 hvw.symm
      have hQv_neg : quadFormQ d v < 0 := by
        unfold quadFormQ
        have hex : ∃ i : Fin m, v i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hv0 (funext hall)
        rcases hex with ⟨i₀, hi₀⟩
        have hdi₀ : d i₀ < 0 := by
          by_contra hge
          exact hi₀ (hvV i₀ hge)
        have hpos_neg : 0 < ∑ i : Fin m, -(d i : ℚ) * (v i * v i) := by
          refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
          · by_cases hi : d i < 0
            · have hdi : (0 : ℚ) < -(d i : ℚ) := by
                have : (d i : ℚ) < 0 := by exact_mod_cast hi
                linarith
              exact mul_nonneg hdi.le (mul_self_nonneg (v i))
            · rw [hvV i hi]; simp
          · have hdi : (0 : ℚ) < -(d i₀ : ℚ) := by
              have : (d i₀ : ℚ) < 0 := by exact_mod_cast hdi₀
              linarith
            have hv2 : 0 < v i₀ * v i₀ := mul_self_pos.mpr hi₀
            exact mul_pos hdi hv2
        have hsum_neg : ∑ i : Fin m, -(d i : ℚ) * (v i * v i) =
            - ∑ i : Fin m, (d i : ℚ) * (v i * v i) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        linarith
      have hQw_pos : 0 < quadFormQ d w := by
        rw [← hvw, extQ_rev_quad]
        linarith
      have hQw_nonpos : quadFormQ d w ≤ 0 := by
        unfold quadFormQ
        refine Finset.sum_nonpos fun i _ => ?_
        by_cases hi : 0 < d i
        · rw [hwW i (by simp [hi])]; simp
        · have hdi : (d i : ℚ) ≤ 0 := by exact_mod_cast (show d i ≤ 0 by omega)
          exact mul_nonpos_of_nonpos_of_nonneg hdi (mul_self_nonneg (w i))
      linarith
    have hle_m : Module.finrank ℚ (Vneg.map (extQ T)) + Module.finrank ℚ Wnonpos ≤ m :=
      finrank_add_le_of_inf_eq_bot _ _ hdisj
    have hmap : Module.finrank ℚ (Vneg.map (extQ T)) = Module.finrank ℚ Vneg := by
      have hr : Vneg.map (extQ T) = LinearMap.range ((extQ T).comp Vneg.subtype) := by
        ext w; simp [LinearMap.mem_range, Submodule.mem_map]
      rw [hr]
      exact (LinearEquiv.ofInjective ((extQ T).comp Vneg.subtype)
        ((extQ_injective T).comp Subtype.val_injective)).finrank_eq.symm
    rw [hmap, finrank_coordSubspace, finrank_coordSubspace] at hle_m
    have hpos : posCount d = (Finset.univ.filter (fun i : Fin m => 0 < d i)).card := by
      unfold posCount; rw [countFin_eq_card]; simp
    have hneg : negCount d = (Finset.univ.filter (fun i : Fin m => d i < 0)).card := by
      unfold negCount; rw [countFin_eq_card]; simp
    have hcomp : (Finset.univ.filter (fun i : Fin m => ¬ (0 < d i))).card +
        (Finset.univ.filter (fun i : Fin m => 0 < d i)).card = m := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
      have hunion : Finset.univ.filter (fun i : Fin m => ¬ (0 < d i)) ∪
          Finset.univ.filter (fun i : Fin m => 0 < d i) = Finset.univ := by
        ext i; simp; omega
      rw [hunion, Finset.card_fin]
    omega
  unfold signature
  omega

-- Part 2: Commensurability and non-orientable orbifolds.
private lemma part2_nonori (M : Manifold8Data) (h : IsCommensurableWithNonOrientable M) :
    M.sig = 0 ∧ M.p1sq = 0 ∧ M.p2 = 0 := by
  rcases h with ⟨M', d, ⟨hd, hp1, hp2, hsig⟩, hrev⟩
  have hd0 : (d : Int) ≠ 0 := by omega
  have hM'sig : M'.sig = 0 := by
    have h1 : M'.sig = -M'.sig := congrArg Manifold8Data.sig hrev
    omega
  have hM'p1 : M'.p1sq = 0 := by
    have h1 : M'.p1sq = -M'.p1sq := congrArg Manifold8Data.p1sq hrev
    omega
  have hM'p2 : M'.p2 = 0 := by
    have h1 : M'.p2 = -M'.p2 := congrArg Manifold8Data.p2 hrev
    omega
  refine ⟨(mul_eq_zero.mp (hsig.symm.trans hM'sig)).resolve_left hd0,
    (mul_eq_zero.mp (hp1.symm.trans hM'p1)).resolve_left hd0,
    (mul_eq_zero.mp (hp2.symm.trans hM'p2)).resolve_left hd0⟩

theorem main_proof : type_of% @OMA.S_mo_481967.main := by
  refine ⟨part1, ⟨?_, part2_nonori⟩, ⟨?_, ?_⟩⟩
  · intro M₁ M₂ ⟨M', d₁, d₂, ⟨hd₁, hp1₁, hp2₁, hsig₁⟩, ⟨hd₂, hp1₂, hp2₂, hsig₂⟩⟩
    have h1 : (d₁ : Int) ≠ 0 := by omega
    have h2 : (d₂ : Int) ≠ 0 := by omega
    refine ⟨?_, ?_, ?_⟩
    · constructor <;> intro h
      · have h0 : (d₂ : Int) * M₂.sig = 0 := by rw [← hsig₂, hsig₁, h, mul_zero]
        exact (mul_eq_zero.mp h0).resolve_left h2
      · have h0 : (d₁ : Int) * M₁.sig = 0 := by rw [← hsig₁, hsig₂, h, mul_zero]
        exact (mul_eq_zero.mp h0).resolve_left h1
    · constructor <;> intro h
      · have h0 : (d₂ : Int) * M₂.p1sq = 0 := by rw [← hp1₂, hp1₁, h, mul_zero]
        exact (mul_eq_zero.mp h0).resolve_left h2
      · have h0 : (d₁ : Int) * M₁.p1sq = 0 := by rw [← hp1₁, hp1₂, h, mul_zero]
        exact (mul_eq_zero.mp h0).resolve_left h1
    · constructor <;> intro h
      · have h0 : (d₂ : Int) * M₂.p2 = 0 := by rw [← hp2₂, hp2₁, h, mul_zero]
        exact (mul_eq_zero.mp h0).resolve_left h2
      · have h0 : (d₁ : Int) * M₁.p2 = 0 := by rw [← hp2₁, hp2₂, h, mul_zero]
        exact (mul_eq_zero.mp h0).resolve_left h1
  · dsimp only
    refine ⟨by decide, by decide, by decide, fun h => ?_⟩
    have hp2 := (part2_nonori _ h).2.2
    exact absurd hp2 (by decide)
  · intro M _ hp2 h
    exact hp2 (part2_nonori M h).2.2

end MO481967Proof

theorem OMA.solution : type_of% @OMA.S_mo_481967.main := MO481967Proof.main_proof

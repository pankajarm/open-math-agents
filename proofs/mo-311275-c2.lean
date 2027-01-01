import OMAStatements.S_mo_311275_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

open OMA.S_mo_311275_c2
variable {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
variable (N : Size X) (M : Size Y) (T : X →ₗ[ℝ] Y)

private theorem upper {a : ℝ} (ha : 0 < a) (y : Y) (x : X) :
    gauge N M T a y ≤ N.n x + a * M.n (y - T x) := by
  apply csInf_le _ (Set.mem_range_self x)
  refine ⟨0,?_⟩
  rintro _ ⟨z,rfl⟩
  exact add_nonneg (N.pos _) (mul_nonneg ha.le (M.pos _))

private theorem lower {a b : ℝ} {y : Y}
    (h : ∀ x, b ≤ N.n x + a * M.n (y - T x)) : b ≤ gauge N M T a y := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  exact h x

set_option maxHeartbeats 800000 in
private theorem semi {a : ℝ} (ha : 0 < a) : boundedSemi M (gauge N M T a) := by
  refine ⟨fun y => lower N M T (fun x => add_nonneg (N.pos x) (mul_nonneg ha.le (M.pos _))),
    ?_,?_,a,?_⟩
  · intro y z
    rw [← sub_le_iff_le_add]
    apply lower
    intro x
    rw [sub_le_iff_le_add, add_comm (_ + _) (gauge N M T a z), ← sub_le_iff_le_add]
    apply lower
    intro w
    have e : y+z-T (x+w) = (y-T x)+(z-T w) := by rw [map_add]; abel
    have h := upper N M T ha (y+z) (x+w)
    rw [e] at h
    linarith only [h,N.add x w,mul_le_mul_of_nonneg_left (M.add (y-T x) (z-T w)) ha.le]
  · intro c y
    by_cases hc : c = 0
    · simpa [hc,N.zero,M.zero] using upper N M T ha (0 : Y) (0 : X)
    rw [mul_comm, ← div_le_iff₀ (abs_pos.mpr hc)]
    apply lower
    intro x
    rw [div_le_iff₀ (abs_pos.mpr hc)]
    have h := upper N M T ha (c • y) (c • x)
    rw [map_smul,← smul_sub,N.scale,M.scale] at h
    exact h.trans_eq (by ring)
  · intro y
    simpa [N.zero] using upper N M T ha y 0

private theorem correction {C B : ℝ} (hC : 0 ≤ C) (hB : C < B)
    (h : ∀ a > 0, ∀ y, gauge N M T a y ≤ C * M.n y) :
    ∀ y, ∃ x, N.n x + 2 * (B * M.n (y-T x)) ≤ B * M.n y := by
  intro y
  rcases (M.pos y).eq_or_lt with hz|hy
  · exact ⟨0, by simp [N.zero,← hz]⟩
  have ha : 0 < 2 * B := by linarith
  have hl := (h _ ha y).trans_lt (mul_lt_mul_of_pos_right hB hy)
  obtain ⟨z,⟨x,rfl⟩,hx⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hl
  exact ⟨x,by simpa [mul_assoc] using hx.le⟩

set_option maxHeartbeats 1200000 in
private theorem approx (hc : complete N) {K B : ℝ} (hk : 0 ≤ K)
    (ht : ∀ x, M.n (T x) ≤ K * N.n x) (hb : 0 < B)
    (f : Y → X) (hf : ∀ y, N.n (f y) + 2 * (B * M.n (y-T (f y))) ≤ B * M.n y)
    (y : Y) : ∃ x, T x = y ∧ N.n x ≤ B * M.n y := by
  let u : ℕ → X := Nat.rec 0 (fun _ x => x + f (y - T x))
  let s := fun i => B * M.n (y - T (u i))
  have hs : ∀ i, 0 ≤ s i := fun i => mul_nonneg hb.le (M.pos _)
  have step : ∀ i, N.n (u (i+1)-u i) + 2*s (i+1) ≤ s i := by
    intro i
    have e : u (i+1) = u i + f (y-T (u i)) := rfl
    unfold s
    rw [e,add_sub_cancel_left,map_add,← sub_sub]
    exact hf _
  obtain ⟨x,hx⟩ := hc u s hs step
  refine ⟨x,?_,by simpa [u,s] using hx 0⟩
  have low : BddBelow (Set.range s) := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,rfl⟩
    exact hs i
  have inf : sInf (Set.range s) ≤ 0 := by
    have dbl : 2 * sInf (Set.range s) ≤ sInf (Set.range s) := by
      apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨i,rfl⟩
      linarith only [csInf_le low (Set.mem_range_self (i+1)),step i,N.pos (u (i+1)-u i)]
    linarith
  have denom : 0 < 1+B*K := by linarith [mul_nonneg hb.le hk]
  have lim : B*M.n (y-T x)/(1+B*K) ≤ sInf (Set.range s) := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨i,rfl⟩
    rw [div_le_iff₀ denom]
    have est := (ht (x-u i)).trans (mul_le_mul_of_nonneg_left (hx i) hk)
    rw [map_sub] at est
    have e : y-T x = (y-T (u i)) + (-1 : ℝ) • (T x-T (u i)) := by rw [neg_smul,one_smul]; abel
    have tmp := M.add (y-T (u i)) ((-1 : ℝ) • (T x-T (u i)))
    rw [← e,M.scale,abs_neg,abs_one,one_mul] at tmp
    have w := mul_le_mul_of_nonneg_left (tmp.trans (add_le_add_right est _)) hb.le
    rw [mul_add] at w
    change B * M.n (y-T x) ≤ s i + B * (K * s i) at w
    linarith only [w]
  have hn : M.n (y-T x) = 0 := by
    apply le_antisymm _ (M.pos _)
    have hz := (div_le_iff₀ denom).mp (lim.trans inf)
    exact le_of_mul_le_mul_left (by simpa using hz : B*M.n (y-T x) ≤ B*0) hb
  exact (sub_eq_zero.mp (M.sep _ hn)).symm

theorem OMA.solution : type_of% @OMA.S_mo_311275_c2.main := by
  intro X Y _ _ _ _ N M T hc hU hT hL
  obtain ⟨K,hk,ht⟩ := hL
  have family : ∀ a > 0, boundedSemi M (gauge N M T a) := fun _ ha => semi N M T ha
  have pointwise : ∀ y, ∃ D, ∀ a > 0, gauge N M T a y ≤ D := by
    intro y
    obtain ⟨x,rfl⟩ := hT.2 y
    exact ⟨N.n x, fun a ha => by simpa [M.zero] using upper N M T ha (T x) x⟩
  have bound : ∀ C : ℝ, 0 ≤ C → (∀ a > 0, ∀ y, gauge N M T a y ≤ C * M.n y) →
      ∀ x, N.n x ≤ C * M.n (T x) := by
    intro C hC h x
    rcases (M.pos (T x)).eq_or_lt with hz|hy
    · have hx : x = 0 := hT.1 (by rw [M.sep _ hz.symm,map_zero])
      simp [hx,N.zero,M.zero]
    apply (div_le_iff₀ hy).mp
    apply le_of_forall_gt_imp_ge_of_dense
    intro B hB
    choose f hf using correction N M T hC hB h
    obtain ⟨z,he,hz⟩ := approx N M T hc hk ht (hC.trans_lt hB) f hf (T x)
    rw [hT.1 he] at hz
    exact (div_le_iff₀ hy).mpr hz
  obtain ⟨C,hC,h⟩ := hU _ family pointwise
  exact ⟨family,pointwise,bound,C,hC,bound _ hC h⟩

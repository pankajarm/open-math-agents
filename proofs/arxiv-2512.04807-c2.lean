import OMAStatements.S_arxiv_2512_04807_c2
open OMA.S_arxiv_2512_04807_c2 Finset
namespace SpeedBound
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {V S : Finset Site} {x y : Site} {m η : K}

private lemma rearrange (U V : Finset Site) (g : Finset Site → Site → Site → K) :
    (∑ C ∈ U.powerset, ∑ x ∈ V, ∑ y ∈ V, g C x y) =
      ∑ x ∈ V, ∑ y ∈ V, ∑ C ∈ U.powerset, g C x y := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private lemma square (h : S ∈ V.powerset) (f : Site → K) (m : K) :
    (∑ C ∈ V.powerset, discrepancy V S C f m ^ 2) =
      ∑ x ∈ V, ∑ y ∈ V,
        f x * f y * (joined S x y * (degree S x - m) * (degree S y - m)) := by
  classical
  simp only [discrepancy, pow_two, sum_mul_sum]
  rw [rearrange]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have hx : cluster S x ∈ V.powerset :=
    mem_powerset.mpr (Subset.trans (filter_subset _ _) (mem_powerset.mp h))
  by_cases ax : x ∈ S
  · simp only [joined,ax,true_and,ite_mul,zero_mul,sum_ite_eq,if_pos hx]
    by_cases ay : y ∈ S
    · by_cases he : cluster S x = cluster S y
      · simp [ay,he]; ring
      · simp [ay,he,Ne.symm he]
    · simp [ay]
  · simp [joined,ax]

private lemma centered (S : Finset Site) (x : Site) (lo : 0 ≤ m) (hi : m ≤ 6) :
    |degree S x - m| ≤ 6 := by
  have l : (0 : K) ≤ degree S x :=
    sum_nonneg fun i _ => by unfold mark; split <;> simp
  have u : degree S x ≤ (6 : K) := calc
    _ ≤ ∑ _i : Fin 6, (1 : K) := sum_le_sum fun i _ => by unfold mark; split <;> simp
    _ = 6 := by simp
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma near (V : Finset Site) (x y : Site) (lo : 0 ≤ m) (hi : m ≤ 6) :
    |∑ S ∈ V.powerset, joined S x y * (degree S x - m) * (degree S y - m)| ≤
      36 * pairs V x y := by
  unfold pairs
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ => ?_)
  unfold joined
  split
  · rw [one_mul,mul_one,abs_mul]
    have b := mul_le_mul (centered S x lo hi) (centered S y lo hi)
      (abs_nonneg _) (show (0:K) ≤ 6 by norm_num)
    linarith only [b]
  · simp

private lemma far (lo : 0 ≤ m) (hi : m ≤ 6) (h : localInput V x y m η) :
    |∑ S ∈ V.powerset, joined S x y * (degree S x - m) * (degree S y - m)| ≤
      12 * η * pairs V x y := by
  let g (S : Finset Site) := joined S x y * (degree S x - m)
  have h1 : |∑ S ∈ V.powerset, g S * degree S y| ≤ 6 * (η * pairs V x y) := by
    simp only [show ∀ S, g S * degree S y = ∑ i : Fin 6, g S * mark S y i
      from fun S => mul_sum _ _ _]
    rw [sum_comm]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact (sum_le_sum (fun i _ => h.2 i)).trans_eq (by simp)
  have h2 : |(∑ S ∈ V.powerset, g S)*m| ≤ η * pairs V x y * 6 := by
    rw [abs_mul,abs_of_nonneg lo]
    exact mul_le_mul h.1 hi lo ((abs_nonneg _).trans h.1)
  change |∑ S ∈ V.powerset, g S * (degree S y - m)| ≤ _
  simp only [mul_sub,sum_sub_distrib,← sum_mul]
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
end SpeedBound

open SpeedBound in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_04807_c2.main := by
  intro K _ _ _ V f m η sel lo hi _ hf input
  constructor
  · intro S _ x hx dx
    constructor
    · unfold step
      simp only [div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ dx
    · intro y hy dy i j hi' hj'
      unfold step
      rw [mul_div_cancel₀ _ dx, mul_div_cancel₀ _ dy]
      simp [mark,hi',hj',hx,hy]
  rw [sum_congr (s₁ := V.powerset) rfl (fun _ h => square h f m), rearrange]
  refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
  rw [← mul_sum]
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  have hxy : |f x * f y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (hf x hx) (hf y hy) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) hxy)
  split
  · exact far lo hi (input x hx y hy ‹_›)
  · exact near V x y lo hi

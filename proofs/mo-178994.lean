import OMAStatements.S_mo_178994
import Mathlib

namespace OMA.P265

open OMA.S_mo_178994

theorem lin_comb {n d : ℕ} (X : Fin n → Point d) (w : Fin n → ℝ) (z : Point d)
    (hz : ∀ j, ∑ i, w i * X i j = z j) (u : Point d) :
    linear u z = ∑ i, w i * linear u (X i) := by
  unfold linear
  simp_rw [← hz, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem mem_hull_self {n d : ℕ} (X : Fin n → Point d) (i : Fin n) : X i ∈ hull X := by
  refine ⟨fun k => if k = i then 1 else 0, fun k => by dsimp only; split_ifs <;> norm_num, by simp,
    fun j => by simp [ite_mul]⟩

theorem support {n d : ℕ} {X : Fin n → Point d} {u : Point d} {b : ℝ}
    (hle : ∀ i, linear u (X i) ≤ b) {w : Fin n → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (heq : ∑ i, w i * linear u (X i) = b) :
    ∀ i, w i ≠ 0 → linear u (X i) = b := by
  have h2 : ∑ i, w i * linear u (X i) = ∑ i, w i * b := by
    rw [heq, ← Finset.sum_mul, hw1, one_mul]
  rw [Finset.sum_eq_sum_iff_of_le (fun i _ => mul_le_mul_of_nonneg_left (hle i) (hw0 i))] at h2
  intro i hi
  exact mul_left_cancel₀ hi (h2 i (Finset.mem_univ _))

theorem hull_le {n d : ℕ} {X : Fin n → Point d} {u : Point d} {b : ℝ}
    (hle : ∀ i, linear u (X i) ≤ b) {z : Point d} (hz : z ∈ hull X) : linear u z ≤ b := by
  obtain ⟨w, hw0, hw1, hwz⟩ := hz
  rw [lin_comb X w z hwz u]
  calc ∑ i, w i * linear u (X i) ≤ ∑ i, w i * b :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hle i) (hw0 i))
    _ = b := by rw [← Finset.sum_mul, hw1, one_mul]

theorem face_pre {n d : ℕ} (X : Fin n → Point d) (F : Set (Point d)) (hF : F ∈ faces X) :
    {i | X i ∈ F} ∈ patterns X := by
  obtain ⟨u, b, hb, rfl⟩ := hF
  refine ⟨u, b, fun i => hb _ (mem_hull_self X i), fun i => ?_⟩
  simp [mem_hull_self X i]

theorem pre_le {n d : ℕ} (X : Fin n → Point d) (F G : Set (Point d)) (hF : F ∈ faces X)
    (hG : G ∈ faces X) (h : {i | X i ∈ F} ⊆ {i | X i ∈ G}) : F ⊆ G := by
  obtain ⟨u, b, hb, rfl⟩ := hF
  obtain ⟨u', b', hb', rfl⟩ := hG
  rintro z ⟨hz, hzb⟩
  refine ⟨hz, ?_⟩
  obtain ⟨w, hw0, hw1, hwz⟩ := hz
  have hle : ∀ i, linear u (X i) ≤ b := fun i => hb _ (mem_hull_self X i)
  rw [lin_comb X w z hwz u] at hzb
  have hs := support hle hw0 hw1 hzb
  rw [lin_comb X w z hwz u']
  calc ∑ i, w i * linear u' (X i) = ∑ i, w i * b' := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hwi : w i = 0
        · simp [hwi]
        · have : X i ∈ {z ∈ hull X | linear u z = b} := ⟨mem_hull_self X i, hs i hwi⟩
          have h2 := h this
          rw [h2.2]
    _ = b' := by rw [← Finset.sum_mul, hw1, one_mul]

noncomputable def faceIso {n d : ℕ} (X : Fin n → Point d) : ↥(faces X) ≃o ↥(patterns X) := by
  let f : ↥(faces X) → ↥(patterns X) := fun F => ⟨{i | X i ∈ F.1}, face_pre X F.1 F.2⟩
  let e : ↥(faces X) ↪o ↥(patterns X) := OrderEmbedding.ofMapLEIff f (by
    intro F G
    constructor
    · intro h
      exact pre_le X F.1 G.1 F.2 G.2 h
    · intro h i hi
      exact h hi)
  refine RelIso.ofSurjective e ?_
  rintro ⟨T, u, b, hle, hT⟩
  refine ⟨⟨{z ∈ hull X | linear u z = b}, u, b, fun z hz => hull_le hle hz, rfl⟩, ?_⟩
  apply Subtype.ext
  ext i
  show X i ∈ {z ∈ hull X | linear u z = b} ↔ i ∈ T
  rw [hT i]
  simp [mem_hull_self X i]

end OMA.P265

open OMA.S_mo_178994 OMA.P265 in
theorem OMA.solution : type_of% @OMA.S_mo_178994.main := by
  intro P _ n d
  constructor
  · rintro ⟨X, hinj, hv, ⟨e⟩⟩
    refine ⟨X, fun i => ?_, ⟨e.trans (faceIso X)⟩⟩
    obtain ⟨u, b, hle, hF⟩ := hv i
    refine ⟨u, b, fun k => hle _ (mem_hull_self X k), fun k => ?_⟩
    have h1 : X k ∈ ({X i} : Set (Point d)) ↔ X k ∈ {z ∈ hull X | linear u z = b} := by
      rw [hF]
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, hinj.eq_iff] at h1
    rw [Set.mem_singleton_iff, h1]
    simp [mem_hull_self X k]
  · rintro ⟨X, hp, ⟨e⟩⟩
    refine ⟨X, ?_, fun i => ?_, ⟨e.trans (faceIso X).symm⟩⟩
    · intro i j hij
      obtain ⟨u, b, hle, hT⟩ := hp i
      have hi : linear u (X i) = b := (hT i).mp rfl
      have hj : j ∈ ({i} : Set (Fin n)) := (hT j).mpr (hij ▸ hi)
      exact (Set.mem_singleton_iff.mp hj).symm
    · obtain ⟨u, b, hle, hT⟩ := hp i
      refine ⟨u, b, fun z hz => hull_le hle hz, ?_⟩
      ext z
      constructor
      · rintro rfl
        exact ⟨mem_hull_self X i, (hT i).mp rfl⟩
      · rintro ⟨⟨w, hw0, hw1, hwz⟩, hzb⟩
        rw [lin_comb X w z hwz u] at hzb
        have hs := support hle hw0 hw1 hzb
        have hz0 : ∀ k, k ≠ i → w k = 0 := by
          intro k hk
          by_contra hne
          exact hk (Set.mem_singleton_iff.mp ((hT k).mpr (hs k hne)))
        have hwi : w i = 1 := by
          rw [← hw1, Finset.sum_eq_single i (fun k _ hk => hz0 k hk) (by simp)]
        show z = X i
        funext j
        rw [← hwz j, Finset.sum_eq_single i (fun k _ hk => by rw [hz0 k hk, zero_mul])
          (by simp), hwi, one_mul]

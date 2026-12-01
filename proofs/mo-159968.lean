import OMAStatements.S_mo_159968
import Mathlib

namespace OMA.P159968
open OMA.S_mo_159968

noncomputable def pp : Fin 5 → Point := ![(1, 7), (10, 2), (9, 11), (11, 7), (4, 1)]

lemma sqb (k lo hi : ℝ) (h0 : 0 ≤ lo) (h1 : lo ^ 2 < k) (h3 : 0 < hi) (h2 : k < hi ^ 2) :
    lo < Real.sqrt k ∧ Real.sqrt k < hi :=
  ⟨(Real.lt_sqrt h0).2 h1, (Real.sqrt_lt' h3).2 h2⟩

def TT0 : Family 5 := {{1, 2, 3}, {1, 2, 3, 4}, {0, 1, 2, 3, 4}}
def TT1 : Family 5 := {{1, 4}, {0, 2, 3}, {0, 1, 2, 3, 4}}
def TT2 : Family 5 := {{1, 4}, {0, 1, 4}, {0, 1, 2, 3, 4}}
def TT3 : Family 5 := {{1, 4}, {1, 2, 3, 4}, {0, 1, 2, 3, 4}}
def TT4 : Family 5 := {{1, 2, 3}, {0, 4}, {0, 1, 2, 3, 4}}
lemma d0 : euclid (pp 0) (pp 0) = 0 := by simp [euclid]
lemma e01 : 10.2956 < euclid (pp 0) (pp 1) ∧ euclid (pp 0) (pp 1) < 10.2957 := by
  have : euclid (pp 0) (pp 1) = Real.sqrt 106 := by simp [euclid, pp]; norm_num
  rw [this]; apply sqb <;> norm_num
lemma e02 : 8.9442 < euclid (pp 0) (pp 2) ∧ euclid (pp 0) (pp 2) < 8.9443 := by
  have : euclid (pp 0) (pp 2) = Real.sqrt 80 := by simp [euclid, pp]; norm_num
  rw [this]; apply sqb <;> norm_num
lemma e03 : 9.9999 < euclid (pp 0) (pp 3) ∧ euclid (pp 0) (pp 3) < 10.0001 := by
  have : euclid (pp 0) (pp 3) = Real.sqrt 100 := by simp [euclid, pp]; norm_num
  rw [this]; apply sqb <;> norm_num
lemma e04 : 6.7082 < euclid (pp 0) (pp 4) ∧ euclid (pp 0) (pp 4) < 6.7083 := by
  have : euclid (pp 0) (pp 4) = Real.sqrt 45 := by simp [euclid, pp]; norm_num
  rw [this]; apply sqb <;> norm_num
lemma e10 : 10.2956 < euclid (pp 1) (pp 0) ∧ euclid (pp 1) (pp 0) < 10.2957 := by
  have : euclid (pp 1) (pp 0) = Real.sqrt 106 := by simp [euclid, pp]; norm_num
  rw [this]; apply sqb <;> norm_num
lemma d1 : euclid (pp 1) (pp 1) = 0 := by simp [euclid]
lemma e12 : 9.0553 < euclid (pp 1) (pp 2) ∧ euclid (pp 1) (pp 2) < 9.0554 := by
  have : euclid (pp 1) (pp 2) = Real.sqrt 82 := by simp [euclid, pp]; norm_num
  rw [this]; apply sqb <;> norm_num
lemma e13 : 5.099 < euclid (pp 1) (pp 3) ∧ euclid (pp 1) (pp 3) < 5.0991 := by
  have : euclid (pp 1) (pp 3) = Real.sqrt 26 := by simp [euclid, pp]; norm_num
  rw [this]; apply sqb <;> norm_num
lemma e14 : 6.0827 < euclid (pp 1) (pp 4) ∧ euclid (pp 1) (pp 4) < 6.0828 := by
  have : euclid (pp 1) (pp 4) = Real.sqrt 37 := by simp [euclid, pp]; norm_num
  rw [this]; apply sqb <;> norm_num
lemma e20 : 8.9442 < euclid (pp 2) (pp 0) ∧ euclid (pp 2) (pp 0) < 8.9443 := by
  have : euclid (pp 2) (pp 0) = Real.sqrt 80 := by simp [euclid, pp]; norm_num
  rw [this]; apply sqb <;> norm_num
lemma e21 : 9.0553 < euclid (pp 2) (pp 1) ∧ euclid (pp 2) (pp 1) < 9.0554 := by
  have : euclid (pp 2) (pp 1) = Real.sqrt 82 := by simp [euclid, pp]; norm_num
  rw [this]; apply sqb <;> norm_num
lemma d2 : euclid (pp 2) (pp 2) = 0 := by simp [euclid]
lemma e23 : 4.4721 < euclid (pp 2) (pp 3) ∧ euclid (pp 2) (pp 3) < 4.4722 := by
  have : euclid (pp 2) (pp 3) = Real.sqrt 20 := by simp [euclid, pp]; norm_num
  rw [this]; apply sqb <;> norm_num
lemma e24 : 11.1803 < euclid (pp 2) (pp 4) ∧ euclid (pp 2) (pp 4) < 11.1804 := by
  have : euclid (pp 2) (pp 4) = Real.sqrt 125 := by simp [euclid, pp]; norm_num
  rw [this]; apply sqb <;> norm_num
lemma e30 : 9.9999 < euclid (pp 3) (pp 0) ∧ euclid (pp 3) (pp 0) < 10.0001 := by
  have : euclid (pp 3) (pp 0) = Real.sqrt 100 := by simp [euclid, pp]; norm_num
  rw [this]; apply sqb <;> norm_num
lemma e31 : 5.099 < euclid (pp 3) (pp 1) ∧ euclid (pp 3) (pp 1) < 5.0991 := by
  have : euclid (pp 3) (pp 1) = Real.sqrt 26 := by simp [euclid, pp]; norm_num
  rw [this]; apply sqb <;> norm_num
lemma e32 : 4.4721 < euclid (pp 3) (pp 2) ∧ euclid (pp 3) (pp 2) < 4.4722 := by
  have : euclid (pp 3) (pp 2) = Real.sqrt 20 := by simp [euclid, pp]; norm_num
  rw [this]; apply sqb <;> norm_num
lemma d3 : euclid (pp 3) (pp 3) = 0 := by simp [euclid]
lemma e34 : 9.2195 < euclid (pp 3) (pp 4) ∧ euclid (pp 3) (pp 4) < 9.2196 := by
  have : euclid (pp 3) (pp 4) = Real.sqrt 85 := by simp [euclid, pp]; norm_num
  rw [this]; apply sqb <;> norm_num
lemma e40 : 6.7082 < euclid (pp 4) (pp 0) ∧ euclid (pp 4) (pp 0) < 6.7083 := by
  have : euclid (pp 4) (pp 0) = Real.sqrt 45 := by simp [euclid, pp]; norm_num
  rw [this]; apply sqb <;> norm_num
lemma e41 : 6.0827 < euclid (pp 4) (pp 1) ∧ euclid (pp 4) (pp 1) < 6.0828 := by
  have : euclid (pp 4) (pp 1) = Real.sqrt 37 := by simp [euclid, pp]; norm_num
  rw [this]; apply sqb <;> norm_num
lemma e42 : 11.1803 < euclid (pp 4) (pp 2) ∧ euclid (pp 4) (pp 2) < 11.1804 := by
  have : euclid (pp 4) (pp 2) = Real.sqrt 125 := by simp [euclid, pp]; norm_num
  rw [this]; apply sqb <;> norm_num
lemma e43 : 9.2195 < euclid (pp 4) (pp 3) ∧ euclid (pp 4) (pp 3) < 9.2196 := by
  have : euclid (pp 4) (pp 3) = Real.sqrt 85 := by simp [euclid, pp]; norm_num
  rw [this]; apply sqb <;> norm_num
lemma d4 : euclid (pp 4) (pp 4) = 0 := by simp [euclid]
lemma b0_23_0 : 8.940272 < link 0 pp {2, 3} {0} ∧ link 0 pp {2, 3} {0} < 8.948272 := by
  have hne : (distances pp {2, 3} {0}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(2, 0), by simp, rfl⟩⟩
  have hl : link 0 pp {2, 3} {0} = (distances pp {2, 3} {0}).min' hne := by
    simp only [link, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨(Finset.lt_min'_iff _ _).2 ?_, lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_image.2 ⟨(2, 0), by simp, rfl⟩)) (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4])⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({2, 3} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({0} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_singleton] at hj
    subst hj
    rcases hi with rfl|rfl <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b0_23_1 : 5.09502 < link 0 pp {2, 3} {1} ∧ link 0 pp {2, 3} {1} < 5.10302 := by
  have hne : (distances pp {2, 3} {1}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(3, 1), by simp, rfl⟩⟩
  have hl : link 0 pp {2, 3} {1} = (distances pp {2, 3} {1}).min' hne := by
    simp only [link, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨(Finset.lt_min'_iff _ _).2 ?_, lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_image.2 ⟨(3, 1), by simp, rfl⟩)) (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4])⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({2, 3} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({1} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_singleton] at hj
    subst hj
    rcases hi with rfl|rfl <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b0_23_4 : 9.215544 < link 0 pp {2, 3} {4} ∧ link 0 pp {2, 3} {4} < 9.223544 := by
  have hne : (distances pp {2, 3} {4}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(3, 4), by simp, rfl⟩⟩
  have hl : link 0 pp {2, 3} {4} = (distances pp {2, 3} {4}).min' hne := by
    simp only [link, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨(Finset.lt_min'_iff _ _).2 ?_, lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_image.2 ⟨(3, 4), by simp, rfl⟩)) (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4])⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({2, 3} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({4} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_singleton] at hj
    subst hj
    rcases hi with rfl|rfl <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b0_0_23 : 8.940272 < link 0 pp {0} {2, 3} ∧ link 0 pp {0} {2, 3} < 8.948272 := by
  have hne : (distances pp {0} {2, 3}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(0, 2), by simp, rfl⟩⟩
  have hl : link 0 pp {0} {2, 3} = (distances pp {0} {2, 3}).min' hne := by
    simp only [link, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨(Finset.lt_min'_iff _ _).2 ?_, lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_image.2 ⟨(0, 2), by simp, rfl⟩)) (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4])⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({0} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({2, 3} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    rw [Finset.mem_singleton] at hi
    subst hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl|rfl <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b0_0_1 : 10.29163 < link 0 pp {0} {1} ∧ link 0 pp {0} {1} < 10.29963 := by
  have hne : (distances pp {0} {1}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(0, 1), by simp, rfl⟩⟩
  have hl : link 0 pp {0} {1} = (distances pp {0} {1}).min' hne := by
    simp only [link, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨(Finset.lt_min'_iff _ _).2 ?_, lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_image.2 ⟨(0, 1), by simp, rfl⟩)) (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4])⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({0} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({1} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    rw [Finset.mem_singleton] at hi
    subst hi
    rw [Finset.mem_singleton] at hj
    subst hj
    linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b0_0_4 : 6.704204 < link 0 pp {0} {4} ∧ link 0 pp {0} {4} < 6.712204 := by
  have hne : (distances pp {0} {4}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(0, 4), by simp, rfl⟩⟩
  have hl : link 0 pp {0} {4} = (distances pp {0} {4}).min' hne := by
    simp only [link, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨(Finset.lt_min'_iff _ _).2 ?_, lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_image.2 ⟨(0, 4), by simp, rfl⟩)) (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4])⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({0} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({4} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    rw [Finset.mem_singleton] at hi
    subst hi
    rw [Finset.mem_singleton] at hj
    subst hj
    linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b0_1_23 : 5.09502 < link 0 pp {1} {2, 3} ∧ link 0 pp {1} {2, 3} < 5.10302 := by
  have hne : (distances pp {1} {2, 3}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(1, 3), by simp, rfl⟩⟩
  have hl : link 0 pp {1} {2, 3} = (distances pp {1} {2, 3}).min' hne := by
    simp only [link, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨(Finset.lt_min'_iff _ _).2 ?_, lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_image.2 ⟨(1, 3), by simp, rfl⟩)) (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4])⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({1} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({2, 3} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    rw [Finset.mem_singleton] at hi
    subst hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl|rfl <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b0_1_0 : 10.29163 < link 0 pp {1} {0} ∧ link 0 pp {1} {0} < 10.29963 := by
  have hne : (distances pp {1} {0}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(1, 0), by simp, rfl⟩⟩
  have hl : link 0 pp {1} {0} = (distances pp {1} {0}).min' hne := by
    simp only [link, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨(Finset.lt_min'_iff _ _).2 ?_, lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_image.2 ⟨(1, 0), by simp, rfl⟩)) (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4])⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({1} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({0} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    rw [Finset.mem_singleton] at hi
    subst hi
    rw [Finset.mem_singleton] at hj
    subst hj
    linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b0_1_4 : 6.078763 < link 0 pp {1} {4} ∧ link 0 pp {1} {4} < 6.086763 := by
  have hne : (distances pp {1} {4}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(1, 4), by simp, rfl⟩⟩
  have hl : link 0 pp {1} {4} = (distances pp {1} {4}).min' hne := by
    simp only [link, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨(Finset.lt_min'_iff _ _).2 ?_, lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_image.2 ⟨(1, 4), by simp, rfl⟩)) (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4])⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({1} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({4} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    rw [Finset.mem_singleton] at hi
    subst hi
    rw [Finset.mem_singleton] at hj
    subst hj
    linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b0_4_23 : 9.215544 < link 0 pp {4} {2, 3} ∧ link 0 pp {4} {2, 3} < 9.223544 := by
  have hne : (distances pp {4} {2, 3}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(4, 3), by simp, rfl⟩⟩
  have hl : link 0 pp {4} {2, 3} = (distances pp {4} {2, 3}).min' hne := by
    simp only [link, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨(Finset.lt_min'_iff _ _).2 ?_, lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_image.2 ⟨(4, 3), by simp, rfl⟩)) (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4])⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({4} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({2, 3} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    rw [Finset.mem_singleton] at hi
    subst hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl|rfl <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b0_4_0 : 6.704204 < link 0 pp {4} {0} ∧ link 0 pp {4} {0} < 6.712204 := by
  have hne : (distances pp {4} {0}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(4, 0), by simp, rfl⟩⟩
  have hl : link 0 pp {4} {0} = (distances pp {4} {0}).min' hne := by
    simp only [link, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨(Finset.lt_min'_iff _ _).2 ?_, lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_image.2 ⟨(4, 0), by simp, rfl⟩)) (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4])⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({4} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({0} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    rw [Finset.mem_singleton] at hi
    subst hi
    rw [Finset.mem_singleton] at hj
    subst hj
    linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b0_4_1 : 6.078763 < link 0 pp {4} {1} ∧ link 0 pp {4} {1} < 6.086763 := by
  have hne : (distances pp {4} {1}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(4, 1), by simp, rfl⟩⟩
  have hl : link 0 pp {4} {1} = (distances pp {4} {1}).min' hne := by
    simp only [link, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨(Finset.lt_min'_iff _ _).2 ?_, lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_image.2 ⟨(4, 1), by simp, rfl⟩)) (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4])⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({4} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({1} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    rw [Finset.mem_singleton] at hi
    subst hi
    rw [Finset.mem_singleton] at hj
    subst hj
    linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma w0_0 : Wins (link 0 pp) {{2, 3}, {0}, {1}, {4}} {2, 3} {1} := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro C hC D hD hCD hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
  rcases hC with rfl|rfl|rfl|rfl <;> rcases hD with rfl|rfl|rfl|rfl <;> first | exact absurd rfl hCD | exact absurd (Or.inl ⟨rfl, rfl⟩) hS | exact absurd (Or.inr ⟨rfl, rfl⟩) hS | linarith [b0_23_0.1, b0_23_0.2, b0_23_1.1, b0_23_1.2, b0_23_4.1, b0_23_4.2, b0_0_23.1, b0_0_23.2, b0_0_1.1, b0_0_1.2, b0_0_4.1, b0_0_4.2, b0_1_23.1, b0_1_23.2, b0_1_0.1, b0_1_0.2, b0_1_4.1, b0_1_4.2, b0_4_23.1, b0_4_23.2, b0_4_0.1, b0_4_0.2, b0_4_1.1, b0_4_1.2]
lemma b0_0_123 : 8.940272 < link 0 pp {0} {1, 2, 3} ∧ link 0 pp {0} {1, 2, 3} < 8.948272 := by
  have hne : (distances pp {0} {1, 2, 3}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(0, 2), by simp, rfl⟩⟩
  have hl : link 0 pp {0} {1, 2, 3} = (distances pp {0} {1, 2, 3}).min' hne := by
    simp only [link, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨(Finset.lt_min'_iff _ _).2 ?_, lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_image.2 ⟨(0, 2), by simp, rfl⟩)) (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4])⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({0} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({1, 2, 3} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    rw [Finset.mem_singleton] at hi
    subst hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b0_4_123 : 6.078763 < link 0 pp {4} {1, 2, 3} ∧ link 0 pp {4} {1, 2, 3} < 6.086763 := by
  have hne : (distances pp {4} {1, 2, 3}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(4, 1), by simp, rfl⟩⟩
  have hl : link 0 pp {4} {1, 2, 3} = (distances pp {4} {1, 2, 3}).min' hne := by
    simp only [link, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨(Finset.lt_min'_iff _ _).2 ?_, lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_image.2 ⟨(4, 1), by simp, rfl⟩)) (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4])⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({4} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({1, 2, 3} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    rw [Finset.mem_singleton] at hi
    subst hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b0_123_0 : 8.940272 < link 0 pp {1, 2, 3} {0} ∧ link 0 pp {1, 2, 3} {0} < 8.948272 := by
  have hne : (distances pp {1, 2, 3} {0}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(2, 0), by simp, rfl⟩⟩
  have hl : link 0 pp {1, 2, 3} {0} = (distances pp {1, 2, 3} {0}).min' hne := by
    simp only [link, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨(Finset.lt_min'_iff _ _).2 ?_, lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_image.2 ⟨(2, 0), by simp, rfl⟩)) (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4])⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({1, 2, 3} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({0} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_singleton] at hj
    subst hj
    rcases hi with rfl|rfl|rfl <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b0_123_4 : 6.078763 < link 0 pp {1, 2, 3} {4} ∧ link 0 pp {1, 2, 3} {4} < 6.086763 := by
  have hne : (distances pp {1, 2, 3} {4}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(1, 4), by simp, rfl⟩⟩
  have hl : link 0 pp {1, 2, 3} {4} = (distances pp {1, 2, 3} {4}).min' hne := by
    simp only [link, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨(Finset.lt_min'_iff _ _).2 ?_, lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_image.2 ⟨(1, 4), by simp, rfl⟩)) (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4])⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({1, 2, 3} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({4} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_singleton] at hj
    subst hj
    rcases hi with rfl|rfl|rfl <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma w0_1 : Wins (link 0 pp) {{0}, {4}, {1, 2, 3}} {4} {1, 2, 3} := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro C hC D hD hCD hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
  rcases hC with rfl|rfl|rfl <;> rcases hD with rfl|rfl|rfl <;> first | exact absurd rfl hCD | exact absurd (Or.inl ⟨rfl, rfl⟩) hS | exact absurd (Or.inr ⟨rfl, rfl⟩) hS | linarith [b0_0_4.1, b0_0_4.2, b0_0_123.1, b0_0_123.2, b0_4_0.1, b0_4_0.2, b0_4_123.1, b0_4_123.2, b0_123_0.1, b0_123_0.2, b0_123_4.1, b0_123_4.2]
lemma b0_0_1234 : 6.704204 < link 0 pp {0} {1, 2, 3, 4} ∧ link 0 pp {0} {1, 2, 3, 4} < 6.712204 := by
  have hne : (distances pp {0} {1, 2, 3, 4}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(0, 4), by simp, rfl⟩⟩
  have hl : link 0 pp {0} {1, 2, 3, 4} = (distances pp {0} {1, 2, 3, 4}).min' hne := by
    simp only [link, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨(Finset.lt_min'_iff _ _).2 ?_, lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_image.2 ⟨(0, 4), by simp, rfl⟩)) (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4])⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({0} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    rw [Finset.mem_singleton] at hi
    subst hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b0_1234_0 : 6.704204 < link 0 pp {1, 2, 3, 4} {0} ∧ link 0 pp {1, 2, 3, 4} {0} < 6.712204 := by
  have hne : (distances pp {1, 2, 3, 4} {0}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(4, 0), by simp, rfl⟩⟩
  have hl : link 0 pp {1, 2, 3, 4} {0} = (distances pp {1, 2, 3, 4} {0}).min' hne := by
    simp only [link, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨(Finset.lt_min'_iff _ _).2 ?_, lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_image.2 ⟨(4, 0), by simp, rfl⟩)) (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4])⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({0} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_singleton] at hj
    subst hj
    rcases hi with rfl|rfl|rfl|rfl <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma w0_2 : Wins (link 0 pp) {{0}, {1, 2, 3, 4}} {0} {1, 2, 3, 4} := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro C hC D hD hCD hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
  rcases hC with rfl|rfl <;> rcases hD with rfl|rfl <;> first | exact absurd rfl hCD | exact absurd (Or.inl ⟨rfl, rfl⟩) hS | exact absurd (Or.inr ⟨rfl, rfl⟩) hS
lemma bld0 : Builds (link 0 pp) {{2, 3}, {0}, {1}, {4}} TT0 := by
  have h3 : Builds (link 0 pp) {{0, 1, 2, 3, 4}} ∅ := Builds.stop (by decide)
  have h2 : Builds (link 0 pp) {{0}, {1, 2, 3, 4}} (insert ({0} ∪ {1, 2, 3, 4}) ∅) :=
    Builds.step w0_2 (by rw [show merge {{0}, {1, 2, 3, 4}} {0} {1, 2, 3, 4} = {{0, 1, 2, 3, 4}} by decide]; exact h3)
  have h1 : Builds (link 0 pp) {{0}, {4}, {1, 2, 3}} (insert ({4} ∪ {1, 2, 3}) (insert ({0} ∪ {1, 2, 3, 4}) ∅)) :=
    Builds.step w0_1 (by rw [show merge {{0}, {4}, {1, 2, 3}} {4} {1, 2, 3} = {{0}, {1, 2, 3, 4}} by decide]; exact h2)
  have h0 : Builds (link 0 pp) {{2, 3}, {0}, {1}, {4}} (insert ({2, 3} ∪ {1}) (insert ({4} ∪ {1, 2, 3}) (insert ({0} ∪ {1, 2, 3, 4}) ∅))) :=
    Builds.step w0_0 (by rw [show merge {{2, 3}, {0}, {1}, {4}} {2, 3} {1} = {{0}, {4}, {1, 2, 3}} by decide]; exact h1)
  have e : TT0 = (insert ({2, 3} ∪ {1}) (insert ({4} ∪ {1, 2, 3}) (insert ({0} ∪ {1, 2, 3, 4}) ∅))) := by decide
  rw [e]; exact h0
lemma b1_23_0 : 9.996 < link 1 pp {2, 3} {0} ∧ link 1 pp {2, 3} {0} < 10.004 := by
  have hne : (distances pp {2, 3} {0}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(3, 0), by simp, rfl⟩⟩
  have hl : link 1 pp {2, 3} {0} = (distances pp {2, 3} {0}).max' hne := by
    simp only [link, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨lt_of_lt_of_le (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]) (Finset.le_max' _ _ (Finset.mem_image.2 ⟨(3, 0), by simp, rfl⟩)), (Finset.max'_lt_iff _ _).2 ?_⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({2, 3} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({0} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_singleton] at hj
    subst hj
    rcases hi with rfl|rfl <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b1_23_1 : 9.051385 < link 1 pp {2, 3} {1} ∧ link 1 pp {2, 3} {1} < 9.059385 := by
  have hne : (distances pp {2, 3} {1}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(2, 1), by simp, rfl⟩⟩
  have hl : link 1 pp {2, 3} {1} = (distances pp {2, 3} {1}).max' hne := by
    simp only [link, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨lt_of_lt_of_le (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]) (Finset.le_max' _ _ (Finset.mem_image.2 ⟨(2, 1), by simp, rfl⟩)), (Finset.max'_lt_iff _ _).2 ?_⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({2, 3} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({1} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_singleton] at hj
    subst hj
    rcases hi with rfl|rfl <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b1_23_4 : 11.17634 < link 1 pp {2, 3} {4} ∧ link 1 pp {2, 3} {4} < 11.18434 := by
  have hne : (distances pp {2, 3} {4}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(2, 4), by simp, rfl⟩⟩
  have hl : link 1 pp {2, 3} {4} = (distances pp {2, 3} {4}).max' hne := by
    simp only [link, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨lt_of_lt_of_le (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]) (Finset.le_max' _ _ (Finset.mem_image.2 ⟨(2, 4), by simp, rfl⟩)), (Finset.max'_lt_iff _ _).2 ?_⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({2, 3} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({4} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_singleton] at hj
    subst hj
    rcases hi with rfl|rfl <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b1_0_23 : 9.996 < link 1 pp {0} {2, 3} ∧ link 1 pp {0} {2, 3} < 10.004 := by
  have hne : (distances pp {0} {2, 3}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(0, 3), by simp, rfl⟩⟩
  have hl : link 1 pp {0} {2, 3} = (distances pp {0} {2, 3}).max' hne := by
    simp only [link, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨lt_of_lt_of_le (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]) (Finset.le_max' _ _ (Finset.mem_image.2 ⟨(0, 3), by simp, rfl⟩)), (Finset.max'_lt_iff _ _).2 ?_⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({0} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({2, 3} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    rw [Finset.mem_singleton] at hi
    subst hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl|rfl <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b1_0_1 : 10.29163 < link 1 pp {0} {1} ∧ link 1 pp {0} {1} < 10.29963 := by
  have hne : (distances pp {0} {1}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(0, 1), by simp, rfl⟩⟩
  have hl : link 1 pp {0} {1} = (distances pp {0} {1}).max' hne := by
    simp only [link, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨lt_of_lt_of_le (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]) (Finset.le_max' _ _ (Finset.mem_image.2 ⟨(0, 1), by simp, rfl⟩)), (Finset.max'_lt_iff _ _).2 ?_⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({0} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({1} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    rw [Finset.mem_singleton] at hi
    subst hi
    rw [Finset.mem_singleton] at hj
    subst hj
    linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b1_0_4 : 6.704204 < link 1 pp {0} {4} ∧ link 1 pp {0} {4} < 6.712204 := by
  have hne : (distances pp {0} {4}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(0, 4), by simp, rfl⟩⟩
  have hl : link 1 pp {0} {4} = (distances pp {0} {4}).max' hne := by
    simp only [link, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨lt_of_lt_of_le (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]) (Finset.le_max' _ _ (Finset.mem_image.2 ⟨(0, 4), by simp, rfl⟩)), (Finset.max'_lt_iff _ _).2 ?_⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({0} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({4} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    rw [Finset.mem_singleton] at hi
    subst hi
    rw [Finset.mem_singleton] at hj
    subst hj
    linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b1_1_23 : 9.051385 < link 1 pp {1} {2, 3} ∧ link 1 pp {1} {2, 3} < 9.059385 := by
  have hne : (distances pp {1} {2, 3}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(1, 2), by simp, rfl⟩⟩
  have hl : link 1 pp {1} {2, 3} = (distances pp {1} {2, 3}).max' hne := by
    simp only [link, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨lt_of_lt_of_le (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]) (Finset.le_max' _ _ (Finset.mem_image.2 ⟨(1, 2), by simp, rfl⟩)), (Finset.max'_lt_iff _ _).2 ?_⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({1} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({2, 3} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    rw [Finset.mem_singleton] at hi
    subst hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl|rfl <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b1_1_0 : 10.29163 < link 1 pp {1} {0} ∧ link 1 pp {1} {0} < 10.29963 := by
  have hne : (distances pp {1} {0}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(1, 0), by simp, rfl⟩⟩
  have hl : link 1 pp {1} {0} = (distances pp {1} {0}).max' hne := by
    simp only [link, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨lt_of_lt_of_le (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]) (Finset.le_max' _ _ (Finset.mem_image.2 ⟨(1, 0), by simp, rfl⟩)), (Finset.max'_lt_iff _ _).2 ?_⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({1} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({0} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    rw [Finset.mem_singleton] at hi
    subst hi
    rw [Finset.mem_singleton] at hj
    subst hj
    linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b1_1_4 : 6.078763 < link 1 pp {1} {4} ∧ link 1 pp {1} {4} < 6.086763 := by
  have hne : (distances pp {1} {4}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(1, 4), by simp, rfl⟩⟩
  have hl : link 1 pp {1} {4} = (distances pp {1} {4}).max' hne := by
    simp only [link, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨lt_of_lt_of_le (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]) (Finset.le_max' _ _ (Finset.mem_image.2 ⟨(1, 4), by simp, rfl⟩)), (Finset.max'_lt_iff _ _).2 ?_⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({1} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({4} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    rw [Finset.mem_singleton] at hi
    subst hi
    rw [Finset.mem_singleton] at hj
    subst hj
    linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b1_4_23 : 11.17634 < link 1 pp {4} {2, 3} ∧ link 1 pp {4} {2, 3} < 11.18434 := by
  have hne : (distances pp {4} {2, 3}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(4, 2), by simp, rfl⟩⟩
  have hl : link 1 pp {4} {2, 3} = (distances pp {4} {2, 3}).max' hne := by
    simp only [link, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨lt_of_lt_of_le (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]) (Finset.le_max' _ _ (Finset.mem_image.2 ⟨(4, 2), by simp, rfl⟩)), (Finset.max'_lt_iff _ _).2 ?_⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({4} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({2, 3} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    rw [Finset.mem_singleton] at hi
    subst hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl|rfl <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b1_4_0 : 6.704204 < link 1 pp {4} {0} ∧ link 1 pp {4} {0} < 6.712204 := by
  have hne : (distances pp {4} {0}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(4, 0), by simp, rfl⟩⟩
  have hl : link 1 pp {4} {0} = (distances pp {4} {0}).max' hne := by
    simp only [link, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨lt_of_lt_of_le (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]) (Finset.le_max' _ _ (Finset.mem_image.2 ⟨(4, 0), by simp, rfl⟩)), (Finset.max'_lt_iff _ _).2 ?_⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({4} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({0} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    rw [Finset.mem_singleton] at hi
    subst hi
    rw [Finset.mem_singleton] at hj
    subst hj
    linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b1_4_1 : 6.078763 < link 1 pp {4} {1} ∧ link 1 pp {4} {1} < 6.086763 := by
  have hne : (distances pp {4} {1}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(4, 1), by simp, rfl⟩⟩
  have hl : link 1 pp {4} {1} = (distances pp {4} {1}).max' hne := by
    simp only [link, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨lt_of_lt_of_le (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]) (Finset.le_max' _ _ (Finset.mem_image.2 ⟨(4, 1), by simp, rfl⟩)), (Finset.max'_lt_iff _ _).2 ?_⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({4} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({1} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    rw [Finset.mem_singleton] at hi
    subst hi
    rw [Finset.mem_singleton] at hj
    subst hj
    linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma w1_0 : Wins (link 1 pp) {{2, 3}, {0}, {1}, {4}} {1} {4} := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro C hC D hD hCD hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
  rcases hC with rfl|rfl|rfl|rfl <;> rcases hD with rfl|rfl|rfl|rfl <;> first | exact absurd rfl hCD | exact absurd (Or.inl ⟨rfl, rfl⟩) hS | exact absurd (Or.inr ⟨rfl, rfl⟩) hS | linarith [b1_23_0.1, b1_23_0.2, b1_23_1.1, b1_23_1.2, b1_23_4.1, b1_23_4.2, b1_0_23.1, b1_0_23.2, b1_0_1.1, b1_0_1.2, b1_0_4.1, b1_0_4.2, b1_1_23.1, b1_1_23.2, b1_1_0.1, b1_1_0.2, b1_1_4.1, b1_1_4.2, b1_4_23.1, b1_4_23.2, b1_4_0.1, b1_4_0.2, b1_4_1.1, b1_4_1.2]
lemma b1_23_14 : 11.17634 < link 1 pp {2, 3} {1, 4} ∧ link 1 pp {2, 3} {1, 4} < 11.18434 := by
  have hne : (distances pp {2, 3} {1, 4}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(2, 4), by simp, rfl⟩⟩
  have hl : link 1 pp {2, 3} {1, 4} = (distances pp {2, 3} {1, 4}).max' hne := by
    simp only [link, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨lt_of_lt_of_le (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]) (Finset.le_max' _ _ (Finset.mem_image.2 ⟨(2, 4), by simp, rfl⟩)), (Finset.max'_lt_iff _ _).2 ?_⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({2, 3} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({1, 4} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b1_0_14 : 10.29163 < link 1 pp {0} {1, 4} ∧ link 1 pp {0} {1, 4} < 10.29963 := by
  have hne : (distances pp {0} {1, 4}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(0, 1), by simp, rfl⟩⟩
  have hl : link 1 pp {0} {1, 4} = (distances pp {0} {1, 4}).max' hne := by
    simp only [link, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨lt_of_lt_of_le (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]) (Finset.le_max' _ _ (Finset.mem_image.2 ⟨(0, 1), by simp, rfl⟩)), (Finset.max'_lt_iff _ _).2 ?_⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({0} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({1, 4} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    rw [Finset.mem_singleton] at hi
    subst hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl|rfl <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b1_14_23 : 11.17634 < link 1 pp {1, 4} {2, 3} ∧ link 1 pp {1, 4} {2, 3} < 11.18434 := by
  have hne : (distances pp {1, 4} {2, 3}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(4, 2), by simp, rfl⟩⟩
  have hl : link 1 pp {1, 4} {2, 3} = (distances pp {1, 4} {2, 3}).max' hne := by
    simp only [link, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨lt_of_lt_of_le (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]) (Finset.le_max' _ _ (Finset.mem_image.2 ⟨(4, 2), by simp, rfl⟩)), (Finset.max'_lt_iff _ _).2 ?_⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({1, 4} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({2, 3} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b1_14_0 : 10.29163 < link 1 pp {1, 4} {0} ∧ link 1 pp {1, 4} {0} < 10.29963 := by
  have hne : (distances pp {1, 4} {0}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(1, 0), by simp, rfl⟩⟩
  have hl : link 1 pp {1, 4} {0} = (distances pp {1, 4} {0}).max' hne := by
    simp only [link, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨lt_of_lt_of_le (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]) (Finset.le_max' _ _ (Finset.mem_image.2 ⟨(1, 0), by simp, rfl⟩)), (Finset.max'_lt_iff _ _).2 ?_⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({1, 4} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({0} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_singleton] at hj
    subst hj
    rcases hi with rfl|rfl <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma w1_1 : Wins (link 1 pp) {{2, 3}, {0}, {1, 4}} {2, 3} {0} := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro C hC D hD hCD hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
  rcases hC with rfl|rfl|rfl <;> rcases hD with rfl|rfl|rfl <;> first | exact absurd rfl hCD | exact absurd (Or.inl ⟨rfl, rfl⟩) hS | exact absurd (Or.inr ⟨rfl, rfl⟩) hS | linarith [b1_23_0.1, b1_23_0.2, b1_23_14.1, b1_23_14.2, b1_0_23.1, b1_0_23.2, b1_0_14.1, b1_0_14.2, b1_14_23.1, b1_14_23.2, b1_14_0.1, b1_14_0.2]
lemma b1_14_023 : 11.17634 < link 1 pp {1, 4} {0, 2, 3} ∧ link 1 pp {1, 4} {0, 2, 3} < 11.18434 := by
  have hne : (distances pp {1, 4} {0, 2, 3}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(4, 2), by simp, rfl⟩⟩
  have hl : link 1 pp {1, 4} {0, 2, 3} = (distances pp {1, 4} {0, 2, 3}).max' hne := by
    simp only [link, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨lt_of_lt_of_le (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]) (Finset.le_max' _ _ (Finset.mem_image.2 ⟨(4, 2), by simp, rfl⟩)), (Finset.max'_lt_iff _ _).2 ?_⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({1, 4} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({0, 2, 3} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b1_023_14 : 11.17634 < link 1 pp {0, 2, 3} {1, 4} ∧ link 1 pp {0, 2, 3} {1, 4} < 11.18434 := by
  have hne : (distances pp {0, 2, 3} {1, 4}).Nonempty := ⟨_, Finset.mem_image.2 ⟨(2, 4), by simp, rfl⟩⟩
  have hl : link 1 pp {0, 2, 3} {1, 4} = (distances pp {0, 2, 3} {1, 4}).max' hne := by
    simp only [link, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [dif_pos hne]
  rw [hl]
  refine ⟨lt_of_lt_of_le (by linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]) (Finset.le_max' _ _ (Finset.mem_image.2 ⟨(2, 4), by simp, rfl⟩)), (Finset.max'_lt_iff _ _).2 ?_⟩
  · intro y hy
    simp only [distances, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
    have hi : i ∈ ({0, 2, 3} : Finset (Fin 5)) := (Finset.mem_product.1 hij).1
    have hj : j ∈ ({1, 4} : Finset (Fin 5)) := (Finset.mem_product.1 hij).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma w1_2 : Wins (link 1 pp) {{1, 4}, {0, 2, 3}} {1, 4} {0, 2, 3} := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro C hC D hD hCD hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
  rcases hC with rfl|rfl <;> rcases hD with rfl|rfl <;> first | exact absurd rfl hCD | exact absurd (Or.inl ⟨rfl, rfl⟩) hS | exact absurd (Or.inr ⟨rfl, rfl⟩) hS
lemma bld1 : Builds (link 1 pp) {{2, 3}, {0}, {1}, {4}} TT1 := by
  have h3 : Builds (link 1 pp) {{0, 1, 2, 3, 4}} ∅ := Builds.stop (by decide)
  have h2 : Builds (link 1 pp) {{1, 4}, {0, 2, 3}} (insert ({1, 4} ∪ {0, 2, 3}) ∅) :=
    Builds.step w1_2 (by rw [show merge {{1, 4}, {0, 2, 3}} {1, 4} {0, 2, 3} = {{0, 1, 2, 3, 4}} by decide]; exact h3)
  have h1 : Builds (link 1 pp) {{2, 3}, {0}, {1, 4}} (insert ({2, 3} ∪ {0}) (insert ({1, 4} ∪ {0, 2, 3}) ∅)) :=
    Builds.step w1_1 (by rw [show merge {{2, 3}, {0}, {1, 4}} {2, 3} {0} = {{1, 4}, {0, 2, 3}} by decide]; exact h2)
  have h0 : Builds (link 1 pp) {{2, 3}, {0}, {1}, {4}} (insert ({1} ∪ {4}) (insert ({2, 3} ∪ {0}) (insert ({1, 4} ∪ {0, 2, 3}) ∅))) :=
    Builds.step w1_0 (by rw [show merge {{2, 3}, {0}, {1}, {4}} {1} {4} = {{2, 3}, {0}, {1, 4}} by decide]; exact h1)
  have e : TT1 = (insert ({1} ∪ {4}) (insert ({2, 3} ∪ {0}) (insert ({1, 4} ∪ {0, 2, 3}) ∅))) := by decide
  rw [e]; exact h0
lemma b2_23_0 : 9.468136 < link 2 pp {2, 3} {0} ∧ link 2 pp {2, 3} {0} < 9.476136 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b2_23_1 : 7.073202 < link 2 pp {2, 3} {1} ∧ link 2 pp {2, 3} {1} < 7.081202 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b2_23_4 : 10.195942 < link 2 pp {2, 3} {4} ∧ link 2 pp {2, 3} {4} < 10.203942 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b2_0_23 : 9.468136 < link 2 pp {0} {2, 3} ∧ link 2 pp {0} {2, 3} < 9.476136 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b2_0_1 : 10.29163 < link 2 pp {0} {1} ∧ link 2 pp {0} {1} < 10.29963 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b2_0_4 : 6.704204 < link 2 pp {0} {4} ∧ link 2 pp {0} {4} < 6.712204 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b2_1_23 : 7.073202 < link 2 pp {1} {2, 3} ∧ link 2 pp {1} {2, 3} < 7.081202 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b2_1_0 : 10.29163 < link 2 pp {1} {0} ∧ link 2 pp {1} {0} < 10.29963 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b2_1_4 : 6.078763 < link 2 pp {1} {4} ∧ link 2 pp {1} {4} < 6.086763 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b2_4_23 : 10.195942 < link 2 pp {4} {2, 3} ∧ link 2 pp {4} {2, 3} < 10.203942 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b2_4_0 : 6.704204 < link 2 pp {4} {0} ∧ link 2 pp {4} {0} < 6.712204 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b2_4_1 : 6.078763 < link 2 pp {4} {1} ∧ link 2 pp {4} {1} < 6.086763 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma w2_0 : Wins (link 2 pp) {{2, 3}, {0}, {1}, {4}} {1} {4} := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro C hC D hD hCD hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
  rcases hC with rfl|rfl|rfl|rfl <;> rcases hD with rfl|rfl|rfl|rfl <;> first | exact absurd rfl hCD | exact absurd (Or.inl ⟨rfl, rfl⟩) hS | exact absurd (Or.inr ⟨rfl, rfl⟩) hS | linarith [b2_23_0.1, b2_23_0.2, b2_23_1.1, b2_23_1.2, b2_23_4.1, b2_23_4.2, b2_0_23.1, b2_0_23.2, b2_0_1.1, b2_0_1.2, b2_0_4.1, b2_0_4.2, b2_1_23.1, b2_1_23.2, b2_1_0.1, b2_1_0.2, b2_1_4.1, b2_1_4.2, b2_4_23.1, b2_4_23.2, b2_4_0.1, b2_4_0.2, b2_4_1.1, b2_4_1.2]
lemma b2_23_14 : 8.634572 < link 2 pp {2, 3} {1, 4} ∧ link 2 pp {2, 3} {1, 4} < 8.642572 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b2_0_14 : 8.497917 < link 2 pp {0} {1, 4} ∧ link 2 pp {0} {1, 4} < 8.505917 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b2_14_23 : 8.634572 < link 2 pp {1, 4} {2, 3} ∧ link 2 pp {1, 4} {2, 3} < 8.642572 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b2_14_0 : 8.497917 < link 2 pp {1, 4} {0} ∧ link 2 pp {1, 4} {0} < 8.505917 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma w2_1 : Wins (link 2 pp) {{2, 3}, {0}, {1, 4}} {0} {1, 4} := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro C hC D hD hCD hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
  rcases hC with rfl|rfl|rfl <;> rcases hD with rfl|rfl|rfl <;> first | exact absurd rfl hCD | exact absurd (Or.inl ⟨rfl, rfl⟩) hS | exact absurd (Or.inr ⟨rfl, rfl⟩) hS | linarith [b2_23_0.1, b2_23_0.2, b2_23_14.1, b2_23_14.2, b2_0_23.1, b2_0_23.2, b2_0_14.1, b2_0_14.2, b2_14_23.1, b2_14_23.2, b2_14_0.1, b2_14_0.2]
lemma b2_23_014 : 8.912427 < link 2 pp {2, 3} {0, 1, 4} ∧ link 2 pp {2, 3} {0, 1, 4} < 8.920427 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b2_014_23 : 8.912427 < link 2 pp {0, 1, 4} {2, 3} ∧ link 2 pp {0, 1, 4} {2, 3} < 8.920427 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma w2_2 : Wins (link 2 pp) {{2, 3}, {0, 1, 4}} {2, 3} {0, 1, 4} := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro C hC D hD hCD hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
  rcases hC with rfl|rfl <;> rcases hD with rfl|rfl <;> first | exact absurd rfl hCD | exact absurd (Or.inl ⟨rfl, rfl⟩) hS | exact absurd (Or.inr ⟨rfl, rfl⟩) hS
lemma bld2 : Builds (link 2 pp) {{2, 3}, {0}, {1}, {4}} TT2 := by
  have h3 : Builds (link 2 pp) {{0, 1, 2, 3, 4}} ∅ := Builds.stop (by decide)
  have h2 : Builds (link 2 pp) {{2, 3}, {0, 1, 4}} (insert ({2, 3} ∪ {0, 1, 4}) ∅) :=
    Builds.step w2_2 (by rw [show merge {{2, 3}, {0, 1, 4}} {2, 3} {0, 1, 4} = {{0, 1, 2, 3, 4}} by decide]; exact h3)
  have h1 : Builds (link 2 pp) {{2, 3}, {0}, {1, 4}} (insert ({0} ∪ {1, 4}) (insert ({2, 3} ∪ {0, 1, 4}) ∅)) :=
    Builds.step w2_1 (by rw [show merge {{2, 3}, {0}, {1, 4}} {0} {1, 4} = {{2, 3}, {0, 1, 4}} by decide]; exact h2)
  have h0 : Builds (link 2 pp) {{2, 3}, {0}, {1}, {4}} (insert ({1} ∪ {4}) (insert ({0} ∪ {1, 4}) (insert ({2, 3} ∪ {0, 1, 4}) ∅))) :=
    Builds.step w2_0 (by rw [show merge {{2, 3}, {0}, {1}, {4}} {1} {4} = {{2, 3}, {0}, {1, 4}} by decide]; exact h1)
  have e : TT2 = (insert ({1} ∪ {4}) (insert ({0} ∪ {1, 4}) (insert ({2, 3} ∪ {0, 1, 4}) ∅))) := by decide
  rw [e]; exact h0
lemma b3_23_0 : 9.215544 < link 3 pp {2, 3} {0} ∧ link 3 pp {2, 3} {0} < 9.223544 := by
  have hq : link 3 pp {2, 3} {0} = Real.sqrt (85/1) := by
    simp only [link, center, euclid, pp, Matrix.cons_val]
    congr 1
    simp
    norm_num
  rw [hq]
  apply sqb <;> norm_num
lemma b3_23_1 : 6.996 < link 3 pp {2, 3} {1} ∧ link 3 pp {2, 3} {1} < 7.004 := by
  have hq : link 3 pp {2, 3} {1} = Real.sqrt (49/1) := by
    simp only [link, center, euclid, pp, Matrix.cons_val]
    congr 1
    simp
    norm_num
  rw [hq]
  apply sqb <;> norm_num
lemma b3_23_4 : 9.996 < link 3 pp {2, 3} {4} ∧ link 3 pp {2, 3} {4} < 10.004 := by
  have hq : link 3 pp {2, 3} {4} = Real.sqrt (100/1) := by
    simp only [link, center, euclid, pp, Matrix.cons_val]
    congr 1
    simp
    norm_num
  rw [hq]
  apply sqb <;> norm_num
lemma b3_0_23 : 9.215544 < link 3 pp {0} {2, 3} ∧ link 3 pp {0} {2, 3} < 9.223544 := by
  have hq : link 3 pp {0} {2, 3} = Real.sqrt (85/1) := by
    simp only [link, center, euclid, pp, Matrix.cons_val]
    congr 1
    simp
    norm_num
  rw [hq]
  apply sqb <;> norm_num
lemma b3_0_1 : 10.29163 < link 3 pp {0} {1} ∧ link 3 pp {0} {1} < 10.29963 := by
  have hq : link 3 pp {0} {1} = Real.sqrt (106/1) := by
    simp only [link, center, euclid, pp, Matrix.cons_val]
    congr 1
    simp
    norm_num
  rw [hq]
  apply sqb <;> norm_num
lemma b3_0_4 : 6.704204 < link 3 pp {0} {4} ∧ link 3 pp {0} {4} < 6.712204 := by
  have hq : link 3 pp {0} {4} = Real.sqrt (45/1) := by
    simp only [link, center, euclid, pp, Matrix.cons_val]
    congr 1
    simp
    norm_num
  rw [hq]
  apply sqb <;> norm_num
lemma b3_1_23 : 6.996 < link 3 pp {1} {2, 3} ∧ link 3 pp {1} {2, 3} < 7.004 := by
  have hq : link 3 pp {1} {2, 3} = Real.sqrt (49/1) := by
    simp only [link, center, euclid, pp, Matrix.cons_val]
    congr 1
    simp
    norm_num
  rw [hq]
  apply sqb <;> norm_num
lemma b3_1_0 : 10.29163 < link 3 pp {1} {0} ∧ link 3 pp {1} {0} < 10.29963 := by
  have hq : link 3 pp {1} {0} = Real.sqrt (106/1) := by
    simp only [link, center, euclid, pp, Matrix.cons_val]
    congr 1
    simp
    norm_num
  rw [hq]
  apply sqb <;> norm_num
lemma b3_1_4 : 6.078763 < link 3 pp {1} {4} ∧ link 3 pp {1} {4} < 6.086763 := by
  have hq : link 3 pp {1} {4} = Real.sqrt (37/1) := by
    simp only [link, center, euclid, pp, Matrix.cons_val]
    congr 1
    simp
    norm_num
  rw [hq]
  apply sqb <;> norm_num
lemma b3_4_23 : 9.996 < link 3 pp {4} {2, 3} ∧ link 3 pp {4} {2, 3} < 10.004 := by
  have hq : link 3 pp {4} {2, 3} = Real.sqrt (100/1) := by
    simp only [link, center, euclid, pp, Matrix.cons_val]
    congr 1
    simp
    norm_num
  rw [hq]
  apply sqb <;> norm_num
lemma b3_4_0 : 6.704204 < link 3 pp {4} {0} ∧ link 3 pp {4} {0} < 6.712204 := by
  have hq : link 3 pp {4} {0} = Real.sqrt (45/1) := by
    simp only [link, center, euclid, pp, Matrix.cons_val]
    congr 1
    simp
    norm_num
  rw [hq]
  apply sqb <;> norm_num
lemma b3_4_1 : 6.078763 < link 3 pp {4} {1} ∧ link 3 pp {4} {1} < 6.086763 := by
  have hq : link 3 pp {4} {1} = Real.sqrt (37/1) := by
    simp only [link, center, euclid, pp, Matrix.cons_val]
    congr 1
    simp
    norm_num
  rw [hq]
  apply sqb <;> norm_num
lemma w3_0 : Wins (link 3 pp) {{2, 3}, {0}, {1}, {4}} {1} {4} := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro C hC D hD hCD hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
  rcases hC with rfl|rfl|rfl|rfl <;> rcases hD with rfl|rfl|rfl|rfl <;> first | exact absurd rfl hCD | exact absurd (Or.inl ⟨rfl, rfl⟩) hS | exact absurd (Or.inr ⟨rfl, rfl⟩) hS | linarith [b3_23_0.1, b3_23_0.2, b3_23_1.1, b3_23_1.2, b3_23_4.1, b3_23_4.2, b3_0_23.1, b3_0_23.2, b3_0_1.1, b3_0_1.2, b3_0_4.1, b3_0_4.2, b3_1_23.1, b3_1_23.2, b3_1_0.1, b3_1_0.2, b3_1_4.1, b3_1_4.2, b3_4_23.1, b3_4_23.2, b3_4_0.1, b3_4_0.2, b3_4_1.1, b3_4_1.2]
lemma b3_23_14 : 8.073747 < link 3 pp {2, 3} {1, 4} ∧ link 3 pp {2, 3} {1, 4} < 8.081747 := by
  have hq : link 3 pp {2, 3} {1, 4} = Real.sqrt (261/4) := by
    simp only [link, center, euclid, pp, Matrix.cons_val]
    congr 1
    simp
    norm_num
  rw [hq]
  apply sqb <;> norm_num
lemma b3_0_14 : 8.13541 < link 3 pp {0} {1, 4} ∧ link 3 pp {0} {1, 4} < 8.14341 := by
  have hq : link 3 pp {0} {1, 4} = Real.sqrt (265/4) := by
    simp only [link, center, euclid, pp, Matrix.cons_val]
    congr 1
    simp
    norm_num
  rw [hq]
  apply sqb <;> norm_num
lemma b3_14_23 : 8.073747 < link 3 pp {1, 4} {2, 3} ∧ link 3 pp {1, 4} {2, 3} < 8.081747 := by
  have hq : link 3 pp {1, 4} {2, 3} = Real.sqrt (261/4) := by
    simp only [link, center, euclid, pp, Matrix.cons_val]
    congr 1
    simp
    norm_num
  rw [hq]
  apply sqb <;> norm_num
lemma b3_14_0 : 8.13541 < link 3 pp {1, 4} {0} ∧ link 3 pp {1, 4} {0} < 8.14341 := by
  have hq : link 3 pp {1, 4} {0} = Real.sqrt (265/4) := by
    simp only [link, center, euclid, pp, Matrix.cons_val]
    congr 1
    simp
    norm_num
  rw [hq]
  apply sqb <;> norm_num
lemma w3_1 : Wins (link 3 pp) {{2, 3}, {0}, {1, 4}} {2, 3} {1, 4} := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro C hC D hD hCD hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
  rcases hC with rfl|rfl|rfl <;> rcases hD with rfl|rfl|rfl <;> first | exact absurd rfl hCD | exact absurd (Or.inl ⟨rfl, rfl⟩) hS | exact absurd (Or.inr ⟨rfl, rfl⟩) hS | linarith [b3_23_0.1, b3_23_0.2, b3_23_14.1, b3_23_14.2, b3_0_23.1, b3_0_23.2, b3_0_14.1, b3_0_14.2, b3_14_23.1, b3_14_23.2, b3_14_0.1, b3_14_0.2]
lemma b3_0_1234 : 7.697461 < link 3 pp {0} {1, 2, 3, 4} ∧ link 3 pp {0} {1, 2, 3, 4} < 7.705461 := by
  have hq : link 3 pp {0} {1, 2, 3, 4} = Real.sqrt (949/16) := by
    simp only [link, center, euclid, pp, Matrix.cons_val]
    congr 1
    simp
    norm_num
  rw [hq]
  apply sqb <;> norm_num
lemma b3_1234_0 : 7.697461 < link 3 pp {1, 2, 3, 4} {0} ∧ link 3 pp {1, 2, 3, 4} {0} < 7.705461 := by
  have hq : link 3 pp {1, 2, 3, 4} {0} = Real.sqrt (949/16) := by
    simp only [link, center, euclid, pp, Matrix.cons_val]
    congr 1
    simp
    norm_num
  rw [hq]
  apply sqb <;> norm_num
lemma w3_2 : Wins (link 3 pp) {{0}, {1, 2, 3, 4}} {0} {1, 2, 3, 4} := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro C hC D hD hCD hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
  rcases hC with rfl|rfl <;> rcases hD with rfl|rfl <;> first | exact absurd rfl hCD | exact absurd (Or.inl ⟨rfl, rfl⟩) hS | exact absurd (Or.inr ⟨rfl, rfl⟩) hS
lemma bld3 : Builds (link 3 pp) {{2, 3}, {0}, {1}, {4}} TT3 := by
  have h3 : Builds (link 3 pp) {{0, 1, 2, 3, 4}} ∅ := Builds.stop (by decide)
  have h2 : Builds (link 3 pp) {{0}, {1, 2, 3, 4}} (insert ({0} ∪ {1, 2, 3, 4}) ∅) :=
    Builds.step w3_2 (by rw [show merge {{0}, {1, 2, 3, 4}} {0} {1, 2, 3, 4} = {{0, 1, 2, 3, 4}} by decide]; exact h3)
  have h1 : Builds (link 3 pp) {{2, 3}, {0}, {1, 4}} (insert ({2, 3} ∪ {1, 4}) (insert ({0} ∪ {1, 2, 3, 4}) ∅)) :=
    Builds.step w3_1 (by rw [show merge {{2, 3}, {0}, {1, 4}} {2, 3} {1, 4} = {{0}, {1, 2, 3, 4}} by decide]; exact h2)
  have h0 : Builds (link 3 pp) {{2, 3}, {0}, {1}, {4}} (insert ({1} ∪ {4}) (insert ({2, 3} ∪ {1, 4}) (insert ({0} ∪ {1, 2, 3, 4}) ∅))) :=
    Builds.step w3_0 (by rw [show merge {{2, 3}, {0}, {1}, {4}} {1} {4} = {{2, 3}, {0}, {1, 4}} by decide]; exact h1)
  have e : TT3 = (insert ({1} ∪ {4}) (insert ({2, 3} ∪ {1, 4}) (insert ({0} ∪ {1, 2, 3, 4}) ∅))) := by decide
  rw [e]; exact h0
lemma b4_23_0 : 16.704204 < link 4 pp {2, 3} {0} ∧ link 4 pp {2, 3} {0} < 16.712204 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b4_23_1 : 11.914337 < link 4 pp {2, 3} {1} ∧ link 4 pp {2, 3} {1} < 11.922337 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b4_23_4 : 18.159816 < link 4 pp {2, 3} {4} ∧ link 4 pp {2, 3} {4} < 18.167816 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b4_0_23 : 16.704204 < link 4 pp {0} {2, 3} ∧ link 4 pp {0} {2, 3} < 16.712204 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b4_0_1 : 20.58726 < link 4 pp {0} {1} ∧ link 4 pp {0} {1} < 20.59526 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b4_0_4 : 13.412408 < link 4 pp {0} {4} ∧ link 4 pp {0} {4} < 13.420408 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b4_1_23 : 11.914337 < link 4 pp {1} {2, 3} ∧ link 4 pp {1} {2, 3} < 11.922337 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b4_1_0 : 20.58726 < link 4 pp {1} {0} ∧ link 4 pp {1} {0} < 20.59526 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b4_1_4 : 12.161525 < link 4 pp {1} {4} ∧ link 4 pp {1} {4} < 12.169525 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b4_4_23 : 18.159816 < link 4 pp {4} {2, 3} ∧ link 4 pp {4} {2, 3} < 18.167816 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b4_4_0 : 13.412408 < link 4 pp {4} {0} ∧ link 4 pp {4} {0} < 13.420408 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b4_4_1 : 12.161525 < link 4 pp {4} {1} ∧ link 4 pp {4} {1} < 12.169525 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma w4_0 : Wins (link 4 pp) {{2, 3}, {0}, {1}, {4}} {2, 3} {1} := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro C hC D hD hCD hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
  rcases hC with rfl|rfl|rfl|rfl <;> rcases hD with rfl|rfl|rfl|rfl <;> first | exact absurd rfl hCD | exact absurd (Or.inl ⟨rfl, rfl⟩) hS | exact absurd (Or.inr ⟨rfl, rfl⟩) hS | linarith [b4_23_0.1, b4_23_0.2, b4_23_1.1, b4_23_1.2, b4_23_4.1, b4_23_4.2, b4_0_23.1, b4_0_23.2, b4_0_1.1, b4_0_1.2, b4_0_4.1, b4_0_4.2, b4_1_23.1, b4_1_23.2, b4_1_0.1, b4_1_0.2, b4_1_4.1, b4_1_4.2, b4_4_23.1, b4_4_23.2, b4_4_0.1, b4_4_0.2, b4_4_1.1, b4_4_1.2]
lemma b4_0_123 : 15.350037 < link 4 pp {0} {1, 2, 3} ∧ link 4 pp {0} {1, 2, 3} < 15.358037 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b4_4_123 : 13.511867 < link 4 pp {4} {1, 2, 3} ∧ link 4 pp {4} {1, 2, 3} < 13.519867 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b4_123_0 : 15.350037 < link 4 pp {1, 2, 3} {0} ∧ link 4 pp {1, 2, 3} {0} < 15.358037 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b4_123_4 : 13.511867 < link 4 pp {1, 2, 3} {4} ∧ link 4 pp {1, 2, 3} {4} < 13.519867 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma w4_1 : Wins (link 4 pp) {{0}, {4}, {1, 2, 3}} {0} {4} := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro C hC D hD hCD hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
  rcases hC with rfl|rfl|rfl <;> rcases hD with rfl|rfl|rfl <;> first | exact absurd rfl hCD | exact absurd (Or.inl ⟨rfl, rfl⟩) hS | exact absurd (Or.inr ⟨rfl, rfl⟩) hS | linarith [b4_0_4.1, b4_0_4.2, b4_0_123.1, b4_0_123.2, b4_4_0.1, b4_4_0.2, b4_4_123.1, b4_4_123.2, b4_123_0.1, b4_123_0.2, b4_123_4.1, b4_123_4.2]
lemma b4_123_04 : 11.07685 < link 4 pp {1, 2, 3} {0, 4} ∧ link 4 pp {1, 2, 3} {0, 4} < 11.08485 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma b4_04_123 : 11.07685 < link 4 pp {0, 4} {1, 2, 3} ∧ link 4 pp {0, 4} {1, 2, 3} < 11.08485 := by
  simp [link, meanDist]
  constructor <;> linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
lemma w4_2 : Wins (link 4 pp) {{1, 2, 3}, {0, 4}} {1, 2, 3} {0, 4} := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro C hC D hD hCD hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
  rcases hC with rfl|rfl <;> rcases hD with rfl|rfl <;> first | exact absurd rfl hCD | exact absurd (Or.inl ⟨rfl, rfl⟩) hS | exact absurd (Or.inr ⟨rfl, rfl⟩) hS
lemma bld4 : Builds (link 4 pp) {{2, 3}, {0}, {1}, {4}} TT4 := by
  have h3 : Builds (link 4 pp) {{0, 1, 2, 3, 4}} ∅ := Builds.stop (by decide)
  have h2 : Builds (link 4 pp) {{1, 2, 3}, {0, 4}} (insert ({1, 2, 3} ∪ {0, 4}) ∅) :=
    Builds.step w4_2 (by rw [show merge {{1, 2, 3}, {0, 4}} {1, 2, 3} {0, 4} = {{0, 1, 2, 3, 4}} by decide]; exact h3)
  have h1 : Builds (link 4 pp) {{0}, {4}, {1, 2, 3}} (insert ({0} ∪ {4}) (insert ({1, 2, 3} ∪ {0, 4}) ∅)) :=
    Builds.step w4_1 (by rw [show merge {{0}, {4}, {1, 2, 3}} {0} {4} = {{1, 2, 3}, {0, 4}} by decide]; exact h2)
  have h0 : Builds (link 4 pp) {{2, 3}, {0}, {1}, {4}} (insert ({2, 3} ∪ {1}) (insert ({0} ∪ {4}) (insert ({1, 2, 3} ∪ {0, 4}) ∅))) :=
    Builds.step w4_0 (by rw [show merge {{2, 3}, {0}, {1}, {4}} {2, 3} {1} = {{0}, {4}, {1, 2, 3}} by decide]; exact h1)
  have e : TT4 = (insert ({2, 3} ∪ {1}) (insert ({0} ∪ {4}) (insert ({1, 2, 3} ∪ {0, 4}) ∅))) := by decide
  rw [e]; exact h0


lemma act0 : merge (initial 5) {2} {3} = {{2, 3}, {0}, {1}, {4}} := by decide

lemma fin5 : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

lemma sep : Separates pp := by
  refine ⟨?_, 2, 3, by decide, ?_, ![TT0, TT1, TT2, TT3, TT4], by decide, ?_⟩
  · intro i j h
    rcases fin5 i with rfl|rfl|rfl|rfl|rfl <;> rcases fin5 j with rfl|rfl|rfl|rfl|rfl <;>
      first | rfl | (simp [pp] at h)
  · intro i j hij hS
    rcases fin5 i with rfl|rfl|rfl|rfl|rfl <;> rcases fin5 j with rfl|rfl|rfl|rfl|rfl <;>
      first | exact absurd rfl hij | exact absurd (Or.inl ⟨rfl, rfl⟩) hS | exact absurd (Or.inr ⟨rfl, rfl⟩) hS | linarith [e01.1, e01.2, e02.1, e02.2, e03.1, e03.2, e04.1, e04.2, e10.1, e10.2, e12.1, e12.2, e13.1, e13.2, e14.1, e14.2, e20.1, e20.2, e21.1, e21.2, e23.1, e23.2, e24.1, e24.2, e30.1, e30.2, e31.1, e31.2, e32.1, e32.2, e34.1, e34.2, e40.1, e40.2, e41.1, e41.2, e42.1, e42.2, e43.1, e43.2, d0, d1, d2, d3, d4]
  · intro j
    rw [act0]
    fin_cases j
    exacts [bld0, bld1, bld2, bld3, bld4]

end OMA.P159968

namespace OMA.P159968L
open Finset OMA.S_mo_159968

lemma B1 {n : ℕ} {sc : Cluster n → Cluster n → ℝ} {act nodes : Family n}
    (h : Builds sc act nodes) (hc : act.card ≤ 1) : nodes = ∅ := by
  cases h with
  | stop _ => rfl
  | step hw _ =>
    exfalso
    obtain ⟨hA, hB, hAB, -⟩ := hw
    have : 1 < act.card := one_lt_card.2 ⟨_, hA, _, hB, hAB⟩
    omega

lemma card_merge {n : ℕ} {act : Family n} {A B : Cluster n} (hA : A ∈ act) (hB : B ∈ act)
    (hAB : A ≠ B) : ((act.erase A).erase B).card = act.card - 2 := by
  rw [card_erase_of_mem (mem_erase.2 ⟨hAB.symm, hB⟩), card_erase_of_mem hA]
  omega

lemma card_merge_le {n : ℕ} {act : Family n} {A B : Cluster n} (hA : A ∈ act) (hB : B ∈ act)
    (hAB : A ≠ B) : (merge act A B).card ≤ act.card - 1 := by
  have h2 : 1 < act.card := one_lt_card.2 ⟨_, hA, _, hB, hAB⟩
  unfold merge
  have := card_insert_le (A ∪ B) ((act.erase A).erase B)
  rw [card_merge hA hB hAB] at this
  omega

lemma B2 {n : ℕ} {sc : Cluster n → Cluster n → ℝ} {act nodes : Family n}
    (h : Builds sc act nodes) (hc : act.card ≤ 2) :
    nodes = if act.card ≤ 1 then ∅ else {act.sup id} := by
  cases h with
  | stop h1 => simp [h1]
  | step hw rest =>
    rename_i A B nodes'
    obtain ⟨hA, hB, hAB, -⟩ := hw
    have h2 : 1 < act.card := one_lt_card.2 ⟨_, hA, _, hB, hAB⟩
    have hm := card_merge_le hA hB hAB
    rw [B1 rest (by omega), if_neg (by omega)]
    have hact : ({A, B} : Family n) = act := by
      apply eq_of_subset_of_card_le
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [card_pair hAB]; omega
    rw [← hact]
    simp

noncomputable def H {n : ℕ} (act : Family n) (C : Cluster n) : Family n :=
  insert ((act.erase C).sup id)
    (if (insert ((act.erase C).sup id) ({C} : Family n)).card ≤ 1 then ∅
      else {(insert ((act.erase C).sup id) ({C} : Family n)).sup id})

lemma B3 {n : ℕ} {sc : Cluster n → Cluster n → ℝ} {act nodes : Family n}
    (h : Builds sc act nodes) (hc : act.card = 3) : ∃ C ∈ act, nodes = H act C := by
  cases h with
  | stop h1 => omega
  | step hw rest =>
    rename_i A B nodes'
    obtain ⟨hA, hB, hAB, -⟩ := hw
    have hc2 : ((act.erase A).erase B).card = 1 := by rw [card_merge hA hB hAB]; omega
    obtain ⟨C, hC⟩ := card_eq_one.1 hc2
    have hCm : C ∈ (act.erase A).erase B := by rw [hC]; exact mem_singleton_self C
    have hCB : C ≠ B := (mem_erase.1 hCm).1
    have hCA : C ≠ A := (mem_erase.1 (mem_erase.1 hCm).2).1
    have hCact : C ∈ act := (mem_erase.1 (mem_erase.1 hCm).2).2
    have he : act.erase C = {A, B} := by
      apply eq_of_subset_of_card_le
      · intro x hx
        rw [mem_erase] at hx
        by_contra hx'
        simp only [mem_insert, mem_singleton, not_or] at hx'
        have : x ∈ (act.erase A).erase B := mem_erase.2 ⟨hx'.2, mem_erase.2 ⟨hx'.1, hx.2⟩⟩
        rw [hC, mem_singleton] at this
        exact hx.1 this
      · rw [card_erase_of_mem hCact, card_pair hAB]; omega
    have hsup : (act.erase C).sup id = A ∪ B := by rw [he]; simp
    have hm : merge act A B = insert ((act.erase C).sup id) {C} := by
      rw [hsup]; unfold merge; rw [hC]
    refine ⟨C, hCact, ?_⟩
    have hmc : (merge act A B).card ≤ 2 := by
      rw [hm]; exact (card_insert_le _ _).trans (by simp)
    rw [B2 rest hmc, hm, H, hsup]

lemma lower {n : ℕ} (p : Fin n → Point) (hs : Separates p) : 5 ≤ n := by
  by_contra hn
  rw [not_le] at hn
  obtain ⟨-, a, b, hab, -, trees, hinj, hb⟩ := hs
  have hinit : (initial n).card = n := by
    unfold initial
    rw [card_image_of_injective _ singleton_injective, card_univ, Fintype.card_fin]
  have hmem : ∀ i, ({i} : Cluster n) ∈ initial n := by
    intro i; unfold initial; exact mem_image.2 ⟨i, mem_univ _, rfl⟩
  have hab' : ({a} : Cluster n) ≠ {b} := by
    intro h; exact hab (singleton_injective h)
  have hcard : (merge (initial n) {a} {b}).card ≤ 3 :=
    (card_merge_le (hmem a) (hmem b) hab').trans (by omega)
  have hinj' : Function.Injective trees := fun i j h => hinj (congrArg (insert {a, b}) h)
  by_cases h3 : (merge (initial n) {a} {b}).card = 3
  · have hT : ∀ j, trees j ∈ (merge (initial n) {a} {b}).image (H (merge (initial n) {a} {b})) := by
      intro j
      obtain ⟨C, hC, e⟩ := B3 (hb j) h3
      exact mem_image.2 ⟨C, hC, e.symm⟩
    have h1 := card_le_card_of_injOn trees (s := (univ : Finset (Fin 5))) (fun j _ => hT j)
      (fun i _ j _ h => hinj' h)
    have h2 := card_image_le (s := merge (initial n) {a} {b}) (f := H (merge (initial n) {a} {b}))
    rw [card_univ, Fintype.card_fin] at h1
    omega
  · have hc2 : (merge (initial n) {a} {b}).card ≤ 2 := by omega
    have := hinj' (a₁ := 0) (a₂ := 1) (by rw [B2 (hb 0) hc2, B2 (hb 1) hc2])
    exact absurd this (by decide)

end OMA.P159968L

theorem OMA.solution : type_of% @OMA.S_mo_159968.main :=
  ⟨⟨OMA.P159968.pp, OMA.P159968.sep⟩, fun _ ⟨p, hp⟩ => OMA.P159968L.lower p hp⟩

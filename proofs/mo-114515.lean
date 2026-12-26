import OMAStatements.S_mo_114515
import Mathlib

open Set
open scoped ENat BigOperators
open OMA.S_mo_114515

namespace OMA_H_S

lemma expandQ {d : ℕ} (Q : QuadraticForm ℤ (ZVec d)) (p a : ℤ) (y v : ZVec d) :
    Q (p • y + a • v) = p^2 * Q y + a^2 * Q v + p * a * QuadraticMap.polar Q y v := by
  rw [QuadraticMap.map_add Q (p • y) (a • v), QuadraticMap.map_smul, QuadraticMap.map_smul,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right]
  simp only [smul_eq_mul]; ring

lemma divp {d : ℕ} (p b : ℤ) (y v : ZVec d) : Divisible p (p • y + (p*b) • v) := by
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨y i + b * v i, by ring⟩

lemma shell_eq {d : ℕ} (Q : QuadraticForm ℤ (ZVec d)) (p n : ℤ) (v : ZVec d)
    (hp : Prime p) (hv : ¬ Divisible p v) (hQ : p^2 ∣ Q v) :
    NeighborShell Q p v n = (fun y => p • y) '' Hypershell Q p v n ∪ LineShell Q p v n := by
  obtain ⟨c, hc⟩ := hQ
  have hp0 : p ≠ 0 := hp.ne_zero
  ext x
  constructor
  · rintro ⟨hx, a, y, rfl, hy⟩
    by_cases hdiv : Divisible p (p • y + a • v)
    · have hpa : p ∣ a := by
        by_contra hna
        apply hv
        intro i
        have := hdiv i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
        have h2 : p ∣ a * v i := by
          have := (dvd_add_right (dvd_mul_right p (y i))).1 this
          exact this
        rcases hp.dvd_or_dvd h2 with h | h
        · exact absurd h hna
        · exact h
      obtain ⟨b, rfl⟩ := hpa
      left
      refine ⟨y + b • v, ⟨?_, ?_⟩, ?_⟩
      · have e : p • (y + b • v) = p • y + (p*b) • v := by
          rw [smul_add, smul_smul]
        have h1 : Q (p • (y + b • v)) = p * p * Q (y + b • v) := by
          rw [QuadraticMap.map_smul]; simp [smul_eq_mul]
        rw [e, hx] at h1
        have : p * p * (Q (y + b • v) - n) = 0 := by linear_combination -h1
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (mul_eq_zero.1 h) (by tauto)
        · linarith
      · rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_self]
        refine dvd_add hy (Dvd.dvd.mul_left ?_ _)
        rw [hc]; exact ⟨p * c * 2, by ring⟩
      · show p • (y + b • v) = _
        rw [smul_add, smul_smul]
    · right
      exact ⟨hx, hdiv, a, y, rfl⟩
  · rintro (⟨y, ⟨hy1, hy2⟩, rfl⟩ | ⟨hx, hnd, a, y, hxe⟩)
    · refine ⟨?_, 0, y, by simp, hy2⟩
      simp only
      rw [QuadraticMap.map_smul, hy1]; simp only [smul_eq_mul]; ring
    · refine ⟨hx, a, y, hxe, ?_⟩
      rw [hxe, expandQ, hc] at hx
      have h1 : p^2 ∣ p * (a * QuadraticMap.polar Q y v) := by
        have : p * (a * QuadraticMap.polar Q y v) = p^2 * n - p^2 * Q y - a^2 * (p^2 * c) := by
          linear_combination hx
        rw [this]
        exact dvd_sub (dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)) (Dvd.dvd.mul_left (dvd_mul_right _ _) _)
      have h2 : p ∣ a * QuadraticMap.polar Q y v := by
        have : p * p ∣ p * (a * QuadraticMap.polar Q y v) := by rwa [← sq]
        exact (mul_dvd_mul_iff_left hp0).1 this
      rcases hp.dvd_or_dvd h2 with h | h
      · obtain ⟨b, rfl⟩ := h
        exact absurd (hxe ▸ divp p b y v) hnd
      · exact h

lemma shell_disj {d : ℕ} (Q : QuadraticForm ℤ (ZVec d)) (p n : ℤ) (v : ZVec d) :
    Disjoint ((fun y => p • y) '' Hypershell Q p v n) (LineShell Q p v n) := by
  rw [Set.disjoint_left]
  rintro x ⟨y, _, rfl⟩ ⟨_, hnd, _⟩
  apply hnd
  intro i
  simp

lemma encard_biU {α β : Type*} [DecidableEq α] (D : Finset α) (f : α → Set β)
    (h : ∀ v ∈ D, ∀ w ∈ D, v ≠ w → Disjoint (f v) (f w)) :
    (⋃ v ∈ D, f v).encard = ∑ v ∈ D, (f v).encard := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.encard_union_eq, ih]
    · intro v hv w hw hne
      exact h v (Finset.mem_insert_of_mem hv) w (Finset.mem_insert_of_mem hw) hne
    · rw [Set.disjoint_iUnion₂_right]
      intro w hw
      exact h a (Finset.mem_insert_self _ _) w (Finset.mem_insert_of_mem hw)
        (fun e => ha (e ▸ hw))

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_114515.main := by
  classical
  refine ⟨?_, ?_⟩
  · intro d Q p n v hp hv hQ
    rw [OMA_H_S.shell_eq Q p n v hp hv hQ, Set.encard_union_eq (OMA_H_S.shell_disj Q p n v),
      ((smul_right_injective (ZVec d) hp.ne_zero).injOn).encard_image]
  · intro d Q p n D hp ⟨hD1, hD2⟩
    have hp0 : p ≠ 0 := hp.ne_zero
    have hN : ∀ v ∈ D, (NeighborShell Q p v n).encard =
        (Hypershell Q p v n).encard + (LineShell Q p v n).encard := by
      intro v hv
      rw [OMA_H_S.shell_eq Q p n v hp (hD1 v hv).1 (hD1 v hv).2,
        Set.encard_union_eq (OMA_H_S.shell_disj Q p n v),
        ((smul_right_injective (ZVec d) hp0).injOn).encard_image]
    rw [Finset.sum_congr rfl hN, Finset.sum_add_distrib, add_assoc]
    congr 1
    have hsh : Shell Q (p^2*n) = (fun y => p • y) '' Shell Q n ∪ ⋃ v ∈ D, LineShell Q p v n := by
      ext x
      constructor
      · intro hx
        by_cases hdiv : Divisible p x
        · left
          choose y hy using hdiv
          refine ⟨y, ?_, ?_⟩
          · have e : p • y = x := by funext i; simp [hy i]
            have h1 : Q (p • y) = p * p * Q y := by
              rw [QuadraticMap.map_smul]; simp [smul_eq_mul]
            rw [e] at h1
            have hx' : Q x = p^2 * n := hx
            have : p * p * (Q y - n) = 0 := by rw [mul_sub]; linear_combination -h1 + hx'
            rcases mul_eq_zero.1 this with h | h
            · exact absurd (mul_eq_zero.1 h) (by tauto)
            · exact sub_eq_zero.1 h
          · funext i; simp [hy i]
        · right
          have hQx : p ∣ Q x := by
            have : Q x = p^2 * n := hx
            rw [this]; exact Dvd.dvd.mul_right (dvd_pow_self p two_ne_zero) _
          obtain ⟨v, ⟨hvD, hvl⟩, _⟩ := hD2 x hdiv hQx
          exact Set.mem_biUnion hvD ⟨hx, hvl⟩
      · rintro (⟨y, hy, rfl⟩ | hx)
        · show Q (p • y) = p^2 * n
          rw [QuadraticMap.map_smul]
          have : Q y = n := hy
          rw [this]; simp only [smul_eq_mul]; ring
        · obtain ⟨v, hv, hx⟩ := Set.mem_iUnion₂.1 hx
          exact hx.1
    have hdisj : Disjoint ((fun y => p • y) '' Shell Q n) (⋃ v ∈ D, LineShell Q p v n) := by
      rw [Set.disjoint_iUnion₂_right]
      intro v _
      rw [Set.disjoint_left]
      rintro x ⟨y, _, rfl⟩ ⟨_, hnd, _⟩
      apply hnd
      intro i; simp
    rw [add_comm, hsh, Set.encard_union_eq hdisj,
      ((smul_right_injective (ZVec d) hp0).injOn).encard_image, OMA_H_S.encard_biU]
    intro v hv w hw hne
    rw [Set.disjoint_left]
    rintro x ⟨hq1, hx⟩ ⟨_, hx'⟩
    have hQx : p ∣ Q x := by
      rw [hq1]; exact Dvd.dvd.mul_right (dvd_pow_self p two_ne_zero) _
    obtain ⟨u, _, hu⟩ := hD2 x hx.1 hQx
    exact hne ((hu v ⟨hv, hx⟩).trans (hu w ⟨hw, hx'⟩).symm)

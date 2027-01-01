import OMAStatements.S_arxiv_2401_01315_c2
import Mathlib

namespace OrbW
open OMA.S_arxiv_2401_01315_c2

def Concl (G : Type) [Group G] : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) ∧ ∃ x y, N = Subgroup.closure {x, y}

variable {G : Type} [Group G]

lemma build (S : Set G) (hS : Subgroup.closure S = ⊤) (x y t : G) (hxy : x * y = y * x)
    (hc : ∀ g ∈ S, g * x * g⁻¹ ∈ Subgroup.closure {x, y} ∧ g * y * g⁻¹ ∈ Subgroup.closure {x, y})
    (ho : ∀ g ∈ S, ∃ k : ℕ, 0 < k ∧ g ^ k = 1) (k : ℕ) (hk : 0 < k) (ht : t ^ k = 1)
    (hq : ∀ g ∈ S, ∃ i : ℕ, g⁻¹ * t ^ i ∈ Subgroup.closure {x, y}) : Concl G := by
  set N := Subgroup.closure ({x, y} : Set G) with hN
  have hcomm : ∀ u ∈ N, ∀ v ∈ N, u * v = v * u := by
    have : IsMulCommutative N := Subgroup.isMulCommutative_closure (by
      rintro a (rfl | rfl) b (rfl | rfl)
      · rfl
      · exact hxy
      · exact hxy.symm
      · rfl)
    intro u hu v hv
    exact congrArg Subtype.val (mul_comm' (⟨u, hu⟩ : N) ⟨v, hv⟩)
  have h1 : ∀ g ∈ S, ∀ n ∈ N, g * n * g⁻¹ ∈ N := by
    intro g hg n hn
    have : N ≤ N.comap (MulAut.conj g).toMonoidHom := by
      rw [hN, Subgroup.closure_le]
      rintro a (rfl | rfl)
      · exact (hc g hg).1
      · exact (hc g hg).2
    exact this hn
  have h2 : ∀ g ∈ S, ∀ j : ℕ, ∀ n ∈ N, g ^ j * n * (g ^ j)⁻¹ ∈ N := by
    intro g hg j
    induction j with
    | zero => intro n hn; simpa using hn
    | succ j ih =>
      intro n hn
      have := h1 g hg _ (ih n hn)
      convert this using 1
      (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
  have h3 : ∀ g : G, ∀ n ∈ N, g * n * g⁻¹ ∈ N := by
    intro g
    have hg : g ∈ Subgroup.closure S := by rw [hS]; trivial
    induction hg using Subgroup.closure_induction'' with
    | one => intro n hn; simpa using hn
    | mem a ha => exact h1 a ha
    | inv_mem a ha =>
      obtain ⟨j, hj, hj'⟩ := ho a ha
      have : a⁻¹ = a ^ (j - 1) := by
        rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hj, hj']
      rw [this]; exact h2 a ha _
    | mul a b _ _ iha ihb =>
      intro n hn
      have := iha _ (ihb n hn)
      convert this using 1
      (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
  have hNn : N.Normal := ⟨fun n hn g => h3 g n hn⟩
  refine ⟨N, hNn, ?_, hcomm, x, y, rfl⟩
  have hz : ∀ g : G, (g : G ⧸ N) ∈ Subgroup.zpowers (t : G ⧸ N) := by
    have : (⊤ : Subgroup G) ≤ (Subgroup.zpowers (t : G ⧸ N)).comap (QuotientGroup.mk' N) := by
      rw [← hS, Subgroup.closure_le]
      intro g hg
      obtain ⟨i, hi⟩ := hq g hg
      refine ⟨i, ?_⟩
      have := QuotientGroup.eq.2 hi
      simp only [zpow_natCast]
      rw [← QuotientGroup.mk_pow]
      exact this.symm
    exact fun g => this trivial
  have hf : Finite (Subgroup.zpowers (t : G ⧸ N)) := by
    refine Set.Finite.to_subtype (finite_zpowers.2 ?_)
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨k, hk, by rw [← QuotientGroup.mk_pow, ht]; rfl⟩
  have : Finite (G ⧸ N) := by
    refine Finite.of_surjective (fun z : Subgroup.zpowers (t : G ⧸ N) => (z : G ⧸ N)) ?_
    intro z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    exact ⟨⟨_, hz g⟩, rfl⟩
  exact Subgroup.finiteIndex_of_finite_quotient

lemma mx (x y : G) : x ∈ Subgroup.closure ({x, y} : Set G) := Subgroup.subset_closure (by simp)
lemma my (x y : G) : y ∈ Subgroup.closure ({x, y} : Set G) := Subgroup.subset_closure (by simp)

/-- rotation orders (3,3,3) -/
lemma c333 (a b : G) (hS : Subgroup.closure {a, b} = ⊤) (ha : a ^ 3 = 1) (hb : b ^ 3 = 1) (hab : (a * b) ^ 3 = 1) :
    Concl G := by
  have ab1 : a * b * a = b⁻¹ * a⁻¹ * b⁻¹ := by
    calc a * b * a = (a * b) ^ 3 * (b⁻¹ * a⁻¹ * b⁻¹) := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      _ = _ := by rw [hab, one_mul]
  have ab2 : b * a * b = a⁻¹ * b⁻¹ * a⁻¹ := by
    calc b * a * b = a⁻¹ * (a * b) ^ 3 * (b⁻¹ * a⁻¹) := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      _ = _ := by rw [hab]; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
  have b2 : b⁻¹ * b⁻¹ = b := by
    calc b⁻¹ * b⁻¹ = (b ^ 3)⁻¹ * b := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      _ = b := by rw [hb]; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
  have a2 : a * a = a⁻¹ := by
    calc a * a = a ^ 3 * a⁻¹ := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      _ = a⁻¹ := by rw [ha, one_mul]
  have exy : a * b⁻¹ * (b⁻¹ * a) = a * b * a := by
    calc a * b⁻¹ * (b⁻¹ * a) = a * (b⁻¹ * b⁻¹) * a := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      _ = _ := by rw [b2]
  have inN : a⁻¹ * b⁻¹ * a⁻¹ ∈ Subgroup.closure ({a * b⁻¹, b⁻¹ * a} : Set G) := by
    have := Subgroup.inv_mem _ (Subgroup.mul_mem _ (mx (a * b⁻¹) (b⁻¹ * a)) (my (a * b⁻¹) (b⁻¹ * a)))
    rw [exy] at this
    convert this using 1; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
  refine build {a, b} hS (a * b⁻¹) (b⁻¹ * a) b ?_ ?_ ?_ 3 (by norm_num) hb ?_
  · rw [exy, ab1, ← a2]; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
  · rintro g (rfl | rfl)
    · constructor
      · convert inN using 1; rw [← a2]; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      · convert mx _ _ using 1; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
    · constructor
      · convert inN using 1; rw [← ab2]
        calc g * (a * g⁻¹) * g⁻¹ = g * a * (g⁻¹ * g⁻¹) := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
          _ = _ := by rw [b2]
      · convert mx _ _ using 1; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
  · rintro g (rfl | rfl)
    · exact ⟨3, by norm_num, ha⟩
    · exact ⟨3, by norm_num, hb⟩
  · rintro g (rfl | rfl)
    · refine ⟨1, ?_⟩
      convert Subgroup.inv_mem _ (my (g * b⁻¹) (b⁻¹ * g)) using 1; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
    · exact ⟨1, by simp [Subgroup.one_mem]⟩

/-- rotation orders (2,4,4) -/
lemma c244 (a b : G) (hS : Subgroup.closure {a, b} = ⊤) (ha : a ^ 2 = 1) (hb : b ^ 4 = 1) (hab : (a * b) ^ 4 = 1) :
    Concl G := by
  have ai : a⁻¹ = a := by rw [inv_eq_iff_mul_eq_one, ← sq, ha]
  have b2 : b⁻¹ * b⁻¹ = b * b := by
    calc b⁻¹ * b⁻¹ = (b ^ 4)⁻¹ * (b * b) := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      _ = _ := by rw [hb]; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
  have e1 : b * a * b * a = a * b⁻¹ * a * b⁻¹ := by
    calc b * a * b * a = a⁻¹ * (a * b) ^ 4 * (b⁻¹ * a⁻¹ * b⁻¹) := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      _ = a⁻¹ * b⁻¹ * a⁻¹ * b⁻¹ := by rw [hab]; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      _ = _ := by rw [ai]
  have e2 : a * b * a * b * a = b⁻¹ * a * b⁻¹ := by
    calc a * b * a * b * a = (a * b) ^ 4 * (b⁻¹ * a⁻¹ * b⁻¹) := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      _ = _ := by rw [hab, one_mul, ai]
  have xi : (a * b * b)⁻¹ = b * b * a := by
    calc (a * b * b)⁻¹ = b⁻¹ * b⁻¹ * a⁻¹ := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      _ = _ := by rw [b2, ai]
  have yi : (b * a * b)⁻¹ = b⁻¹ * a * b⁻¹ := by
    calc (b * a * b)⁻¹ = b⁻¹ * a⁻¹ * b⁻¹ := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      _ = _ := by rw [ai]
  refine build {a, b} hS (a * b * b) (b * a * b) b ?_ ?_ ?_ 4 (by norm_num) hb ?_
  · calc a * b * b * (b * a * b) = a * (b ^ 4 * b⁻¹) * a * b := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      _ = a * b⁻¹ * a * b⁻¹ * (b * b) := by rw [hb]; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      _ = b * a * b * a * (b * b) := by rw [e1]
      _ = _ := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
  · rintro g (rfl | rfl)
    · constructor
      · convert Subgroup.inv_mem _ (mx _ _) using 1
        rw [xi, ai]
        calc g * (g * b * b) * g = g ^ 2 * (b * b * g) := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
          _ = _ := by rw [ha, one_mul]
      · convert Subgroup.inv_mem _ (my _ _) using 1
        rw [yi, ai, ← e2]; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
    · constructor
      · convert my _ _ using 1; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      · convert Subgroup.inv_mem _ (mx _ _) using 1
        rw [xi]; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
  · rintro g (rfl | rfl)
    · exact ⟨2, by norm_num, ha⟩
    · exact ⟨4, by norm_num, hb⟩
  · rintro g (rfl | rfl)
    · refine ⟨2, ?_⟩
      convert mx _ _ using 1; rw [ai]; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
    · exact ⟨1, by simp [Subgroup.one_mem]⟩

/-- rotation orders (2,3,6), with generators the half turn `a` and the rotation `t` of order 6 -/
lemma c236 (a t : G) (hS : Subgroup.closure {a, t} = ⊤) (ha : a ^ 2 = 1) (ht : t ^ 6 = 1) (hat : (a * t) ^ 3 = 1) :
    Concl G := by
  have ai : a⁻¹ = a := by rw [inv_eq_iff_mul_eq_one, ← sq, ha]
  have aa : a * a = 1 := by rw [← sq, ha]
  have e1 : a * t⁻¹ * a = t * a * t := by
    calc a * t⁻¹ * a = a⁻¹ * t⁻¹ * a⁻¹ := by rw [ai]
      _ = a⁻¹ * (a * t) ^ 3 * (t⁻¹ * a⁻¹) := by rw [hat]; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      _ = _ := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
  have e2 : a * t * a = t⁻¹ * a * t⁻¹ := by
    calc a * t * a = (a * t) ^ 3 * (t⁻¹ * a⁻¹ * t⁻¹) := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      _ = _ := by rw [hat, one_mul, ai]
  have t3 : (t ^ 3)⁻¹ = t ^ 3 := by rw [inv_eq_iff_mul_eq_one, ← pow_add, ht]
  have xi : (a * t ^ 3)⁻¹ = t ^ 3 * a := by rw [mul_inv_rev, t3, ai]
  have yi : (t * a * t ^ 2)⁻¹ = t⁻¹ * t⁻¹ * a * t⁻¹ := by
    calc (t * a * t ^ 2)⁻¹ = t⁻¹ * t⁻¹ * a⁻¹ * t⁻¹ := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      _ = _ := by rw [ai]
  refine build {a, t} hS (a * t ^ 3) (t * a * t ^ 2) t ?_ ?_ ?_ 6 (by norm_num) ht ?_
  · calc a * t ^ 3 * (t * a * t ^ 2) = a * (t ^ 6 * (t⁻¹ * t⁻¹)) * a * t ^ 2 := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      _ = a * t⁻¹ * (a * a) * t⁻¹ * a * t ^ 2 := by rw [ht, aa]; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      _ = (a * t⁻¹ * a) * (a * t⁻¹ * a) * t ^ 2 := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      _ = (t * a * t) * (t * a * t) * t ^ 2 := by rw [e1]
      _ = _ := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
  · rintro g (rfl | rfl)
    · constructor
      · convert Subgroup.inv_mem _ (mx _ _) using 1
        rw [xi, ai]
        calc g * (g * t ^ 3) * g = g ^ 2 * (t ^ 3 * g) := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
          _ = _ := by rw [ha, one_mul]
      · convert Subgroup.inv_mem _ (my _ _) using 1
        rw [yi, ai]
        calc g * (t * g * t ^ 2) * g = (g * t * g) * t ^ 2 * g := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
          _ = (t⁻¹ * g * t⁻¹) * t ^ 2 * g := by rw [e2]
          _ = t⁻¹ * (g * t * g) := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
          _ = _ := by rw [e2]; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
    · constructor
      · convert my _ _ using 1; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      · convert Subgroup.mul_mem _ (my _ _) (Subgroup.inv_mem _ (mx _ _)) using 1
        rw [xi]
        calc g * (g * a * g ^ 2) * g⁻¹ = g * (g * a * g) := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
          _ = g * (a * g⁻¹ * a) := by rw [e1]
          _ = g * a * (g ^ 6 * g⁻¹) * a := by rw [ht]; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
          _ = _ := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
  · rintro g (rfl | rfl)
    · exact ⟨2, by norm_num, ha⟩
    · exact ⟨6, by norm_num, ht⟩
  · rintro g (rfl | rfl)
    · refine ⟨3, ?_⟩
      convert mx _ _ using 1; rw [ai]
    · exact ⟨1, by simp [Subgroup.one_mem]⟩

/-- rotation orders (2,2,2,2) -/
lemma c2222 (a b c : G) (hS : Subgroup.closure {a, b, c} = ⊤) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1)
    (habc : (a * b * c) ^ 2 = 1) : Concl G := by
  have ai : a⁻¹ = a := by rw [inv_eq_iff_mul_eq_one, ← sq, ha]
  have bi : b⁻¹ = b := by rw [inv_eq_iff_mul_eq_one, ← sq, hb]
  have ci : c⁻¹ = c := by rw [inv_eq_iff_mul_eq_one, ← sq, hc]
  have e1 : b * c * a * b = a * c := by
    calc b * c * a * b = a⁻¹ * (a * b * c) ^ 2 * c⁻¹ := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      _ = _ := by rw [habc, ai, ci, mul_one]
  have e2 : a * b * c * a = c * b := by
    calc a * b * c * a = (a * b * c) ^ 2 * (c⁻¹ * b⁻¹) := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      _ = _ := by rw [habc, one_mul, bi, ci]
  have e3 : c * a * b * c = b * a := by
    calc c * a * b * c = b⁻¹ * a⁻¹ * (a * b * c) ^ 2 := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      _ = _ := by rw [habc, mul_one, ai, bi]
  have xi : (a * b)⁻¹ = b * a := by rw [mul_inv_rev, ai, bi]
  have yi : (b * c)⁻¹ = c * b := by rw [mul_inv_rev, ci, bi]
  refine build {a, b, c} hS (a * b) (b * c) a ?_ ?_ ?_ 2 (by norm_num) ha ?_
  · calc a * b * (b * c) = a * b ^ 2 * c := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      _ = a * c := by rw [hb, mul_one]
      _ = b * c * a * b := e1.symm
      _ = _ := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
  · rintro g (rfl | rfl | rfl)
    · constructor
      · convert Subgroup.inv_mem _ (mx _ _) using 1
        rw [xi, ai, ← mul_assoc, ← sq, ha, one_mul]
      · convert Subgroup.inv_mem _ (my _ _) using 1
        rw [yi, ai, ← e2]; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
    · constructor
      · convert Subgroup.inv_mem _ (mx _ _) using 1
        rw [xi]; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      · convert Subgroup.inv_mem _ (my _ _) using 1
        rw [yi, bi, ← mul_assoc, ← sq, hb, one_mul]
    · constructor
      · convert Subgroup.inv_mem _ (mx _ _) using 1
        rw [xi, ci, ← e3]; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      · convert Subgroup.inv_mem _ (my _ _) using 1
        rw [yi]; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
  · rintro g (rfl | rfl | rfl)
    exacts [⟨2, by norm_num, ha⟩, ⟨2, by norm_num, hb⟩, ⟨2, by norm_num, hc⟩]
  · rintro g (rfl | rfl | rfl)
    · exact ⟨1, by simp [Subgroup.one_mem]⟩
    · refine ⟨1, ?_⟩
      convert Subgroup.inv_mem _ (mx _ _) using 1; rw [xi, bi, pow_one]
    · refine ⟨1, ?_⟩
      convert Subgroup.inv_mem _ (Subgroup.mul_mem _ (mx (a * b) (b * g)) (my (a * b) (b * g))) using 1
      have : a * b * (b * g) = a * g := by
        calc a * b * (b * g) = a * b ^ 2 * g := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
          _ = _ := by rw [hb, mul_one]
      rw [this, mul_inv_rev, ai, pow_one]

/-- `G` is generated by `a b c` with `a b c = 1` and orders dividing `p q r`. -/
def Tri (G : Type) [Group G] (p q r : ℕ) : Prop :=
  ∃ a b c : G, Subgroup.closure {a, b, c} = ⊤ ∧ a * b * c = 1 ∧ a ^ p = 1 ∧ b ^ q = 1 ∧ c ^ r = 1

lemma Tri.rot {p q r : ℕ} (h : Tri G p q r) : Tri G q r p := by
  obtain ⟨a, b, c, h1, h2, h3, h4, h5⟩ := h
  refine ⟨b, c, a, ?_, ?_, h4, h5, h3⟩
  · rw [← h1]; congr 1; ext x; simp; tauto
  · calc b * c * a = a⁻¹ * (a * b * c) * a := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      _ = 1 := by rw [h2]; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))

lemma Tri.swap {p q r : ℕ} (h : Tri G p q r) : Tri G q p r := by
  obtain ⟨a, b, c, h1, h2, h3, h4, h5⟩ := h
  refine ⟨b, b⁻¹ * a * b, c, ?_, ?_, h4, ?_, h5⟩
  · rw [eq_top_iff, ← h1, Subgroup.closure_le]
    have hb : b ∈ Subgroup.closure ({b, b⁻¹ * a * b, c} : Set G) := Subgroup.subset_closure (by simp)
    rintro x (rfl | rfl | rfl)
    · have := Subgroup.mul_mem _ (Subgroup.mul_mem _ hb (Subgroup.subset_closure (by simp : b⁻¹ * x * b ∈ _)))
        (Subgroup.inv_mem _ hb)
      have e : b * (b⁻¹ * x * b) * b⁻¹ = x := by (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
      rwa [e] at this
    · exact hb
    · exact Subgroup.subset_closure (by simp)
  · rw [← h2]; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))
  · have := conj_pow (i := p) (a := b⁻¹) (b := a)
    rw [inv_inv] at this
    rw [this, h3]; (first
        | (simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
            inv_mul_cancel, mul_inv_cancel, mul_one, mul_inv_rev, inv_inv, inv_one]; done)
        | (group; done))

lemma Tri.two {p q r : ℕ} (h : Tri G p q r) : ∃ a b : G, Subgroup.closure {a, b} = ⊤ ∧ a ^ p = 1 ∧ b ^ q = 1 ∧ (a * b) ^ r = 1 := by
  obtain ⟨a, b, c, h1, h2, h3, h4, h5⟩ := h
  have hc : c = (a * b)⁻¹ := eq_inv_of_mul_eq_one_right h2
  refine ⟨a, b, ?_, h3, h4, ?_⟩
  · rw [eq_top_iff, ← h1, Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact mx _ _
    · exact my _ _
    · rw [hc]; exact Subgroup.inv_mem _ (Subgroup.mul_mem _ (mx _ _) (my _ _))
  · rw [hc, inv_pow, inv_eq_one] at h5; exact h5

lemma t333 (h : Tri G 3 3 3) : Concl G := by
  obtain ⟨a, b, h1, h2, h3, h4⟩ := h.two; exact c333 a b h1 h2 h3 h4
lemma t244 (h : Tri G 2 4 4) : Concl G := by
  obtain ⟨a, b, h1, h2, h3, h4⟩ := h.two; exact c244 a b h1 h2 h3 h4
lemma t263 (h : Tri G 2 6 3) : Concl G := by
  obtain ⟨a, b, h1, h2, h3, h4⟩ := h.two; exact c236 a b h1 h2 h3 h4

lemma bnd (p q r : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) (h : q * r + p * r + p * q = p * q * r) : p ≤ 6 := by
  by_contra hc
  push Not at hc
  rcases eq_or_lt_of_le hq with rfl | hq
  · have : 3 ≤ r := by by_contra h'; have : r = 2 := by omega
                       subst this; omega
    nlinarith
  rcases eq_or_lt_of_le hr with rfl | hr
  · nlinarith
  have h1 : 3 * q + 3 * r ≤ q * r + 9 := by nlinarith
  have h2 : 7 * (q * r) ≤ p * (q * r) := Nat.mul_le_mul_right _ hc
  have h3 : p * (q * r - q - r) = q * r := by
    have : q + r ≤ q * r := by nlinarith
    zify [this, (by omega : q ≤ q * r), (by omega : r ≤ q * r - q)]
    zify at h
    linarith
  have h4 : 7 * (q * r - q - r) ≤ p * (q * r - q - r) := Nat.mul_le_mul_right _ hc
  rw [h3] at h4
  omega

lemma tri (p q r : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) (h : q * r + p * r + p * q = p * q * r) (H : Tri G p q r) :
    Concl G := by
  have b1 := bnd p q r hp hq hr h
  have b2 := bnd q r p hq hr hp (by linarith)
  have b3 := bnd r p q hr hp hq (by linarith)
  interval_cases p <;> interval_cases q <;> interval_cases r <;> first
    | (exfalso; revert h; norm_num; done)
    | exact t333 H
    | exact t244 H
    | exact t244 H.rot
    | exact t244 H.rot.rot
    | exact t263 H
    | exact t263 H.rot
    | exact t263 H.rot.rot
    | exact t263 H.swap
    | exact t263 H.swap.rot
    | exact t263 H.swap.rot.rot

end OrbW

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_01315_c2.main := by
  intro r m hm hs
  change OrbW.Concl (OMA.S_arxiv_2401_01315_c2.OrbifoldGroup m)
  have hlo : ∀ i, (1 : ℚ) / 2 ≤ 1 - 1 / (m i : ℚ) := by
    intro i
    have h2 : (2 : ℚ) ≤ m i := by exact_mod_cast hm i
    have : 1 / (m i : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    linarith
  have hhi : ∀ i, 1 - 1 / (m i : ℚ) < 1 := by
    intro i
    have h2 : (0 : ℚ) < m i := by exact_mod_cast (by have := hm i; omega : 0 < m i)
    have : 0 < 1 / (m i : ℚ) := by positivity
    linarith
  have r4 : r ≤ 4 := by
    have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin r))) => hlo i
    rw [hs] at this
    simp at this
    have : (r : ℚ) ≤ 4 := by linarith
    exact_mod_cast this
  have r3 : 3 ≤ r := by
    by_contra hc
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin r))) => (hhi i).le
    have hr : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | h
      · simp at hs
      · exact h
    have h2 := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin r))) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
      fun i _ => hhi i
    rw [hs] at h2
    simp at h2
    have : (2 : ℕ) < r := by exact_mod_cast h2
    omega
  let R : Set (FreeGroup (Fin r)) := {w | ∃ i, w = FreeGroup.of i ^ m i} ∪ {(List.ofFn fun i : Fin r => FreeGroup.of i).prod}
  let g : Fin r → PresentedGroup R := fun i => PresentedGroup.of i
  have hg : ∀ i, g i ^ m i = 1 := by
    intro i
    have : (PresentedGroup.mk R) (FreeGroup.of i ^ m i) = 1 := PresentedGroup.one_of_mem (Or.inl ⟨i, rfl⟩)
    rwa [map_pow] at this
  have hp : (List.ofFn g).prod = 1 := by
    have : (PresentedGroup.mk R) (List.ofFn fun i : Fin r => FreeGroup.of i).prod = 1 :=
      PresentedGroup.one_of_mem (Or.inr rfl)
    rw [map_list_prod, List.map_ofFn] at this
    exact this
  have hgen : Subgroup.closure (Set.range g) = ⊤ := PresentedGroup.closure_range_of R
  change OrbW.Concl (PresentedGroup R)
  clear_value g
  obtain rfl | rfl : r = 3 ∨ r = 4 := by omega
  · have hr : Set.range g = {g 0, g 1, g 2} := by
      ext x; simp [Fin.exists_fin_succ, eq_comm]
    rw [hr] at hgen
    refine OrbW.tri (m 0) (m 1) (m 2) (hm 0) (hm 1) (hm 2) ?_
      ⟨g 0, g 1, g 2, hgen, by simpa [List.ofFn_succ, mul_assoc] using hp, hg 0, hg 1, hg 2⟩
    have a0 : (m 0 : ℚ) ≠ 0 := by have := hm 0; positivity
    have a1 : (m 1 : ℚ) ≠ 0 := by have := hm 1; positivity
    have a2 : (m 2 : ℚ) ≠ 0 := by have := hm 2; positivity
    rw [Fin.sum_univ_three] at hs
    field_simp at hs
    have : (m 1 : ℚ) * m 2 + m 0 * m 2 + m 0 * m 1 = m 0 * m 1 * m 2 := by linarith
    exact_mod_cast this
  · have hr : Set.range g = {g 0, g 1, g 2, g 3} := by
      ext x; simp [Fin.exists_fin_succ, eq_comm]
    have hm2 : ∀ i, m i = 2 := by
      intro i
      have h1 : ∀ i, 1 - 1 / (m i : ℚ) = 1 / 2 := by
        have := (Finset.sum_eq_sum_iff_of_le fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => hlo i).1
          (by rw [hs]; simp; norm_num)
        exact fun i => (this i (Finset.mem_univ i)).symm
      have h2 : (m i : ℚ)⁻¹ = 2⁻¹ := by have := h1 i; rw [one_div] at this; linarith
      exact_mod_cast inv_injective h2
    have hp' : g 0 * g 1 * g 2 * g 3 = 1 := by simpa [List.ofFn_succ, mul_assoc] using hp
    have h3 : g 3 = (g 0 * g 1 * g 2)⁻¹ := eq_inv_of_mul_eq_one_right hp'
    have q := hg
    simp only [hm2] at q
    refine OrbW.c2222 (g 0) (g 1) (g 2) ?_ (q 0) (q 1) (q 2) ?_
    · rw [eq_top_iff, ← hgen, hr, Subgroup.closure_le]
      have m0 : g 0 ∈ Subgroup.closure ({g 0, g 1, g 2} : Set _) := Subgroup.subset_closure (by simp)
      have m1 : g 1 ∈ Subgroup.closure ({g 0, g 1, g 2} : Set _) := Subgroup.subset_closure (by simp)
      have m2 : g 2 ∈ Subgroup.closure ({g 0, g 1, g 2} : Set _) := Subgroup.subset_closure (by simp)
      rintro x (rfl | rfl | rfl | rfl)
      · exact m0
      · exact m1
      · exact m2
      · rw [h3]; exact Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ m0 m1) m2)
    · have := q 3
      rwa [h3, inv_pow, inv_eq_one] at this

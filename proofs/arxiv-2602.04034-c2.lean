import OMAStatements.S_arxiv_2602_04034_c2
import Mathlib

namespace ClonoidZ2Aux

open OMA.S_arxiv_2602_04034_c2

/-- functions all of whose (d+1)-fold finite differences vanish -/
def Cd (d : ℕ) : (n : ℕ) → Set ((Fin n → ZMod 2) → ZMod 2) := fun n =>
  {f | ∀ (x : Fin n → ZMod 2) (y : Fin (d + 1) → Fin n → ZMod 2),
    ∑ s : Fin (d + 1) → ZMod 2, f (x + ∑ k, s k • y k) = 0}

lemma Cd_clonoid (d : ℕ) : IsClonoid (Cd d) := by
  refine ⟨fun n x y => by simp, fun n f g hf hg x y => ?_, fun n m f L hf x y => ?_⟩
  · simp only [Pi.add_apply, Finset.sum_add_distrib, hf x y, hg x y, add_zero]
  · have := hf (L x) (fun k => L (y k))
    simpa [map_add, map_sum, map_smul] using this

lemma two_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide

lemma mem_Cd_of_large (d n : ℕ) (h : 2 ^ n < d + 1) (f : (Fin n → ZMod 2) → ZMod 2) :
    f ∈ Cd d n := by
  classical
  intro x y
  obtain ⟨i, j, hij, hy⟩ := Fintype.exists_ne_map_eq_of_card_lt y (by simpa using h)
  let δ : Fin (d + 1) → ZMod 2 := Pi.single i 1 + Pi.single j 1
  have hδ : ∑ k, δ k • y k = 0 := by
    simp only [δ, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    simp [Pi.single_apply, hy]
    funext t; simp [two_add_self]
  have hne : δ ≠ 0 := by
    intro h0
    have := congrFun h0 i
    simp [δ, Pi.single_apply, hij] at this
  refine Finset.sum_involution (fun s _ => s + δ) (fun s _ => ?_) (fun s _ _ => ?_)
    (fun s _ => Finset.mem_univ _) (fun s _ => ?_)
  · have : ∑ k, (s + δ) k • y k = ∑ k, s k • y k := by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hδ, add_zero]
    rw [this]; exact two_add_self _
  · intro h2
    apply hne
    have := congrArg (fun t => t - s) h2
    simpa using this
  · funext k; simp [add_assoc, two_add_self]

lemma not_mem_Cd (d : ℕ) : (fun x : Fin (d + 1) → ZMod 2 => ∏ j, x j) ∉ Cd d (d + 1) := by
  classical
  intro h
  have := h 0 (fun k => Pi.single k 1)
  have e : ∀ s : Fin (d + 1) → ZMod 2, (0 : Fin (d + 1) → ZMod 2) +
      ∑ k, s k • (Pi.single k 1 : Fin (d + 1) → ZMod 2) = s := by
    intro s; rw [zero_add]; exact (pi_eq_sum_univ' s).symm
  simp only [e] at this
  rw [← Fintype.prod_sum (fun (_ : Fin (d + 1)) (a : ZMod 2) => a)] at this
  have h1 : ∑ a : ZMod 2, a = 1 := by decide
  rw [h1] at this
  simp at this

/-- a fast-growing sequence -/
def seq : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 ^ (seq k + 1)

lemma seq_strictMono : StrictMono seq := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  show seq k < 2 ^ (seq k + 1)
  have := Nat.lt_two_pow_self (n := seq k + 1)
  omega

lemma seq_inj : Function.Injective (fun k => Cd (seq k)) := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hle : seq (i + 1) ≤ seq j := seq_strictMono.monotone h
    have hm := mem_Cd_of_large (seq j) (seq i + 1)
      (by show 2 ^ (seq i + 1) < seq j + 1; have : seq (i+1) = 2 ^ (seq i + 1) := rfl; omega)
      (fun x => ∏ t, x t)
    have : Cd (seq j) = Cd (seq i) := hij.symm
    rw [this] at hm
    exact not_mem_Cd _ hm
  · have hle : seq (j + 1) ≤ seq i := seq_strictMono.monotone h
    have hm := mem_Cd_of_large (seq i) (seq j + 1)
      (by show 2 ^ (seq j + 1) < seq i + 1; have : seq (j+1) = 2 ^ (seq j + 1) := rfl; omega)
      (fun x => ∏ t, x t)
    have : Cd (seq i) = Cd (seq j) := hij
    rw [this] at hm
    exact not_mem_Cd _ hm

end ClonoidZ2Aux

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_04034_c2.main := by
  have := Set.infinite_range_of_injective ClonoidZ2Aux.seq_inj
  refine this.mono ?_
  rintro _ ⟨k, rfl⟩
  exact ClonoidZ2Aux.Cd_clonoid _

import OMAStatements.S_mo_135173
import Mathlib
-- Credit: @pankajarm

namespace X229w1B
open OMA.S_mo_135173

theorem finSum3 {K : Type} [AddCommMonoid K] (f : Fin 3 → K) : finSum f = f 0 + f 1 + f 2 := by
  simp [finSum]

@[simp] theorem so3v_000 (K : Type) [Field K] : so3Law (K := K) 0 0 0 = 0 := rfl
@[simp] theorem so3v_001 (K : Type) [Field K] : so3Law (K := K) 0 0 1 = 0 := rfl
@[simp] theorem so3v_002 (K : Type) [Field K] : so3Law (K := K) 0 0 2 = 0 := rfl
@[simp] theorem so3v_010 (K : Type) [Field K] : so3Law (K := K) 0 1 0 = 0 := rfl
@[simp] theorem so3v_011 (K : Type) [Field K] : so3Law (K := K) 0 1 1 = 0 := rfl
@[simp] theorem so3v_012 (K : Type) [Field K] : so3Law (K := K) 0 1 2 = 1 := rfl
@[simp] theorem so3v_020 (K : Type) [Field K] : so3Law (K := K) 0 2 0 = 0 := rfl
@[simp] theorem so3v_021 (K : Type) [Field K] : so3Law (K := K) 0 2 1 = -1 := rfl
@[simp] theorem so3v_022 (K : Type) [Field K] : so3Law (K := K) 0 2 2 = 0 := rfl
@[simp] theorem so3v_100 (K : Type) [Field K] : so3Law (K := K) 1 0 0 = 0 := rfl
@[simp] theorem so3v_101 (K : Type) [Field K] : so3Law (K := K) 1 0 1 = 0 := rfl
@[simp] theorem so3v_102 (K : Type) [Field K] : so3Law (K := K) 1 0 2 = -1 := rfl
@[simp] theorem so3v_110 (K : Type) [Field K] : so3Law (K := K) 1 1 0 = 0 := rfl
@[simp] theorem so3v_111 (K : Type) [Field K] : so3Law (K := K) 1 1 1 = 0 := rfl
@[simp] theorem so3v_112 (K : Type) [Field K] : so3Law (K := K) 1 1 2 = 0 := rfl
@[simp] theorem so3v_120 (K : Type) [Field K] : so3Law (K := K) 1 2 0 = 1 := rfl
@[simp] theorem so3v_121 (K : Type) [Field K] : so3Law (K := K) 1 2 1 = 0 := rfl
@[simp] theorem so3v_122 (K : Type) [Field K] : so3Law (K := K) 1 2 2 = 0 := rfl
@[simp] theorem so3v_200 (K : Type) [Field K] : so3Law (K := K) 2 0 0 = 0 := rfl
@[simp] theorem so3v_201 (K : Type) [Field K] : so3Law (K := K) 2 0 1 = 1 := rfl
@[simp] theorem so3v_202 (K : Type) [Field K] : so3Law (K := K) 2 0 2 = 0 := rfl
@[simp] theorem so3v_210 (K : Type) [Field K] : so3Law (K := K) 2 1 0 = -1 := rfl
@[simp] theorem so3v_211 (K : Type) [Field K] : so3Law (K := K) 2 1 1 = 0 := rfl
@[simp] theorem so3v_212 (K : Type) [Field K] : so3Law (K := K) 2 1 2 = 0 := rfl
@[simp] theorem so3v_220 (K : Type) [Field K] : so3Law (K := K) 2 2 0 = 0 := rfl
@[simp] theorem so3v_221 (K : Type) [Field K] : so3Law (K := K) 2 2 1 = 0 := rfl
@[simp] theorem so3v_222 (K : Type) [Field K] : so3Law (K := K) 2 2 2 = 0 := rfl

theorem so3_lie (K : Type) [Field K] : IsLieLaw (so3Law (K := K)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i k; fin_cases i <;> fin_cases k <;> simp
  · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  · intro i j l m
    fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;>
      simp only [Fin.reduceFinMk, Fin.isValue, jacobi, finSum3] <;> simp

theorem so3_killing (K : Type) [Field K] (i j : Fin 3) :
    OMA.S_mo_135173.killingForm (so3Law (K := K)) i j = if i = j then (-2 : K) else 0 := by
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue, OMA.S_mo_135173.killingForm, finSum3] <;> norm_num [Fin.ext_iff]

theorem so3_rigid (K : Type) [Field K] (h2 : (2 : K) ≠ 0) :
    IsInfinitesimallyRigid (so3Law (K := K)) := by
  rintro ω ⟨⟨hA, hB⟩, hC⟩
  have hB1 : ∀ k, ω 1 0 k = - ω 0 1 k := fun k => by linear_combination hB 1 0 k
  have hB2 : ∀ k, ω 2 0 k = - ω 0 2 k := fun k => by linear_combination hB 2 0 k
  have hB3 : ∀ k, ω 2 1 k = - ω 1 2 k := fun k => by linear_combination hB 2 1 k
  have r1 : ω 0 1 0 = ω 1 2 2 := by
    have := hC 0 2 1 1
    simp only [Fin.isValue, ceTwoCoboundary, finSum3] at this
    simp [hA, hB1, hB2, hB3] at this
    linear_combination this
  have r2 : ω 0 1 1 = - ω 0 2 2 := by
    have := hC 0 1 2 0
    simp only [Fin.isValue, ceTwoCoboundary, finSum3] at this
    simp [hA, hB1, hB2, hB3] at this
    linear_combination this
  have r3 : ω 0 2 0 = - ω 1 2 1 := by
    have := hC 0 1 2 2
    simp only [Fin.isValue, ceTwoCoboundary, finSum3] at this
    simp [hA, hB1, hB2, hB3] at this
    linear_combination -this
  refine ⟨fun i j => ![![ω 0 1 2 / 2 - ω 0 2 1 / 2, - ω 1 2 1, - ω 1 2 2],
      ![0, ω 0 1 2 / 2 + ω 1 2 0 / 2, ω 0 2 2],
      ![0, 0, ω 1 2 0 / 2 - ω 0 2 1 / 2]] i j, ?_⟩
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.reduceFinMk, Fin.isValue, ceCoboundary, finSum3] <;> simp [hA, hB1, hB2, hB3, r1, r2, r3] <;> field_simp <;> ring

end X229w1B

namespace X229w1B
open OMA.S_mo_135173

theorem orbits_inj : ∀ (X I : Type) (IsOpen : (X → Prop) → Prop) (m : ℕ) (C : Fin m → X → Prop)
        (O : I → X → Prop),
        (∀ x, ∃ k, C k x) →
        (∀ k U V, IsOpen U → IsOpen V →
          (∃ x, C k x ∧ U x) → (∃ x, C k x ∧ V x) → ∃ x, C k x ∧ U x ∧ V x) →
        (∀ a, (∃ x, O a x) ∧ IsOpen (O a)) →
        (∀ a b x, O a x → O b x → a = b) →
        ∃ f : I → Fin m, Function.Injective f := by
  intro X I IsOpen m C O hcov hirr hO hdisj
  choose x hx using fun a => (hO a).1
  choose k hk using fun a => hcov (x a)
  refine ⟨k, ?_⟩
  intro a b hab
  obtain ⟨y, _, hya, hyb⟩ := hirr (k a) (O a) (O b) (hO a).2 (hO b).2
    ⟨x a, hk a, hx a⟩ ⟨x b, hab ▸ hk b, hx b⟩
  exact hdisj a b y hya hyb

theorem sigma_inj : ∀ (I : ℕ → Type) (m : ℕ → ℕ),
        (∀ n, ∃ f : I n → Fin (m n), Function.Injective f) →
        ∃ g : (n : ℕ) × I n → ℕ, Function.Injective g := by
  intro I m h
  choose f hf using h
  refine ⟨fun p => Nat.pair p.1 (f p.1 p.2), ?_⟩
  rintro ⟨n1, a1⟩ ⟨n2, a2⟩ he
  simp only at he
  have h1 := congrArg Nat.unpair he
  simp only [Nat.unpair_pair, Prod.mk.injEq] at h1
  obtain ⟨rfl, h2⟩ := h1
  have := hf n1 (Fin.ext h2)
  subst this; rfl

theorem enc_exists : ∃ enc :
        (ssIdx : ℕ) × (r : ℕ) × (centerKernel : List (List (ℕ × ℕ) × ℕ)) ×
        (d : ℕ) × (Fin d → Fin d → Fin d) × (Fin d → ℕ) × (Fin d → Fin d → ℕ) → ℕ,
      Function.Injective enc :=
  Countable.exists_injective_nat _

end X229w1B

namespace X229w1B
open OMA.S_mo_135173 Finset

theorem finSum_eq {K : Type*} [AddCommMonoid K] : ∀ {n : ℕ} (f : Fin n → K), finSum f = ∑ i, f i
  | 0, _ => by simp [finSum]
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, ← finSum_eq (fun i : Fin n => f i.castSucc)]
    rfl

theorem rot3 {K : Type*} [AddCommMonoid K] {n : ℕ} (h : Fin n → Fin n → Fin n → K) :
    ∑ p, ∑ q, ∑ t, h p q t = ∑ a, ∑ b, ∑ c, h b c a := by
  rw [Finset.sum_congr rfl (fun p _ => Finset.sum_comm)]
  rw [Finset.sum_comm]

theorem two_cocycle {K : Type} [CommRing K] {n : ℕ} (c : Fin n → Fin n → Fin n → K)
    (hJ : ∀ i j l m, jacobi c i j l m = 0) (φ : Fin n → Fin n → K) (i j l m : Fin n) :
    ceTwoCoboundary c (ceCoboundary c φ) i j l m = 0 := by
  let js : Fin n → Fin n → Fin n → Fin n → Fin n → K := fun i j l m r =>
    c i j r * c r l m + c j l r * c r i m + c l i r * c r j m
  have hJ' : ∀ i j l m, ∑ r, js i j l m r = 0 := fun i j l m => by
    have := hJ i j l m; simp only [jacobi, finSum_eq] at this; exact this
  let P : Fin n → Fin n → K := fun r s =>
    -c i j s * φ s r * c r l m - c j l s * φ s r * c r i m - c l i s * φ s r * c r j m
  let G : Fin n → Fin n → K := fun r s =>
    φ i s * js s j l m r + φ j s * js s l i m r + φ l s * js s i j m r - js i j l s r * φ s m
  have e1 : ceTwoCoboundary c (ceCoboundary c φ) i j l m =
      ∑ r, ∑ s, (G r s + P r s - P s r) := by
    simp only [ceTwoCoboundary, ceCoboundary, finSum_eq, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
    simp only [G, P, js]; ring
  have e2 : ∑ r, ∑ s, (G r s + P r s - P s r) = ∑ r, ∑ s, G r s := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun r s => P s r)]; ring
  have e3 : ∑ r, ∑ s, G r s = ∑ s, (φ i s * ∑ r, js s j l m r + φ j s * ∑ r, js s l i m r +
      φ l s * ∑ r, js s i j m r - (∑ r, js i j l s r) * φ s m) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp only [G, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
  rw [e1, e2, e3]
  simp [hJ']

end X229w1B

namespace X229w1B
open OMA.S_mo_135173 Finset

theorem glAct_sum {K : Type} [CommRing K] {n : ℕ} (g ginv : Fin n → Fin n → K)
    (c : Fin n → Fin n → Fin n → K) (i j k : Fin n) :
    glAct g ginv c i j k = ∑ p, ∑ q, ∑ r, g i p * g j q * c p q r * ginv r k := by
  simp only [glAct, finSum_eq]

theorem gl_alt_swap {K : Type} [CommRing K] {n : ℕ} (g ginv : Fin n → Fin n → K)
    (c : Fin n → Fin n → Fin n → K) (hc : ∀ i j k, c i j k + c j i k = 0) (i j k : Fin n) :
    glAct g ginv c j i k = - glAct g ginv c i j k := by
  rw [glAct_sum, glAct_sum, Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun r _ => ?_)))
  have := hc a b r
  linear_combination (g j b * g i a * ginv r k) * this

theorem gl_alt_diag {K : Type} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (g ginv : Fin n → Fin n → K)
    (c : Fin n → Fin n → Fin n → K) (hc : ∀ i j k, c i j k + c j i k = 0) (i k : Fin n) :
    glAct g ginv c i i k = 0 := by
  have h := gl_alt_swap g ginv c hc i i k
  have : (2 : K) * glAct g ginv c i i k = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' h2
  · exact h'

theorem gl_contr {K : Type} [CommRing K] {n : ℕ} (g ginv : Fin n → Fin n → K)
    (c : Fin n → Fin n → Fin n → K) (hinv : matMul ginv g = matId) (i j l m : Fin n) :
    ∑ r, glAct g ginv c i j r * glAct g ginv c r l m =
      ∑ p, ∑ q, ∑ t, g i p * g j q * g l t *
        ∑ u, (∑ s, c p q s * c s t u) * ginv u m := by
  let W : Fin n → K := fun a => ∑ t, ∑ u, g l t * c a t u * ginv u m
  have hrow : ∀ r, glAct g ginv c r l m = ∑ a, g r a * W a := by
    intro r
    rw [glAct_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [W, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun u _ => ?_))
    ring
  have hδ : ∀ s a, ∑ r, ginv s r * g r a = if s = a then 1 else 0 := by
    intro s a
    have := congrFun (congrFun hinv s) a
    simp only [matMul, matId, finSum_eq] at this
    exact this
  have hcol : ∀ s, ∑ r, ginv s r * glAct g ginv c r l m = W s := by
    intro s
    simp only [hrow, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ a, ∑ r, ginv s r * (g r a * W a) = (if s = a then 1 else 0) * W a := by
      intro a; rw [← hδ s a, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun r _ => by ring)
    simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hleft : ∀ r, glAct g ginv c i j r = ∑ s, (∑ p, ∑ q, g i p * g j q * c p q s) * ginv s r := by
    intro r
    rw [glAct_sum, rot3]
    simp only [Finset.sum_mul]
  calc ∑ r, glAct g ginv c i j r * glAct g ginv c r l m
      = ∑ r, ∑ s, (∑ p, ∑ q, g i p * g j q * c p q s) * (ginv s r * glAct g ginv c r l m) := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [hleft, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun s _ => by ring)
    _ = ∑ s, (∑ p, ∑ q, g i p * g j q * c p q s) * W s := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [← Finset.mul_sum, hcol]
    _ = ∑ s, ∑ p, ∑ q, g i p * g j q * (c p q s * W s) := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => by ring))
    _ = ∑ p, ∑ q, ∑ s, g i p * g j q * (c p q s * W s) := by
        rw [rot3 (fun p q s => g i p * g j q * (c p q s * W s))]
    _ = ∑ p, ∑ q, ∑ t, g i p * g j q * g l t *
        ∑ u, (∑ s, c p q s * c s t u) * ginv u m := by
        refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
        simp only [W, Finset.mul_sum, Finset.sum_mul]
        rw [rot3 (fun t u s => g i p * g j q * g l t * (c p q s * c s t u * ginv u m))]
        exact Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ =>
          Finset.sum_congr rfl (fun u _ => by ring)))

theorem gl_jacobi {K : Type} [CommRing K] {n : ℕ} (g ginv : Fin n → Fin n → K)
    (c : Fin n → Fin n → Fin n → K) (hJ : ∀ i j l m, jacobi c i j l m = 0)
    (hinv : matMul ginv g = matId) (i j l m : Fin n) :
    jacobi (glAct g ginv c) i j l m = 0 := by
  let Q : Fin n → Fin n → Fin n → K := fun p q t => ∑ u, (∑ s, c p q s * c s t u) * ginv u m
  have hQ : ∀ p q t, Q p q t + Q q t p + Q t p q = 0 := by
    intro p q t
    have : Q p q t + Q q t p + Q t p q = ∑ u, jacobi c p q t u * ginv u m := by
      simp only [Q, jacobi, finSum_eq, ← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun s _ => by ring))
    rw [this]; simp [hJ]
  have e : jacobi (glAct g ginv c) i j l m =
      ∑ p, ∑ q, ∑ t, g i p * g j q * g l t * (Q p q t + Q q t p + Q t p q) := by
    simp only [jacobi, finSum_eq, Finset.sum_add_distrib]
    rw [gl_contr g ginv c hinv, gl_contr g ginv c hinv, gl_contr g ginv c hinv]
    rw [rot3 (fun p q t => g j p * g l q * g i t * Q p q t)]
    rw [rot3 (fun p q t => g l p * g i q * g j t * Q p q t)]
    rw [rot3 (fun a b c => g l b * g i c * g j a * Q b c a)]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ =>
      Finset.sum_congr rfl (fun t _ => ?_)))
    simp only [Q]; ring
  rw [e]; simp [hQ]

end X229w1B

namespace X229w1B
open OMA.S_mo_135173

theorem final : type_of% @OMA.S_mo_135173.main := by
  refine ⟨?_, ?_, ⟨orbits_inj, sigma_inj⟩, enc_exists⟩
  · intro K _ h2 n c hc
    refine ⟨fun g ginv _ hinv => ⟨⟨fun i k => gl_alt_diag h2 g ginv c hc.1.2 i k, fun i j k => ?_⟩,
      fun i j l m => gl_jacobi g ginv c hc.2 hinv i j l m⟩, fun φ => ⟨⟨?_, ?_⟩, ?_⟩⟩
    · rw [gl_alt_swap g ginv c hc.1.2 i j k]; ring
    · intro i k
      simp only [ceCoboundary, finSum_eq]
      refine Finset.sum_eq_zero (fun r _ => ?_)
      have := hc.1.2 i r k
      linear_combination (φ i r) * this - (φ r k) * hc.1.1 i r
    · intro i j k
      simp only [ceCoboundary, finSum_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun r _ => ?_)
      linear_combination (φ j r) * hc.1.2 r i k + (φ i r) * hc.1.2 j r k - (φ r k) * hc.1.2 i j r
    · exact fun i j l m => two_cocycle c hc.2 φ i j l m
  · intro K _ h2
    exact ⟨so3_lie K, so3_killing K, so3_rigid K h2⟩

end X229w1B

theorem OMA.solution : type_of% @OMA.S_mo_135173.main := X229w1B.final

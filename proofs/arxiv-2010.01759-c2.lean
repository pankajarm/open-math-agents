import OMAStatements.S_arxiv_2010_01759_c2
import Mathlib

namespace Kat
open OMA.S_arxiv_2010_01759_c2

lemma mono_mul {l : ℕ} (γ δ : Fin l → ℤ) : mono γ * mono δ = mono (γ + δ) := by
  simp [mono, AddMonoidAlgebra.single_mul_single]

lemma evalK_mono {l : ℕ} (γ : Fin l → ℤ) : evalK (mono γ) = ∏ j : Fin l, kk j (γ j) := by
  simp [evalK, mono, AddMonoidAlgebra.liftNC_single]

lemma h_neg {m : ℤ} (hm : m < 0) : h m = 0 := by simp [h, hm]

lemma kk_zero (m : ℤ) : kk 0 m = h m := by
  unfold kk
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · simp

lemma kk_neg (r : ℕ) {m : ℤ} (hm : m < 0) : kk r m = 0 := by
  unfold kk
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [h_neg (by omega), mul_zero]

/-- Pascal's rule -/
lemma kk_succ (r : ℕ) (m : ℤ) : kk (r + 1) m - kk (r + 1) (m - 1) = kk r m := by
  rcases lt_or_ge m 0 with hm | hm
  · rw [kk_neg _ hm, kk_neg _ hm, kk_neg _ (by omega), sub_zero]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  cases n with
  | zero =>
    rw [kk_neg (r + 1) (m := ((0 : ℕ) : ℤ) - 1) (by norm_num)]
    simp [kk]
  | succ n =>
    unfold kk
    rw [show (((n + 1 : ℕ) : ℤ)).toNat = n + 1 by simp, show (((n + 1 : ℕ) : ℤ) - 1).toNat = n by simp]
    rw [Finset.sum_range_succ', Finset.sum_range_succ' _ (n + 1), add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have e1 : ((n + 1 : ℕ) : ℤ) - 1 - (i : ℤ) = ((n + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e1, ← sub_mul]
      congr 1
      rw [show r + 1 + (i + 1) - 1 = (r + i) + 1 by omega, show r + 1 + i - 1 = r + i by omega,
        show r + (i + 1) - 1 = r + i by omega, Nat.choose_succ_succ]
      push_cast; ring
    · simp

/-- pushing the remaining lowering operators through -/
lemma lower {l : ℕ} (k : ℤ) (S : Finset (Fin l)) : ∀ γ : Fin l → ℤ,
    evalK ((∏ j ∈ S, (1 - mono (-unit j.succ))) * mono (Fin.cons k γ : Fin (l + 1) → ℤ)) =
      h k * ∏ j : Fin l, (if j ∈ S then kk j (γ j) else kk (j + 1) (γ j)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro γ
    rw [Finset.prod_empty, one_mul, evalK_mono, Fin.prod_univ_succ]
    simp [kk_zero]
  | insert a S ha ih =>
    intro γ
    rw [Finset.prod_insert ha]
    have e : (1 - mono (-unit a.succ)) * (∏ j ∈ S, (1 - mono (-unit j.succ))) * mono (Fin.cons k γ : Fin (l + 1) → ℤ) =
        (∏ j ∈ S, (1 - mono (-unit j.succ))) * mono (Fin.cons k γ : Fin (l + 1) → ℤ) -
        (∏ j ∈ S, (1 - mono (-unit j.succ))) * mono (Fin.cons k (γ - unit a) : Fin (l + 1) → ℤ) := by
      have e2 : (Fin.cons k (γ - unit a) : Fin (l + 1) → ℤ) = -unit a.succ + (Fin.cons k γ : Fin (l + 1) → ℤ) := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [unit]
        · by_cases hi : i = a
          · subst hi; simp [unit]; ring
          · simp [unit, hi]
      rw [e2, ← mono_mul]; ring
    rw [e, map_sub, ih, ih, ← mul_sub]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    have e3 : ∏ j ∈ Finset.univ.erase a, (if j ∈ S then kk j ((γ - unit a) j) else kk (j + 1) ((γ - unit a) j)) =
        ∏ j ∈ Finset.univ.erase a, (if j ∈ S then kk j (γ j) else kk (j + 1) (γ j)) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hja := (Finset.mem_erase.1 hj).1
      simp [unit, hja]
    have e4 : ∏ j ∈ Finset.univ.erase a, (if j ∈ insert a S then kk j (γ j) else kk (j + 1) (γ j)) =
        ∏ j ∈ Finset.univ.erase a, (if j ∈ S then kk j (γ j) else kk (j + 1) (γ j)) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hja := (Finset.mem_erase.1 hj).1
      simp [Finset.mem_insert, hja]
    rw [e3, e4, ← sub_mul, if_neg ha, if_neg ha, if_pos (Finset.mem_insert_self _ _)]
    congr 1
    rw [← kk_succ (a : ℕ) (γ a)]
    simp [unit]

/-- the embedding of subscripts `γ ↦ (0, γ)` -/
noncomputable def emb (l : ℕ) : Weights l →+* Weights (l + 1) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ
    ({ toFun := fun γ => Fin.cons 0 γ
       map_zero' := by funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
       map_add' := fun γ δ => by funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp } :
      (Fin l → ℤ) →+ (Fin (l + 1) → ℤ))

lemma emb_mono {l : ℕ} (γ : Fin l → ℤ) : emb l (mono γ) = mono (Fin.cons 0 γ) := by
  simp [emb, mono]

lemma spread {l : ℕ} (T : Weights (l + 1)) (c : Sym)
    (H : ∀ γ : Fin l → ℤ, evalK (T * emb l (mono γ)) = c * evalK (mono γ)) (P : Weights l) :
    evalK (T * emb l P) = c * evalK P := by
  let A : Weights l →+ Sym := evalK.comp ((AddMonoidHom.mulLeft T).comp (emb l).toAddMonoidHom)
  let B : Weights l →+ Sym := (AddMonoidHom.mulLeft c).comp evalK
  have hA : ∀ P, A P = evalK (T * emb l P) := fun P => rfl
  have hB : ∀ P, B P = c * evalK P := fun P => rfl
  have hAB : A = B := by
    apply AddMonoidAlgebra.addMonoidHom_ext
    intro γ n
    have hc : (AddMonoidAlgebra.single γ n : Weights l) = n • mono γ := by simp [mono]
    rw [hc, map_zsmul, map_zsmul, hA, hB, H]
  rw [← hA, ← hB, hAB]

lemma through {l : ℕ} (k : ℤ) (P : Weights l) :
    evalK ((∏ j : Fin l, (1 - mono (-unit j.succ))) * mono (Fin.cons k 0 : Fin (l + 1) → ℤ) * emb l P) =
      h k * evalK P := by
  refine spread _ _ (fun γ => ?_) P
  rw [emb_mono, mul_assoc, mono_mul, evalK_mono]
  have e : (Fin.cons k 0 : Fin (l + 1) → ℤ) + Fin.cons 0 γ = Fin.cons k γ := by
    funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
  rw [e, lower]
  simp

lemma unit_succ {l : ℕ} (i : Fin l) : (unit i.succ : Fin (l + 1) → ℤ) = Fin.cons 0 (unit i) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [unit]
  · by_cases h : j = i
    · subst h; simp [unit]
    · simp [unit, h]

def sh (l : ℕ) : Fin l × Fin l ↪ Fin (l + 1) × Fin (l + 1) :=
  ⟨fun p => (p.1.succ, p.2.succ), fun p q h => by
    simp only [Prod.mk.injEq, Fin.succ_inj] at h; exact Prod.ext h.1 h.2⟩

def top (l : ℕ) : Fin l ↪ Fin (l + 1) × Fin (l + 1) :=
  ⟨fun j => (0, j.succ), fun p q h => by simpa using h⟩

lemma sh_apply {l : ℕ} (i j : Fin l) : sh l (i, j) = (i.succ, j.succ) := rfl

lemma top_apply {l : ℕ} (j : Fin l) : top l j = (0, j.succ) := rfl

lemma root_cons {l : ℕ} (k : ℤ) (μ : Fin l → ℤ) :
    rootIdeal k (Fin.cons k μ : Fin (l + 1) → ℤ) = (Finset.univ.map (top l)) ∪ (rootIdeal k μ).map (sh l) := by
  ext ⟨i, j⟩
  simp only [rootIdeal, positive, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
    top_apply, sh_apply, Prod.mk.injEq, Prod.exists]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [(Fin.succ_ne_zero _).symm]
  · simp [(Fin.succ_ne_zero _).symm]
  · simp
  · have e : ∀ c : ℤ, c + ((i : ℤ) + 1) < (j : ℤ) + 1 ↔ c + (i : ℤ) < (j : ℤ) := fun c => by omega
    simp [e, (Fin.succ_ne_zero _).symm]

lemma compl_cons {l : ℕ} (k : ℤ) (μ : Fin l → ℤ) :
    positive (l + 1) \ rootIdeal k (Fin.cons k μ : Fin (l + 1) → ℤ) = (positive l \ rootIdeal k μ).map (sh l) := by
  ext ⟨i, j⟩
  simp only [rootIdeal, positive, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_map,
    sh_apply, Prod.mk.injEq, Prod.exists]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp [(Fin.succ_ne_zero _).symm]
  · simp
  · have e : ∀ c : ℤ, c + ((i : ℤ) + 1) < (j : ℤ) + 1 ↔ c + (i : ℤ) < (j : ℤ) := fun c => by omega
    simp [e]

lemma rect {l : ℕ} (k : ℤ) (μ : Fin l → ℤ) :
    closedKatalan k (Fin.cons k μ : Fin (l + 1) → ℤ) = h k * closedKatalan k μ := by
  classical
  unfold closedKatalan katalan
  rw [← through, compl_cons, root_cons, Finset.prod_union, Finset.prod_map, Finset.prod_map, Finset.prod_map]
  · congr 1
    rw [map_mul, map_mul, map_prod, map_prod, emb_mono]
    have e1 : ∀ p : Fin l × Fin l, emb l (1 - mono (-unit p.2)) = 1 - mono (-unit ((sh l) p).2) := by
      intro p
      rw [map_sub, map_one, emb_mono]
      congr 2
      change _ = -unit p.2.succ
      rw [unit_succ]
      funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
    have e2 : ∀ p : Fin l × Fin l, emb l (1 - mono (unit p.1 - unit p.2)) =
        1 - mono (unit ((sh l) p).1 - unit ((sh l) p).2) := by
      intro p
      rw [map_sub, map_one, emb_mono]
      congr 2
      change _ = unit p.1.succ - unit p.2.succ
      rw [unit_succ, unit_succ]
      funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
    rw [Finset.prod_congr rfl fun p _ => e1 p, Finset.prod_congr rfl fun p _ => e2 p]
    have e3 : mono (Fin.cons k μ : Fin (l + 1) → ℤ) = mono (Fin.cons k 0 : Fin (l + 1) → ℤ) * mono (Fin.cons 0 μ) := by
      rw [mono_mul]; congr 1
      funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
    rw [e3]
    have e4 : ∏ x : Fin l, (1 - mono (-unit ((top l) x).2)) = ∏ j : Fin l, (1 - mono (-unit j.succ)) := rfl
    rw [e4]
    ring
  · rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    simp only [Finset.mem_map, top_apply, sh_apply, Prod.mk.injEq, Prod.exists] at h1 h2
    obtain ⟨_, _, h3, _⟩ := h1
    obtain ⟨_, _, _, h4, _⟩ := h2
    rw [← h3] at h4
    exact Fin.succ_ne_zero _ h4

lemma dualG_one (k : ℤ) : dualG (fun _ : Fin 1 => k) = h k := by
  have : positive 1 = ∅ := by decide
  simp [dualG, katalan, this, evalK_mono, kk_zero]

lemma closed_empty (k : ℤ) (μ : Fin 0 → ℤ) : closedKatalan k μ = 1 := by
  have h1 : positive 0 = ∅ := by decide
  have h2 : rootIdeal k μ = ∅ := by simp [rootIdeal, h1]
  simp [closedKatalan, katalan, h1, h2, evalK_mono]

end Kat

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01759_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k l μ _ _ _
    rw [Kat.rect, Kat.dualG_one]
  · intro l
    induction l with
    | zero => rw [Kat.closed_empty, pow_zero]
    | succ l ih =>
      have e : (fun _ : Fin (l + 1) => (1 : ℤ)) = Fin.cons 1 (fun _ : Fin l => 1) := by
        funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
      rw [e, Kat.rect, ih, pow_succ']
  · intro R z Q
    have hR : R = algebraMap _ _ (MvPolynomial.X 0 : OMA.S_arxiv_2010_01759_c2.Sym) := by
      simp only [R, Kat.dualG_one]
      simp [OMA.S_arxiv_2010_01759_c2.h]
    have h0 : R ≠ 0 := by
      rw [hR]
      simp
    have h1 : 1 + R ≠ 0 := by
      intro h
      have h2 : algebraMap OMA.S_arxiv_2010_01759_c2.Sym (FractionRing OMA.S_arxiv_2010_01759_c2.Sym)
          (1 + MvPolynomial.X 0) = algebraMap _ _ 0 := by rw [map_add, map_one, ← hR, h, map_zero]
      have h3 := IsFractionRing.injective OMA.S_arxiv_2010_01759_c2.Sym (FractionRing OMA.S_arxiv_2010_01759_c2.Sym) h2
      have h4 := congrArg (MvPolynomial.eval fun _ => (1 : ℤ)) h3
      simp at h4
    rw [Kat.closed_empty, map_one]
    simp only [z, Q]
    field_simp
    ring

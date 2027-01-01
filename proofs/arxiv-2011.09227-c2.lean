import OMAStatements.S_arxiv_2011_09227_c2
import Mathlib

namespace GrProfiles

open OMA.S_arxiv_2011_09227_c2

/-! ### canonical profiles and sorted sequences -/

/-- position of the entry (i, j) in the sorted reading order -/
def pos {m k : ℕ} (i : Fin m) (j : Fin k) : Fin (k * m) := finProdFinEquiv (j, i.rev)

lemma pos_val {m k : ℕ} (i : Fin m) (j : Fin k) : (pos i j).val = (m - 1 - i.val) + m * j.val := by
  simp only [pos, finProdFinEquiv_apply_val, Fin.val_rev]
  have := i.2
  omega

lemma pos_surj {m k : ℕ} (t : Fin (k * m)) : ∃ i : Fin m, ∃ j : Fin k, pos i j = t :=
  ⟨(finProdFinEquiv.symm t).2.rev, (finProdFinEquiv.symm t).1, by
    rw [pos, Fin.rev_rev]; exact finProdFinEquiv.apply_symm_apply t⟩

lemma pos_inj {m k : ℕ} {i i' : Fin m} {j j' : Fin k} (h : pos i j = pos i' j') : i = i' ∧ j = j' := by
  have := finProdFinEquiv.injective h
  simp at this
  exact ⟨this.2, this.1⟩

def unroll {m k n : ℕ} (P : Fin m → Fin k → Fin n) : Fin (k * m) → Fin n :=
  fun t => P (finProdFinEquiv.symm t).2.rev (finProdFinEquiv.symm t).1

lemma unroll_pos {m k n : ℕ} (P : Fin m → Fin k → Fin n) (i j) : unroll P (pos i j) = P i j := by
  simp [unroll, pos]

lemma unroll_mono {m k n : ℕ} {P : Fin m → Fin k → Fin n} (h : IsCanonical P) : Monotone (unroll P) := by
  intro t t' htt
  obtain ⟨i, j, rfl⟩ := pos_surj t
  obtain ⟨i', j', rfl⟩ := pos_surj t'
  rw [unroll_pos, unroll_pos]
  rw [Fin.le_def, pos_val, pos_val] at htt
  have hi := i.2
  have hi' := i'.2
  rcases lt_trichotomy j.val j'.val with hj | hj | hj
  · have hj2 := j'.2
    let z : Fin m := ⟨0, by omega⟩
    let l : Fin m := ⟨m - 1, by omega⟩
    let j1 : Fin k := ⟨j.val + 1, by omega⟩
    calc P i j ≤ P z j := h.cols z i j (Fin.le_def.mpr (Nat.zero_le _))
      _ ≤ P l j1 := h.wrap z l j j1 rfl (by simp only [l]; omega) rfl
      _ ≤ P i' j1 := h.cols i' l j1 (Fin.le_def.mpr (by simp only [l]; omega))
      _ ≤ P i' j' := (h.rows i').monotone (Fin.le_def.mpr (by simp only [j1]; omega))
  · have : j = j' := Fin.ext hj
    subst this
    exact h.cols i' i j (Fin.le_def.mpr (by omega))
  · exfalso
    have : m * j'.val + m ≤ m * j.val := by
      calc m * j'.val + m = m * (j'.val + 1) := by ring
        _ ≤ m * j.val := Nat.mul_le_mul_left _ hj
    omega

lemma content_unroll {m k n : ℕ} (P : Fin m → Fin k → Fin n) (x : Fin n) :
    content P x = (Finset.univ.filter fun t => unroll P t = x).card := by
  unfold content
  refine Finset.card_bij (fun p _ => pos p.1 p.2) ?_ ?_ ?_
  · intro p hp; simpa [unroll_pos] using hp
  · intro p _ q _ hpq
    have := pos_inj hpq
    exact Prod.ext this.1 this.2
  · intro t ht
    obtain ⟨i, j, rfl⟩ := pos_surj t
    exact ⟨(i, j), by simpa [unroll_pos] using ht, rfl⟩

lemma mono_lt_iff {N n : ℕ} {f : Fin N → Fin n} (hf : Monotone f) (t : Fin N) (x : Fin n) :
    f t ≤ x ↔ t.val < (Finset.univ.filter fun s => f s ≤ x).card := by
  constructor
  · intro h
    have hs : Finset.Iic t ⊆ Finset.univ.filter fun s => f s ≤ x := by
      intro s hs
      simp at hs ⊢
      exact (hf hs).trans h
    have := Finset.card_le_card hs
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra hc
    have hs : (Finset.univ.filter fun s => f s ≤ x) ⊆ Finset.Iio t := by
      intro s hs
      simp at hs ⊢
      by_contra h2
      exact hc ((hf (not_lt.mp h2)).trans hs)
    have := Finset.card_le_card hs
    rw [Fin.card_Iio] at this
    omega

lemma mono_unique {N n : ℕ} {f g : Fin N → Fin n} (hf : Monotone f) (hg : Monotone g)
    (h : ∀ x, (Finset.univ.filter fun t => f t = x).card = (Finset.univ.filter fun t => g t = x).card) :
    f = g := by
  have key : ∀ (f : Fin N → Fin n) x, (Finset.univ.filter fun s => f s ≤ x).card =
      ∑ y ∈ Finset.Iic x, (Finset.univ.filter fun t => f t = y).card := by
    intro f x
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.Iic x) (by intro s hs; simpa using hs)]
    refine Finset.sum_congr rfl fun y hy => ?_
    congr 1
    ext s
    simp at hy ⊢
    rintro rfl; exact hy
  have h2 : ∀ x, (Finset.univ.filter fun s => f s ≤ x).card = (Finset.univ.filter fun s => g s ≤ x).card := by
    intro x
    rw [key, key]
    exact Finset.sum_congr rfl fun y _ => h y
  have h3 : ∀ t x, f t ≤ x ↔ g t ≤ x := fun t x => by rw [mono_lt_iff hf, mono_lt_iff hg, h2]
  funext t
  exact le_antisymm ((h3 t _).mpr le_rfl) ((h3 t _).mp le_rfl)

lemma uniq {m k n : ℕ} {P Q : Fin m → Fin k → Fin n} (hP : IsCanonical P) (hQ : IsCanonical Q)
    (h : content P = content Q) : P = Q := by
  have := mono_unique (unroll_mono hP) (unroll_mono hQ) (fun x => by
    rw [← content_unroll, ← content_unroll, h])
  funext i j
  rw [← unroll_pos P, ← unroll_pos Q, this]

lemma sorted_exists {n N : ℕ} (c : Fin n → ℕ) (h : ∑ x, c x = N) :
    ∃ f : Fin N → Fin n, Monotone f ∧ ∀ x, (Finset.univ.filter fun t => f t = x).card = c x := by
  classical
  have hcard : Fintype.card (Σₗ x : Fin n, Fin (c x)) = N := by
    rw [← h]
    have : Fintype.card (Σₗ x : Fin n, Fin (c x)) = Fintype.card (Σ x : Fin n, Fin (c x)) :=
      Fintype.card_congr (ofLex)
    rw [this]; simp
  let e := monoEquivOfFin (Σₗ x : Fin n, Fin (c x)) hcard
  refine ⟨fun t => (ofLex (e t)).1, ?_, ?_⟩
  · intro t t' htt
    have h1 := e.monotone htt
    rw [Sigma.Lex.le_def] at h1
    rcases h1 with h1 | ⟨h1, _⟩
    · exact h1.le
    · exact h1.le
  · intro x
    have : Fintype.card (Fin (c x)) = c x := Fintype.card_fin _
    rw [← this, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun r _ => e.symm (toLex ⟨x, r⟩)) ?_ ?_ ?_
    · intro r _; simp
    · intro r _ r' _ hr
      have := e.symm.injective hr
      have := toLex.injective this
      simpa using this
    · intro t ht
      simp at ht
      subst ht
      exact ⟨(ofLex (e t)).2, Finset.mem_univ _, by simp⟩

lemma exist {m k n : ℕ} (c : Fin n → ℕ) (h1 : ∀ x, c x ≤ m) (h2 : ∑ x, c x = m * k) :
    ∃ P : Fin m → Fin k → Fin n, IsCanonical P ∧ content P = c := by
  obtain ⟨f, hf, hc⟩ := sorted_exists (N := k * m) c (by rw [h2, mul_comm])
  have hstep : ∀ t t' : Fin (k * m), t.val + m ≤ t'.val → f t < f t' := by
    intro t t' htt
    have hle : t ≤ t' := Fin.le_def.mpr (by omega)
    refine lt_of_le_of_ne (hf hle) fun heq => ?_
    have hs : Finset.Icc t t' ⊆ Finset.univ.filter fun s => f s = f t := by
      intro s hs
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact le_antisymm (heq ▸ hf hs.2) (hf hs.1)
    have h3 := Finset.card_le_card hs
    rw [hc, Fin.card_Icc] at h3
    have := h1 (f t)
    omega
  have hu : unroll (fun i j => f (pos i j)) = f := by
    funext t
    obtain ⟨i, j, rfl⟩ := pos_surj t
    rw [unroll_pos]
  refine ⟨fun i j => f (pos i j), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j j' hj
    apply hstep
    rw [pos_val, pos_val]
    have : m * j.val + m ≤ m * j'.val := by
      calc m * j.val + m = m * (j.val + 1) := by ring
        _ ≤ m * j'.val := Nat.mul_le_mul_left _ hj
    omega
  · intro i i' j hi
    apply hf
    rw [Fin.le_def, pos_val, pos_val]
    have := Fin.le_def.mp hi
    omega
  · intro i i' j j' hi hi' hj
    apply hf
    rw [Fin.le_def, pos_val, pos_val, hj]
    have : m * (j.val + 1) = m * j.val + m := by ring
    omega
  · funext x
    rw [content_unroll, hu, hc]

lemma content_bound {m k n : ℕ} {P : Fin m → Fin k → Fin n} (hP : IsCanonical P) :
    (∀ x, content P x ≤ m) ∧ ∑ x, content P x = m * k := by
  constructor
  · intro x
    unfold content
    calc _ ≤ (Finset.univ : Finset (Fin m)).card := by
          refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) ?_
          rintro ⟨i, j⟩ hp ⟨i', j'⟩ hq hpq
          simp at hp hq hpq
          subst hpq
          rw [Prod.mk.injEq]
          exact ⟨rfl, (hP.rows i).injective (hp.trans hq.symm)⟩
      _ = m := by simp
  · unfold content
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun p : Fin m × Fin k => P p.1 p.2)
      (fun _ _ => Finset.mem_univ _)]
    simp

/-! ### roots -/

lemma ip_refl {k n : ℕ} (α v : Fin n → ℚ) (h : ip k α α = 2) :
    ip k (refl k α v) (refl k α v) = ip k v v := by
  have hr : refl k α v = fun j => v j - ip k v α * α j := by
    funext j; simp only [OMA.S_arxiv_2011_09227_c2.refl, h]; ring
  rw [hr]
  generalize hc : ip k v α = c
  have e1 : ∑ i, (v i - c * α i) * (v i - c * α i) =
      ∑ i, v i * v i - 2 * c * ∑ i, v i * α i + c ^ 2 * ∑ i, α i * α i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, (v i - c * α i) = ∑ i, v i - c * ∑ i, α i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  unfold ip at hc h ⊢
  rw [e1, e2]
  linear_combination (-2 * c) * hc + c ^ 2 * h

lemma sum_ind {n : ℕ} (S : Finset (Fin n)) : ∑ x, (if x ∈ S then (1 : ℚ) else 0) = S.card := by
  simp

def ini (k n : ℕ) : Finset (Fin n) := Finset.univ.filter fun j => j.val < k

lemma ini_card {k n : ℕ} (h : k ≤ n) : (ini k n).card = k := by
  have : ini k n = Finset.univ.map (Fin.castLEEmb h) := by
    ext x
    simp only [ini, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.2⟩
  rw [this]; simp

lemma ip_ind {k n : ℕ} (hk : 0 < k) {S : Finset (Fin n)} (hS : S.card = k) :
    ip k (fun x => if x ∈ S then (1 : ℚ) else 0) (fun x => if x ∈ S then (1 : ℚ) else 0) = 2 := by
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold ip
  have : ∀ i, (if i ∈ S then (1 : ℚ) else 0) * (if i ∈ S then (1 : ℚ) else 0) = if i ∈ S then 1 else 0 := by
    intro i; split_ifs <;> simp
  simp only [this, sum_ind, hS]
  field_simp; ring

lemma beta_eq {k n : ℕ} : (fun j : Fin n => if j.val < k then (1 : ℚ) else 0) =
    fun j => if j ∈ ini k n then 1 else 0 := by
  funext j; simp [ini]

lemma ip_simple {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) {α : Fin n → ℚ} (h : IsSimpleRoot k α) :
    ip k α α = 2 := by
  rcases h with ⟨a, b, hab, rfl⟩ | rfl
  · have hne : a ≠ b := by rintro rfl; omega
    unfold ip
    simp [sub_mul, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, hne, hne.symm]
    norm_num
  · rw [beta_eq]; exact ip_ind hk (ini_card hkn)

lemma ip_root {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) {v : Fin n → ℚ} (h : IsRealRoot k v) :
    ip k v v = 2 := by
  induction h with
  | simple α h => exact ip_simple hk hkn h
  | reflect α v h _ ih => rw [ip_refl _ _ (ip_simple hk hkn h), ih]

lemma refl_swap {k n : ℕ} (a b : Fin n) (hab : b.val = a.val + 1) (v : Fin n → ℚ) :
    refl k (Pi.single b 1 - Pi.single a 1) v = v ∘ Equiv.swap a b := by
  have hne : a ≠ b := by rintro rfl; omega
  have h1 : ip k (Pi.single b 1 - Pi.single a 1 : Fin n → ℚ) (Pi.single b 1 - Pi.single a 1) = 2 := by
    unfold ip
    simp [sub_mul, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, hne, hne.symm]
    norm_num
  have h2 : ip k v (Pi.single b 1 - Pi.single a 1) = v b - v a := by
    unfold ip
    simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
  funext j
  simp only [OMA.S_arxiv_2011_09227_c2.refl, h1, h2, Function.comp, Pi.sub_apply, Pi.single_apply, Equiv.swap_apply_def]
  by_cases ha : j = a
  · subst ha; simp [hne]
  · by_cases hb : j = b
    · subst hb; simp [hne.symm]
    · simp [ha, hb]

lemma root_perm {k n : ℕ} (σ : Equiv.Perm (Fin n)) : ∀ v : Fin n → ℚ, IsRealRoot k v →
    IsRealRoot k (v ∘ σ) := by
  cases n with
  | zero => intro v hv; rwa [Subsingleton.elim (v ∘ σ) v]
  | succ N =>
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin N ↦ Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hσ using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro v hv
      have := IsRealRoot.reflect _ v (Or.inl ⟨i.castSucc, i.succ, by simp, rfl⟩) hv
      rwa [refl_swap _ _ (by simp)] at this
    | one => intro v hv; simpa using hv
    | mul x y _ _ hx hy =>
      intro v hv
      have := hy _ (hx v hv)
      simpa [Function.comp_assoc, Equiv.Perm.coe_mul] using this

lemma sum_two {n : ℕ} (I J : Finset (Fin n)) :
    ∑ x, ((if x ∈ I then (1 : ℚ) else 0) + (if x ∈ J then 1 else 0)) = I.card + J.card := by
  rw [Finset.sum_add_distrib, sum_ind, sum_ind]

lemma sum_inter {n : ℕ} (I J : Finset (Fin n)) :
    ∑ x, ((if x ∈ I then (1 : ℚ) else 0) * (if x ∈ J then 1 else 0)) = (I ∩ J).card := by
  rw [← sum_ind (I ∩ J)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h1 : x ∈ I <;> by_cases h2 : x ∈ J <;> simp [h1, h2]

lemma root_iff {k n : ℕ} (hk : 3 ≤ k) (I J : Finset (Fin n)) (hI : I.card = k) (hJ : J.card = k) :
    IsRealRoot k (fun x => (if x ∈ I then 1 else 0) + (if x ∈ J then 1 else 0)) ↔ (I \ J).card = 3 := by
  have hk0 : 0 < k := by omega
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hkn : k ≤ n := by rw [← hI]; simpa using Finset.card_le_univ I
  have hc : (I \ J).card + (I ∩ J).card = k := by rw [Finset.card_sdiff_add_card_inter, hI]
  constructor
  · intro h
    have h2 := ip_root hk0 hkn h
    unfold ip at h2
    rw [sum_two, hI, hJ] at h2
    have h3 : ∑ x, ((if x ∈ I then (1 : ℚ) else 0) + (if x ∈ J then 1 else 0)) *
        ((if x ∈ I then (1 : ℚ) else 0) + (if x ∈ J then 1 else 0)) = 2 * k + 2 * (I ∩ J).card := by
      rw [← sum_inter]
      have : (2 * k : ℚ) = ∑ x, (if x ∈ I then (1 : ℚ) else 0) + ∑ x, (if x ∈ J then (1 : ℚ) else 0) := by
        rw [sum_ind, sum_ind, hI, hJ]; ring
      rw [this, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : x ∈ I <;> by_cases h2 : x ∈ J <;> simp [h1, h2] <;> norm_num
    rw [h3] at h2
    field_simp at h2
    have hcq : ((I \ J).card : ℚ) + (I ∩ J).card = k := by exact_mod_cast hc
    have : ((I \ J).card : ℚ) = 3 := by linear_combination hcq - h2 / 2
    exact_mod_cast this
  · intro h
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq I (ini k n) (by rw [hI, ini_card hkn])
    have hmem : ∀ S : Finset (Fin n), ∀ x, σ x ∈ S.map σ.toEmbedding ↔ x ∈ S := by
      intro S x; simp
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_map_finset_eq (J.map σ.toEmbedding) (ini k n)
      (by rw [Finset.card_map, hJ, ini_card hkn])
    have hβ : IsRealRoot k (fun j : Fin n => if j ∈ ini k n then (1 : ℚ) else 0) :=
      .simple _ (Or.inr beta_eq.symm)
    have r1 : IsRealRoot k (fun j : Fin n => if j ∈ J.map σ.toEmbedding then (1 : ℚ) else 0) := by
      have := root_perm τ _ hβ
      convert this using 1
      funext j
      have : (τ j ∈ ini k n) ↔ j ∈ J.map σ.toEmbedding := by rw [← hτ]; simp
      simp only [Function.comp, this]
    have hint : (J.map σ.toEmbedding ∩ ini k n).card = k - 3 := by
      have hσ' : I.map σ.toEmbedding = ini k n := hσ
      rw [← hσ', ← Finset.map_inter, Finset.card_map, Finset.inter_comm]; omega
    have r2 := IsRealRoot.reflect _ _ (Or.inr beta_eq.symm) r1
    have h4 : refl k (fun j : Fin n => if j ∈ ini k n then (1 : ℚ) else 0)
        (fun j : Fin n => if j ∈ J.map σ.toEmbedding then (1 : ℚ) else 0) =
        fun j => (if j ∈ ini k n then (1 : ℚ) else 0) + (if j ∈ J.map σ.toEmbedding then 1 else 0) := by
      have h5 : ip k (fun j : Fin n => if j ∈ J.map σ.toEmbedding then (1 : ℚ) else 0)
          (fun j : Fin n => if j ∈ ini k n then (1 : ℚ) else 0) = -1 := by
        unfold ip
        rw [sum_inter, sum_ind, sum_ind, hint, ini_card hkn, Finset.card_map, hJ, Nat.cast_sub hk]
        field_simp; push_cast; ring
      funext j
      simp only [OMA.S_arxiv_2011_09227_c2.refl, h5, ip_ind hk0 (ini_card hkn)]
      ring
    rw [h4] at r2
    have r3 := root_perm σ _ r2
    convert r3 using 1
    funext x
    have h6 : σ x ∈ ini k n ↔ x ∈ I := by rw [← hσ]; simp
    simp only [Function.comp, h6, hmem]

end GrProfiles

open GrProfiles in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_09227_c2.main := by
  refine ⟨fun m k n c => ⟨⟨?_, fun h => exist c h.1 h.2⟩, fun P Q hP hQ h => uniq hP hQ h⟩, ?_⟩
  · rintro ⟨P, hP, rfl⟩; exact content_bound hP
  · intro k n hk I J hI hJ
    refine ⟨root_iff hk I J hI hJ, ?_⟩
    obtain ⟨P, hP, hc⟩ := exist (m := 2) (k := k)
      (fun x => (if x ∈ I then 1 else 0) + (if x ∈ J then 1 else 0))
      (fun x => by split_ifs <;> simp) (by
        rw [Finset.sum_add_distrib]; simp [hI, hJ]; ring)
    exact ⟨P, ⟨hP, hc⟩, fun Q hQ => uniq hQ.1 hP (hQ.2.trans hc.symm)⟩

import OMAStatements.S_mo_73976
import Mathlib

namespace OMA.W3040.E
open OMA.S_mo_73976

section grp
variable {G : Type*} [Group G]

def pp (f : ℕ → G) : ℕ → G
  | 0 => 1
  | n + 1 => pp f n * f n

lemma pp_zero (f : ℕ → G) : pp f 0 = 1 := rfl
lemma pp_succ (f : ℕ → G) (n : ℕ) : pp f (n+1) = pp f n * f n := rfl

lemma pp_add (f : ℕ → G) (a b : ℕ) :
    pp f (a + b) = pp f a * pp (fun i => f (a + i)) b := by
  induction b with
  | zero => simp [pp_zero]
  | succ b ih => rw [← add_assoc, pp_succ, ih, pp_succ, mul_assoc]


lemma pp_congr {f g : ℕ → G} {n : ℕ} (h : ∀ i < n, f i = g i) : pp f n = pp g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pp_succ, pp_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

lemma pp_succ' (f : ℕ → G) (n : ℕ) : pp f (n+1) = f 0 * pp (fun i => f (i+1)) n := by
  rw [show n + 1 = 1 + n by omega, pp_add, pp_succ, pp_zero, one_mul]
  exact congrArg _ (pp_congr (fun i _ => by rw [Nat.add_comm]))

lemma pp_map {G' : Type*} [Group G'] (φ : G →* G') (f : ℕ → G) (n : ℕ) :
    φ (pp f n) = pp (fun i => φ (f i)) n := by
  induction n with
  | zero => simp [pp_zero]
  | succ n ih => rw [pp_succ, pp_succ, map_mul, ih]

lemma pp_rev (f : ℕ → G) (n : ℕ) : pp (fun q => (f (n - 1 - q))⁻¹) n = (pp f n)⁻¹ := by
  induction n with
  | zero => simp [pp_zero]
  | succ n ih =>
    rw [pp_succ', pp_succ, mul_inv_rev, ← ih]
    have h1 : n + 1 - 1 - 0 = n := by omega
    simp only [h1]
    congr 1
    apply pp_congr
    intro i hi
    congr 2
    omega

lemma pp_ones (f : ℕ → G) (n : ℕ) (h : ∀ i < n, f i = 1) : pp f n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pp_succ, ih (fun i hi => h i (by omega)), h n (by omega), one_mul]

lemma pp_single (f : ℕ → G) (i0 n : ℕ) (hi0 : i0 < n) (h : ∀ i, i ≠ i0 → f i = 1) :
    pp f n = f i0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pp_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi0 with hlt | heq
    · rw [ih hlt, h n (by omega), mul_one]
    · subst heq
      rw [pp_ones f i0 (fun i hi => h i (by omega)), one_mul]

lemma pp_flatten (F : ℕ → G) (k K : ℕ) :
    pp (fun l => pp (fun i => F (l * k + i)) k) K = pp F (K * k) := by
  induction K with
  | zero => simp [pp_zero]
  | succ K ih => rw [pp_succ, ih, Nat.succ_mul, pp_add]

lemma ofFn_prod_eq_pp {k : ℕ} (f : Fin k → G) (g : ℕ → G) (hfg : ∀ i : Fin k, f i = g i.val) :
    (List.ofFn f).prod = pp g k := by
  induction k with
  | zero => simp [pp_zero]
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton, pp_succ,
      ih (fun i => f i.castSucc) (fun i => by rw [hfg]; rfl), hfg]
    rfl

end grp

section Rlemmas

lemma R_hom {k : ℕ} {G G' : Type} [Group G] [Group G'] (φ : G →* G') (r : Gen k → G) :
    R (fun g => φ (r g)) = φ (R r) := by
  simp only [R, map_list_prod, List.map_ofFn]
  congr 1
  apply congrArg
  funext i
  unfold pairComm
  simp [map_mul, map_inv]

lemma R_congr {k : ℕ} {G : Type} [Group G] (r r' : Gen k → G)
    (h : ∀ ib, r (.inr ib) = r' (.inr ib)) : R r = R r' := by
  unfold R
  congr 1
  apply congrArg
  funext i
  unfold pairComm
  simp [h]

lemma R_pp {k : ℕ} {G : Type} [Group G] (r : Gen k → G) :
    R r = pp (fun i => if h : i < k then pairComm r ⟨i, h⟩ else 1) k := by
  unfold R
  apply ofFn_prod_eq_pp
  intro i
  simp [i.isLt]

end Rlemmas

section reach

inductive Reach {T : Type} : ℕ → FreeGroup T → Prop
  | one (m : ℕ) : Reach m 1
  | lmul (m : ℕ) (t : T) (b : Bool) (g : FreeGroup T) : Reach m g →
      Reach (m + 1) ((if b then FreeGroup.of t else (FreeGroup.of t)⁻¹) * g)

lemma Reach.succ {T : Type} {m : ℕ} {g : FreeGroup T} (h : Reach m g) : Reach (m + 1) g := by
  induction h with
  | one m => exact Reach.one _
  | lmul m t b g _ ih => exact Reach.lmul _ t b g ih

lemma Reach.mono {T : Type} {m m' : ℕ} {g : FreeGroup T} (h : Reach m g) (hm : m ≤ m') :
    Reach m' g := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih.succ

lemma Reach.mul {T : Type} {p q : ℕ} {g h : FreeGroup T} (hg : Reach p g) (hh : Reach q h) :
    Reach (p + q) (g * h) := by
  induction hg with
  | one m => rw [one_mul]; exact hh.mono (by omega)
  | lmul m t b g _ ih =>
    rw [mul_assoc, show m + 1 + q = (m + q) + 1 by omega]
    exact Reach.lmul _ t b _ ih

lemma Reach.ofb {T : Type} (t : T) (b : Bool) :
    Reach 1 (if b then FreeGroup.of t else (FreeGroup.of t)⁻¹) := by
  have := Reach.lmul 0 t b 1 (Reach.one 0)
  rwa [mul_one] at this

lemma Reach.inv {T : Type} {m : ℕ} {g : FreeGroup T} (h : Reach m g) : Reach m g⁻¹ := by
  induction h with
  | one m => rw [inv_one]; exact Reach.one _
  | lmul m t b g _ ih =>
    rw [mul_inv_rev]
    have h2 : Reach 1 ((if b then FreeGroup.of t else (FreeGroup.of t)⁻¹)⁻¹) := by
      have := Reach.ofb t (!b)
      cases b <;> simpa using this
    exact ih.mul h2

end reach

section LM
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Esq {T : Type} (Uf : T → (H ≃ₗᵢ[ℂ] H)) (E0 : Submodule ℂ H) : ℕ → Submodule ℂ H
  | 0 => E0
  | m + 1 => Esq Uf E0 m ⊔ ⨆ t, ((Esq Uf E0 m).map ((Uf t).toLinearEquiv.toLinearMap) ⊔
      (Esq Uf E0 m).map ((Uf t).symm.toLinearEquiv.toLinearMap))

lemma Esq_le_succ {T : Type} (Uf : T → (H ≃ₗᵢ[ℂ] H)) (E0 : Submodule ℂ H) (m : ℕ) :
    Esq Uf E0 m ≤ Esq Uf E0 (m + 1) := le_sup_left

lemma Esq_mono {T : Type} (Uf : T → (H ≃ₗᵢ[ℂ] H)) (E0 : Submodule ℂ H) {m m' : ℕ}
    (h : m ≤ m') : Esq Uf E0 m ≤ Esq Uf E0 m' :=
  monotone_nat_of_le_succ (Esq_le_succ Uf E0) h

lemma Esq_map {T : Type} (Uf : T → (H ≃ₗᵢ[ℂ] H)) (E0 : Submodule ℂ H) (m : ℕ) (t : T)
    {v : H} (hv : v ∈ Esq Uf E0 m) : Uf t v ∈ Esq Uf E0 (m + 1) := by
  apply Submodule.mem_sup_right
  apply Submodule.mem_iSup_of_mem t
  apply Submodule.mem_sup_left
  exact Submodule.mem_map_of_mem hv

lemma Esq_map_symm {T : Type} (Uf : T → (H ≃ₗᵢ[ℂ] H)) (E0 : Submodule ℂ H) (m : ℕ) (t : T)
    {v : H} (hv : v ∈ Esq Uf E0 m) : (Uf t).symm v ∈ Esq Uf E0 (m + 1) := by
  apply Submodule.mem_sup_right
  apply Submodule.mem_iSup_of_mem t
  apply Submodule.mem_sup_right
  exact Submodule.mem_map_of_mem hv

lemma Esq_fd {T : Type} [Finite T] (Uf : T → (H ≃ₗᵢ[ℂ] H)) (E0 : Submodule ℂ H)
    [hE0 : FiniteDimensional ℂ E0] (m : ℕ) : FiniteDimensional ℂ (Esq Uf E0 m) := by
  induction m with
  | zero => exact hE0
  | succ m ih =>
    rw [Esq]
    have := ih
    have : ∀ t : T, FiniteDimensional ℂ ↥(((Esq Uf E0 m).map ((Uf t).toLinearEquiv.toLinearMap) ⊔
      (Esq Uf E0 m).map ((Uf t).symm.toLinearEquiv.toLinearMap)) : Submodule ℂ H) :=
      fun t => inferInstance
    infer_instance

theorem local_model {T : Type} [Finite T] (Uf : T → (H ≃ₗᵢ[ℂ] H)) (E0 : Submodule ℂ H)
    [FiniteDimensional ℂ E0] (n : ℕ) :
    ∃ E : Submodule ℂ H, ∃ _ : FiniteDimensional ℂ E, E0 ≤ E ∧ ∃ Uf' : T → (E ≃ₗᵢ[ℂ] E),
      ∀ g : FreeGroup T, Reach n g → ∀ v : E, (v : H) ∈ E0 →
        ((FreeGroup.lift Uf' g v : E) : H) = FreeGroup.lift Uf g (v : H) := by
  rcases n with _ | n
  · refine ⟨E0, inferInstance, le_rfl, fun _ => 1, ?_⟩
    intro g hg v _
    cases hg
    simp
  · set E := Esq Uf E0 (n + 1) with hE
    have hfd : FiniteDimensional ℂ E := Esq_fd Uf E0 (n + 1)
    have hmemS : ∀ t (x : H), x ∈ Esq Uf E0 n ⊔
        (Esq Uf E0 n).map ((Uf t).symm.toLinearEquiv.toLinearMap) → Uf t x ∈ E := by
      intro t x hx
      rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
      rw [map_add]
      refine E.add_mem (Esq_map Uf E0 n t hy) ?_
      rcases Submodule.mem_map.mp hz with ⟨w, hw, rfl⟩
      have : Uf t ((Uf t).symm.toLinearEquiv.toLinearMap w) = w := by simp
      rw [this]
      exact Esq_le_succ Uf E0 n hw
    let S : T → Submodule ℂ E := fun t => (Esq Uf E0 n ⊔
        (Esq Uf E0 n).map ((Uf t).symm.toLinearEquiv.toLinearMap)).comap E.subtype
    let L : ∀ t, S t →ₗᵢ[ℂ] E := fun t =>
      { toFun := fun v => ⟨Uf t ((v : E) : H), hmemS t _ v.2⟩
        map_add' := fun a b => by ext; simp
        map_smul' := fun c a => by ext; simp
        norm_map' := fun v => by
          change ‖Uf t ((v : E) : H)‖ = ‖v‖
          rw [LinearIsometryEquiv.norm_map]
          rfl }
    have hsurj : ∀ t, Function.Surjective ((L t).extend) := fun t =>
      LinearMap.surjective_of_injective (f := (L t).extend.toLinearMap) (L t).extend.injective
    let Uf' : T → (E ≃ₗᵢ[ℂ] E) := fun t => LinearIsometryEquiv.ofSurjective _ (hsurj t)
    have K1 : ∀ t (v : E), (v : H) ∈ Esq Uf E0 n → ((Uf' t v : E) : H) = Uf t v := by
      intro t v hv
      have hvS : v ∈ S t := Submodule.mem_comap.mpr (Submodule.mem_sup_left hv)
      have : Uf' t v = L t ⟨v, hvS⟩ := by
        simp only [Uf', LinearIsometryEquiv.coe_ofSurjective]
        exact LinearIsometry.extend_apply (L t) ⟨v, hvS⟩
      rw [this]
      rfl
    have K2 : ∀ t (v : E), (v : H) ∈ Esq Uf E0 n → (((Uf' t).symm v : E) : H) = (Uf t).symm v := by
      intro t v hv
      let z : E := ⟨(Uf t).symm v, Esq_map_symm Uf E0 n t hv⟩
      have hzS : z ∈ S t := Submodule.mem_comap.mpr (Submodule.mem_sup_right
        (Submodule.mem_map_of_mem (f := ((Uf t).symm.toLinearEquiv.toLinearMap)) hv))
      have h1 : Uf' t z = v := by
        have : Uf' t z = L t ⟨z, hzS⟩ := by
          simp only [Uf', LinearIsometryEquiv.coe_ofSurjective]
          exact LinearIsometry.extend_apply (L t) ⟨z, hzS⟩
        rw [this]
        ext
        simp [L, z]
      have h2 : (Uf' t).symm v = z := by
        rw [LinearIsometryEquiv.symm_apply_eq]
        exact h1.symm
      rw [h2]
    refine ⟨E, hfd, Esq_mono Uf E0 (Nat.zero_le _), Uf', ?_⟩
    have claim : ∀ m g, Reach m g → m ≤ n + 1 → ∀ v : E, (v : H) ∈ E0 →
        FreeGroup.lift Uf g (v : H) ∈ Esq Uf E0 m ∧
          ((FreeGroup.lift Uf' g v : E) : H) = FreeGroup.lift Uf g (v : H) := by
      intro m g hg
      induction hg with
      | one m =>
        intro _ v hv
        refine ⟨by simpa using Esq_mono Uf E0 (Nat.zero_le m) hv, by simp⟩
      | lmul m t b g _ ih =>
        intro hm v hv
        obtain ⟨h1, h2⟩ := ih (by omega) v hv
        have h3 : FreeGroup.lift Uf g (v : H) ∈ Esq Uf E0 n := Esq_mono Uf E0 (by omega) h1
        cases b
        · simp only [Bool.false_eq_true, if_false, map_mul, map_inv, FreeGroup.lift_apply_of,
            LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_inv, Function.comp_apply]
          refine ⟨Esq_map_symm Uf E0 m t h1, ?_⟩
          rw [K2 t _ (by rw [h2]; exact h3), h2]
        · simp only [if_true, map_mul, FreeGroup.lift_apply_of,
            LinearIsometryEquiv.coe_mul, Function.comp_apply]
          refine ⟨Esq_map Uf E0 m t h1, ?_⟩
          rw [K1 t _ (by rw [h2]; exact h3), h2]
    intro g hg v hv
    exact (claim _ g hg le_rfl v hv).2

end LM

end OMA.W3040.E

namespace OMA.W3040.E
open OMA.S_mo_73976

section blocks
variable {G : Type} [Group G] (k K : ℕ) (Cp : ℕ → ℕ → Bool → G)

def comm (c d : G) : G := c * d * c⁻¹ * d⁻¹

def Cd (l : ℕ) (ib : Fin k × Bool) : G :=
  if l < K then Cp l ib.1.val ib.2 else
    if ib.1.val = (K * k - 1 - (l - K)) % k then
      Cp ((K * k - 1 - (l - K)) / k) ((K * k - 1 - (l - K)) % k) (!ib.2) else 1

def Rb (l : ℕ) : G := R (Sum.elim (fun _ => (1 : G)) (Cd k K Cp l))

def Fc (q : ℕ) : G := comm (Cp (q / k) (q % k) false) (Cp (q / k) (q % k) true)

def Ablk (A0 : G) (l : ℕ) : G := (pp (Rb k K Cp) (l + 1))⁻¹ * Rb k K Cp 0 * A0

lemma pairComm_elim (f : Fin k × Bool → G) (i : Fin k) :
    pairComm (Sum.elim (fun _ => (1 : G)) f) i = comm (f (i, false)) (f (i, true)) := rfl

lemma Rb_real (l : ℕ) (hl : l < K) : Rb k K Cp l = pp (fun i => Fc k Cp (l * k + i)) k := by
  unfold Rb
  rw [R_pp]
  apply pp_congr
  intro i hi
  rw [dif_pos hi, pairComm_elim]
  have hk : 0 < k := by omega
  have h1 : (l * k + i) / k = l := by
    rw [show l * k + i = i + k * l by ring, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hi,
      zero_add]
  have h2 : (l * k + i) % k = i := by
    rw [show l * k + i = i + k * l by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  simp only [Fc, Cd, if_pos hl, h1, h2]

lemma Rb_corr (q : ℕ) (hq : q < K * k) : Rb k K Cp (K + q) = (Fc k Cp (K * k - 1 - q))⁻¹ := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h] at hq
    · exact h
  have hmod : (K * k - 1 - q) % k < k := Nat.mod_lt _ hk
  have hKq : ¬ (K + q < K) := by omega
  have hsub : K + q - K = q := by omega
  unfold Rb
  rw [R_pp, pp_single _ ((K * k - 1 - q) % k) k hmod]
  · rw [dif_pos hmod, pairComm_elim]
    simp only [Cd, hKq, if_false, hsub, if_true, Fc, comm, Bool.not_false, Bool.not_true]
    group
  · intro i hi
    split_ifs with h
    · rw [pairComm_elim]
      have hne : ¬ ((⟨i, h⟩ : Fin k).val = (K * k - 1 - q) % k) := hi
      simp only [Cd, hKq, if_false, hsub, hne, comm]
      group
    · rfl

lemma pp_Rb_closed : pp (Rb k K Cp) (K + K * k) = 1 := by
  rw [pp_add]
  have h1 : pp (Rb k K Cp) K = pp (Fc k Cp) (K * k) := by
    rw [← pp_flatten]
    exact pp_congr (fun l hl => Rb_real k K Cp l hl)
  have h2 : pp (fun i => Rb k K Cp (K + i)) (K * k) = (pp (Fc k Cp) (K * k))⁻¹ := by
    rw [← pp_rev]
    exact pp_congr (fun q hq => Rb_corr k K Cp q hq)
  rw [h1, h2, mul_inv_cancel]

lemma Ablk_succ (A0 : G) (l : ℕ) :
    Rb k K Cp (l + 1) * Ablk k K Cp A0 (l + 1) = Ablk k K Cp A0 l := by
  unfold Ablk
  rw [pp_succ _ (l + 1)]
  group

lemma Ablk_wrap (A0 : G) (Mp : ℕ) (hM : K + K * k = Mp + 1) :
    Rb k K Cp 0 * Ablk k K Cp A0 0 = Ablk k K Cp A0 Mp := by
  unfold Ablk
  rw [← hM, pp_Rb_closed, zero_add, pp_succ, pp_zero]
  group

end blocks

lemma conj_a {G : Type*} [Group G] (a b R0 : G) (h : R0 * a * b = b * a) (q : ℕ) :
    (b ^ q)⁻¹ * a * b ^ q = (pp (fun l => (b ^ l)⁻¹ * R0 * b ^ l) (q + 1))⁻¹ * R0 * a := by
  induction q with
  | zero => simp [pp_succ, pp_zero]
  | succ q ih =>
    have h1 : b⁻¹ * a * b = (b⁻¹ * R0 * b)⁻¹ * a := by
      have h2 : a * b = R0⁻¹ * (b * a) := by rw [← h]; group
      calc b⁻¹ * a * b = b⁻¹ * (a * b) := by group
        _ = b⁻¹ * (R0⁻¹ * (b * a)) := by rw [h2]
        _ = (b⁻¹ * R0 * b)⁻¹ * a := by group
    rw [pp_succ _ (q + 1)]
    calc (b ^ (q + 1))⁻¹ * a * b ^ (q + 1) = (b ^ q)⁻¹ * (b⁻¹ * a * b) * b ^ q := by
          rw [pow_succ']; group
      _ = (b ^ q)⁻¹ * ((b⁻¹ * R0 * b)⁻¹ * a) * b ^ q := by rw [h1]
      _ = ((b ^ (q + 1))⁻¹ * R0 * b ^ (q + 1))⁻¹ * ((b ^ q)⁻¹ * a * b ^ q) := by
          rw [pow_succ']; group
      _ = _ := by rw [ih]; group

abbrev TT (K k : ℕ) := Option (Fin K × (Fin k × Bool))

def CpT (K k : ℕ) (l i : ℕ) (b : Bool) : FreeGroup (TT K k) :=
  if h : l < K ∧ i < k then FreeGroup.of (some (⟨l, h.1⟩, (⟨i, h.2⟩, b))) else 1

def AblkT (K k : ℕ) (l : ℕ) : FreeGroup (TT K k) := Ablk k K (CpT K k) (FreeGroup.of none) l

def tl (K k : ℕ) (q : ℕ) (g : Gen k) : FreeGroup (TT K k) :=
  Sum.elim (fun b => if b then 1 else if q < K then AblkT K k q else 1)
    (fun ib => if q < K then Cd k K (CpT K k) q ib else 1) g

def pos (k : ℕ) (p : ℕ) : List (Gen k × Bool) → ℕ
  | [] => p
  | (g, b) :: l => if g = Sum.inl true then (if b then pos k p l + 1 else pos k p l - 1)
      else pos k p l

def tau (K k p : ℕ) : List (Gen k × Bool) → FreeGroup (TT K k)
  | [] => 1
  | (g, b) :: l => (if b then tl K k (pos k p l) g else (tl K k (pos k p l) g)⁻¹) * tau K k p l

lemma pos_bounds (k p : ℕ) (l : List (Gen k × Bool)) :
    pos k p l ≤ p + l.length ∧ p ≤ pos k p l + l.length := by
  induction l with
  | nil => simp [pos]
  | cons x l ih =>
    obtain ⟨g, b⟩ := x
    simp only [pos, List.length_cons]
    split_ifs <;> omega

section reachT
variable {T : Type}

lemma Reach.one_of {t : T} : Reach 1 (FreeGroup.of t) := by
  simpa using Reach.ofb t true

lemma Reach.comm4 {a b : FreeGroup T} (ha : Reach 1 a) (hb : Reach 1 b) : Reach 4 (comm a b) := by
  unfold comm
  exact ((ha.mul hb).mul ha.inv).mul hb.inv

lemma Reach.pp {f : ℕ → FreeGroup T} {c : ℕ} (n : ℕ) (hf : ∀ i < n, Reach c (f i)) :
    Reach (c * n) (pp f n) := by
  induction n with
  | zero => exact Reach.one _
  | succ n ih =>
    rw [pp_succ, Nat.mul_succ]
    exact (ih (fun i hi => hf i (by omega))).mul (hf n (by omega))

end reachT

lemma CpT_reach (K k l i : ℕ) (b : Bool) : Reach 1 (CpT K k l i b) := by
  unfold CpT
  split_ifs
  · exact Reach.one_of
  · exact Reach.one _

lemma CdT_reach (K k l : ℕ) (ib : Fin k × Bool) : Reach 1 (Cd k K (CpT K k) l ib) := by
  unfold Cd
  split_ifs
  · exact CpT_reach _ _ _ _ _
  · exact CpT_reach _ _ _ _ _
  · exact Reach.one _

lemma RbT_reach (K k l : ℕ) : Reach (4 * k) (Rb k K (CpT K k) l) := by
  unfold Rb
  rw [R_pp]
  apply Reach.pp
  intro i hi
  rw [dif_pos hi, pairComm_elim]
  exact Reach.comm4 (CdT_reach _ _ _ _) (CdT_reach _ _ _ _)

lemma AblkT_reach (K k l : ℕ) : Reach (4 * k * (l + 1) + 4 * k + 1) (AblkT K k l) := by
  unfold AblkT Ablk
  exact ((Reach.pp (l + 1) (fun i _ => RbT_reach K k i)).inv.mul (RbT_reach K k 0)).mul Reach.one_of

lemma tl_reach (K k q : ℕ) (g : Gen k) : Reach (4 * k * (K + 1) + 1) (tl K k q g) := by
  unfold tl
  rcases g with b | ib
  · simp only [Sum.elim_inl]
    split_ifs with h1 h2
    · exact Reach.one _
    · exact (AblkT_reach K k q).mono (by nlinarith)
    · exact Reach.one _
  · simp only [Sum.elim_inr]
    split_ifs
    · exact (CdT_reach K k q ib).mono (by omega)
    · exact Reach.one _

lemma tau_reach (K k p : ℕ) (l : List (Gen k × Bool)) :
    Reach ((4 * k * (K + 1) + 1) * l.length) (tau K k p l) := by
  induction l with
  | nil => exact Reach.one _
  | cons x l ih =>
    obtain ⟨g, b⟩ := x
    simp only [tau, List.length_cons]
    rw [Nat.mul_succ, Nat.add_comm]
    have h := tl_reach K k (pos k p l) g
    refine Reach.mul ?_ ih
    cases b
    · simpa using h.inv
    · simpa using h

end OMA.W3040.E

namespace OMA.W3040.E
open OMA.S_mo_73976

section model
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev VV (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (Mp : ℕ) :=
  PiLp 2 (fun _ : Fin (Mp + 1) => E)

noncomputable def Phi (Mp : ℕ) : (Fin (Mp + 1) → (E ≃ₗᵢ[ℂ] E)) →* (VV E Mp ≃ₗᵢ[ℂ] VV E Mp) where
  toFun f := LinearIsometryEquiv.piLpCongrRight 2 f
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro v
    rfl
  map_mul' f g := by
    apply LinearIsometryEquiv.ext
    intro v
    rfl

noncomputable def Bsh (Mp : ℕ) : VV E Mp ≃ₗᵢ[ℂ] VV E Mp :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ E (finRotate (Mp + 1))

noncomputable def umod (K k Mp : ℕ) (ψ : FreeGroup (TT K k) →* (E ≃ₗᵢ[ℂ] E)) :
    Gen k → (VV E Mp ≃ₗᵢ[ℂ] VV E Mp) :=
  Sum.elim (fun b => if b then Bsh Mp else Phi Mp (fun m => ψ (AblkT K k m.val)))
    (fun ib => Phi Mp (fun m => ψ (Cd k K (CpT K k) m.val ib)))

lemma surface_umod (K k Mp : ℕ) (ψ : FreeGroup (TT K k) →* (E ≃ₗᵢ[ℂ] E))
    (hM : K + K * k = Mp + 1) : surface (umod K k Mp ψ) := by
  have hR : R (umod K k Mp ψ) = Phi Mp (fun m => ψ (Rb k K (CpT K k) m.val)) := by
    let G' : Gen k → (Fin (Mp + 1) → (E ≃ₗᵢ[ℂ] E)) :=
      Sum.elim (fun _ => 1) (fun ib m => ψ (Cd k K (CpT K k) m.val ib))
    rw [R_congr (umod K k Mp ψ) (fun g => Phi Mp (G' g)) (fun ib => rfl), R_hom]
    congr 1
    funext m
    have h1 := R_hom (Pi.evalMonoidHom (fun _ : Fin (Mp + 1) => (E ≃ₗᵢ[ℂ] E)) m) G'
    simp only [Pi.evalMonoidHom_apply] at h1
    rw [← h1]
    unfold Rb
    rw [← R_hom]
    apply R_congr
    intro ib
    rfl
  unfold surface
  rw [hR]
  apply LinearIsometryEquiv.ext
  intro v
  apply PiLp.ext
  intro i
  obtain ⟨j, rfl⟩ := (finRotate (Mp + 1)).surjective i
  have key : Rb k K (CpT K k) (finRotate (Mp + 1) j).val * AblkT K k (finRotate (Mp + 1) j).val
      = AblkT K k j.val := by
    rw [coe_finRotate]
    split_ifs with hj
    · subst hj
      simp only [Fin.val_last]
      exact Ablk_wrap k K (CpT K k) _ Mp hM
    · exact Ablk_succ k K (CpT K k) _ j.val
  simp only [umod, Sum.elim_inl, if_true, Bool.false_eq_true, if_false,
    LinearIsometryEquiv.coe_mul, Function.comp_apply, Bsh, Phi, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearIsometryEquiv.piLpCongrRight_apply, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Equiv.symm_apply_apply, PiLp.toLp_apply]
  rw [← key, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]

noncomputable def sing (Mp : ℕ) (p : ℕ) (w : E) : VV E Mp :=
  if h : p < Mp + 1 then PiLp.single 2 (⟨p, h⟩ : Fin (Mp + 1)) w else 0

lemma Phi_sing (Mp : ℕ) (f : Fin (Mp + 1) → (E ≃ₗᵢ[ℂ] E)) (p : ℕ) (hp : p < Mp + 1) (w : E) :
    Phi Mp f (sing Mp p w) = sing Mp p (f ⟨p, hp⟩ w) := by
  unfold sing
  rw [dif_pos hp, dif_pos hp]
  exact LinearIsometryEquiv.piLpCongrRight_single _ _ _

lemma Phi_inv_sing (Mp : ℕ) (f : Fin (Mp + 1) → (E ≃ₗᵢ[ℂ] E)) (p : ℕ) (hp : p < Mp + 1)
    (w : E) : (Phi Mp f)⁻¹ (sing Mp p w) = sing Mp p ((f ⟨p, hp⟩)⁻¹ w) := by
  rw [← map_inv, Phi_sing Mp _ p hp]
  rfl

lemma Bsh_sing (Mp : ℕ) (p : ℕ) (hp : p + 1 < Mp + 1) (w : E) :
    Bsh Mp (sing Mp p w) = sing Mp (p + 1) w := by
  unfold sing Bsh
  rw [dif_pos (by omega), dif_pos hp, LinearIsometryEquiv.piLpCongrLeft_single]
  congr 1
  apply Fin.ext
  rw [coe_finRotate_of_ne_last]
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

lemma Bsh_inv_sing (Mp : ℕ) (p : ℕ) (hp1 : 1 ≤ p) (hp : p < Mp + 1) (w : E) :
    (Bsh Mp)⁻¹ (sing Mp p w) = sing Mp (p - 1) w := by
  unfold sing Bsh
  rw [dif_pos hp, dif_pos (by omega), LinearIsometryEquiv.coe_inv,
    LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_single]
  congr 1
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  rw [coe_finRotate_of_ne_last]
  · simp only
    omega
  · intro h
    have := congrArg Fin.val h
    simp at this
    omega

lemma mk_cons {α : Type*} (g : α) (b : Bool) (l : List (α × Bool)) :
    FreeGroup.mk ((g, b) :: l) =
      (if b then FreeGroup.of g else (FreeGroup.of g)⁻¹) * FreeGroup.mk l := by
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.mul_mk]
    rfl
  · simp only [if_true]
    rw [FreeGroup.of, FreeGroup.mul_mk]
    rfl

lemma sim (K k Mp : ℕ) (ψ : FreeGroup (TT K k) →* (E ≃ₗᵢ[ℂ] E)) (hKM : K ≤ Mp + 1) (L0 : ℕ)
    (l : List (Gen k × Bool)) (p : ℕ) (w : E)
    (hl : l.length ≤ L0) (hp : L0 ≤ p) (hpK : p + L0 < K) :
    FreeGroup.lift (umod K k Mp ψ) (FreeGroup.mk l) (sing Mp p w) =
      sing Mp (pos k p l) (ψ (tau K k p l) w) := by
  induction l with
  | nil => simp [pos, tau]
  | cons x l ih =>
    obtain ⟨g, b⟩ := x
    simp only [List.length_cons] at hl
    obtain ⟨hb1, hb2⟩ := pos_bounds k p l
    rw [mk_cons, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, ih (by omega)]
    have hqK : pos k p l < K := by omega
    have hqM : pos k p l < Mp + 1 := by omega
    simp only [pos, tau]
    rcases g with c | ib
    · cases c
      · have hne : (Sum.inl false : Gen k) ≠ Sum.inl true := by simp
        have htl : tl K k (pos k p l) (Sum.inl false) = AblkT K k (pos k p l) := by
          simp [tl, hqK]
        rw [if_neg hne, htl]
        cases b
        · simp only [Bool.false_eq_true, if_false, map_inv, FreeGroup.lift_apply_of]
          rw [show umod K k Mp ψ (Sum.inl false) = Phi Mp (fun m => ψ (AblkT K k m.val)) from rfl,
            Phi_inv_sing _ _ _ hqM, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply,
            map_inv]
        · simp only [if_true, FreeGroup.lift_apply_of]
          rw [show umod K k Mp ψ (Sum.inl false) = Phi Mp (fun m => ψ (AblkT K k m.val)) from rfl,
            Phi_sing _ _ _ hqM, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
      · have htl : tl K k (pos k p l) (Sum.inl true) = 1 := by simp [tl]
        rw [if_pos rfl, htl]
        cases b
        · simp only [Bool.false_eq_true, if_false, map_inv, FreeGroup.lift_apply_of, inv_one,
            one_mul]
          rw [show umod K k Mp ψ (Sum.inl true) = Bsh Mp from rfl,
            Bsh_inv_sing _ _ (by omega) hqM]
        · simp only [if_true, FreeGroup.lift_apply_of, one_mul]
          rw [show umod K k Mp ψ (Sum.inl true) = Bsh Mp from rfl, Bsh_sing _ _ (by omega)]
    · have hne : (Sum.inr ib : Gen k) ≠ Sum.inl true := by simp
      have htl : tl K k (pos k p l) (Sum.inr ib) = Cd k K (CpT K k) (pos k p l) ib := by
        simp [tl, hqK]
      rw [if_neg hne, htl]
      cases b
      · simp only [Bool.false_eq_true, if_false, map_inv, FreeGroup.lift_apply_of]
        rw [show umod K k Mp ψ (Sum.inr ib) = Phi Mp (fun m => ψ (Cd k K (CpT K k) m.val ib))
            from rfl, Phi_inv_sing _ _ _ hqM, map_mul, LinearIsometryEquiv.coe_mul,
          Function.comp_apply, map_inv]
      · simp only [if_true, FreeGroup.lift_apply_of]
        rw [show umod K k Mp ψ (Sum.inr ib) = Phi Mp (fun m => ψ (Cd k K (CpT K k) m.val ib))
            from rfl, Phi_sing _ _ _ hqM, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]

lemma inner_sing (Mp : ℕ) (p q : ℕ) (hp : p < Mp + 1) (hq : q < Mp + 1) (a b : E) :
    inner ℂ (sing Mp p a) (sing Mp q b) = if p = q then inner ℂ a b else 0 := by
  unfold sing
  rw [dif_pos hp, dif_pos hq, PiLp.inner_apply]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single (⟨p, hp⟩ : Fin (Mp + 1))]
    · simp [PiLp.single_eq_same]
    · intro m _ hm
      rw [PiLp.single_eq_of_ne 2 hm, inner_zero_left]
    · simp
  · apply Finset.sum_eq_zero
    intro m _
    by_cases hm : m = ⟨p, hp⟩
    · subst hm
      have : (⟨p, hp⟩ : Fin (Mp + 1)) ≠ ⟨q, hq⟩ := fun e => h (congrArg Fin.val e)
      rw [PiLp.single_eq_of_ne 2 this, inner_zero_right]
    · rw [PiLp.single_eq_of_ne 2 hm, inner_zero_left]

end model

end OMA.W3040.E

namespace OMA.W3040.E
open OMA.S_mo_73976

section Hside
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def UfH {k : ℕ} (r : Gen k → (H ≃ₗᵢ[ℂ] H)) (K : ℕ) : TT K k → (H ≃ₗᵢ[ℂ] H)
  | none => r (Sum.inl false)
  | some lib => (r (Sum.inl true) ^ lib.1.val)⁻¹ * r (Sum.inr lib.2) * r (Sum.inl true) ^ lib.1.val

lemma liftH_Cd {k : ℕ} (r : Gen k → (H ≃ₗᵢ[ℂ] H)) (K l : ℕ) (hl : l < K) (ib : Fin k × Bool) :
    FreeGroup.lift (UfH r K) (Cd k K (CpT K k) l ib) =
      (r (Sum.inl true) ^ l)⁻¹ * r (Sum.inr ib) * r (Sum.inl true) ^ l := by
  unfold Cd CpT
  rw [if_pos hl, dif_pos ⟨hl, ib.1.isLt⟩, FreeGroup.lift_apply_of]
  rfl

lemma liftH_Rb {k : ℕ} (r : Gen k → (H ≃ₗᵢ[ℂ] H)) (K l : ℕ) (hl : l < K) :
    FreeGroup.lift (UfH r K) (Rb k K (CpT K k) l) =
      (r (Sum.inl true) ^ l)⁻¹ * R r * r (Sum.inl true) ^ l := by
  unfold Rb
  rw [← R_hom]
  have h1 : (r (Sum.inl true) ^ l)⁻¹ * R r * r (Sum.inl true) ^ l =
      (MulAut.conj ((r (Sum.inl true) ^ l)⁻¹)).toMonoidHom (R r) := by
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  rw [h1, ← R_hom]
  apply R_congr
  intro ib
  simp only [Sum.elim_inr]
  rw [liftH_Cd r K l hl ib, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]

lemma liftH_Ablk {k : ℕ} (r : Gen k → (H ≃ₗᵢ[ℂ] H)) (hr : surface r) (K q : ℕ) (hq : q < K) :
    FreeGroup.lift (UfH r K) (AblkT K k q) =
      (r (Sum.inl true) ^ q)⁻¹ * r (Sum.inl false) * r (Sum.inl true) ^ q := by
  rw [conj_a (r (Sum.inl false)) (r (Sum.inl true)) (R r) hr q]
  unfold AblkT Ablk
  rw [map_mul, map_mul, map_inv, pp_map, FreeGroup.lift_apply_of, liftH_Rb r K 0 (by omega),
    pp_congr (g := fun l => (r (Sum.inl true) ^ l)⁻¹ * R r * r (Sum.inl true) ^ l)
      (fun i hi => liftH_Rb r K i (by omega))]
  simp only [pow_zero, inv_one, one_mul, mul_one]
  rfl

lemma liftH_tau {k : ℕ} (r : Gen k → (H ≃ₗᵢ[ℂ] H)) (hr : surface r) (K L0 : ℕ)
    (l : List (Gen k × Bool)) (p : ℕ) (hl : l.length ≤ L0) (hp : L0 ≤ p) (hpK : p + L0 < K) :
    FreeGroup.lift (UfH r K) (tau K k p l) =
      (r (Sum.inl true) ^ pos k p l)⁻¹ * FreeGroup.lift r (FreeGroup.mk l) *
        r (Sum.inl true) ^ p := by
  induction l with
  | nil => simp [tau, pos]
  | cons x l ih =>
    obtain ⟨g, b⟩ := x
    simp only [List.length_cons] at hl
    obtain ⟨hb1, hb2⟩ := pos_bounds k p l
    have hqK : pos k p l < K := by omega
    have IH := ih (by omega)
    simp only [pos, tau]
    rw [mk_cons, map_mul (FreeGroup.lift r), map_mul, IH]
    rcases g with c | ib
    · cases c
      · have hne : (Sum.inl false : Gen k) ≠ Sum.inl true := by simp
        have htl : tl K k (pos k p l) (Sum.inl false) = AblkT K k (pos k p l) := by
          simp [tl, hqK]
        rw [if_neg hne, htl]
        cases b
        · simp only [Bool.false_eq_true, if_false, map_inv, FreeGroup.lift_apply_of]
          rw [liftH_Ablk r hr K _ hqK]
          group
        · simp only [if_true, FreeGroup.lift_apply_of]
          rw [liftH_Ablk r hr K _ hqK]
          group
      · have htl : tl K k (pos k p l) (Sum.inl true) = 1 := by simp [tl]
        rw [if_pos rfl, htl]
        cases b
        · simp only [Bool.false_eq_true, if_false, map_inv, FreeGroup.lift_apply_of, inv_one,
            map_one, one_mul]
          obtain ⟨q', hq'⟩ : ∃ q', pos k p l = q' + 1 := ⟨pos k p l - 1, by omega⟩
          rw [hq', Nat.add_sub_cancel, pow_succ']
          group
        · simp only [if_true, FreeGroup.lift_apply_of, map_one, one_mul]
          rw [pow_succ']
          group
    · have hne : (Sum.inr ib : Gen k) ≠ Sum.inl true := by simp
      have htl : tl K k (pos k p l) (Sum.inr ib) = Cd k K (CpT K k) (pos k p l) ib := by
        simp [tl, hqK]
      rw [if_neg hne, htl]
      cases b
      · simp only [Bool.false_eq_true, if_false, map_inv, FreeGroup.lift_apply_of]
        rw [liftH_Cd r K _ hqK]
        group
      · simp only [if_true, FreeGroup.lift_apply_of]
        rw [liftH_Cd r K _ hqK]
        group

end Hside

end OMA.W3040.E

namespace OMA.W3040.E
open OMA.S_mo_73976

theorem final : type_of% @OMA.S_mo_73976.main := by
  intro k H _ _ r hr s hs F ε hε
  classical
  set πb := r (Sum.inl true) with hπb
  set L0 := F.sup (fun w => w.toWord.length) with hL0
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈2 * (L0 : ℝ) / ε⌉₊ + 1 := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNε : 2 * (L0 : ℝ) / N < ε := by
    rw [div_lt_iff₀ hNpos]
    have h1 : 2 * (L0 : ℝ) / ε < N := by
      have := Nat.le_ceil (2 * (L0 : ℝ) / ε)
      rw [hN]
      push_cast
      linarith
    rw [div_lt_iff₀ hε] at h1
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * L0 + N + 1 := ⟨_, rfl⟩
  obtain ⟨Mp, hMp⟩ : ∃ Mp : ℕ, Mp = K * k + 2 * L0 + N := ⟨_, rfl⟩
  have hM : K + K * k = Mp + 1 := by omega
  set W := Finset.Ico L0 (L0 + N) with hW
  let E0 : Submodule ℂ H := Submodule.span ℂ
    ((((s ×ˢ W).image (fun z : H × ℕ => (πb ^ z.2)⁻¹ z.1)) : Finset H) : Set H)
  have hE0mem : ∀ x ∈ s, ∀ n ∈ W, (πb ^ n)⁻¹ x ∈ E0 := by
    intro x hx n hn
    apply Submodule.subset_span
    rw [Finset.coe_image]
    exact ⟨(x, n), by simp [hx, hn], rfl⟩
  obtain ⟨E, hEfd, hE0E, Uf', hloc⟩ :=
    local_model (UfH r K) E0 ((4 * k * (K + 1) + 1) * L0)
  set ψ := FreeGroup.lift Uf' with hψ
  let pr : H → E := fun v => if h : v ∈ E then ⟨v, h⟩ else 0
  have hpr : ∀ v (h : v ∈ E), pr v = ⟨v, h⟩ := fun v h => dif_pos h
  set c : ℂ := ((1 / Real.sqrt N : ℝ) : ℂ) with hc
  have hcc : (starRingEnd ℂ) c * c = 1 / (N : ℂ) := by
    rw [hc, Complex.conj_ofReal, ← Complex.ofReal_mul]
    have : (1 / Real.sqrt N) * (1 / Real.sqrt N) = 1 / (N : ℝ) := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [this]
    push_cast
    ring
  let j : H → VV E Mp := fun y => ∑ n ∈ W, c • sing Mp n (pr ((πb ^ n)⁻¹ y))
  have htr : ∀ y ∈ s, ∀ (l : List (Gen k × Bool)), l.length ≤ L0 → ∀ n ∈ W,
      ((ψ (tau K k n l) (pr ((πb ^ n)⁻¹ y)) : E) : H) =
        (πb ^ pos k n l)⁻¹ (FreeGroup.lift r (FreeGroup.mk l) y) := by
    intro y hy l hl n hn
    have hnW := Finset.mem_Ico.mp hn
    have hmem : (πb ^ n)⁻¹ y ∈ E0 := hE0mem y hy n hn
    rw [hpr _ (hE0E hmem), hψ, hloc _ ((tau_reach K k n l).mono (Nat.mul_le_mul_left _ hl)) _ hmem,
      Submodule.coe_mk, liftH_tau r hr K L0 l n hl hnW.1 (by omega)]
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, LinearIsometryEquiv.coe_inv,
      ← hπb, LinearIsometryEquiv.apply_symm_apply]
  have hcoef : ∀ x ∈ s, ∀ y ∈ s, ∀ (l : List (Gen k × Bool)), l.length ≤ L0 →
      inner ℂ (j x) (FreeGroup.lift (umod K k Mp ψ) (FreeGroup.mk l) (j y)) =
        ((W.filter (fun n => pos k n l ∈ W)).card : ℂ) * (1 / (N : ℂ)) *
          inner ℂ x (FreeGroup.lift r (FreeGroup.mk l) y) := by
    intro x hx y hy l hl
    have hjy : FreeGroup.lift (umod K k Mp ψ) (FreeGroup.mk l) (j y) =
        ∑ n ∈ W, c • sing Mp (pos k n l) (ψ (tau K k n l) (pr ((πb ^ n)⁻¹ y))) := by
      simp only [j, map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro n hn
      have hnW := Finset.mem_Ico.mp hn
      rw [sim K k Mp ψ (by omega) L0 l n _ hl hnW.1 (by omega)]
    have hterm : ∀ n ∈ W,
        inner ℂ (j x) (c • sing Mp (pos k n l) (ψ (tau K k n l) (pr ((πb ^ n)⁻¹ y)))) =
          if pos k n l ∈ W then (1 / (N : ℂ)) * inner ℂ x (FreeGroup.lift r (FreeGroup.mk l) y)
          else 0 := by
      intro n hn
      have hnW := Finset.mem_Ico.mp hn
      obtain ⟨hb1, hb2⟩ := pos_bounds k n l
      have hqM : pos k n l < Mp + 1 := by omega
      rw [inner_smul_right]
      simp only [j, sum_inner, inner_smul_left]
      rw [Finset.sum_congr rfl (fun n' hn' => by
        rw [inner_sing Mp n' (pos k n l) (by have := Finset.mem_Ico.mp hn'; omega) hqM])]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq']
      split_ifs with hq
      · rw [hpr _ (hE0E (hE0mem x hx _ hq)), Submodule.coe_inner, Submodule.coe_mk,
          htr y hy l hl n hn, LinearIsometryEquiv.inner_map_map, ← hcc]
        ring
      · simp
    rw [hjy, inner_sum, Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul]
    ring
  have hcard_le : ∀ l : List (Gen k × Bool), (W.filter (fun n => pos k n l ∈ W)).card ≤ N := by
    intro l
    calc _ ≤ W.card := Finset.card_filter_le _ _
      _ = N := by simp [hW]
  have hcard_ge : ∀ l : List (Gen k × Bool), l.length ≤ L0 →
      N ≤ (W.filter (fun n => pos k n l ∈ W)).card + 2 * L0 := by
    intro l hl
    have hsub : Finset.Ico (2 * L0) N ⊆ W.filter (fun n => pos k n l ∈ W) := by
      intro n hn
      have := Finset.mem_Ico.mp hn
      obtain ⟨hb1, hb2⟩ := pos_bounds k n l
      simp only [Finset.mem_filter, hW, Finset.mem_Ico]
      omega
    have := Finset.card_le_card hsub
    simp only [Nat.card_Ico] at this
    omega
  refine ⟨VV E Mp, inferInstance, inferInstance, inferInstance, umod K k Mp ψ, j,
    surface_umod K k Mp ψ hM, ?_, ?_⟩
  · intro x hx
    have h := hcoef x hx x hx [] (by simp)
    have hcard : (W.filter (fun n => pos k n [] ∈ W)).card = N := by
      rw [Finset.filter_true_of_mem (fun n hn => (show pos k n [] ∈ W from hn))]
      simp [hW]
    rw [hcard, ← FreeGroup.one_eq_mk, map_one, map_one, LinearIsometryEquiv.coe_one, id,
      LinearIsometryEquiv.coe_one, id] at h
    have hx1 : inner ℂ x x = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hs x hx]
      simp
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have h2 : inner ℂ (j x) (j x) = 1 := by
      rw [h, hx1]
      field_simp
    rw [inner_self_eq_norm_sq_to_K] at h2
    have h3' : ((‖j x‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; exact h2
    have h3 : ‖j x‖ ^ 2 = 1 := Complex.ofReal_injective h3'
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h3
  · intro x hx y hy w hw
    have hlen : w.toWord.length ≤ L0 := Finset.le_sup (f := fun w => w.toWord.length) hw
    rw [← FreeGroup.mk_toWord (x := w), hcoef x hx y hy _ hlen]
    set z := inner ℂ x (FreeGroup.lift r (FreeGroup.mk w.toWord) y) with hz
    set cnt := (W.filter (fun n => pos k n w.toWord ∈ W)).card with hcnt
    have hz1 : ‖z‖ ≤ 1 := by
      calc ‖z‖ ≤ ‖x‖ * ‖FreeGroup.lift r (FreeGroup.mk w.toWord) y‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [LinearIsometryEquiv.norm_map, hs x hx, hs y hy, one_mul]
    have e1 : (cnt : ℂ) * (1 / (N : ℂ)) * z - z = (((cnt : ℝ) / N - 1 : ℝ) : ℂ) * z := by
      push_cast
      ring
    rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hc1' : (cnt : ℝ) ≤ N := by exact_mod_cast hcard_le w.toWord
    have hc2' : (N : ℝ) ≤ cnt + 2 * L0 := by exact_mod_cast hcard_ge w.toWord hlen
    have habs : |(cnt : ℝ) / N - 1| ≤ 2 * L0 / N := by
      have e : (cnt : ℝ) / N - 1 = ((cnt : ℝ) - N) / N := by field_simp
      rw [e, abs_div, abs_of_pos hNpos]
      apply div_le_div_of_nonneg_right _ hNpos.le
      rw [abs_le]
      constructor <;> linarith
    calc |(cnt : ℝ) / N - 1| * ‖z‖ ≤ 2 * L0 / N * 1 :=
          mul_le_mul habs hz1 (norm_nonneg _) (by positivity)
      _ < ε := by rw [mul_one]; exact hNε

end OMA.W3040.E

theorem OMA.solution : type_of% @OMA.S_mo_73976.main := OMA.W3040.E.final

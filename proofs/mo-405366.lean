import OMAStatements.S_mo_405366
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_405366.Pf

open OMA.S_mo_405366

abbrev Mat : Type := Matrix (Fin 4) (Fin 4) ℚ

def mk (a b c d e : ℚ) : Mat := !![a, 0, 0, 0; c, a, 0, 0; 0, 0, b, 0; e, 0, d, b]

theorem mk_mul (a b c d e a' b' c' d' e' : ℚ) :
    mk a b c d e * mk a' b' c' d' e' =
      mk (a * a') (b * b') (c * a' + a * c') (d * b' + b * d') (e * a' + b * e') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mk, Matrix.mul_apply, Fin.sum_univ_four]

theorem mk_add (a b c d e a' b' c' d' e' : ℚ) :
    mk a b c d e + mk a' b' c' d' e' = mk (a + a') (b + b') (c + c') (d + d') (e + e') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mk]

theorem mk_smul (r a b c d e : ℚ) : r • mk a b c d e = mk (r * a) (r * b) (r * c) (r * d) (r * e) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mk]

theorem mk_one : (1 : Mat) = mk 1 1 0 0 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mk]

theorem mk_zero : (0 : Mat) = mk 0 0 0 0 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mk]

def Alg : Subalgebra ℚ Mat where
  carrier := {M | ∃ a b c d e : ℚ, M = mk a b c d e}
  mul_mem' := by
    rintro _ _ ⟨a, b, c, d, e, rfl⟩ ⟨a', b', c', d', e', rfl⟩
    exact ⟨_, _, _, _, _, mk_mul a b c d e a' b' c' d' e'⟩
  add_mem' := by
    rintro _ _ ⟨a, b, c, d, e, rfl⟩ ⟨a', b', c', d', e', rfl⟩
    exact ⟨_, _, _, _, _, mk_add a b c d e a' b' c' d' e'⟩
  algebraMap_mem' r := ⟨r, r, 0, 0, 0, by
    rw [Algebra.algebraMap_eq_smul_one, mk_one, mk_smul]; simp⟩

abbrev A : Type := ↥Alg

theorem entries (m : A) : (m : Mat) = mk ((m : Mat) 0 0) ((m : Mat) 2 2) ((m : Mat) 1 0)
    ((m : Mat) 3 2) ((m : Mat) 3 0) := by
  obtain ⟨a, b, c, d, e, h⟩ := m.2
  rw [h]; simp [mk]

theorem mk00 (a b c d e : ℚ) : mk a b c d e 0 0 = a := by simp [mk]
theorem mk22 (a b c d e : ℚ) : mk a b c d e 2 2 = b := by simp [mk]
theorem mk10 (a b c d e : ℚ) : mk a b c d e 1 0 = c := by simp [mk]
theorem mk32 (a b c d e : ℚ) : mk a b c d e 3 2 = d := by simp [mk]
theorem mk30 (a b c d e : ℚ) : mk a b c d e 3 0 = e := by simp [mk]

theorem mul_coe (m n : A) : ((m * n : A) : Mat) = mk ((m : Mat) 0 0 * (n : Mat) 0 0)
    ((m : Mat) 2 2 * (n : Mat) 2 2) ((m : Mat) 1 0 * (n : Mat) 0 0 + (m : Mat) 0 0 * (n : Mat) 1 0)
    ((m : Mat) 3 2 * (n : Mat) 2 2 + (m : Mat) 2 2 * (n : Mat) 3 2)
    ((m : Mat) 3 0 * (n : Mat) 0 0 + (m : Mat) 2 2 * (n : Mat) 3 0) := by
  rw [Subalgebra.coe_mul, entries m, entries n, mk_mul]
  simp only [mk00, mk22, mk10, mk32, mk30]

/-- Data of a character `al` with a derivation-like companion `be`. -/
structure Ch where
  al : A → ℚ
  be : A → ℚ
  al_one : al 1 = 1
  be_one : be 1 = 0
  al_mul : ∀ m n, al (m * n) = al m * al n
  be_mul : ∀ m n, be (m * n) = be m * al n + al m * be n
  al_add : ∀ m n, al (m + n) = al m + al n
  be_add : ∀ m n, be (m + n) = be m + be n
  al_smul : ∀ (r : ℚ) m, al (r • m) = r * al m
  be_smul : ∀ (r : ℚ) m, be (r • m) = r * be m

theorem Ch.al_zero (C : Ch) : C.al 0 = 0 := by
  have := C.al_smul 0 0; simpa using this
theorem Ch.be_zero (C : Ch) : C.be 0 = 0 := by
  have := C.be_smul 0 0; simpa using this

def Simp1 (_C : Ch) : Type := ℚ
def Ext1 (_C : Ch) : Type := ℚ × ℚ

def sq {C : Ch} (t : Simp1 C) : ℚ := t
def ep {C : Ch} (v : Ext1 C) : ℚ × ℚ := v
def qs (C : Ch) (t : ℚ) : Simp1 C := t
def pe (C : Ch) (v : ℚ × ℚ) : Ext1 C := v

instance (C : Ch) : AddCommGroup (Simp1 C) := inferInstanceAs (AddCommGroup ℚ)
instance (C : Ch) : Module ℚ (Simp1 C) := inferInstanceAs (Module ℚ ℚ)
instance (C : Ch) : Module.Finite ℚ (Simp1 C) := inferInstanceAs (Module.Finite ℚ ℚ)
instance (C : Ch) : AddCommGroup (Ext1 C) := inferInstanceAs (AddCommGroup (ℚ × ℚ))

instance simpModule (C : Ch) : Module A (Simp1 C) where
  smul m t := qs C (C.al m * sq t)
  one_smul t := by show C.al 1 * sq t = sq t; rw [C.al_one, one_mul]
  mul_smul m n t := by
    show C.al (m * n) * sq t = C.al m * (C.al n * sq t); rw [C.al_mul, mul_assoc]
  smul_zero m := by show C.al m * 0 = 0; rw [mul_zero]
  smul_add m s t := by
    show C.al m * (sq s + sq t) = C.al m * sq s + C.al m * sq t; rw [mul_add]
  add_smul m n t := by
    show C.al (m + n) * sq t = C.al m * sq t + C.al n * sq t; rw [C.al_add, add_mul]
  zero_smul t := by show C.al 0 * sq t = 0; rw [C.al_zero, zero_mul]

theorem simp_smul (C : Ch) (m : A) (t : Simp1 C) : m • t = qs C (C.al m * sq t) := rfl

instance (C : Ch) : IsScalarTower ℚ A (Simp1 C) where
  smul_assoc r m t := by
    show C.al (r • m) * sq t = r * (C.al m * sq t)
    rw [C.al_smul, mul_assoc]

instance extModule (C : Ch) : Module A (Ext1 C) where
  smul m v := pe C (C.al m * (ep v).1, C.be m * (ep v).1 + C.al m * (ep v).2)
  one_smul v := by
    show ((C.al 1 * (ep v).1, C.be 1 * (ep v).1 + C.al 1 * (ep v).2) : ℚ × ℚ) = ep v
    rw [C.al_one, C.be_one]; simp only [one_mul, zero_mul, zero_add]
  mul_smul m n v := by
    show ((C.al (m * n) * (ep v).1, C.be (m * n) * (ep v).1 +
      C.al (m * n) * (ep v).2) : ℚ × ℚ) = ((C.al m * (C.al n * (ep v).1),
      C.be m * (C.al n * (ep v).1) + C.al m * (C.be n * (ep v).1 +
        C.al n * (ep v).2)) : ℚ × ℚ)
    rw [C.al_mul, C.be_mul]; ext <;> simp only <;> ring
  smul_zero m := by
    show ((C.al m * (0 : ℚ × ℚ).1, C.be m * (0 : ℚ × ℚ).1 + C.al m * (0 : ℚ × ℚ).2) : ℚ × ℚ) = 0
    simp
  smul_add m v w := by
    show ((C.al m * (ep v + ep w).1, C.be m * (ep v + ep w).1 +
      C.al m * (ep v + ep w).2) : ℚ × ℚ) =
      ((C.al m * (ep v).1, C.be m * (ep v).1 + C.al m * (ep v).2) : ℚ × ℚ) +
      ((C.al m * (ep w).1, C.be m * (ep w).1 + C.al m * (ep w).2) : ℚ × ℚ)
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  add_smul m n v := by
    show ((C.al (m + n) * (ep v).1, C.be (m + n) * (ep v).1 +
      C.al (m + n) * (ep v).2) : ℚ × ℚ) =
      ((C.al m * (ep v).1, C.be m * (ep v).1 + C.al m * (ep v).2) : ℚ × ℚ) +
      ((C.al n * (ep v).1, C.be n * (ep v).1 + C.al n * (ep v).2) : ℚ × ℚ)
    rw [C.al_add, C.be_add]; ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  zero_smul v := by
    show ((C.al 0 * (ep v).1, C.be 0 * (ep v).1 + C.al 0 * (ep v).2) : ℚ × ℚ) = 0
    rw [C.al_zero, C.be_zero]; simp

theorem ext_smul (C : Ch) (m : A) (v : Ext1 C) : m • v =
    pe C (C.al m * (ep v).1, C.be m * (ep v).1 + C.al m * (ep v).2) := rfl

theorem al_alg (C : Ch) (r : ℚ) : C.al (algebraMap ℚ A r) = r := by
  rw [Algebra.algebraMap_eq_smul_one, C.al_smul, C.al_one, mul_one]

theorem indec (C : Ch) : IsIndecomposable A (Simp1 C) := by
  refine ⟨inferInstanceAs (Nontrivial ℚ), fun P Q hPQ hPQ' => ?_⟩
  by_cases hP : P = ⊥
  · exact Or.inl hP
  · right
    obtain ⟨v, hvP, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
    have hv' : sq v ≠ 0 := hv
    have htop : P = ⊤ := by
      rw [eq_top_iff]
      intro w _
      have : w = (algebraMap ℚ A (sq w / sq v)) • v := by
        show sq w = C.al (algebraMap ℚ A (sq w / sq v)) * sq v
        rw [al_alg]
        field_simp
      rw [this]
      exact P.smul_mem _ hvP
    rw [htop, top_inf_eq] at hPQ'
    exact hPQ'

theorem selfExt (C : Ch) (z : A) (hz1 : C.al z = 0) (hz2 : C.be z = 1) :
    HasNonSplitExt A (Simp1 C) (Simp1 C) := by
  let i : Simp1 C →ₗ[A] Ext1 C :=
    { toFun := fun t => pe C (0, sq t)
      map_add' := fun s t => by
        show (((0 : ℚ), sq s + sq t) : ℚ × ℚ) = ((0 : ℚ), sq s) + ((0 : ℚ), sq t)
        ext <;> simp
      map_smul' := fun m t => by
        show (((0 : ℚ), C.al m * sq t) : ℚ × ℚ) =
          ((C.al m * 0, C.be m * 0 + C.al m * sq t) : ℚ × ℚ)
        ext <;> simp }
  let p : Ext1 C →ₗ[A] Simp1 C :=
    { toFun := fun v => qs C (ep v).1
      map_add' := fun v w => by
        show (ep v + ep w).1 = (ep v).1 + (ep w).1
        simp
      map_smul' := fun m v => rfl }
  refine ⟨Ext1 C, inferInstance, inferInstance, i, p, ?_, ?_, ?_, ?_⟩
  · intro s t h
    have := congrArg Prod.snd (h : (((0 : ℚ), sq s) : ℚ × ℚ) = ((0 : ℚ), sq t))
    exact this
  · intro t
    exact ⟨pe C (sq t, 0), rfl⟩
  · ext v
    constructor
    · rintro ⟨t, rfl⟩
      rfl
    · intro hv
      refine ⟨qs C (ep v).2, ?_⟩
      have hv' : (ep v).1 = 0 := hv
      show (((0 : ℚ), (ep v).2) : ℚ × ℚ) = ep v
      ext
      · exact hv'.symm
      · rfl
  · rintro ⟨s, hs⟩
    have h1 : p (s (qs C 1)) = qs C 1 := by rw [← LinearMap.comp_apply, hs]; rfl
    have h2 : z • s (qs C 1) = s (z • qs C 1) := (s.map_smul z _).symm
    have h3 : z • qs C 1 = 0 := by
      show C.al z * 1 = 0
      rw [hz1, zero_mul]
    rw [h3, s.map_zero, ext_smul] at h2
    have h5 := congrArg Prod.snd (h2 : (_ : ℚ × ℚ) = (0 : ℚ × ℚ))
    have h1' : (ep (s (qs C 1))).1 = 1 := h1
    simp only [hz1, hz2, h1'] at h5
    have h6 : (1 : ℚ) * 1 + 0 * (ep (s (qs C 1))).2 = 0 := h5
    simp at h6

theorem coe_alg (r : ℚ) : ((algebraMap ℚ A r : A) : Mat) = mk r r 0 0 0 := by
  rw [Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one, mk_one, mk_smul]; simp

def mkA (a b c d e : ℚ) : A := ⟨mk a b c d e, ⟨a, b, c, d, e, rfl⟩⟩

def C1 : Ch where
  al m := (m : Mat) 0 0
  be m := (m : Mat) 1 0
  al_one := by simp
  be_one := by simp
  al_mul m n := by simp only [mul_coe, mk00]
  be_mul m n := by simp only [mul_coe, mk10]
  al_add m n := by simp
  be_add m n := by simp
  al_smul r m := by simp
  be_smul r m := by simp

def C2 : Ch where
  al m := (m : Mat) 2 2
  be m := (m : Mat) 3 2
  al_one := by simp
  be_one := by simp
  al_mul m n := by simp only [mul_coe, mk22]
  be_mul m n := by simp only [mul_coe, mk32]
  al_add m n := by simp
  be_add m n := by simp
  al_smul r m := by simp
  be_smul r m := by simp

theorem conn : IsConnectedAlgebra A := by
  refine ⟨inferInstance, fun e he hc => ?_⟩
  obtain ⟨a, b, c, d, f, hE⟩ := e.2
  have H1 := congrArg (fun m : A => (m : Mat)) he
  have H2 := congrArg (fun m : A => (m : Mat)) (hc (mkA 0 0 0 0 1))
  simp only [Subalgebra.coe_mul, hE, mkA, mk_mul] at H1 H2
  have h00 := congrFun (congrFun H1 0) 0
  have h22 := congrFun (congrFun H1 2) 2
  have h10 := congrFun (congrFun H1 1) 0
  have h32 := congrFun (congrFun H1 3) 2
  have h30 := congrFun (congrFun H1 3) 0
  have g30 := congrFun (congrFun H2 3) 0
  simp only [mk00, mk22, mk10, mk32, mk30] at h00 h22 h10 h32 h30 g30
  have hab : a = b := by linarith
  subst hab
  have ha : a = 0 ∨ a = 1 := by
    have : a * (a - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases ha with rfl | rfl
  · left
    have hc0 : c = 0 := by linarith
    have hd0 : d = 0 := by linarith
    have hf0 : f = 0 := by linarith
    apply Subtype.ext
    rw [hE, hc0, hd0, hf0, Subalgebra.coe_zero, mk_zero]
  · right
    have hc0 : c = 0 := by linarith
    have hd0 : d = 0 := by linarith
    have hf0 : f = 0 := by linarith
    apply Subtype.ext
    rw [hE, hc0, hd0, hf0, Subalgebra.coe_one, mk_one]

theorem key (m : A) : m * mkA 0 1 0 0 0 =
    algebraMap ℚ A (C2.al m) * mkA 0 1 0 0 0 + algebraMap ℚ A ((m : Mat) 3 2) * mkA 0 0 0 1 0 := by
  apply Subtype.ext
  rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, coe_alg,
    coe_alg, entries m]
  simp only [mkA, mk_mul, mk_add, C2, mk32]
  congr 1 <;> ring

theorem notExt : ¬ HasNonSplitExt A (Simp1 C2) (Simp1 C1) := by
  rintro ⟨E, _, _, i, p, hi, hp, hex, hns⟩
  apply hns
  obtain ⟨e, he⟩ := hp (qs C2 1)
  have hy : mkA 0 0 0 1 0 • e = 0 := by
    have h1 : mkA 0 0 0 1 0 • e ∈ LinearMap.ker p := by
      rw [LinearMap.mem_ker, LinearMap.map_smul, he]
      show C2.al (mkA 0 0 0 1 0) * 1 = 0
      simp [C2, mkA, mk]
    rw [← hex] at h1
    obtain ⟨n, hn⟩ := h1
    have h2 : mkA 0 1 0 0 0 • (mkA 0 0 0 1 0 • e) = mkA 0 0 0 1 0 • e := by
      rw [← mul_smul]
      congr 1
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, mkA, mk_mul]
      congr 1 <;> ring
    rw [← h2, ← hn, ← LinearMap.map_smul]
    have h3 : mkA 0 1 0 0 0 • n = 0 := by
      show C1.al (mkA 0 1 0 0 0) * sq n = 0
      simp [C1, mkA, mk]
    rw [h3, LinearMap.map_zero]
  let s : Simp1 C2 →ₗ[A] E :=
    { toFun := fun t => (algebraMap ℚ A (sq t) * mkA 0 1 0 0 0) • e
      map_add' := fun t u => by
        show (algebraMap ℚ A (sq t + sq u) * mkA 0 1 0 0 0) • e = _
        rw [map_add, add_mul, add_smul]
      map_smul' := fun m t => by
        show (algebraMap ℚ A (C2.al m * sq t) * mkA 0 1 0 0 0) • e =
          m • ((algebraMap ℚ A (sq t) * mkA 0 1 0 0 0) • e)
        have hc : m * (algebraMap ℚ A (sq t) * mkA 0 1 0 0 0) =
            algebraMap ℚ A (sq t) * (m * mkA 0 1 0 0 0) := by
          rw [← mul_assoc, ← mul_assoc, (Algebra.commutes (sq t) m).symm]
        rw [← mul_smul, hc, key m, mul_add, add_smul, ← mul_assoc _ _ (mkA 0 0 0 1 0),
          mul_smul (_ * _) (mkA 0 0 0 1 0), hy, smul_zero, add_zero, ← mul_assoc, ← map_mul,
          mul_comm (sq t)] }
  refine ⟨s, ?_⟩
  apply LinearMap.ext
  intro t
  show p ((algebraMap ℚ A (sq t) * mkA 0 1 0 0 0) • e) = t
  rw [LinearMap.map_smul, he]
  show C2.al (algebraMap ℚ A (sq t) * mkA 0 1 0 0 0) * 1 = sq t
  rw [C2.al_mul, al_alg]
  simp [C2, mkA, mk]

theorem full : ¬ (type_of% @OMA.S_mo_405366.main) := by
  intro h
  exact notExt (h ℚ A conn (Simp1 C2) (Simp1 C1) (indec C2) (indec C1)
    (selfExt C2 (mkA 0 0 0 1 0) (by simp [C2, mkA, mk]) (by simp [C2, mkA, mk]))
    (selfExt C1 (mkA 0 0 1 0 0) (by simp [C1, mkA, mk]) (by simp [C1, mkA, mk])))

end OMA.S_mo_405366.Pf

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405366.main) := OMA.S_mo_405366.Pf.full

import OMAStatements.S_mo_255902_c2

/-!
Proof of the induction step. Step 1: a commutator of two matrices of determinant 1 lies in `G`,
since the commutator of lifts in `G` differs from it by an element of `H_n`. Step 2: for
`ℓ > 3` every elementary matrix is the commutator of `diag(2, 1/2)` with an elementary matrix
(`2² - 1 = 3` is invertible). Step 3: a matrix of determinant 1 with invertible upper left
entry is a product of elementary matrices. Step 4: otherwise the lower left entry is
invertible and one multiplies by a product of three elementary matrices.
-/

open Matrix
open OMA.S_mo_255902_c2

namespace OMA.P_mo_255902_c2

section gen
variable {R : Type} [CommRing R]

/-- upper elementary unit -/
def eU (x : R) : (Matrix (Fin 2) (Fin 2) R)ˣ :=
  ⟨!![1, x; 0, 1], !![1, -x; 0, 1], by simp [Matrix.mul_fin_two, Matrix.one_fin_two],
    by simp [Matrix.mul_fin_two, Matrix.one_fin_two]⟩

/-- lower elementary unit -/
def eL (x : R) : (Matrix (Fin 2) (Fin 2) R)ˣ :=
  ⟨!![1, 0; x, 1], !![1, 0; -x, 1], by simp [Matrix.mul_fin_two, Matrix.one_fin_two],
    by simp [Matrix.mul_fin_two, Matrix.one_fin_two]⟩

/-- diagonal unit -/
def dg (t t' : R) (h : t * t' = 1) : (Matrix (Fin 2) (Fin 2) R)ˣ :=
  ⟨!![t, 0; 0, t'], !![t', 0; 0, t], by simp [Matrix.mul_fin_two, Matrix.one_fin_two, h, mul_comm t' t],
    by simp [Matrix.mul_fin_two, Matrix.one_fin_two, h, mul_comm t' t]⟩

lemma det_eU (x : R) : (eU x : Matrix (Fin 2) (Fin 2) R).det = 1 := by simp [eU, Matrix.det_fin_two_of]
lemma det_eL (x : R) : (eL x : Matrix (Fin 2) (Fin 2) R).det = 1 := by simp [eL, Matrix.det_fin_two_of]
lemma det_dg (t t' : R) (h : t * t' = 1) : (dg t t' h : Matrix (Fin 2) (Fin 2) R).det = 1 := by
  simp [dg, Matrix.det_fin_two_of, h]

lemma eU_comm (t t' x y : R) (h : t * t' = 1) (hx : (t * t - 1) * y = x) :
    dg t t' h * eU y * (dg t t' h)⁻¹ * (eU y)⁻¹ = eU x := by
  apply Units.ext
  subst hx
  simp only [Units.val_mul, Units.inv_mk, dg, eU, Units.val_mk, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · exact h
  · linear_combination (-y) * h
  · linear_combination h

lemma eL_comm (t t' x y : R) (h : t * t' = 1) (hx : (t' * t' - 1) * y = x) :
    dg t t' h * eL y * (dg t t' h)⁻¹ * (eL y)⁻¹ = eL x := by
  apply Units.ext
  subst hx
  simp only [Units.val_mul, Units.inv_mk, dg, eL, Units.val_mk, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  all_goals first | exact h | linear_combination h | linear_combination (-y) * h

/-- a matrix of determinant 1 whose upper left entry is invertible is a product of
elementary matrices -/
lemma decomp (s : (Matrix (Fin 2) (Fin 2) R)ˣ) (a' : R)
    (hdet : (s : Matrix (Fin 2) (Fin 2) R).det = 1)
    (haa : (s : Matrix (Fin 2) (Fin 2) R) 0 0 * a' = 1) :
    s = eL ((s : Matrix (Fin 2) (Fin 2) R) 1 0 * a') * eU ((s : Matrix (Fin 2) (Fin 2) R) 0 0) *
      eL (-a') * eU ((s : Matrix (Fin 2) (Fin 2) R) 0 0) * eU (-1) * eL 1 * eU (-1) *
      eU ((s : Matrix (Fin 2) (Fin 2) R) 0 1 * a') := by
  apply Units.ext
  rw [Matrix.det_fin_two] at hdet
  generalize hA : (s : Matrix (Fin 2) (Fin 2) R) = A at hdet haa ⊢
  generalize ha : A 0 0 = a at hdet haa
  generalize hb : A 0 1 = b at hdet
  generalize hc : A 1 0 = c at hdet
  generalize hd : A 1 1 = d at hdet
  have hAe : A = !![a, b; c, d] := by rw [Matrix.eta_fin_two A, ha, hb, hc, hd]
  rw [hAe]
  simp only [Units.val_mul, eL, eU, Units.val_mk, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination (a) * haa
  · linear_combination (a * a' * b - b - 1) * haa
  · linear_combination (a * a' * c - c + 1) * haa
  · linear_combination (a * a' ^ 2 * b * c - a' * b * c + a' * b - a' * c - d) * haa + a' * hdet

end gen

lemma exists_inv (l n k : ℕ) (hl : l.Prime) (hk : k.Coprime l) :
    ∃ i : ZMod (l ^ n), (k : ZMod (l ^ n)) * i = 1 :=
  ((ZMod.isUnit_iff_coprime k (l ^ n)).2 (Nat.Coprime.pow_right n hk)).exists_right_inv

lemma not_unit (l n : ℕ) (hl : l.Prime) (hn : 1 ≤ n) (x : ZMod (l ^ n)) (hx : ¬ IsUnit x) :
    ∃ y : ZMod (l ^ n), x = l * y := by
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero n hl.ne_zero⟩
  have h1 : ¬ x.val.Coprime (l ^ n) := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hx
  have h2 : ¬ x.val.Coprime l := fun h => h1 (Nat.Coprime.pow_right n h)
  have h3 : l ∣ x.val := by
    rw [hl.dvd_iff_not_coprime]; exact fun h => h2 h.symm
  obtain ⟨m, hm⟩ := h3
  refine ⟨m, ?_⟩
  rw [← ZMod.natCast_zmod_val x, hm]; push_cast; rfl

lemma unit_or (l n : ℕ) (hl : l.Prime) (hn : 1 ≤ n) (a b c d : ZMod (l ^ n))
    (h : a * d - b * c = 1) : IsUnit a ∨ IsUnit c := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a1, rfl⟩ := not_unit l n hl hn a hcon.1
  obtain ⟨c1, rfl⟩ := not_unit l n hl hn c hcon.2
  have h1 : (l : ZMod (l ^ n)) * (a1 * d - b * c1) = 1 := by linear_combination h
  have h2 : IsUnit (l : ZMod (l ^ n)) := IsUnit.of_mul_eq_one _ h1
  rw [ZMod.isUnit_iff_coprime] at h2
  have h3 := Nat.Coprime.eq_one_of_dvd h2 (dvd_pow_self l (by omega))
  exact hl.one_lt.ne' h3

theorem main' :
    ∀ l n : ℕ, l.Prime → 3 < l → 2 ≤ n →
    ∀ G : Subgroup (GL (Fin 2) (ZMod (l ^ n))),
      (∀ h : GL (Fin 2) (ZMod (l ^ n)), (h : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))).det = 1 →
        (h : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))).map (red l n) = 1 → h ∈ G) →
      (∀ t : Matrix (Fin 2) (Fin 2) (ZMod (l ^ (n - 1))), t.det = 1 →
        ∃ g ∈ G, (g : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))).map (red l n) = t) →
      ∀ s : GL (Fin 2) (ZMod (l ^ n)),
        (s : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))).det = 1 → s ∈ G := by
  intro l n hl hl3 hn G hH hI
  -- the maps induced on the unit groups
  let F : (Matrix (Fin 2) (Fin 2) (ZMod (l ^ n)))ˣ →* (Matrix (Fin 2) (Fin 2) (ZMod (l ^ (n - 1))))ˣ :=
    Units.map ((red l n).mapMatrix : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n)) →+*
      Matrix (Fin 2) (Fin 2) (ZMod (l ^ (n - 1)))).toMonoidHom
  let D : (Matrix (Fin 2) (Fin 2) (ZMod (l ^ n)))ˣ →* (ZMod (l ^ n))ˣ :=
    Units.map (Matrix.detMonoidHom)
  have hF : ∀ u : (Matrix (Fin 2) (Fin 2) (ZMod (l ^ n)))ˣ,
      ((F u : (Matrix (Fin 2) (Fin 2) (ZMod (l ^ (n - 1))))ˣ) : Matrix (Fin 2) (Fin 2) (ZMod (l ^ (n - 1))))
        = (u : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))).map (red l n) := fun u => rfl
  have hD : ∀ u : (Matrix (Fin 2) (Fin 2) (ZMod (l ^ n)))ˣ,
      ((D u : (ZMod (l ^ n))ˣ) : ZMod (l ^ n)) = (u : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))).det :=
    fun u => rfl
  -- Step 1: commutators of matrices of determinant 1 lie in G
  have hcomm : ∀ u v : (Matrix (Fin 2) (Fin 2) (ZMod (l ^ n)))ˣ,
      (u : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))).det = 1 →
      (v : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))).det = 1 → u * v * u⁻¹ * v⁻¹ ∈ G := by
    intro u v hu hv
    have hdm : ∀ w : (Matrix (Fin 2) (Fin 2) (ZMod (l ^ n)))ˣ,
        (w : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))).det = 1 →
        ((w : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))).map (red l n)).det = 1 := by
      intro w hw
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hw, map_one]
    obtain ⟨g1, hg1, e1⟩ := hI _ (hdm u hu)
    obtain ⟨g2, hg2, e2⟩ := hI _ (hdm v hv)
    have E1 : F g1 = F u := Units.ext (by rw [hF, hF, e1])
    have E2 : F g2 = F v := Units.ext (by rw [hF, hF, e2])
    have hc : g1 * g2 * g1⁻¹ * g2⁻¹ ∈ G :=
      G.mul_mem (G.mul_mem (G.mul_mem hg1 hg2) (G.inv_mem hg1)) (G.inv_mem hg2)
    have hk : u * v * u⁻¹ * v⁻¹
        = (u * v * u⁻¹ * v⁻¹ * (g1 * g2 * g1⁻¹ * g2⁻¹)⁻¹) * (g1 * g2 * g1⁻¹ * g2⁻¹) := by group
    rw [hk]
    refine G.mul_mem (hH _ ?_ ?_) hc
    · have h1 : D (u * v * u⁻¹ * v⁻¹ * (g1 * g2 * g1⁻¹ * g2⁻¹)⁻¹) = 1 := by
        simp only [map_mul, map_inv]
        rw [mul_comm (D u) (D v), mul_comm (D g1) (D g2)]
        group
      rw [← hD, h1]; rfl
    · have h1 : F (u * v * u⁻¹ * v⁻¹ * (g1 * g2 * g1⁻¹ * g2⁻¹)⁻¹) = 1 := by
        simp only [map_mul, map_inv, E1, E2]
        group
      rw [← hF, h1]; rfl
  -- Step 2: elementary matrices are commutators
  obtain ⟨i2, h2⟩ := exists_inv l n 2 hl ((Nat.coprime_primes Nat.prime_two hl).2 (by omega))
  obtain ⟨i3, h3⟩ := exists_inv l n 3 hl ((Nat.coprime_primes Nat.prime_three hl).2 (by omega))
  have h2' : (2 : ZMod (l ^ n)) * i2 = 1 := by exact_mod_cast h2
  have h2'' : i2 * (2 : ZMod (l ^ n)) = 1 := by rw [mul_comm]; exact h2'
  have h3' : (3 : ZMod (l ^ n)) * i3 = 1 := by exact_mod_cast h3
  have hU : ∀ x : ZMod (l ^ n), eU x ∈ G := by
    intro x
    have h := hcomm (dg 2 i2 h2') (eU (x * i3)) (det_dg _ _ _) (det_eU _)
    rwa [eU_comm 2 i2 x (x * i3) h2' (by linear_combination x * h3')] at h
  have hL : ∀ x : ZMod (l ^ n), eL x ∈ G := by
    intro x
    have h := hcomm (dg i2 2 h2'') (eL (x * i3)) (det_dg _ _ _) (det_eL _)
    rwa [eL_comm i2 2 x (x * i3) h2'' (by linear_combination x * h3')] at h
  -- Step 3: determinant 1 and invertible upper left entry
  have key : ∀ s : (Matrix (Fin 2) (Fin 2) (ZMod (l ^ n)))ˣ,
      (s : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))).det = 1 →
      IsUnit ((s : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))) 0 0) → s ∈ G := by
    intro s hs hu
    obtain ⟨a', ha'⟩ := hu.exists_right_inv
    rw [decomp s a' hs ha']
    exact G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem
      (hL _) (hU _)) (hL _)) (hU _)) (hU _)) (hL _)) (hU _)) (hU _)
  -- Step 4: the general case
  intro s hs
  by_cases hu : IsUnit ((s : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))) 0 0)
  · exact key s hs hu
  · have hs' := hs
    rw [Matrix.det_fin_two] at hs'
    have hc : IsUnit ((s : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))) 1 0) :=
      (unit_or l n hl (by omega) _ _ _ _ hs').resolve_left hu
    have hw : eU (1 : ZMod (l ^ n)) * eL (-1) * eU 1 ∈ G := G.mul_mem (G.mul_mem (hU _) (hL _)) (hU _)
    have h1 : eU (1 : ZMod (l ^ n)) * eL (-1) * eU 1 * s ∈ G := by
      refine key _ ?_ ?_
      · simp only [Units.val_mul, Matrix.det_mul, det_eU, det_eL, hs, mul_one]
      · have e : ((eU (1 : ZMod (l ^ n)) * eL (-1) * eU 1 * s :
            (Matrix (Fin 2) (Fin 2) (ZMod (l ^ n)))ˣ) : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))) 0 0
            = (s : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))) 1 0 := by
          simp [eU, eL, Matrix.mul_apply, Fin.sum_univ_two]
        rw [e]; exact hc
    have h2 : s = (eU (1 : ZMod (l ^ n)) * eL (-1) * eU 1)⁻¹ * (eU (1 : ZMod (l ^ n)) * eL (-1) * eU 1 * s) := by
      group
    rw [h2]; exact G.mul_mem (G.inv_mem hw) h1

end OMA.P_mo_255902_c2

theorem OMA.solution : type_of% @OMA.S_mo_255902_c2.main := OMA.P_mo_255902_c2.main'

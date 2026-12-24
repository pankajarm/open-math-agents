import OMAStatements.S_mo_289050
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_289050.main := by
  intro p q X Y g
  have hdet : ∀ p : OMA.S_mo_289050.MinkC, (OMA.S_mo_289050.pauliMap p).det = OMA.S_mo_289050.minkQ p := by
    intro p
    rw [Matrix.det_fin_two]
    simp [OMA.S_mo_289050.pauliMap, OMA.S_mo_289050.minkQ]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hinj : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, Function.Injective (OMA.S_mo_289050.graphEmbed X) := by
    intro X a b h
    exact congrArg Prod.fst h
  refine ⟨?_, ?_, hdet p, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [OMA.S_mo_289050.MinkC]
  · simp [OMA.S_mo_289050.Twist]
  · constructor
    · intro h
      have h00 := congrFun (congrFun h 0) 0
      have h11 := congrFun (congrFun h 1) 1
      have h01 := congrFun (congrFun h 0) 1
      simp [OMA.S_mo_289050.pauliMap, Matrix.conjTranspose_apply, Complex.ext_iff] at h00 h11 h01
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h00, h11, h01.1, h01.2]
    · rintro ⟨h1, h2, h3, h4⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_289050.pauliMap, Matrix.conjTranspose_apply, Complex.ext_iff, h1, h2, h3, h4]
  · rw [OMA.S_mo_289050.penrosePlane, LinearMap.finrank_range_of_inj (hinj X)]
    simp
  · intro h
    apply Matrix.ext_of_mulVec_single
    intro i
    have : OMA.S_mo_289050.graphEmbed X (Pi.single i 1) ∈ OMA.S_mo_289050.penrosePlane Y := by
      rw [← h]; exact ⟨_, rfl⟩
    obtain ⟨w, hw⟩ := this
    have h1 : w = Pi.single i 1 := congrArg Prod.fst hw
    have h2 : Y.mulVec w = X.mulVec (Pi.single i 1) := congrArg Prod.snd hw
    rw [h1] at h2
    exact h2.symm
  · rw [← hdet, map_sub, ← Matrix.exists_mulVec_eq_zero_iff]
    constructor
    · rintro ⟨z, hz, ⟨a, ha⟩, ⟨b, hb⟩⟩
      have hab : a = b := (congrArg Prod.fst ha).trans (congrArg Prod.fst hb).symm
      subst hab
      refine ⟨a, ?_, ?_⟩
      · rintro rfl
        apply hz
        rw [← ha, map_zero]
      · rw [Matrix.sub_mulVec, sub_eq_zero]
        exact (congrArg Prod.snd ha).trans (congrArg Prod.snd hb).symm
    · rintro ⟨w, hw, h⟩
      rw [Matrix.sub_mulVec, sub_eq_zero] at h
      refine ⟨OMA.S_mo_289050.graphEmbed (OMA.S_mo_289050.pauliMap p) w, ?_, ⟨w, rfl⟩, ⟨w, ?_⟩⟩
      · intro h0
        exact hw (congrArg Prod.fst h0)
      · exact Prod.ext rfl h.symm
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, g.2]
    simp
  · intro h
    simp [Matrix.conjTranspose_mul, h, Matrix.mul_assoc]
  · intro a ha hn
    obtain ⟨a0, a1, a2, a3⟩ := a
    simp only at ha
    subst ha
    simp [OMA.S_mo_289050.qDotR] at hn
    refine ⟨?_, ?_, ?_⟩
    · apply LinearMap.ext
      intro u
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        simp [OMA.S_mo_289050.qLeft, OMA.S_mo_289050.qMulR]
      · linear_combination (-u.1) * hn
      · linear_combination (-u.2.1) * hn
      · linear_combination (-u.2.2.1) * hn
      · linear_combination (-u.2.2.2) * hn
    · intro u v
      simp [OMA.S_mo_289050.qLeft, OMA.S_mo_289050.qMulR, OMA.S_mo_289050.qDotR]
      linear_combination (u.1*v.1 + u.2.1*v.2.1 + u.2.2.1*v.2.2.1 + u.2.2.2*v.2.2.2) * hn
    · intro u v
      simp [OMA.S_mo_289050.qLeft, OMA.S_mo_289050.qMulR, OMA.S_mo_289050.qDotR]
      ring
  · intro a b h
    have := congrArg (fun f => f (1, 0, 0, 0)) h
    simpa [OMA.S_mo_289050.qLeft, OMA.S_mo_289050.qMulR] using this
  · apply LinearMap.ext
    intro u
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp [OMA.S_mo_289050.qLeft, OMA.S_mo_289050.qMulR]
  · apply LinearMap.ext
    intro u
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp [OMA.S_mo_289050.qLeft, OMA.S_mo_289050.qMulR]
  · rintro ⟨a, b, h, -⟩
    omega
  · rintro ⟨J, hJ, hη⟩
    have h2 : J (J (1,0,0,0)) = -(1,0,0,0) := by
      have := LinearMap.congr_fun hJ (1,0,0,0)
      simpa using this
    have h3 := hη (1,0,0,0) (J (1,0,0,0))
    have h4 := hη (1,0,0,0) (1,0,0,0)
    rw [h2] at h3
    generalize J (1,0,0,0) = u at h3 h4
    simp [OMA.S_mo_289050.minkDotR] at h3 h4
    have h5 : u.1 = 0 := by linarith
    rw [h5] at h4
    nlinarith [sq_nonneg u.2.1, sq_nonneg u.2.2.1, sq_nonneg u.2.2.2]

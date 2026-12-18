import OMAStatements.S_mo_393719

open OMA.S_mo_393719

private lemma eis_ext {x y : Eisenstein} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp only at hre him; subst hre; subst him; rfl

private lemma fin3_cases (i : Fin 3) : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ := by
  rcases i with ⟨v, hv⟩
  have h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma mat3_scalar_comm (c : Eisenstein) (M : Mat3) :
    Mat3.mul (Mat3.scalar c) M = Mat3.mul M (Mat3.scalar c) := by
  funext i j
  rcases c with ⟨cr, ci⟩
  rcases fin3_cases i with rfl | rfl | rfl <;>
  rcases fin3_cases j with rfl | rfl | rfl <;>
  (apply eis_ext <;>
   simp [Mat3.mul, Mat3.scalar, Eis.add, Eis.mul, Eis.zero] <;>
   ring)

theorem OMA.solution : type_of% @OMA.S_mo_393719.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- ω^3 = 1
    apply eis_ext <;> simp [Eis.mul, Eis.omega, Eis.one]
  · -- ω ≠ 1
    intro h
    have := congrArg Eisenstein.re h
    simp [Eis.omega, Eis.one] at this
  · -- ω - ω^2 ≠ 0
    intro h
    have := congrArg Eisenstein.re h
    simp [Eis.sub, Eis.omega, Eis.omega2, Eis.zero] at this
  · -- Part 2: U_ω(sl_2) defining relations
    intro a b
    rcases a with ⟨ar, ai⟩
    rcases b with ⟨br, bi⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · funext i j
      rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      (apply eis_ext <;>
       simp [Mat3.mul, Mat3.id, Mat3.scalar, Kmat, KinvMat, Eis.add, Eis.mul, Eis.one, Eis.zero, Eis.omega, Eis.omega2])
    · funext i j
      rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      (apply eis_ext <;>
       simp [Mat3.mul, Mat3.id, Mat3.scalar, Kmat, KinvMat, Eis.add, Eis.mul, Eis.one, Eis.zero, Eis.omega, Eis.omega2])
    · funext i j
      rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      (apply eis_ext <;>
       simp [Mat3.mul, Mat3.smul, Kmat, Emat, Eis.add, Eis.mul, Eis.one, Eis.zero, Eis.omega, Eis.omega2] <;>
       ring)
    · funext i j
      rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      (apply eis_ext <;>
       simp [Mat3.mul, Mat3.smul, Kmat, Fmat, Eis.add, Eis.mul, Eis.one, Eis.zero, Eis.omega, Eis.omega2])
    · funext i j
      rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      (apply eis_ext <;>
       simp [Mat3.mul, Mat3.smul, Mat3.sub, Kmat, KinvMat, Emat, Fmat, Eis.add, Eis.sub, Eis.mul, Eis.one, Eis.zero, Eis.omega, Eis.omega2] <;>
       ring)
  · -- Part 3: Frobenius center cubes
    intro a b
    have hE3 : Mat3.cube (Emat a b) =
        Mat3.scalar (Eis.mul (Eis.mul (Eis.mul a a) b) (Eis.add (Eis.mul a b) Eis.one)) := by
      rcases a with ⟨ar, ai⟩
      rcases b with ⟨br, bi⟩
      funext i j
      rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      (apply eis_ext <;>
       simp [Mat3.cube, Mat3.mul, Mat3.scalar, Emat, Eis.add, Eis.mul, Eis.one, Eis.zero] <;>
       ring)
    have hF3 : Mat3.cube (Fmat b) = Mat3.scalar b := by
      rcases b with ⟨br, bi⟩
      funext i j
      rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      (apply eis_ext <;>
       simp [Mat3.cube, Mat3.mul, Mat3.scalar, Fmat, Eis.add, Eis.mul, Eis.one, Eis.zero])
    have hK3 : Mat3.cube Kmat = Mat3.id := by
      funext i j
      rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      (apply eis_ext <;>
       simp [Mat3.cube, Mat3.mul, Mat3.id, Mat3.scalar, Kmat, Eis.add, Eis.mul, Eis.one, Eis.zero, Eis.omega, Eis.omega2])
    refine ⟨hE3, hF3, hK3, fun M => ?_⟩
    rw [hE3, hF3, hK3]
    exact ⟨mat3_scalar_comm _ M, mat3_scalar_comm _ M, mat3_scalar_comm Eis.one M⟩
  · -- Part 4: Non-abelianness K * F(b) ≠ F(b) * K
    intro b h
    have h10 := congrFun (congrFun h ⟨1, by decide⟩) ⟨0, by decide⟩
    have hre := congrArg Eisenstein.re h10
    simp [Mat3.mul, Kmat, Fmat, Eis.add, Eis.mul, Eis.one, Eis.zero, Eis.omega] at hre

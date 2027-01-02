import OMAStatements.S_mo_424864_c2

open OMA.S_mo_424864_c2 Matrix
open scoped Kronecker

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {m : ℕ}

private lemma baseSparse {U : Mat I} (h : M m U) : sparse U := by
  obtain ⟨σ,d,_,hu⟩ := h
  intro i j k hi hj
  have e (l) (h : U l k ≠ 0) : l = σ k := by
    by_contra hn
    exact h ((hu l k).trans (if_neg hn))
  exact (e i hi).trans (e j hj).symm

private lemma mult {U V : Mat I} (u : sparse U) (v : sparse V) : sparse (U*V) := by
  intro i j k hi hj
  have pick (r) (h : (U*V) r k ≠ 0) : ∃ s, U r s ≠ 0 ∧ V s k ≠ 0 := by
    by_contra bad
    apply h
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : U r s = 0
    · rw [hs,zero_mul]
    have hv : V s k = 0 := Classical.byContradiction (fun hw => bad ⟨s,hs,hw⟩)
    rw [hv,mul_zero]
  obtain ⟨s,a,b⟩ := pick i hi
  obtain ⟨t,c,d⟩ := pick j hj
  have : s = t := v s t k b d
  subst t
  exact u i j s a c

private lemma kronSparse {U : Mat I} {V : Mat J} (u : sparse U) (v : sparse V) :
    sparse (U ⊗ₖ V) := by
  intro i j k hi hj
  change U i.1 k.1 * V i.2 k.2 ≠ 0 at hi
  change U j.1 k.1 * V j.2 k.2 ≠ 0 at hj
  exact Prod.ext (u _ _ _ (left_ne_zero_of_mul hi) (left_ne_zero_of_mul hj))
    (v _ _ _ (right_ne_zero_of_mul hi) (right_ne_zero_of_mul hj))

private lemma baseOne : M m (1 : Mat I) := by
  exact ⟨Equiv.refl I,fun _ => 1,fun _ => one_pow _,fun i j => Matrix.one_apply⟩

private lemma kronM {U : Mat I} {V : Mat J} (u : M m U) (v : M m V) :
    M m (U ⊗ₖ V) := by
  obtain ⟨σ,d,hd,hU⟩ := u
  obtain ⟨τ,e,he,hV⟩ := v
  refine ⟨σ.prodCongr τ,fun j => d j.1 * e j.2,?_,?_⟩
  · intro j
    rw [mul_pow,hd,he,one_mul]
  · rintro ⟨i,j⟩ ⟨s,t⟩
    change U i s * V j t = if (i,j) = (σ s,τ t) then d s * e t else 0
    by_cases hi : i = σ s <;> by_cases hj : j = τ t <;> simp [hU,hV,hi,hj]

private lemma pull (maxi : Maximal m I) {H : Set (Mat J)} (hH : Extension m H)
    (φ : Mat I → Mat J) (inj : Function.Injective φ)
    (one : φ 1 = 1) (mul : ∀ X Y, φ (X*Y) = φ X * φ Y)
    (adj : ∀ X, φ Xᴴ = (φ X)ᴴ) (bm : ∀ X, M m X → M m (φ X)) :
    ∀ X, φ X ∈ H → sparse X := by
  apply maxi (φ ⁻¹' H)
  refine ⟨hH.finite.preimage inj.injOn,fun X h => hH.base _ (bm X h),?_,?_,?_⟩
  · intro X hX Y hY
    change φ (X*Y) ∈ H
    rw [mul]
    exact hH.closed _ hX _ hY
  · intro X hX
    change φ (Xᴴ) ∈ H
    rw [adj]
    exact hH.inv _ hX
  · intro X hX
    obtain ⟨ha,hb⟩ := hH.isUnit (φ X) hX
    exact ⟨inj (by rw [mul,adj,one,ha]),inj (by rw [mul,adj,one,hb])⟩

private def phase (k : I) (z : ℂ) : Mat I := 1 + Matrix.single k k (z-1)

private lemma phaseM (k : I) (z : ℂ) (hz : z^m = 1) : M m (phase k z) := by
  refine ⟨Equiv.refl I, fun j => if j=k then z else 1,?_,?_⟩
  · intro j
    by_cases e : j = k <;> simp [e,hz]
  · intro i j
    by_cases h : j = k
    · subst j
      by_cases e : i = k
      · subst i
        simp [phase,Matrix.single]
      · simp [phase,Matrix.single,e,Ne.symm e]
    · simp [phase,Matrix.one_apply,Matrix.single,h,Ne.symm h]

private lemma entry {U : Mat I} (hu : OMA.S_mo_424864_c2.unit U) (k : I) (z : ℂ) (i j : I) :
    (U * phase k z * Uᴴ) i j =
      (if i=j then 1 else 0) + U i k * (z-1) * star (U j k) := by
  rw [phase,mul_add,add_mul,mul_one,hu.1,Matrix.add_apply,Matrix.one_apply,
    Matrix.mul_apply,Finset.sum_eq_single k]
  · rw [Matrix.mul_single_apply_same,Matrix.conjTranspose_apply]
  · intro b _ hb
    rw [Matrix.mul_single_apply_of_ne (z-1) k k i b hb U,zero_mul]
  · simp

private lemma detect {U : Mat I} (hu : OMA.S_mo_424864_c2.unit U)
    (phases : ∃ z w : ℂ, z^m = 1 ∧ w^m = 1 ∧ z ≠ 1 ∧ w ≠ 1 ∧ z ≠ w)
    (h : ∀ A, M m A → sparse (U*A*Uᴴ)) : sparse U := by
  obtain ⟨z,w,hz,hw,z1,w1,diff⟩ := phases
  intro i j k hi hj
  by_contra ne
  have eq (r : ℂ) (hr : r^m = 1) (r1 : r ≠ 1) :
      1 + U i k * (r-1) * star (U i k) = 0 := by
    let A := U * phase k r * Uᴴ
    have off : A j i ≠ 0 := by
      unfold A
      rw [entry hu,if_neg (Ne.symm ne),zero_add]
      exact mul_ne_zero (mul_ne_zero hj (sub_ne_zero.mpr r1)) (star_ne_zero.mpr hi)
    have diag : A i i = 0 := Classical.byContradiction
      (fun nz => ne (h _ (phaseM k r hr) i j i nz off))
    unfold A at diag
    rw [entry hu,if_pos rfl] at diag
    exact diag
  have e := add_left_cancel ((eq z hz z1).trans (eq w hw w1).symm)
  apply diff
  exact sub_left_inj.mp (mul_left_cancel₀ hi (mul_right_cancel₀ (star_ne_zero.mpr hi) e))

theorem OMA.solution : type_of% @OMA.S_mo_424864_c2.main := by
  intro m _ phases I J _ _ _ _ _ _ mi mj H he U V P Q hu hv hp hq ht
  have p := he.base _ hp
  have q := he.base _ hq
  have hp' := he.isUnit _ p
  have hq' := he.isUnit _ q
  have h : U ⊗ₖ V ∈ H := by
    have e := he.closed _ (he.inv P p) _ (he.closed _ ht _ (he.inv Q q))
    rw [Matrix.mul_assoc _ Q, hq'.1,mul_one,← Matrix.mul_assoc,hp'.2,one_mul] at e
    exact e
  have adj := he.inv _ h
  rw [conjTranspose_kronecker] at adj
  have conj (A : Mat I) (B : Mat J) (a : M m A) (b : M m B) :
      (U*A*Uᴴ) ⊗ₖ (V*B*Vᴴ) ∈ H := by
    rw [mul_kronecker_mul,mul_kronecker_mul]
    exact he.closed _ (he.closed _ h _ (he.base _ (kronM a b))) _ adj
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨j⟩ := ‹Nonempty J›
  have su : sparse U := by
    apply detect hu phases
    intro A ha
    have hit := conj A 1 ha baseOne
    rw [mul_one,hv.1] at hit
    refine pull mi he (fun X => X ⊗ₖ (1:Mat J)) ?_ one_kronecker_one ?_ ?_
      (fun _ h => kronM h baseOne) _ hit
    · intro X Y eq
      ext r s
      have k := congrArg (fun D : Mat (I × J) => D (r,j) (s,j)) eq
      simpa [kroneckerMap_apply] using k
    · intro X Y
      rw [← mul_kronecker_mul,mul_one]
    · intro X
      rw [conjTranspose_kronecker,conjTranspose_one]
  have sv : sparse V := by
    apply detect hv phases
    intro B hb
    have hit := conj 1 B baseOne hb
    rw [mul_one,hu.1] at hit
    refine pull mj he (fun X => (1:Mat I) ⊗ₖ X) ?_ one_kronecker_one ?_ ?_
      (fun _ h => kronM baseOne h) _ hit
    · intro X Y eq
      ext r s
      have k := congrArg (fun D : Mat (I × J) => D (i,r) (i,s)) eq
      simpa [kroneckerMap_apply] using k
    · intro X Y
      rw [← mul_kronecker_mul,mul_one]
    · intro X
      rw [conjTranspose_kronecker,conjTranspose_one]
  exact ⟨su,sv,mult (mult (baseSparse hp) (kronSparse su sv)) (baseSparse hq)⟩

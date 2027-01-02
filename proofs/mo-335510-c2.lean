import OMAStatements.S_mo_335510_c2
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Tactic.Group

open OMA.S_mo_335510_c2

variable {G : Type} [Group G]

private theorem stepEq (o : ℕ → Bool) (p q v : ℕ → G) (i : ℕ) :
    (if o i then q i * v i = v (i+1) * p i else q i * v (i+1) = v i * p i) ↔
      stepArrow o q i * v i = v (i+1) * stepArrow o p i := by
  cases h : o i with
  | true => simp [stepArrow,h]
  | false =>
    simp only [stepArrow,h, Bool.false_eq_true, if_false]
    rw [inv_mul_eq_iff_eq_mul,← mul_assoc, eq_mul_inv_iff_mul_eq, eq_comm]

private theorem charRow (o : ℕ → Bool) (n : ℕ) (p q v : ℕ → G)
    (hv : rowMap o n p q v) (i : ℕ) (hi : i ≤ n+1) :
    v i * pathProd o p i = pathProd o q i := by
  induction i with
  | zero => simp [hv.1,pathProd]
  | succ i ih =>
    rw [pathProd,pathProd,← mul_assoc,← (stepEq o p q v i).mp (hv.2.2 i (by omega)),
        mul_assoc,ih (by omega)]

theorem OMA.solution : type_of% @OMA.S_mo_335510_c2.main := by
  intro G _ U n o ho
  have uniq (p q v w : ℕ → G) (hv : rowMap o n p q v) (hw : rowMap o n p q w) :
      v = w := by
    funext i
    by_cases h : i ≤ n+1
    · exact mul_right_cancel ((charRow o n p q v hv i h).trans
        (charRow o n p q w hw i h).symm)
    · rw [hv.2.1 i (by omega),hw.2.1 i (by omega)]
  have ex (p q : ℕ → G) : (∃ v, rowMap o n p q v) ↔
      pathProd o p (n+1) = pathProd o q (n+1) := by
    constructor
    · rintro ⟨v,hv⟩
      have e := charRow o n p q v hv (n+1) le_rfl
      rwa [hv.2.1 _ (by omega),one_mul] at e
    · intro h
      let v := fun i => if i ≤ n+1 then pathProd o q i * (pathProd o p i)⁻¹ else 1
      refine ⟨v, ?_, ?_, ?_⟩
      · simp [v,pathProd]
      · intro i hi
        by_cases e : i = n+1
        · subst i; simp [v,h]
        · simp [v,show ¬ i ≤ n+1 by omega]
      · intro i hi
        apply (stepEq o p q v i).mpr
        simp only [v,if_pos (show i ≤ n+1 by omega),
          if_pos (show i+1 ≤ n+1 by omega),pathProd]
        group
  have nm (g : G) : pathProd o (normalRow n g) (n+1) = g := by
    have h : ∀ i ≤ n, pathProd o (normalRow n g) i = 1 := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pathProd, ih (by omega)]
        simp [stepArrow,normalRow,show n ≠ i by omega]
    rw [pathProd,h n le_rfl]
    simp [stepArrow,ho,normalRow]
  refine ⟨fun p q => ⟨ex p q,uniq p q⟩, fun g => ⟨?_,nm g⟩, ?_⟩
  · intro i hi
    have ne : n ≠ i := by rintro rfl; simp [ho] at hi
    simpa [normalRow,ne] using U.one_mem
  · intro p
    let g := pathProd o p (n+1)
    obtain ⟨v,hv⟩ := (ex p (normalRow n g)).mpr (nm g).symm
    refine ⟨g,⟨v,hv,fun w hw => uniq _ _ _ _ hw hv⟩,?_⟩
    intro y hy
    exact (nm y).symm.trans ((ex p (normalRow n y)).mp hy.exists).symm

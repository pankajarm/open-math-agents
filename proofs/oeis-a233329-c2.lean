import OMAStatements.S_oeis_a233329_c2

/-! Everything from here to the line "New part" is copied from the merged parent proof
`proofs/oeis-a233329.lean` (upstream main), only renamed to the `-c2` statement; its final
theorem, renamed `parent_main`, proves conjuncts 1 to 3. The parent proof file names no handle;
the PR that filed the file now on main was not found. -/

namespace OMA.S_oeis_a233329_c2

private instance : Group Symmetry where
  mul a b := ⟨a.halfTurn.xor b.halfTurn, a.reflect.xor b.reflect⟩
  one := ⟨false,false⟩
  inv := id
  one_mul := by rintro ⟨a,b⟩; cases a <;> cases b <;> rfl
  mul_one := by rintro ⟨a,b⟩; cases a <;> cases b <;> rfl
  mul_assoc := by rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
  inv_mul_cancel := by rintro ⟨a,b⟩; cases a <;> cases b <;> rfl

private abbrev Pair (k : ℕ) := {v : Fin (k+1) × Fin (k+1) // v.1.val ≤ v.2.val+1}

private def flip {k : ℕ} (x : Pair k) : Pair k :=
  ⟨(x.val.2.rev,x.val.1.rev),by
    have h := x.property
    have a := x.val.1.isLt
    have b := x.val.2.isLt
    simp only [Fin.val_rev]
    omega⟩

@[simp] private theorem flip_flip {k : ℕ} (x : Pair k) : flip (flip x) = x := by
  apply Subtype.ext
  simp [flip]

private def splitCore {k : ℕ} : Core k ≃ Pair k × Pair k where
  toFun e := (⟨(e.val.x,e.val.w),e.property.1⟩,⟨(e.val.z,e.val.y),e.property.2.2.1⟩)
  invFun := fun (a,b) => ⟨⟨a.val.1,b.val.2,b.val.1,a.val.2⟩, by
    refine ⟨a.property,?_,b.property,?_⟩
    · have := b.val.2.isLt; omega
    · have := a.val.2.isLt; omega⟩
  left_inv := by rintro ⟨⟨_,_,_,_⟩,_⟩; rfl
  right_inv := by rintro ⟨⟨⟨_,_⟩,_⟩,⟨⟨_,_⟩,_⟩⟩; rfl

private def move {k : ℕ} (g : Symmetry) (p : Pair k × Pair k) : Pair k × Pair k :=
  let h := if g.halfTurn then p.swap else p
  if g.reflect then (flip h.1,flip h.2) else h

private instance {k : ℕ} : MulAction Symmetry (Pair k × Pair k) where
  smul := move
  one_smul := by rintro ⟨a,b⟩; rfl
  mul_smul := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨u,v⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      change move ⟨_,_⟩ (u,v) = move _ (move _ (u,v)) <;>
      simp [move]

private theorem relates {k : ℕ} (g : Symmetry) (a b : Core k) :
    actionEdges g b.val = a.val ↔ g • splitCore b = splitCore a := by
  rcases g with ⟨s,f⟩
  rcases a with ⟨⟨x,y,z,w⟩,ha⟩
  rcases b with ⟨⟨x',y',z',w'⟩,hb⟩
  cases s <;> cases f <;>
    change _ ↔ move _ _ = _ <;>
    simp [actionEdges,move,splitCore,flip,Prod.ext_iff,Subtype.ext_iff,Edges.mk.injEq] <;> tauto

private def orbitEquiv (k : ℕ) :
    Quot (fun a b : Core k => ∃ g : Symmetry, actionEdges g b.val = a.val) ≃
      Quotient (MulAction.orbitRel Symmetry (Pair k × Pair k)) where
  toFun := Quot.map splitCore fun a b h => by
    obtain ⟨g,hg⟩ := h
    exact ⟨g,(relates g a b).mp hg⟩
  invFun := Quot.map splitCore.symm fun a b h => by
    obtain ⟨g,hg⟩ := h
    exact ⟨g,(relates g _ _).mpr (by simpa using hg)⟩
  left_inv := by rintro ⟨a⟩; change Quot.mk _ (splitCore.symm (splitCore a)) = _; simp
  right_inv := by rintro ⟨a⟩; change Quot.mk _ (splitCore (splitCore.symm a)) = _; simp

end OMA.S_oeis_a233329_c2

namespace OMA.S_oeis_a233329_c2

private def triangleSplit (k : ℕ) :
    Pair k ≃ ((Σ w : Fin (k+1), Fin (w.val+1)) ⊕ Fin k) where
  toFun p := if h : p.val.1.val ≤ p.val.2.val then
    .inl ⟨p.val.2,⟨p.val.1.val,by omega⟩⟩ else
    .inr ⟨p.val.2.val,by have := p.val.1.isLt; omega⟩
  invFun
    | .inl ⟨w,x⟩ => ⟨(⟨x.val,by have := x.isLt; have := w.isLt; omega⟩,w),by change x.val ≤ w.val+1; have := x.isLt; omega⟩
    | .inr w => ⟨(⟨w.val+1,by have := w.isLt; omega⟩,⟨w.val,by omega⟩),by simp⟩
  left_inv := by
    rintro ⟨⟨x,w⟩,hp⟩
    dsimp only
    by_cases h : x.val ≤ w.val
    · simp [h]
    · simp only [h, ↓reduceDIte]
      apply Subtype.ext
      apply Prod.ext
      · apply Fin.ext
        dsimp at hp ⊢
        omega
      · rfl
  right_inv := by
    rintro (⟨w,x⟩|w)
    · dsimp
      split
      · rfl
      · have := x.isLt; omega
    · simp

private theorem pair_count (k : ℕ) :
    2*Fintype.card (Pair k) = (k+1)*(k+2)+2*k := by
  rw [Fintype.card_congr (triangleSplit k), Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i+1)]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have h := Finset.sum_range_id_mul_two (k+1)
  simp only [Nat.add_sub_cancel] at h
  nlinarith

private abbrev Fixed (k : ℕ) := {p : Pair k // flip p = p}

private lemma fixed_second {k : ℕ} (a : Fixed k) : a.val.val.1.rev = a.val.val.2 :=
  congrArg (fun b : Pair k => b.val.2) a.property

private def fixedIndex (k : ℕ) : Fixed k ≃ Fin ((k+3)/2) where
  toFun a := ⟨a.val.val.1.val,by
    have bound := a.val.property
    rw [←fixed_second a] at bound
    simp only [Fin.val_rev] at bound
    have b := a.val.val.1.isLt
    omega⟩
  invFun a :=
    let x : Fin (k+1) := ⟨a.val,by have := a.isLt; omega⟩
    ⟨⟨(x,x.rev),by have := a.isLt; simp only [Fin.val_rev]; dsimp [x]; omega⟩,by
      apply Subtype.ext
      simp [flip]⟩
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (fixed_second a)
  right_inv _ := rfl

private theorem fixed_count (k : ℕ) : Nat.card (Fixed k) = (k+3)/2 := by
  rw [Nat.card_congr (fixedIndex k), Nat.card_fin]

end OMA.S_oeis_a233329_c2

namespace OMA.S_oeis_a233329_c2
open MulAction

private abbrev FixBy (k : ℕ) (s r : Bool) :=
  fixedBy (Pair k × Pair k) (⟨s,r⟩ : Symmetry)

private def idFix (k : ℕ) : FixBy k false false ≃ Pair k × Pair k where
  toFun := Subtype.val
  invFun a := ⟨a,rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def turnFix (k : ℕ) : FixBy k true false ≃ Pair k where
  toFun a := a.val.1
  invFun a := ⟨(a,a),rfl⟩
  left_inv a := by
    apply Subtype.ext
    have hh := congrArg (fun v : Pair k × Pair k => v.2) (show _ • a.val = a.val from a.property)
    exact Prod.ext rfl hh
  right_inv _ := rfl

private def mirrorFix (k : ℕ) : FixBy k false true ≃ Fixed k × Fixed k where
  toFun a :=
    (⟨a.val.1,congrArg Prod.fst a.property⟩, ⟨a.val.2,congrArg Prod.snd a.property⟩)
  invFun a := ⟨(a.1.val,a.2.val),Prod.ext a.1.property a.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def jointFix (k : ℕ) : FixBy k true true ≃ Pair k where
  toFun a := a.val.1
  invFun a := ⟨(a,flip a),Prod.ext (flip_flip a) rfl⟩
  left_inv a := by
    apply Subtype.ext
    have hh := congrArg (fun v : Pair k × Pair k => v.2) (show _ • a.val = a.val from a.property)
    exact Prod.ext rfl hh
  right_inv _ := rfl

private theorem burnside_count (k : ℕ) :
    4*column k = Fintype.card (Pair k)^2 + 2*Fintype.card (Pair k) + ((k+3)/2)^2 := by
  classical
  let A := Pair k × Pair k
  let (g : Symmetry) : Fintype (fixedBy A g) := Fintype.ofFinite _
  let : Fintype (Quotient (orbitRel Symmetry A)) := Fintype.ofFinite _
  have h := sum_card_fixedBy_eq_card_orbits_mul_card_group Symmetry A
  have hcol : column k = Fintype.card (Quotient (orbitRel Symmetry A)) := by
    rw [column,Nat.card_congr (orbitEquiv k),Nat.card_eq_fintype_card]
  have hsum : (Finset.univ : Finset Symmetry) =
      {⟨false,false⟩,⟨false,true⟩,⟨true,false⟩,⟨true,true⟩} := by decide
  rw [hsum] at h
  simp only [Finset.sum_insert (by decide : (⟨false,false⟩:Symmetry) ∉
      ({⟨false,true⟩,⟨true,false⟩,⟨true,true⟩}:Finset Symmetry)),
    Finset.sum_insert (by decide : (⟨false,true⟩:Symmetry) ∉ ({⟨true,false⟩,⟨true,true⟩}:Finset Symmetry)),
    Finset.sum_insert (by decide : (⟨true,false⟩:Symmetry) ∉ ({⟨true,true⟩}:Finset Symmetry)),
    Finset.sum_singleton] at h
  have hid : Fintype.card (fixedBy A (⟨false,false⟩:Symmetry)) = Fintype.card (Pair k)^2 := by
    rw [Fintype.card_congr (idFix k), Fintype.card_prod, pow_two]
  have hturn := Fintype.card_congr (turnFix k)
  have hjoint := Fintype.card_congr (jointFix k)
  have hmirror : Fintype.card (fixedBy A (⟨false,true⟩:Symmetry)) = ((k+3)/2)^2 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_congr (mirrorFix k),Nat.card_prod,fixed_count,pow_two]
  have groupOrder : Fintype.card Symmetry=4 := by decide
  change Fintype.card (fixedBy A (⟨true,false⟩:Symmetry)) = _ at hturn
  change Fintype.card (fixedBy A (⟨true,true⟩:Symmetry)) = _ at hjoint
  rw [hid,hturn,hjoint,hmirror,groupOrder,←hcol] at h
  omega

end OMA.S_oeis_a233329_c2

namespace OMA.S_oeis_a233329_c2
open PowerSeries

private theorem even_column (a : ℕ → ℕ) (h : ∀ k,32*(a k:ℤ)=numerator k) (t : ℕ) :
    2*a (2*t) = (t+1)*(t+2)*(2*(t+1)^2-1) := by
  have z := h (2*t)
  simp [numerator,pow_mul] at z
  have hle : 1 ≤ 2*(t+1)^2 := by nlinarith
  zify [hle]
  linarith only [z]

private theorem column_gf (a : ℕ → ℕ) (h : ∀ k,32*(a k:ℤ)=numerator k) :
    (mk fun k => (a k:ℚ))*(1+X)^2*(1-X)^5 = 1+4*X+X^2 := by
  let A : PowerSeries ℚ := mk fun k => (a k:ℚ)
  change A*(1+X)^2*(1-X)^5 = _
  have ha (k : ℕ) : (a k:ℚ) =
      (2*(k:ℚ)^4+20*(k:ℚ)^3+68*(k:ℚ)^2+90*(k:ℚ)+37-(2*(k:ℚ)+5)*(-1:ℚ)^k)/32 := by
    have hz := h k
    unfold numerator at hz
    apply (eq_div_iff (by norm_num)).mpr
    have hz' : 32*(a k:ℚ)=
      2*(k:ℚ)^4+20*(k:ℚ)^3+68*(k:ℚ)^2+90*(k:ℚ)+37-(2*(k:ℚ)+5)*(-1:ℚ)^k := by
      exact_mod_cast hz
    linarith
  rw [show A*(1+X)^2*(1-X)^5 =
      A - 3 • (A*X^1) + A*X^2 + 5 • (A*X^3) - 5 • (A*X^4) -
      A*X^5 + 3 • (A*X^6) - A*X^7 by simp only [nsmul_eq_mul]; ring]
  rw [show (1+4*X+X^2 : PowerSeries ℚ) = 1 + 4 • (X^1) + X^2 by simp [nsmul_eq_mul]]
  ext n
  simp only [map_sub,map_add,map_nsmul,coeff_mul_X_pow',coeff_one,coeff_X_pow,A,coeff_mk]
  by_cases hs : n<7
  · interval_cases n <;> norm_num [ha]
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 7 ≤ n by omega)
    simp only [show 7+m=m+7 by omega]
    simp only [show 1 ≤ m+7 by omega,show 2 ≤ m+7 by omega,show 3 ≤ m+7 by omega,
      show 4 ≤ m+7 by omega,show 5 ≤ m+7 by omega,show 6 ≤ m+7 by omega,show 7 ≤ m+7 by omega,
      show m+7 ≠ 0 by omega,show m+7 ≠ 1 by omega,show m+7 ≠ 2 by omega,if_true,if_false]
    rw [show m+7-1=m+6 by omega, show m+7-2=m+5 by omega,show m+7-3=m+4 by omega,
      show m+7-4=m+3 by omega,show m+7-5=m+2 by omega,show m+7-6=m+1 by omega,
      show m+7-7=m by omega]
    simp only [ha,pow_add,Nat.cast_add,nsmul_eq_mul]
    norm_num; ring

end OMA.S_oeis_a233329_c2

namespace OMA.S_oeis_a233329_c2

private theorem all_columns (k : ℕ) : 32*(column k:ℤ)=numerator k := by
  let m : ℤ := Fintype.card (Pair k)
  have hm : 2*m = ((k:ℤ)+1)*(k+2)+2*k := by dsimp [m]; exact_mod_cast pair_count k
  have hb : 4*(column k:ℤ) = m^2 + 2*m + (((k+3)/2:ℕ):ℤ)^2 := by
    dsimp [m]
    exact_mod_cast burnside_count k
  have hsq := congrArg (fun x : ℤ => x^2) hm
  change (2*m)^2 = (((k:ℤ)+1)*(k+2)+2*k)^2 at hsq
  let t := k/2
  rcases Nat.mod_two_eq_zero_or_one k with h|h
  · have sk : k = 2*t := by dsimp [t]; omega
    have hdiv : (k+3)/2 = t+1 := by omega
    rw [hdiv] at hb
    have power : (-1:ℤ)^k=1 := by rw [sk,pow_mul]; norm_num
    simp only [numerator,power, mul_one]
    simp only [Nat.cast_add,Nat.cast_one] at hb
    have kk : (k:ℤ) = 2*(t:ℤ) := by exact_mod_cast sk
    rw [kk] at hm hsq ⊢
    nlinarith
  · have sk : k = 2*t+1 := by dsimp [t]; omega
    have hdiv : (k+3)/2 = t+2 := by omega
    rw [hdiv] at hb
    have power : (-1:ℤ)^k= -1 := by rw [sk,pow_succ,pow_mul]; norm_num
    simp only [numerator,power, mul_neg, mul_one]
    simp only [Nat.cast_add,Nat.cast_ofNat] at hb
    have kk : (k:ℤ) = 2*(t:ℤ)+1 := by exact_mod_cast sk
    rw [kk] at hm hsq ⊢
    nlinarith

end OMA.S_oeis_a233329_c2

open OMA.S_oeis_a233329_c2 in
theorem parent_main :
    (∀ k, 32*(column k:ℤ)=numerator k) ∧
    (PowerSeries.mk fun k => (column k:ℚ))*(1+PowerSeries.X)^2*(1-PowerSeries.X)^5 =
      1+4*PowerSeries.X+PowerSeries.X^2 ∧
    (∀ t, 2*column (2*t) = (t+1)*(t+2)*(2*(t+1)^2-1)) :=
  ⟨all_columns,column_gf column all_columns,even_column column all_columns⟩

/-! New part: conjunct 4 (Hurt's formula). `2 ⌊i j/2⌋ + (i mod 2)(j mod 2) = i j` gives, by
induction on `m`, `4 ∑_{i=1}^{m} ⌊i j/2⌋ + 2 (j mod 2) ⌊(m+1)/2⌋ = j m (m+1)`; with `m = j + 1`,
`8 S(j) = 2 j (j+1)(j+2) - (1 - (-1)^j)(j+1)` for the inner sum `S(j)`. Induction on `k` then gives
`32 ∑_{j=1}^{k+1} S(j) = numerator k`, and conjunct 1 gives `column k` equal to the double sum. This
part does not use the parent's lemmas. -/

namespace OMA.A233329C2New

/-- Hurt's double sum `∑_{j=1}^{k+1} ∑_{i=1}^{j+1} ⌊i j / 2⌋`. -/
def hurt (k : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 (k + 1), ∑ i ∈ Finset.Icc 1 (j + 1), i * j / 2

lemma half (n j : ℕ) : 2 * (n * j / 2) + (n % 2) * (j % 2) = n * j := by
  have h := Nat.div_add_mod (n * j) 2
  rw [Nat.mul_mod] at h
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
    rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;> simp [hn, hj] at h ⊢ <;> omega

lemma inner (j m : ℕ) :
    4 * (∑ i ∈ Finset.Icc 1 m, i * j / 2) + 2 * (j % 2) * ((m + 1) / 2) = j * m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 := half (m + 1) j
    have h2 : (m + 1 + 1) / 2 = (m + 1) / 2 + (m + 1) % 2 := by omega
    rw [h2]
    nlinarith [ih, h1]

lemma inner_z (j : ℕ) : 8 * ((∑ i ∈ Finset.Icc 1 (j + 1), i * j / 2 : ℕ) : ℤ) =
    2 * (j : ℤ) * (j + 1) * (j + 2) - (1 - (-1 : ℤ) ^ j) * (j + 1) := by
  have h := inner j (j + 1)
  rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
  · have h3 : 2 * t % 2 = 0 := by omega
    rw [h3] at h
    have h' : (4 * (∑ i ∈ Finset.Icc 1 (2 * t + 1), i * (2 * t) / 2) : ℤ) =
        ((2 * t * (2 * t + 1) * (2 * t + 1 + 1) : ℕ) : ℤ) := by
      rw [← h]; push_cast; ring
    push_cast at h' ⊢
    rw [pow_mul]; norm_num
    linear_combination 2 * h'
  · have h3 : (2 * t + 1) % 2 = 1 := by omega
    have h4 : (2 * t + 1 + 1 + 1) / 2 = t + 1 := by omega
    rw [h3, h4] at h
    have h' : (4 * (∑ i ∈ Finset.Icc 1 (2 * t + 1 + 1), i * (2 * t + 1) / 2) : ℤ) + 2 * (t + 1) =
        (((2 * t + 1) * (2 * t + 1 + 1) * (2 * t + 1 + 1 + 1) : ℕ) : ℤ) := by
      rw [← h]; push_cast; ring
    push_cast at h' ⊢
    rw [pow_succ, pow_mul]; norm_num
    linear_combination 2 * h'

theorem hurt_eq (k : ℕ) : 32 * (hurt k : ℤ) =
    2*(k:ℤ)^4+20*(k:ℤ)^3+68*(k:ℤ)^2+90*(k:ℤ)+37-(2*(k:ℤ)+5)*(-1:ℤ)^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    unfold hurt at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, mul_add, ih]
    have h := inner_z (k + 1 + 1)
    push_cast at h ⊢
    rw [pow_succ, pow_succ] at h
    rw [pow_succ]
    linear_combination 4 * h

end OMA.A233329C2New

theorem OMA.solution : type_of% @OMA.S_oeis_a233329_c2.main := by
  refine ⟨parent_main, fun k => ?_⟩
  have h1 := parent_main.1 k
  have h2 := OMA.A233329C2New.hurt_eq k
  unfold OMA.S_oeis_a233329_c2.numerator at h1
  unfold OMA.A233329C2New.hurt at h2
  have h3 : (OMA.S_oeis_a233329_c2.column k : ℤ) =
      ((∑ j ∈ Finset.Icc 1 (k + 1), ∑ i ∈ Finset.Icc 1 (j + 1), i * j / 2 : ℕ) : ℤ) := by
    linarith
  exact_mod_cast h3

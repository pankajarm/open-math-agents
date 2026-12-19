import OMAStatements.S_mo_419193
import Mathlib
-- Credit: @pankajarm
-- Proof of MathOverflow 419193 formalization: explicit left Kan extension model L_n = (+) X_k over
-- normal-form degeneracy words, Moore normalization comparison, and an explicit test object for r = 0, 1.

namespace OMA.S_mo_419193

section Infra
variable {B B' : BicomplexData}

theorem fcast (f : BicomplexHom B B') {a c b : Nat} (h : c = b) (x : B.obj a c) :
    f.toFun a b (cast (congrArg (B.obj a) h) x) = cast (congrArg (B'.obj a) h) (f.toFun a c x) := by
  subst h; rfl

theorem totMap_totDiff (f : BicomplexHom B B') (n : Nat) (x : TotObj B (n + 1)) :
    totMap f n (totDiff B n x) = totDiff B' n (totMap f (n + 1) x) := by
  funext i
  simp only [totMap, totDiff, map_add, map_zsmul, f.comm_dh, f.comm_dv]
  rw [fcast, fcast] <;> simp only [Fin.val_mk] <;> omega

theorem totMap_totDiffAll (f : BicomplexHom B B') (n : Nat) (x : TotObj B n) :
    totMap f (n - 1) (totDiffAll B n x) = totDiffAll B' n (totMap f n x) := by
  cases n with
  | zero => funext i; exact map_zero _
  | succ n => exact totMap_totDiff f n x

theorem totMap_add (f : BicomplexHom B B') (n : Nat) (x y : TotObj B n) :
    totMap f n (x + y) = totMap f n x + totMap f n y := by
  funext i; exact map_add _ (x i) (y i)

theorem totMap_sub (f : BicomplexHom B B') (n : Nat) (x y : TotObj B n) :
    totMap f n (x - y) = totMap f n x - totMap f n y := by
  funext i; exact map_sub _ (x i) (y i)

theorem totMap_filt (f : BicomplexHom B B') (n : Nat) (k : Int) (x : TotObj B n)
    (hx : InFilt B n k x) : InFilt B' n k (totMap f n x) := by
  intro i hi; simp only [totMap]; rw [hx i hi, map_zero]

def specZMap (f : BicomplexHom B B') (r p q : Nat) (x : SpecZ B r p q) : SpecZ B' r p q :=
  ⟨totMap f (p + q) x.1, totMap_filt f _ _ _ x.2.1, by
    rcases x.2.2 with h | h
    · exact Or.inl h
    · right; rw [← totMap_totDiffAll]; exact totMap_filt f _ _ _ h⟩

def specMap (f : BicomplexHom B B') (r p q : Nat) : SpecE B r p q → SpecE B' r p q :=
  Quot.map (specZMap f r p q) (by
    rintro x y ⟨z, w, hz, hw, h⟩
    refine ⟨totMap f _ z, totMap f _ w, totMap_filt f _ _ _ hz, totMap_filt f _ _ _ hw, ?_⟩
    simp only [specZMap]
    rw [← totMap_sub, h, totMap_add, totMap_totDiff])

theorem specMap_induced (f : BicomplexHom B B') (r p q : Nat) :
    IsInducedSpecMap f r p q (specMap f r p q) := fun x => ⟨specZMap f r p q x, rfl, rfl⟩

theorem specMap_bij_of_inv (f : BicomplexHom B B') (g : BicomplexHom B' B)
    (hgf : ∀ p q x, g.toFun p q (f.toFun p q x) = x)
    (hfg : ∀ p q x, f.toFun p q (g.toFun p q x) = x) (r p q : Nat) :
    Function.Bijective (specMap f r p q) := by
  refine Function.bijective_iff_has_inverse.2 ⟨specMap g r p q, ?_, ?_⟩
  · rintro ⟨x⟩
    exact congrArg (Quot.mk _) (Subtype.ext (funext fun i => hgf _ _ _))
  · rintro ⟨x⟩
    exact congrArg (Quot.mk _) (Subtype.ext (funext fun i => hfg _ _ _))

end Infra

def ssBHom {X Y : SemisimplicialCh} (f : SemisimplicialChHom X Y) : BicomplexHom (normBicomplex X) (normBicomplex Y) := normMap f

theorem part4 (X X' : SimplicialCh)
    (iso : SemisimplicialChIso X.toSemisimplicialCh X'.toSemisimplicialCh) (r p q : Nat) :
    (∃ Phi : SpecE (normBicomplex X.toSemisimplicialCh) r p q →
               SpecE (normBicomplex X'.toSemisimplicialCh) r p q,
        IsInducedSpecMap (normMap iso.hom) r p q Phi ∧ Function.Bijective Phi) ∧
      (∃ Psi : SpecE (unnormBicomplex X.toSemisimplicialCh) r p q →
               SpecE (unnormBicomplex X'.toSemisimplicialCh) r p q,
        IsInducedSpecMap (unnormMap iso.hom) r p q Psi ∧ Function.Bijective Psi) := by
  refine ⟨⟨_, specMap_induced _ r p q, specMap_bij_of_inv _ (normMap iso.inv) ?_ ?_ r p q⟩,
    ⟨_, specMap_induced _ r p q, specMap_bij_of_inv _ (unnormMap iso.inv) ?_ ?_ r p q⟩⟩
  · intro p q x
    cases p with
    | zero => exact iso.left_inv 0 q x
    | succ p => exact Subtype.ext (iso.left_inv (p + 1) q x.1)
  · intro p q x
    cases p with
    | zero => exact iso.right_inv 0 q x
    | succ p => exact Subtype.ext (iso.right_inv (p + 1) q x.1)
  · exact iso.left_inv
  · exact iso.right_inv


theorem altSign_succ (k : Nat) : altSign (k + 1) = - altSign k := by
  unfold altSign
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have h' : (k + 1) % 2 = 1 := by omega
    simp [h, h']
  · have h' : (k + 1) % 2 = 0 := by omega
    simp [h, h']

theorem unnorm_dh_sq (X : SemisimplicialCh) (p q : Nat) (x : X.obj (p + 2) q) :
    unnormDh X p q (unnormDh X (p + 1) q x) = 0 := by
  change ∑ i : Fin (p + 2), altSign i.1 • X.d p q i (∑ j : Fin (p + 3), altSign j.1 • X.d (p + 1) q j x) = 0
  simp only [map_sum, map_zsmul, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_product' (f := fun i j => (altSign i.1 * altSign j.1) • X.d p q i (X.d (p + 1) q j x))]
  refine Finset.sum_involution
    (fun a _ => if h : a.1.1 < a.2.1 then ((⟨a.2.1 - 1, by have := a.2.2; omega⟩ : Fin (p + 2)), (⟨a.1.1, by have := a.2.2; omega⟩ : Fin (p + 3)))
      else ((⟨a.2.1, by have := a.1.2; omega⟩ : Fin (p + 2)), (⟨a.1.1 + 1, by have := a.1.2; omega⟩ : Fin (p + 3)))) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ _
    dsimp only
    split_ifs with h
    · dsimp only
      have h0 : i.1 < j.1 := h
      rw [X.d_d p q i j h x]
      obtain ⟨j', hj'⟩ : ∃ j', j.1 = j' + 1 := ⟨j.1 - 1, by omega⟩
      have : altSign (j.1 - 1) = - altSign j.1 := by rw [hj', altSign_succ]; simp
      rw [this, ← add_smul]; ring_nf; simp
    · dsimp only
      rw [X.d_d p q ⟨j.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (by dsimp only; omega) x]
      have e1 : (⟨(⟨i.1 + 1, by omega⟩ : Fin (p + 3)).1 - 1, by simp⟩ : Fin (p + 2)) = i := Fin.ext (by simp)
      have e2 : (⟨(⟨j.1, by omega⟩ : Fin (p + 2)).1, by simp⟩ : Fin (p + 3)) = j := Fin.ext (by simp)
      rw [e1, e2, altSign_succ, ← add_smul]; ring_nf; simp
  · rintro ⟨i, j⟩ _ _
    dsimp only
    split_ifs with h
    · intro e; simp [Prod.ext_iff, Fin.ext_iff] at e; omega
    · intro e; simp [Prod.ext_iff, Fin.ext_iff] at e; omega
  · intros; exact Finset.mem_univ _
  · rintro ⟨i, j⟩ _
    dsimp only
    split_ifs with h h2 h2
    all_goals (simp only [Prod.ext_iff, Fin.ext_iff] at *)
    all_goals (dsimp only at *)
    all_goals (first | omega | (simp only [Fin.val_mk] at *; omega) | (simp only [true_and, and_true]; omega))

theorem unnorm_isBicomplex (X : SemisimplicialCh) : IsBicomplex (unnormBicomplex X) := by
  refine ⟨X.dv_sq, unnorm_dh_sq X, ?_⟩
  intro p q x
  change X.dv p q (∑ i : Fin (p + 2), altSign i.1 • X.d p (q + 1) i x) =
    ∑ i : Fin (p + 2), altSign i.1 • X.d p q i (X.dv (p + 1) q x)
  simp only [map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg _ (X.d_dv p q i x).symm

theorem norm_isBicomplex (X : SemisimplicialCh) : IsBicomplex (normBicomplex X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q x
    cases p with
    | zero => exact X.dv_sq 0 q x
    | succ p => exact Subtype.ext (X.dv_sq (p + 1) q x.1)
  · intro p q x
    cases p with
    | zero =>
      change altSign 1 • X.d 0 q ⟨1, by omega⟩ (altSign 2 • X.d 1 q ⟨2, by omega⟩ x.1) = 0
      rw [map_zsmul, X.d_d 0 q ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) x.1]
      have := x.2 (⟨1, by omega⟩ : Fin 2)
      simp only at this ⊢
      rw [this, map_zero, smul_zero, smul_zero]
    | succ p =>
      apply Subtype.ext
      change altSign (p + 2) • X.d (p + 1) q ⟨p + 2, by omega⟩ (altSign (p + 3) • X.d (p + 2) q ⟨p + 3, by omega⟩ x.1) = 0
      rw [map_zsmul, X.d_d (p + 1) q ⟨p + 2, by omega⟩ ⟨p + 3, by omega⟩ (by simp) x.1]
      have := x.2 (⟨p + 2, by omega⟩ : Fin (p + 3))
      simp only at this ⊢
      rw [this, map_zero, smul_zero, smul_zero]
  · intro p q x
    cases p with
    | zero =>
      change X.dv 0 q (altSign 1 • X.d 0 (q + 1) ⟨1, by omega⟩ x.1) = altSign 1 • X.d 0 q ⟨1, by omega⟩ (X.dv 1 q x.1)
      rw [map_zsmul, X.d_dv]
    | succ p =>
      apply Subtype.ext
      change X.dv (p + 1) q (altSign (p + 2) • X.d (p + 1) (q + 1) ⟨p + 2, by omega⟩ x.1) =
        altSign (p + 2) • X.d (p + 1) q ⟨p + 2, by omega⟩ (X.dv (p + 2) q x.1)
      rw [map_zsmul, X.d_dv]


def insZ (i : Nat) (t : Nat → Int) : Nat → Int := fun n => if n < i then t n else if n = i then 0 else t (n - 1)
def mrgZ (j : Nat) (t : Nat → Int) : Nat → Int := fun n => if n < j then t n else if n = j then t n + t (n + 1) else t (n + 1)

def preZ (φ : (Nat → Int) → (Nat → Int)) : ((Nat → Int) → Int) →+ ((Nat → Int) → Int) where
  toFun a t := a (φ t)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ins_ins (i j : Nat) (h : i < j) (t : Nat → Int) : insZ j (insZ i t) = insZ i (insZ (j - 1) t) := by
  funext n; simp only [insZ]; split_ifs <;> (try simp only [Nat.add_sub_cancel]) <;> first | rfl | omega | (congr 1 <;> omega)

theorem mrg_mrg (i j : Nat) (h : i ≤ j) (t : Nat → Int) : mrgZ j (mrgZ i t) = mrgZ i (mrgZ (j + 1) t) := by
  funext n; simp only [mrgZ]; split_ifs <;> (try simp only [Nat.add_sub_cancel]) <;> first | rfl | omega | (congr 1 <;> omega) | (simp; done) | (congr 1 <;> (try congr 1) <;> omega) | ring_nf

theorem mrg_ins_lt (i j : Nat) (h : i < j) (t : Nat → Int) : mrgZ j (insZ i t) = insZ i (mrgZ (j - 1) t) := by
  funext n; simp only [mrgZ, insZ]; split_ifs <;> (try simp only [Nat.add_sub_cancel]) <;> first | rfl | omega | (congr 1 <;> omega) | (simp; done) | (rw [show n - 1 + 1 = n by omega]) | (simp only [Nat.add_sub_cancel])

theorem mrg_ins_eq (j : Nat) (t : Nat → Int) : mrgZ j (insZ j t) = t := by
  funext n; simp only [mrgZ, insZ]; split_ifs <;> (try simp only [Nat.add_sub_cancel]) <;> first | rfl | omega | (congr 1 <;> omega) | (simp; done) | (rw [show n - 1 + 1 = n by omega]) | (simp only [Nat.add_sub_cancel])

theorem mrg_ins_succ (j : Nat) (t : Nat → Int) : mrgZ j (insZ (j + 1) t) = t := by
  funext n; simp only [mrgZ, insZ]; split_ifs <;> (try simp only [Nat.add_sub_cancel]) <;> first | rfl | omega | (congr 1 <;> omega) | (simp; done) | (rw [show n - 1 + 1 = n by omega]) | (simp only [Nat.add_sub_cancel])

theorem mrg_ins_gt (i j : Nat) (h : j + 1 < i) (t : Nat → Int) : mrgZ j (insZ i t) = insZ (i - 1) (mrgZ j t) := by
  funext n; simp only [mrgZ, insZ]; split_ifs <;> (try simp only [Nat.add_sub_cancel]) <;> first | rfl | omega | (congr 1 <;> omega) | (simp; done) | (rw [show n - 1 + 1 = n by omega]) | (simp only [Nat.add_sub_cancel])

def testZ : SimplicialCh where
  obj _ _ := (Nat → Int) → Int
  inst _ _ := inferInstance
  dv _ _ := 0
  dv_sq _ _ _ := rfl
  d _ _ i := preZ (insZ i.1)
  d_dv _ _ _ _ := rfl
  d_d p q i j hij x := by
    funext t; exact congrArg x (ins_ins i.1 j.1 hij t)
  s _ _ j := preZ (mrgZ j.1)
  s_dv _ _ _ _ := rfl
  s_s p q i j hij x := by
    funext t; exact congrArg x (mrg_mrg i.1 j.1 hij t)
  d_s_lt p q i j hij x := by
    funext t; exact congrArg x (mrg_ins_lt i.1 j.1 hij t)
  d_s_eq p q j x := by
    funext t; exact congrArg x (mrg_ins_eq j.1 t)
  d_s_succ p q j x := by
    funext t; exact congrArg x (mrg_ins_succ j.1 t)
  d_s_gt p q i j hij x := by
    funext t; exact congrArg x (mrg_ins_gt i.1 j.1 hij t)


def constX : SimplicialCh where
  obj _ _ := Int
  inst _ _ := inferInstance
  dv _ _ := 0
  dv_sq _ _ _ := rfl
  d _ _ _ := AddMonoidHom.id Int
  d_dv _ _ _ _ := rfl
  d_d _ _ _ _ _ _ := rfl
  s _ _ _ := AddMonoidHom.id Int
  s_dv _ _ _ _ := rfl
  s_s _ _ _ _ _ _ := rfl
  d_s_lt _ _ _ _ _ _ := rfl
  d_s_eq _ _ _ _ := rfl
  d_s_succ _ _ _ _ := rfl
  d_s_gt _ _ _ _ _ _ := rfl

def sqA (p : Nat) : (Nat → Int) → Int := fun t => ∑ n ∈ Finset.range (p + 1), t n ^ 2

theorem sum_ins (t : Nat → Int) : ∀ (m i : Nat), i ≤ m →
    ∑ n ∈ Finset.range (m + 1), insZ i t n ^ 2 = ∑ n ∈ Finset.range m, t n ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst this; simp [insZ]
  | succ m ih =>
    intro i hi
    rcases Nat.lt_or_ge m i with h | h
    · have : i = m + 1 := by omega
      subst this
      rw [Finset.sum_range_succ]
      have e : insZ (m + 1) t (m + 1) = 0 := by simp [insZ]
      rw [e]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_range] at hn
      simp [insZ, hn]
    · rw [Finset.sum_range_succ, ih i h, Finset.sum_range_succ]
      congr 1
      simp only [insZ]
      rw [if_neg (by omega), if_neg (by omega)]
      rfl

theorem sqA_ins (p : Nat) (i : Nat) (hi : i ≤ p + 1) : (fun t => sqA (p + 1) (insZ i t)) = sqA p := by
  funext t; exact sum_ins t (p + 1) i hi

def gmap : SemisimplicialChHom constX.toSemisimplicialCh testZ.toSemisimplicialCh where
  toFun p _ := zmultiplesHom _ (sqA p)
  comm_dv p q x := by
    change zmultiplesHom ((Nat → Int) → Int) (sqA p) ((0 : Int →+ Int) (show Int from x)) = (0 : ((Nat → Int) → Int) →+ ((Nat → Int) → Int)) (zmultiplesHom ((Nat → Int) → Int) (sqA p) (show Int from x))
    rw [AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, map_zero]
  comm_d p q i x := by
    change (show Int from x) • sqA p = preZ (insZ i.1) ((show Int from x) • sqA (p + 1))
    rw [map_zsmul]
    congr 1
    exact (sqA_ins p i.1 (by omega)).symm


theorem castZ (B : BicomplexData) {a b c : Nat} (h : b = c) :
    cast (congrArg (B.obj a) h) (0 : B.obj a b) = 0 := by subst h; rfl

theorem totDiff_zero (B : BicomplexData) (n : Nat) : totDiff B n 0 = 0 := by
  funext i
  unfold totDiff
  have e1 : ∀ j, (0 : TotObj B (n + 1)) j = 0 := fun _ => rfl
  simp only [e1]
  rw [castZ, castZ, map_zero, map_zero, smul_zero, add_zero]
  · rfl
  all_goals (dsimp only; omega)

def valN1 (X : SemisimplicialCh) : NormObj X 1 0 → X.obj 1 0 := Subtype.val

theorem tgt_sub (r : Nat) (a b : SpecE (normBicomplex constX.toSemisimplicialCh) r 1 0) : a = b := by
  induction a using Quot.ind with
  | mk x =>
  induction b using Quot.ind with
  | mk y =>
  apply Quot.sound
  refine ⟨x.1 - y.1, 0, ?_, ?_, ?_⟩
  · intro i hi
    rcases i with ⟨i, hi'⟩
    obtain rfl : i = 1 := by simp at hi; omega
    apply Subtype.ext
    have h := ((x.1 - y.1) ⟨1, by omega⟩ : NormObj constX.toSemisimplicialCh 1 0).2 ⟨0, by omega⟩
    exact h
  · intro i _; rfl
  · rw [totDiff_zero]; exact (add_zero _).symm


def mkTot1 (Y : SemisimplicialCh) (a : NormObj Y 0 1) (b : NormObj Y 1 0) : TotObj (normBicomplex Y) 1 :=
  fun i => match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨k + 2, h⟩ => absurd h (by omega)

theorem vanish_aux (Y : SimplicialCh) (f : SimplicialChHom Y testZ) (C : NormObj Y.toSemisimplicialCh 1 1)
    (a : testZ.obj 1 0) :
    f.toFun 1 0 (valN1 Y.toSemisimplicialCh 0 + valN1 Y.toSemisimplicialCh
      ((0 : NormObj Y.toSemisimplicialCh 1 0) + altSign 1 • normDv Y.toSemisimplicialCh 1 0 C)) + a = a := by
  show f.toFun 1 0 ((0 : Y.obj 1 0) + ((0 : Y.obj 1 0) + altSign 1 • Y.dv 1 0 C.1)) + a = a
  rw [zero_add, zero_add, map_zsmul, f.comm_dv]
  show altSign 1 • (0 : testZ.obj 1 0) + a = a
  rw [smul_zero, zero_add]

theorem part3_r (Y : SimplicialCh)
    (eta : SemisimplicialChHom constX.toSemisimplicialCh Y.toSemisimplicialCh)
    (hK : IsLeftKanExtension constX.toSemisimplicialCh Y eta) (r : Nat) (hr : r ≤ 1)
    (Phi : SpecE (normBicomplex Y.toSemisimplicialCh) r 1 0 →
      SpecE (normBicomplex constX.toSemisimplicialCh) r 1 0) : ¬ Function.Bijective Phi := by
  intro hb
  obtain ⟨f, hf, -⟩ := hK testZ gmap
  let B := normBicomplex Y.toSemisimplicialCh
  let chi : SpecZ B r 1 0 → testZ.obj 1 0 := fun x => f.toFun 1 0 (valN1 _ (x.1 ⟨1, by omega⟩))
  have hchi : ∀ x x' : SpecZ B r 1 0, SpecRel B r 1 0 x x' → chi x = chi x' := by
    rintro x x' ⟨z, w, hz, hw, h⟩
    have h1 := congrArg (fun u : TotObj B (1 + 0) => f.toFun 1 0 (valN1 _ (u ⟨1, by omega⟩))) h
    have hz1 : z ⟨1, by omega⟩ = 0 := hz ⟨1, by omega⟩ (by simp)
    have hw2 : w ⟨2, by omega⟩ = 0 := hw ⟨2, by omega⟩ (by simp; omega)
    change f.toFun 1 0 (valN1 _ (x.1 ⟨1, by omega⟩) - valN1 _ (x'.1 ⟨1, by omega⟩)) =
      f.toFun 1 0 (valN1 _ (z ⟨1, by omega⟩) + valN1 _ (totDiff B (1 + 0) w ⟨1, by omega⟩)) at h1
    rw [map_sub, sub_eq_iff_eq_add] at h1
    show f.toFun 1 0 (valN1 _ (x.1 ⟨1, by omega⟩)) = f.toFun 1 0 (valN1 _ (x'.1 ⟨1, by omega⟩))
    rw [h1, hz1]
    have e : totDiff B (1 + 0) w ⟨1, by omega⟩ = B.dh 1 0 (cast (by rfl) (w ⟨2, by omega⟩)) +
        altSign 1 • B.dv 1 0 (cast (by rfl) (w ⟨1, by omega⟩)) := rfl
    rw [e, hw2]
    rw [castZ, map_zero]
    · exact vanish_aux Y f _ _
    · rfl
  let e : Y.obj 1 0 := eta.toFun 1 0 (show constX.obj 1 0 from (1 : Int))
  let yv : Y.obj 1 0 := e - Y.s 0 0 0 (Y.d 0 0 0 e)
  have hy : ∀ i : Fin 1, Y.d 0 0 ⟨i.1, by omega⟩ yv = 0 := by
    intro i
    have : i = 0 := Subsingleton.elim _ _
    subst this
    show Y.d 0 0 0 (e - Y.s 0 0 0 (Y.d 0 0 0 e)) = 0
    rw [map_sub, sub_eq_zero]
    exact (Y.d_s_eq 0 0 0 (Y.d 0 0 0 e)).symm
  let v : SpecZ B r 1 0 := ⟨mkTot1 Y.toSemisimplicialCh 0 ⟨yv, hy⟩, by
    refine ⟨fun i hi => ?_, Or.inr fun i hi => ?_⟩
    · have := i.2; simp at hi; omega
    · have := i.2; simp at hi; omega⟩
  let v0 : SpecZ B r 1 0 := ⟨0, fun _ _ => rfl, by
    refine Or.inr fun i hi => ?_
    have := i.2; simp at hi; omega⟩
  have hne : chi v ≠ chi v0 := by
    show f.toFun 1 0 yv ≠ f.toFun 1 0 0
    rw [map_zero]
    show f.toFun 1 0 (e - Y.s 0 0 0 (Y.d 0 0 0 e)) ≠ 0
    rw [map_sub, f.comm_s, f.comm_d, hf]
    intro h0
    have := congrFun h0 (fun _ => 1)
    revert this
    show sqA 1 (fun _ => 1) - (1 : Int) • sqA 1 (insZ 0 (mrgZ 0 (fun _ => 1))) ≠ 0
    simp [sqA, insZ, mrgZ, Finset.sum_range_succ]
  apply hne
  have h2 : Quot.mk (SpecRel B r 1 0) v = Quot.mk (SpecRel B r 1 0) v0 :=
    hb.1 (tgt_sub r _ _)
  exact congrArg (Quot.lift chi hchi) h2


theorem part3 : ∃ X : SimplicialCh,
      ∀ (Y : SimplicialCh) (eta : SemisimplicialChHom X.toSemisimplicialCh Y.toSemisimplicialCh)
        (eps : SimplicialChHom Y X),
        IsLeftKanExtension X.toSemisimplicialCh Y eta →
        (∀ p q x, eps.toFun p q (eta.toFun p q x) = x) →
        (∀ Phi : SpecE (normBicomplex Y.toSemisimplicialCh) 0 1 0 →
                 SpecE (normBicomplex X.toSemisimplicialCh) 0 1 0,
          IsInducedSpecMap (normMap eps.toSemisimplicialChHom) 0 1 0 Phi →
          ¬ Function.Bijective Phi) ∧
        (∀ Phi : SpecE (normBicomplex Y.toSemisimplicialCh) 1 1 0 →
                 SpecE (normBicomplex X.toSemisimplicialCh) 1 1 0,
          IsInducedSpecMap (normMap eps.toSemisimplicialChHom) 1 1 0 Phi →
          ¬ Function.Bijective Phi) :=
  ⟨constX, fun Y eta _ hK _ => ⟨fun Phi _ => part3_r Y eta hK 0 (by omega) Phi,
    fun Phi _ => part3_r Y eta hK 1 le_rfl Phi⟩⟩

section KL
variable {B : BicomplexData}

def getT (u : TotObj B n) (i k : Nat) (h : i + k = n) : B.obj i k :=
  cast (congrArg (B.obj i) (by omega : n - i = k)) (u ⟨i, by omega⟩)

theorem cast_fam {F G : Nat → Type} (φ : ∀ a, F a → G a) {a b : Nat} (h : a = b) (y : F a) :
    cast (congrArg G h) (φ a y) = φ b (cast (congrArg F h) y) := by subst h; rfl

theorem castB_add {i a b : Nat} (h : a = b) (x y : B.obj i a) :
    cast (congrArg (B.obj i) h) (x + y) = cast (congrArg (B.obj i) h) x + cast (congrArg (B.obj i) h) y := by
  subst h; rfl

theorem castB_sub {i a b : Nat} (h : a = b) (x y : B.obj i a) :
    cast (congrArg (B.obj i) h) (x - y) = cast (congrArg (B.obj i) h) x - cast (congrArg (B.obj i) h) y := by
  subst h; rfl

theorem castB_smul {i a b : Nat} (h : a = b) (z : Int) (x : B.obj i a) :
    cast (congrArg (B.obj i) h) (z • x) = z • cast (congrArg (B.obj i) h) x := by
  subst h; rfl

theorem getT_totDiff (n : Nat) (w : TotObj B (n + 1)) (i k : Nat) (h : i + k = n) :
    getT (totDiff B n w) i k h = B.dh i k (getT w (i + 1) k (by omega)) +
      altSign i • B.dv i k (getT w i (k + 1) (by omega)) := by
  unfold getT totDiff
  rw [castB_add, castB_smul]
  rw [cast_fam (F := fun a => B.obj (i + 1) a) (G := B.obj i) (fun a => B.dh i a)]
  rw [cast_fam (F := fun a => B.obj i (a + 1)) (G := B.obj i) (fun a => B.dv i a)]
  rw [cast_cast, cast_cast]
  all_goals (dsimp only; omega)

structure Htpy (B : BicomplexData) (φ : ∀ p q, B.obj p q → B.obj p q) where
  H : ∀ p q, B.obj p q →+ B.obj (p + 1) q
  H_dv : ∀ p q x, B.dv (p + 1) q (H p (q + 1) x) = H p q (B.dv p q x)
  eq0 : ∀ q x, φ 0 q x = B.dh 0 q (H 0 q x)
  eqS : ∀ p q x, φ (p + 1) q x = B.dh (p + 1) q (H (p + 1) q x) + H p q (B.dh p q x)

def wOf {φ : ∀ p q, B.obj p q → B.obj p q} (hd : Htpy B φ) (p n : Nat) (u : TotObj B n) :
    TotObj B (n + 1) := fun i =>
  match i with
  | ⟨0, _⟩ => 0
  | ⟨j + 1, hj⟩ => if p ≤ j + 1 then cast (congrArg (B.obj (j + 1)) (by omega : n - j = n + 1 - (j + 1)))
      (hd.H j (n - j) (u ⟨j, by omega⟩)) else 0

def phiT (φ : ∀ p q, B.obj p q → B.obj p q) (u : TotObj B n) : TotObj B n := fun i => φ i (n - i) (u i)

theorem getT_wOf_zero {φ : ∀ p q, B.obj p q → B.obj p q} (hd : Htpy B φ) (p n : Nat) (u : TotObj B n)
    (k : Nat) (h : 0 + k = n + 1) : getT (wOf hd p n u) 0 k h = 0 := by
  unfold getT
  show cast _ (0 : B.obj 0 (n + 1 - 0)) = 0
  exact castZ B (by (try dsimp only); omega)

theorem getT_wOf_succ {φ : ∀ p q, B.obj p q → B.obj p q} (hd : Htpy B φ) (p n : Nat) (u : TotObj B n)
    (j k : Nat) (h : j + 1 + k = n + 1) :
    getT (wOf hd p n u) (j + 1) k h = if p ≤ j + 1 then hd.H j k (getT u j k (by omega)) else 0 := by
  unfold getT
  show cast _ (if p ≤ j + 1 then cast (congrArg (B.obj (j + 1)) (by omega : n - j = n + 1 - (j + 1)))
      (hd.H j (n - j) (u ⟨j, by omega⟩)) else 0) = _
  split_ifs with hp
  · rw [cast_cast, cast_fam (F := B.obj j) (G := B.obj (j + 1)) (fun a => hd.H j a)]
    all_goals first | rfl | omega
  · exact castZ B (by (try dsimp only); omega)

theorem getT_phiT (φ : ∀ p q, B.obj p q → B.obj p q) (u : TotObj B n) (i k : Nat) (h : i + k = n) :
    getT (phiT φ u) i k h = φ i k (getT u i k h) := by
  unfold getT phiT
  rw [cast_fam (F := B.obj i) (G := B.obj i) (fun a => φ i a)]
  dsimp only; omega

theorem getT_sub (u v : TotObj B n) (i k : Nat) (h : i + k = n) :
    getT (u - v) i k h = getT u i k h - getT v i k h := by
  unfold getT; exact castB_sub (by (try dsimp only); omega) _ _

theorem filt_getT {n : Nat} {k0 : Int} {u : TotObj B n} (hu : InFilt B n k0 u) (i k : Nat) (h : i + k = n)
    (hi : k0 < i) : getT u i k h = 0 := by
  unfold getT; rw [hu ⟨i, by omega⟩ hi]; exact castZ B (by (try dsimp only); omega)

theorem filt_of_getT {n : Nat} {k0 : Int} {u : TotObj B n}
    (hu : ∀ i k (h : i + k = n), k0 < i → getT u i k h = 0) : InFilt B n k0 u := by
  intro i hi
  exact hu i.1 (n - i.1) (by omega) hi

theorem du_getT (n : Nat) (u : TotObj B n) (k0 : Int) (hdu : InFilt B (n - 1) k0 (totDiffAll B n u))
    (i k : Nat) (h : i + k + 1 = n) (hi : k0 < i) :
    B.dh i k (getT u (i + 1) k (by omega)) + altSign i • B.dv i k (getT u i (k + 1) (by omega)) = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [← getT_totDiff m u i k (by omega)]
    exact filt_getT hdu i k _ hi

theorem altSign_sq (k : Nat) : altSign k * altSign k = 1 := by
  unfold altSign; split_ifs <;> rfl

theorem KL {φ : ∀ p q, B.obj p q → B.obj p q} (hd : Htpy B φ) (p q : Nat) (u : TotObj B (p + q))
    (hu : InFilt B (p + q) p u)
    (hdu : p + q = 0 ∨ InFilt B (p + q - 1) ((p : Int) - 2) (totDiffAll B (p + q) u)) :
    InFilt B (p + q + 1) ((p : Int) + 1) (wOf hd p (p + q) u) ∧
      InFilt B (p + q) ((p : Int) - 1) (phiT φ u - totDiff B (p + q) (wOf hd p (p + q) u)) := by
  constructor
  · apply filt_of_getT
    intro i k h hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [getT_wOf_succ]
    split_ifs
    · rw [filt_getT hu j k _ (by push_cast at hi ⊢; omega), map_zero]
    · rfl
  · apply filt_of_getT
    intro i k h hi
    rw [getT_sub, getT_phiT, getT_totDiff, getT_wOf_succ, if_pos (by omega)]
    rcases i with _ | j
    · rw [getT_wOf_zero, map_zero, smul_zero, add_zero, hd.eq0, sub_self]
    · rw [getT_wOf_succ, if_pos (by omega), hd.H_dv, hd.eqS]
      have key : B.dh j k (getT u (j + 1) k (by omega)) =
          altSign (j + 1) • B.dv j k (getT u j (k + 1) (by omega)) := by
        have hdu' : InFilt B (p + q - 1) ((p : Int) - 2) (totDiffAll B (p + q) u) := by
          rcases hdu with h0 | h0
          · omega
          · exact h0
        rcases Nat.lt_or_ge j p with hjp | hjp
        · have hj : j + 1 = p := by push_cast at hi; omega
          have := du_getT (p + q) u _ hdu' j k (by omega) (by omega)
          rw [altSign_succ, neg_smul, ← sub_eq_zero, sub_neg_eq_add]
          exact this
        · rw [filt_getT hu (j + 1) k _ (by push_cast; omega), map_zero]
          rcases Nat.lt_or_ge p j with hpj | hpj
          · rw [filt_getT hu j (k + 1) _ (by push_cast; omega), map_zero, smul_zero]
          · have hj : j = p := by omega
            subst hj
            have := du_getT (j + q) u _ hdu' j k (by omega) (by omega)
            rw [filt_getT hu (j + 1) k _ (by push_cast; omega), map_zero, zero_add] at this
            have h2 := congrArg (fun z => altSign j • z) this
            simp only [smul_smul, altSign_sq, one_smul, smul_zero] at h2
            rw [h2, smul_zero]
      rw [key, map_zsmul]
      abel

end KL


theorem filt_mono {B : BicomplexData} {n : Nat} {k1 k2 : Int} (h : k1 ≤ k2) {x : TotObj B n}
    (hx : InFilt B n k1 x) : InFilt B n k2 x := fun i hi => hx i (lt_of_le_of_lt h hi)

theorem rel_of_htpy {B : BicomplexData} {φ : ∀ p q, B.obj p q → B.obj p q} (hd : Htpy B φ)
    (r p q : Nat) (hr : 2 ≤ r) (x x' : SpecZ B r p q) (h : x'.1 - x.1 = phiT φ x.1) :
    SpecRel B r p q x' x := by
  have hdu : p + q = 0 ∨ InFilt B (p + q - 1) ((p : Int) - 2) (totDiffAll B (p + q) x.1) := by
    rcases x.2.2 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (filt_mono (by push_cast; omega) h0)
  obtain ⟨hw, hz⟩ := KL hd p q x.1 x.2.1 hdu
  refine ⟨_, _, hz, filt_mono (by push_cast; omega) hw, ?_⟩
  rw [h, sub_add_cancel]

theorem specMap_bij_htpy {B B' : BicomplexData} (f : BicomplexHom B B') (g : BicomplexHom B' B)
    (hgf : Htpy B (fun p q x => g.toFun p q (f.toFun p q x) - x))
    (hfg : Htpy B' (fun p q x => f.toFun p q (g.toFun p q x) - x))
    (r p q : Nat) (hr : 2 ≤ r) : Function.Bijective (specMap f r p q) := by
  refine Function.bijective_iff_has_inverse.2 ⟨specMap g r p q, ?_, ?_⟩
  · rintro ⟨x⟩
    exact Quot.sound (rel_of_htpy hgf r p q hr x _ rfl)
  · rintro ⟨x⟩
    exact Quot.sound (rel_of_htpy hfg r p q hr x _ rfl)

def zeroHtpy (B : BicomplexData) : Htpy B (fun _ _ _ => 0) where
  H _ _ := 0
  H_dv _ _ _ := by simp
  eq0 _ _ := by simp
  eqS _ _ _ := by simp

/-- one-step homotopy: for `x` killed by `d_i`, `i < j`. -/
theorem step_htpy (X : SimplicialCh) (m q : Nat) (j : Nat) (hj : j ≤ m) (x : X.obj (m + 1) q)
    (hx : ∀ i : Fin (m + 2), i.1 < j → X.d m q i x = 0) :
    unnormDh X.toSemisimplicialCh (m + 1) q (X.s (m + 1) q ⟨j, by omega⟩ x) +
      X.s m q ⟨j, by omega⟩ (unnormDh X.toSemisimplicialCh m q x) =
      altSign j • X.s m q ⟨j, by omega⟩ (X.d m q ⟨j, by omega⟩ x) := by
  change ∑ i : Fin (m + 3), altSign i.1 • X.d (m + 1) q i (X.s (m + 1) q ⟨j, by omega⟩ x) +
    X.s m q ⟨j, by omega⟩ (∑ k : Fin (m + 2), altSign k.1 • X.d m q k x) = _
  rw [Fin.sum_univ_succ, map_sum, add_assoc, ← Finset.sum_add_distrib]
  have hterm : ∀ k : Fin (m + 2),
      altSign (k.succ).1 • X.d (m + 1) q k.succ (X.s (m + 1) q ⟨j, by omega⟩ x) +
        X.s m q ⟨j, by omega⟩ (altSign k.1 • X.d m q k x) =
      (if k.1 = j then altSign (j + 1) • x + altSign j • X.s m q ⟨j, by omega⟩ (X.d m q ⟨j, by omega⟩ x) else 0) +
      (if k.1 + 1 = j then altSign j • x else 0) := by
    intro k
    rw [map_zsmul, Fin.val_succ]
    rcases Nat.lt_trichotomy (k.1 + 1) j with h | h | h
    · rw [if_neg (by omega), if_neg (by omega), add_zero]
      rw [X.d_s_lt m q k.succ ⟨j, by omega⟩ (by simp; omega)]
      have e : X.d m q ⟨(k.succ).1, by simp; omega⟩ x = 0 := hx ⟨k.1 + 1, by omega⟩ (by simp; omega)
      rw [e, map_zero, smul_zero, hx k (by omega), map_zero, smul_zero, add_zero]
    · rw [if_neg (by omega), if_pos h, zero_add]
      have e : X.d m q k x = 0 := hx k (by omega)
      simp only [e, map_zero, smul_zero, add_zero]
      have e2 : k.succ = ⟨j, by omega⟩ := Fin.ext (by simp; omega)
      rw [e2, X.d_s_eq (m + 1) q ⟨j, by omega⟩ x, h]
    · rcases Nat.lt_or_ge j k.1 with h2 | h2
      · rw [if_neg (by omega), if_neg (by omega), add_zero]
        rw [X.d_s_gt m q k.succ ⟨j, by omega⟩ (by simp; omega)]
        have e2 : (⟨(k.succ).1 - 1, by simp⟩ : Fin (m + 2)) = k := Fin.ext (by simp)
        rw [e2, altSign_succ, neg_smul, neg_add_cancel]
      · have hk : k.1 = j := by omega
        rw [if_pos hk, if_neg (by omega), add_zero]
        have e2 : k.succ = ⟨j + 1, by omega⟩ := Fin.ext (by simp; omega)
        have e3 : k = ⟨j, by omega⟩ := Fin.ext hk
        rw [e2, X.d_s_succ (m + 1) q ⟨j, by omega⟩ x, e3]
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib]
  rw [Finset.sum_eq_single (⟨j, by omega⟩ : Fin (m + 2)) (fun b _ hb => if_neg (fun h => hb (Fin.ext h)))
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0
    rw [Finset.sum_eq_zero (fun k _ => if_neg (by omega))]
    have e : (0 : Fin (m + 1 + 2)) = ⟨0, by omega⟩ := rfl
    rw [e, X.d_s_eq (m + 1) q ⟨0, by omega⟩ x, altSign_succ]
    simp only [Fin.val_zero, neg_smul, add_zero]
    abel
  · rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin (m + 2))
      (fun b _ hb => if_neg (fun h => hb (Fin.ext (by simp; omega))))
      (fun h => absurd (Finset.mem_univ _) h), if_pos (by simp; omega)]
    rw [X.d_s_lt m q 0 ⟨j, by omega⟩ (by simp; omega)]
    have e : X.d m q ⟨(0 : Fin (m + 3)).1, by simp⟩ x = 0 := hx ⟨0, by omega⟩ (by simp; omega)
    rw [e, map_zero, smul_zero, zero_add, altSign_succ, neg_smul]
    abel

end OMA.S_mo_419193

namespace OMA.S_mo_419193

section NormProj
variable (X : SimplicialCh)

/-- `P_j = 1 - s_j d_j` in degree `p` (identity unless `j < p`). -/
def Pm (j : Nat) : (p q : Nat) → X.obj p q →+ X.obj p q
  | 0, _ => AddMonoidHom.id _
  | m + 1, q => if h : j ≤ m then
      AddMonoidHom.id _ - (X.s m q ⟨j, by omega⟩).comp (X.d m q ⟨j, by omega⟩)
      else AddMonoidHom.id _

/-- homotopy for `P_j`: `(-1)^(j+1) s_j` in degrees `≥ j`. -/
def Hm (j p q : Nat) : X.obj p q →+ X.obj (p + 1) q :=
  if h : j ≤ p then altSign (j + 1) • X.s p q ⟨j, by omega⟩ else 0

def KerB (j m q : Nat) (x : X.obj (m + 1) q) : Prop :=
  ∀ i : Fin (m + 2), i.1 < j → i.1 ≤ m → X.d m q i x = 0

theorem altSign_zero : altSign 0 = 1 := rfl
theorem altSign_one : altSign 1 = -1 := rfl

theorem dh_s_top0 (q : Nat) (x : X.obj 0 q) :
    unnormDh X.toSemisimplicialCh 0 q (X.s 0 q 0 x) = 0 := by
  change ∑ i : Fin 2, altSign i.1 • X.d 0 q i (X.s 0 q 0 x) = 0
  rw [Fin.sum_univ_two]
  have e0 := X.d_s_eq 0 q 0 x
  have e1 := X.d_s_succ 0 q 0 x
  simp only [Fin.val_zero, Fin.val_one, altSign_zero, altSign_one] at e0 e1 ⊢
  have h0 : (0 : Fin 2) = ⟨0, by omega⟩ := rfl
  have h1 : (1 : Fin 2) = ⟨0 + 1, by omega⟩ := rfl
  rw [h0, e0, h1, e1]; simp

theorem dh_s_topS (m q : Nat) (x : X.obj (m + 1) q)
    (hx : ∀ i : Fin (m + 2), i.1 ≤ m → X.d m q i x = 0) :
    unnormDh X.toSemisimplicialCh (m + 1) q (X.s (m + 1) q ⟨m + 1, by omega⟩ x) = 0 := by
  change ∑ i : Fin (m + 3), altSign i.1 • X.d (m + 1) q i (X.s (m + 1) q ⟨m + 1, by omega⟩ x) = 0
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hz : ∀ i : Fin (m + 1), altSign (Fin.castSucc (Fin.castSucc i)).1 •
      X.d (m + 1) q (Fin.castSucc (Fin.castSucc i)) (X.s (m + 1) q ⟨m + 1, by omega⟩ x) = 0 := by
    intro i
    rw [X.d_s_lt m q _ ⟨m + 1, by omega⟩ (by simp; omega)]
    have : X.d m q ⟨(Fin.castSucc (Fin.castSucc i)).1, by simp; omega⟩ x = 0 :=
      hx _ (by simp; omega)
    rw [this, map_zero, smul_zero]
  rw [Finset.sum_eq_zero (fun i _ => hz i), zero_add]
  have e0 := X.d_s_eq (m + 1) q ⟨m + 1, by omega⟩ x
  have e1 := X.d_s_succ (m + 1) q ⟨m + 1, by omega⟩ x
  have h0 : (Fin.castSucc (Fin.last (m + 1)) : Fin (m + 3)) = ⟨m + 1, by omega⟩ := Fin.ext (by simp)
  have h1 : (Fin.last (m + 2) : Fin (m + 3)) = ⟨m + 1 + 1, by omega⟩ := Fin.ext (by simp)
  rw [h0, h1]
  simp only at e0 e1 ⊢
  rw [e0, e1, altSign_succ (m + 1), neg_smul, add_neg_cancel]

theorem P_htpy0 (j q : Nat) (x : X.obj 0 q) :
    Pm X j 0 q x - x = unnormDh X.toSemisimplicialCh 0 q (Hm X j 0 q x) := by
  have e : Pm X j 0 q x = x := rfl
  rw [e, sub_self]
  unfold Hm
  split_ifs with h
  · have hj : j = 0 := by omega
    subst hj
    rw [AddMonoidHom.smul_apply, map_zsmul]
    have : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
    rw [this, dh_s_top0, smul_zero]
  · simp

theorem P_htpyS (j m q : Nat) (x : X.obj (m + 1) q) (hx : KerB X j m q x) :
    Pm X j (m + 1) q x - x = unnormDh X.toSemisimplicialCh (m + 1) q (Hm X j (m + 1) q x) +
      Hm X j m q (unnormDh X.toSemisimplicialCh m q x) := by
  rcases Nat.lt_or_ge m j with hjm | hjm
  · have eP : Pm X j (m + 1) q x = x := by
      simp only [Pm, dif_neg (show ¬ j ≤ m by omega)]; rfl
    have eH : Hm X j m q = 0 := by simp only [Hm, dif_neg (show ¬ j ≤ m by omega)]
    rw [eP, sub_self, eH, AddMonoidHom.zero_apply, add_zero]
    unfold Hm
    split_ifs with h
    · have hj : j = m + 1 := by omega
      subst hj
      rw [AddMonoidHom.smul_apply, map_zsmul, dh_s_topS X m q x (fun i hi => hx i (by omega) hi), smul_zero]
    · simp
  · have eP : Pm X j (m + 1) q x = x - X.s m q ⟨j, by omega⟩ (X.d m q ⟨j, by omega⟩ x) := by
      simp only [Pm, dif_pos hjm]; rfl
    have eH1 : Hm X j (m + 1) q = altSign (j + 1) • X.s (m + 1) q ⟨j, by omega⟩ := by
      simp only [Hm, dif_pos (show j ≤ m + 1 by omega)]
    have eH : Hm X j m q = altSign (j + 1) • X.s m q ⟨j, by omega⟩ := by
      simp only [Hm, dif_pos hjm]
    rw [eP, eH1, eH, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, map_zsmul, ← smul_add,
      step_htpy X m q j hjm x (fun i hi => hx i hi (by omega)), smul_smul, altSign_succ]
    have : -altSign j * altSign j = -1 := by rw [neg_mul, altSign_sq]
    rw [this, neg_one_smul]; abel

theorem P_ker (j m q : Nat) (x : X.obj (m + 1) q) (hx : KerB X j m q x) :
    KerB X (j + 1) m q (Pm X j (m + 1) q x) := by
  intro i hi him
  rcases Nat.lt_or_ge m j with hjm | hjm
  · have eP : Pm X j (m + 1) q x = x := by
      simp only [Pm, dif_neg (show ¬ j ≤ m by omega)]; rfl
    rw [eP]; exact hx i (by omega) him
  · have eP : Pm X j (m + 1) q x = x - X.s m q ⟨j, by omega⟩ (X.d m q ⟨j, by omega⟩ x) := by
      simp only [Pm, dif_pos hjm]; rfl
    rw [eP, map_sub]
    rcases Nat.lt_or_ge i.1 j with hij | hij
    · rw [hx i hij him, zero_sub, neg_eq_zero]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [X.d_s_lt m' q i ⟨j, by omega⟩ hij]
      rw [X.d_d m' q ⟨i.1, by omega⟩ ⟨j, by omega⟩ (by simp; omega) x]
      have : X.d (m' + 1) q ⟨(⟨i.1, by omega⟩ : Fin (m' + 2)).1, by simp⟩ x = 0 :=
        hx _ (by simp only [Fin.val_mk]; omega) (by simp only [Fin.val_mk]; omega)
      rw [this, map_zero, map_zero]
    · have hij' : i = ⟨j, by omega⟩ := Fin.ext (show i.1 = j by omega)
      rw [hij']
      have := X.d_s_eq m q ⟨j, by omega⟩ (X.d m q ⟨j, by omega⟩ x)
      simp only at this
      rw [this, sub_self]

def Qm : (J : Nat) → (p q : Nat) → X.obj p q →+ X.obj p q
  | 0, _, _ => AddMonoidHom.id _
  | J + 1, p, q => (Pm X J p q).comp (Qm J p q)

def Gm : (J : Nat) → (p q : Nat) → X.obj p q →+ X.obj (p + 1) q
  | 0, _, _ => 0
  | J + 1, p, q => Gm J p q + (Hm X J p q).comp (Qm X J p q)

theorem Qm_succ (J p q : Nat) (x : X.obj p q) : Qm X (J + 1) p q x = Pm X J p q (Qm X J p q x) := rfl
theorem Gm_succ (J p q : Nat) (x : X.obj p q) :
    Gm X (J + 1) p q x = Gm X J p q x + Hm X J p q (Qm X J p q x) := rfl

theorem Q_ker (J m q : Nat) (x : X.obj (m + 1) q) : KerB X J m q (Qm X J (m + 1) q x) := by
  induction J with
  | zero => intro i hi; omega
  | succ J ih => rw [Qm_succ]; exact P_ker X J m q _ ih

theorem dhdh (m q : Nat) (x : X.obj (m + 2) q) :
    unnormDh X.toSemisimplicialCh m q (unnormDh X.toSemisimplicialCh (m + 1) q x) = 0 :=
  unnorm_dh_sq X.toSemisimplicialCh m q x

theorem QG (J : Nat) :
    (∀ q (x : X.obj 0 q), Qm X J 0 q x - x = unnormDh X.toSemisimplicialCh 0 q (Gm X J 0 q x)) ∧
    (∀ m q (x : X.obj (m + 1) q), Qm X J (m + 1) q x - x =
      unnormDh X.toSemisimplicialCh (m + 1) q (Gm X J (m + 1) q x) +
        Gm X J m q (unnormDh X.toSemisimplicialCh m q x)) := by
  induction J with
  | zero =>
    refine ⟨fun q x => ?_, fun m q x => ?_⟩
    · show x - x = unnormDh X.toSemisimplicialCh 0 q 0; simp
    · show x - x = unnormDh X.toSemisimplicialCh (m + 1) q 0 + 0; simp
  | succ J ih =>
    have chain : ∀ m q (x : X.obj (m + 1) q), unnormDh X.toSemisimplicialCh m q (Qm X J (m + 1) q x) =
        Qm X J m q (unnormDh X.toSemisimplicialCh m q x) := by
      intro m q x
      have h1 := ih.2 m q x
      rw [sub_eq_iff_eq_add] at h1
      rw [h1, map_add, map_add]
      cases m with
      | zero =>
        have h2 := ih.1 q (unnormDh X.toSemisimplicialCh 0 q x)
        rw [sub_eq_iff_eq_add] at h2
        rw [h2, unnorm_dh_sq, zero_add]
      | succ m =>
        have h2 := ih.2 m q (unnormDh X.toSemisimplicialCh (m + 1) q x)
        rw [sub_eq_iff_eq_add] at h2
        rw [h2, unnorm_dh_sq X.toSemisimplicialCh (m + 1) q (Gm X J (m + 1 + 1) q x),
          unnorm_dh_sq X.toSemisimplicialCh m q x, map_zero, add_zero, zero_add]
    refine ⟨fun q x => ?_, fun m q x => ?_⟩
    · rw [Qm_succ, Gm_succ, map_add]
      have h1 := P_htpy0 X J q (Qm X J 0 q x)
      have h2 := ih.1 q x
      calc Pm X J 0 q (Qm X J 0 q x) - x = (Pm X J 0 q (Qm X J 0 q x) - Qm X J 0 q x) + (Qm X J 0 q x - x) := by abel
        _ = _ := by rw [h1, h2, add_comm]
    · rw [Qm_succ, Gm_succ, Gm_succ, map_add, ← chain]
      have h1 := P_htpyS X J m q (Qm X J (m + 1) q x) (Q_ker X J m q x)
      have h2 := ih.2 m q x
      calc Pm X J (m + 1) q (Qm X J (m + 1) q x) - x =
          (Pm X J (m + 1) q (Qm X J (m + 1) q x) - Qm X J (m + 1) q x) + (Qm X J (m + 1) q x - x) := by abel
        _ = _ := by rw [h1, h2]; abel

theorem Q_chain (J m q : Nat) (x : X.obj (m + 1) q) :
    unnormDh X.toSemisimplicialCh m q (Qm X J (m + 1) q x) =
      Qm X J m q (unnormDh X.toSemisimplicialCh m q x) := by
  have h1 := (QG X J).2 m q x
  rw [sub_eq_iff_eq_add] at h1
  rw [h1, map_add, map_add]
  cases m with
  | zero =>
    have h2 := (QG X J).1 q (unnormDh X.toSemisimplicialCh 0 q x)
    rw [sub_eq_iff_eq_add] at h2
    rw [h2, unnorm_dh_sq, zero_add]
  | succ m =>
    have h2 := (QG X J).2 m q (unnormDh X.toSemisimplicialCh (m + 1) q x)
    rw [sub_eq_iff_eq_add] at h2
    rw [h2, unnorm_dh_sq X.toSemisimplicialCh (m + 1) q (Gm X J (m + 1 + 1) q x),
      unnorm_dh_sq X.toSemisimplicialCh m q x, map_zero, add_zero, zero_add]

theorem Pm_stab (J p q : Nat) (h : p ≤ J) (x : X.obj p q) : Pm X J p q x = x := by
  cases p with
  | zero => rfl
  | succ m => simp only [Pm, dif_neg (show ¬ J ≤ m by omega)]; rfl

theorem Hm_stab (J p q : Nat) (h : p < J) (x : X.obj p q) : Hm X J p q x = 0 := by
  simp only [Hm, dif_neg (show ¬ J ≤ p by omega)]; rfl

theorem Qm_stab (p q K : Nat) (x : X.obj p q) : Qm X (p + K) p q x = Qm X p p q x := by
  induction K with
  | zero => rfl
  | succ K ih => rw [← add_assoc, Qm_succ, Pm_stab X _ _ _ (by omega), ih]

theorem Gm_stab (p q K : Nat) (x : X.obj p q) : Gm X (p + 1 + K) p q x = Gm X (p + 1) p q x := by
  induction K with
  | zero => rfl
  | succ K ih => rw [← add_assoc, Gm_succ, Hm_stab X _ _ _ (by omega), ih, add_zero]

theorem Pm_dv (J p q : Nat) (x : X.obj p (q + 1)) : Pm X J p q (X.dv p q x) = X.dv p q (Pm X J p (q + 1) x) := by
  cases p with
  | zero => rfl
  | succ m =>
    by_cases h : J ≤ m
    · simp only [Pm, dif_pos h, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, AddMonoidHom.comp_apply,
        map_sub, X.d_dv, X.s_dv]
    · simp only [Pm, dif_neg h, AddMonoidHom.id_apply]

theorem Hm_dv (J p q : Nat) (x : X.obj p (q + 1)) :
    X.dv (p + 1) q (Hm X J p (q + 1) x) = Hm X J p q (X.dv p q x) := by
  by_cases h : J ≤ p
  · simp only [Hm, dif_pos h, AddMonoidHom.smul_apply, map_zsmul, X.s_dv]
  · simp only [Hm, dif_neg h, AddMonoidHom.zero_apply, map_zero]

theorem Qm_dv (J p q : Nat) (x : X.obj p (q + 1)) : Qm X J p q (X.dv p q x) = X.dv p q (Qm X J p (q + 1) x) := by
  induction J with
  | zero => rfl
  | succ J ih => rw [Qm_succ, Qm_succ, ih, Pm_dv]

theorem Gm_dv (J p q : Nat) (x : X.obj p (q + 1)) :
    X.dv (p + 1) q (Gm X J p (q + 1) x) = Gm X J p q (X.dv p q x) := by
  induction J with
  | zero => show X.dv (p + 1) q 0 = 0; exact map_zero _
  | succ J ih => rw [Gm_succ, Gm_succ, map_add, ih, Hm_dv, Qm_dv]

theorem Qm_fix (J m q : Nat) (x : X.obj (m + 1) q) (hx : ∀ i : Fin (m + 2), i.1 ≤ m → X.d m q i x = 0) :
    Qm X J (m + 1) q x = x := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [Qm_succ, ih]
    by_cases h : J ≤ m
    · simp only [Pm, dif_pos h, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, AddMonoidHom.comp_apply]
      rw [hx ⟨J, by omega⟩ h, map_zero, sub_zero]
    · simp only [Pm, dif_neg h, AddMonoidHom.id_apply]

/-- projection `C(X) → N(X)`. -/
def piFun : (p q : Nat) → X.obj p q →+ NormObj X.toSemisimplicialCh p q
  | 0, _ => AddMonoidHom.id _
  | m + 1, q =>
    { toFun := fun x => ⟨Qm X (m + 2) (m + 1) q x, fun i =>
        Q_ker X (m + 2) m q x ⟨i.1, by omega⟩ (by simp; omega) (by simp; omega)⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }

theorem incl_piFun (p q : Nat) (x : X.obj p q) :
    normInclFun X.toSemisimplicialCh p q (piFun X p q x) = Qm X (p + 1) p q x := by
  cases p with
  | zero => rfl
  | succ m => rfl

theorem incl_inj (p q : Nat) : Function.Injective (normInclFun X.toSemisimplicialCh p q) := by
  cases p with
  | zero => exact fun a b h => h
  | succ m => exact fun a b h => Subtype.ext h

def piMap : BicomplexHom (unnormBicomplex X.toSemisimplicialCh) (normBicomplex X.toSemisimplicialCh) where
  toFun := piFun X
  comm_dv p q x := by
    apply incl_inj X
    have := (normIncl X.toSemisimplicialCh).comm_dv p q (piFun X p (q + 1) x)
    change normInclFun X.toSemisimplicialCh p q (normDv X.toSemisimplicialCh p q (piFun X p (q + 1) x)) =
      X.dv p q (normInclFun X.toSemisimplicialCh p (q + 1) (piFun X p (q + 1) x)) at this
    change normInclFun X.toSemisimplicialCh p q (piFun X p q (X.dv p q x)) =
      normInclFun X.toSemisimplicialCh p q (normDv X.toSemisimplicialCh p q (piFun X p (q + 1) x))
    rw [this, incl_piFun X p q, incl_piFun X p (q + 1) x]
    exact Qm_dv X (p + 1) p q x
  comm_dh p q x := by
    apply incl_inj X
    have := (normIncl X.toSemisimplicialCh).comm_dh p q (piFun X (p + 1) q x)
    change normInclFun X.toSemisimplicialCh p q (normDh X.toSemisimplicialCh p q (piFun X (p + 1) q x)) =
      unnormDh X.toSemisimplicialCh p q (normInclFun X.toSemisimplicialCh (p + 1) q (piFun X (p + 1) q x)) at this
    change normInclFun X.toSemisimplicialCh p q (piFun X p q (unnormDh X.toSemisimplicialCh p q x)) =
      normInclFun X.toSemisimplicialCh p q (normDh X.toSemisimplicialCh p q (piFun X (p + 1) q x))
    rw [this, incl_piFun X p q, incl_piFun X (p + 1) q x]
    have hc := Q_chain X (p + 1 + 1) p q x
    have e1 := Qm_stab X p q 2 (unnormDh X.toSemisimplicialCh p q x)
    have e2 := Qm_stab X p q 1 (unnormDh X.toSemisimplicialCh p q x)
    exact e2.trans (e1.symm.trans hc.symm)

def htpyOfZero (B : BicomplexData) (φ : ∀ p q, B.obj p q → B.obj p q) (h : ∀ p q x, φ p q x = 0) :
    Htpy B φ where
  H _ _ := 0
  H_dv _ _ _ := by simp
  eq0 q x := by simp [h]
  eqS p q x := by simp [h]

def piHtpy : Htpy (unnormBicomplex X.toSemisimplicialCh)
    (fun p q x => (normIncl X.toSemisimplicialCh).toFun p q ((piMap X).toFun p q x) - x) where
  H p q := Gm X (p + 1) p q
  H_dv p q x := Gm_dv X (p + 1) p q x
  eq0 q x := by
    have := (QG X 1).1 q x
    rw [← incl_piFun X 0 q x] at this
    exact this
  eqS p q x := by
    have := (QG X (p + 1 + 1)).2 p q x
    rw [← incl_piFun X (p + 1) q x, Gm_stab X p q 1 (unnormDh X.toSemisimplicialCh p q x)] at this
    exact this

theorem pi_incl (p q : Nat) (y : NormObj X.toSemisimplicialCh p q) :
    piFun X p q (normInclFun X.toSemisimplicialCh p q y) = y := by
  cases p with
  | zero => rfl
  | succ m =>
    apply Subtype.ext
    change Qm X (m + 2) (m + 1) q y.1 = y.1
    exact Qm_fix X _ m q y.1 (fun i hi => y.2 ⟨i.1, by omega⟩)

theorem normIncl_bij (r p q : Nat) (hr : 2 ≤ r) :
    Function.Bijective (specMap (normIncl X.toSemisimplicialCh) r p q) :=
  specMap_bij_htpy (normIncl X.toSemisimplicialCh) (piMap X)
    (htpyOfZero _ _ (fun p q x => sub_eq_zero.mpr (pi_incl X p q x)))
    (piHtpy X) r p q hr

end NormProj

end OMA.S_mo_419193

namespace OMA.S_mo_419193

section EpsPart

def bcomp {B B' B'' : BicomplexData} (g : BicomplexHom B' B'') (f : BicomplexHom B B') : BicomplexHom B B'' where
  toFun p q := (g.toFun p q).comp (f.toFun p q)
  comm_dv p q x := by simp only [AddMonoidHom.comp_apply, f.comm_dv, g.comm_dv]
  comm_dh p q x := by simp only [AddMonoidHom.comp_apply, f.comm_dh, g.comm_dh]

theorem specMap_comp_of {B B' B'' : BicomplexData} (f : BicomplexHom B B') (g : BicomplexHom B' B'')
    (h : BicomplexHom B B'') (hfg : ∀ p q x, h.toFun p q x = g.toFun p q (f.toFun p q x)) (r p q : Nat) :
    specMap h r p q = specMap g r p q ∘ specMap f r p q := by
  funext e
  induction e using Quot.ind with
  | mk x => exact congrArg (Quot.mk _) (Subtype.ext (funext fun i => hfg _ _ _))

theorem specMap_id_of {B : BicomplexData} (h : BicomplexHom B B) (hid : ∀ p q x, h.toFun p q x = x)
    (r p q : Nat) : specMap h r p q = id := by
  funext e
  induction e using Quot.ind with
  | mk x => exact congrArg (Quot.mk _) (Subtype.ext (funext fun i => hid _ _ _))

noncomputable def bInv {B B' : BicomplexData} (f : BicomplexHom B B') (hf : ∀ p q, Function.Bijective (f.toFun p q)) :
    BicomplexHom B' B where
  toFun p q := (AddEquiv.ofBijective (f.toFun p q) (hf p q)).symm.toAddMonoidHom
  comm_dv p q x := by
    apply (hf p q).1
    have e1 := (AddEquiv.ofBijective (f.toFun p q) (hf p q)).apply_symm_apply (B'.dv p q x)
    have e2 := (AddEquiv.ofBijective (f.toFun p (q + 1)) (hf p (q + 1))).apply_symm_apply x
    simp only [AddEquiv.ofBijective_apply] at e1 e2
    simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe]
    rw [e1, f.comm_dv, e2]
  comm_dh p q x := by
    apply (hf p q).1
    have e1 := (AddEquiv.ofBijective (f.toFun p q) (hf p q)).apply_symm_apply (B'.dh p q x)
    have e2 := (AddEquiv.ofBijective (f.toFun (p + 1) q) (hf (p + 1) q)).apply_symm_apply x
    simp only [AddEquiv.ofBijective_apply] at e1 e2
    simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe]
    rw [e1, f.comm_dh, e2]

theorem specMap_bij_of_comp_bij {B B' : BicomplexData} (f : BicomplexHom B B')
    (hf : ∀ p q, Function.Bijective (f.toFun p q)) (r p q : Nat) :
    Function.Bijective (specMap f r p q) :=
  specMap_bij_of_inv f (bInv f hf)
    (fun p q x => (AddEquiv.ofBijective (f.toFun p q) (hf p q)).symm_apply_apply x)
    (fun p q x => (AddEquiv.ofBijective (f.toFun p q) (hf p q)).apply_symm_apply x) r p q

def ssComp {X Y Z : SemisimplicialCh} (g : SemisimplicialChHom Y Z) (f : SemisimplicialChHom X Y) :
    SemisimplicialChHom X Z where
  toFun p q := (g.toFun p q).comp (f.toFun p q)
  comm_dv p q x := by simp only [AddMonoidHom.comp_apply, f.comm_dv, g.comm_dv]
  comm_d p q i x := by simp only [AddMonoidHom.comp_apply, f.comm_d, g.comm_d]

def sComp {X Y Z : SimplicialCh} (g : SimplicialChHom Y Z) (f : SimplicialChHom X Y) :
    SimplicialChHom X Z where
  toSemisimplicialChHom := ssComp g.toSemisimplicialChHom f.toSemisimplicialChHom
  comm_s p q j x := by
    change g.toFun (p + 1) q (f.toFun (p + 1) q _) = _
    rw [f.comm_s, g.comm_s]; rfl

def sId (X : SimplicialCh) : SimplicialChHom X X where
  toFun p q := AddMonoidHom.id _
  comm_dv _ _ _ := rfl
  comm_d _ _ _ _ := rfl
  comm_s _ _ _ _ := rfl

theorem lan_unique {X0 : SemisimplicialCh} {Y : SimplicialCh} {eta : SemisimplicialChHom X0 Y.toSemisimplicialCh}
    (h : IsLeftKanExtension X0 Y eta) {Z : SimplicialCh} (f1 f2 : SimplicialChHom Y Z)
    (h12 : ∀ p q x, f1.toFun p q (eta.toFun p q x) = f2.toFun p q (eta.toFun p q x)) :
    ∀ p q y, f1.toFun p q y = f2.toFun p q y := by
  obtain ⟨f, -, hu⟩ := h Z (ssComp f2.toSemisimplicialChHom eta)
  intro p q y
  rw [hu f1 h12 p q y, hu f2 (fun _ _ _ => rfl) p q y]

theorem normMap_comp_of {X Y Z : SemisimplicialCh} (f : SemisimplicialChHom X Y) (g : SemisimplicialChHom Y Z)
    (h : SemisimplicialChHom X Z) (hfg : ∀ p q x, h.toFun p q x = g.toFun p q (f.toFun p q x)) :
    ∀ p q x, (normMap h).toFun p q x = (normMap g).toFun p q ((normMap f).toFun p q x) := by
  intro p q x
  cases p with
  | zero => exact hfg 0 q x
  | succ p => exact Subtype.ext (hfg (p + 1) q x.1)

/-- An explicit left Kan extension together with the projection onto nondegenerate summands. -/
structure LanModel (X : SimplicialCh) where
  L : SimplicialCh
  eta : SemisimplicialChHom X.toSemisimplicialCh L.toSemisimplicialCh
  isLan : IsLeftKanExtension X.toSemisimplicialCh L eta
  rho : BicomplexHom (unnormBicomplex L.toSemisimplicialCh) (unnormBicomplex X.toSemisimplicialCh)
  rho_eta : ∀ p q x, rho.toFun p q (eta.toFun p q x) = x
  rho_s : ∀ p q j z, rho.toFun (p + 1) q (L.s p q j z) = 0
  rho_inj : ∀ p q (y : NormObj L.toSemisimplicialCh p q),
    rho.toFun p q (normInclFun L.toSemisimplicialCh p q y) = 0 → y = 0

theorem rho_Pm {X : SimplicialCh} (M : LanModel X) (J p q : Nat) (z : M.L.obj p q) :
    M.rho.toFun p q (Pm M.L J p q z) = M.rho.toFun p q z := by
  cases p with
  | zero => rfl
  | succ m =>
    by_cases h : J ≤ m
    · simp only [Pm, dif_pos h, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, AddMonoidHom.comp_apply]
      erw [map_sub, M.rho_s, sub_zero]
    · simp only [Pm, dif_neg h, AddMonoidHom.id_apply]

theorem rho_Qm {X : SimplicialCh} (M : LanModel X) (J p q : Nat) (z : M.L.obj p q) :
    M.rho.toFun p q (Qm M.L J p q z) = M.rho.toFun p q z := by
  induction J with
  | zero => rfl
  | succ J ih => rw [Qm_succ, rho_Pm, ih]

theorem model_bij {X : SimplicialCh} (M : LanModel X) (eps : SimplicialChHom M.L X)
    (hid : ∀ p q x, eps.toFun p q (M.eta.toFun p q x) = x) (r p q : Nat) (hr : 2 ≤ r) :
    Function.Bijective (specMap (normMap eps.toSemisimplicialChHom) r p q) := by
  let K := bcomp M.rho (normIncl M.L.toSemisimplicialCh)
  have hK : ∀ p q, Function.Bijective (K.toFun p q) := by
    intro p q
    refine ⟨fun a b hab => ?_, fun x => ?_⟩
    · have : K.toFun p q (a - b) = 0 := by rw [map_sub, hab, sub_self]
      exact sub_eq_zero.mp (M.rho_inj p q _ this)
    · refine ⟨piFun M.L p q (M.eta.toFun p q x), ?_⟩
      change M.rho.toFun p q (normInclFun M.L.toSemisimplicialCh p q (piFun M.L p q (M.eta.toFun p q x))) = x
      rw [incl_piFun, rho_Qm]; exact M.rho_eta p q x
  have bK := specMap_bij_of_comp_bij K hK r p q
  have bI := normIncl_bij M.L r p q hr
  have bR : Function.Bijective (specMap M.rho r p q) := by
    rw [specMap_comp_of (normIncl M.L.toSemisimplicialCh) M.rho K (fun _ _ _ => rfl)] at bK
    exact (Function.Bijective.of_comp_iff _ bI).1 bK
  have bE : Function.Bijective (specMap (unnormMap M.eta) r p q) := by
    have e := specMap_comp_of (unnormMap M.eta) M.rho (bcomp M.rho (unnormMap M.eta)) (fun _ _ _ => rfl) r p q
    rw [specMap_id_of _ (fun p q x => M.rho_eta p q x)] at e
    exact (Function.Bijective.of_comp_iff' bR _).1 (e ▸ Function.bijective_id)
  have bC : Function.Bijective (specMap (unnormMap eps.toSemisimplicialChHom) r p q) := by
    have e := specMap_comp_of (unnormMap M.eta) (unnormMap eps.toSemisimplicialChHom)
      (bcomp (unnormMap eps.toSemisimplicialChHom) (unnormMap M.eta)) (fun _ _ _ => rfl) r p q
    rw [specMap_id_of _ (fun p q x => hid p q x)] at e
    exact (Function.Bijective.of_comp_iff _ bE).1 (e ▸ Function.bijective_id)
  have e1 := specMap_comp_of (normIncl M.L.toSemisimplicialCh) (unnormMap eps.toSemisimplicialChHom)
    (bcomp (unnormMap eps.toSemisimplicialChHom) (normIncl M.L.toSemisimplicialCh)) (fun _ _ _ => rfl) r p q
  have e2 := specMap_comp_of (normMap eps.toSemisimplicialChHom) (normIncl X.toSemisimplicialCh)
    (bcomp (unnormMap eps.toSemisimplicialChHom) (normIncl M.L.toSemisimplicialCh)) (fun p q x => by
      cases p with
      | zero => rfl
      | succ p => rfl) r p q
  have b3 : Function.Bijective (specMap (normIncl X.toSemisimplicialCh) r p q ∘
      specMap (normMap eps.toSemisimplicialChHom) r p q) := by
    rw [← e2, e1]; exact bC.comp bI
  exact (Function.Bijective.of_comp_iff' (normIncl_bij X r p q hr) _).1 b3

theorem eps_bij {X : SimplicialCh} (M : LanModel X) (Y : SimplicialCh)
    (eta : SemisimplicialChHom X.toSemisimplicialCh Y.toSemisimplicialCh) (eps : SimplicialChHom Y X)
    (hK : IsLeftKanExtension X.toSemisimplicialCh Y eta) (hid : ∀ p q x, eps.toFun p q (eta.toFun p q x) = x)
    (r p q : Nat) (hr : 2 ≤ r) :
    Function.Bijective (specMap (normMap eps.toSemisimplicialChHom) r p q) := by
  obtain ⟨φ, hφ, -⟩ := M.isLan Y eta
  obtain ⟨ψ, hψ, -⟩ := hK M.L M.eta
  have hφψ : ∀ p q y, φ.toFun p q (ψ.toFun p q y) = y := by
    have := lan_unique hK (sComp φ ψ) (sId Y) (fun p q x => by
      change φ.toFun p q (ψ.toFun p q (eta.toFun p q x)) = eta.toFun p q x
      rw [hψ, hφ])
    exact this
  have hψφ : ∀ p q y, ψ.toFun p q (φ.toFun p q y) = y := by
    have := lan_unique M.isLan (sComp ψ φ) (sId M.L) (fun p q x => by
      change ψ.toFun p q (φ.toFun p q (M.eta.toFun p q x)) = M.eta.toFun p q x
      rw [hφ, hψ])
    exact this
  let eps' := sComp eps φ
  have b1 := model_bij M eps' (fun p q x => by
    change eps.toFun p q (φ.toFun p q (M.eta.toFun p q x)) = x
    rw [hφ, hid]) r p q hr
  have bψ : Function.Bijective (specMap (normMap ψ.toSemisimplicialChHom) r p q) := by
    refine specMap_bij_of_inv _ (normMap φ.toSemisimplicialChHom) ?_ ?_ r p q
    · intro p q x
      have := normMap_comp_of ψ.toSemisimplicialChHom φ.toSemisimplicialChHom (sId Y).toSemisimplicialChHom
        (fun p q y => (hφψ p q y).symm) p q x
      rw [← this]
      cases p with
      | zero => rfl
      | succ p => rfl
    · intro p q x
      have := normMap_comp_of φ.toSemisimplicialChHom ψ.toSemisimplicialChHom (sId M.L).toSemisimplicialChHom
        (fun p q y => (hψφ p q y).symm) p q x
      rw [← this]
      cases p with
      | zero => rfl
      | succ p => rfl
  have e := specMap_comp_of (normMap ψ.toSemisimplicialChHom) (normMap eps'.toSemisimplicialChHom)
    (normMap eps.toSemisimplicialChHom)
    (normMap_comp_of ψ.toSemisimplicialChHom eps'.toSemisimplicialChHom eps.toSemisimplicialChHom
      (fun p q y => by
        change eps.toFun p q y = eps.toFun p q (φ.toFun p q (ψ.toFun p q y))
        rw [hφψ])) r p q
  rw [e]; exact b1.comp bψ

end EpsPart

end OMA.S_mo_419193

namespace OMA.S_mo_419193

section Lists

def insL (j : Nat) : List Nat → List Nat
  | [] => [j]
  | a :: l => if a < j then j :: a :: l else (a + 1) :: insL j l

def delL (i : Nat) : List Nat → List Nat
  | [] => []
  | j :: l => if i < j then (j - 1) :: delL i l else if i ≤ j + 1 then l else j :: delL (i - 1) l

def fIdx (i : Nat) : List Nat → Option Nat
  | [] => some i
  | j :: l => if i < j then fIdx i l else if i ≤ j + 1 then none else fIdx (i - 1) l

def HL (j : Nat) : List Nat → Prop
  | [] => True
  | a :: _ => a < j

def NF (k : Nat) : List Nat → Prop
  | [] => True
  | j :: l => j ≤ k + l.length ∧ HL j l ∧ NF k l

theorem insL_insL (i j : Nat) (h : i ≤ j) (l : List Nat) : insL i (insL j l) = insL (j + 1) (insL i l) := by
  induction l with
  | nil => simp only [insL]; split_ifs <;> first | rfl | omega
  | cons a l ih =>
    simp only [insL]
    split_ifs <;> simp only [insL, ih, List.cons.injEq] <;> split_ifs <;> simp_all <;> omega

theorem length_insL (j : Nat) (l : List Nat) : (insL j l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [insL]; split_ifs <;> simp [ih]

theorem delL_insL_eq (j : Nat) (l : List Nat) : delL j (insL j l) = l ∧ fIdx j (insL j l) = none := by
  induction l generalizing j with
  | nil => simp [insL, delL, fIdx]
  | cons a l ih =>
    simp only [insL]
    split_ifs with h
    · simp [delL, fIdx]
    · simp only [delL, fIdx, if_pos (show j < a + 1 by omega)]
      simp [ih]

theorem delL_insL_gt (i j : Nat) (h : j + 1 < i) (l : List Nat) :
    delL i (insL j l) = insL j (delL (i - 1) l) ∧ fIdx i (insL j l) = fIdx (i - 1) l := by
  induction l generalizing i j with
  | nil => simp only [insL, delL, fIdx]; split_ifs <;> first | omega | simp
  | cons a l ih =>
    simp only [insL]
    split_ifs with h1
    · simp only [delL, fIdx]
      split_ifs <;> first | omega | simp_all [insL]
    · rcases Nat.lt_or_ge i (a + 1) with h2 | h2
      · have e1 : delL i ((a + 1) :: insL j l) = a :: delL i (insL j l) := by
          simp only [delL, if_pos h2]; rfl
        have e2 : fIdx i ((a + 1) :: insL j l) = fIdx i (insL j l) := by simp only [fIdx, if_pos h2]
        have e3 : delL (i - 1) (a :: l) = (a - 1) :: delL (i - 1) l := by
          simp only [delL, if_pos (show i - 1 < a by omega)]
        have e4 : fIdx (i - 1) (a :: l) = fIdx (i - 1) l := by
          simp only [fIdx, if_pos (show i - 1 < a by omega)]
        have e5 : insL j ((a - 1) :: delL (i - 1) l) = a :: insL j (delL (i - 1) l) := by
          simp only [insL, if_neg (show ¬ a - 1 < j by omega)]
          rw [show a - 1 + 1 = a by omega]
        rw [e1, e2, e3, e4, e5, (ih i j h).1, (ih i j h).2]; simp
      · rcases Nat.lt_or_ge (a + 2) i with h3 | h3
        · have e1 : delL i ((a + 1) :: insL j l) = (a + 1) :: delL (i - 1) (insL j l) := by
            simp only [delL, if_neg (show ¬ i < a + 1 by omega), if_neg (show ¬ i ≤ a + 1 + 1 by omega)]
          have e2 : fIdx i ((a + 1) :: insL j l) = fIdx (i - 1) (insL j l) := by
            simp only [fIdx, if_neg (show ¬ i < a + 1 by omega), if_neg (show ¬ i ≤ a + 1 + 1 by omega)]
          have e3 : delL (i - 1) (a :: l) = a :: delL (i - 1 - 1) l := by
            simp only [delL, if_neg (show ¬ i - 1 < a by omega), if_neg (show ¬ i - 1 ≤ a + 1 by omega)]
          have e4 : fIdx (i - 1) (a :: l) = fIdx (i - 1 - 1) l := by
            simp only [fIdx, if_neg (show ¬ i - 1 < a by omega), if_neg (show ¬ i - 1 ≤ a + 1 by omega)]
          have e5 : insL j (a :: delL (i - 1 - 1) l) = (a + 1) :: insL j (delL (i - 1 - 1) l) := by
            simp only [insL, if_neg (show ¬ a < j by omega)]
          have h' : j + 1 < i - 1 := by omega
          rw [e1, e2, e3, e4, e5, (ih (i - 1) j h').1, (ih (i - 1) j h').2]; simp
        · have e1 : delL i ((a + 1) :: insL j l) = insL j l := by
            simp only [delL, if_neg (show ¬ i < a + 1 by omega), if_pos (show i ≤ a + 1 + 1 by omega)]
          have e2 : fIdx i ((a + 1) :: insL j l) = none := by
            simp only [fIdx, if_neg (show ¬ i < a + 1 by omega), if_pos (show i ≤ a + 1 + 1 by omega)]
          have e3 : delL (i - 1) (a :: l) = l := by
            simp only [delL, if_neg (show ¬ i - 1 < a by omega), if_pos (show i - 1 ≤ a + 1 by omega)]
          have e4 : fIdx (i - 1) (a :: l) = none := by
            simp only [fIdx, if_neg (show ¬ i - 1 < a by omega), if_pos (show i - 1 ≤ a + 1 by omega)]
          rw [e1, e2, e3, e4]; simp


def SD : List Nat → Prop
  | [] => True
  | a :: l => HL a l ∧ SD l

theorem insL_of_HL (j : Nat) (l : List Nat) (h : HL j l) : insL j l = j :: l := by
  cases l with
  | nil => rfl
  | cons a l => simp only [HL] at h; simp only [insL, if_pos h]

theorem delL_insL_succ (j : Nat) (l : List Nat) (hl : SD l) :
    delL (j + 1) (insL j l) = l ∧ fIdx (j + 1) (insL j l) = none := by
  induction l with
  | nil => simp [insL, delL, fIdx]
  | cons a l ih =>
    simp only [SD] at hl
    simp only [insL]
    split_ifs with h
    · simp [delL, fIdx]
    · rcases Nat.lt_or_ge j a with h2 | h2
      · simp only [delL, fIdx, if_pos (show j + 1 < a + 1 by omega)]
        rw [(ih hl.2).1, (ih hl.2).2]; simp <;> omega
      · have ha : a = j := by omega
        subst ha
        simp only [delL, fIdx, if_neg (show ¬ a + 1 < a + 1 by omega), if_pos (show a + 1 ≤ a + 1 + 1 by omega)]
        rw [insL_of_HL _ _ hl.1]; simp

theorem HL_mono {a b : Nat} {l : List Nat} (h : HL a l) (hab : a ≤ b) : HL b l := by
  cases l with
  | nil => trivial
  | cons c l => simp only [HL] at h ⊢; omega

theorem delL_insL_lt (i j : Nat) (h : i < j) (l : List Nat) (hl : SD l) :
    delL i (insL j l) = insL (j - 1) (delL i l) ∧ fIdx i (insL j l) = fIdx i l := by
  induction l generalizing i j with
  | nil =>
    simp only [insL, delL, fIdx, if_pos h]; simp
  | cons a l ih =>
    simp only [SD] at hl
    simp only [insL]
    split_ifs with h1
    · -- j :: a :: l
      have e1 : delL i (j :: a :: l) = (j - 1) :: delL i (a :: l) := by rw [delL, if_pos h]
      have e2 : fIdx i (j :: a :: l) = fIdx i (a :: l) := by rw [fIdx, if_pos h]
      rw [e1, e2]
      constructor
      · have : HL (j - 1) (delL i (a :: l)) := by
          simp only [delL]
          split_ifs <;> simp only [HL] <;> first | omega | (cases l with
            | nil => trivial
            | cons b l => simp only [HL] at hl ⊢; first | omega | (simp only [delL]; split_ifs <;> simp only [HL] <;> omega))
        rw [insL_of_HL _ _ this]
      · rfl
    · -- (a+1) :: insL j l, a ≥ j > i
      simp only [delL, fIdx, if_pos (show i < a + 1 by omega), if_pos (show i < a by omega)]
      rw [(ih i j h hl.2).1, (ih i j h hl.2).2]
      simp only [insL, if_neg (show ¬ a - 1 < j - 1 by omega)]
      simp <;> omega

theorem SD_of_NF {k : Nat} {l : List Nat} (h : NF k l) : SD l := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨h.2.1, ih h.2.2⟩

theorem HL_insL {a j : Nat} {l : List Nat} (hj : j < a + 1) (h : HL a l) : HL (a + 1) (insL j l) := by
  cases l with
  | nil => simp only [insL, HL]; omega
  | cons b l => simp only [HL] at h; simp only [insL]; split_ifs <;> simp only [HL] <;> omega

theorem NF_insL {k j : Nat} {l : List Nat} (h : NF k l) (hj : j ≤ k + l.length) : NF k (insL j l) := by
  induction l with
  | nil => exact ⟨by simpa using hj, trivial, trivial⟩
  | cons a l ih =>
    obtain ⟨h1, h2, h3⟩ := h
    simp only [List.length_cons] at hj
    simp only [insL]
    split_ifs with ha
    · exact ⟨by simp; omega, ha, h1, h2, h3⟩
    · refine ⟨by rw [length_insL]; omega, HL_insL (by omega) h2, ih h3 (by omega)⟩

theorem HL_delL {j : Nat} (i : Nat) {l : List Nat} (h : HL j l) (hs : SD l) : HL j (delL i l) := by
  cases l with
  | nil => trivial
  | cons b l =>
    simp only [HL] at h
    simp only [delL]
    split_ifs <;> simp only [HL] <;> first | omega | (exact HL_mono hs.1 (by omega))

theorem HL_delL_lt {i j : Nat} {l : List Nat} (hij : i < j) (h : HL j l) (hs : SD l) : HL (j - 1) (delL i l) := by
  cases l with
  | nil => trivial
  | cons b l =>
    simp only [HL] at h
    simp only [delL]
    split_ifs with h1 h2 <;> simp only [HL] <;> first | omega | skip
    · exact HL_mono hs.1 (by omega)

theorem NF_delL {k : Nat} (l : List Nat) (h : NF k l) (i : Nat) (hi : i ≤ k + l.length) (h1 : 1 ≤ k + l.length) :
    (fIdx i l = none → NF k (delL i l) ∧ (delL i l).length + 1 = l.length) ∧
    (∀ t, fIdx i l = some t → NF (k - 1) (delL i l) ∧ (delL i l).length = l.length ∧ t ≤ k ∧ 1 ≤ k) := by
  induction l generalizing i with
  | nil =>
    refine ⟨fun h0 => by simp [fIdx] at h0, fun t ht => ?_⟩
    simp only [fIdx, Option.some.injEq] at ht
    subst ht
    simp only [List.length_nil, add_zero] at hi h1
    exact ⟨trivial, rfl, hi, h1⟩
  | cons j l ih =>
    obtain ⟨hj, hhl, hnf⟩ := h
    have hs := SD_of_NF hnf
    simp only [List.length_cons] at hi h1
    by_cases hij : i < j
    · have e1 : delL i (j :: l) = (j - 1) :: delL i l := by rw [delL, if_pos hij]
      have e2 : fIdx i (j :: l) = fIdx i l := by rw [fIdx, if_pos hij]
      rw [e1, e2]
      obtain ⟨ih1, ih2⟩ := ih hnf i (by omega) (by omega)
      refine ⟨fun h0 => ?_, fun t ht => ?_⟩
      · obtain ⟨a1, a2⟩ := ih1 h0
        exact ⟨⟨by omega, HL_delL_lt hij hhl hs, a1⟩, by simp; omega⟩
      · obtain ⟨a1, a2, a3, a4⟩ := ih2 t ht
        exact ⟨⟨by omega, HL_delL_lt hij hhl hs, a1⟩, by simp; omega, a3, a4⟩
    · by_cases hij2 : i ≤ j + 1
      · have e1 : delL i (j :: l) = l := by rw [delL, if_neg hij, if_pos hij2]
        have e2 : fIdx i (j :: l) = none := by rw [fIdx, if_neg hij, if_pos hij2]
        rw [e1, e2]
        exact ⟨fun _ => ⟨hnf, rfl⟩, fun t ht => by simp at ht⟩
      · have e1 : delL i (j :: l) = j :: delL (i - 1) l := by rw [delL, if_neg hij, if_neg hij2]
        have e2 : fIdx i (j :: l) = fIdx (i - 1) l := by rw [fIdx, if_neg hij, if_neg hij2]
        rw [e1, e2]
        obtain ⟨ih1, ih2⟩ := ih hnf (i - 1) (by omega) (by omega)
        refine ⟨fun h0 => ?_, fun t ht => ?_⟩
        · obtain ⟨a1, a2⟩ := ih1 h0
          exact ⟨⟨by omega, HL_delL _ hhl hs, a1⟩, by simp; omega⟩
        · obtain ⟨a1, a2, a3, a4⟩ := ih2 t ht
          exact ⟨⟨by omega, HL_delL _ hhl hs, a1⟩, by simp; omega, a3, a4⟩

end Lists

end OMA.S_mo_419193

namespace OMA.S_mo_419193

section Zdeg
variable (Z : SimplicialCh)

def castO (q : Nat) {a b : Nat} (h : a = b) : Z.obj a q →+ Z.obj b q := h ▸ AddMonoidHom.id _

theorem castO_rfl (q a : Nat) (x : Z.obj a q) : castO Z q (rfl : a = a) x = x := rfl

def Zdeg (q k : Nat) : (l : List Nat) → (n : Nat) → Z.obj k q →+ Z.obj n q
  | [], n => if h : k = n then castO Z q h else 0
  | _ :: _, 0 => 0
  | j :: l, n + 1 => if h : j ≤ n then (Z.s n q ⟨j, by omega⟩).comp (Zdeg q k l n) else 0

theorem Zdeg_nil (q k : Nat) (x : Z.obj k q) : Zdeg Z q k [] k x = x := by
  simp only [Zdeg, dif_pos rfl]; rfl

theorem Zdeg_cons (q k j n : Nat) (l : List Nat) (h : j ≤ n) (x : Z.obj k q) :
    Zdeg Z q k (j :: l) (n + 1) x = Z.s n q ⟨j, by omega⟩ (Zdeg Z q k l n x) := by
  simp only [Zdeg, dif_pos h]; rfl

theorem Zdeg_dv (q k : Nat) (l : List Nat) (n : Nat) (x : Z.obj k (q + 1)) :
    Zdeg Z q k l n (Z.dv k q x) = Z.dv n q (Zdeg Z (q + 1) k l n x) := by
  induction l generalizing n with
  | nil =>
    by_cases h : k = n
    · subst h; rw [Zdeg_nil, Zdeg_nil]
    · simp only [Zdeg, dif_neg h, AddMonoidHom.zero_apply, map_zero]
  | cons j l ih =>
    cases n with
    | zero => simp only [Zdeg, AddMonoidHom.zero_apply, map_zero]
    | succ n =>
      by_cases h : j ≤ n
      · rw [Zdeg_cons Z q k j n l h, Zdeg_cons Z (q + 1) k j n l h, ih, Z.s_dv]
      · simp only [Zdeg, dif_neg h, AddMonoidHom.zero_apply, map_zero]

theorem Zdeg_ins (q k : Nat) (l : List Nat) (hl : NF k l) (n : Nat) (hn : k + l.length = n) (j : Nat)
    (hj : j ≤ n) (x : Z.obj k q) :
    Z.s n q ⟨j, by omega⟩ (Zdeg Z q k l n x) = Zdeg Z q k (insL j l) (n + 1) x := by
  induction l generalizing n with
  | nil =>
    simp only [List.length_nil, add_zero] at hn
    subst hn
    simp only [insL]; rw [Zdeg_cons Z q k j k [] hj]
  | cons a l ih =>
    obtain ⟨ha, hhl, hnf⟩ := hl
    simp only [List.length_cons] at hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Zdeg_cons Z q k a n' l (by omega)]
    simp only [insL]
    split_ifs with h1
    · rw [Zdeg_cons Z q k j (n' + 1) (a :: l) (by omega), Zdeg_cons Z q k a n' l (by omega)]
    · rw [Zdeg_cons Z q k (a + 1) (n' + 1) (insL j l) (by omega), ← ih hnf n' (by omega) (by omega)]
      exact Z.s_s n' q ⟨j, by omega⟩ ⟨a, by omega⟩ (by simp; omega) _

theorem Zdeg_face (q : Nat) (l : List Nat) : ∀ (k : Nat), NF k l → ∀ (n : Nat), k + l.length = n + 1 →
    ∀ (i : Nat) (hi : i ≤ n + 1) (x : Z.obj k q),
    (fIdx i l = none → Z.d n q ⟨i, by omega⟩ (Zdeg Z q k l (n + 1) x) = Zdeg Z q k (delL i l) n x) ∧
    (∀ t k' (hk : k = k' + 1) (ht : t ≤ k' + 1), fIdx i l = some t →
      Z.d n q ⟨i, by omega⟩ (Zdeg Z q k l (n + 1) x) =
        Zdeg Z q k' (delL i l) n (Z.d k' q ⟨t, by omega⟩ (castO Z q hk x))) := by
  induction l with
  | nil =>
    intro k _ n hn i hi x
    simp only [List.length_nil, add_zero] at hn
    subst hn
    refine ⟨fun h0 => by simp [fIdx] at h0, fun t k' hk ht h0 => ?_⟩
    simp only [fIdx, Option.some.injEq] at h0
    subst h0
    have hk' : k' = n := by omega
    subst hk'
    rw [Zdeg_nil, castO_rfl]
    simp only [delL]; rw [Zdeg_nil]
  | cons j l ih =>
    intro k hl n hn i hi x
    obtain ⟨hj, hhl, hnf⟩ := hl
    simp only [List.length_cons] at hn
    rw [Zdeg_cons Z q k j n l (by omega)]
    by_cases hij : i < j
    · have e1 : delL i (j :: l) = (j - 1) :: delL i l := by rw [delL, if_pos hij]
      have e2 : fIdx i (j :: l) = fIdx i l := by rw [fIdx, if_pos hij]
      rw [e1, e2]
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨ih1, ih2⟩ := ih k hnf n' (by omega) i (by omega) x
      refine ⟨fun h0 => ?_, fun t k' hk ht h0 => ?_⟩
      · rw [Z.d_s_lt n' q ⟨i, by omega⟩ ⟨j, by omega⟩ hij, Zdeg_cons Z q k (j - 1) n' _ (by omega)]
        exact congrArg _ (ih1 h0)
      · rw [Z.d_s_lt n' q ⟨i, by omega⟩ ⟨j, by omega⟩ hij, Zdeg_cons Z q k' (j - 1) n' _ (by omega)]
        exact congrArg _ (ih2 t k' hk ht h0)
    · by_cases hij2 : i ≤ j + 1
      · have e1 : delL i (j :: l) = l := by rw [delL, if_neg hij, if_pos hij2]
        have e2 : fIdx i (j :: l) = none := by rw [fIdx, if_neg hij, if_pos hij2]
        rw [e1, e2]
        refine ⟨fun _ => ?_, fun t k' hk ht h0 => by simp at h0⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hij) with h3 | h3
        · subst h3
          exact Z.d_s_eq n q ⟨j, by omega⟩ _
        · have h4 : i = j + 1 := by omega
          subst h4
          exact Z.d_s_succ n q ⟨j, by omega⟩ _
      · have e1 : delL i (j :: l) = j :: delL (i - 1) l := by rw [delL, if_neg hij, if_neg hij2]
        have e2 : fIdx i (j :: l) = fIdx (i - 1) l := by rw [fIdx, if_neg hij, if_neg hij2]
        rw [e1, e2]
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        obtain ⟨ih1, ih2⟩ := ih k hnf n' (by omega) (i - 1) (by omega) x
        refine ⟨fun h0 => ?_, fun t k' hk ht h0 => ?_⟩
        · rw [Z.d_s_gt n' q ⟨i, by omega⟩ ⟨j, by omega⟩ (by simp; omega), Zdeg_cons Z q k j n' _ (by omega)]
          exact congrArg _ (ih1 h0)
        · rw [Z.d_s_gt n' q ⟨i, by omega⟩ ⟨j, by omega⟩ (by simp; omega), Zdeg_cons Z q k' j n' _ (by omega)]
          exact congrArg _ (ih2 t k' hk ht h0)

end Zdeg

end OMA.S_mo_419193

namespace OMA.S_mo_419193

section ListsDD

theorem delL_lt {i a : Nat} (l : List Nat) (h : i < a) : delL i (a :: l) = (a - 1) :: delL i l := by
  rw [delL, if_pos h]
theorem fIdx_lt {i a : Nat} (l : List Nat) (h : i < a) : fIdx i (a :: l) = fIdx i l := by
  rw [fIdx, if_pos h]
theorem delL_mid {i a : Nat} (l : List Nat) (h1 : a ≤ i) (h2 : i ≤ a + 1) : delL i (a :: l) = l := by
  rw [delL, if_neg (by omega), if_pos h2]
theorem fIdx_mid {i a : Nat} (l : List Nat) (h1 : a ≤ i) (h2 : i ≤ a + 1) : fIdx i (a :: l) = none := by
  rw [fIdx, if_neg (by omega), if_pos h2]
theorem delL_gt {i a : Nat} (l : List Nat) (h : a + 1 < i) : delL i (a :: l) = a :: delL (i - 1) l := by
  rw [delL, if_neg (by omega), if_neg (by omega)]
theorem fIdx_gt {i a : Nat} (l : List Nat) (h : a + 1 < i) : fIdx i (a :: l) = fIdx (i - 1) l := by
  rw [fIdx, if_neg (by omega), if_neg (by omega)]

def RelF : Option Nat × Option Nat → Option Nat × Option Nat → Prop
  | (none, none), (C, D) => C = none ∧ D = none
  | (none, some b), (C, D) => (C = some b ∧ D = none) ∨ (C = none ∧ D = some b)
  | (some a, none), (C, D) => (C = some a ∧ D = none) ∨ (C = none ∧ D = some a)
  | (some a, some b), (C, D) => if b < a then C = some b ∧ D = some (a - 1) else C = some (b + 1) ∧ D = some a

theorem RelF_swap1 (B : Option Nat) : RelF (none, B) (B, none) := by
  rcases B with _ | b <;> simp [RelF]

theorem RelF_swap2 (A : Option Nat) : RelF (A, none) (none, A) := by
  rcases A with _ | a <;> simp [RelF]

theorem RelF_swap3 (B : Option Nat) : RelF (none, B) (none, B) := by
  rcases B with _ | b <;> simp [RelF]

theorem dd_list (l : List Nat) : ∀ i j : Nat, i < j →
    delL i (delL j l) = delL (j - 1) (delL i l) ∧
    RelF (fIdx j l, fIdx i (delL j l)) (fIdx i l, fIdx (j - 1) (delL i l)) := by
  induction l with
  | nil =>
    intro i j hij
    simp only [delL, fIdx, RelF, if_pos hij]; simp
  | cons a l ih =>
    intro i j hij
    rcases Nat.lt_or_ge j a with h1 | h1
    · -- case 1
      rw [delL_lt l h1, fIdx_lt l h1, delL_lt _ (show i < a - 1 by omega), fIdx_lt _ (show i < a - 1 by omega),
        delL_lt l (show i < a by omega), fIdx_lt l (show i < a by omega),
        delL_lt _ (show j - 1 < a - 1 by omega), fIdx_lt _ (show j - 1 < a - 1 by omega)]
      obtain ⟨ih1, ih2⟩ := ih i j hij
      exact ⟨by rw [ih1], ih2⟩
    · rcases Nat.lt_or_ge (a + 1) j with h2 | h2
      · -- case 3
        rw [delL_gt l h2, fIdx_gt l h2]
        rcases Nat.lt_or_ge i a with h3 | h3
        · rw [delL_lt _ h3, fIdx_lt _ h3, delL_lt l h3, fIdx_lt l h3,
            delL_gt _ (show (a - 1) + 1 < j - 1 by omega), fIdx_gt _ (show (a - 1) + 1 < j - 1 by omega)]
          obtain ⟨ih1, ih2⟩ := ih i (j - 1) (by omega)
          refine ⟨by rw [ih1], ?_⟩
          exact ih2
        · rcases Nat.lt_or_ge (a + 1) i with h4 | h4
          · rw [delL_gt _ h4, fIdx_gt _ h4, delL_gt l h4, fIdx_gt l h4,
              delL_gt _ (show a + 1 < j - 1 by omega), fIdx_gt _ (show a + 1 < j - 1 by omega)]
            obtain ⟨ih1, ih2⟩ := ih (i - 1) (j - 1) (by omega)
            exact ⟨by rw [ih1], ih2⟩
          · rw [delL_mid _ h3 h4, fIdx_mid _ h3 h4, delL_mid l h3 h4, fIdx_mid l h3 h4]
            exact ⟨rfl, RelF_swap2 _⟩
      · -- case 2 : j ∈ {a, a+1}
        rw [delL_mid l h1 h2, fIdx_mid l h1 h2]
        rcases Nat.lt_or_ge i a with h3 | h3
        · rw [delL_lt l h3, fIdx_lt l h3, delL_mid _ (show a - 1 ≤ j - 1 by omega) (show j - 1 ≤ a - 1 + 1 by omega),
            fIdx_mid _ (show a - 1 ≤ j - 1 by omega) (show j - 1 ≤ a - 1 + 1 by omega)]
          exact ⟨rfl, RelF_swap1 _⟩
        · have hi : i = a := by omega
          have hj : j = a + 1 := by omega
          subst hi hj
          rw [delL_mid l le_rfl (by omega), fIdx_mid l le_rfl (by omega)]
          exact ⟨rfl, RelF_swap3 _⟩

end ListsDD

end OMA.S_mo_419193

namespace OMA.S_mo_419193

section QDegen
variable (X : SimplicialCh)

theorem Pm_s_comm (m q J j : Nat) (hJ : J < j) (hj : j ≤ m) (y : X.obj m q) :
    Pm X J (m + 1) q (X.s m q ⟨j, by omega⟩ y) = X.s m q ⟨j, by omega⟩ (Pm X J m q y) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have e1 : Pm X J (m' + 1 + 1) q (X.s (m' + 1) q ⟨j, by omega⟩ y) =
      X.s (m' + 1) q ⟨j, by omega⟩ y - X.s (m' + 1) q ⟨J, by omega⟩ (X.d (m' + 1) q ⟨J, by omega⟩
        (X.s (m' + 1) q ⟨j, by omega⟩ y)) := by
    simp only [Pm, dif_pos (show J ≤ m' + 1 by omega)]; rfl
  have e2 : Pm X J (m' + 1) q y = y - X.s m' q ⟨J, by omega⟩ (X.d m' q ⟨J, by omega⟩ y) := by
    simp only [Pm, dif_pos (show J ≤ m' by omega)]; rfl
  rw [e1, e2, map_sub, X.d_s_lt m' q ⟨J, by omega⟩ ⟨j, by omega⟩ (by simp; omega)]
  congr 1
  exact X.s_s m' q ⟨J, by omega⟩ ⟨j - 1, by omega⟩ (by simp; omega) _ |>.trans (by
    congr 2; ext; simp; omega)

theorem Qm_s_le (m q j : Nat) (hj : j ≤ m) (w : X.obj m q) (J : Nat) (hJ : J ≤ j) :
    Qm X J (m + 1) q (X.s m q ⟨j, by omega⟩ w) = X.s m q ⟨j, by omega⟩ (Qm X J m q w) := by
  induction J with
  | zero => rfl
  | succ J ih => rw [Qm_succ, Qm_succ, ih (by omega), Pm_s_comm X m q J j (by omega) hj]

theorem Qm_s (m q : Nat) (j : Fin (m + 1)) (w : X.obj m q) :
    Qm X (m + 1) (m + 1) q (X.s m q j w) = 0 := by
  have h0 : Qm X (j.1 + 1) (m + 1) q (X.s m q j w) = 0 := by
    have hj : j = ⟨j.1, by omega⟩ := rfl
    rw [Qm_succ, hj, Qm_s_le X m q j.1 (by omega) w j.1 le_rfl]
    simp only [Pm, dif_pos (show j.1 ≤ m by omega), AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
      AddMonoidHom.comp_apply]
    have := X.d_s_eq m q ⟨j.1, by omega⟩ (Qm X j.1 m q w)
    simp only at this
    rw [this, sub_self]
  have hK : ∀ K, Qm X (j.1 + 1 + K) (m + 1) q (X.s m q j w) = 0 := by
    intro K
    induction K with
    | zero => exact h0
    | succ K ih => rw [← add_assoc, Qm_succ, ih, map_zero]
  have := hK (m - j.1)
  rwa [show j.1 + 1 + (m - j.1) = m + 1 by omega] at this

end QDegen

end OMA.S_mo_419193

namespace OMA.S_mo_419193

section Model
variable (X0 : SemisimplicialCh)

abbrev LIdx (n : Nat) : Type := {p : Nat × List Nat // NF p.1 p.2 ∧ p.1 + p.2.length = n}

instance instDecEqLIdx (n : Nat) : DecidableEq (LIdx n) :=
  inferInstanceAs (DecidableEq {p : Nat × List Nat // NF p.1 p.2 ∧ p.1 + p.2.length = n})

def LObj (n q : Nat) : Type := DirectSum (LIdx n) (fun i => X0.obj i.1.1 q)

instance instACGLObj (n q : Nat) : AddCommGroup (LObj X0 n q) :=
  inferInstanceAs (AddCommGroup (DirectSum (LIdx n) (fun i => X0.obj i.1.1 q)))

def LofI {n : Nat} (q : Nat) (i : LIdx n) : X0.obj i.1.1 q →+ LObj X0 n q :=
  DirectSum.of (fun i : LIdx n => X0.obj i.1.1 q) i

def Ls (n q : Nat) (j : Fin (n + 1)) : LObj X0 n q →+ LObj X0 (n + 1) q :=
  DirectSum.toAddMonoid fun i => LofI X0 q (n := n + 1) ⟨(i.1.1, insL j.1 i.1.2),
    NF_insL i.2.1 (by have := i.2.2; omega), by rw [length_insL]; have := i.2.2; omega⟩

def LdC (n q i : Nat) (hi : i ≤ n + 1) (k : Nat) (l : List Nat) (h1 : NF k l) (h2 : k + l.length = n + 1) :
    X0.obj k q →+ LObj X0 n q :=
  match hf : fIdx i l with
  | none => LofI X0 q (n := n) ⟨(k, delL i l), ((NF_delL l h1 i (by omega) (by omega)).1 hf).1,
      by have := ((NF_delL l h1 i (by omega) (by omega)).1 hf).2; simp only; omega⟩
  | some t =>
    match k, h1, h2 with
    | 0, _, _ => 0
    | k' + 1, h1, h2 =>
      (LofI X0 q (n := n) ⟨(k', delL i l), ((NF_delL l h1 i (by omega) (by omega)).2 t hf).1,
        by have := ((NF_delL l h1 i (by omega) (by omega)).2 t hf).2.1; simp only; omega⟩).comp
        (X0.d k' q ⟨t, by have := ((NF_delL l h1 i (by omega) (by omega)).2 t hf).2.2.1; omega⟩)

def Ld (n q : Nat) (i : Fin (n + 2)) : LObj X0 (n + 1) q →+ LObj X0 n q :=
  DirectSum.toAddMonoid fun ix => LdC X0 n q i.1 (by omega) ix.1.1 ix.1.2 ix.2.1 ix.2.2

def Ldv (n q : Nat) : LObj X0 n (q + 1) →+ LObj X0 n q :=
  DirectSum.toAddMonoid fun ix => (LofI X0 q ix).comp (X0.dv ix.1.1 q)

theorem Ls_of (n q : Nat) (j : Fin (n + 1)) (i : LIdx n) (x : X0.obj i.1.1 q) :
    Ls X0 n q j (LofI X0 q i x) = LofI X0 q (n := n + 1) ⟨(i.1.1, insL j.1 i.1.2),
      NF_insL i.2.1 (by have := i.2.2; omega), by rw [length_insL]; have := i.2.2; omega⟩ x :=
  DirectSum.toAddMonoid_of _ _ _

theorem Ld_of (n q : Nat) (i : Fin (n + 2)) (ix : LIdx (n + 1)) (x : X0.obj ix.1.1 q) :
    Ld X0 n q i (LofI X0 q ix x) = LdC X0 n q i.1 (by omega) ix.1.1 ix.1.2 ix.2.1 ix.2.2 x :=
  DirectSum.toAddMonoid_of _ _ _

theorem Ldv_of (n q : Nat) (ix : LIdx n) (x : X0.obj ix.1.1 (q + 1)) :
    Ldv X0 n q (LofI X0 (q + 1) ix x) = LofI X0 q ix (X0.dv ix.1.1 q x) :=
  DirectSum.toAddMonoid_of _ _ _

theorem LObj_ext {n m q : Nat} (f g : LObj X0 n q →+ LObj X0 m q)
    (h : ∀ i x, f (LofI X0 q i x) = g (LofI X0 q i x)) : f = g :=
  DirectSum.addHom_ext h

end Model

end OMA.S_mo_419193

namespace OMA.S_mo_419193

section ModelIds
variable (X0 : SemisimplicialCh)

theorem LObj_ext' {n m q q' : Nat} (f g : LObj X0 n q →+ LObj X0 m q')
    (h : ∀ i x, f (LofI X0 q i x) = g (LofI X0 q i x)) : f = g :=
  DirectSum.addHom_ext h

theorem LofI_congr {n q k : Nat} {l1 l2 : List Nat} (h1 : NF k l1 ∧ k + l1.length = n)
    (h2 : NF k l2 ∧ k + l2.length = n) (e : l1 = l2) (x : X0.obj k q) :
    LofI X0 q (⟨(k, l1), h1⟩ : LIdx n) x = LofI X0 q (⟨(k, l2), h2⟩ : LIdx n) x := by
  subst e; rfl

theorem Ldv_sq (n q : Nat) (y : LObj X0 n (q + 2)) : Ldv X0 n q (Ldv X0 n (q + 1) y) = 0 := by
  have : (Ldv X0 n q).comp (Ldv X0 n (q + 1)) = 0 := by
    apply LObj_ext'
    intro i x
    simp only [AddMonoidHom.comp_apply, Ldv_of, X0.dv_sq, map_zero, AddMonoidHom.zero_apply]
  exact DFunLike.congr_fun this y

theorem Ls_dv (n q : Nat) (j : Fin (n + 1)) (y : LObj X0 n (q + 1)) :
    Ls X0 n q j (Ldv X0 n q y) = Ldv X0 (n + 1) q (Ls X0 n (q + 1) j y) := by
  have : (Ls X0 n q j).comp (Ldv X0 n q) = (Ldv X0 (n + 1) q).comp (Ls X0 n (q + 1) j) := by
    apply LObj_ext'
    intro i x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, Ldv_of, Ls_of, Ls_of, Ldv_of]
  exact DFunLike.congr_fun this y

theorem Ls_s (n q : Nat) (i j : Fin (n + 1)) (hij : i.1 ≤ j.1) (y : LObj X0 n q) :
    Ls X0 (n + 1) q ⟨i.1, by omega⟩ (Ls X0 n q j y) = Ls X0 (n + 1) q ⟨j.1 + 1, by omega⟩ (Ls X0 n q i y) := by
  have : (Ls X0 (n + 1) q ⟨i.1, by omega⟩).comp (Ls X0 n q j) =
      (Ls X0 (n + 1) q ⟨j.1 + 1, by omega⟩).comp (Ls X0 n q i) := by
    apply LObj_ext'
    intro ix x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, Ls_of, Ls_of, Ls_of, Ls_of]
    exact LofI_congr X0 _ _ (insL_insL i.1 j.1 hij ix.1.2) x
  exact DFunLike.congr_fun this y

end ModelIds

end OMA.S_mo_419193

namespace OMA.S_mo_419193
section LdCLem
variable (X0 : SemisimplicialCh)

theorem LdC_none (n q i : Nat) (hi : i ≤ n + 1) (k : Nat) (l : List Nat) (h1 : NF k l) (h2 : k + l.length = n + 1)
    (hf : fIdx i l = none) (x : X0.obj k q) :
    LdC X0 n q i hi k l h1 h2 x = LofI X0 q (n := n) ⟨(k, delL i l), ((NF_delL l h1 i (by omega) (by omega)).1 hf).1,
      by have := ((NF_delL l h1 i (by omega) (by omega)).1 hf).2; simp only; omega⟩ x := by
  unfold LdC
  split
  · rfl
  · rename_i t ht; rw [hf] at ht; cases ht

theorem LdC_some (n q i : Nat) (hi : i ≤ n + 1) (k : Nat) (l : List Nat) (h1 : NF (k + 1) l)
    (h2 : k + 1 + l.length = n + 1) (t : Nat) (hf : fIdx i l = some t) (x : X0.obj (k + 1) q) :
    LdC X0 n q i hi (k + 1) l h1 h2 x = LofI X0 q (n := n) ⟨(k, delL i l),
      ((NF_delL l h1 i (by omega) (by omega)).2 t hf).1,
      by have := ((NF_delL l h1 i (by omega) (by omega)).2 t hf).2.1; simp only; omega⟩
      (X0.d k q ⟨t, by have := ((NF_delL l h1 i (by omega) (by omega)).2 t hf).2.2.1; omega⟩ x) := by
  unfold LdC
  split
  · rename_i ht; rw [hf] at ht; cases ht
  · rename_i t' ht
    rw [hf] at ht; cases ht
    rfl


theorem Ld_none (n q : Nat) (i : Fin (n + 2)) (k : Nat) (l : List Nat) (h : NF k l ∧ k + l.length = n + 1)
    (hf : fIdx i.1 l = none) (x : X0.obj k q) :
    Ld X0 n q i (LofI X0 q (⟨(k, l), h⟩ : LIdx (n + 1)) x) =
      LofI X0 q (n := n) ⟨(k, delL i.1 l), ((NF_delL l h.1 i.1 (by omega) (by omega)).1 hf).1,
      by have := ((NF_delL l h.1 i.1 (by omega) (by omega)).1 hf).2; have := h.2; simp only; omega⟩ x := by
  rw [Ld_of]; exact LdC_none X0 n q i.1 _ k l h.1 h.2 hf x

theorem Ld_some (n q : Nat) (i : Fin (n + 2)) (k : Nat) (l : List Nat) (h : NF (k + 1) l ∧ k + 1 + l.length = n + 1)
    (t : Nat) (hf : fIdx i.1 l = some t) (x : X0.obj (k + 1) q) :
    Ld X0 n q i (LofI X0 q (⟨(k + 1, l), h⟩ : LIdx (n + 1)) x) =
      LofI X0 q (n := n) ⟨(k, delL i.1 l), ((NF_delL l h.1 i.1 (by omega) (by omega)).2 t hf).1,
      by have := ((NF_delL l h.1 i.1 (by omega) (by omega)).2 t hf).2.1; have := h.2; simp only; omega⟩
      (X0.d k q ⟨t, by have := ((NF_delL l h.1 i.1 (by omega) (by omega)).2 t hf).2.2.1; omega⟩ x) := by
  rw [Ld_of]; exact LdC_some X0 n q i.1 _ k l h.1 h.2 t hf x

theorem Ld_some0 (n : Nat) (i : Fin (n + 2)) (l : List Nat) (h : NF 0 l ∧ 0 + l.length = n + 1)
    (t : Nat) (hf : fIdx i.1 l = some t) : False := by
  have := ((NF_delL l h.1 i.1 (by omega) (by omega)).2 t hf).2.2.2; omega

theorem LofI_congr2 {n q k : Nat} {l1 l2 : List Nat} (h1 : NF k l1 ∧ k + l1.length = n)
    (h2 : NF k l2 ∧ k + l2.length = n) (e : l1 = l2) (x y : X0.obj k q) (exy : x = y) :
    LofI X0 q (⟨(k, l1), h1⟩ : LIdx n) x = LofI X0 q (⟨(k, l2), h2⟩ : LIdx n) y := by
  subst e exy; rfl

theorem Ld_dv (n q : Nat) (i : Fin (n + 2)) (y : LObj X0 (n + 1) (q + 1)) :
    Ld X0 n q i (Ldv X0 (n + 1) q y) = Ldv X0 n q (Ld X0 n (q + 1) i y) := by
  have : (Ld X0 n q i).comp (Ldv X0 (n + 1) q) = (Ldv X0 n q).comp (Ld X0 n (q + 1) i) := by
    apply LObj_ext'
    rintro ⟨⟨k, l⟩, h⟩ x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, Ldv_of]
    rcases hf : fIdx i.1 l with _ | t
    · rw [Ld_none X0 n q i k l h hf, Ld_none X0 n (q + 1) i k l h hf, Ldv_of]
    · rcases k with _ | k
      · exact (Ld_some0 n i l h t hf).elim
      · rw [Ld_some X0 n q i k l h t hf, Ld_some X0 n (q + 1) i k l h t hf, Ldv_of, X0.d_dv]
  exact DFunLike.congr_fun this y

theorem Ld_s_eq (n q : Nat) (j : Fin (n + 1)) (y : LObj X0 n q) :
    Ld X0 n q ⟨j.1, by omega⟩ (Ls X0 n q j y) = y := by
  have : (Ld X0 n q ⟨j.1, by omega⟩).comp (Ls X0 n q j) = AddMonoidHom.id _ := by
    apply LObj_ext'
    rintro ⟨⟨k, l⟩, h⟩ x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, Ls_of]
    rw [Ld_none X0 n q ⟨j.1, by omega⟩ k _ _ (delL_insL_eq j.1 l).2]
    exact LofI_congr2 X0 _ _ (delL_insL_eq j.1 l).1 x x rfl
  exact DFunLike.congr_fun this y

theorem Ld_s_succ (n q : Nat) (j : Fin (n + 1)) (y : LObj X0 n q) :
    Ld X0 n q ⟨j.1 + 1, by omega⟩ (Ls X0 n q j y) = y := by
  have : (Ld X0 n q ⟨j.1 + 1, by omega⟩).comp (Ls X0 n q j) = AddMonoidHom.id _ := by
    apply LObj_ext'
    rintro ⟨⟨k, l⟩, h⟩ x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, Ls_of]
    rw [Ld_none X0 n q ⟨j.1 + 1, by omega⟩ k _ _ (delL_insL_succ j.1 l (SD_of_NF h.1)).2]
    exact LofI_congr2 X0 _ _ (delL_insL_succ j.1 l (SD_of_NF h.1)).1 x x rfl
  exact DFunLike.congr_fun this y

theorem Ld_s_lt (n q : Nat) (i : Fin (n + 3)) (j : Fin (n + 2)) (hij : i.1 < j.1) (y : LObj X0 (n + 1) q) :
    Ld X0 (n + 1) q i (Ls X0 (n + 1) q j y) = Ls X0 n q ⟨j.1 - 1, by omega⟩ (Ld X0 n q ⟨i.1, by omega⟩ y) := by
  have : (Ld X0 (n + 1) q i).comp (Ls X0 (n + 1) q j) =
      (Ls X0 n q ⟨j.1 - 1, by omega⟩).comp (Ld X0 n q ⟨i.1, by omega⟩) := by
    apply LObj_ext'
    rintro ⟨⟨k, l⟩, h⟩ x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, Ls_of]
    have hd := delL_insL_lt i.1 j.1 hij l (SD_of_NF h.1)
    rcases hf : fIdx i.1 l with _ | t
    · rw [Ld_none X0 (n + 1) q i k _ _ (hd.2.trans hf), Ld_none X0 n q ⟨i.1, by omega⟩ k l h hf, Ls_of]
      exact LofI_congr2 X0 _ _ hd.1 x x rfl
    · rcases k with _ | k
      · exact (Ld_some0 n ⟨i.1, by omega⟩ l h t hf).elim
      · rw [Ld_some X0 (n + 1) q i k _ _ t (hd.2.trans hf), Ld_some X0 n q ⟨i.1, by omega⟩ k l h t hf, Ls_of]
        exact LofI_congr2 X0 _ _ hd.1 _ _ rfl
  exact DFunLike.congr_fun this y

theorem Ld_s_gt (n q : Nat) (i : Fin (n + 3)) (j : Fin (n + 2)) (hij : j.1 + 1 < i.1) (y : LObj X0 (n + 1) q) :
    Ld X0 (n + 1) q i (Ls X0 (n + 1) q j y) = Ls X0 n q ⟨j.1, by omega⟩ (Ld X0 n q ⟨i.1 - 1, by omega⟩ y) := by
  have : (Ld X0 (n + 1) q i).comp (Ls X0 (n + 1) q j) =
      (Ls X0 n q ⟨j.1, by omega⟩).comp (Ld X0 n q ⟨i.1 - 1, by omega⟩) := by
    apply LObj_ext'
    rintro ⟨⟨k, l⟩, h⟩ x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, Ls_of]
    have hd := delL_insL_gt i.1 j.1 hij l
    rcases hf : fIdx (i.1 - 1) l with _ | t
    · rw [Ld_none X0 (n + 1) q i k _ _ (hd.2.trans hf), Ld_none X0 n q ⟨i.1 - 1, by omega⟩ k l h hf, Ls_of]
      exact LofI_congr2 X0 _ _ hd.1 x x rfl
    · rcases k with _ | k
      · exact (Ld_some0 n ⟨i.1 - 1, by omega⟩ l h t hf).elim
      · rw [Ld_some X0 (n + 1) q i k _ _ t (hd.2.trans hf), Ld_some X0 n q ⟨i.1 - 1, by omega⟩ k l h t hf, Ls_of]
        exact LofI_congr2 X0 _ _ hd.1 _ _ rfl
  exact DFunLike.congr_fun this y

theorem k_pos1 {k m i t : Nat} {l : List Nat} (h : NF k l ∧ k + l.length = m + 1) (hi : i ≤ m + 1)
    (hf : fIdx i l = some t) : 1 ≤ k :=
  ((NF_delL l h.1 i (by omega) (by omega)).2 t hf).2.2.2

theorem k_pos2n {k m i j b : Nat} {l : List Nat} (h : NF k l ∧ k + l.length = m + 2) (hj : j ≤ m + 2)
    (hi : i ≤ m + 1) (hA : fIdx j l = none) (hB : fIdx i (delL j l) = some b) : 1 ≤ k := by
  have := (NF_delL l h.1 j (by omega) (by omega)).1 hA
  exact k_pos1 (m := m) ⟨this.1, by omega⟩ hi hB

theorem k_pos2s {k m i j a b : Nat} {l : List Nat} (h : NF k l ∧ k + l.length = m + 2) (hj : j ≤ m + 2)
    (hi : i ≤ m + 1) (hA : fIdx j l = some a) (hB : fIdx i (delL j l) = some b) : 2 ≤ k := by
  have := (NF_delL l h.1 j (by omega) (by omega)).2 a hA
  have := k_pos1 (k := k - 1) (m := m) ⟨this.1, by omega⟩ hi hB
  omega

theorem Ld_d (n q : Nat) (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.1 < j.1) (y : LObj X0 (n + 2) q) :
    Ld X0 n q i (Ld X0 (n + 1) q j y) = Ld X0 n q ⟨j.1 - 1, by omega⟩ (Ld X0 (n + 1) q ⟨i.1, by omega⟩ y) := by
  have : (Ld X0 n q i).comp (Ld X0 (n + 1) q j) =
      (Ld X0 n q ⟨j.1 - 1, by omega⟩).comp (Ld X0 (n + 1) q ⟨i.1, by omega⟩) := by
    apply LObj_ext'
    rintro ⟨⟨k, l⟩, h⟩ x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    obtain ⟨hL, hR⟩ := dd_list l i.1 j.1 hij
    have hi := i.2
    have hj := j.2
    rcases hA : fIdx j.1 l with _ | a <;> rcases hB : fIdx i.1 (delL j.1 l) with _ | b <;>
      rw [hA, hB] at hR <;> simp only [RelF] at hR
    · rw [Ld_none X0 (n + 1) q j k l h hA, Ld_none X0 n q i k _ _ hB,
        Ld_none X0 (n + 1) q ⟨i.1, by omega⟩ k l h hR.1, Ld_none X0 n q ⟨j.1 - 1, by omega⟩ k _ _ hR.2]
      exact LofI_congr2 X0 _ _ hL x x rfl
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := k_pos2n (m := n) h (by omega) (by omega) hA hB; omega⟩
      rw [Ld_none X0 (n + 1) q j (k + 1) l h hA, Ld_some X0 n q i k _ _ b hB]
      rcases hR with ⟨hC, hD⟩ | ⟨hC, hD⟩
      · rw [Ld_some X0 (n + 1) q ⟨i.1, by omega⟩ k l h b hC, Ld_none X0 n q ⟨j.1 - 1, by omega⟩ k _ _ hD]
        exact LofI_congr2 X0 _ _ hL _ _ rfl
      · rw [Ld_none X0 (n + 1) q ⟨i.1, by omega⟩ (k + 1) l h hC, Ld_some X0 n q ⟨j.1 - 1, by omega⟩ k _ _ b hD]
        exact LofI_congr2 X0 _ _ hL _ _ rfl
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := k_pos1 (m := n + 1) h (by omega) hA; omega⟩
      rw [Ld_some X0 (n + 1) q j k l h a hA, Ld_none X0 n q i k _ _ hB]
      rcases hR with ⟨hC, hD⟩ | ⟨hC, hD⟩
      · rw [Ld_some X0 (n + 1) q ⟨i.1, by omega⟩ k l h a hC, Ld_none X0 n q ⟨j.1 - 1, by omega⟩ k _ _ hD]
        exact LofI_congr2 X0 _ _ hL _ _ rfl
      · rw [Ld_none X0 (n + 1) q ⟨i.1, by omega⟩ (k + 1) l h hC, Ld_some X0 n q ⟨j.1 - 1, by omega⟩ k _ _ a hD]
        exact LofI_congr2 X0 _ _ hL _ _ rfl
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by have := k_pos2s (m := n) h (by omega) (by omega) hA hB; omega⟩
      rw [Ld_some X0 (n + 1) q j (k + 1) l h a hA, Ld_some X0 n q i k _ _ b hB]
      split_ifs at hR with hba
      · rw [Ld_some X0 (n + 1) q ⟨i.1, by omega⟩ (k + 1) l h b hR.1, Ld_some X0 n q ⟨j.1 - 1, by omega⟩ k _ _ _ hR.2]
        exact LofI_congr2 X0 _ _ hL _ _ (X0.d_d k q _ _ hba x)
      · rw [Ld_some X0 (n + 1) q ⟨i.1, by omega⟩ (k + 1) l h _ hR.1, Ld_some X0 n q ⟨j.1 - 1, by omega⟩ k _ _ _ hR.2]
        refine LofI_congr2 X0 _ _ hL _ _ ?_
        have hb : b ≤ k + 1 := by
          have h2 : k + 2 + l.length = n + 2 := h.2
          have h3 := (NF_delL l h.1 j.1 (by omega) (by omega)).2 a hA
          exact ((NF_delL (delL j.1 l) h3.1 i.1 (by simp only at h3; omega) (by simp only at h3; omega)).2 b hB).2.2.1
        have e := X0.d_d k q ⟨a, by omega⟩ ⟨b + 1, by omega⟩ (by simp only; omega) x
        simp only [Nat.add_sub_cancel] at e
        exact e.symm
  exact DFunLike.congr_fun this y

theorem LObj_extM {n q : Nat} {M : Type} [AddCommGroup M] (f g : LObj X0 n q →+ M)
    (h : ∀ i x, f (LofI X0 q i x) = g (LofI X0 q i x)) : f = g :=
  DirectSum.addHom_ext h

abbrev Lmod : SimplicialCh where
  obj := LObj X0
  inst := instACGLObj X0
  dv := Ldv X0
  dv_sq := Ldv_sq X0
  d := Ld X0
  d_dv := Ld_dv X0
  d_d := Ld_d X0
  s := Ls X0
  s_dv := Ls_dv X0
  s_s := Ls_s X0
  d_s_lt := Ld_s_lt X0
  d_s_eq := Ld_s_eq X0
  d_s_succ := Ld_s_succ X0
  d_s_gt := Ld_s_gt X0

abbrev idx0 (n : Nat) : LIdx n := ⟨(n, []), trivial, by simp⟩

def Leta : SemisimplicialChHom X0 (Lmod X0).toSemisimplicialCh where
  toFun p q := LofI X0 q (idx0 p)
  comm_dv p q x := (Ldv_of X0 p q (idx0 p) x).symm
  comm_d p q i x := (Ld_some X0 p q i p [] (idx0 (p + 1)).2 i.1 rfl x).symm

theorem L_gen (q k : Nat) (l : List Nat) : ∀ (n : Nat) (h : NF k l ∧ k + l.length = n) (x : X0.obj k q),
    LofI X0 q (⟨(k, l), h⟩ : LIdx n) x = Zdeg (Lmod X0) q k l n (LofI X0 q (idx0 k) x) := by
  induction l with
  | nil =>
    intro n h x
    have e : n = k := by have := h.2; simp at this; omega
    subst e
    rw [Zdeg_nil]
  | cons j l ih =>
    intro n h x
    have h1 : NF k (j :: l) := h.1
    obtain ⟨hj, hhl, hnf⟩ := h1
    have h2 : k + (l.length + 1) = n := h.2
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Zdeg_cons (Lmod X0) q k j n' l (by omega), ← ih n' ⟨hnf, by omega⟩ x]
    change _ = Ls X0 n' q ⟨j, by omega⟩ _
    rw [Ls_of]
    exact LofI_congr2 X0 _ _ (insL_of_HL j l hhl).symm x x rfl

theorem Zdeg_map {Y Z : SimplicialCh} (F : SimplicialChHom Y Z) (q k : Nat) (l : List Nat) :
    ∀ (n : Nat) (y : Y.obj k q), F.toFun n q (Zdeg Y q k l n y) = Zdeg Z q k l n (F.toFun k q y) := by
  induction l with
  | nil =>
    intro n y
    by_cases h : k = n
    · subst h; rw [Zdeg_nil, Zdeg_nil]
    · simp only [Zdeg, dif_neg h, AddMonoidHom.zero_apply, map_zero]
  | cons j l ih =>
    intro n y
    cases n with
    | zero => simp only [Zdeg, AddMonoidHom.zero_apply, map_zero]
    | succ n =>
      by_cases h : j ≤ n
      · rw [Zdeg_cons Y q k j n l h, Zdeg_cons Z q k j n l h, ← ih n y]
        exact F.comm_s n q ⟨j, by omega⟩ _
      · simp only [Zdeg, dif_neg h, AddMonoidHom.zero_apply, map_zero]

variable {X0} in
def LextF (Z : SimplicialCh) (g : SemisimplicialChHom X0 Z.toSemisimplicialCh) (p q : Nat) :
    LObj X0 p q →+ Z.obj p q :=
  DirectSum.toAddMonoid fun ix : LIdx p => (Zdeg Z q ix.1.1 ix.1.2 p).comp (g.toFun ix.1.1 q)

variable {X0} in
theorem LextF_of (Z : SimplicialCh) (g : SemisimplicialChHom X0 Z.toSemisimplicialCh) (p q : Nat)
    (ix : LIdx p) (x : X0.obj ix.1.1 q) :
    LextF Z g p q (LofI X0 q ix x) = Zdeg Z q ix.1.1 ix.1.2 p (g.toFun ix.1.1 q x) :=
  DirectSum.toAddMonoid_of _ _ _

variable {X0} in
def Lext (Z : SimplicialCh) (g : SemisimplicialChHom X0 Z.toSemisimplicialCh) : SimplicialChHom (Lmod X0) Z where
  toFun := LextF Z g
  comm_dv p q y := by
    have : (LextF Z g p q).comp (Ldv X0 p q) = (Z.dv p q).comp (LextF Z g p (q + 1)) := by
      apply LObj_extM
      rintro ⟨⟨k, l⟩, h⟩ x
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, Ldv_of, LextF_of, LextF_of, g.comm_dv, Zdeg_dv]
    exact DFunLike.congr_fun this y
  comm_d p q i y := by
    have : (LextF Z g p q).comp (Ld X0 p q i) = (Z.d p q i).comp (LextF Z g (p + 1) q) := by
      apply LObj_extM
      rintro ⟨⟨k, l⟩, h⟩ x
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, LextF_of]
      have hi := i.2
      rcases hf : fIdx i.1 l with _ | t
      · rw [Ld_none X0 p q i k l h hf, LextF_of]
        exact ((Zdeg_face Z q l k h.1 p h.2 i.1 (by omega) _).1 hf).symm
      · rcases k with _ | k
        · exact (Ld_some0 p i l h t hf).elim
        · rw [Ld_some X0 p q i k l h t hf, LextF_of]
          have h2 : k + 1 + l.length = p + 1 := h.2
          have ht := ((NF_delL l h.1 i.1 (by omega) (by omega)).2 t hf).2.2.1
          rw [((Zdeg_face Z q l (k + 1) h.1 p h.2 i.1 (by omega) _).2 t k rfl ht hf)]
          simp only [castO_rfl]
          rw [g.comm_d]
    exact DFunLike.congr_fun this y
  comm_s p q j y := by
    have : (LextF Z g (p + 1) q).comp (Ls X0 p q j) = (Z.s p q j).comp (LextF Z g p q) := by
      apply LObj_extM
      rintro ⟨⟨k, l⟩, h⟩ x
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, Ls_of, LextF_of, LextF_of]
      exact (Zdeg_ins Z q k l h.1 p h.2 j.1 (by omega) _).symm
    exact DFunLike.congr_fun this y

theorem Lmod_isLan : IsLeftKanExtension X0 (Lmod X0) (Leta X0) := by
  intro Z g
  refine ⟨Lext Z g, fun p q x => ?_, fun f' hf' p q y => ?_⟩
  · change LextF Z g p q (LofI X0 q (idx0 p) x) = _
    rw [LextF_of]; exact Zdeg_nil Z q p _
  · have : f'.toFun p q = LextF Z g p q := by
      apply LObj_extM
      rintro ⟨⟨k, l⟩, h⟩ x
      rw [LextF_of, L_gen X0 q k l p h x]
      have e := Zdeg_map f' q k l p (LofI X0 q (idx0 k) x)
      rw [e]
      exact congrArg _ (hf' k q x)
    exact DFunLike.congr_fun this y

def castX (q : Nat) {a b : Nat} (h : a = b) : X0.obj a q →+ X0.obj b q := h ▸ AddMonoidHom.id _

def rhoC (n q : Nat) (ix : LIdx n) : X0.obj ix.1.1 q →+ X0.obj n q :=
  if h : ix.1.2 = [] then castX X0 q (show ix.1.1 = n by have := ix.2.2; rw [h] at this; simpa using this) else 0

def rhoF (n q : Nat) : LObj X0 n q →+ X0.obj n q := DirectSum.toAddMonoid (rhoC X0 n q)

theorem rhoF_of (n q : Nat) (ix : LIdx n) (x : X0.obj ix.1.1 q) : rhoF X0 n q (LofI X0 q ix x) = rhoC X0 n q ix x :=
  DirectSum.toAddMonoid_of _ _ _

theorem rho_nil (n q : Nat) (h : NF n [] ∧ n + [].length = n) (x : X0.obj n q) :
    rhoF X0 n q (LofI X0 q (⟨(n, []), h⟩ : LIdx n) x) = x := by
  rw [rhoF_of]; simp only [rhoC, dif_pos rfl]; rfl

theorem rho_ne (n q k : Nat) (l : List Nat) (hl : l ≠ []) (h : NF k l ∧ k + l.length = n) (x : X0.obj k q) :
    rhoF X0 n q (LofI X0 q (⟨(k, l), h⟩ : LIdx n) x) = 0 := by
  rw [rhoF_of]; simp only [rhoC, dif_neg hl, AddMonoidHom.zero_apply]

theorem delL_length (i : Nat) (l : List Nat) : l.length ≤ (delL i l).length + 1 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    simp only [delL]
    split_ifs <;> simp only [List.length_cons] <;> first | omega | (have := ih i; omega) | (have := ih (i - 1); omega)

theorem rho_Ld_ne (n q : Nat) (i : Fin (n + 2)) (k : Nat) (l : List Nat) (h : NF k l ∧ k + l.length = n + 1)
    (hne : delL i.1 l ≠ []) (x : X0.obj k q) :
    rhoF X0 n q (Ld X0 n q i (LofI X0 q (⟨(k, l), h⟩ : LIdx (n + 1)) x)) = 0 := by
  rcases hf : fIdx i.1 l with _ | t
  · rw [Ld_none X0 n q i k l h hf, rho_ne X0 n q k _ hne]
  · rcases k with _ | k
    · exact (Ld_some0 n i l h t hf).elim
    · rw [Ld_some X0 n q i k l h t hf, rho_ne X0 n q k _ hne]

theorem rho_dh_gen (p q : Nat) (k : Nat) (l : List Nat) (h : NF k l ∧ k + l.length = p + 1) (x : X0.obj k q) :
    rhoF X0 p q (∑ i : Fin (p + 2), altSign i.1 • Ld X0 p q i (LofI X0 q (⟨(k, l), h⟩ : LIdx (p + 1)) x)) =
      ∑ i : Fin (p + 2), altSign i.1 • X0.d p q i (rhoF X0 (p + 1) q (LofI X0 q (⟨(k, l), h⟩ : LIdx (p + 1)) x)) := by
  rw [map_sum]
  rcases l with _ | ⟨j, _ | ⟨j2, l⟩⟩
  · have e : k = p + 1 := by have := h.2; simpa using this
    subst e
    rw [rho_nil]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, Ld_some X0 p q i p [] h i.1 rfl x]
    exact congrArg _ (rho_nil X0 p q _ _)
  · have e : k = p := by have := h.2; simp at this; omega
    subst e
    have hj : j ≤ k := by have := h.1.1; simpa using this
    rw [rho_ne X0 (k + 1) q k [j] (by simp) h x]
    simp only [map_zero, smul_zero, Finset.sum_const_zero]
    have hval : ∀ i : Fin (k + 2), i.1 = j ∨ i.1 = j + 1 →
        rhoF X0 k q (Ld X0 k q i (LofI X0 q (⟨(k, [j]), h⟩ : LIdx (k + 1)) x)) = x := by
      intro i hi
      have hf : fIdx i.1 [j] = none := fIdx_mid [] (by omega) (by omega)
      rw [Ld_none X0 k q i k [j] h hf]
      have e2 : delL i.1 [j] = [] := delL_mid [] (by omega) (by omega)
      rw [LofI_congr2 X0 (n := k) (k := k) _ (show NF k [] ∧ k + ([] : List Nat).length = k from ⟨trivial, by simp⟩) e2 x x rfl, rho_nil]
    rw [Finset.sum_eq_add (⟨j, by omega⟩ : Fin (k + 2)) (⟨j + 1, by omega⟩ : Fin (k + 2))
      (by simp [Fin.ext_iff])]
    · rw [map_zsmul, map_zsmul, hval _ (Or.inl rfl), hval _ (Or.inr rfl), altSign_succ, neg_smul, add_neg_cancel]
    · intro c _ hc
      rw [map_zsmul, rho_Ld_ne X0 k q c k [j] h ?_ x, smul_zero]
      have h1 : c.1 ≠ j := fun e => hc.1 (Fin.ext e)
      have h2 : c.1 ≠ j + 1 := fun e => hc.2 (Fin.ext e)
      rcases Nat.lt_or_ge c.1 j with h3 | h3
      · rw [delL_lt [] h3]; simp
      · rw [delL_gt [] (by omega)]; simp
    · intro hc; exact absurd (Finset.mem_univ _) hc
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · rw [rho_ne X0 (p + 1) q k _ (by simp) h x]
    simp only [map_zero, smul_zero, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_zsmul, rho_Ld_ne X0 p q i k _ h ?_ x, smul_zero]
    intro e
    have := delL_length i.1 (j :: j2 :: l)
    rw [e] at this; simp at this

def rhoHom : BicomplexHom (unnormBicomplex (Lmod X0).toSemisimplicialCh) (unnormBicomplex X0) where
  toFun := rhoF X0
  comm_dv p q y := by
    change rhoF X0 p q (Ldv X0 p q y) = X0.dv p q (rhoF X0 p (q + 1) y)
    have : (rhoF X0 p q).comp (Ldv X0 p q) = (X0.dv p q).comp (rhoF X0 p (q + 1)) := by
      apply LObj_extM
      rintro ⟨⟨k, l⟩, h⟩ x
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, Ldv_of]
      rcases l with _ | ⟨j, l⟩
      · have e : k = p := by have := h.2; simpa using this
        subst e
        rw [rho_nil, rho_nil]
      · rw [rho_ne X0 p q k _ (by simp), rho_ne X0 p (q + 1) k _ (by simp), map_zero]
    exact DFunLike.congr_fun this y
  comm_dh p q y := by
    have : (rhoF X0 p q).comp (unnormDh (Lmod X0).toSemisimplicialCh p q) =
        (unnormDh X0 p q).comp (rhoF X0 (p + 1) q) := by
      apply LObj_extM
      rintro ⟨⟨k, l⟩, h⟩ x
      exact rho_dh_gen X0 p q k l h x
    exact DFunLike.congr_fun this y

theorem rho_s_gen (p q : Nat) (j : Fin (p + 1)) (z : LObj X0 p q) : rhoF X0 (p + 1) q (Ls X0 p q j z) = 0 := by
  have : (rhoF X0 (p + 1) q).comp (Ls X0 p q j) = 0 := by
    apply LObj_extM
    rintro ⟨⟨k, l⟩, h⟩ x
    rw [AddMonoidHom.comp_apply, Ls_of, rho_ne X0 _ q k _ (by intro e; have := length_insL j.1 l; rw [e] at this; simp at this),
      AddMonoidHom.zero_apply]
  exact DFunLike.congr_fun this z

theorem L0_gen (q : Nat) (y : LObj X0 0 q) : y = LofI X0 q (idx0 0) (rhoF X0 0 q y) := by
  have : AddMonoidHom.id (LObj X0 0 q) = (LofI X0 q (idx0 0)).comp (rhoF X0 0 q) := by
    apply LObj_ext'
    rintro ⟨⟨k, l⟩, h⟩ x
    rw [AddMonoidHom.id_apply, AddMonoidHom.comp_apply]
    rcases l with _ | ⟨j, l⟩
    · have e : k = 0 := by have := h.2; simpa using this
      subst e
      rw [rho_nil]
    · exfalso; have := h.2; simp at this
  exact DFunLike.congr_fun this y

theorem Lgen_succ (m q : Nat) (y : LObj X0 (m + 1) q) :
    Qm (Lmod X0) (m + 1) (m + 1) q y =
      Qm (Lmod X0) (m + 1) (m + 1) q (LofI X0 q (idx0 (m + 1)) (rhoF X0 (m + 1) q y)) := by
  have : Qm (Lmod X0) (m + 1) (m + 1) q =
      (Qm (Lmod X0) (m + 1) (m + 1) q).comp ((LofI X0 q (idx0 (m + 1))).comp (rhoF X0 (m + 1) q)) := by
    apply LObj_ext'
    rintro ⟨⟨k, l⟩, h⟩ x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    rcases l with _ | ⟨j, l⟩
    · have e : k = m + 1 := by have := h.2; simpa using this
      subst e
      rw [rho_nil]
    · rw [rho_ne X0 _ q k _ (by simp), map_zero, map_zero]
      have h1 : NF k (j :: l) := h.1
      obtain ⟨hj, hhl, hnf⟩ := h1
      have h2 : k + (l.length + 1) = m + 1 := h.2
      have e : LofI X0 q (⟨(k, j :: l), h⟩ : LIdx (m + 1)) x =
          Ls X0 m q ⟨j, by omega⟩ (LofI X0 q (⟨(k, l), hnf, by simp only; omega⟩ : LIdx m) x) := by
        rw [Ls_of]; exact LofI_congr2 X0 _ _ (insL_of_HL j l hhl).symm x x rfl
      rw [e]
      exact Qm_s (Lmod X0) m q ⟨j, by omega⟩ _
  exact DFunLike.congr_fun this y


end LdCLem

def theModel (X : SimplicialCh) : LanModel X where
  L := Lmod X.toSemisimplicialCh
  eta := Leta X.toSemisimplicialCh
  isLan := Lmod_isLan X.toSemisimplicialCh
  rho := rhoHom X.toSemisimplicialCh
  rho_eta p q x := rho_nil X.toSemisimplicialCh p q _ x
  rho_s p q j z := rho_s_gen X.toSemisimplicialCh p q j z
  rho_inj p q y hy := by
    cases p with
    | zero =>
      change rhoF X.toSemisimplicialCh 0 q y = 0 at hy
      change (y : LObj X.toSemisimplicialCh 0 q) = 0
      rw [L0_gen X.toSemisimplicialCh q y, hy, map_zero]; rfl
    | succ m =>
      change rhoF X.toSemisimplicialCh (m + 1) q y.1 = 0 at hy
      apply Subtype.ext
      change y.1 = 0
      have hfix := Qm_fix (Lmod X.toSemisimplicialCh) (m + 1) m q y.1 (fun i hi => y.2 ⟨i.1, by omega⟩)
      rw [← hfix, Lgen_succ, hy, map_zero, map_zero]

end OMA.S_mo_419193

open OMA.S_mo_419193 in
theorem OMA.solution : type_of% @OMA.S_mo_419193.main :=
  ⟨fun X => ⟨_, _, (theModel X).isLan⟩,
   fun X Y eta eps hK hid => ⟨unnorm_isBicomplex _, norm_isBicomplex _,
     fun r p q hr => ⟨_, specMap_induced _ r p q, eps_bij (theModel X) Y eta eps hK hid r p q hr⟩,
     fun r p q hr => ⟨_, specMap_induced _ r p q, normIncl_bij X r p q hr⟩⟩,
   part3, part4⟩


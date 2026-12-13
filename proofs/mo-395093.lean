import OMAStatements.S_mo_395093
import Mathlib
-- Credit: @pankajarm

namespace OMA.X224W4B
open OMA.S_mo_395093

instance grpMul (G : Grp) : Mul G.carrier := ⟨G.mul⟩
instance grpOne (G : Grp) : One G.carrier := ⟨G.one⟩
instance grpInv (G : Grp) : Inv G.carrier := ⟨G.inv⟩

instance grpInst (G : Grp) : Group G.carrier :=
  Group.ofLeftAxioms G.mul_assoc G.one_mul G.mul_left_inv

theorem g_mul (G : Grp) (a b : G.carrier) : G.mul a b = a * b := rfl
theorem g_one (G : Grp) : G.one = 1 := rfl
theorem g_inv (G : Grp) (a : G.carrier) : G.inv a = a⁻¹ := rfl

def homToMonoidHom {A B : Grp} (f : GrpHom A B) : A.carrier →* B.carrier :=
  MonoidHom.mk' f.toFun f.map_mul

theorem hom_one {A B : Grp} (f : GrpHom A B) : f.toFun 1 = 1 :=
  (homToMonoidHom f).map_one

theorem hom_inv {A B : Grp} (f : GrpHom A B) (a : A.carrier) : f.toFun a⁻¹ = (f.toFun a)⁻¹ :=
  (homToMonoidHom f).map_inv a

theorem hom_mul {A B : Grp} (f : GrpHom A B) (a b : A.carrier) :
    f.toFun (a * b) = f.toFun a * f.toFun b := f.map_mul a b

theorem part1 (M : CrossedModule) :
      (∀ f₁ f₂ g₁ g₂ : TwoMor M, f₁.tgt = f₂.src → g₁.tgt = g₂.src →
        (TwoMor.hcomp f₁ g₁).tgt = (TwoMor.hcomp f₂ g₂).src ∧
        TwoMor.hcomp (TwoMor.vcomp f₂ f₁) (TwoMor.vcomp g₂ g₁) =
          TwoMor.vcomp (TwoMor.hcomp f₂ g₂) (TwoMor.hcomp f₁ g₁)) ∧
      (∀ h₁ h₂ : M.H.carrier, M.bd.toFun h₁ = M.G.one →
        M.H.mul h₁ h₂ = M.H.mul h₂ h₁) ∧
      (∀ g : M.G.carrier, ∀ h : M.H.carrier,
        ∃ h' : M.H.carrier,
          M.bd.toFun h' = M.G.mul (M.G.mul g (M.bd.toFun h)) (M.G.inv g)) := by
  have act_hom : ∀ g h₁ h₂, M.act g (h₁ * h₂) = M.act g h₁ * M.act g h₂ := M.act_hom
  have equiv : ∀ g h, M.bd.toFun (M.act g h) = g * M.bd.toFun h * g⁻¹ := M.equivariant
  have peif : ∀ h₁ h₂, M.act (M.bd.toFun h₁) h₂ = h₁ * h₂ * h₁⁻¹ := M.peiffer
  have act_mul : ∀ g₁ g₂ h, M.act (g₁ * g₂) h = M.act g₁ (M.act g₂ h) := M.act_mul
  have act_one : ∀ h, M.act 1 h = h := M.act_one
  refine ⟨?_, ?_, ?_⟩
  · intro f₁ f₂ g₁ g₂ hf hg
    simp only [TwoMor.tgt, TwoMor.hcomp, TwoMor.vcomp, g_mul] at hf hg ⊢
    constructor
    · rw [hom_mul, equiv, ← hf, ← hg]; group
    · rw [← hf]
      congr 1
      rw [act_mul, peif, act_hom]; group
  · intro h₁ h₂ hh
    have := peif h₁ h₂
    rw [hh, g_one, act_one] at this
    simp only [g_mul]
    calc h₁ * h₂ = h₁ * h₂ * h₁⁻¹ * h₁ := by group
      _ = h₂ * h₁ := by rw [← this]
  · intro g h
    exact ⟨M.act g h, equiv g h⟩

def conjCM (G : Grp) : CrossedModule where
  H := G
  G := G
  bd := ⟨fun x => x, fun _ _ => rfl⟩
  act g h := G.mul (G.mul g h) (G.inv g)
  act_one h := by simp only [g_mul, g_one, g_inv]; group
  act_mul g₁ g₂ h := by simp only [g_mul, g_inv]; group
  act_hom g h₁ h₂ := by simp only [g_mul, g_inv]; group
  equivariant g h := rfl
  peiffer h₁ h₂ := rfl

theorem perm_ext {n : Nat} (p q : Perm n) (h : ∀ x, p.toFun x = q.toFun x) : p = q := by
  have hi : ∀ y, p.invFun y = q.invFun y := by
    intro y
    have := p.left_inv (q.invFun y)
    rw [h, q.right_inv] at this
    exact this
  cases p; cases q
  simp only at h hi
  have e1 : ∀ x, _ := h
  congr
  · exact funext h
  · exact funext hi

theorem adj_val (n i : Nat) (x : Fin n) : ((adjTrans n i).toFun x).val =
    if x.val = i ∧ i + 1 < n then i + 1 else if x.val = i + 1 ∧ i + 1 < n then i else x.val := by
  unfold adjTrans
  dsimp only
  split_ifs <;> rfl

theorem comp_val {n : Nat} (p q : Perm n) (x : Fin n) :
    (Perm.comp p q).toFun x = p.toFun (q.toFun x) := rfl

def pinv {n : Nat} (p : Perm n) : Perm n := ⟨p.invFun, p.toFun, p.right_inv, p.left_inv⟩

theorem part2 :
    ((∀ G : Grp, ∃ M : CrossedModule, M.H = G) ∧
      (∀ n : Nat, ∃ inv : Perm n → Perm n,
        (∀ p q r : Perm n, Perm.comp (Perm.comp p q) r = Perm.comp p (Perm.comp q r)) ∧
        (∀ p : Perm n, Perm.comp (Perm.id n) p = p) ∧
        (∀ p : Perm n, Perm.comp (inv p) p = Perm.id n)) ∧
      (∀ n i : Nat, Perm.comp (adjTrans n i) (adjTrans n i) = Perm.id n) ∧
      (∀ n i j : Nat, i + 2 ≤ j ∨ j + 2 ≤ i →
        Perm.comp (adjTrans n i) (adjTrans n j) = Perm.comp (adjTrans n j) (adjTrans n i)) ∧
      (∀ n i : Nat, i + 2 < n →
        Perm.comp (Perm.comp (adjTrans n i) (adjTrans n (i + 1))) (adjTrans n i) =
          Perm.comp (Perm.comp (adjTrans n (i + 1)) (adjTrans n i)) (adjTrans n (i + 1)))) := by
  refine ⟨fun G => ⟨conjCM G, rfl⟩, fun n => ⟨pinv, fun _ _ _ => rfl, fun _ => rfl, ?_⟩,
    ?_, ?_, ?_⟩
  · intro p
    apply perm_ext
    intro x
    exact p.left_inv x
  · intro n i
    apply perm_ext
    intro x
    apply Fin.ext
    rw [comp_val, adj_val, adj_val]
    show _ = x.val
    split_ifs <;> omega
  · intro n i j hij
    apply perm_ext
    intro x
    apply Fin.ext
    rw [comp_val, comp_val, adj_val, adj_val, adj_val, adj_val]
    split_ifs <;> omega
  · intro n i hi
    apply perm_ext
    intro x
    apply Fin.ext
    rcases (by omega : x.val = i ∨ x.val = i + 1 ∨ x.val = i + 2 ∨
      (x.val ≠ i ∧ x.val ≠ i + 1 ∧ x.val ≠ i + 2)) with hx | hx | hx | ⟨h1, h2, h3⟩
    · simp [comp_val, adj_val, hx, (by omega : i + 1 < n), (by omega : i + 1 + 1 < n)] <;> (try split_ifs) <;> omega
    · simp [comp_val, adj_val, hx, (by omega : i + 1 < n), (by omega : i + 1 + 1 < n)] <;> (try split_ifs) <;> omega
    · simp [comp_val, adj_val, hx, (by omega : i + 1 < n), (by omega : i + 1 + 1 < n)] <;> (try split_ifs) <;> omega
    · simp [comp_val, adj_val, h1, h2, h3, (by omega : i + 1 < n),
        (by omega : i + 1 + 1 < n)] <;> (try split_ifs) <;> omega

theorem eval_append (n : Nat) (u v : List Nat) :
    evalWord n (u ++ v) = Perm.comp (evalWord n v) (evalWord n u) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    show Perm.comp (evalWord n (u ++ v)) (adjTrans n i) = _
    rw [ih]; rfl

theorem step_eval (n : Nat) (w₁ w₂ : List Nat) (h : Braid2Step n w₁ w₂) :
    evalWord n w₁ = evalWord n w₂ := by
  have P := part2
  cases h with
  | r3 u v i hi =>
    rw [eval_append, eval_append, eval_append, eval_append]
    congr 2
    exact P.2.2.2.2 n i hi
  | far u v i j hfar =>
    rw [eval_append, eval_append, eval_append, eval_append]
    congr 2
    exact (P.2.2.2.1 n i j hfar).symm

theorem path_eval (n : Nat) (w₁ w₂ : List Nat) (h : Braid2Path n w₁ w₂) :
    evalWord n w₁ = evalWord n w₂ := by
  induction h with
  | refl w => rfl
  | step hs _ ih => exact (step_eval n _ _ hs).trans ih

theorem r3' {n : Nat} (u v : List Nat) (i : Nat) (hi : i + 2 < n) {w₁ w₂ : List Nat}
    (h1 : w₁ = u ++ [i, i + 1, i] ++ v) (h2 : w₂ = u ++ [i + 1, i, i + 1] ++ v) :
    Braid2Step n w₁ w₂ := by
  subst h1 h2; exact Braid2Step.r3 u v i hi

theorem far' {n : Nat} (u v : List Nat) (i j : Nat) (hfar : i + 2 ≤ j ∨ j + 2 ≤ i)
    {w₁ w₂ : List Nat}
    (h1 : w₁ = u ++ [i, j] ++ v) (h2 : w₂ = u ++ [j, i] ++ v) :
    Braid2Step n w₁ w₂ := by
  subst h1 h2; exact Braid2Step.far u v i j hfar

theorem pathA : Braid2Path 4 [1, 0, 1, 2, 1, 0] [2, 1, 2, 0, 1, 2] :=
  .step (r3' [1, 0] [0] 1 (by norm_num) rfl rfl) <|
  .step (far' [1] [1, 2, 0] 0 2 (by norm_num) rfl rfl) <|
  .step (far' [1, 2, 0, 1] [] 2 0 (by norm_num) rfl rfl) <|
  .step (r3' [1, 2] [2] 0 (by norm_num) rfl rfl) <|
  .step (r3' [] [0, 1, 2] 1 (by norm_num) rfl rfl) <| .refl _

theorem part3 :
    ((∀ n : Nat, ∀ w₁ w₂ : List Nat, Braid2Path n w₁ w₂ → evalWord n w₁ = evalWord n w₂) ∧
      (∃ wA wB : List Nat, wA ≠ wB ∧
        Braid2Step 4 [0, 1, 0, 2, 1, 0] wA ∧ Braid2Path 4 wA [2, 1, 2, 0, 1, 2] ∧
        Braid2Step 4 [0, 1, 0, 2, 1, 0] wB ∧ Braid2Path 4 wB [2, 1, 2, 0, 1, 2])) := by
  refine ⟨path_eval, [1, 0, 1, 2, 1, 0], [0, 1, 2, 0, 1, 0], by decide,
    r3' [] [2, 1, 0] 0 (by norm_num) rfl rfl, pathA,
    far' [0, 1] [1, 0] 0 2 (by norm_num) rfl rfl, ?_⟩
  exact .step (far' [0, 1] [1, 0] 2 0 (by norm_num) rfl rfl) <|
    .step (r3' [] [2, 1, 0] 0 (by norm_num) rfl rfl) pathA

def Tshift (p : Int × Int × Int) : Int × Int × Int := (p.1 + 1, p.2.1, p.2.2)
def Tunshift (p : Int × Int × Int) : Int × Int × Int := (p.1 - 1, p.2.1, p.2.2)
def Tneg (p : Int × Int × Int) : Int × Int × Int := (-p.1, p.2.1, p.2.2)

theorem part4 :
    ((∃ T Tinv : Int × Int × Int → Int × Int × Int,
        SatisfiesZTE T ∧
        (∀ p, Tinv (T p) = p) ∧ (∀ p, T (Tinv p) = p) ∧
        (∃ p, T p ≠ p) ∧ (∃ p, T (T p) ≠ p)) ∧
      (∃ T : Int × Int × Int → Int × Int × Int,
        SatisfiesZTE T ∧ (∀ p, T (T p) = p) ∧ (∃ p, T p ≠ p))) := by
  refine ⟨⟨Tshift, Tunshift, ?_, ?_, ?_, ⟨(0, 0, 0), ?_⟩, ⟨(0, 0, 0), ?_⟩⟩,
    ⟨Tneg, ?_, ?_, ⟨(1, 0, 0), ?_⟩⟩⟩
  · rintro ⟨x1, x2, x3, x4, x5, x6⟩
    simp only [apply123, apply145, apply246, apply356, Tshift]
  · rintro ⟨a, b, c⟩; simp [Tshift, Tunshift]
  · rintro ⟨a, b, c⟩; simp [Tshift, Tunshift]
  · simp [Tshift]
  · simp [Tshift]
  · rintro ⟨x1, x2, x3, x4, x5, x6⟩
    simp only [apply123, apply145, apply246, apply356, Tneg]
  · rintro ⟨a, b, c⟩; simp [Tneg]
  · simp [Tneg]

end OMA.X224W4B

open OMA.X224W4B in
theorem OMA.solution : type_of% @OMA.S_mo_395093.main :=
  ⟨part1, part2, part3, part4⟩

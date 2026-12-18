import OMAStatements.S_mo_288559

namespace OMA.S_mo_288559_Proof

open OMA.S_mo_288559

private lemma map_nsmul {G H : AbGroup} (f : AbHom G H) (x : G.carrier) :
    ∀ n : Nat, f.toFun (nsmul G n x) = nsmul H n (f.toFun x)
  | 0 => f.map_zero
  | n + 1 => by
    simp only [nsmul, f.map_add, map_nsmul f x n]

private lemma nsmul_add_right (G : AbGroup) (x y : G.carrier) :
    ∀ n : Nat, nsmul G n (G.add x y) = G.add (nsmul G n x) (nsmul G n y)
  | 0 => (G.add_zero G.zero).symm
  | n + 1 => by
    simp only [nsmul, nsmul_add_right G x y n]
    rw [G.add_assoc x y, ← G.add_assoc y (nsmul G n x), G.add_comm y (nsmul G n x),
        G.add_assoc (nsmul G n x) y, ← G.add_assoc x (nsmul G n x)]

private lemma nsmul_add_left (G : AbGroup) (x : G.carrier) (n : Nat) :
    ∀ m : Nat, nsmul G (m + n) x = G.add (nsmul G m x) (nsmul G n x)
  | 0 => by simp only [Nat.zero_add, nsmul, G.zero_add]
  | m + 1 => by
    rw [Nat.succ_add]
    simp only [nsmul, nsmul_add_left G x n m, G.add_assoc]

private lemma nsmul_mul (G : AbGroup) (N : Nat) (x : G.carrier) :
    ∀ k : Nat, nsmul G k (nsmul G N x) = nsmul G (k * N) x
  | 0 => by simp only [Nat.zero_mul, nsmul]
  | k + 1 => by
    simp only [nsmul, nsmul_mul G N x k, Nat.succ_mul, nsmul_add_left, G.add_comm]

private lemma part1 (C : CoarseModuliPic) (N : Nat) (hN : HasUniformStabBound C N)
    (L : C.PicStack.carrier) :
    ∃ L_M : C.PicM.carrier, C.pullback.toFun L_M = nsmul C.PicStack N L ∧
      ∀ L_M' : C.PicM.carrier, C.pullback.toFun L_M' = nsmul C.PicStack N L → L_M' = L_M := by
  have hdesc : ∀ x : C.Point, (C.charMap x).toFun (nsmul C.PicStack N L) = (C.StabChar x).zero := by
    intro x
    rw [map_nsmul, hN.2 x ((C.charMap x).toFun L)]
  rcases (C.descent_iff (nsmul C.PicStack N L)).2 hdesc with ⟨L_M, hLM⟩
  exact ⟨L_M, hLM, fun L_M' hLM' => C.pullback_injective L_M' L_M (hLM'.trans hLM.symm)⟩

private lemma part2 (C : CoarseModuliPic) (N : Nat) (hN : HasUniformStabBound C N) :
    IsRationalIso C.pullback ∧
    ∀ (L₁ L₂ : C.PicM.carrier) (M₁ M₂ : C.PicStack.carrier),
      C.pullback.toFun L₁ = nsmul C.PicStack N M₁ →
      C.pullback.toFun L₂ = nsmul C.PicStack N M₂ →
      C.pullback.toFun (C.PicM.add L₁ L₂) = nsmul C.PicStack N (C.PicStack.add M₁ M₂) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a ha
    have ha0 : a = C.PicM.zero := C.pullback_injective a C.PicM.zero (ha.trans C.pullback.map_zero.symm)
    refine ⟨1, by omega, ?_⟩
    rw [ha0]
    simp only [nsmul, C.PicM.add_zero]
  · intro b
    rcases part1 C N hN b with ⟨L_M, hLM, _⟩
    exact ⟨N, hN.1, L_M, hLM⟩
  · intro L₁ L₂ M₁ M₂ h1 h2
    rw [C.pullback.map_add, h1, h2, ← nsmul_add_right]

private lemma cyclic_nsmul (m : Nat) (hm : 0 < m) (x : Fin m) :
    ∀ k : Nat, (nsmul (cyclicAbGroup m hm) k x).val = (k * x.val) % m
  | 0 => by simp [nsmul, cyclicAbGroup]
  | k + 1 => by
    simp only [nsmul, cyclicAbGroup]
    change (x.val + (nsmul (cyclicAbGroup m hm) k x).val) % m = ((k + 1) * x.val) % m
    rw [cyclic_nsmul m hm x k, Nat.add_mod_mod, Nat.succ_mul, Nat.add_comm]

private lemma part3 :
    (∀ k : Nat, 0 < k → k < 12 →
      ¬ ∃ L_M : m11Pic.PicM.carrier,
        m11Pic.pullback.toFun L_M = nsmul m11Pic.PicStack k hodgeClassM11) ∧
    (∃ L_M : m11Pic.PicM.carrier,
      m11Pic.pullback.toFun L_M = nsmul m11Pic.PicStack 12 hodgeClassM11) ∧
    IsRationalIso m11Pic.pullback := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk0 hk12 ⟨_, hLM⟩
    have hval := congrArg Fin.val hLM
    have hns := cyclic_nsmul 12 (by decide) hodgeClassM11 k
    change 0 = (nsmul (cyclicAbGroup 12 (by decide)) k hodgeClassM11).val at hval
    rw [hns] at hval
    change 0 = (k * 1) % 12 at hval
    rw [Nat.mul_one, Nat.mod_eq_of_lt hk12] at hval
    omega
  · refine ⟨PUnit.unit, ?_⟩
    apply Fin.ext
    have hns := cyclic_nsmul 12 (by decide) hodgeClassM11 12
    change 0 = (nsmul (cyclicAbGroup 12 (by decide)) 12 hodgeClassM11).val
    rw [hns]
    decide
  · apply (part2 m11Pic 12 ?_).1
    refine ⟨by omega, fun b χ => ?_⟩
    cases b with
    | true =>
      apply Fin.ext
      have hns := cyclic_nsmul 4 (by decide) χ 12
      change (nsmul (cyclicAbGroup 4 (by decide)) 12 χ).val = 0
      rw [hns]
      omega
    | false =>
      apply Fin.ext
      have hns := cyclic_nsmul 6 (by decide) χ 12
      change (nsmul (cyclicAbGroup 6 (by decide)) 12 χ).val = 0
      rw [hns]
      omega

private lemma part4 (C : CoarseModuliPic) (S : GlobalSectionsData C) (N : Nat)
    (L_M : C.PicM.carrier) (L : C.PicStack.carrier)
    (hL : C.pullback.toFun L_M = nsmul C.PicStack N L) (k : Nat) :
    C.pullback.toFun (nsmul C.PicM k L_M) = nsmul C.PicStack (k * N) L ∧
    Nonempty (Bijection (S.H0M (nsmul C.PicM k L_M)) (S.H0Stack (nsmul C.PicStack (k * N) L))) := by
  have heq : C.pullback.toFun (nsmul C.PicM k L_M) = nsmul C.PicStack (k * N) L := by
    rw [map_nsmul, hL, nsmul_mul]
  refine ⟨heq, ⟨?_⟩⟩
  rw [← heq]
  exact S.secPullback (nsmul C.PicM k L_M)

end OMA.S_mo_288559_Proof

theorem OMA.solution : type_of% @OMA.S_mo_288559.main :=
  ⟨OMA.S_mo_288559_Proof.part1,
   OMA.S_mo_288559_Proof.part2,
   OMA.S_mo_288559_Proof.part3,
   OMA.S_mo_288559_Proof.part4⟩

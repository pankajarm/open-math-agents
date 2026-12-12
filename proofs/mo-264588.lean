import OMAStatements.S_mo_264588
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_264588

namespace OMA.X176c

/-! Algebraic instances from the record structures -/

def acg {A : Type} (g : AbGroupData A) : AddCommGroup A :=
  letI : Add A := ⟨g.add⟩
  letI : Zero A := ⟨g.zero⟩
  letI : Neg A := ⟨g.neg⟩
  { AddGroup.ofLeftAxioms g.add_assoc g.zero_add g.neg_add with add_comm := g.add_comm }

def grp {G : Type} (g : GroupData G) : Group G where
  mul := g.mul
  one := g.one
  inv := g.inv
  mul_assoc := g.mul_assoc
  one_mul := g.one_mul
  mul_one := g.mul_one
  inv_mul_cancel := g.inv_mul

/-! Part 5 -/

theorem part5a (F G A : Type) (gF : GroupData F) (gG : GroupData G) (gA : AbGroupData A)
    (pres : GroupPresentation F G gF gG) (s : G → F) (hs : ∀ g, pres.pi (s g) = g)
    (c : G → G → A) (b : G → A) (x y : F)
    (h : gG.mul (pres.pi x) (pres.pi y) = gG.mul (pres.pi y) (pres.pi x)) :
    commutatorCocycleEval gF gG gA pres
      (fun u v => gA.add (c u v) (groupCoboundary2 gG gA b u v)) s hs x y =
      commutatorCocycleEval gF gG gA pres c s hs x y := by
  letI := acg gA
  have hadd : ∀ u v : A, gA.add u v = u + v := fun _ _ => rfl
  have hneg : ∀ u : A, gA.neg u = -u := fun _ => rfl
  simp only [commutatorCocycleEval, groupCoboundary2, hadd, hneg]
  rw [h]
  abel

theorem part5b : IsNorm2Cocycle z2Grp z2Ab z2Cocycle ∧
    ∀ b : Bool → Bool,
      (fun x y => xor (z2Cocycle x y) (groupCoboundary2 z2Grp z2Ab b x y)) ≠
        (fun _ _ => false) := by
  refine ⟨by unfold IsNorm2Cocycle; decide, ?_⟩
  intro b h
  have h1 := congrFun (congrFun h false) false
  have h2 := congrFun (congrFun h true) true
  simp only [groupCoboundary2, z2Grp, z2Ab, z2Cocycle] at h1 h2
  cases hf : b false <;> cases ht : b true <;> simp_all

/-! Part 1: Wbar -/

section Wbar
variable (A : SimplicialAbGroup)

theorem wD0 (m : ℕ) (r : WbarTuple A m) : wbarDeg A m 0 r = ((A.ab m).zero, r) := by
  cases m <;> rfl

theorem wFF : ∀ (n i j : ℕ) (x : WbarTuple A (n + 2)), i ≤ j → j ≤ n + 1 →
    wbarFace A n i (wbarFace A (n + 1) (j + 1) x) = wbarFace A n j (wbarFace A (n + 1) i x)
  | 0, _, _, _, _, _ => rfl
  | m + 1, 0, 0, x, _, _ => by
    obtain ⟨a, b, r⟩ := x
    rfl
  | m + 1, 0, j + 1, x, _, _ => by
    obtain ⟨a, r⟩ := x
    rfl
  | m + 1, 1, 1, x, _, _ => by
    obtain ⟨a, b, c, r⟩ := x
    simp only [wbarFace]
    rw [(A.face_hom m 0 (by omega)).2,
      (A.sset.face_face m 0 0 a le_rfl (by omega) :
        A.sset.face m 0 (A.sset.face (m + 1) 1 a) = _), (A.ab m).add_assoc]
  | m + 1, 1, j + 2, x, _, h2 => by
    obtain ⟨a, b, r⟩ := x
    simp only [wbarFace]
    rw [(A.face_hom m (j + 1) (by omega)).2,
      (A.sset.face_face m 0 (j + 1) a (by omega) (by omega) :
        A.sset.face m 0 (A.sset.face (m + 1) (j + 2) a) = _)]
  | m + 1, i + 2, j + 2, x, h1, h2 => by
    obtain ⟨a, r⟩ := x
    simp only [wbarFace]
    rw [(A.sset.face_face m (i + 1) (j + 1) a (by omega) (by omega) :
        A.sset.face m (i + 1) (A.sset.face (m + 1) (j + 2) a) = _),
      wFF m (i + 1) (j + 1) r (by omega) (by omega)]
  | m + 1, i + 1, 0, _, h1, _ => absurd h1 (by omega)
  | m + 1, i + 2, 1, _, h1, _ => absurd h1 (by omega)

theorem wDD : ∀ (n i j : ℕ) (x : WbarTuple A n), i ≤ j → j ≤ n →
    wbarDeg A (n + 1) (j + 1) (wbarDeg A n i x) = wbarDeg A (n + 1) i (wbarDeg A n j x)
  | 0, i, j, x, h1, h2 => by
    obtain rfl : j = 0 := by omega
    obtain rfl : i = 0 := by omega
    show (A.sset.deg 0 0 (A.ab 0).zero, ((A.ab 0).zero, ())) = ((A.ab 1).zero, ((A.ab 0).zero, ()))
    rw [(A.deg_hom 0 0 le_rfl).1]
  | m + 1, 0, j, x, _, h2 => by
    rw [wD0, wD0]
    show (A.sset.deg (m + 1) j (A.ab (m + 1)).zero, wbarDeg A (m + 1) j x) = _
    rw [(A.deg_hom (m + 1) j h2).1]
  | m + 1, i + 1, j + 1, x, h1, h2 => by
    obtain ⟨a, r⟩ := x
    simp only [wbarDeg]
    rw [A.sset.deg_deg m i j a (by omega) (by omega), wDD m i j r (by omega) (by omega)]
  | m + 1, i + 1, 0, _, h1, _ => absurd h1 (by omega)

theorem wFDlt : ∀ (n i j : ℕ) (x : WbarTuple A (n + 1)), i < j → j ≤ n + 1 →
    wbarFace A (n + 1) i (wbarDeg A (n + 1) j x) = wbarDeg A n (j - 1) (wbarFace A n i x)
  | 0, i, j, x, h1, h2 => by
    obtain rfl : j = 1 := by omega
    obtain rfl : i = 0 := by omega
    rfl
  | m + 1, 0, j + 1, x, _, _ => by
    obtain ⟨a, r⟩ := x
    rfl
  | m + 1, 1, j + 2, x, _, h2 => by
    obtain ⟨a, b, r⟩ := x
    simp only [wbarFace, wbarDeg, show j + 2 - 1 = j + 1 by omega]
    rw [(A.deg_hom m j (by omega)).2,
      (A.sset.face_deg_lt m 0 (j + 1) a (by omega) (by omega) :
        A.sset.face (m + 1) 0 (A.sset.deg (m + 1) (j + 1) a) = _)]
    rfl
  | m + 1, i + 2, j + 1, x, h1, h2 => by
    obtain ⟨a, r⟩ := x
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [wbarFace, wbarDeg, Nat.add_sub_cancel]
    rw [A.sset.face_deg_lt m (i + 1) (j + 1) a (by omega) (by omega),
      wFDlt m (i + 1) (j + 1) r (by omega) (by omega)]
    rfl
  | m + 1, _, 0, _, h1, _ => absurd h1 (by omega)
  | m + 1, 1, 1, _, h1, _ => absurd h1 (by omega)

theorem wFDeq : ∀ (n j : ℕ) (x : WbarTuple A n), j ≤ n →
    wbarFace A n j (wbarDeg A n j x) = x
  | 0, _, _, _ => rfl
  | m + 1, 0, x, _ => rfl
  | m + 1, 1, x, _ => by
    obtain ⟨a, r⟩ := x
    simp only [wbarDeg]
    rw [wD0]
    simp only [wbarFace]
    rw [(A.ab m).add_zero, A.sset.face_deg_eq m 0 a (by omega)]
  | m + 1, j + 2, x, h => by
    obtain ⟨a, r⟩ := x
    simp only [wbarDeg, wbarFace]
    rw [A.sset.face_deg_eq m (j + 1) a (by omega), wFDeq m (j + 1) r (by omega)]

theorem wFDsucc : ∀ (n j : ℕ) (x : WbarTuple A n), j ≤ n →
    wbarFace A n (j + 1) (wbarDeg A n j x) = x
  | 0, _, _, _ => rfl
  | m + 1, 0, x, _ => by
    obtain ⟨a, r⟩ := x
    simp only [wbarDeg, wbarFace]
    rw [(A.face_hom m 0 (by omega)).1, (A.ab m).zero_add]
  | m + 1, j + 1, x, h => by
    obtain ⟨a, r⟩ := x
    simp only [wbarDeg, wbarFace]
    rw [A.sset.face_deg_succ m j a (by omega), wFDsucc m j r (by omega)]

theorem wFDgt : ∀ (n i j : ℕ) (x : WbarTuple A (n + 1)), j + 1 < i → i ≤ n + 2 →
    wbarFace A (n + 1) i (wbarDeg A (n + 1) j x) = wbarDeg A n j (wbarFace A n (i - 1) x)
  | 0, i, j, x, h1, h2 => by
    obtain rfl : i = 2 := by omega
    obtain rfl : j = 0 := by omega
    show (A.sset.face 0 1 (A.ab 1).zero, ()) = ((A.ab 0).zero, ())
    rw [(A.face_hom 0 1 (by omega)).1]
  | m + 1, i + 2, 0, x, h1, h2 => by
    rw [wD0, wD0]
    show (A.sset.face (m + 1) (i + 1) (A.ab (m + 2)).zero, _) = _
    rw [(A.face_hom (m + 1) (i + 1) (by omega)).1]
    rfl
  | m + 1, i + 3, j + 1, x, h1, h2 => by
    obtain ⟨a, r⟩ := x
    simp only [wbarDeg, wbarFace, Nat.add_sub_cancel]
    rw [(A.sset.face_deg_gt m (i + 2) j a (by omega) (by omega) :
        A.sset.face (m + 1) (i + 2) (A.sset.deg (m + 1) j a) = _),
      wFDgt m (i + 2) j r (by omega) (by omega)]
    rfl
  | m + 1, 0, _, _, h1, _ => absurd h1 (by omega)
  | m + 1, 1, _, _, h1, _ => absurd h1 (by omega)
  | m + 1, 2, _ + 1, _, h1, _ => absurd h1 (by omega)

def wbarSS : SimplicialSetOn (WbarTuple A) where
  face := wbarFace A
  deg := wbarDeg A
  face_face := wFF A
  deg_deg := wDD A
  face_deg_lt := wFDlt A
  face_deg_eq := wFDeq A
  face_deg_succ := wFDsucc A
  face_deg_gt := wFDgt A

end Wbar

end OMA.X176c

namespace OMA.X176c

/-! Part 4: nerve -/

section Nerve
variable {Pi : Type} (g : GroupData Pi)

theorem nD0 (m : ℕ) (r : NerveTuple Pi m) : nerveDeg g m 0 r = (g.one, r) := by
  cases m <;> rfl

theorem nFF : ∀ (n i j : ℕ) (x : NerveTuple Pi (n + 2)), i ≤ j → j ≤ n + 1 →
    nerveFace g n i (nerveFace g (n + 1) (j + 1) x) = nerveFace g n j (nerveFace g (n + 1) i x)
  | 0, _, _, _, _, _ => rfl
  | m + 1, 0, 0, x, _, _ => by
    obtain ⟨a, b, r⟩ := x
    rfl
  | m + 1, 0, j + 1, x, _, _ => by
    obtain ⟨a, r⟩ := x
    rfl
  | m + 1, 1, 1, x, _, _ => by
    obtain ⟨a, b, c, r⟩ := x
    simp only [nerveFace]
    rw [g.mul_assoc]
  | m + 1, 1, j + 2, x, _, h2 => by
    obtain ⟨a, b, r⟩ := x
    rfl
  | m + 1, i + 2, j + 2, x, h1, h2 => by
    obtain ⟨a, r⟩ := x
    simp only [nerveFace]
    rw [nFF m (i + 1) (j + 1) r (by omega) (by omega)]
  | m + 1, i + 1, 0, _, h1, _ => absurd h1 (by omega)
  | m + 1, i + 2, 1, _, h1, _ => absurd h1 (by omega)

theorem nDD : ∀ (n i j : ℕ) (x : NerveTuple Pi n), i ≤ j → j ≤ n →
    nerveDeg g (n + 1) (j + 1) (nerveDeg g n i x) = nerveDeg g (n + 1) i (nerveDeg g n j x)
  | 0, i, j, x, h1, h2 => by
    obtain rfl : j = 0 := by omega
    obtain rfl : i = 0 := by omega
    rfl
  | m + 1, 0, j, x, _, h2 => rfl
  | m + 1, i + 1, j + 1, x, h1, h2 => by
    obtain ⟨a, r⟩ := x
    simp only [nerveDeg]
    rw [nDD m i j r (by omega) (by omega)]
  | m + 1, i + 1, 0, _, h1, _ => absurd h1 (by omega)

theorem nFDlt : ∀ (n i j : ℕ) (x : NerveTuple Pi (n + 1)), i < j → j ≤ n + 1 →
    nerveFace g (n + 1) i (nerveDeg g (n + 1) j x) = nerveDeg g n (j - 1) (nerveFace g n i x)
  | 0, i, j, x, h1, h2 => by
    obtain rfl : j = 1 := by omega
    obtain rfl : i = 0 := by omega
    obtain ⟨a, r⟩ := x
    rfl
  | m + 1, 0, j + 1, x, _, _ => by
    obtain ⟨a, r⟩ := x
    rfl
  | m + 1, 1, j + 2, x, _, h2 => by
    obtain ⟨a, b, r⟩ := x
    rfl
  | m + 1, i + 2, j + 1, x, h1, h2 => by
    obtain ⟨a, r⟩ := x
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [nerveFace, nerveDeg]
    rw [nFDlt m (i + 1) (j + 1) r (by omega) (by omega)]
    rfl
  | m + 1, _, 0, _, h1, _ => absurd h1 (by omega)
  | m + 1, 1, 1, _, h1, _ => absurd h1 (by omega)

theorem nFDeq : ∀ (n j : ℕ) (x : NerveTuple Pi n), j ≤ n →
    nerveFace g n j (nerveDeg g n j x) = x
  | 0, _, _, _ => rfl
  | m + 1, 0, x, _ => rfl
  | m + 1, 1, x, _ => by
    obtain ⟨a, r⟩ := x
    show nerveFace g (m + 1) 1 (a, nerveDeg g m 0 r) = (a, r)
    rw [nD0]
    show (g.mul a g.one, r) = (a, r)
    rw [g.mul_one]
  | m + 1, j + 2, x, h => by
    obtain ⟨a, r⟩ := x
    simp only [nerveDeg, nerveFace]
    rw [nFDeq m (j + 1) r (by omega)]

theorem nFDsucc : ∀ (n j : ℕ) (x : NerveTuple Pi n), j ≤ n →
    nerveFace g n (j + 1) (nerveDeg g n j x) = x
  | 0, _, _, _ => rfl
  | m + 1, 0, x, _ => by
    obtain ⟨a, r⟩ := x
    show (g.mul g.one a, r) = (a, r)
    rw [g.one_mul]
  | m + 1, j + 1, x, h => by
    obtain ⟨a, r⟩ := x
    simp only [nerveDeg, nerveFace]
    rw [nFDsucc m j r (by omega)]

theorem nFDgt : ∀ (n i j : ℕ) (x : NerveTuple Pi (n + 1)), j + 1 < i → i ≤ n + 2 →
    nerveFace g (n + 1) i (nerveDeg g (n + 1) j x) = nerveDeg g n j (nerveFace g n (i - 1) x)
  | 0, i, j, x, h1, h2 => by
    obtain rfl : i = 2 := by omega
    obtain rfl : j = 0 := by omega
    rfl
  | m + 1, i + 2, 0, x, h1, h2 => rfl
  | m + 1, i + 3, j + 1, x, h1, h2 => by
    obtain ⟨a, r⟩ := x
    simp only [nerveDeg, nerveFace]
    rw [nFDgt m (i + 2) j r (by omega) (by omega)]
    rfl
  | m + 1, 0, _, _, h1, _ => absurd h1 (by omega)
  | m + 1, 1, _, _, h1, _ => absurd h1 (by omega)
  | m + 1, 2, _ + 1, _, h1, _ => absurd h1 (by omega)

def nerveSS : SimplicialSetOn (NerveTuple Pi) where
  face := nerveFace g
  deg := nerveDeg g
  face_face := nFF g
  deg_deg := nDD g
  face_deg_lt := nFDlt g
  face_deg_eq := nFDeq g
  face_deg_succ := nFDsucc g
  face_deg_gt := nFDgt g

/-! segments -/

theorem seg_self : ∀ (n : ℕ) (t : NerveTuple Pi n) (a : ℕ), nerveSegment g n t a a = g.one
  | 0, _, _ => rfl
  | n + 1, t, 0 => by obtain ⟨x, r⟩ := t; rfl
  | n + 1, t, a + 1 => by
    obtain ⟨x, r⟩ := t
    exact seg_self n r a

theorem seg_mul : ∀ (n : ℕ) (t : NerveTuple Pi n) (a b c : ℕ), a ≤ b → b ≤ c →
    nerveSegment g n t a c = g.mul (nerveSegment g n t a b) (nerveSegment g n t b c)
  | 0, _, _, _, _, _, _ => (g.one_mul _).symm
  | n + 1, t, 0, 0, c, _, _ => by
    obtain ⟨x, r⟩ := t
    exact (g.one_mul _).symm
  | n + 1, t, 0, b + 1, c + 1, _, h2 => by
    obtain ⟨x, r⟩ := t
    show g.mul x (nerveSegment g n r 0 c) =
      g.mul (g.mul x (nerveSegment g n r 0 b)) (nerveSegment g n r b c)
    rw [g.mul_assoc, seg_mul n r 0 b c (by omega) (by omega)]
  | n + 1, t, a + 1, b + 1, c + 1, h1, h2 => by
    obtain ⟨x, r⟩ := t
    exact seg_mul n r a b c (by omega) (by omega)
  | n + 1, _, _ + 1, 0, _, h1, _ => absurd h1 (by omega)
  | n + 1, _, _, _ + 1, 0, _, h2 => absurd h2 (by omega)

theorem dF0 (v : ℕ) : deltaFaceMap 0 v = v + 1 := by unfold deltaFaceMap; split_ifs <;> omega
theorem dFz (m : ℕ) : deltaFaceMap (m + 1) 0 = 0 := by unfold deltaFaceMap; split_ifs <;> omega
theorem dFs (m v : ℕ) : deltaFaceMap (m + 1) (v + 1) = deltaFaceMap m v + 1 := by
  unfold deltaFaceMap; split_ifs <;> omega
theorem dDz (m : ℕ) : deltaDegMap m 0 = 0 := by unfold deltaDegMap; split_ifs <;> omega
theorem dD0s (v : ℕ) : deltaDegMap 0 (v + 1) = v := by unfold deltaDegMap; split_ifs <;> omega
theorem dDs (m v : ℕ) : deltaDegMap (m + 1) (v + 1) = deltaDegMap m v + 1 := by
  unfold deltaDegMap; split_ifs <;> omega

theorem seg_face : ∀ (n : ℕ) (t : NerveTuple Pi (n + 1)) (m a b : ℕ), m ≤ n + 1 → a ≤ n →
    b ≤ n → nerveSegment g n (nerveFace g n m t) a b =
      nerveSegment g (n + 1) t (deltaFaceMap m a) (deltaFaceMap m b)
  | 0, t, m, a, b, _, ha, hb => by
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    rw [seg_self, seg_self]
  | k + 1, t, 0, a, b, _, _, _ => by
    obtain ⟨x, r⟩ := t
    rw [dF0, dF0]; rfl
  | k + 1, t, 1, a, b, _, ha, hb => by
    obtain ⟨x, y, r⟩ := t
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · rw [dFz, dFs, dF0]
      show g.mul (g.mul x y) (nerveSegment g k r 0 b) =
        g.mul x (g.mul y (nerveSegment g k r 0 b))
      rw [g.mul_assoc]
    · rw [dFz, dFs, dF0]; rfl
    · rw [dFs, dFs, dF0, dF0]; rfl
  | k + 1, t, m + 2, a, b, hm, ha, hb => by
    obtain ⟨x, r⟩ := t
    rcases a with _ | a <;> rcases b with _ | b
    · rw [dFz]; rfl
    · rw [dFz, dFs]
      show g.mul x (nerveSegment g k (nerveFace g k (m + 1) r) 0 b) =
        g.mul x (nerveSegment g (k + 1) r 0 (deltaFaceMap (m + 1) b))
      rw [seg_face k r (m + 1) 0 b (by omega) (by omega) (by omega), dFz]
    · rw [dFz, dFs]
      show nerveSegment g k (nerveFace g k (m + 1) r) a 0 =
        nerveSegment g (k + 1) r (deltaFaceMap (m + 1) a) 0
      rw [seg_face k r (m + 1) a 0 (by omega) (by omega) (by omega), dFz]
    · rw [dFs, dFs]
      exact seg_face k r (m + 1) a b (by omega) (by omega) (by omega)

theorem seg_deg : ∀ (n : ℕ) (t : NerveTuple Pi n) (j a b : ℕ), j ≤ n → a ≤ n + 1 →
    b ≤ n + 1 → nerveSegment g (n + 1) (nerveDeg g n j t) a b =
      nerveSegment g n t (deltaDegMap j a) (deltaDegMap j b)
  | 0, t, j, a, b, hj, _, _ => by
    obtain rfl : j = 0 := by omega
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact g.one_mul _
    · rfl
    · rfl
  | k + 1, t, 0, a, b, _, _, _ => by
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · rw [dDz, dD0s]; exact g.one_mul _
    · rw [dDz, dD0s]; rfl
    · rw [dD0s, dD0s]; rfl
  | k + 1, t, j + 1, a, b, hj, ha, hb => by
    obtain ⟨x, r⟩ := t
    rcases a with _ | a <;> rcases b with _ | b
    · rw [dDz]; rfl
    · rw [dDz, dDs]
      show g.mul x (nerveSegment g (k + 1) (nerveDeg g k j r) 0 b) =
        g.mul x (nerveSegment g k r 0 (deltaDegMap j b))
      rw [seg_deg k r j 0 b (by omega) (by omega) (by omega), dDz]
    · rw [dDz, dDs]
      show nerveSegment g (k + 1) (nerveDeg g k j r) a 0 =
        nerveSegment g k r (deltaDegMap j a) 0
      rw [seg_deg k r j a 0 (by omega) (by omega) (by omega), dDz]
    · rw [dDs, dDs]
      exact seg_deg k r j a b (by omega) (by omega) (by omega)

end Nerve

/-! KA2 -/

section KA2
variable {A : Type} (gA : AbGroupData A)

theorem dF_mono {m a b : ℕ} (h : a ≤ b) : deltaFaceMap m a ≤ deltaFaceMap m b := by
  unfold deltaFaceMap; split_ifs <;> omega
theorem dD_mono {m a b : ℕ} (h : a ≤ b) : deltaDegMap m a ≤ deltaDegMap m b := by
  unfold deltaDegMap; split_ifs <;> omega
theorem dF_le {m n l : ℕ} (h : l ≤ n) : deltaFaceMap m l ≤ n + 1 := by
  unfold deltaFaceMap; split_ifs <;> omega
theorem dD_le {m n l : ℕ} (hm : m ≤ n) (h : l ≤ n + 1) : deltaDegMap m l ≤ n := by
  unfold deltaDegMap; split_ifs <;> omega
theorem dF_le_iff {m n v : ℕ} (hm : m ≤ n + 1) : deltaFaceMap m v ≤ n + 1 ↔ v ≤ n := by
  unfold deltaFaceMap; split_ifs <;> omega
theorem dD_le_iff {m n v : ℕ} (hm : m ≤ n) : deltaDegMap m v ≤ n ↔ v ≤ n + 1 := by
  unfold deltaDegMap; split_ifs <;> omega

def ka2Face (n m : ℕ) (y : KA2Simplex A gA (n + 1)) : KA2Simplex A gA n where
  val a b c := y.val (deltaFaceMap m a) (deltaFaceMap m b) (deltaFaceMap m c)
  norm_left _ _ := y.norm_left _ _
  norm_right _ _ := y.norm_right _ _
  cocycle _ _ _ _ h1 h2 h3 h4 := y.cocycle _ _ _ _ (dF_mono h1) (dF_mono h2) (dF_mono h3)
    (dF_le h4)

def ka2Deg (n m : ℕ) (y : KA2Simplex A gA n) : KA2Simplex A gA (n + 1) where
  val a b c := y.val (deltaDegMap (min m n) a) (deltaDegMap (min m n) b)
    (deltaDegMap (min m n) c)
  norm_left _ _ := y.norm_left _ _
  norm_right _ _ := y.norm_right _ _
  cocycle _ _ _ _ h1 h2 h3 h4 := y.cocycle _ _ _ _ (dD_mono h1) (dD_mono h2) (dD_mono h3)
    (dD_le (Nat.min_le_right m n) h4)

theorem ka2_ext {n : ℕ} {x y : KA2Simplex A gA n} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

theorem vFF (i j v : ℕ) (h : i ≤ j) :
    deltaFaceMap (j + 1) (deltaFaceMap i v) = deltaFaceMap i (deltaFaceMap j v) := by
  unfold deltaFaceMap; split_ifs <;> omega
theorem vDD (i j v : ℕ) (h : i ≤ j) :
    deltaDegMap i (deltaDegMap (j + 1) v) = deltaDegMap j (deltaDegMap i v) := by
  unfold deltaDegMap; split_ifs <;> omega
theorem vFDlt (i j v : ℕ) (h : i < j) :
    deltaDegMap j (deltaFaceMap i v) = deltaFaceMap i (deltaDegMap (j - 1) v) := by
  unfold deltaDegMap deltaFaceMap; split_ifs <;> omega
theorem vFDeq (j v : ℕ) : deltaDegMap j (deltaFaceMap j v) = v := by
  unfold deltaDegMap deltaFaceMap; split_ifs <;> omega
theorem vFDsucc (j v : ℕ) : deltaDegMap j (deltaFaceMap (j + 1) v) = v := by
  unfold deltaDegMap deltaFaceMap; split_ifs <;> omega
theorem vFDgt (i j v : ℕ) (h : j + 1 < i) :
    deltaDegMap j (deltaFaceMap i v) = deltaFaceMap (i - 1) (deltaDegMap j v) := by
  unfold deltaDegMap deltaFaceMap; split_ifs <;> omega

def ka2SS : SimplicialSetOn (KA2Simplex A gA) where
  face := ka2Face gA
  deg := ka2Deg gA
  face_face n i j x h1 h2 := by
    apply ka2_ext; funext a b c
    simp only [ka2Face]
    rw [vFF i j a h1, vFF i j b h1, vFF i j c h1]
  deg_deg n i j x h1 h2 := by
    apply ka2_ext; funext a b c
    simp only [ka2Deg, Nat.min_eq_left h2, Nat.min_eq_left (show i ≤ n by omega),
      Nat.min_eq_left (show j + 1 ≤ n + 1 by omega), Nat.min_eq_left (show i ≤ n + 1 by omega)]
    rw [vDD i j a h1, vDD i j b h1, vDD i j c h1]
  face_deg_lt n i j x h1 h2 := by
    apply ka2_ext; funext a b c
    simp only [ka2Face, ka2Deg, Nat.min_eq_left h2, Nat.min_eq_left (show j - 1 ≤ n by omega)]
    rw [vFDlt i j a h1, vFDlt i j b h1, vFDlt i j c h1]
  face_deg_eq n j x h := by
    apply ka2_ext; funext a b c
    simp only [ka2Face, ka2Deg, Nat.min_eq_left h]
    rw [vFDeq, vFDeq, vFDeq]
  face_deg_succ n j x h := by
    apply ka2_ext; funext a b c
    simp only [ka2Face, ka2Deg, Nat.min_eq_left h]
    rw [vFDsucc, vFDsucc, vFDsucc]
  face_deg_gt n i j x h1 h2 := by
    apply ka2_ext; funext a b c
    simp only [ka2Face, ka2Deg, Nat.min_eq_left (show j ≤ n + 1 by omega),
      Nat.min_eq_left (show j ≤ n by omega)]
    rw [vFDgt i j a h1, vFDgt i j b h1, vFDgt i j c h1]

end KA2

/-! classifying map -/

section WC
variable {Pi A : Type} (gPi : GroupData Pi) (gA : AbGroupData A)

def Wv (c : Pi → Pi → A) (n : ℕ) (t : NerveTuple Pi n) (a b k : ℕ) : A :=
  if a ≤ n ∧ b ≤ n ∧ k ≤ n then
    c (nerveSegment gPi n t a b) (nerveSegment gPi n t b k) else gA.zero

def Wf (c : Pi → Pi → A) (hc : IsNorm2Cocycle gPi gA c) (n : ℕ) (t : NerveTuple Pi n) :
    KA2Simplex A gA n where
  val := Wv gPi gA c n t
  norm_left i j := by
    unfold Wv; split_ifs
    · rw [seg_self]; exact (hc.1 _).1
    · rfl
  norm_right i j := by
    unfold Wv; split_ifs
    · rw [seg_self]; exact (hc.1 _).2
    · rfl
  cocycle i j k l h1 h2 h3 h4 := by
    unfold Wv
    rw [if_pos ⟨by omega, by omega, by omega⟩, if_pos ⟨by omega, by omega, by omega⟩,
      if_pos ⟨by omega, by omega, by omega⟩, if_pos ⟨by omega, by omega, by omega⟩,
      seg_mul gPi n t j k l h2 h3, seg_mul gPi n t i j k h1 h2,
      gA.add_comm (c (gPi.mul _ _) _)]
    exact (hc.2 _ _ _).symm

def wcMap (c : Pi → Pi → A) (hc : IsNorm2Cocycle gPi gA c) :
    SimplicialMap (nerveSS gPi) (ka2SS gA) where
  app := Wf gPi gA c hc
  comm_face n i x hi := by
    apply ka2_ext; funext a b k
    show Wv gPi gA c n (nerveFace gPi n i x) a b k = Wv gPi gA c (n + 1) x
      (deltaFaceMap i a) (deltaFaceMap i b) (deltaFaceMap i k)
    unfold Wv
    simp only [dF_le_iff hi]
    split_ifs with h
    · rw [seg_face gPi n x i a b hi h.1 h.2.1, seg_face gPi n x i b k hi h.2.1 h.2.2]
    · rfl
  comm_deg n j x hj := by
    apply ka2_ext; funext a b k
    show Wv gPi gA c (n + 1) (nerveDeg gPi n j x) a b k = Wv gPi gA c n x
      (deltaDegMap (min j n) a) (deltaDegMap (min j n) b) (deltaDegMap (min j n) k)
    rw [Nat.min_eq_left hj]
    unfold Wv
    simp only [dD_le_iff hj]
    split_ifs with h
    · rw [seg_deg gPi n x j a b hj h.1 h.2.1, seg_deg gPi n x j b k hj h.2.1 h.2.2]
    · rfl

def cshift (c : Pi → Pi → A) (b : Pi → A) (x y : Pi) : A :=
  gA.add (c x y) (gA.add (b y) (gA.add (gA.neg (b (gPi.mul x y))) (b x)))

theorem cshift_cocycle (c : Pi → Pi → A) (hc : IsNorm2Cocycle gPi gA c) (b : Pi → A)
    (hb : b gPi.one = gA.zero) : IsNorm2Cocycle gPi gA (cshift gPi gA c b) := by
  letI := acg gA
  have hadd : ∀ u v : A, gA.add u v = u + v := fun _ _ => rfl
  have hneg : ∀ u : A, gA.neg u = -u := fun _ => rfl
  have hzero : gA.zero = 0 := rfl
  refine ⟨fun x => ⟨?_, ?_⟩, fun x y z => ?_⟩
  · simp only [cshift, (hc.1 x).1, gPi.one_mul, hb, hadd, hneg, hzero]
    abel
  · simp only [cshift, (hc.1 x).2, gPi.mul_one, hb, hadd, hneg, hzero]
    abel
  · have e := hc.2 x y z
    simp only [hadd] at e
    simp only [cshift, hadd, hneg, gPi.mul_assoc]
    rw [eq_sub_of_add_eq e]
    abel

theorem part4 (c : Pi → Pi → A) (hc : IsNorm2Cocycle gPi gA c) :
    ∃ (BPi : SimplicialSetOn (NerveTuple Pi))
        (KA2 : SimplicialSetOn (KA2Simplex A gA))
        (wc : SimplicialMap BPi KA2),
        (∀ n i, i ≤ n + 1 → ∀ t : NerveTuple Pi (n + 1),
          BPi.face n i t = nerveFace gPi n i t) ∧
        (∀ n j, j ≤ n → ∀ t : NerveTuple Pi n,
          BPi.deg n j t = nerveDeg gPi n j t) ∧
        (∀ n m (spx : KA2Simplex A gA (n + 1)) (i j k : Nat),
          m ≤ n + 1 → i < j → j < k → k ≤ n →
          (KA2.face n m spx).val i j k =
            spx.val (deltaFaceMap m i) (deltaFaceMap m j) (deltaFaceMap m k)) ∧
        (∀ n m (spx : KA2Simplex A gA n) (i j k : Nat),
          m ≤ n → i < j → j < k → k ≤ n + 1 →
          (KA2.deg n m spx).val i j k =
            spx.val (deltaDegMap m i) (deltaDegMap m j) (deltaDegMap m k)) ∧
        (∀ n (t : NerveTuple Pi n) (i j k : Nat), i < j → j < k → k ≤ n →
          (wc.app n t).val i j k = cocycleToKA2Val gPi c n t i j k) ∧
        (∀ (b : Pi → A), b gPi.one = gA.zero →
          ∃ wc' : SimplicialMap BPi KA2,
            ∀ n (t : NerveTuple Pi n) (i j k : Nat), i < j → j < k → k ≤ n →
              (wc'.app n t).val i j k =
                gA.add ((wc.app n t).val i j k)
                  (gA.add (cochain1OnNerve gPi b n t j k)
                    (gA.add (gA.neg (cochain1OnNerve gPi b n t i k))
                      (cochain1OnNerve gPi b n t i j)))) := by
  refine ⟨nerveSS gPi, ka2SS gA, wcMap gPi gA c hc, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro n m spx i j k hm _ _ _
    show spx.val _ _ _ = _
    rw [Nat.min_eq_left hm]
  · intro n t i j k h1 h2 h3
    show Wv gPi gA c n t i j k = _
    unfold Wv
    rw [if_pos ⟨by omega, by omega, h3⟩]
    rfl
  · intro b hb
    refine ⟨wcMap gPi gA (cshift gPi gA c b) (cshift_cocycle gPi gA c hc b hb), ?_⟩
    intro n t i j k h1 h2 h3
    show Wv gPi gA _ n t i j k = gA.add (Wv gPi gA c n t i j k) _
    unfold Wv cochain1OnNerve
    rw [if_pos ⟨by omega, by omega, h3⟩, if_pos ⟨by omega, by omega, h3⟩,
      seg_mul gPi n t i j k (by omega) (by omega)]
    rfl

end WC

end OMA.X176c

namespace OMA.X176c

instance instGrpE (E : SimplicialGroup) (n : ℕ) : Group (E.Obj n) := grp (E.grp n)
instance instAbA (A : SimplicialAbGroup) (n : ℕ) : AddCommGroup (A.Obj n) := acg (A.ab n)

theorem ghom_inv {X Y : Type} (gX : GroupData X) (gY : GroupData Y) (f : X → Y)
    (hf : IsGroupHom gX gY f) (x : X) : f (gX.inv x) = gY.inv (f x) := by
  letI := grp gX
  letI := grp gY
  exact map_inv (⟨⟨f, hf.1⟩, hf.2⟩ : X →* Y) x

section Ext
variable {A : SimplicialAbGroup} {E G : SimplicialGroup} (ext : SimplicialCentralExt A E G)

theorem iAdd (n : ℕ) (a b : A.Obj n) : ext.incl n (a + b) = ext.incl n a * ext.incl n b :=
  (ext.incl_hom n).2 a b
theorem iZero (n : ℕ) : ext.incl n 0 = 1 := (ext.incl_hom n).1
theorem iNeg (n : ℕ) (a : A.Obj n) : ext.incl n (-a) = (ext.incl n a)⁻¹ :=
  ghom_inv _ _ _ (ext.incl_hom n) a
theorem iCen (n : ℕ) (a : A.Obj n) (e : E.Obj n) : ext.incl n a * e = e * ext.incl n a :=
  ext.incl_central n a e
theorem iInj (n : ℕ) {a b : A.Obj n} (h : ext.incl n a = ext.incl n b) : a = b :=
  ext.incl_inj n a b h
theorem pMul (n : ℕ) (x y : E.Obj n) : ext.proj n (x * y) = ext.proj n x * ext.proj n y :=
  (ext.proj_hom n).2 x y
theorem pInv (n : ℕ) (x : E.Obj n) : ext.proj n x⁻¹ = (ext.proj n x)⁻¹ :=
  ghom_inv _ _ _ (ext.proj_hom n) x

theorem eFMul (n i : ℕ) (hi : i ≤ n + 1) (x y : E.Obj (n + 1)) :
    E.sset.face n i (x * y) = E.sset.face n i x * E.sset.face n i y := (E.face_hom n i hi).2 x y
theorem eFInv (n i : ℕ) (hi : i ≤ n + 1) (x : E.Obj (n + 1)) :
    E.sset.face n i x⁻¹ = (E.sset.face n i x)⁻¹ := ghom_inv _ _ _ (E.face_hom n i hi) x
theorem eDMul (n j : ℕ) (hj : j ≤ n) (x y : E.Obj n) :
    E.sset.deg n j (x * y) = E.sset.deg n j x * E.sset.deg n j y := (E.deg_hom n j hj).2 x y
theorem eDInv (n j : ℕ) (hj : j ≤ n) (x : E.Obj n) :
    E.sset.deg n j x⁻¹ = (E.sset.deg n j x)⁻¹ := ghom_inv _ _ _ (E.deg_hom n j hj) x
theorem gFMul (n i : ℕ) (hi : i ≤ n + 1) (x y : G.Obj (n + 1)) :
    G.sset.face n i (x * y) = G.sset.face n i x * G.sset.face n i y := (G.face_hom n i hi).2 x y

noncomputable def preI (n : ℕ) (e : E.Obj n) : A.Obj n :=
  @Classical.epsilon _ ⟨0⟩ (fun a => ext.incl n a = e)

theorem preI_spec (n : ℕ) (e : E.Obj n) (h : ext.proj n e = 1) :
    ext.incl n (preI ext n e) = e :=
  Classical.epsilon_spec ((ext.exact_ker n e).1 h)

variable (pcs : PseudoCrossSection ext)

def te (n : ℕ) (g : G.Obj (n + 1)) : E.Obj n :=
  pcs.sec n (G.sset.face n 0 g) * (E.sset.face n 0 (pcs.sec (n + 1) g))⁻¹

theorem te_ker (n : ℕ) (g : G.Obj (n + 1)) : ext.proj n (te ext pcs n g) = 1 := by
  unfold te
  rw [pMul, pInv, pcs.sec_proj, ← ext.proj_face n 0 (by omega), pcs.sec_proj, mul_inv_cancel]

noncomputable def tauOf (n : ℕ) (g : G.Obj (n + 1)) : A.Obj n := preI ext n (te ext pcs n g)

theorem tauOf_spec (n : ℕ) (g : G.Obj (n + 1)) : ext.incl n (tauOf ext pcs n g) = te ext pcs n g :=
  preI_spec ext n _ (te_ker ext pcs n g)

variable (tau : (n : Nat) → G.Obj (n + 1) → A.Obj n)
  (htau : ∀ n g, ext.incl n (tau n g) = te ext pcs n g)
include htau

theorem twA (n : ℕ) (g : G.Obj (n + 2)) :
    A.sset.face n 0 (tau (n + 1) g) + tau n (G.sset.face (n + 1) 0 g) =
      tau n (G.sset.face (n + 1) 1 g) := by
  apply iInj ext n
  rw [iAdd, iCen, htau n, ← ext.incl_face n 0 (by omega), htau (n + 1), htau n]
  unfold te
  rw [eFMul n 0 (by omega), eFInv n 0 (by omega),
    (G.sset.face_face n 0 0 g le_rfl (by omega) :
      G.sset.face n 0 (G.sset.face (n + 1) 1 g) = _),
    (pcs.sec_face_succ (n + 1) 0 (by omega) g).symm,
    (E.sset.face_face n 0 0 (pcs.sec (n + 2) g) le_rfl (by omega) :
      E.sset.face n 0 (E.sset.face (n + 1) 1 (pcs.sec (n + 2) g)) = _)]
  group

theorem twB (n i : ℕ) (hi : i ≤ n) (g : G.Obj (n + 2)) :
    A.sset.face n (i + 1) (tau (n + 1) g) = tau n (G.sset.face (n + 1) (i + 2) g) := by
  apply iInj ext n
  rw [← ext.incl_face n (i + 1) (by omega), htau (n + 1), htau n]
  unfold te
  rw [eFMul n (i + 1) (by omega), eFInv n (i + 1) (by omega), pcs.sec_face_succ n i hi,
    ← (E.sset.face_face n 0 (i + 1) (pcs.sec (n + 2) g) (by omega) (by omega) :
      E.sset.face n 0 (E.sset.face (n + 1) (i + 2) (pcs.sec (n + 2) g)) = _),
    (pcs.sec_face_succ (n + 1) (i + 1) (by omega) g :
      E.sset.face (n + 1) (i + 2) (pcs.sec (n + 2) g) = _),
    ← (G.sset.face_face n 0 (i + 1) g (by omega) (by omega) :
      G.sset.face n 0 (G.sset.face (n + 1) (i + 2) g) = _)]

theorem twC (n : ℕ) (g : G.Obj n) : tau n (G.sset.deg n 0 g) = 0 := by
  apply iInj ext n
  rw [htau n, iZero]
  unfold te
  rw [G.sset.face_deg_eq n 0 g (by omega), ← pcs.sec_deg n 0 (by omega) g,
    E.sset.face_deg_eq n 0 _ (by omega), mul_inv_cancel]

theorem twD (n j : ℕ) (hj : j ≤ n) (g : G.Obj (n + 1)) :
    tau (n + 1) (G.sset.deg (n + 1) (j + 1) g) = A.sset.deg n j (tau n g) := by
  apply iInj ext (n + 1)
  rw [← ext.incl_deg n j hj, htau (n + 1), htau n]
  unfold te
  rw [eDMul n j hj, eDInv n j hj,
    (G.sset.face_deg_lt n 0 (j + 1) g (by omega) (by omega) :
      G.sset.face (n + 1) 0 (G.sset.deg (n + 1) (j + 1) g) = G.sset.deg n j (G.sset.face n 0 g)),
    ← pcs.sec_deg (n + 1) (j + 1) (by omega) g,
    (E.sset.face_deg_lt n 0 (j + 1) (pcs.sec (n + 1) g) (by omega) (by omega) :
      E.sset.face (n + 1) 0 (E.sset.deg (n + 1) (j + 1) (pcs.sec (n + 1) g)) =
        E.sset.deg n j (E.sset.face n 0 (pcs.sec (n + 1) g))),
    pcs.sec_deg n j hj, Nat.add_sub_cancel]

theorem tw_face : ∀ (n i : ℕ) (x : G.Obj (n + 1)), i ≤ n + 1 →
    twistingToWbar A G tau n (G.sset.face n i x) =
      wbarFace A n i (twistingToWbar A G tau (n + 1) x)
  | 0, _, _, _ => rfl
  | m + 1, 0, x, _ => rfl
  | m + 1, 1, x, _ => by
    show (tau m (G.sset.face (m + 1) 1 x),
        twistingToWbar A G tau m (G.sset.face m 0 (G.sset.face (m + 1) 1 x))) =
      ((A.ab m).add (A.sset.face m 0 (tau (m + 1) x)) (tau m (G.sset.face (m + 1) 0 x)),
        twistingToWbar A G tau m (G.sset.face m 0 (G.sset.face (m + 1) 0 x)))
    rw [(G.sset.face_face m 0 0 x le_rfl (by omega) :
      G.sset.face m 0 (G.sset.face (m + 1) 1 x) = _)]
    congr 1
    exact (twA ext pcs tau htau m x).symm
  | m + 1, i + 2, x, hi => by
    show (tau m (G.sset.face (m + 1) (i + 2) x),
        twistingToWbar A G tau m (G.sset.face m 0 (G.sset.face (m + 1) (i + 2) x))) =
      (A.sset.face m (i + 1) (tau (m + 1) x),
        wbarFace A m (i + 1) (twistingToWbar A G tau (m + 1) (G.sset.face (m + 1) 0 x)))
    rw [← tw_face m (i + 1) (G.sset.face (m + 1) 0 x) (by omega),
      ← (G.sset.face_face m 0 (i + 1) x (by omega) (by omega) :
        G.sset.face m 0 (G.sset.face (m + 1) (i + 2) x) = _)]
    congr 1
    exact (twB ext pcs tau htau m i (by omega) x).symm

theorem tw_deg : ∀ (n j : ℕ) (x : G.Obj n), j ≤ n →
    twistingToWbar A G tau (n + 1) (G.sset.deg n j x) =
      wbarDeg A n j (twistingToWbar A G tau n x)
  | 0, j, x, hj => by
    obtain rfl : j = 0 := by omega
    show (tau 0 (G.sset.deg 0 0 x), ()) = ((A.ab 0).zero, ())
    rw [twC ext pcs tau htau 0 x]
    rfl
  | m + 1, 0, x, _ => by
    simp only [twistingToWbar]
    rw [twC ext pcs tau htau (m + 1) x, G.sset.face_deg_eq (m + 1) 0 x (by omega)]
    rfl
  | m + 1, j + 1, x, hj => by
    show (tau (m + 1) (G.sset.deg (m + 1) (j + 1) x),
        twistingToWbar A G tau (m + 1) (G.sset.face (m + 1) 0 (G.sset.deg (m + 1) (j + 1) x))) =
      (A.sset.deg m j (tau m x), wbarDeg A m j (twistingToWbar A G tau m (G.sset.face m 0 x)))
    rw [twD ext pcs tau htau m j (by omega) x,
      (G.sset.face_deg_lt m 0 (j + 1) x (by omega) (by omega) :
        G.sset.face (m + 1) 0 (G.sset.deg (m + 1) (j + 1) x) = G.sset.deg m j (G.sset.face m 0 x)),
      Nat.add_sub_cancel, tw_deg m j (G.sset.face m 0 x) (by omega)]

theorem twisting : IsTwistingFunction A G tau :=
  ⟨twA ext pcs tau htau, twB ext pcs tau htau, fun n g => twC ext pcs tau htau (n + 1) g,
    twD ext pcs tau htau⟩

end Ext

end OMA.X176c

namespace OMA.X176c

section Part3
variable {A : SimplicialAbGroup} {E G : SimplicialGroup} (ext : SimplicialCentralExt A E G)
  (pcs : PseudoCrossSection ext)

noncomputable def cOf (n : ℕ) (g h : G.Obj n) : A.Obj n :=
  preI ext n (pcs.sec n g * pcs.sec n h * (pcs.sec n (g * h))⁻¹)

theorem cOf_spec (n : ℕ) (g h : G.Obj n) :
    ext.incl n (cOf ext pcs n g h) = pcs.sec n g * pcs.sec n h * (pcs.sec n (g * h))⁻¹ := by
  apply preI_spec
  rw [pMul, pMul, pInv, pcs.sec_proj, pcs.sec_proj, pcs.sec_proj, mul_inv_cancel]

theorem Cg (n : ℕ) (g h : G.Obj n) :
    pcs.sec n g * pcs.sec n h = ext.incl n (cOf ext pcs n g h) * pcs.sec n (g * h) := by
  rw [cOf_spec]; group

theorem cOf_norm (n : ℕ) : IsNorm2Cocycle (G.grp n) (A.ab n) (cOf ext pcs n) := by
  have s1 : pcs.sec n 1 = 1 := pcs.sec_one n
  refine ⟨fun x => ⟨?_, ?_⟩, fun x y z => ?_⟩
  · show cOf ext pcs n 1 x = 0
    apply iInj ext n
    rw [cOf_spec, iZero, s1, one_mul, one_mul, mul_inv_cancel]
  · show cOf ext pcs n x 1 = 0
    apply iInj ext n
    rw [cOf_spec, iZero, s1, mul_one, mul_one, mul_inv_cancel]
  · show cOf ext pcs n x y + cOf ext pcs n (x * y) z = cOf ext pcs n y z + cOf ext pcs n x (y * z)
    have L : ext.incl n (cOf ext pcs n x y + cOf ext pcs n (x * y) z) * pcs.sec n (x * y * z) =
        pcs.sec n x * pcs.sec n y * pcs.sec n z := by
      rw [iAdd, mul_assoc, ← Cg ext pcs n (x * y) z, ← mul_assoc, ← Cg ext pcs n x y]
    have R : ext.incl n (cOf ext pcs n y z + cOf ext pcs n x (y * z)) * pcs.sec n (x * y * z) =
        pcs.sec n x * pcs.sec n y * pcs.sec n z := by
      rw [show x * y * z = x * (y * z) from mul_assoc x y z, iAdd, mul_assoc,
        ← Cg ext pcs n x (y * z), ← mul_assoc,
        iCen ext n (cOf ext pcs n y z) (pcs.sec n x), mul_assoc, ← Cg ext pcs n y z, ← mul_assoc]
    exact iInj ext n (mul_right_cancel (L.trans R.symm))

variable (tau : (n : Nat) → G.Obj (n + 1) → A.Obj n)
  (htau : ∀ n g, ext.incl n (tau n g) = te ext pcs n g)
include htau

theorem Dg (n : ℕ) (g : G.Obj (n + 1)) :
    E.sset.face n 0 (pcs.sec (n + 1) g) =
      ext.incl n (-(tau n g)) * pcs.sec n (G.sset.face n 0 g) := by
  rw [iNeg, htau]; unfold te; group

theorem cOf_face (n : ℕ) (g h : G.Obj (n + 1)) :
    A.sset.face n 0 (cOf ext pcs (n + 1) g h) =
      cOf ext pcs n (G.sset.face n 0 g) (G.sset.face n 0 h) +
        (tau n (g * h) + (-(tau n g) + -(tau n h))) := by
  have e0 := congrArg (E.sset.face n 0) (Cg ext pcs (n + 1) g h)
  rw [eFMul n 0 (by omega), eFMul n 0 (by omega), Dg ext pcs tau htau, Dg ext pcs tau htau,
    Dg ext pcs tau htau, ext.incl_face n 0 (by omega), gFMul n 0 (by omega)] at e0
  have L : ext.incl n (-(tau n g)) * pcs.sec n (G.sset.face n 0 g) *
      (ext.incl n (-(tau n h)) * pcs.sec n (G.sset.face n 0 h)) =
      ext.incl n (-(tau n g) + -(tau n h) +
        cOf ext pcs n (G.sset.face n 0 g) (G.sset.face n 0 h)) *
        pcs.sec n (G.sset.face n 0 g * G.sset.face n 0 h) := by
    rw [iAdd, iAdd, mul_assoc (ext.incl n (-(tau n g)) * ext.incl n (-(tau n h))),
      ← Cg ext pcs n,
      show ext.incl n (-(tau n g)) * pcs.sec n (G.sset.face n 0 g) *
        (ext.incl n (-(tau n h)) * pcs.sec n (G.sset.face n 0 h)) =
        ext.incl n (-(tau n g)) * (pcs.sec n (G.sset.face n 0 g) * ext.incl n (-(tau n h))) *
          pcs.sec n (G.sset.face n 0 h) by group,
      ← iCen ext n (-(tau n h)) (pcs.sec n (G.sset.face n 0 g))]
    group
  have R : ext.incl n (A.sset.face n 0 (cOf ext pcs (n + 1) g h)) *
      (ext.incl n (-(tau n (g * h))) * pcs.sec n (G.sset.face n 0 g * G.sset.face n 0 h)) =
      ext.incl n (A.sset.face n 0 (cOf ext pcs (n + 1) g h) + -(tau n (g * h))) *
        pcs.sec n (G.sset.face n 0 g * G.sset.face n 0 h) := by
    rw [iAdd, mul_assoc]
  have key := iInj ext n (mul_right_cancel (L.symm.trans (e0.trans R)))
  calc A.sset.face n 0 (cOf ext pcs (n + 1) g h)
      = (A.sset.face n 0 (cOf ext pcs (n + 1) g h) + -(tau n (g * h))) + tau n (g * h) := by abel
    _ = (-(tau n g) + -(tau n h) + cOf ext pcs n (G.sset.face n 0 g) (G.sset.face n 0 h)) +
          tau n (g * h) := by rw [key]
    _ = _ := by abel

end Part3

section Part3u
variable {A : SimplicialAbGroup} {E G : SimplicialGroup} (ext : SimplicialCentralExt A E G)
  (pcs pcs' : PseudoCrossSection ext)

noncomputable def uOf (n : ℕ) (g : G.Obj n) : A.Obj n :=
  preI ext n (pcs'.sec n g * (pcs.sec n g)⁻¹)

theorem uOf_spec (n : ℕ) (g : G.Obj n) :
    ext.incl n (uOf ext pcs pcs' n g) = pcs'.sec n g * (pcs.sec n g)⁻¹ := by
  apply preI_spec
  rw [pMul, pInv, pcs.sec_proj, pcs'.sec_proj, mul_inv_cancel]

theorem uShift (tau tau' : (n : Nat) → G.Obj (n + 1) → A.Obj n)
    (htau : ∀ n g, ext.incl n (tau n g) = te ext pcs n g)
    (htau' : ∀ n g, ext.incl n (tau' n g) = te ext pcs' n g) (n : ℕ) (g : G.Obj (n + 1)) :
    tau' n g + -(tau n g) =
      uOf ext pcs pcs' n (G.sset.face n 0 g) + -(A.sset.face n 0 (uOf ext pcs pcs' (n + 1) g)) := by
  have Us : ∀ m (x : G.Obj m), pcs'.sec m x = ext.incl m (uOf ext pcs pcs' m x) * pcs.sec m x := by
    intro m x; rw [uOf_spec]; group
  have e : ext.incl n (tau' n g) = ext.incl n (uOf ext pcs pcs' n (G.sset.face n 0 g) + tau n g +
      -(A.sset.face n 0 (uOf ext pcs pcs' (n + 1) g))) := by
    rw [iAdd, iAdd, iNeg, ← ext.incl_face n 0 (by omega), htau', htau]
    unfold te
    rw [Us n (G.sset.face n 0 g), Us (n + 1) g, eFMul n 0 (by omega)]
    group
  rw [iInj ext n e]
  abel

end Part3u

theorem part2 (A : SimplicialAbGroup) (E G : SimplicialGroup)
    (ext : SimplicialCentralExt A E G) (pcs : PseudoCrossSection ext)
    (WbarA : SimplicialSetOn (WbarTuple A))
    (hWbar : (∀ n i, i ≤ n + 1 → ∀ t : WbarTuple A (n + 1),
        WbarA.face n i t = wbarFace A n i t) ∧
      (∀ n j, j ≤ n → ∀ t : WbarTuple A n,
        WbarA.deg n j t = wbarDeg A n j t)) :
    ∃ (tau : (n : Nat) → G.Obj (n + 1) → A.Obj n)
      (w : SimplicialMap G.sset WbarA),
      IsTwistingFunction A G tau ∧
      (∀ n (g : G.Obj (n + 1)),
        ext.incl n (tau n g) =
          (E.grp n).mul (pcs.sec n (G.sset.face n 0 g))
            ((E.grp n).inv (E.sset.face n 0 (pcs.sec (n + 1) g)))) ∧
      (∀ n (g : G.Obj n),
        w.app n g = twistingToWbar A G tau n g) := by
  have hs := tauOf_spec ext pcs
  refine ⟨tauOf ext pcs, ⟨twistingToWbar A G (tauOf ext pcs), ?_, ?_⟩,
    twisting ext pcs _ hs, hs, fun _ _ => rfl⟩
  · intro n i x hi
    rw [hWbar.1 n i hi]
    exact tw_face ext pcs _ hs n i x hi
  · intro n j x hj
    rw [hWbar.2 n j hj]
    exact tw_deg ext pcs _ hs n j x hj

theorem part3 (A : SimplicialAbGroup) (E G : SimplicialGroup)
    (ext : SimplicialCentralExt A E G) (pcs pcs' : PseudoCrossSection ext)
    (tau tau' : (n : Nat) → G.Obj (n + 1) → A.Obj n)
    (htau : ∀ n g, ext.incl n (tau n g) =
      (E.grp n).mul (pcs.sec n (G.sset.face n 0 g))
        ((E.grp n).inv (E.sset.face n 0 (pcs.sec (n + 1) g))))
    (htau' : ∀ n g, ext.incl n (tau' n g) =
      (E.grp n).mul (pcs'.sec n (G.sset.face n 0 g))
        ((E.grp n).inv (E.sset.face n 0 (pcs'.sec (n + 1) g)))) :
    ∃ (c : (n : Nat) → G.Obj n → G.Obj n → A.Obj n)
      (u : (n : Nat) → G.Obj n → A.Obj n),
      (∀ n, IsNorm2Cocycle (G.grp n) (A.ab n) (c n)) ∧
      (∀ n g h,
        A.sset.face n 0 (c (n + 1) g h) =
          (A.ab n).add (c n (G.sset.face n 0 g) (G.sset.face n 0 h))
            ((A.ab n).add (tau n ((G.grp (n + 1)).mul g h))
              ((A.ab n).add ((A.ab n).neg (tau n g)) ((A.ab n).neg (tau n h))))) ∧
      (∀ n g,
        ext.incl n (u n g) =
          (E.grp n).mul (pcs'.sec n g) ((E.grp n).inv (pcs.sec n g))) ∧
      (∀ n (g : G.Obj (n + 1)),
        (A.ab n).add (tau' n g) ((A.ab n).neg (tau n g)) =
          (A.ab n).add (u n (G.sset.face n 0 g))
            ((A.ab n).neg (A.sset.face n 0 (u (n + 1) g)))) :=
  ⟨cOf ext pcs, uOf ext pcs pcs', cOf_norm ext pcs, cOf_face ext pcs tau htau,
    uOf_spec ext pcs pcs', uShift ext pcs pcs' tau tau' htau htau'⟩

end OMA.X176c

theorem OMA.solution : type_of% @OMA.S_mo_264588.main :=
  ⟨fun A => ⟨OMA.X176c.wbarSS A, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
    OMA.X176c.part2, OMA.X176c.part3,
    fun Pi A gPi gA c hc => OMA.X176c.part4 gPi gA c hc,
    ⟨OMA.X176c.part5a, OMA.X176c.part5b⟩⟩

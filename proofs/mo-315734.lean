import OMAStatements.S_mo_315734
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_315734.Pf

open OMA.S_mo_315734

def phi (x : GaussianInt) : Zsqrtd (-1) := ⟨x.re, x.im⟩

lemma phi_inj {x y : OMA.S_mo_315734.GaussianInt} (h : phi x = phi y) : x = y := by
  cases x; cases y; simp only [phi, Zsqrtd.mk.injEq] at h; obtain ⟨h1, h2⟩ := h; subst h1; subst h2; rfl

lemma phi_add (x y : OMA.S_mo_315734.GaussianInt) : phi (gadd x y) = phi x + phi y := by
  cases x; cases y; ext <;> simp [phi, gadd]

lemma phi_mul (x y : OMA.S_mo_315734.GaussianInt) : phi (gmul x y) = phi x * phi y := by
  cases x; cases y; ext <;> simp [phi, gmul]; ring

lemma phi_gsum (l : List OMA.S_mo_315734.GaussianInt) : phi (gsum l) = (l.map phi).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [gsum, phi_add, ih]

lemma sum_allF2 {M : Type} [AddCommMonoid M] : ∀ (n : Nat) (f : (Fin n → Bool) → M),
    ((allF2 n).map f).sum = ∑ v, f v
  | 0, f => by
    simp only [allF2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [Fintype.sum_unique]; congr 1
  | n + 1, f => by
    simp only [allF2, List.map_append, List.map_map, List.sum_append]
    rw [sum_allF2 n, sum_allF2 n]
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool, add_comm]
    rfl

def splitEquiv (n1 n2 : Nat) : (Fin n1 → Bool) × (Fin n2 → Bool) ≃ (Fin (n1 + n2) → Bool) where
  toFun p := Fin.append p.1 p.2
  invFun x := (projLeft x, projRight x)
  left_inv p := by
    obtain ⟨u, v⟩ := p
    ext i
    · simp only [projLeft]; exact Fin.append_left u v i
    · simp only [projRight]; exact Fin.append_right u v i
  right_inv x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · show Fin.append (projLeft x) (projRight x) (Fin.castAdd n2 j) = _
      rw [Fin.append_left]; rfl
    · show Fin.append (projLeft x) (projRight x) (Fin.natAdd n1 j) = _
      rw [Fin.append_right]; rfl

lemma powI_add (a b : Fin 4) : phi (powI (z4Add a b)) = phi (powI a) * phi (powI b) := by
  fin_cases a <;> fin_cases b <;> rfl

lemma gauss_phi {n : Nat} (Q : PinMinusQuadForm n) : phi (gaussSum Q) = ∑ v, phi (powI (Q.q v)) := by
  unfold gaussSum; rw [phi_gsum, List.map_map, sum_allF2]; rfl

lemma mult {n1 n2 : Nat} (Q1 : PinMinusQuadForm n1) (Q2 : PinMinusQuadForm n2) :
    gaussSum (quadDirectSum Q1 Q2) = gmul (gaussSum Q1) (gaussSum Q2) := by
  apply phi_inj
  rw [phi_mul, gauss_phi, gauss_phi, gauss_phi, Finset.sum_mul_sum,
    ← (splitEquiv n1 n2).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  show phi (powI (z4Add (Q1.q (projLeft (Fin.append u v))) (Q2.q (projRight (Fin.append u v))))) = _
  rw [powI_add]
  have h := (splitEquiv n1 n2).left_inv (u, v)
  simp only [splitEquiv, Prod.mk.injEq] at h
  rw [h.1, h.2]

lemma nogo (G : Type) (gG : GroupData G) (pi : SurjGroupHom gG z2Group) :
    ∃ a b : G, gG.mul (gG.mul a b) (gG.inv a) = gG.inv b ∧
      pi.toFun a = ⟨1, by decide⟩ ∧ pi.toFun b = ⟨0, by decide⟩ := by
  obtain ⟨a, ha⟩ := pi.surjective ⟨1, by decide⟩
  have hinv : gG.inv gG.one = gG.one := by
    have := gG.mul_left_inv gG.one; rwa [gG.mul_one] at this
  have hpi : pi.toFun gG.one = ⟨0, by decide⟩ := by
    have h := pi.map_mul gG.one gG.one
    rw [gG.mul_one] at h
    revert h
    generalize pi.toFun gG.one = t
    intro h
    apply Fin.ext
    have h2 : t.val = (t.val + t.val) % 2 := congrArg Fin.val h
    show t.val = 0
    omega
  refine ⟨a, gG.one, ?_, ha, hpi⟩
  rw [gG.mul_one, gG.mul_right_inv, hinv]

lemma chi_even (k : Fin 8) : (∀ m : Fin 8, 2 ∣ m.val → abkCharTrivialOn k m) ↔ 4 ∣ k.val := by
  unfold abkCharTrivialOn; revert k; decide

lemma chi_four (k : Fin 8) : (∀ m : Fin 8, 4 ∣ m.val → abkCharTrivialOn k m) ↔ 2 ∣ k.val := by
  unfold abkCharTrivialOn; revert k; decide

lemma chi_H (H : Fin 8 → Prop) (h2 : H ⟨2, by decide⟩) (hev : ∀ m : Fin 8, H m → 2 ∣ m.val)
    (k : Fin 8) : (∀ m : Fin 8, H m → abkCharTrivialOn k m) ↔ 4 ∣ k.val := by
  constructor
  · intro h
    have := h _ h2
    unfold abkCharTrivialOn at this
    simp only at this
    omega
  · intro hk m hm
    exact (chi_even k).2 hk m (hev m hm)

end OMA.S_mo_315734.Pf

open OMA.S_mo_315734 in
theorem OMA.solution : type_of% @OMA.S_mo_315734.main := by
  refine ⟨⟨fun Q1 Q2 => OMA.S_mo_315734.Pf.mult Q1 Q2, by decide, by decide, by decide, by decide,
    by decide, ⟨fun _ => true, by unfold IsWuVector; decide, by decide⟩, ⟨fun _ => true, by unfold IsWuVector; decide, by decide⟩,
    ⟨fun _ => false, by unfold IsWuVector; decide, fun _ => rfl, by decide⟩⟩,
    ⟨by decide, ⟨⟨1, by decide⟩, ⟨0, by decide⟩, by decide, by decide, by decide⟩,
      OMA.S_mo_315734.Pf.chi_even⟩,
    ⟨OMA.S_mo_315734.Pf.nogo, OMA.S_mo_315734.Pf.chi_H, by unfold abkCharTrivialOn; decide, by unfold abkCharTrivialOn; decide⟩,
    OMA.S_mo_315734.Pf.chi_four⟩

import OMAStatements.S_mo_468373
import Mathlib
-- Credit: @pankajarm

namespace X211W4B

open OMA.S_mo_468373

theorem sharp (v1 v2 v3 : Vec3) (hdet : det3 v1 v2 v3 ≠ 0) (m : Vec3)
    (h1 : inDualCone v1 v2 v3 m) (h2 : inDualCone v1 v2 v3 (vecNeg m)) : m = (0, 0, 0) := by
  obtain ⟨a1, b1, c1⟩ := v1
  obtain ⟨a2, b2, c2⟩ := v2
  obtain ⟨a3, b3, c3⟩ := v3
  obtain ⟨x, y, z⟩ := m
  simp only [inDualCone, dot3, vecNeg] at h1 h2
  simp only [det3] at hdet
  have d1 : x * a1 + y * b1 + z * c1 = 0 := by linarith [h1.1, h2.1]
  have d2 : x * a2 + y * b2 + z * c2 = 0 := by linarith [h1.2.1, h2.2.1]
  have d3 : x * a3 + y * b3 + z * c3 = 0 := by linarith [h1.2.2, h2.2.2]
  have ex : (a1 * (b2 * c3 - c2 * b3) - b1 * (a2 * c3 - c2 * a3) + c1 * (a2 * b3 - b2 * a3)) * x = 0 := by
    linear_combination (b2 * c3 - c2 * b3) * d1 - (b1 * c3 - c1 * b3) * d2 + (b1 * c2 - c1 * b2) * d3
  have ey : (a1 * (b2 * c3 - c2 * b3) - b1 * (a2 * c3 - c2 * a3) + c1 * (a2 * b3 - b2 * a3)) * y = 0 := by
    linear_combination -(a2 * c3 - c2 * a3) * d1 + (a1 * c3 - c1 * a3) * d2 - (a1 * c2 - c1 * a2) * d3
  have ez : (a1 * (b2 * c3 - c2 * b3) - b1 * (a2 * c3 - c2 * a3) + c1 * (a2 * b3 - b2 * a3)) * z = 0 := by
    linear_combination (a2 * b3 - b2 * a3) * d1 - (a1 * b3 - b1 * a3) * d2 + (a1 * b2 - b1 * a2) * d3
  rcases mul_eq_zero.mp ex with h | hx
  · exact absurd h hdet
  rcases mul_eq_zero.mp ey with h | hy
  · exact absurd h hdet
  rcases mul_eq_zero.mp ez with h | hz
  · exact absurd h hdet
  rw [hx, hy, hz]

section Dom

variable (D : IntDomain)

theorem d_add_zero (a : D.Carrier) : D.add a D.zero = a := by
  rw [D.add_comm, D.zero_add]

theorem d_self_eq (x : D.Carrier) (h : x = D.add x x) : x = D.zero := by
  have h2 : D.add (D.add x x) (D.neg x) = x := by
    rw [D.add_assoc, D.add_neg, d_add_zero]
  rw [← h, D.add_neg] at h2
  exact h2.symm

theorem d_mul_zero (a : D.Carrier) : D.mul a D.zero = D.zero := by
  apply d_self_eq
  conv_lhs => rw [← D.zero_add D.zero]
  rw [D.mul_add]

theorem sum_zero (h : Vec3 → D.Carrier) (l : List Vec3) (hz : ∀ x ∈ l, h x = D.zero) :
    sumList D h l = D.zero := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [sumList]
    rw [hz a (by simp), ih (fun x hx => hz x (by simp [hx])), D.zero_add]

theorem sum_single (h : Vec3 → D.Carrier) (l : List Vec3) (hl : NoDup l) (a : Vec3)
    (ha : a ∈ l) (hz : ∀ x ∈ l, x ≠ a → h x = D.zero) : sumList D h l = h a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [sumList]
    by_cases hb : b = a
    · subst hb
      rw [sum_zero D h l (fun x hx => hz x (by simp [hx]) (fun e => hl.1 (e ▸ hx))),
        d_add_zero]
    · have ha' : a ∈ l := by
        rcases List.mem_cons.mp ha with e | e
        · exact absurd e.symm hb
        · exact e
      rw [hz b (by simp) hb, D.zero_add, ih hl.2 ha' (fun x hx => hz x (by simp [hx]))]

end Dom

abbrev LK := ℤ ×ₗ (ℤ ×ₗ ℤ)

/-- lexicographic key -/
def key (m : Vec3) : LK := toLex (m.1, toLex (m.2.1, m.2.2))

theorem key_add (a b : Vec3) : key (a + b) = key a + key b := rfl

theorem key_inj (a b : Vec3) (h : key a = key b) : a = b := by
  simp [key] at h; ext <;> simp_all

theorem vecSub_eq (a b : Vec3) : vecSub a b = a - b := rfl

theorem extreme {D : IntDomain} {v1 v2 v3 : Vec3} (f g : MonoidAlgElem D v1 v2 v3)
    (a b : Vec3) (ha : a ∈ f.supp) (hb : b ∈ g.supp)
    (hu : ∀ x ∈ f.supp, ∀ y ∈ g.supp, x + y = a + b → x = a) :
    mulCoeff f g (a + b) = D.mul (f.coeff a) (g.coeff b) ∧
      D.mul (f.coeff a) (g.coeff b) ≠ D.zero := by
  refine ⟨?_, ?_⟩
  · unfold mulCoeff
    rw [sum_single D _ f.supp f.supp_nodup a ha]
    · rw [vecSub_eq, add_sub_cancel_left]
    · intro x hx hxa
      have : g.coeff (vecSub (a + b) x) = D.zero := by
        apply g.supp_zero
        intro hy
        apply hxa
        apply hu x hx _ hy
        rw [vecSub_eq, add_sub_cancel]
      rw [this, d_mul_zero]
  · intro h
    rcases D.mul_eq_zero _ _ h with h' | h'
    · exact f.supp_nonzero a ha h'
    · exact g.supp_nonzero b hb h'

theorem supp_ne {D : IntDomain} {v1 v2 v3 : Vec3} (f g : MonoidAlgElem D v1 v2 v3)
    (hfg : ∀ m, mulCoeff f g m = if m = (0, 0, 0) then D.one else D.zero) :
    f.supp ≠ [] ∧ g.supp ≠ [] := by
  have h0 := hfg (0, 0, 0)
  simp only [if_true] at h0
  refine ⟨fun hf => ?_, fun hg => ?_⟩
  · unfold mulCoeff at h0
    rw [hf] at h0
    exact D.zero_ne_one h0
  · unfold mulCoeff at h0
    rw [sum_zero D _ f.supp (fun x _ => by
      rw [g.supp_zero _ (by rw [hg]; simp), d_mul_zero])] at h0
    exact D.zero_ne_one h0

theorem units {v1 v2 v3 : Vec3} (hdet : det3 v1 v2 v3 ≠ 0) (D : IntDomain)
    (f g : MonoidAlgElem D v1 v2 v3)
    (hfg : ∀ m, mulCoeff f g m = if m = (0, 0, 0) then D.one else D.zero) :
    (∀ m, m ≠ (0, 0, 0) → f.coeff m = D.zero) ∧
      D.mul (f.coeff (0, 0, 0)) (g.coeff (0, 0, 0)) = D.one := by
  obtain ⟨hf, hg⟩ := supp_ne f g hfg
  have hfn : f.supp.toFinset.Nonempty := by
    rw [List.toFinset_nonempty_iff]; exact hf
  have hgn : g.supp.toFinset.Nonempty := by
    rw [List.toFinset_nonempty_iff]; exact hg
  obtain ⟨a, ha, haM⟩ := Finset.exists_max_image _ key hfn
  obtain ⟨b, hb, hbM⟩ := Finset.exists_max_image _ key hgn
  obtain ⟨a', ha', ha'M⟩ := Finset.exists_min_image _ key hfn
  obtain ⟨b', hb', hb'M⟩ := Finset.exists_min_image _ key hgn
  rw [List.mem_toFinset] at ha hb ha' hb'
  have hmax := extreme f g a b ha hb (by
    intro x hx y hy hxy
    by_contra hne
    have h1 : key x < key a := lt_of_le_of_ne (haM x (List.mem_toFinset.mpr hx))
      (fun e => hne (key_inj _ _ e))
    have h2 : key y ≤ key b := hbM y (List.mem_toFinset.mpr hy)
    have h3 := add_lt_add_of_lt_of_le h1 h2
    rw [← key_add, ← key_add, hxy] at h3
    exact lt_irrefl _ h3)
  have hmin := extreme f g a' b' ha' hb' (by
    intro x hx y hy hxy
    by_contra hne
    have h1 : key a' < key x := lt_of_le_of_ne (ha'M x (List.mem_toFinset.mpr hx))
      (fun e => hne (key_inj _ _ e).symm)
    have h2 : key b' ≤ key y := hb'M y (List.mem_toFinset.mpr hy)
    have h3 := add_lt_add_of_lt_of_le h1 h2
    rw [← key_add, ← key_add, hxy] at h3
    exact lt_irrefl _ h3)
  have hab : a + b = 0 := by
    by_contra hne
    have := hfg (a + b)
    rw [if_neg (by intro e; exact hne e), hmax.1] at this
    exact hmax.2 this
  have hab' : a' + b' = 0 := by
    by_contra hne
    have := hfg (a' + b')
    rw [if_neg (by intro e; exact hne e), hmin.1] at this
    exact hmin.2 this
  have hkaa : key a = key a' := by
    have e1 : key a + key b = key a' + key b' := by
      rw [← key_add, ← key_add, hab, hab']
    have l1 : key a' ≤ key a := ha'M a (List.mem_toFinset.mpr ha)
    have l2 : key b' ≤ key b := hb'M b (List.mem_toFinset.mpr hb)
    by_contra hne
    have := add_lt_add_of_lt_of_le (lt_of_le_of_ne l1 (Ne.symm hne)) l2
    rw [e1] at this
    exact lt_irrefl _ this
  have hall : ∀ x ∈ f.supp, x = a := by
    intro x hx
    apply key_inj
    exact le_antisymm (haM x (List.mem_toFinset.mpr hx))
      (hkaa ▸ ha'M x (List.mem_toFinset.mpr hx))
  have hb_eq : b = -a := eq_neg_of_add_eq_zero_right hab
  have ha0 : a = (0, 0, 0) := by
    apply sharp v1 v2 v3 hdet a (f.supp_cone a ha)
    have : vecNeg a = b := by rw [hb_eq]; rfl
    rw [this]
    exact g.supp_cone b hb
  have hb0 : b = (0, 0, 0) := by rw [hb_eq, ha0]; rfl
  refine ⟨fun m hm => f.supp_zero m (fun hmem => hm ((hall m hmem).trans ha0)), ?_⟩
  have := hfg (a + b)
  rw [hmax.1, ha0, hb0] at this
  rw [this]
  rfl

/-- simple iso helpers -/
def homComp {G H K : AbGroup} (φ : AbHom G H) (ψ : AbHom H K) : AbHom G K where
  toFun x := ψ.toFun (φ.toFun x)
  map_zero := by rw [φ.map_zero, ψ.map_zero]
  map_add a b := by rw [φ.map_add, ψ.map_add]

theorem iso_refl (G : AbGroup) : AbIso G G :=
  ⟨⟨id, rfl, fun _ _ => rfl⟩, fun _ _ h => h, fun y => ⟨y, rfl⟩⟩

theorem iso_trans {G H K : AbGroup} (h1 : AbIso G H) (h2 : AbIso H K) : AbIso G K := by
  obtain ⟨φ, hi1, hs1⟩ := h1
  obtain ⟨ψ, hi2, hs2⟩ := h2
  refine ⟨homComp φ ψ, fun x y h => hi1 _ _ (hi2 _ _ h), fun z => ?_⟩
  obtain ⟨y, rfl⟩ := hs2 z
  obtain ⟨x, rfl⟩ := hs1 y
  exact ⟨x, rfl⟩

theorem grp_add_neg_eq (G : AbGroup) (x y : G.Carrier) (h : G.add x (G.neg y) = G.zero) :
    x = y := by
  have hny : G.add (G.neg y) y = G.zero := by rw [G.add_comm, G.add_neg]
  calc x = G.add x G.zero := by rw [G.add_comm, G.zero_add]
    _ = G.add (G.add x (G.neg y)) y := by rw [G.add_assoc, hny]
    _ = y := by rw [h, G.zero_add]

theorem hom_neg {G H : AbGroup} (φ : AbHom G H) (y : G.Carrier) :
    φ.toFun (G.neg y) = H.neg (φ.toFun y) := by
  have h1 : H.add (φ.toFun y) (φ.toFun (G.neg y)) = H.zero := by
    rw [← φ.map_add, G.add_neg, φ.map_zero]
  have h2 : H.add (φ.toFun (G.neg y)) (φ.toFun y) = H.zero := by rw [H.add_comm, h1]
  calc φ.toFun (G.neg y) = H.add (φ.toFun (G.neg y)) H.zero := by rw [H.add_comm, H.zero_add]
    _ = H.add (H.add (φ.toFun (G.neg y)) (φ.toFun y)) (H.neg (φ.toFun y)) := by
        rw [H.add_assoc, H.add_neg]
    _ = H.neg (φ.toFun y) := by rw [h2, H.zero_add]

theorem inj_of_ker {G H : AbGroup} (φ : AbHom G H) (hk : ∀ x, φ.toFun x = H.zero → x = G.zero) :
    ∀ x y, φ.toFun x = φ.toFun y → x = y := by
  intro x y h
  apply grp_add_neg_eq
  apply hk
  rw [φ.map_add, hom_neg, h, H.add_neg]

theorem cast_zero (S : CoHomSS) {r : Nat} {p q p' q' : Int} (hp : p' = p) (hq : q' = q)
    (h : (S.E r p' q').Carrier = (S.E r p q).Carrier) :
    cast h (S.E r p' q').zero = (S.E r p q).zero := by
  subst hp; subst hq; rfl

theorem part2 :
    (∀ (Sbase SX : CoHomSS) (Φ : CoHomSSHom Sbase SX),
      (∀ x : (SX.E 2 0 (-1)).Carrier, ∃ y : (Sbase.E 2 0 (-1)).Carrier,
        (Φ.map 2 0 (-1)).toFun y = x) →
      (∀ z : (Sbase.E 2 2 (-2)).Carrier, z = (Sbase.E 2 2 (-2)).zero) →
      ∀ x : (SX.E 2 0 (-1)).Carrier, (SX.d 2 0 (-1)).toFun x = (SX.E 2 2 (-2)).zero) := by
  intro Sbase SX Φ hs hz x
  obtain ⟨y, rfl⟩ := hs x
  rw [Φ.comm_d]
  have : (Sbase.d 2 0 (-1)).toFun y = (Sbase.E 2 2 (-2)).zero := hz _
  rw [this]
  exact (Φ.map 2 2 (-2)).map_zero

theorem step_iso (S : CoHomSS)
    (hv : ∀ (r : Nat) (p q : Int), (p < 0 ∨ p > 3) → ∀ x : (S.E r p q).Carrier, x = (S.E r p q).zero)
    (hd : ∀ x : (S.E 2 0 (-1)).Carrier, (S.d 2 0 (-1)).toFun x = (S.E 2 2 (-2)).zero)
    (r : Nat) (hr : 2 ≤ r) : AbIso (S.E r 2 (-2)) (S.E (r + 1) 2 (-2)) := by
  have hout : ∀ x : (S.E r 2 (-2)).Carrier,
      (S.d r 2 (-2)).toFun x = (S.E r (2 + r) (-2 - r + 1)).zero :=
    fun x => hv r (2 + r) (-2 - r + 1) (Or.inr (by omega)) _
  have hin : ∀ y : (S.E r (2 - r) (-2 + r - 1)).Carrier,
      (S.d r (2 - r) (-2 + r - 1)).toFun y = (S.E r (2 - r + r) (-2 + r - 1 - r + 1)).zero := by
    intro y
    rcases Nat.lt_or_ge r 3 with h3 | h3
    · obtain rfl : r = 2 := by omega
      exact hd y
    · rw [hv r (2 - r) (-2 + r - 1) (Or.inl (by omega)) y]
      exact (S.d r (2 - r) (-2 + r - 1)).map_zero
  let φ : AbHom (S.E r 2 (-2)) (S.E (r + 1) 2 (-2)) :=
    { toFun := fun x => S.proj r 2 (-2) ⟨x, hout x⟩
      map_zero := S.proj_zero r 2 (-2)
      map_add := fun a b => S.proj_add r 2 (-2) a b (hout a) (hout b) }
  refine ⟨φ, inj_of_ker φ ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy⟩ := S.proj_ker r 2 (-2) x (hout x) hx
    rw [← hy, hin y]
    exact cast_zero S (by omega) (by omega) _
  · intro z
    obtain ⟨x, hx, h⟩ := S.proj_surj r 2 (-2) z
    exact ⟨x, h⟩

theorem part3 :
    (∀ (S : CoHomSS),
      (∀ (r : Nat) (p q : Int), (p < 0 ∨ p > 3) → ∀ x : (S.E r p q).Carrier, x = (S.E r p q).zero) →
      ((∀ x : (S.E 2 0 (-1)).Carrier, (S.d 2 0 (-1)).toFun x = (S.E 2 2 (-2)).zero) →
        ∀ r : Nat, 2 ≤ r → AbIso (S.E 2 2 (-2)) (S.E r 2 (-2))) ∧
      ((∀ x : (S.E 2 3 (-3)).Carrier, x = (S.E 2 3 (-3)).zero) →
        ∀ r : Nat, 2 ≤ r → ∀ x : (S.E r 3 (-3)).Carrier, x = (S.E r 3 (-3)).zero)) := by
  intro S hv
  refine ⟨fun hd r hr => ?_, fun h0 r hr => ?_⟩
  · induction r, hr using Nat.le_induction with
    | base => exact iso_refl _
    | succ n hn ih => exact iso_trans ih (step_iso S hv hd n hn)
  · induction r, hr using Nat.le_induction with
    | base => exact h0
    | succ n hn ih =>
      intro z
      obtain ⟨x, hx, h⟩ := S.proj_surj n 3 (-3) z
      have hx0 : x = (S.E n 3 (-3)).zero := ih x
      subst hx0
      rw [← h]
      exact S.proj_zero n 3 (-3)

end X211W4B

theorem OMA.solution : type_of% @OMA.S_mo_468373.main :=
  ⟨fun v1 v2 v3 hdet => ⟨X211W4B.sharp v1 v2 v3 hdet, X211W4B.units hdet⟩,
    X211W4B.part2, X211W4B.part3⟩

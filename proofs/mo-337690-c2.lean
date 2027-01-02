import OMAStatements.S_mo_337690_c2
import Mathlib

namespace Sol337690
open OMA.S_mo_337690_c2 Pointwise

variable (k l m : ℕ)

abbrev x : Small k l m := PresentedGroup.of 0
abbrev y : Small k l m := PresentedGroup.of 1
abbrev X : Big k l m := PresentedGroup.of 0
abbrev Y : Big k l m := PresentedGroup.of 1

theorem rx : x k l m ^ k = 1 :=
  PresentedGroup.one_of_mem (rels := relsSmall k l m) (x := FreeGroup.of 0 ^ k) (by simp [relsSmall])
theorem ry : y k l m ^ l = 1 :=
  PresentedGroup.one_of_mem (rels := relsSmall k l m) (x := FreeGroup.of 1 ^ l) (by simp [relsSmall])
theorem rxy : (((y k l m)⁻¹ * x k l m * y k l m) * ((x k l m)⁻¹ * y k l m * x k l m)) ^ m = 1 :=
  PresentedGroup.one_of_mem (rels := relsSmall k l m)
    (x := (((FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1) *
      ((FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0)) ^ m) (by simp [relsSmall])

theorem rX : X k l m ^ k = 1 :=
  PresentedGroup.one_of_mem (rels := relsBig k l m) (x := FreeGroup.of 0 ^ k) (by simp [relsBig])
theorem rY : Y k l m ^ l = 1 :=
  PresentedGroup.one_of_mem (rels := relsBig k l m) (x := FreeGroup.of 1 ^ l) (by simp [relsBig])
theorem rXY : (((Y k l m)⁻¹ * X k l m * Y k l m) * ((X k l m)⁻¹ * Y k l m * X k l m)) ^ m = 1 :=
  PresentedGroup.one_of_mem (rels := relsBig k l m)
    (x := (((FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1) *
      ((FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0)) ^ m) (by simp [relsBig])
theorem rT : tee k l m ^ 2 = 1 :=
  PresentedGroup.one_of_mem (rels := relsBig k l m) (x := FreeGroup.of 2 ^ 2) (by simp [relsBig])
theorem rTX : (tee k l m)⁻¹ * X k l m * tee k l m * X k l m = 1 :=
  PresentedGroup.one_of_mem (rels := relsBig k l m)
    (x := (FreeGroup.of 2)⁻¹ * FreeGroup.of 0 * FreeGroup.of 2 * FreeGroup.of 0) (by simp [relsBig])
theorem rTY : (tee k l m)⁻¹ * Y k l m * tee k l m * Y k l m = 1 :=
  PresentedGroup.one_of_mem (rels := relsBig k l m)
    (x := (FreeGroup.of 2)⁻¹ * FreeGroup.of 1 * FreeGroup.of 2 * FreeGroup.of 1) (by simp [relsBig])

variable {k l m}

def liftS {G : Type*} [Group G] (a b : G) (h1 : a ^ k = 1) (h2 : b ^ l = 1)
    (h3 : ((b⁻¹ * a * b) * (a⁻¹ * b * a)) ^ m = 1) : Small k l m →* G :=
  PresentedGroup.toGroup (rels := relsSmall k l m) (f := ![a, b]) (by
    intro r hr
    simp only [relsSmall, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl <;> simpa)

def liftB {G : Type*} [Group G] (a b t : G) (h1 : a ^ k = 1) (h2 : b ^ l = 1)
    (h3 : ((b⁻¹ * a * b) * (a⁻¹ * b * a)) ^ m = 1) (h4 : t ^ 2 = 1) (h5 : t⁻¹ * a * t * a = 1)
    (h6 : t⁻¹ * b * t * b = 1) : Big k l m →* G :=
  PresentedGroup.toGroup (rels := relsBig k l m) (f := ![a, b, t]) (by
    intro r hr
    simp only [relsBig, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simpa)

def jj : Small k l m →* Big k l m := liftS (X k l m) (Y k l m) (rX k l m) (rY k l m) (rXY k l m)

theorem jj0 : jj (x k l m) = X k l m := by simp [jj, liftS]
theorem jj1 : jj (y k l m) = Y k l m := by simp [jj, liftS]

def sg : Small k l m →* Small k l m :=
  liftS (x k l m)⁻¹ (y k l m)⁻¹ (by simp [rx]) (by simp [ry]) (by
    have h := rxy k l m
    have e : (((y k l m)⁻¹⁻¹ * (x k l m)⁻¹ * (y k l m)⁻¹) * ((x k l m)⁻¹⁻¹ * (y k l m)⁻¹ * (x k l m)⁻¹)) =
        (y k l m) * (((y k l m)⁻¹ * x k l m * y k l m) * ((x k l m)⁻¹ * y k l m * x k l m))⁻¹ *
          (y k l m)⁻¹ := by group
    rw [e, conj_pow, inv_pow, h]; simp)

theorem sg0 : sg (x k l m) = (x k l m)⁻¹ := by simp [sg, liftS]
theorem sg1 : sg (y k l m) = (y k l m)⁻¹ := by simp [sg, liftS]

theorem sgsg : (sg (k := k) (l := l) (m := m)).comp sg = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro i
  fin_cases i
  · change sg (sg (x k l m)) = x k l m
    rw [sg0, map_inv, sg0, inv_inv]
  · change sg (sg (y k l m)) = y k l m
    rw [sg1, map_inv, sg1, inv_inv]

def sA : MulAut (Small k l m) :=
  MonoidHom.toMulEquiv sg sg sgsg sgsg

theorem sA2 : (sA (k := k) (l := l) (m := m)) ^ 2 = 1 := by
  rw [pow_two]
  ext a
  exact DFunLike.congr_fun sgsg a

theorem sAi : (sA (k := k) (l := l) (m := m))⁻¹ = sA :=
  inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact sA2)

abbrev Hol (k l m : ℕ) := Small k l m ⋊[MonoidHom.id (MulAut (Small k l m))] MulAut (Small k l m)

theorem conjT (a : Small k l m) :
    ((SemidirectProduct.inr sA : Hol k l m))⁻¹ * SemidirectProduct.inl a * SemidirectProduct.inr sA =
      SemidirectProduct.inl (sg a) := by
  rw [← map_inv, sAi]
  have := SemidirectProduct.inl_aut (φ := MonoidHom.id (MulAut (Small k l m))) sA a
  rw [sAi] at this
  exact this.symm

def phi : Big k l m →* Hol k l m :=
  liftB (SemidirectProduct.inl (x k l m)) (SemidirectProduct.inl (y k l m)) (SemidirectProduct.inr sA)
    (by rw [← map_pow, rx, map_one]) (by rw [← map_pow, ry, map_one])
    (by simp only [← map_inv, ← map_mul, ← map_pow, rxy, map_one])
    (by rw [← map_pow, sA2, map_one])
    (by rw [conjT, sg0, ← map_mul]; simp) (by rw [conjT, sg1, ← map_mul]; simp)

theorem phi_jj : (phi (k := k) (l := l) (m := m)).comp jj = SemidirectProduct.inl := by
  apply PresentedGroup.ext
  intro i
  fin_cases i
  · change phi (jj (x k l m)) = _
    rw [jj0]; simp [phi, liftB]
  · change phi (jj (y k l m)) = _
    rw [jj1]; simp [phi, liftB]

theorem jinj : Function.Injective (jj (k := k) (l := l) (m := m)) := by
  intro a b h
  have := congrArg phi h
  have e := fun c => DFunLike.congr_fun (phi_jj (k := k) (l := l) (m := m)) c
  simp only [MonoidHom.comp_apply] at e
  rw [e, e] at this
  exact SemidirectProduct.inl_injective this

def sn : Big k l m →* ℤˣ := liftB 1 1 (-1) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

theorem snT : sn (tee k l m) = -1 := by simp [sn, liftB, tee]

theorem sn_jj (a : Small k l m) : sn (jj a) = 1 := by
  have : (sn (k := k) (l := l) (m := m)).comp jj = 1 := by
    apply PresentedGroup.ext
    intro i
    fin_cases i
    · change sn (jj (x k l m)) = _
      rw [jj0]; simp [sn, liftB]
    · change sn (jj (y k l m)) = _
      rw [jj1]; simp [sn, liftB]
  exact DFunLike.congr_fun this a

theorem TT : tee k l m * tee k l m = 1 := by rw [← pow_two]; exact rT k l m
theorem Tinv : (tee k l m)⁻¹ = tee k l m := inv_eq_of_mul_eq_one_left TT

theorem T_jj (a : Small k l m) : tee k l m * jj a = jj (sg a) * tee k l m := by
  have : ((MulAut.conj (tee k l m)).toMonoidHom).comp jj = (jj (k := k) (l := l) (m := m)).comp sg := by
    apply PresentedGroup.ext
    intro i
    fin_cases i
    · change tee k l m * jj (x k l m) * (tee k l m)⁻¹ = jj (sg (x k l m))
      rw [sg0, map_inv, jj0]
      have := rTX k l m
      rw [Tinv] at this ⊢
      exact eq_inv_of_mul_eq_one_left this
    · change tee k l m * jj (y k l m) * (tee k l m)⁻¹ = jj (sg (y k l m))
      rw [sg1, map_inv, jj1]
      have := rTY k l m
      rw [Tinv] at this ⊢
      exact eq_inv_of_mul_eq_one_left this
  have h := DFunLike.congr_fun this a
  change tee k l m * jj a * (tee k l m)⁻¹ = jj (sg a) at h
  rw [← h]; group

/-- every element is `j a` or `j a * T` -/
theorem decomp (g : Big k l m) : ∃ a, g = jj a ∨ g = jj a * tee k l m := by
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := relsBig k l m))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  have step : ∀ i : Fin 3, ∀ h : Big k l m, (∃ a, h = jj a ∨ h = jj a * tee k l m) →
      ∃ a, PresentedGroup.of i * h = jj a ∨ PresentedGroup.of i * h = jj a * tee k l m := by
    intro i h hh
    obtain ⟨a, ha⟩ := hh
    fin_cases i
    · refine ⟨x k l m * a, ?_⟩
      rw [map_mul, jj0]
      rcases ha with rfl | rfl
      · left; rfl
      · right; rw [mul_assoc]; rfl
    · refine ⟨y k l m * a, ?_⟩
      rw [map_mul, jj1]
      rcases ha with rfl | rfl
      · left; rfl
      · right; rw [mul_assoc]; rfl
    · refine ⟨sg a, ?_⟩
      change tee k l m * h = _ ∨ tee k l m * h = _
      rcases ha with rfl | rfl
      · right; exact T_jj a
      · left; rw [← mul_assoc, T_jj, mul_assoc, TT, mul_one]
  have stepi : ∀ i : Fin 3, ∀ h : Big k l m, (∃ a, h = jj a ∨ h = jj a * tee k l m) →
      ∃ a, (PresentedGroup.of i)⁻¹ * h = jj a ∨ (PresentedGroup.of i)⁻¹ * h = jj a * tee k l m := by
    intro i h hh
    obtain ⟨a, ha⟩ := id hh
    fin_cases i
    · refine ⟨(x k l m)⁻¹ * a, ?_⟩
      rw [map_mul, map_inv, jj0]
      rcases ha with rfl | rfl
      · left; rfl
      · right; rw [mul_assoc]; rfl
    · refine ⟨(y k l m)⁻¹ * a, ?_⟩
      rw [map_mul, map_inv, jj1]
      rcases ha with rfl | rfl
      · left; rfl
      · right; rw [mul_assoc]; rfl
    · have := step 2 h hh
      change ∃ a, (tee k l m)⁻¹ * h = jj a ∨ (tee k l m)⁻¹ * h = jj a * tee k l m
      rw [Tinv]; exact this
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨1, Or.inl (by simp)⟩
  | mul_left z hz w _ ih =>
    obtain ⟨i, rfl⟩ := hz
    exact step i w ih
  | inv_mul_cancel z hz w _ ih =>
    obtain ⟨i, rfl⟩ := hz
    exact stepi i w ih

theorem mem_iff (g : Big k l m) : g ∈ (jj (k := k) (l := l) (m := m)).range ↔ sn g = 1 := by
  constructor
  · rintro ⟨a, rfl⟩; exact sn_jj a
  · intro h
    obtain ⟨a, rfl | rfl⟩ := decomp g
    · exact ⟨a, rfl⟩
    · rw [map_mul, sn_jj, snT] at h
      exact absurd h (by decide)

theorem range_ker : (jj (k := k) (l := l) (m := m)).range = sn.ker := by
  ext g; rw [mem_iff, MonoidHom.mem_ker]

theorem not_mem_iff (g : Big k l m) : g ∉ (jj (k := k) (l := l) (m := m)).range ↔ sn g = -1 := by
  rw [mem_iff]
  rcases Int.units_eq_one_or (sn g) with h | h <;> rw [h] <;> decide

theorem two_of {G : Type*} [Group G] (f : G →* ℤˣ) (g : G) (hg : f g = -1) : f.ker.index = 2 := by
  rw [Subgroup.index_ker, (MonoidHom.range_eq_top (f := f)).2 ?_]
  · simp
  · intro u
    rcases Int.units_eq_one_or u with h | h
    · exact ⟨1, by rw [h, map_one]⟩
    · exact ⟨g, by rw [h, hg]⟩

end Sol337690

open Sol337690 OMA.S_mo_337690_c2 Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_337690_c2.main := by
  intro k l m
  refine ⟨jj, jj0, jj1, jinj, ?_, ?_, ?_⟩
  · rw [range_ker]; exact two_of sn _ snT
  · rw [not_mem_iff, snT]
  intro S _
  have key : ∀ s : S, (∃ g ∈ MulAction.stabilizer (Big k l m) s, g ∉ (jj (k := k) (l := l) (m := m)).range) →
      MulAction.orbit (jj (k := k) (l := l) (m := m)).range s =
        MulAction.orbit (jj (k := k) (l := l) (m := m)).range (tee k l m • s) := by
    rintro s ⟨g, hg, hn⟩
    rw [MulAction.orbit_eq_iff]
    refine ⟨⟨g * (tee k l m)⁻¹, ?_⟩, ?_⟩
    · rw [mem_iff, map_mul, map_inv, snT, (not_mem_iff g).1 hn]; decide
    · change (g * (tee k l m)⁻¹) • tee k l m • s = s
      rw [smul_smul, inv_mul_cancel_right]; exact hg
  refine ⟨?_, ?_, fun s => ⟨?_, ⟨?_, key s⟩, ?_, ?_⟩⟩
  · intro D hD
    rw [Set.eq_univ_iff_forall] at hD ⊢
    intro s
    obtain ⟨g, hg⟩ := Set.mem_iUnion.1 (hD s)
    obtain ⟨d, hd, rfl⟩ := hg
    obtain ⟨a, rfl | rfl⟩ := decomp g
    · exact Set.mem_iUnion.2 ⟨a, d, Or.inl hd, rfl⟩
    · refine Set.mem_iUnion.2 ⟨a, tee k l m • d, Or.inr ⟨d, hd, rfl⟩, ?_⟩
      change jj a • tee k l m • d = (jj a * tee k l m) • d
      rw [smul_smul]
  · intro U hU c d hcd
    have h1 : ∀ a b : Small k l m, jj a * tee k l m ≠ jj b := by
      intro a b h
      have := congrArg sn h
      rw [map_mul, sn_jj, sn_jj, snT] at this
      exact absurd this (by decide)
    have h2 := jinj.ne hcd
    rw [Set.smul_set_union, Set.smul_set_union, smul_smul, smul_smul, Set.disjoint_union_left,
      Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨hU _ _ h2, hU _ _ (h1 d c).symm⟩, hU _ _ (h1 c d), hU _ _ fun h => h2 (mul_right_cancel h)⟩
  · ext z
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨a, rfl | rfl⟩ := decomp g
      · exact Or.inl ⟨⟨jj a, a, rfl⟩, rfl⟩
      · refine Or.inr ⟨⟨jj a, a, rfl⟩, ?_⟩
        change jj a • tee k l m • s = (jj a * tee k l m) • s
        rw [smul_smul]
    · rintro (⟨⟨g, hg⟩, rfl⟩ | ⟨⟨g, hg⟩, rfl⟩)
      · exact ⟨g, rfl⟩
      · refine ⟨g * tee k l m, ?_⟩
        change (g * tee k l m) • s = g • tee k l m • s
        rw [smul_smul]
  · intro h
    rw [MulAction.orbit_eq_iff] at h
    obtain ⟨⟨g, hg⟩, h⟩ := h
    change g • tee k l m • s = s at h
    refine ⟨g * tee k l m, by rw [MulAction.mem_stabilizer_iff, mul_smul]; exact h, ?_⟩
    rw [not_mem_iff, map_mul, (mem_iff g).1 hg, snT]; decide
  · intro h; rw [h]
  · rintro ⟨g, hg, hn⟩
    have e : (jj (k := k) (l := l) (m := m)).range.subgroupOf (MulAction.stabilizer (Big k l m) s) =
        (sn.comp (MulAction.stabilizer (Big k l m) s).subtype).ker := by
      ext z
      rw [Subgroup.mem_subgroupOf, mem_iff, MonoidHom.mem_ker]; rfl
    rw [e]
    exact two_of _ ⟨g, hg⟩ ((not_mem_iff g).1 hn)

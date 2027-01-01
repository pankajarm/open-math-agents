import OMAStatements.S_mo_386620_c2
import Mathlib

open OMA.S_mo_386620_c2

namespace CyclicCubic

section
variable {L D : Type} [Field L] [Ring D] {φ : L ≃+* L} {a : L} {ι : L →+* D} {u : D}

private lemma mul_law (hc : ∀ x, u * ι x = ι (φ x) * u) (h3 : u ^ 3 = ι a) (x y z x' y' z' : L) :
    (ι x + ι y * u + ι z * u ^ 2) * (ι x' + ι y' * u + ι z' * u ^ 2) =
      ι (x * x' + a * (y * φ z' + z * φ (φ y'))) +
      ι (x * y' + y * φ x' + a * (z * φ (φ z'))) * u +
      ι (x * z' + y * φ y' + z * φ (φ x')) * u ^ 2 := by
  have c2 (t : L) : u ^ 2 * ι t = ι (φ (φ t)) * u ^ 2 := by
    rw [pow_two, mul_assoc, hc, ← mul_assoc, hc, mul_assoc]
  have e1 (s t : L) : ι s * u * (ι t * u ^ 2) = ι (a * (s * φ t)) := by
    rw [mul_assoc, ← mul_assoc u, hc, mul_assoc, ← pow_succ', h3, ← map_mul, ← map_mul]
    congr 1; ring
  have e2 (s t : L) : ι s * u ^ 2 * (ι t * u) = ι (a * (s * φ (φ t))) := by
    rw [mul_assoc, ← mul_assoc (u ^ 2), c2, mul_assoc, ← pow_succ, h3, ← map_mul, ← map_mul]
    congr 1; ring
  have e3 (s t : L) : ι s * u ^ 2 * (ι t * u ^ 2) = ι (a * (s * φ (φ t))) * u := by
    rw [mul_assoc, ← mul_assoc (u ^ 2), c2, mul_assoc, ← pow_add, show 2 + 2 = 3 + 1 from rfl, pow_succ, h3,
      ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 2; ring
  have e4 (s t : L) : ι s * u * (ι t * u) = ι (s * φ t) * u ^ 2 := by
    rw [mul_assoc, ← mul_assoc u, hc, mul_assoc, ← pow_two, ← mul_assoc, ← map_mul]
  have e5 (s t : L) : ι s * u * ι t = ι (s * φ t) * u := by
    rw [mul_assoc, hc, ← mul_assoc, ← map_mul]
  have e6 (s t : L) : ι s * u ^ 2 * ι t = ι (s * φ (φ t)) * u ^ 2 := by
    rw [mul_assoc, c2, ← mul_assoc, ← map_mul]
  simp only [mul_add, add_mul, e1, e2, e3, e4, e5, e6]
  simp only [← mul_assoc, ← map_mul, map_add, add_mul, mul_add]
  abel

variable [Nontrivial D]

private lemma ne2 (ho : ∀ x, φ (φ (φ x)) = x) {s : L} (hs : φ s ≠ s) : φ (φ s) ≠ s := by
  intro h
  have := ho s
  rw [h] at this
  exact hs this

private lemma cancel {s : L} {d : D} (h : ι s * d = 0) (hd : d ≠ 0) : s = 0 := by
  by_contra hs
  apply hd
  calc d = ι s⁻¹ * (ι s * d) := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hs, map_one, one_mul]
    _ = 0 := by rw [h, mul_zero]

private lemma u_ne (ha : a ≠ 0) (h3 : u ^ 3 = ι a) : u ≠ 0 ∧ u ^ 2 ≠ 0 := by
  have : ι a ≠ 0 := by simpa using ha
  constructor
  · rintro rfl
    exact this (by rw [← h3]; simp)
  · intro h
    exact this (by rw [← h3, pow_succ, h, zero_mul])

/-- a vanishing combination has vanishing coefficients: commute it past an element moved by `φ` -/
private lemma coords (hn : ∃ x, φ x ≠ x) (ho : ∀ x, φ (φ (φ x)) = x) (ha : a ≠ 0)
    (hc : ∀ x, u * ι x = ι (φ x) * u) (h3 : u ^ 3 = ι a) {x y z : L}
    (h : ι x + ι y * u + ι z * u ^ 2 = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  obtain ⟨s, hs⟩ := hn
  obtain ⟨u1, u2⟩ := u_ne ha h3
  have c2 (t : L) : u ^ 2 * ι t = ι (φ (φ t)) * u ^ 2 := by
    rw [pow_two, mul_assoc, hc, ← mul_assoc, hc, mul_assoc]
  have two {p q : L} (h : ι p + ι q * u = 0) : p = 0 ∧ q = 0 := by
    have e : ι (p * (s - φ s)) * 1 = 0 := by
      have : (ι p + ι q * u) * ι s - ι (φ s) * (ι p + ι q * u) = 0 := by rw [h]; simp
      rw [← this, add_mul, mul_assoc (ι q), hc, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
        ← map_mul, ← map_mul, mul_comm q, mul_comm (φ s) p, mul_sub, map_sub]
      noncomm_ring
    have p0 : p = 0 := (mul_eq_zero.mp (cancel e one_ne_zero)).resolve_right (sub_ne_zero.mpr hs.symm)
    rw [p0, map_zero, zero_add] at h
    exact ⟨p0, cancel h u1⟩
  have e : ι (x * (s - φ (φ s))) + ι (y * (φ s - φ (φ s))) * u = 0 := by
    have : (ι x + ι y * u + ι z * u ^ 2) * ι s - ι (φ (φ s)) * (ι x + ι y * u + ι z * u ^ 2) = 0 := by
      rw [h]; simp
    rw [← this, add_mul, add_mul, mul_assoc (ι y), hc, mul_assoc (ι z), c2, mul_add, mul_add,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      ← map_mul, mul_comm z, mul_comm (φ (φ s)) x, mul_comm (φ (φ s)) y, mul_sub, mul_sub, map_sub, map_sub]
    noncomm_ring
  obtain ⟨e1, e2⟩ := two e
  have x0 := (mul_eq_zero.mp e1).resolve_right (sub_ne_zero.mpr (ne2 ho hs).symm)
  have y0 := (mul_eq_zero.mp e2).resolve_right (sub_ne_zero.mpr fun h => hs (φ.injective h).symm)
  rw [x0, y0, map_zero, zero_mul, zero_add, zero_add] at h
  exact ⟨x0, y0, cancel h u2⟩

/-- an eigenvector of `u` modulo a proper `L`-subspace stable under `u` makes `a` a norm -/
private lemma norm_of_eigen (hc : ∀ x, u * ι x = ι (φ x) * u) (h3 : u ^ 3 = ι a) (I : AddSubgroup D)
    (hI : ∀ x, ∀ d ∈ I, ι x * d ∈ I) (hu : ∀ d ∈ I, u * d ∈ I) {w : D} (hw : w ∉ I) {c : L}
    (h : u * w - ι c * w ∈ I) : a = c * φ c * φ (φ c) := by
  have s1 : u ^ 2 * w - ι (φ c * c) * w ∈ I := by
    have := I.add_mem (hu _ h) (hI (φ c) _ h)
    convert this using 1
    rw [mul_sub, mul_sub, ← mul_assoc u (ι c), hc, map_mul, pow_two]
    noncomm_ring
  have s2 : u ^ 3 * w - ι (φ (φ c * c) * c) * w ∈ I := by
    have := I.add_mem (hu _ s1) (hI (φ (φ c * c)) _ h)
    convert this using 1
    rw [mul_sub, mul_sub, ← mul_assoc u (ι (φ c * c)), hc, map_mul ι _ c, pow_succ' u 2]
    noncomm_ring
  rw [h3, ← sub_mul, ← map_sub] at s2
  by_contra hne
  have h0 : a - φ (φ c * c) * c ≠ 0 := by
    rw [sub_ne_zero, map_mul]
    intro h
    exact hne (h.trans (by ring))
  apply hw
  have := hI (a - φ (φ c * c) * c)⁻¹ _ s2
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ h0, map_one, one_mul] at this

/-- if `a` is not a norm, right multiplication by `d ≠ 0` is onto -/
private lemma left_inv (hn : ∃ x, φ x ≠ x) (ho : ∀ x, φ (φ (φ x)) = x) (ha : a ≠ 0)
    (H : IsCyclicCubic φ a ι u) (hN : ∀ b : L, a ≠ b * φ b * φ (φ b)) {d : D} (hd : d ≠ 0) :
    ∃ c, c * d = 1 := by
  letI : Module L D := Module.compHom D ι
  have sm (x : L) (e : D) : x • e = ι x * e := rfl
  let F : (Fin 3 → L) →ₗ[L] D :=
    { toFun := fun c => ι (c 0) + ι (c 1) * u + ι (c 2) * u ^ 2
      map_add' := fun c c' => by simp only [Pi.add_apply, map_add, add_mul]; abel
      map_smul' := fun t c => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, sm, mul_add, mul_assoc] }
  have Fb : Function.Bijective F := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro c hc
      obtain ⟨h0, h1, h2⟩ := coords hn ho ha H.comm H.cube hc
      ext i
      fin_cases i <;> assumption
    · intro e
      obtain ⟨x, y, z, rfl⟩ := H.span e
      exact ⟨![x, y, z], rfl⟩
  let E := LinearEquiv.ofBijective F Fb
  have fd : FiniteDimensional L D := E.finiteDimensional
  have dim : Module.finrank L D = 3 := by rw [← E.finrank_eq, Module.finrank_fin_fun]
  let R : D →ₗ[L] D :=
    { toFun := fun c => c * d
      map_add' := fun c c' => add_mul c c' d
      map_smul' := fun t c => mul_assoc (ι t) c d }
  let I := LinearMap.range R
  have hu : ∀ e ∈ I, u * e ∈ I := by
    rintro _ ⟨c, rfl⟩
    exact ⟨u * c, mul_assoc u c d⟩
  have dI : d ∈ I := ⟨1, one_mul d⟩
  have q := I.finrank_quotient_add_finrank
  rw [dim] at q
  have n0 : Module.finrank L I ≠ 0 := by
    intro h
    rw [Submodule.finrank_eq_zero] at h
    rw [h] at dI
    exact hd dI
  have n1 : Module.finrank L I ≠ 1 := by
    intro h
    obtain ⟨w, hw, hg⟩ := finrank_eq_one_iff'.mp h
    obtain ⟨c, hc⟩ := hg ⟨u * w, hu _ w.2⟩
    have hc' : ι c * w.1 = u * w := congrArg Subtype.val hc
    refine hN c (norm_of_eigen H.comm H.cube ⊥ ?_ ?_ (w := w.1) ?_ ?_)
    · intro x e he
      rw [AddSubgroup.mem_bot] at he ⊢
      rw [he, mul_zero]
    · intro e he
      rw [AddSubgroup.mem_bot] at he ⊢
      rw [he, mul_zero]
    · intro h
      exact hw (Subtype.ext h)
    · rw [hc', sub_self]
      exact AddSubgroup.zero_mem _
  have n2 : Module.finrank L (D ⧸ I) ≠ 1 := by
    intro h
    obtain ⟨w, hw, hg⟩ := finrank_eq_one_iff'.mp h
    obtain ⟨w, rfl⟩ := I.mkQ_surjective w
    obtain ⟨c, hc⟩ := hg (I.mkQ (u * w))
    refine hN c (norm_of_eigen H.comm H.cube I.toAddSubgroup (fun x e he => I.smul_mem x he) hu (w := w) ?_ ?_)
    · intro h
      exact hw ((Submodule.Quotient.mk_eq_zero I).mpr h)
    · rw [← map_smul] at hc
      exact (Submodule.Quotient.eq I).mp hc.symm
  have top : I = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  have : (1 : D) ∈ I := by rw [top]; trivial
  exact this

private lemma division (hn : ∃ x, φ x ≠ x) (ho : ∀ x, φ (φ (φ x)) = x) (ha : a ≠ 0)
    (H : IsCyclicCubic φ a ι u) :
    (∀ d : D, d ≠ 0 → IsUnit d) ↔ ∀ b : L, a ≠ b * φ b * φ (φ b) := by
  constructor
  · intro h b hb
    have n1 : ι (-b) + ι 1 * u + ι 0 * u ^ 2 ≠ 0 := fun e =>
      one_ne_zero (coords hn ho ha H.comm H.cube e).2.1
    have n2 : ι (φ b * φ (φ b)) + ι (φ (φ b)) * u + ι 1 * u ^ 2 ≠ 0 := fun e =>
      one_ne_zero (coords hn ho ha H.comm H.cube e).2.2
    apply n2
    apply (h _ n1).mul_right_eq_zero.mp
    rw [mul_law H.comm H.cube]
    simp only [map_mul, ho, map_one]
    have z1 : -b * (φ b * φ (φ b)) + a * (1 * 1 + 0 * φ b) = 0 := by rw [hb]; ring
    have z2 : -b * φ (φ b) + 1 * (φ (φ b) * b) + a * (0 * 1) = 0 := by ring
    have z3 : -b * 1 + 1 * b + 0 * (b * φ b) = 0 := by ring
    rw [z1, z2, z3]
    simp
  · intro hN d hd
    obtain ⟨c, hc⟩ := left_inv hn ho ha H hN hd
    have c0 : c ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hc
      exact zero_ne_one hc
    obtain ⟨e, he⟩ := left_inv hn ho ha H hN c0
    have : e = d := by rw [← mul_one e, ← hc, ← mul_assoc, he, one_mul]
    rw [this] at he
    exact ⟨⟨d, c, he, hc⟩, rfl⟩

private lemma center (hn : ∃ x, φ x ≠ x) (ho : ∀ x, φ (φ (φ x)) = x) (ha : a ≠ 0)
    (H : IsCyclicCubic φ a ι u) (d : D) : d ∈ Subring.center D ↔ ∃ x, φ x = x ∧ d = ι x := by
  have co {x y z : L} := coords (x := x) (y := y) (z := z) hn ho ha H.comm H.cube
  rw [Subring.mem_center_iff]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := hn
    obtain ⟨x, y, z, rfl⟩ := H.span d
    have e1 := h (ι s)
    have l1 := mul_law H.comm H.cube s 0 0 x y z
    have l2 := mul_law H.comm H.cube x y z s 0 0
    simp only [map_zero, zero_mul, mul_zero, add_zero, zero_add] at l1 l2
    rw [l1, l2, ← sub_eq_zero] at e1
    have k1 := co (x := s * x - x * s) (y := s * y - y * φ s) (z := s * z - z * φ (φ s)) (by
      rw [← e1]; simp only [map_sub, sub_mul]; abel)
    have y0 : y = 0 := by
      have : y * (s - φ s) = 0 := by linear_combination k1.2.1
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hs.symm)
    have z0 : z = 0 := by
      have : z * (s - φ (φ s)) = 0 := by linear_combination k1.2.2
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr (ne2 ho hs).symm)
    subst y0 z0
    have e2 := h u
    simp only [map_zero, zero_mul, add_zero] at e2 ⊢
    rw [H.comm, ← sub_eq_zero, ← sub_mul, ← map_sub] at e2
    exact ⟨x, sub_eq_zero.mp (cancel e2 (u_ne ha H.cube).1), rfl⟩
  · rintro ⟨x, hx, rfl⟩ g
    obtain ⟨p, q, r, rfl⟩ := H.span g
    have l1 := mul_law H.comm H.cube x 0 0 p q r
    have l2 := mul_law H.comm H.cube p q r x 0 0
    simp only [map_zero, zero_mul, mul_zero, add_zero, zero_add, hx] at l1 l2
    rw [l1, l2, mul_comm x, mul_comm x, mul_comm x]

end

/-- the matrix model -/
private def iota {L : Type} [Field L] (φ : L ≃+* L) : L →+* Matrix (Fin 3) (Fin 3) L :=
  (Matrix.diagonalRingHom (Fin 3) L).comp
    (Pi.ringHom ![RingHom.id L, φ.toRingHom, φ.toRingHom.comp φ.toRingHom])

private lemma iota_eq {L : Type} [Field L] (φ : L ≃+* L) (x : L) :
    iota φ x = !![x, 0, 0; 0, φ x, 0; 0, 0, φ (φ x)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [iota, Matrix.diagonal] <;> rfl

private lemma model {L : Type} [Field L] (φ : L ≃+* L) (a : L) (ho : ∀ x, φ (φ (φ x)) = x) (hf : φ a = a) :
    ∃ (D : Type) (_ : Ring D) (_ : Nontrivial D) (ι : L →+* D) (u : D), IsCyclicCubic φ a ι u := by
  let U : Matrix (Fin 3) (Fin 3) L := !![0, 1, 0; 0, 0, 1; a, 0, 0]
  have hc (x : L) : U * iota φ x = iota φ (φ x) * U := by
    rw [iota_eq, iota_eq, ho]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three, mul_comm]
  have h3 : U ^ 3 = iota φ a := by
    rw [iota_eq, hf, hf, pow_succ, pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three]
  let S : Subring (Matrix (Fin 3) (Fin 3) L) :=
    { carrier := {m | ∃ x y z, m = iota φ x + iota φ y * U + iota φ z * U ^ 2}
      mul_mem' := by
        rintro _ _ ⟨x, y, z, rfl⟩ ⟨x', y', z', rfl⟩
        exact ⟨_, _, _, mul_law hc h3 x y z x' y' z'⟩
      one_mem' := ⟨1, 0, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨x, y, z, rfl⟩ ⟨x', y', z', rfl⟩
        exact ⟨x + x', y + y', z + z', by simp only [map_add, add_mul]; abel⟩
      zero_mem' := ⟨0, 0, 0, by simp⟩
      neg_mem' := by
        rintro _ ⟨x, y, z, rfl⟩
        exact ⟨-x, -y, -z, by simp only [map_neg, neg_mul]; abel⟩ }
  have hi (x : L) : iota φ x ∈ S := ⟨x, 0, 0, by simp⟩
  have hU : U ∈ S := ⟨0, 1, 0, by simp⟩
  refine ⟨S, inferInstance, inferInstance, (iota φ).codRestrict S hi, ⟨U, hU⟩, ?_, ?_, ?_⟩
  · intro x
    exact Subtype.ext (hc x)
  · exact Subtype.ext h3
  · rintro ⟨_, x, y, z, rfl⟩
    exact ⟨x, y, z, rfl⟩

end CyclicCubic

open CyclicCubic in
theorem OMA.solution : type_of% @OMA.S_mo_386620_c2.main := by
  refine ⟨?_, fun L _ φ a ho _ hf => model φ a ho hf⟩
  intro L D _ _ _ φ a ι u hn ho ha H
  refine ⟨?_, mul_law H.comm H.cube, center hn ho ha H, division hn ho ha H⟩
  intro x y z x' y' z' h
  have := coords hn ho ha H.comm H.cube (x := x - x') (y := y - y') (z := z - z') (by
    rw [← sub_eq_zero.mpr h]
    simp only [map_sub, sub_mul]
    abel)
  exact ⟨sub_eq_zero.mp this.1, sub_eq_zero.mp this.2.1, sub_eq_zero.mp this.2.2⟩

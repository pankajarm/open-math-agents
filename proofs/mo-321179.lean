import OMAStatements.S_mo_321179
import Mathlib
-- Credit: @pankajarm

namespace OMA.P_mo_321179

open OMA.S_mo_321179

instance kRing (K : BaseField) : CommRing K.Carrier where
  add := K.add
  zero := K.zero
  neg := K.neg
  mul := K.mul
  one := K.one
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero := fun a => by show K.add a K.zero = a; rw [K.add_comm]; exact K.zero_add a
  nsmul := @nsmulRec _ ⟨K.zero⟩ ⟨K.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec _ ⟨K.zero⟩ ⟨K.add⟩ ⟨K.neg⟩ (@nsmulRec _ ⟨K.zero⟩ ⟨K.add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := fun a => by show K.add (K.neg a) a = K.zero; rw [K.add_comm]; exact K.add_neg a
  add_comm := K.add_comm
  mul_assoc := K.mul_assoc
  one_mul := K.one_mul
  mul_one := fun a => by show K.mul a K.one = a; rw [K.mul_comm]; exact K.one_mul a
  zero_mul := K.zero_mul
  mul_zero := fun a => by show K.mul a K.zero = K.zero; rw [K.mul_comm]; exact K.zero_mul a
  left_distrib := K.left_distrib
  right_distrib := fun a b c => by
    show K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c)
    rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]
  mul_comm := K.mul_comm

instance bGroup {K : BaseField} (B : GradedAlg K) : AddCommGroup B.Carrier where
  add := B.add
  zero := B.zero
  neg := B.neg
  add_assoc := B.add_assoc
  zero_add := B.zero_add
  add_zero := fun a => by show B.add a B.zero = a; rw [B.add_comm]; exact B.zero_add a
  nsmul := @nsmulRec _ ⟨B.zero⟩ ⟨B.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec _ ⟨B.zero⟩ ⟨B.add⟩ ⟨B.neg⟩ (@nsmulRec _ ⟨B.zero⟩ ⟨B.add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := fun a => by show B.add (B.neg a) a = B.zero; rw [B.add_comm]; exact B.add_neg a
  add_comm := B.add_comm

instance bModule {K : BaseField} (B : GradedAlg K) :
    @Module K.Carrier B.Carrier (kRing K).toSemiring (bGroup B).toAddCommMonoid := by
  letI := kRing K
  letI := bGroup B
  exact
  { smul := B.smul
    one_smul := B.one_smul
    mul_smul := B.mul_smul
    smul_zero := B.smul_zero
    smul_add := B.smul_add
    add_smul := B.add_smul
    zero_smul := B.zero_smul }

instance kNontriv (K : BaseField) : Nontrivial K.Carrier := ⟨⟨K.one, K.zero, K.one_ne_zero⟩⟩

variable {K : BaseField}

theorem lc_cons (A : GradedAlg K) (c : K.Carrier) (v : A.Carrier) rest :
    linComb A ((c, v) :: rest) = c • v + linComb A rest := rfl

theorem lc_ofFn2 (A : GradedAlg K) : ∀ (n : ℕ) (g : Fin n → K.Carrier) (v : Fin n → A.Carrier),
    linComb A ((List.ofFn g).zip (List.ofFn v)) = ∑ i, g i • v i := by
  intro n
  induction n with
  | zero => intro g v; simp; rfl
  | succ n ih =>
    intro g v
    rw [List.ofFn_succ, List.ofFn_succ, List.zip_cons_cons, lc_cons, ih, Fin.sum_univ_succ]

theorem lc_ofFn3 (A : GradedAlg K) : ∀ (ws : List A.Carrier) (c : Fin ws.length → K.Carrier),
    linComb A ((List.ofFn c).zip ws) = ∑ i, c i • ws[i] := by
  intro ws
  induction ws with
  | nil => intro c; simp; rfl
  | cons w ws ih =>
    intro c
    rw [List.ofFn_succ, List.zip_cons_cons, lc_cons, ih]
    erw [Fin.sum_univ_succ]
    simp

theorem lc_mem (A : GradedAlg K) : ∀ (ws : List A.Carrier) (cs : List K.Carrier),
    linComb A (cs.zip ws) ∈ Submodule.span K.Carrier {y | y ∈ ws} := by
  intro ws
  induction ws with
  | nil => intro cs; rw [List.zip_nil_right]; exact Submodule.zero_mem _
  | cons w ws ih =>
    intro cs
    cases cs with
    | nil => exact Submodule.zero_mem _
    | cons c cs =>
      rw [List.zip_cons_cons, lc_cons]
      apply Submodule.add_mem
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.span_mono (fun y hy => by simp at hy ⊢; exact Or.inr hy) (ih cs)

theorem inSpan_iff (A : GradedAlg K) (ws : List A.Carrier) (x : A.Carrier) :
    InSpan A ws x ↔ x ∈ Submodule.span K.Carrier {y | y ∈ ws} := by
  constructor
  · rintro ⟨cs, _, rfl⟩
    exact lc_mem A ws cs
  · intro h
    have hset : {y | y ∈ ws} = Set.range (fun i : Fin ws.length => ws[i]) := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_range, List.mem_iff_getElem]
      exact ⟨fun ⟨i, h, e⟩ => ⟨⟨i, h⟩, e⟩, fun ⟨i, e⟩ => ⟨i.1, i.2, e⟩⟩
    rw [hset, Submodule.mem_span_range_iff_exists_fun] at h
    obtain ⟨c, hc⟩ := h
    exact ⟨List.ofFn c, by simp, by rw [lc_ofFn3]; exact hc⟩

theorem toLinInd (A : GradedAlg K) (vs : List A.Carrier) (hv : LinIndep A vs) :
    LinearIndependent K.Carrier (fun i : Fin vs.length => vs[i]) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  exact hv (List.ofFn g) (by simp) (by rw [lc_ofFn3]; exact hg) (g i) (by simp)

theorem linIndep_of (A : GradedAlg K) {n : ℕ} (v : Fin n → A.Carrier)
    (hv : LinearIndependent K.Carrier v) : LinIndep A (List.ofFn v) := by
  intro cs hl h c hc
  rw [List.length_ofFn] at hl
  have hcs : cs = List.ofFn (fun i : Fin n => cs[i.1]'(by omega)) := by
    apply List.ext_getElem (by simp [hl])
    intro k h1 h2; simp
  rw [hcs, lc_ofFn2] at h
  rw [Fintype.linearIndependent_iff] at hv
  have := hv _ h
  rw [hcs] at hc
  simp at hc
  obtain ⟨i, rfl⟩ := hc
  exact this i

theorem steinitz (A : GradedAlg K) (vs ws : List A.Carrier) (hv : LinIndep A vs)
    (hw : ∀ v ∈ vs, InSpan A ws v) : vs.length ≤ ws.length := by
  classical
  have li := toLinInd A vs hv
  have hs : Set.range (fun i : Fin vs.length => vs[i]) ≤
      Submodule.span K.Carrier (ws.toFinset : Set A.Carrier) := by
    rintro _ ⟨i, rfl⟩
    have := (inSpan_iff A ws (vs[i])).1 (hw (vs[i]) (List.getElem_mem i.2))
    simpa using this
  have := linearIndependent_le_span_aux' _ li _ hs
  simp only [Fintype.card_fin, Finset.coe_sort_coe, Fintype.card_coe] at this
  exact this.trans (List.toFinset_card_le ws)

theorem algPow_add (A : GradedAlg K) (α : A.Carrier) (a : ℕ) : ∀ b : ℕ,
    algPow A α (a + b) = A.mul (algPow A α a) (algPow A α b) := by
  intro b
  induction b with
  | zero => simp [algPow, A.mul_one]
  | succ b ih =>
    rw [← Nat.add_assoc]
    show A.mul (algPow A α (a + b)) α = A.mul (algPow A α a) (A.mul (algPow A α b) α)
    rw [ih, A.mul_assoc]

theorem algPow_homog (A : GradedAlg K) (α : A.Carrier) (d : ℕ) (hα : A.Homog d α) :
    ∀ k : ℕ, A.Homog (k * d) (algPow A α k) := by
  intro k
  induction k with
  | zero => rw [Nat.zero_mul]; exact A.homog_one
  | succ k ih =>
    rw [Nat.succ_mul]
    exact A.homog_mul _ _ _ _ ih hα

def linMap {A B : GradedAlg K} (φ : GradedAlgHom A B) : A.Carrier →ₗ[K.Carrier] B.Carrier where
  toFun := φ.toFun
  map_add' := φ.map_add
  map_smul' := φ.map_smul

theorem powIndep {A B : GradedAlg K} (φ : GradedAlgHom A B) (α : A.Carrier) (d n : ℕ)
    (hd : d > 0) (hα : A.Homog d α) (hne : ∀ k, k < n → φ.toFun (algPow A α k) ≠ B.zero) :
    LinearIndependent K.Carrier (fun i : Fin n => φ.toFun (algPow A α i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  let P : B.Carrier →+ B.Carrier := AddMonoidHom.mk' (B.proj (i * d)) (B.proj_add (i * d))
  have h1 := congrArg P hg
  rw [map_sum] at h1
  have hP : ∀ j : Fin n, P (g j • φ.toFun (algPow A α j)) =
      if j = i then g j • φ.toFun (algPow A α j) else 0 := by
    intro j
    have hh := φ.map_homog _ _ (algPow_homog A α d hα j)
    show B.proj (i * d) (B.smul (g j) _) = _
    rw [B.proj_smul]
    split_ifs with hji
    · subst hji; rw [B.proj_homog_eq _ _ hh]; rfl
    · rw [B.proj_homog_ne _ _ _ hh]
      · exact B.smul_zero _
      · intro he
        apply hji
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd he)
  simp only [hP, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  have h0 : P 0 = 0 := map_zero P
  rw [h0] at h1
  by_contra hgi
  apply hne i i.2
  have := congrArg (B.smul (K.inv (g i))) h1
  change B.smul (K.inv (g i)) (B.smul (g i) _) = B.smul (K.inv (g i)) B.zero at this
  rw [← B.mul_smul, K.mul_inv_cancel _ hgi, B.one_smul, B.smul_zero] at this
  exact this

theorem foldl_rep {A B : GradedAlg K} (φ : GradedAlgHom A B) (α : A.Carrier) (e : ℕ) :
    ∀ k : ℕ, (List.replicate k (e, φ.toFun α)).foldl (fun acc p => B.mul acc p.2) B.one =
      φ.toFun (algPow A α k) := by
  intro k
  induction k with
  | zero => exact φ.map_one.symm
  | succ k ih =>
    rw [List.replicate_succ', List.foldl_append, ih]
    show _ = φ.toFun (A.mul (algPow A α k) α)
    rw [φ.map_mul]; rfl

theorem part1 : ∀ {K : BaseField} {A B : GradedAlg K} (φ : GradedAlgHom A B)
       (α : A.Carrier) (degα dFR dGiv c b : Nat),
       degα > 0 → A.Homog degα α →
       HasFRIndex φ α dFR →
       (HasGiventalIndex φ dGiv → dFR ≤ dGiv) ∧
       (HasGiventalIndex φ dGiv → HasBettiSum B b → dGiv ≤ b) ∧
       (HasCupLength B c → dFR ≤ c + 1) ∧
       (IsSinglyGenerated A α → HasGiventalIndex φ dFR) := by
  intro K A B φ α degα dFR dGiv c b hpos hα hFR
  have indep : LinIndep B (List.ofFn (fun i : Fin dFR => φ.toFun (algPow A α i))) :=
    linIndep_of B _ (powIndep φ α degα dFR hpos hα hFR.1)
  have inImg : ∀ v ∈ List.ofFn (fun i : Fin dFR => φ.toFun (algPow A α i)), InImg φ v := by
    intro v hv
    simp only [List.mem_ofFn, Set.mem_range] at hv
    obtain ⟨i, rfl⟩ := hv
    exact ⟨_, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨_, ws, hws, hspan⟩
    have := steinitz B _ ws indep (fun v hv => hspan v (inImg v hv))
    rw [List.length_ofFn] at this
    omega
  · rintro ⟨⟨vs, hl, _, hvI⟩, _⟩ ⟨_, ws, hwl, hws⟩
    have := steinitz B vs ws hvI (fun v _ => hws v trivial)
    omega
  · rintro ⟨_, hno⟩
    by_contra h
    apply hno
    refine ⟨List.replicate (c + 1) (degα, φ.toFun α), by simp, ?_, ?_⟩
    · intro p hp
      rw [List.eq_of_mem_replicate hp]
      exact ⟨hpos, φ.map_homog _ _ hα⟩
    · rw [foldl_rep]
      exact hFR.1 (c + 1) (by omega)
  · intro hgen
    refine ⟨⟨_, List.length_ofFn, inImg, indep⟩, ⟨List.ofFn (fun i : Fin dFR => φ.toFun (algPow A α i)), le_of_eq List.length_ofFn, ?_⟩⟩
    rintro y ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := hgen x
    rw [inSpan_iff] at hn ⊢
    have h1 := Submodule.apply_mem_span_image_of_mem_span (linMap φ) hn
    refine (Submodule.span_le.2 ?_) h1
    rintro _ ⟨z, hz, rfl⟩
    simp only [Set.mem_setOf_eq, powerList, List.mem_map, List.mem_range] at hz
    obtain ⟨k, hk, rfl⟩ := hz
    by_cases hkd : k < dFR
    · apply Submodule.subset_span
      simp only [Set.mem_setOf_eq, List.mem_ofFn, Set.mem_range]
      exact ⟨⟨k, hkd⟩, rfl⟩
    · have : (linMap φ) (algPow A α k) = 0 := by
        show φ.toFun (algPow A α k) = B.zero
        obtain ⟨r, rfl⟩ : ∃ r, k = dFR + r := ⟨k - dFR, by omega⟩
        rw [algPow_add, φ.map_mul, hFR.2, B.zero_mul]
      rw [this]
      exact Submodule.zero_mem _

theorem part2 : ∀ {K : BaseField} {A BX BY : GradedAlg K}
       (φY : GradedAlgHom A BY) (ψ : GradedAlgHom BY BX)
       (α : A.Carrier) (dX dY gX gY : Nat),
       (HasFRIndex (ψ.comp φY) α dX → HasFRIndex φY α dY → dX ≤ dY) ∧
       (HasGiventalIndex (ψ.comp φY) gX → HasGiventalIndex φY gY → gX ≤ gY) := by
  intro K A BX BY φY ψ α dX dY gX gY
  constructor
  · rintro ⟨h1, _⟩ ⟨_, h4⟩
    by_contra h
    apply h1 dY (by omega)
    show ψ.toFun (φY.toFun (algPow A α dY)) = BX.zero
    rw [h4, ψ.map_zero]
  · rintro ⟨⟨vs, hl, hvP, hvI⟩, _⟩ ⟨_, ws, hwl, hws⟩
    have := steinitz BX vs (ws.map ψ.toFun) hvI (by
      intro v hv
      obtain ⟨x, rfl⟩ := hvP v hv
      have h1 := (inSpan_iff BY ws _).1 (hws _ ⟨x, rfl⟩)
      have h2 := Submodule.apply_mem_span_image_of_mem_span (linMap ψ) h1
      rw [inSpan_iff]
      refine Submodule.span_mono ?_ h2
      rintro _ ⟨z, hz, rfl⟩
      simp only [Set.mem_setOf_eq, List.mem_map] at hz ⊢
      exact ⟨z, hz, rfl⟩)
    rw [List.length_map] at this
    omega

theorem part3 : ∀ {K : BaseField} {A B BU BV : GradedAlg K}
       (φ : GradedAlgHom A B) (rU : GradedAlgHom B BU) (rV : GradedAlgHom B BV)
       (α : A.Carrier) (dX dU dV : Nat),
       RelativeCupAnnihilation rU rV →
       HasFRIndex φ α dX →
       HasFRIndex (rU.comp φ) α dU →
       HasFRIndex (rV.comp φ) α dV →
       dX ≤ dU + dV ∧ (dX > dU + 1 → dV ≥ 2) := by
  intro K A B BU BV φ rU rV α dX dU dV hrel hX hU hV
  have hz : φ.toFun (algPow A α (dU + dV)) = B.zero := by
    rw [algPow_add, φ.map_mul]
    exact hrel _ _ hU.2 hV.2
  have : dX ≤ dU + dV := by
    by_contra h
    exact hX.1 (dU + dV) (by omega) hz
  exact ⟨this, fun _ => by omega⟩

instance decGf2 : DecidableEq gf2.Carrier := inferInstanceAs (DecidableEq Bool)
instance finGf2 : Fintype gf2.Carrier := inferInstanceAs (Fintype Bool)
instance decDual (d : ℕ) (h : d > 0) : DecidableEq (gf2DualAlg d h).Carrier :=
  inferInstanceAs (DecidableEq (Bool × Bool))
instance decDeg0 : DecidableEq gf2Deg0Alg.Carrier := inferInstanceAs (DecidableEq Bool)

theorem two_list {α : Type} (cs : List α) (hl : cs.length = 2) : ∃ a b, cs = [a, b] := by
  match cs, hl with
  | [a, b], _ => exact ⟨a, b, rfl⟩

theorem one_list {α : Type} (cs : List α) (hl : cs.length = 1) : ∃ a, cs = [a] := by
  match cs, hl with
  | [a], _ => exact ⟨a, rfl⟩

theorem indep2 : LinIndep (gf2DualAlg 2 (by decide)) [(true, false), (false, true)] := by
  intro cs hl h c hc
  obtain ⟨a, b, rfl⟩ := two_list cs hl
  revert c hc h
  revert a b
  decide

theorem span2 (x : Bool × Bool) :
    InSpan (gf2DualAlg 2 (by decide)) [(true, false), (false, true)] x :=
  ⟨[x.1, x.2], rfl, by rcases x with ⟨a, b⟩; cases a <;> cases b <;> rfl⟩

theorem indep2' : LinIndep (gf2DualAlg 1 (by decide)) [(true, false), (false, true)] := by
  intro cs hl h c hc
  obtain ⟨a, b, rfl⟩ := two_list cs hl
  revert c hc h
  revert a b
  decide

theorem span2' (x : Bool × Bool) :
    InSpan (gf2DualAlg 1 (by decide)) [(true, false), (false, true)] x :=
  ⟨[x.1, x.2], rfl, by rcases x with ⟨a, b⟩; cases a <;> cases b <;> rfl⟩

theorem part4 : HasFRIndex projTwoToOne (false, true, false) 1 ∧
     HasGiventalIndex projTwoToOne 2 := by
  refine ⟨⟨fun k hk => ?_, rfl⟩, ⟨⟨[(true, false), (false, true)], rfl, ?_, indep2⟩,
    ⟨[(true, false), (false, true)], le_refl _, fun x _ => span2 x⟩⟩⟩
  · obtain rfl : k = 0 := by omega
    intro h
    have h' : ((true, false) : Bool × Bool) = (false, false) := h
    simp at h'
  · intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨(true, false, false), rfl⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨(false, false, true), rfl⟩
    exact absurd hv List.not_mem_nil

theorem part5 : HasGiventalIndex inclDiskToCircle 1 ∧
     HasCupLength (gf2DualAlg 1 (by decide)) 1 ∧
     HasCupLength gf2Deg0Alg 0 ∧
     HasBettiSum (gf2DualAlg 1 (by decide)) 2 ∧
     HasBettiSum gf2Deg0Alg 1 := by
  refine ⟨⟨⟨[(true, false)], rfl, ?_, ?_⟩, ⟨[(true, false)], le_refl _, ?_⟩⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨⟨[(true, false), (false, true)], rfl, fun _ _ => trivial, indep2'⟩,
      ⟨[(true, false), (false, true)], le_refl _, fun x _ => span2' x⟩⟩,
    ⟨⟨[true], rfl, fun _ _ => trivial, ?_⟩, ⟨[true], le_refl _, ?_⟩⟩⟩
  · intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨true, rfl⟩
    exact absurd hv List.not_mem_nil
  · intro cs hl h c hc
    obtain ⟨a, rfl⟩ := one_list cs hl
    revert c hc h
    revert a
    decide
  · rintro x ⟨c, rfl⟩
    exact ⟨[c], rfl, by cases c <;> rfl⟩
  · refine ⟨[(1, (false, true))], rfl, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨by decide, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      exact absurd hp List.not_mem_nil
    intro h
    have h' : ((false, true) : Bool × Bool) = (false, false) := h
    simp at h'
  · rintro ⟨xs, hl, hp, hne⟩
    rcases xs with _ | ⟨p, _ | ⟨q, _ | ⟨_, _⟩⟩⟩ <;> simp at hl
    have h1 := hp p (by simp)
    have h2 := hp q (by simp)
    rcases p with ⟨n, x1, x2⟩
    rcases q with ⟨m, y1, y2⟩
    obtain ⟨hn, hx⟩ := h1
    obtain ⟨hm, hy⟩ := h2
    have ex : x1 = false := by
      rcases hx with ⟨h0, _⟩ | ⟨_, h⟩ | h
      · simp at hn; omega
      · exact h
      · simp at h; exact h.1
    have ey : y1 = false := by
      rcases hy with ⟨h0, _⟩ | ⟨_, h⟩ | h
      · simp at hm; omega
      · exact h
      · simp at h; exact h.1
    subst ex; subst ey
    cases x2 <;> cases y2 <;> exact hne rfl
  · refine ⟨[], rfl, by simp, fun h => ?_⟩
    have h' : true = false := h
    simp at h'
  · rintro ⟨xs, hl, hp, hne⟩
    rcases xs with _ | ⟨p, _ | ⟨_, _⟩⟩ <;> simp at hl
    have h1 := hp p (by simp)
    rcases p with ⟨n, x⟩
    obtain ⟨hn, hx⟩ := h1
    have ex : x = false := by
      rcases hx with h | h
      · simp at hn; omega
      · exact h
    subst ex
    exact hne rfl
  · intro cs hl h c hc
    obtain ⟨a, rfl⟩ := one_list cs hl
    revert c hc h
    revert a
    decide
  · intro x _
    exact ⟨[x], rfl, by cases x <;> rfl⟩

end OMA.P_mo_321179

theorem OMA.solution : type_of% @OMA.S_mo_321179.main :=
  ⟨OMA.P_mo_321179.part1, OMA.P_mo_321179.part2, OMA.P_mo_321179.part3,
    OMA.P_mo_321179.part4, OMA.P_mo_321179.part5⟩

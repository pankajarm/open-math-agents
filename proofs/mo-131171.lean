import OMAStatements.S_mo_131171
import Mathlib

namespace OMA.S_mo_131171.Pf

open CoxeterSystem

/-- Indicator of a proposition in `ZMod 2`. -/
noncomputable def ind (P : Prop) : ZMod 2 := by
  classical
  exact if P then 1 else 0

theorem ind_pos {P : Prop} (h : P) : ind P = 1 := by
  unfold ind; exact if_pos h

theorem ind_neg {P : Prop} (h : ¬P) : ind P = 0 := by
  unfold ind; exact if_neg h

theorem ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := congrArg ind (propext h)

/-- The parity count of `t` in a list. -/
noncomputable def cnt {X : Type*} (t : X) (l : List X) : ZMod 2 :=
  (l.map (fun a => ind (a = t))).sum

theorem cnt_nil {X : Type*} (t : X) : cnt t ([] : List X) = 0 := by simp [cnt]

theorem cnt_cons {X : Type*} (t a : X) (l : List X) :
    cnt t (a :: l) = ind (a = t) + cnt t l := by
  simp [cnt]

theorem cnt_eq_zero_of_not_mem {X : Type*} (t : X) (l : List X) (h : t ∉ l) : cnt t l = 0 := by
  induction l with
  | nil => exact cnt_nil t
  | cons a l ih =>
    rw [cnt_cons, ih (fun h' => h (List.mem_cons_of_mem a h'))]
    rw [ind_neg (fun h' => h (by rw [← h']; exact List.mem_cons_self))]
    simp

variable {B X : Type*} [Group X] {M : CoxeterMatrix B} (cs : CoxeterSystem M X)

/-! ### The action of the simple reflections on `X × ZMod 2` -/

/-- The action of a simple reflection on pairs (element, sign). -/
noncomputable def sigF (i : B) (p : X × ZMod 2) : X × ZMod 2 :=
  (cs.simple i * p.1 * cs.simple i, p.2 + ind (p.1 = cs.simple i))

theorem two_eq_zero : (1 : ZMod 2) + 1 = 0 := by decide

theorem conj_eq_iff {G : Type*} [Group G] (a t c : G) : a * t * a⁻¹ = c ↔ t = a⁻¹ * c * a := by
  constructor
  · rintro rfl; group
  · rintro rfl; group

theorem sigF_invol (i : B) : Function.Involutive (sigF cs i) := by
  intro p
  obtain ⟨x, e⟩ := p
  have hs : (cs.simple i)⁻¹ = cs.simple i := cs.inv_simple i
  have key : (cs.simple i * x * cs.simple i = cs.simple i) ↔ x = cs.simple i := by
    have := conj_eq_iff (cs.simple i) x (cs.simple i)
    rw [hs] at this
    rw [this]
    constructor
    · intro h; rw [h]; simp [cs.simple_mul_simple_self]
    · intro h; rw [h]; simp [cs.simple_mul_simple_self]
  simp only [sigF, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · simp [mul_assoc, cs.simple_mul_simple_self, cs.simple_mul_simple_cancel_left]
  · by_cases h : x = cs.simple i
    · rw [ind_pos h, ind_pos (key.mpr h), add_assoc, two_eq_zero, add_zero]
    · rw [ind_neg h, ind_neg (fun h' => h (key.mp h')), add_zero, add_zero]

/-- The permutation given by a simple reflection. -/
noncomputable def sig (i : B) : Equiv.Perm (X × ZMod 2) := (sigF_invol cs i).toPerm

theorem sig_apply (i : B) (p : X × ZMod 2) : sig cs i p = sigF cs i p := rfl

theorem pow_formula (i j : B) (k : ℕ) (t : X) (e : ZMod 2) :
    ((sig cs i * sig cs j) ^ k) (t, e) =
      ((cs.simple i * cs.simple j) ^ k * t * ((cs.simple i * cs.simple j) ^ k)⁻¹,
        e + ∑ l ∈ Finset.range (2 * k),
          ind (t = (cs.simple j * cs.simple i) ^ l * cs.simple j)) := by
  set p := cs.simple i * cs.simple j with hp
  set q := cs.simple j * cs.simple i with hq
  have hsi : (cs.simple i)⁻¹ = cs.simple i := cs.inv_simple i
  have hsj : (cs.simple j)⁻¹ = cs.simple j := cs.inv_simple j
  have hpinv : p⁻¹ = q := by rw [hp, hq, mul_inv_rev, hsi, hsj]
  have hsp : ∀ n : ℕ, cs.simple j * p ^ n = q ^ n * cs.simple j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, pow_succ, hp, hq]
      simp only [mul_assoc]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, sig_apply, sig_apply]
    simp only [sigF, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [pow_succ' p k, mul_inv_rev, hp, mul_inv_rev, hsi, hsj]
      simp only [mul_assoc]
    · -- the two new conditions
      have c1 : (p ^ k * t * (p ^ k)⁻¹ = cs.simple j) ↔ t = q ^ (2 * k) * cs.simple j := by
        rw [conj_eq_iff, ← inv_pow, hpinv, mul_assoc, hsp, ← mul_assoc, ← pow_add, two_mul]
      have c2 : (cs.simple j * (p ^ k * t * (p ^ k)⁻¹) * cs.simple j = cs.simple i) ↔
          t = q ^ (2 * k + 1) * cs.simple j := by
        have e1 : cs.simple j * (p ^ k * t * (p ^ k)⁻¹) * cs.simple j =
            (cs.simple j * p ^ k) * t * (cs.simple j * p ^ k)⁻¹ := by
          rw [mul_inv_rev, hsj]; simp only [mul_assoc]
        have key2 : q ^ k * cs.simple j * cs.simple i * (q ^ k * cs.simple j) =
            q ^ (2 * k + 1) * cs.simple j := by
          have : q ^ k * cs.simple j * cs.simple i * (q ^ k * cs.simple j) =
              q ^ k * q * q ^ k * cs.simple j := by rw [hq]; simp only [mul_assoc]
          rw [this, ← pow_succ, ← pow_add, show k + 1 + k = 2 * k + 1 by ring]
        rw [e1, conj_eq_iff, mul_inv_rev, hsj, ← inv_pow, hpinv, hsp, key2]
      rw [ind_congr c1, ind_congr c2]
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
      simp only [Finset.sum_range_succ]
      ring

theorem sig_liftable : CoxeterMatrix.IsLiftable M (sig cs) := by
  classical
  intro i j
  ext ⟨t, e⟩ : 1
  rw [pow_formula, cs.simple_mul_simple_pow, Equiv.Perm.one_apply]
  simp only [one_mul, inv_one, mul_one]
  congr 1
  have hq : (cs.simple j * cs.simple i) ^ M i j = 1 := cs.simple_mul_simple_pow' i j
  rw [two_mul, Finset.sum_range_add]
  have : ∀ l, (cs.simple j * cs.simple i) ^ (M i j + l) = (cs.simple j * cs.simple i) ^ l := by
    intro l; rw [pow_add, hq, one_mul]
  simp only [this]
  rw [← two_mul]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, add_zero]

/-- The homomorphism to permutations of `X × ZMod 2`. -/
noncomputable def Phi : X →* Equiv.Perm (X × ZMod 2) := cs.lift ⟨sig cs, sig_liftable cs⟩

theorem Phi_simple (i : B) : Phi cs (cs.simple i) = sig cs i := by
  simp [Phi, CoxeterSystem.lift_apply_simple]

theorem Phi_word (ω : List B) (t : X) (e : ZMod 2) :
    Phi cs (cs.wordProd ω) (t, e) =
      (cs.wordProd ω * t * (cs.wordProd ω)⁻¹, e + cnt t (cs.rightInvSeq ω)) := by
  induction ω generalizing t e with
  | nil => simp [cnt_nil]
  | cons i ω ih =>
    rw [cs.wordProd_cons, map_mul, Equiv.Perm.mul_apply, ih, Phi_simple, sig_apply]
    simp only [sigF, CoxeterSystem.rightInvSeq, cnt_cons, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [mul_inv_rev, cs.inv_simple]
      simp only [mul_assoc]
    · have : (cs.wordProd ω * t * (cs.wordProd ω)⁻¹ = cs.simple i) ↔
          ((cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω = t) := by
        rw [conj_eq_iff]; exact eq_comm
      by_cases h : (cs.wordProd ω)⁻¹ * cs.simple i * cs.wordProd ω = t
      · rw [ind_pos (this.mpr h), ind_pos h]; ring
      · rw [ind_neg (fun h' => h (this.mp h')), ind_neg h]; ring

/-- The sign cocycle. -/
noncomputable def eta (w t : X) : ZMod 2 := (Phi cs w (t, 0)).2

theorem Phi_shape (w t : X) (e : ZMod 2) :
    Phi cs w (t, e) = (w * t * w⁻¹, e + eta cs w t) := by
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective w
  rw [eta, Phi_word, Phi_word]
  simp

theorem eta_word (ω : List B) (t : X) : eta cs (cs.wordProd ω) t = cnt t (cs.rightInvSeq ω) := by
  rw [eta, Phi_word]; simp

theorem eta_mul (u v t : X) : eta cs (u * v) t = eta cs v t + eta cs u (v * t * v⁻¹) := by
  rw [eta, map_mul, Equiv.Perm.mul_apply, Phi_shape cs v, Phi_shape cs u]
  simp

theorem eta_one (t : X) : eta cs 1 t = 0 := by
  simp [eta]

theorem eta_simple_self (i : B) : eta cs (cs.simple i) (cs.simple i) = 1 := by
  rw [eta, Phi_simple, sig_apply, sigF]
  simp [ind_pos]

theorem eta_refl_self (t : X) (ht : cs.IsReflection t) : eta cs t t = 1 := by
  obtain ⟨u, i, rfl⟩ := ht
  have hsi : (cs.simple i)⁻¹ = cs.simple i := cs.inv_simple i
  have h1 := eta_mul cs (u * cs.simple i) u⁻¹ (u * cs.simple i * u⁻¹)
  have h2 := eta_mul cs u (cs.simple i) (cs.simple i)
  have h3 := eta_mul cs u⁻¹ u (cs.simple i)
  have e1 : u⁻¹ * (u * cs.simple i * u⁻¹) * u⁻¹⁻¹ = cs.simple i := by group
  have e2 : cs.simple i * cs.simple i * (cs.simple i)⁻¹ = cs.simple i := by group
  rw [e1] at h1
  rw [e2, eta_simple_self] at h2
  rw [inv_mul_cancel, eta_one] at h3
  rw [h1, h2]
  have h4 : eta cs u⁻¹ (u * cs.simple i * u⁻¹) = - eta cs u (cs.simple i) := by
    linear_combination h3.symm
  rw [h4]
  ring

/-- The strong exchange property, right version. -/
theorem exchange (ω : List B) {t : X} (ht : cs.IsReflection t)
    (hlt : cs.length (cs.wordProd ω * t) < cs.length (cs.wordProd ω)) :
    t ∈ cs.rightInvSeq ω := by
  by_contra hmem
  have h0 : eta cs (cs.wordProd ω) t = 0 := by
    rw [eta_word]; exact cnt_eq_zero_of_not_mem t _ hmem
  have h1 : eta cs (cs.wordProd ω * t) t = 1 := by
    rw [eta_mul, eta_refl_self cs t ht]
    have : t * t * t⁻¹ = t := by group
    rw [this, h0, add_zero]
  obtain ⟨ω', hω', he⟩ := cs.exists_isReduced (cs.wordProd ω * t)
  rw [he, eta_word] at h1
  have hm : t ∈ cs.rightInvSeq ω' := by
    by_contra hn
    rw [cnt_eq_zero_of_not_mem t _ hn] at h1
    exact absurd h1 (by decide)
  have := (cs.isRightInversion_of_mem_rightInvSeq hω' hm).2
  rw [← he, mul_assoc, ht.mul_self, mul_one] at this
  omega

theorem exchange' (ω : List B) {t : X} (ht : cs.IsReflection t)
    (hlt : cs.length (cs.wordProd ω * t) < cs.length (cs.wordProd ω)) :
    ∃ j < ω.length, cs.wordProd ω * t = cs.wordProd (ω.eraseIdx j) := by
  have hm := exchange cs ω ht hlt
  obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp hm
  refine ⟨j, by simpa using hj, ?_⟩
  rw [← hjt, ← List.getD_eq_getElem _ 1 hj, cs.wordProd_mul_getD_rightInvSeq]

/-! ### Deletion: every word has a reduced subword with the same product -/

theorem exists_reduced_sublist (c : List B) :
    ∃ a, a.Sublist c ∧ cs.IsReduced a ∧ cs.wordProd a = cs.wordProd c := by
  induction c using List.reverseRecOn with
  | nil => exact ⟨[], List.Sublist.slnil, by simp [CoxeterSystem.IsReduced], rfl⟩
  | append_singleton c i ih =>
    obtain ⟨a, hac, ha, hpa⟩ := ih
    rcases cs.length_mul_simple (cs.wordProd a) i with h | h
    · refine ⟨a ++ [i], hac.append (List.Sublist.refl _), ?_, ?_⟩
      · show cs.length (cs.wordProd (a ++ [i])) = (a ++ [i]).length
        rw [cs.wordProd_append, cs.wordProd_singleton, h, ha.eq]; simp
      · rw [cs.wordProd_append, cs.wordProd_append, hpa]
    · obtain ⟨j, hj, hje⟩ := exchange' cs a (cs.isReflection_simple i) (by omega)
      refine ⟨a.eraseIdx j, ((List.eraseIdx_sublist a j).trans hac).trans
        (List.sublist_append_left c [i]), ?_, ?_⟩
      · show cs.length (cs.wordProd (a.eraseIdx j)) = (a.eraseIdx j).length
        rw [← hje, List.length_eraseIdx_of_lt hj, ← ha.eq]; omega
      · rw [← hje, hpa, cs.wordProd_append, cs.wordProd_singleton]

/-! ### Bruhat order via reflection chains -/

/-- One step of the Bruhat graph. -/
def Step (x y : X) : Prop := ∃ t, cs.IsReflection t ∧ y = x * t ∧ cs.length x < cs.length y

/-- Bruhat order via chains. -/
def Br (x y : X) : Prop := Relation.ReflTransGen (Step cs) x y

theorem sub_of_br {x y : X} (h : Br cs x y) :
    ∀ b : List B, cs.IsReduced b → cs.wordProd b = y →
      ∃ c, c.Sublist b ∧ cs.wordProd c = x := by
  unfold Br at h
  induction h with
  | refl => intro b _ hb; exact ⟨b, List.Sublist.refl _, hb⟩
  | @tail y z hxy hyz ih =>
    intro b hb hbz
    obtain ⟨t, ht, rfl, hlt⟩ := hyz
    have hy : y = cs.wordProd b * t := by rw [hbz, mul_assoc, ht.mul_self, mul_one]
    obtain ⟨j, -, hj⟩ := exchange' cs b ht (by rw [← hy, hbz]; exact hlt)
    obtain ⟨a, hab, ha, hpa⟩ := exists_reduced_sublist cs (b.eraseIdx j)
    obtain ⟨c, hca, hc⟩ := ih a ha (by rw [hpa, ← hj, hy])
    exact ⟨c, (hca.trans hab).trans (List.eraseIdx_sublist b j), hc⟩

theorem reduced_concat {b : List B} {i : B} (hb : cs.IsReduced b)
    (h : cs.length (cs.wordProd b * cs.simple i) = cs.length (cs.wordProd b) + 1) :
    cs.IsReduced (b ++ [i]) := by
  show cs.length (cs.wordProd (b ++ [i])) = (b ++ [i]).length
  rw [cs.wordProd_append, cs.wordProd_singleton, h, hb.eq]; simp

theorem reduced_of_concat {b : List B} {i : B} (hb : cs.IsReduced (b ++ [i])) :
    cs.IsReduced b ∧ cs.length (cs.wordProd b * cs.simple i) = cs.length (cs.wordProd b) + 1 := by
  have h1 : cs.length (cs.wordProd b * cs.simple i) = b.length + 1 := by
    have := hb.eq
    rw [cs.wordProd_append, cs.wordProd_singleton] at this
    rw [this]; simp
  have h2 := cs.length_wordProd_le b
  have h3 := cs.length_mul_le (cs.wordProd b) (cs.simple i)
  rw [cs.length_simple] at h3
  have h4 : cs.length (cs.wordProd b) = b.length := by omega
  exact ⟨h4, by omega⟩

/-- Humphreys, Proposition 5.9, one step. -/
theorem step_lift {x y : X} (h : Step cs x y) (i : B) :
    Br cs (x * cs.simple i) y ∨ Br cs (x * cs.simple i) (y * cs.simple i) := by
  obtain ⟨t, ht, rfl, hlt⟩ := h
  by_cases hxs : x * cs.simple i = x * t
  · left
    exact Eq.subst (motive := fun z => Br cs z (x * t)) hxs.symm Relation.ReflTransGen.refl
  have hsi : (cs.simple i)⁻¹ = cs.simple i := cs.inv_simple i
  have hr : cs.IsReflection (cs.simple i * t * cs.simple i) := by
    have := ht.conj (cs.simple i); rwa [hsi] at this
  have hprod : x * cs.simple i * (cs.simple i * t * cs.simple i) = x * t * cs.simple i := by
    simp only [mul_assoc, cs.simple_mul_simple_cancel_left]
  have hne := hr.length_mul_left_ne (x * cs.simple i)
  rw [hprod] at hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · exfalso
    -- the bad case: y s < x s
    have hx1 := cs.length_mul_le x (cs.simple i)
    rw [cs.length_simple] at hx1
    have hy1 := cs.length_mul_simple (x * t) i
    have hys : cs.length (x * t * cs.simple i) + 1 = cs.length (x * t) := by omega
    obtain ⟨b₀, hb₀, hb₀e⟩ := cs.exists_isReduced (x * t * cs.simple i)
    have hyb : x * t = cs.wordProd (b₀ ++ [i]) := by
      rw [cs.wordProd_append, cs.wordProd_singleton, ← hb₀e, cs.simple_mul_simple_cancel_right]
    have hb : cs.IsReduced (b₀ ++ [i]) := by
      apply reduced_concat cs hb₀
      rw [← hb₀e, cs.simple_mul_simple_cancel_right]; omega
    obtain ⟨j, hj, hje⟩ := exchange' cs (b₀ ++ [i]) ht (by
      rw [← hyb, mul_assoc, ht.mul_self, mul_one]; exact hlt)
    rw [← hyb, mul_assoc, ht.mul_self, mul_one] at hje
    have hlen : (b₀ ++ [i]).length = b₀.length + 1 := by simp
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (hlen ▸ hj)) with hj' | hj'
    · rw [List.eraseIdx_append_of_lt_length hj', cs.wordProd_append,
        cs.wordProd_singleton] at hje
      have hxs2 : x * cs.simple i = cs.wordProd (b₀.eraseIdx j) := by
        rw [hje, cs.simple_mul_simple_cancel_right]
      have := cs.length_wordProd_le (b₀.eraseIdx j)
      rw [List.length_eraseIdx_of_lt hj', ← hxs2, ← hb₀.eq, ← hb₀e] at this
      omega
    · subst hj'
      rw [List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self, List.eraseIdx_cons_zero,
        List.append_nil] at hje
      have hx : x = x * t * cs.simple i := by rw [hb₀e]; exact hje
      apply hxs
      nth_rewrite 1 [hx]
      rw [cs.simple_mul_simple_cancel_right]
  · right
    exact Relation.ReflTransGen.single ⟨_, hr, hprod.symm, hl⟩

theorem br_lift {x y : X} (h : Br cs x y) (i : B) :
    Br cs (x * cs.simple i) y ∨ Br cs (x * cs.simple i) (y * cs.simple i) := by
  unfold Br at h
  induction h with
  | refl => right; exact Relation.ReflTransGen.refl
  | @tail y z hxy hyz ih =>
    rcases ih with h1 | h1
    · left; exact Relation.ReflTransGen.tail h1 hyz
    · rcases step_lift cs hyz i with h2 | h2
      · left; exact Relation.ReflTransGen.trans h1 h2
      · right; exact Relation.ReflTransGen.trans h1 h2

theorem br_of_sub (b : List B) (hb : cs.IsReduced b) :
    ∀ c, c.Sublist b → Br cs (cs.wordProd c) (cs.wordProd b) := by
  induction b using List.reverseRecOn with
  | nil =>
    intro c hc
    rw [List.sublist_nil.mp hc]
    exact Relation.ReflTransGen.refl
  | append_singleton b i ih =>
    obtain ⟨hb₀, hlen⟩ := reduced_of_concat cs hb
    have hstep : Step cs (cs.wordProd b) (cs.wordProd (b ++ [i])) := by
      refine ⟨cs.simple i, cs.isReflection_simple i, ?_, ?_⟩
      · rw [cs.wordProd_append, cs.wordProd_singleton]
      · rw [cs.wordProd_append, cs.wordProd_singleton, hlen]; omega
    intro c hc
    obtain ⟨l₁, l₂, rfl, h1, h2⟩ := List.sublist_append_iff.mp hc
    rcases List.sublist_singleton.mp h2 with h | h
    · subst h
      rw [List.append_nil]
      exact Relation.ReflTransGen.tail (ih hb₀ l₁ h1) hstep
    · subst h
      rcases br_lift cs (ih hb₀ l₁ h1) i with h3 | h3
      · rw [cs.wordProd_append, cs.wordProd_singleton]
        exact Relation.ReflTransGen.tail h3 hstep
      · simp only [cs.wordProd_append, cs.wordProd_singleton]
        exact h3

/-- The subword property: the set of subword products does not depend on the reduced word. -/
theorem subword_indep {b b' : List B} (hb : cs.IsReduced b) (hb' : cs.IsReduced b')
    (he : cs.wordProd b = cs.wordProd b') {c : List B} (hc : c.Sublist b) :
    ∃ c', c'.Sublist b' ∧ cs.wordProd c' = cs.wordProd c := by
  have := br_of_sub cs b hb c hc
  rw [he] at this
  exact sub_of_br cs this b' hb' rfl

end OMA.S_mo_131171.Pf

theorem OMA.solution : type_of% @OMA.S_mo_131171.main := by
  intro G _ L W _ _ _ S M ρ cs I K N hIK π r hr hker hK D hD hCartan flagTopology lam hLam
    hClosure word hred hword
  -- the interval below the translation: the subword property
  have part1 : {w | OMA.S_mo_131171.BruhatLE cs w (SemidirectProduct.inl lam)} =
      {w | w ∈ OMA.S_mo_131171.labels cs word} := by
    ext w
    simp only [Set.mem_ofPred_eq, OMA.S_mo_131171.labels, OMA.S_mo_131171.BruhatLE, List.mem_map,
      List.mem_sublists]
    constructor
    · rintro ⟨a, b, -, hb, rfl, hbw, hab⟩
      obtain ⟨c', hc', hc'e⟩ :=
        OMA.S_mo_131171.Pf.subword_indep cs hb hred (hbw.trans hword.symm) hab
      exact ⟨c', hc', hc'e⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨a, hac, ha, hae⟩ := OMA.S_mo_131171.Pf.exists_reduced_sublist cs c
      exact ⟨a, word, ha, hred, hae, hword, hac.trans hc⟩
  -- elements of the normalizer with the same image differ by an element of `I`
  have hkerI : ∀ n1 n2 : N, π n1 = π n2 → ((n1 : G)⁻¹ * (n2 : G)) ∈ I := by
    intro n1 n2 h
    have hmem : n1⁻¹ * n2 ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
    have h3 : N.subtype (n1⁻¹ * n2) ∈ I := Subgroup.mem_comap.mp (hker hmem)
    rw [map_mul, map_inv] at h3
    exact h3
  have hKD : ∀ x : SemidirectProduct L W ρ,
      (r x : G) ∈ DoubleCoset.doubleCoset (r (SemidirectProduct.inl x.left) : G) (K : Set G) K := by
    intro x
    have h1 : π (r (SemidirectProduct.inl x.left) * r (SemidirectProduct.inr x.right)) =
        π (r x) := by
      rw [map_mul, hr, hr, hr, SemidirectProduct.inl_left_mul_inr_right]
    have h2 : ((r (SemidirectProduct.inl x.left) : G) * (r (SemidirectProduct.inr x.right) : G))⁻¹ *
        (r x : G) ∈ I := by
      simpa using hkerI _ _ h1
    rw [DoubleCoset.mem_doubleCoset]
    exact ⟨1, K.one_mem, (r (SemidirectProduct.inr x.right) : G) *
      (((r (SemidirectProduct.inl x.left) : G) * (r (SemidirectProduct.inr x.right) : G))⁻¹ *
        (r x : G)), K.mul_mem (hK _) (hIK h2), by group⟩
  have hKO : ∀ (v : W) (μ : L), (r (SemidirectProduct.inl (ρ v μ)) : G) ∈
      DoubleCoset.doubleCoset (r (SemidirectProduct.inl μ) : G) (K : Set G) K := by
    intro v μ
    have h1 : π (r (SemidirectProduct.inr v) * r (SemidirectProduct.inl μ) *
        r (SemidirectProduct.inr v⁻¹)) = π (r (SemidirectProduct.inl (ρ v μ))) := by
      rw [map_mul, map_mul, hr, hr, hr, hr, SemidirectProduct.inl_aut]
    have h2 : ((r (SemidirectProduct.inr v) : G) * (r (SemidirectProduct.inl μ) : G) *
        (r (SemidirectProduct.inr v⁻¹) : G))⁻¹ * (r (SemidirectProduct.inl (ρ v μ)) : G) ∈ I := by
      simpa using hkerI _ _ h1
    rw [DoubleCoset.mem_doubleCoset]
    exact ⟨(r (SemidirectProduct.inr v) : G), hK v, (r (SemidirectProduct.inr v⁻¹) : G) *
      (((r (SemidirectProduct.inr v) : G) * (r (SemidirectProduct.inl μ) : G) *
        (r (SemidirectProduct.inr v⁻¹) : G))⁻¹ * (r (SemidirectProduct.inl (ρ v μ)) : G)),
      K.mul_mem (hK _) (hIK h2), by group⟩
  have hIKdc : ∀ (g x : G), x ∈ DoubleCoset.doubleCoset g (I : Set G) I →
      x ∈ DoubleCoset.doubleCoset g (K : Set G) K := by
    intro g x hx
    rw [DoubleCoset.mem_doubleCoset] at hx ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨a, hIK ha, b, hIK hb, rfl⟩
  refine ⟨part1, ?_⟩
  rw [hClosure]
  ext q
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · rintro ⟨⟨w, hw, hq⟩, hproj⟩
    have hwl : w ∈ OMA.S_mo_131171.labels cs word := by
      have : w ∈ {w | OMA.S_mo_131171.BruhatLE cs w (SemidirectProduct.inl lam)} := hw
      rw [part1] at this; exact this
    refine ⟨w, hwl, ?_, hq⟩
    obtain ⟨x, hx, rfl⟩ := hq
    obtain ⟨y, hy, hyx⟩ := hproj
    have hyx2 : (y : G ⧸ K) = (x : G ⧸ K) := hyx
    have hyx' : y⁻¹ * x ∈ K := QuotientGroup.eq.mp hyx2
    have hxK : x ∈ DoubleCoset.doubleCoset (r (SemidirectProduct.inl lam) : G) (K : Set G) K := by
      rw [DoubleCoset.mem_doubleCoset] at hy ⊢
      obtain ⟨a, ha, b, hb, rfl⟩ := hy
      exact ⟨a, ha, b * ((a * (r (SemidirectProduct.inl lam) : G) * b)⁻¹ * x),
        K.mul_mem hb hyx', by group⟩
    have hxw := hIKdc _ _ hx
    obtain ⟨ν, hν, v, hμ⟩ := hD w.left
    have e1 := DoubleCoset.doubleCoset_eq_of_mem hxK
    have e2 := DoubleCoset.doubleCoset_eq_of_mem hxw
    have e3 := DoubleCoset.doubleCoset_eq_of_mem (hKD w)
    have e4 := DoubleCoset.doubleCoset_eq_of_mem (hKO v ν)
    rw [← hμ] at e4
    have e5 : DoubleCoset.doubleCoset (r (SemidirectProduct.inl ν) : G) (K : Set G) K =
        DoubleCoset.doubleCoset (r (SemidirectProduct.inl lam) : G) (K : Set G) K := by
      rw [← e4, ← e3, ← e2, e1]
    have hνl : ν = lam := hCartan hν hLam e5
    exact ⟨v, by rw [hμ, hνl]⟩
  · rintro ⟨w, hwl, ⟨v, hv⟩, hq⟩
    refine ⟨⟨w, ?_, hq⟩, ?_⟩
    · have : w ∈ {w | w ∈ OMA.S_mo_131171.labels cs word} := hwl
      rw [← part1] at this; exact this
    · obtain ⟨x, hx, rfl⟩ := hq
      refine ⟨x, ?_, rfl⟩
      have hxw := hIKdc _ _ hx
      have e2 := DoubleCoset.doubleCoset_eq_of_mem hxw
      have e3 := DoubleCoset.doubleCoset_eq_of_mem (hKD w)
      have e4 := DoubleCoset.doubleCoset_eq_of_mem (hKO v lam)
      rw [← hv] at e4
      have e5 : DoubleCoset.doubleCoset x (K : Set G) K =
          DoubleCoset.doubleCoset (r (SemidirectProduct.inl lam) : G) (K : Set G) K := by
        rw [e2, e3, e4]
      rw [← e5]
      exact DoubleCoset.mem_doubleCoset_self K K x

import OMAStatements.S_arxiv_2412_09797_c2
import Mathlib

open OMA.S_arxiv_2412_09797_c2 Module


namespace UnkB

variable {F : Type} [Field F]

def crossL (l : ℕ × Bool) : (ℕ → F) →ₗ[F] (ℕ → F) where
  toFun := cross l
  map_add' x y := by
    funext j; simp only [cross, Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    funext j; simp only [cross, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

def act : List (ℕ × Bool) → (ℕ → F) →ₗ[F] (ℕ → F)
  | [] => LinearMap.id
  | l :: w => (act w).comp (crossL l)

lemma act_cons (l : ℕ × Bool) (w) (x : ℕ → F) : act (l :: w) x = act w (cross l x) := rfl

lemma act_append (u v) (x : ℕ → F) : act (u ++ v) x = act v (act u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons l u ih => rw [List.cons_append, act_cons, ih, act_cons]

lemma foldl_eq (w) (x : ℕ → F) : w.foldl (fun y l => cross l y) x = act w x := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih => rw [List.foldl_cons, ih, act_cons]

lemma cross_cancel (i : ℕ) (b : Bool) (x : ℕ → F) : cross (i, !b) (cross (i, b) x) = x := by
  funext j
  cases b
  all_goals
    simp only [cross, Bool.not_true, Bool.not_false]
    by_cases h1 : j = i
    · subst h1; simp
    · by_cases h2 : j = i + 1
      · subst h2; simp
      · simp [h1, h2]

lemma cross_comm (a b : ℕ × Bool) (h : a.1 + 1 < b.1) (x : ℕ → F) :
    cross b (cross a x) = cross a (cross b x) := by
  obtain ⟨i, s⟩ := a
  obtain ⟨k, t⟩ := b
  simp only at h
  have n1 : k ≠ i := by omega
  have n2 : k ≠ i + 1 := by omega
  have n3 : k + 1 ≠ i := by omega
  have n4 : k + 1 ≠ i + 1 := by omega
  have n5 : i ≠ k := by omega
  have n6 : i ≠ k + 1 := by omega
  have n7 : i + 1 ≠ k := by omega
  have n8 : i + 1 ≠ k + 1 := by omega
  funext j
  by_cases h1 : j = i
  · subst h1; cases s <;> cases t <;> simp [cross, n1, n2, n3, n5, n6, n7, h.ne]
  by_cases h2 : j = i + 1
  · subst h2; cases s <;> cases t <;> simp [cross, n1, n2, n3, n5, n6, n7, h.ne]
  by_cases h3 : j = k
  · subst h3; cases s <;> cases t <;> simp [cross, n1, n2, n3, n5, n6, n7, h.ne]
  by_cases h4 : j = k + 1
  · subst h4; cases s <;> cases t <;> simp [cross, n1, n2, n3, n5, n6, n7, h.ne]
  cases s <;> cases t <;> simp [cross, h1, h2, h3, h4]

lemma cross_braid (i : ℕ) (x : ℕ → F) :
    cross (i, true) (cross (i + 1, true) (cross (i, true) x)) =
      cross (i + 1, true) (cross (i, true) (cross (i + 1, true) x)) := by
  funext j
  have m1 : i + 1 + 1 ≠ i := by omega
  have m2 : i ≠ i + 1 + 1 := by omega
  by_cases h1 : j = i
  · subst h1; simp [cross, m1, m2]
  by_cases h2 : j = i + 1
  · subst h2; simp [cross, m1, m2]
  by_cases h3 : j = i + 1 + 1
  · subst h3; simp [cross, m1, m2]; try ring
  simp [cross, h1, h2, h3, m1, m2]

/-- colourings as a submodule -/
def Col (D : Diagram) : Submodule F (ℕ → F) where
  carrier := {x | (∀ j, D.1 ≤ j → x j = 0) ∧ act D.2 x = x}
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun j hj => by simp [h1 j hj, h3 j hj], by rw [map_add, h2, h4]⟩
  zero_mem' := ⟨fun _ _ => rfl, map_zero _⟩
  smul_mem' := by
    rintro c x ⟨h1, h2⟩
    exact ⟨fun j hj => by simp [h1 j hj], by rw [map_smul, h2]⟩

lemma mem_Col {D : Diagram} {x : ℕ → F} :
    x ∈ Col D ↔ (∀ j, D.1 ≤ j → x j = 0) ∧ act D.2 x = x := Iff.rfl

lemma colDim_eq (p : ℕ) [Fact p.Prime] (D : Diagram) :
    colDim p D = finrank (ZMod p) (Col (F := ZMod p) D) := by
  unfold colDim
  have : {x | IsColouring p D x} = (Col (F := ZMod p) D : Set (ℕ → ZMod p)) := by
    ext x
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_Col, IsColouring, foldl_eq]
  rw [this, Submodule.span_eq]

instance (D : Diagram) : FiniteDimensional F (Col (F := F) D) := by
  let f : Col (F := F) D →ₗ[F] (Fin D.1 → F) :=
    { toFun := fun x j => x.1 j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective f
  intro x y h
  apply Subtype.ext
  funext j
  by_cases hj : j < D.1
  · exact congrFun h ⟨j, hj⟩
  · rw [x.2.1 j (not_lt.mp hj), y.2.1 j (not_lt.mp hj)]

/-- a word on `n` strands only sees and changes the first `n` colours -/
lemma act_local {n : ℕ} {w : List (ℕ × Bool)} (hw : ∀ l ∈ w, l.1 + 1 < n) {x y : ℕ → F}
    (h : ∀ j < n, y j = x j) :
    (∀ j < n, act w y j = act w x j) ∧ ∀ j, n ≤ j → act w y j = y j := by
  induction w generalizing x y with
  | nil => exact ⟨h, fun _ _ => rfl⟩
  | cons l w ih =>
    have hl := hw l List.mem_cons_self
    have h1 : ∀ j < n, cross l y j = cross l x j := by
      intro j hj
      simp only [cross]
      rw [h l.1 (by omega), h (l.1 + 1) hl, h j hj]
    have h2 : ∀ j, n ≤ j → cross l y j = y j := by
      intro j hj
      have : j ≠ l.1 := by omega
      have : j ≠ l.1 + 1 := by omega
      simp [cross, *]
    obtain ⟨h3, h4⟩ := ih (fun l' hl' => hw l' (List.mem_cons_of_mem _ hl')) h1
    exact ⟨fun j hj => h3 j hj, fun j hj => by rw [act_cons, h4 j hj, h2 j hj]⟩

lemma act_single {n : ℕ} {w : List (ℕ × Bool)} (hw : ∀ l ∈ w, l.1 + 1 < n) (c : F) :
    act w (Pi.single n c) = Pi.single n c := by
  have h := act_local (F := F) hw (x := 0) (y := Pi.single n c)
    (fun j hj => by simp [Pi.single_apply, hj.ne])
  funext j
  by_cases hj : j < n
  · rw [h.1 j hj, map_zero]; simp [Pi.single_apply, hj.ne]
  · exact h.2 j (not_lt.mp hj)

lemma act_shift (s : ℕ) (w : List (ℕ × Bool)) (y : ℕ → F) :
    (∀ j < s, act (w.map fun l => (l.1 + s, l.2)) y j = y j) ∧
    ∀ j, act (w.map fun l => (l.1 + s, l.2)) y (j + s) = act w (fun j => y (j + s)) j := by
  induction w generalizing y with
  | nil => exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | cons l w ih =>
    obtain ⟨h1, h2⟩ := ih (cross (l.1 + s, l.2) y)
    constructor
    · intro j hj
      rw [List.map_cons, act_cons, h1 j hj]
      have n1 : j ≠ l.1 + s := by omega
      have n2 : j ≠ l.1 + s + 1 := by omega
      simp [cross, n1, n2]
    · intro j
      rw [List.map_cons, act_cons, h2 j, act_cons]
      have hc : (fun k => cross (l.1 + s, l.2) y (k + s)) = cross l (fun k => y (k + s)) := by
        funext k
        have e : ∀ a b : ℕ, (a + s = b + s) ↔ a = b := fun a b => by omega
        simp only [cross, show l.1 + s + 1 = (l.1 + 1) + s by ring, e]
      rw [hc]

/-- Markov moves do not change the dimension. -/
lemma move_inv {D E : Diagram} (hD : Valid D) (_hE : Valid E) (h : Move D E) :
    finrank F (Col (F := F) D) = finrank F (Col (F := F) E) := by
  cases h with
  | cancel n u v i b =>
    have e : Col (F := F) (n, u ++ v) =
        Col (F := F) (n, u ++ (i, b) :: (i, !b) :: v) := by
      ext x
      simp only [mem_Col, act_append, act_cons, cross_cancel]
    rw [e]
  | comm n u v a b hab =>
    have e : Col (F := F) (n, u ++ a :: b :: v) =
        Col (F := F) (n, u ++ b :: a :: v) := by
      ext x
      simp only [mem_Col, act_append, act_cons, cross_comm a b hab]
    rw [e]
  | braid n u v i =>
    have e : Col (F := F) (n, u ++ (i, true) :: (i + 1, true) :: (i, true) :: v) =
        Col (F := F) (n, u ++ (i + 1, true) :: (i, true) :: (i + 1, true) :: v) := by
      ext x
      simp only [mem_Col, act_append, act_cons, cross_braid]
    rw [e]
  | conj n u v =>
    have key : ∀ u v : List (ℕ × Bool), (∀ l ∈ u ++ v, l.1 + 1 < n) →
        finrank F (Col (F := F) (n, u ++ v)) ≤ finrank F (Col (F := F) (n, v ++ u)) := by
      intro u v huv
      have hu : ∀ l ∈ u, l.1 + 1 < n := fun l hl => huv l (List.mem_append_left _ hl)
      have hmem : ∀ x ∈ Col (F := F) (n, u ++ v), act u x ∈ Col (F := F) (n, v ++ u) := by
        rintro x ⟨h1, h2⟩
        simp only [act_append] at h1 h2
        refine ⟨fun j hj => ?_, ?_⟩
        · rw [(act_local hu (x := x) (y := x) fun _ _ => rfl).2 j hj, h1 j hj]
        · simp only [act_append]; rw [h2]
      let f : Col (F := F) (n, u ++ v) →ₗ[F] Col (F := F) (n, v ++ u) := (act u).restrict hmem
      apply LinearMap.finrank_le_finrank_of_injective (f := f)
      intro x y hxy
      have h3 : act u x.1 = act u y.1 := congrArg Subtype.val hxy
      apply Subtype.ext
      have h4 := x.2.2; have h5 := y.2.2
      simp only [act_append] at h4 h5
      rw [← h4, ← h5, h3]
    apply le_antisymm
    · exact key u v hD.2
    · exact key v u fun l hl => hD.2 l (by simpa [or_comm] using hl)
  | stab n w b =>
    obtain ⟨hn, hw⟩ := hD
    simp only at hn hw
    have hn1 : n - 1 ≠ n := by omega
    have hn2 : n - 1 + 1 = n := by omega
    let φ : (ℕ → F) →ₗ[F] (ℕ → F) :=
      LinearMap.id + (LinearMap.single F (fun _ : ℕ => F) n).comp (LinearMap.proj (n - 1))
    have hφ : ∀ x, φ x = x + Pi.single n (x (n - 1)) := fun x => rfl
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      rw [hφ] at hx
      have h0 : x (n - 1) = 0 := by simpa [Pi.single_apply, hn1] using congrFun hx (n - 1)
      rw [h0] at hx; simpa using hx
    have hmap : (Col (F := F) (n, w)).map φ = Col (F := F) (n + 1, w ++ [(n - 1, b)]) := by
      ext y
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
        simp only at h1 h2
        rw [hφ]
        refine ⟨fun j hj => ?_, ?_⟩
        · simp only at hj
          have : j ≠ n := by omega
          simp [h1 j (by omega), Pi.single_apply, this]
        · simp only [act_append]
          rw [map_add, h2, act_single hw]
          show cross (n - 1, b) _ = _
          funext j
          have hxn : x n = 0 := h1 n le_rfl
          by_cases e1 : j = n - 1
          · subst e1
            cases b <;> simp [cross, hn2, Pi.single_apply, hn1, hxn]
            ring
          · by_cases e2 : j = n
            · subst e2
              cases b <;> simp [cross, hn2, Pi.single_apply, hn1, hn1.symm, hxn]
              ring
            · cases b <;> simp [cross, hn2, e1, e2]
      · rintro ⟨h1, h2⟩
        simp only [act_append] at h1 h2
        change cross (n - 1, b) (act w y) = y at h2
        have hyn : act w y n = y n := (act_local hw (x := y) (y := y) fun _ _ => rfl).2 n le_rfl
        have a1 := congrFun h2 (n - 1)
        have a2 := congrFun h2 n
        have hlast : act w y (n - 1) = y n ∧ y (n - 1) = y n := by
          cases b
          · simp [cross, hn2, hn1, hn1.symm, hyn] at a1 a2
            refine ⟨a2, ?_⟩
            rw [← a1, a2]; ring
          · simp [cross, hn2, hn1, hn1.symm, hyn] at a1 a2
            refine ⟨?_, a1.symm⟩
            linear_combination -a2
        have hfix : act w y = y := by
          funext j
          by_cases e1 : j = n - 1
          · rw [e1, hlast.1, hlast.2]
          · by_cases e2 : j = n
            · rw [e2, hyn]
            · have a3 := congrFun h2 j
              cases b <;> simpa [cross, hn2, e1, e2] using a3
        refine ⟨y - Pi.single n (y n), ⟨fun j hj => ?_, ?_⟩, ?_⟩
        · simp only at hj
          by_cases e : j = n
          · subst e; simp
          · simp [Pi.single_apply, e, h1 j (by omega)]
        · simp only
          rw [map_sub, hfix, act_single hw]
        · rw [hφ]
          simp [Pi.single_apply, hn1, hlast.2]
    rw [← hmap]
    exact (Submodule.equivMapOfInjective φ hinj _).finrank_eq

lemma iso_inv {D E : Diagram} (h : Isotopic D E) :
    finrank F (Col (F := F) D) = finrank F (Col (F := F) E) := by
  induction h with
  | rel x y h => exact move_inv h.1 h.2.1 h.2.2
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ h1 h2 => exact h1.trans h2

/-- one linear condition costs at most one dimension -/
lemma codim {V : Type} [AddCommGroup V] [Module F V] (W : Submodule F V) [FiniteDimensional F W]
    (f : V →ₗ[F] F) : finrank F W ≤ finrank F (W ⊓ LinearMap.ker f : Submodule F V) + 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict W)
  have h1 : finrank F (LinearMap.range (f.domRestrict W)) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range (f.domRestrict W))
  have h2 : finrank F (LinearMap.ker (f.domRestrict W)) ≤
      finrank F (W ⊓ LinearMap.ker f : Submodule F V) := by
    have : FiniteDimensional F (W ⊓ LinearMap.ker f : Submodule F V) :=
      Submodule.finiteDimensional_of_le inf_le_left
    let g : LinearMap.ker (f.domRestrict W) →ₗ[F] (W ⊓ LinearMap.ker f : Submodule F V) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    apply LinearMap.finrank_le_finrank_of_injective (f := g)
    intro x y h
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')
  omega

lemma change_le (n : ℕ) (u v : List (ℕ × Bool)) (i : ℕ) (b : Bool) :
    finrank F (Col (F := F) (n, u ++ (i, b) :: v)) ≤
      finrank F (Col (F := F) (n, u ++ (i, !b) :: v)) + 1 := by
  let f : (ℕ → F) →ₗ[F] F := (LinearMap.proj (R := F) (φ := fun _ : ℕ => F) i - LinearMap.proj (i + 1)).comp (act u)
  refine (codim (Col (F := F) (n, u ++ (i, b) :: v)) f).trans (Nat.add_le_add_right (Submodule.finrank_mono ?_) 1)
  rintro x ⟨⟨h1, h2⟩, h3⟩
  have h3' : act u x i = act u x (i + 1) := by
    have : act u x i - act u x (i + 1) = 0 := h3
    linear_combination this
  refine ⟨h1, ?_⟩
  simp only [act_append, act_cons] at h2 ⊢
  have : cross (i, !b) (act u x) = cross (i, b) (act u x) := by
    funext j
    cases b <;> simp only [cross, h3', Bool.not_true, Bool.not_false] <;> simp <;>
      split_ifs <;> ring
  rw [this, h2]

lemma lower {k : ℕ} {D : Diagram} (h : UnknotIn k D) : finrank F (Col (F := F) D) ≤ k + 1 := by
  induction h with
  | unknot =>
    let f : Col (F := F) (1, []) →ₗ[F] F :=
      { toFun := fun x => x.1 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have := LinearMap.finrank_le_finrank_of_injective (f := f) (by
      intro x y h
      apply Subtype.ext
      funext j
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact h
      · rw [x.2.1 j hj, y.2.1 j hj])
    simpa using this
  | isotopy k D E h _ ih => rw [iso_inv h]; exact ih
  | change k n u v i b _ ih => exact (change_le n u v i b).trans (by omega)

def prodE {V : Type} [AddCommGroup V] [Module F V] (A B : Submodule F V) : A.prod B ≃ₗ[F] A × B where
  toFun p := (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
  invFun q := ⟨(q.1.1, q.2.1), q.1.2, q.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma sum_ge {D E : Diagram} (hD : Valid D) (hE : Valid E) :
    finrank F (Col (F := F) D) + finrank F (Col (F := F) E) ≤ finrank F (Col (F := F) (sum D E)) + 1 := by
  obtain ⟨n, w⟩ := D
  obtain ⟨m, v⟩ := E
  obtain ⟨hn, hw⟩ := hD
  obtain ⟨hm, hv⟩ := hE
  simp only at hn hw hm hv
  let W : Submodule F ((ℕ → F) × (ℕ → F)) := (Col (F := F) (n, w)).prod (Col (F := F) (m, v))
  have hW : finrank F W = finrank F (Col (F := F) (n, w)) + finrank F (Col (F := F) (m, v)) := by
    rw [← finrank_prod]
    exact (prodE (Col (F := F) (n, w)) (Col (F := F) (m, v))).finrank_eq
  have hWf : FiniteDimensional F W :=
    (prodE (Col (F := F) (n, w)) (Col (F := F) (m, v))).symm.finiteDimensional
  let f : ((ℕ → F) × (ℕ → F)) →ₗ[F] F :=
    (LinearMap.proj (R := F) (φ := fun _ : ℕ => F) (n - 1)).comp (LinearMap.fst F _ _) -
      (LinearMap.proj (R := F) (φ := fun _ : ℕ => F) 0).comp (LinearMap.snd F _ _)
  have h1 := codim W f
  rw [hW] at h1
  refine h1.trans ?_
  gcongr
  let G : ((ℕ → F) × (ℕ → F)) →ₗ[F] (ℕ → F) :=
    { toFun := fun p j => if j < n then p.1 j else p.2 (j - (n - 1))
      map_add' := by intro p q; funext j; simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; split_ifs <;> rfl
      map_smul' := by
        intro c p; funext j
        simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]; split_ifs <;> rfl }
  have hG : ∀ p j, G p j = if j < n then p.1 j else p.2 (j - (n - 1)) := fun _ _ => rfl
  have hmem : ∀ p ∈ (W ⊓ LinearMap.ker f : Submodule F _), G p ∈ Col (F := F) (sum (n, w) (m, v)) := by
    rintro ⟨x, z⟩ ⟨⟨⟨hx1, hx2⟩, ⟨hz1, hz2⟩⟩, h3⟩
    simp only at hx1 hx2 hz1 hz2
    have h3' : x (n - 1) = z 0 := by
      have : x (n - 1) - z 0 = 0 := h3
      linear_combination this
    have step1 : act w (G (x, z)) = G (x, z) := by
      have hl := act_local hw (x := x) (y := G (x, z)) (fun j hj => by rw [hG, if_pos hj])
      funext j
      by_cases hj : j < n
      · rw [hl.1 j hj, hx2, hG, if_pos hj]
      · exact hl.2 j (not_lt.mp hj)
    have hz : (fun j => G (x, z) (j + (n - 1))) = z := by
      funext j
      rw [hG]
      by_cases hj : j + (n - 1) < n
      · have : j = 0 := by omega
        subst this
        rw [if_pos hj]; simpa using h3'
      · rw [if_neg hj]; simp
    have hs := act_shift (n - 1) v (G (x, z))
    refine ⟨fun j hj => ?_, ?_⟩
    · simp only [OMA.S_arxiv_2412_09797_c2.sum] at hj
      rw [hG, if_neg (by omega)]
      exact hz1 _ (by omega)
    · simp only [OMA.S_arxiv_2412_09797_c2.sum]
      rw [act_append, step1]
      funext j
      by_cases hj : j < n - 1
      · exact hs.1 j hj
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + (n - 1) := ⟨j - (n - 1), by omega⟩
        rw [hs.2 k, hz, hz2]
        exact (congrFun hz k).symm
  let g : (W ⊓ LinearMap.ker f : Submodule F _) →ₗ[F] Col (F := F) (sum (n, w) (m, v)) :=
    (G.domRestrict _).codRestrict _ fun p => hmem p.1 p.2
  apply LinearMap.finrank_le_finrank_of_injective (f := g)
  rw [injective_iff_map_eq_zero]
  rintro ⟨⟨x, z⟩, ⟨⟨⟨hx1, hx2⟩, ⟨hz1, hz2⟩⟩, h3⟩⟩ h0
  have h0' : G (x, z) = 0 := congrArg Subtype.val h0
  have h3' : x (n - 1) = z 0 := by
    have : x (n - 1) - z 0 = 0 := h3
    linear_combination this
  have hx0 : x = 0 := by
    funext j
    by_cases hj : j < n
    · have := congrFun h0' j
      rw [hG, if_pos hj] at this; exact this
    · exact hx1 j (not_lt.mp hj)
  have hz0 : z = 0 := by
    funext j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [← h3', hx0]; rfl
    · have := congrFun h0' (j + (n - 1))
      rw [hG, if_neg (by omega)] at this
      simpa using this
  simp [hx0, hz0]

lemma trefoil_col (b : Bool) : 2 ≤ finrank (ZMod 3) (Col (F := ZMod 3) (2, [(0, b), (0, b), (0, b)])) := by
  have h3 : (3 : ZMod 3) = 0 := rfl
  let g : (Fin 2 → ZMod 3) →ₗ[ZMod 3] Col (F := ZMod 3) (2, [(0, b), (0, b), (0, b)]) :=
    { toFun := fun c => ⟨fun j => if j = 0 then c 0 else if j = 1 then c 1 else 0, by
        refine ⟨fun j hj => by
          simp only at hj
          show (if j = 0 then c 0 else if j = 1 then c 1 else 0) = 0
          rw [if_neg (by omega), if_neg (by omega)], ?_⟩
        simp only [act_cons]
        show cross (0, b) (cross (0, b) (cross (0, b) _)) = _
        funext j
        rcases j with _ | _ | j
        · cases b <;> simp [cross]
          · linear_combination (c 0 - c 1) * h3
          · linear_combination (c 1 - c 0) * h3
        · cases b <;> simp [cross]
          · linear_combination (c 0 - c 1) * h3
          · linear_combination (c 1 - c 0) * h3
        · cases b <;> simp [cross]⟩
      map_add' := by
        intro c d; apply Subtype.ext; funext j
        rcases j with _ | _ | j <;> simp
      map_smul' := by
        intro c d; apply Subtype.ext; funext j
        rcases j with _ | _ | j <;> simp }
  have := LinearMap.finrank_le_finrank_of_injective (f := g) (by
    intro c d h
    have h' := congrArg Subtype.val h
    funext i
    fin_cases i
    · simpa [g] using congrFun h' 0
    · simpa [g] using congrFun h' 1)
  simpa using this

lemma valid_sum {D E : Diagram} (hD : Valid D) (hE : Valid E) : Valid (sum D E) := by
  obtain ⟨h1, h2⟩ := hD
  obtain ⟨h3, h4⟩ := hE
  refine ⟨by simp only [OMA.S_arxiv_2412_09797_c2.sum]; omega, ?_⟩
  intro l hl
  simp only [OMA.S_arxiv_2412_09797_c2.sum, List.mem_append, List.mem_map] at hl ⊢
  rcases hl with hl | ⟨l', hl', rfl⟩
  · have := h2 l hl; omega
  · have := h4 l' hl'; simp only; omega

lemma valid_T (b : Bool) : Valid (2, [(0, b), (0, b), (0, b)]) := by
  refine ⟨by norm_num, ?_⟩
  intro l hl
  simp at hl; simp [hl]

lemma valid_trefoils (bs : List Bool) : Valid (trefoils bs) := by
  induction bs with
  | nil => exact ⟨le_rfl, by simp [trefoils]⟩
  | cons b bs ih => exact valid_sum ih (valid_T b)

lemma trefoils_col (bs : List Bool) :
    bs.length + 1 ≤ finrank (ZMod 3) (Col (F := ZMod 3) (trefoils bs)) := by
  induction bs with
  | nil =>
    let g : ZMod 3 →ₗ[ZMod 3] Col (F := ZMod 3) (trefoils []) :=
      { toFun := fun c => ⟨Pi.single 0 c, fun j hj => by
          have : j ≠ 0 := by simp only [trefoils] at hj; omega
          simp [Pi.single_apply, this], rfl⟩
        map_add' := fun c d => Subtype.ext (Pi.single_add _ _ _)
        map_smul' := fun c d => Subtype.ext (by simp [← Pi.single_smul]) }
    have := LinearMap.finrank_le_finrank_of_injective (f := g) (by
      intro c d h
      have := congrFun (congrArg Subtype.val h) 0
      simpa [g] using this)
    simpa using this
  | cons b bs ih =>
    have h1 : finrank (ZMod 3) (Col (F := ZMod 3) (trefoils bs)) +
        finrank (ZMod 3) (Col (F := ZMod 3) (2, [(0, b), (0, b), (0, b)])) ≤
        finrank (ZMod 3) (Col (F := ZMod 3) (trefoils (b :: bs))) + 1 :=
      sum_ge (F := ZMod 3) (valid_trefoils bs) (valid_T b)
    have h2 := trefoil_col b
    rw [List.length_cons]
    omega

lemma trefoils_unknot (bs : List Bool) : UnknotIn bs.length (trefoils bs) := by
  induction bs with
  | nil => exact UnknotIn.unknot
  | cons b bs ih =>
    have hv := valid_trefoils bs
    have hv1 := valid_trefoils (b :: bs)
    rcases hD : trefoils bs with ⟨n, w⟩
    rw [hD] at ih hv
    obtain ⟨hn, hw⟩ := hv
    simp only at hn hw
    have e : trefoils (b :: bs) = (n + 1, (w ++ [(n - 1, b)]) ++ (n - 1, b) :: [(n - 1, b)]) := by
      simp [trefoils, hD, OMA.S_arxiv_2412_09797_c2.sum]
    rw [e] at hv1 ⊢
    apply UnknotIn.change
    have v0 : Valid (n, w) := ⟨hn, hw⟩
    have v1 : Valid (n + 1, w ++ [(n - 1, b)]) := by
      refine ⟨by omega, ?_⟩
      intro l hl
      simp only [List.mem_append, List.mem_singleton] at hl ⊢
      rcases hl with hl | rfl
      · have := hw l hl; omega
      · simp only; omega
    have v2 : Valid (n + 1, (w ++ [(n - 1, b)]) ++ (n - 1, !b) :: [(n - 1, b)]) := by
      refine ⟨by omega, ?_⟩
      intro l hl
      simp only [List.mem_append, List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
      rcases hl with (hl | rfl) | rfl | rfl
      · have := hw l hl; omega
      all_goals simp only; omega
    refine UnknotIn.isotopy _ _ (n, w) ?_ ih
    have m1 : Move (n + 1, w ++ [(n - 1, b)])
        (n + 1, (w ++ [(n - 1, b)]) ++ (n - 1, !b) :: [(n - 1, b)]) := by
      have := Move.cancel (n + 1) w [(n - 1, b)] (n - 1) b
      simpa using this
    have m2 : Move (n, w) (n + 1, w ++ [(n - 1, b)]) := Move.stab n w b
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨v1, v2, m1⟩))
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨v0, v1, m2⟩))

lemma le_unk {c : ℕ} {D : Diagram} (h : ∀ k, UnknotIn k D → c ≤ k) : (c : ℕ∞) ≤ unknotting D :=
  le_iInf₂ fun k hk => by exact_mod_cast h k hk

lemma unk_trefoils (bs : List Bool) : unknotting (trefoils bs) = bs.length := by
  apply le_antisymm
  · exact iInf₂_le (f := fun (k : ℕ) (_ : UnknotIn k (trefoils bs)) => (k : ℕ∞)) _ (trefoils_unknot bs)
  · apply le_unk
    intro k hk
    have h1 := lower (F := ZMod 3) hk
    have h2 := trefoils_col bs
    omega

lemma sum_trefoils (bs cs : List Bool) : sum (trefoils bs) (trefoils cs) = trefoils (cs ++ bs) := by
  induction cs with
  | nil => simp [trefoils, OMA.S_arxiv_2412_09797_c2.sum]
  | cons c cs ih =>
    rw [List.cons_append]
    simp only [trefoils]
    rw [← ih]
    have h1 := (valid_trefoils bs).1
    have h2 := (valid_trefoils cs).1
    have e : (trefoils cs).1 - 1 + ((trefoils bs).1 - 1) = (trefoils bs).1 + (trefoils cs).1 - 1 - 1 := by
      omega
    simp only [OMA.S_arxiv_2412_09797_c2.sum, List.map_append, List.map_map, List.append_assoc, List.map_cons,
      List.map_nil, zero_add, e]
    refine Prod.ext (by simp only; omega) rfl

end UnkB

open UnkB in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_09797_c2.main := by
  refine ⟨?_, ?_, fun bs => ⟨valid_trefoils bs, unk_trefoils bs⟩, ?_⟩
  · intro p _ K _
    rw [colDim_eq]
    set c := Module.finrank (ZMod p) (Col (F := ZMod p) K) with hc
    have h : ((c - 1 : ℕ) : ℕ∞) ≤ unknotting K := le_unk fun k hk => by
      have := lower (F := ZMod p) hk
      omega
    calc (c : ℕ∞) ≤ ((c - 1 : ℕ) : ℕ∞) + 1 := by exact_mod_cast (by omega : c ≤ c - 1 + 1)
      _ ≤ _ := by gcongr
  · intro p _ K L hK hL h1 h2
    rw [colDim_eq] at h1 h2
    have hs := sum_ge (F := ZMod p) hK hL
    have f1 : unknotting K ≠ ⊤ := by intro h; rw [h] at h1; simp at h1
    have f2 : unknotting L ≠ ⊤ := by intro h; rw [h] at h2; simp at h2
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp f1
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp f2
    rw [← ha] at h1 ⊢
    rw [← hb] at h2 ⊢
    have h1' : a + 1 = Module.finrank (ZMod p) (Col (F := ZMod p) K) := by exact_mod_cast h1
    have h2' : b + 1 = Module.finrank (ZMod p) (Col (F := ZMod p) L) := by exact_mod_cast h2
    have : ((a + b : ℕ) : ℕ∞) ≤ unknotting (sum K L) := le_unk fun k hk => by
      have := lower (F := ZMod p) hk
      omega
    exact_mod_cast this
  · intro bs cs
    rw [sum_trefoils, unk_trefoils, unk_trefoils, unk_trefoils, List.length_append]
    push_cast; ring

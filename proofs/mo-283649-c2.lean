import OMAStatements.S_mo_283649_c2
import Mathlib

/-!
Proof of `mo-283649-c2` (radical and left/right socle of the path algebra of any acyclic quiver).

Credit: @pankajarm; conjunct (i) reuses the proof from `proofs/mo-283649.lean` by @faddat
(pull request 209920).

For conjunct (ii), we prove the 3-way equivalence for the left socle:
  `InLeftSocle x → (∀ r, InArrowIdeal r → pathMul r x = 0) → (∀ p ∈ x.support, IsSource Arrow p.1) → InLeftSocle x`
and the symmetric 3-way equivalence for the right socle (with `pathMul x r = 0` and
`IsSink Arrow p.2.1`). The key finite-support acyclicity lemma shows that if `InArrowIdeal r`
and `pathMul r x = x` (respectively `pathMul x r = x`), then `x = 0`, which forces the arrow
ideal to annihilate every minimal left (respectively right) ideal.
-/

open OMA.S_mo_283649_c2

namespace OMA.P_mo_283649_c2

variable {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}

lemma length_castStart {u₁ u₂ v : V} (h : u₁ = u₂) (p : Path Arrow u₂ v) :
    (p.castStart h).length = p.length := by
  subst h; rfl

lemma length_comp : ∀ {u v w : V} (p : Path Arrow u v) (q : Path Arrow v w),
    (p.comp q).length = p.length + q.length
  | _, _, _, .nil _, q => by simp [Path.comp, Path.length]
  | _, _, _, .cons _ p, q => by
    show (p.comp q).length + 1 = (p.length + 1) + q.length
    rw [length_comp p q]; omega

lemma comp_nil_right : ∀ {u v : V} (p : Path Arrow u v), p.comp (Path.nil v) = p
  | _, _, .nil _ => rfl
  | _, _, .cons a p => congrArg (Path.cons a) (comp_nil_right p)

lemma comp_assoc : ∀ {u v w z : V} (p : Path Arrow u v) (q : Path Arrow v w) (r : Path Arrow w z),
    (p.comp q).comp r = p.comp (q.comp r)
  | _, _, _, _, .nil _, _, _ => rfl
  | _, _, _, _, .cons a p, q, r => congrArg (Path.cons a) (comp_assoc p q r)

lemma comp_castStart {u v₁ v₂ w : V} (p : Path Arrow u v₁) (h : v₁ = v₂) (q : Path Arrow v₂ w) :
    (p.comp (q.castStart h)).length = p.length + q.length := by
  rw [length_comp, length_castStart]

lemma length_eq_zero_of_isSource_end :
    ∀ {u v : V} (p : Path Arrow u v), IsSource Arrow v → p.length = 0
  | _, _, .nil _, _ => rfl
  | _, _, .cons a (.nil _), hv => False.elim ((hv _).false a)
  | _, _, .cons _ (.cons b p), hv => by
    have h0 := length_eq_zero_of_isSource_end (.cons b p) hv
    simp [Path.length] at h0

lemma length_eq_zero_of_isSink_start {u v : V} (p : Path Arrow u v) (hu : IsSink Arrow u) :
    p.length = 0 := by
  cases p with
  | nil _ => rfl
  | cons a _ => exact False.elim ((hu _).false a)

lemma path_comp_right_inj : ∀ {u v w : V} (p₁ p₂ : Path Arrow u v) (r : Path Arrow v w),
    p₁.comp r = p₂.comp r → p₁ = p₂
  | _, _, _, .nil _, .nil _, _, _ => rfl
  | _, _, _, .nil _, .cons _ p₂, r, h => by
    have hl := congrArg Path.length h
    simp [Path.comp, Path.length, length_comp] at hl
    omega
  | _, _, _, .cons _ p₁, .nil _, r, h => by
    have hl := congrArg Path.length h
    simp [Path.comp, Path.length, length_comp] at hl
    omega
  | _, _, _, .cons (w := w₁) a₁ p₁, .cons (w := w₂) a₂ p₂, r, h => by
    simp only [Path.comp] at h
    injection h with _ hw _ ha hp
    subst hw
    have ha' : a₁ = a₂ := eq_of_heq ha
    have hp' : p₁.comp r = p₂.comp r := eq_of_heq hp
    subst ha'
    exact congrArg (Path.cons a₁) (path_comp_right_inj p₁ p₂ r hp')

lemma mem_support_pathMul {f g : PathAlg K Arrow} {s : AnyPath Arrow}
    (hs : s ∈ (pathMul f g).support) :
    ∃ p ∈ f.support, ∃ q ∈ g.support, ∃ h : p.2.1 = q.1,
      s = ⟨p.1, q.2.1, p.2.2.comp (q.2.2.castStart h)⟩ := by
  classical
  unfold pathMul at hs
  unfold Finsupp.sum at hs
  have h1 := Finsupp.support_finsetSum hs
  rw [Finset.mem_biUnion] at h1
  obtain ⟨p, hp, hs2⟩ := h1
  beta_reduce at hs2
  have h2 := Finsupp.support_finsetSum hs2
  rw [Finset.mem_biUnion] at h2
  obtain ⟨q, hq, hs3⟩ := h2
  by_cases h : p.2.1 = q.1
  · rw [dif_pos h] at hs3
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset hs3)
    exact ⟨p, hp, q, hq, h, this⟩
  · rw [dif_neg h] at hs3
    simp at hs3

lemma pos_of_ideal {x : PathAlg K Arrow} (hx : InArrowIdeal x) :
    ∀ s ∈ x.support, 0 < s.2.2.length := by
  classical
  induction hx with
  | of_arrow a =>
    intro s hs
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset hs)
    rw [this]; simp [Path.length]
  | zero => intro s hs; simp at hs
  | add _ _ ih1 ih2 =>
    intro s hs
    rcases Finset.mem_union.mp (Finsupp.support_add hs) with h | h
    exacts [ih1 s h, ih2 s h]
  | neg _ ih => intro s hs; rw [Finsupp.support_neg] at hs; exact ih s hs
  | mul_left r _ ih =>
    intro s hs
    obtain ⟨p, _, q, hq, h, rfl⟩ := mem_support_pathMul hs
    have := ih q hq
    simp only [length_comp, length_castStart]; omega
  | mul_right r _ ih =>
    intro s hs
    obtain ⟨p, hp, q, _, h, rfl⟩ := mem_support_pathMul hs
    have := ih p hp
    simp only [length_comp, length_castStart]; omega

lemma pathMul_zero_right (f : PathAlg K Arrow) : pathMul f 0 = 0 := by
  unfold pathMul
  simp

lemma pathMul_zero_left (g : PathAlg K Arrow) : pathMul 0 g = 0 := by
  unfold pathMul
  simp

lemma pathMul_add (f g h : PathAlg K Arrow) :
    pathMul f (g + h) = pathMul f g + pathMul f h := by
  unfold pathMul
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro p _
  apply Finsupp.sum_add_index'
  · intro q; split_ifs <;> simp
  · intro q b₁ b₂; split_ifs <;> simp [mul_add, Finsupp.single_add]

lemma add_pathMul (f g h : PathAlg K Arrow) :
    pathMul (f + g) h = pathMul f h + pathMul g h := by
  unfold pathMul
  apply Finsupp.sum_add_index'
  · intro p
    unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro q _
    dsimp only
    split_ifs <;> simp
  · intro p a₁ a₂
    rw [← Finsupp.sum_add]
    apply Finsupp.sum_congr
    intro q _
    split_ifs <;> simp [add_mul, Finsupp.single_add]

noncomputable def mulL (f : PathAlg K Arrow) : PathAlg K Arrow →+ PathAlg K Arrow :=
  AddMonoidHom.mk' (pathMul f) (pathMul_add f)

noncomputable def mulR (g : PathAlg K Arrow) : PathAlg K Arrow →+ PathAlg K Arrow :=
  AddMonoidHom.mk' (fun f => pathMul f g) (fun f₁ f₂ => add_pathMul f₁ f₂ g)

lemma pathMul_neg_right (f g : PathAlg K Arrow) : pathMul f (-g) = -pathMul f g :=
  map_neg (mulL f) g

lemma neg_pathMul (f g : PathAlg K Arrow) : pathMul (-f) g = -pathMul f g :=
  map_neg (mulR g) f

lemma pathMul_single_single (p q : AnyPath Arrow) (a b : K) :
    pathMul (Finsupp.single p a) (Finsupp.single q b) =
      letI := Classical.decEq V
      if h : p.2.1 = q.1 then
        Finsupp.single ⟨p.1, q.2.1, p.2.2.comp (q.2.2.castStart h)⟩ (a * b)
      else 0 := by
  unfold pathMul
  rw [Finsupp.sum_single_index]
  · rw [Finsupp.sum_single_index]
    split_ifs <;> simp
  · unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro s _
    dsimp only
    split_ifs <;> simp

lemma pathMul_assoc (f g h : PathAlg K Arrow) :
    pathMul (pathMul f g) h = pathMul f (pathMul g h) := by
  induction f using Finsupp.induction with
  | zero => simp [pathMul_zero_left]
  | single_add p a f' _ _ ihf =>
    rw [add_pathMul, add_pathMul, add_pathMul, ihf]
    congr 1
    clear ihf
    induction g using Finsupp.induction with
    | zero => simp [pathMul_zero_right, pathMul_zero_left]
    | single_add q b g' _ _ ihg =>
      rw [pathMul_add, add_pathMul, add_pathMul, pathMul_add, ihg]
      congr 1
      clear ihg
      induction h using Finsupp.induction with
      | zero => simp [pathMul_zero_right]
      | single_add r c h' _ _ ihh =>
        rw [pathMul_add, pathMul_add, pathMul_add, ihh]
        congr 1
        rcases p with ⟨u₁, v₁, pp⟩
        rcases q with ⟨u₂, v₂, qq⟩
        rcases r with ⟨u₃, v₃, rr⟩
        simp only [pathMul_single_single]
        by_cases h1 : v₁ = u₂
        · subst h1
          by_cases h2 : v₂ = u₃
          · subst h2
            rw [dif_pos rfl, dif_pos rfl, pathMul_single_single, pathMul_single_single]
            dsimp only
            rw [dif_pos rfl, dif_pos rfl]
            simp only [Path.castStart, comp_assoc, mul_assoc]
          · rw [dif_pos rfl, dif_neg h2, pathMul_single_single, pathMul_zero_right]
            dsimp only
            rw [dif_neg h2]
        · by_cases h2 : v₂ = u₃
          · subst h2
            rw [dif_neg h1, dif_pos rfl, pathMul_zero_left, pathMul_single_single]
            dsimp only
            rw [dif_neg h1]
          · rw [dif_neg h1, dif_neg h2, pathMul_zero_left, pathMul_zero_right]

noncomputable def ySeq (z : PathAlg K Arrow) : ℕ → PathAlg K Arrow
  | 0 => 0
  | m + 1 => ySeq z m - (z + ySeq z m + pathMul z (ySeq z m))

noncomputable def wSeq (z : PathAlg K Arrow) (m : ℕ) : PathAlg K Arrow :=
  z + ySeq z m + pathMul z (ySeq z m)

lemma wSeq_zero (z : PathAlg K Arrow) : wSeq z 0 = z := by
  simp [wSeq, ySeq, pathMul_zero_right]

lemma wSeq_succ (z : PathAlg K Arrow) (m : ℕ) :
    wSeq z (m + 1) = - pathMul z (wSeq z m) := by
  have key : ∀ a b : PathAlg K Arrow, pathMul z (a - b) = pathMul z a - pathMul z b :=
    fun a b => map_sub (mulL z) a b
  simp only [wSeq, ySeq]
  rw [key]
  abel

def Reach (Arrow : V → V → Type) (u v : V) : Prop := ∃ p : Path Arrow u v, 0 < p.length

lemma reach_trans {a b d : V} (h1 : Reach Arrow a b) (h2 : Reach Arrow b d) :
    Reach Arrow a d := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  exact ⟨p.comp q, by rw [length_comp]; omega⟩

lemma reach_of_eq (p q : AnyPath Arrow) (h : p.2.1 = q.1) (hp : 0 < p.2.2.length) :
    Reach Arrow p.1 q.1 := by
  obtain ⟨a, b, pp⟩ := p
  obtain ⟨c, d, qq⟩ := q
  simp only at h hp ⊢
  subst h
  exact ⟨pp, hp⟩

lemma reach_of_eq_end (p q : AnyPath Arrow) (h : p.2.1 = q.1) (hq : 0 < q.2.2.length) :
    Reach Arrow p.2.1 q.2.1 := by
  obtain ⟨a, b, pp⟩ := p
  obtain ⟨c, d, qq⟩ := q
  simp only at h hq ⊢
  subst h
  exact ⟨qq, hq⟩

lemma nilp (z : PathAlg K Arrow) (hac : Acyclic Arrow)
    (hz : ∀ s ∈ z.support, 0 < s.2.2.length) : ∃ m, wSeq z m = 0 := by
  classical
  let S0 : Finset V := z.support.image (fun s => s.1) ∪ z.support.image (fun s => s.2.1)
  let c : V → ℕ := fun v => (S0.filter (fun u => Reach Arrow v u)).card
  have hc : ∀ a b, Reach Arrow a b → b ∈ S0 → c b < c a := by
    intro a b hab hb
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨b, Finset.mem_filter.mpr ⟨hb, hab⟩, ?_⟩
      intro hb2
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hb2).2
      have := hac b p
      omega
    · intro u hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨hu1, reach_trans hab hu2⟩
  have claim : ∀ k, ∀ s ∈ (wSeq z k).support, s.1 ∈ S0 ∧ k ≤ c s.1 := by
    intro k
    induction k with
    | zero =>
      intro s hs
      rw [wSeq_zero] at hs
      exact ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨s, hs, rfl⟩)), Nat.zero_le _⟩
    | succ k ih =>
      intro s hs
      rw [wSeq_succ, Finsupp.support_neg] at hs
      obtain ⟨p, hp, q, hq, h, rfl⟩ := mem_support_pathMul hs
      obtain ⟨hq1, hq2⟩ := ih q hq
      have hr := reach_of_eq p q h (hz p hp)
      have := hc p.1 q.1 hr hq1
      exact ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨p, hp, rfl⟩)), by
        show k + 1 ≤ c p.1; omega⟩
  refine ⟨S0.card + 1, ?_⟩
  by_contra hne
  obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hne
  obtain ⟨_, h2⟩ := claim _ s hs
  have : c s.1 ≤ S0.card := Finset.card_filter_le _ _
  omega

lemma eq_zero_of_pathMul_eq_self_left (hac : Acyclic Arrow) {r x : PathAlg K Arrow}
    (hr : ∀ s ∈ r.support, 0 < s.2.2.length) (hfix : pathMul r x = x) : x = 0 := by
  classical
  let S0 : Finset V := r.support.image (fun s => s.1) ∪ r.support.image (fun s => s.2.1)
  let c : V → ℕ := fun v => (S0.filter (fun u => Reach Arrow v u)).card
  have hc : ∀ a b, Reach Arrow a b → b ∈ S0 → c b < c a := by
    intro a b hab hb
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨b, Finset.mem_filter.mpr ⟨hb, hab⟩, ?_⟩
      intro hb2
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hb2).2
      have := hac b p
      omega
    · intro u hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨hu1, reach_trans hab hu2⟩
  have hS0 : ∀ s ∈ x.support, s.1 ∈ S0 := by
    intro s hs
    rw [← hfix] at hs
    obtain ⟨p, hp, _, _, _, rfl⟩ := mem_support_pathMul hs
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
  have claim : ∀ k, ∀ s ∈ x.support, k ≤ c s.1 := by
    intro k
    induction k with
    | zero => intro _ _; exact Nat.zero_le _
    | succ k ih =>
      intro s hs
      rw [← hfix] at hs
      obtain ⟨p, hp, q, hq, h, rfl⟩ := mem_support_pathMul hs
      have hq1 : q.1 ∈ S0 := hS0 q hq
      have hq2 : k ≤ c q.1 := ih q hq
      have hr' := reach_of_eq p q h (hr p hp)
      have := hc p.1 q.1 hr' hq1
      show k + 1 ≤ c p.1
      omega
  by_contra hne
  obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hne
  have h1 := claim (S0.card + 1) s hs
  have h2 : c s.1 ≤ S0.card := Finset.card_filter_le _ _
  omega

lemma eq_zero_of_pathMul_eq_self_right (hac : Acyclic Arrow) {r x : PathAlg K Arrow}
    (hr : ∀ s ∈ r.support, 0 < s.2.2.length) (hfix : pathMul x r = x) : x = 0 := by
  classical
  let S0 : Finset V := r.support.image (fun s => s.1) ∪ r.support.image (fun s => s.2.1)
  let c : V → ℕ := fun v => (S0.filter (fun u => Reach Arrow u v)).card
  have hc : ∀ a b, Reach Arrow a b → a ∈ S0 → c a < c b := by
    intro a b hab ha
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩, ?_⟩
      intro ha2
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp ha2).2
      have := hac a p
      omega
    · intro u hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨hu1, reach_trans hu2 hab⟩
  have hS0 : ∀ s ∈ x.support, s.2.1 ∈ S0 := by
    intro s hs
    rw [← hfix] at hs
    obtain ⟨_, _, q, hq, _, rfl⟩ := mem_support_pathMul hs
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨q, hq, rfl⟩))
  have claim : ∀ k, ∀ s ∈ x.support, k ≤ c s.2.1 := by
    intro k
    induction k with
    | zero => intro _ _; exact Nat.zero_le _
    | succ k ih =>
      intro s hs
      rw [← hfix] at hs
      obtain ⟨p, hp, q, hq, h, rfl⟩ := mem_support_pathMul hs
      have hp1 : p.2.1 ∈ S0 := hS0 p hp
      have hp2 : k ≤ c p.2.1 := ih p hp
      have hr' := reach_of_eq_end p q h (hr q hq)
      have := hc p.2.1 q.2.1 hr' hp1
      show k + 1 ≤ c q.2.1
      omega
  by_contra hne
  obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hne
  have h1 := claim (S0.card + 1) s hs
  have h2 : c s.2.1 ≤ S0.card := Finset.card_filter_le _ _
  omega

lemma e_of_len0 (s : AnyPath Arrow) (h : s.2.2.length = 0) :
    s = ⟨s.1, s.1, Path.nil s.1⟩ := by
  obtain ⟨u, v, p⟩ := s
  cases p with
  | nil => rfl
  | cons _ _ => simp [Path.length] at h

lemma comp_eq_nil (p q : AnyPath Arrow) (h : p.2.1 = q.1) (v : V)
    (he : (⟨p.1, q.2.1, p.2.2.comp (q.2.2.castStart h)⟩ : AnyPath Arrow) = ⟨v, v, Path.nil v⟩) :
    p = ⟨v, v, Path.nil v⟩ ∧ q = ⟨v, v, Path.nil v⟩ := by
  have hl : (p.2.2.comp (q.2.2.castStart h)).length = 0 := by
    have := congrArg (fun s : AnyPath Arrow => s.2.2.length) he
    simpa [Path.length] using this
  rw [length_comp, length_castStart] at hl
  have hp := e_of_len0 p (by omega)
  have hq := e_of_len0 q (by omega)
  have h1 := congrArg (fun s : AnyPath Arrow => s.1) he
  have h2 := congrArg (fun s : AnyPath Arrow => s.2.1) he
  simp only at h1 h2
  have hq2 : q.2.1 = q.1 := by
    have := congrArg (fun s : AnyPath Arrow => s.2.1) hq
    simpa using this
  have hq1 : q.1 = v := by rw [← hq2, h2]
  rw [h1] at hp
  rw [hq1] at hq
  exact ⟨hp, hq⟩

lemma pathMul_apply_nil (f g : PathAlg K Arrow) (v : V) :
    pathMul f g ⟨v, v, Path.nil v⟩ = f ⟨v, v, Path.nil v⟩ * g ⟨v, v, Path.nil v⟩ := by
  classical
  unfold pathMul
  unfold Finsupp.sum
  rw [Finsupp.finsetSum_apply]
  beta_reduce
  rw [Finset.sum_eq_single (⟨v, v, Path.nil v⟩ : AnyPath Arrow)]
  · rw [Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single (⟨v, v, Path.nil v⟩ : AnyPath Arrow)]
    · rw [dif_pos rfl]
      exact Finsupp.single_eq_same
    · intro q _ hne
      split_ifs with h
      · rw [Finsupp.single_apply, if_neg]
        intro hc
        exact hne (comp_eq_nil _ _ h v hc).2
      · simp
    · intro hn
      rw [Finsupp.notMem_support_iff.mp hn]
      simp
  · intro p _ hne
    rw [Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro q _
    split_ifs with h
    · rw [Finsupp.single_apply, if_neg]
      intro hc
      exact hne (comp_eq_nil _ _ h v hc).1
    · simp
  · intro hn
    rw [Finsupp.notMem_support_iff.mp hn]
    simp

lemma single_mul_single {u w v : V} (a : Arrow u w) (p : Path Arrow w v) (c : K) :
    pathMul (Finsupp.single (⟨u, w, Path.cons a (Path.nil w)⟩ : AnyPath Arrow) (1 : K))
      (Finsupp.single (⟨w, v, p⟩ : AnyPath Arrow) c) =
    Finsupp.single (⟨u, v, Path.cons a p⟩ : AnyPath Arrow) c := by
  rw [pathMul_single_single]
  simp [Path.comp, Path.castStart]

lemma ideal_of_pos (x : PathAlg K Arrow) (hx : ∀ s ∈ x.support, 0 < s.2.2.length) :
    InArrowIdeal x := by
  classical
  have hsum : x = ∑ s ∈ x.support, Finsupp.single s (x s) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    rfl
  rw [hsum]
  apply Finset.sum_induction _ (fun y => InArrowIdeal y)
  · intro _ _ ha hb; exact InArrowIdeal.add ha hb
  · exact InArrowIdeal.zero
  · intro s hs
    have hl := hx s hs
    obtain ⟨u, v, p⟩ := s
    cases p with
    | nil => simp [Path.length] at hl
    | @cons _ w _ a p =>
      rw [← single_mul_single a p]
      exact InArrowIdeal.mul_right _ (InArrowIdeal.of_arrow a)

lemma pathMul_arrow_left_apply {w u v : V} (a : Arrow w u) (γ : Path Arrow u v)
    (x : PathAlg K Arrow) :
    pathMul (Finsupp.single ⟨w, u, Path.cons a (Path.nil u)⟩ (1 : K)) x
      ⟨w, v, Path.cons a γ⟩ = x ⟨u, v, γ⟩ := by
  classical
  unfold pathMul
  rw [Finsupp.sum_single_index]
  · unfold Finsupp.sum
    rw [Finsupp.finsetSum_apply]
    dsimp only
    rw [Finset.sum_eq_single (⟨u, v, γ⟩ : AnyPath Arrow)]
    · rw [dif_pos rfl]
      simp [Path.comp, Path.castStart]
    · intro q _ hne
      split_ifs with h
      · rw [Finsupp.single_apply, if_neg]
        intro heq
        apply hne
        rcases q with ⟨q1, q2, qp⟩
        simp only at h heq
        subst h
        simp only [Path.comp, Path.castStart] at heq
        have hq2 : q2 = v := by
          have := congrArg (fun s : AnyPath Arrow => s.2.1) heq
          simpa using this
        subst hq2
        have hp_eq : Path.cons a qp = Path.cons a γ := by
          injection heq with _ heq2
          injection heq2
        injection hp_eq with _ _ _ _ hqp
        subst hqp
        rfl
      · simp
    · intro hn
      rw [Finsupp.notMem_support_iff.mp hn]
      simp
  · unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro q _
    dsimp only
    split_ifs <;> simp

lemma pathMul_arrow_right_apply {u v w : V} (γ : Path Arrow u v) (a : Arrow v w)
    (x : PathAlg K Arrow) :
    pathMul x (Finsupp.single ⟨v, w, Path.cons a (Path.nil w)⟩ (1 : K))
      ⟨u, w, γ.comp (Path.cons a (Path.nil w))⟩ = x ⟨u, v, γ⟩ := by
  classical
  have hinner : ∀ (p : AnyPath Arrow) (c : K),
      (Finsupp.single (⟨v, w, Path.cons a (Path.nil w)⟩ : AnyPath Arrow) (1 : K)).sum
        (fun (q : AnyPath Arrow) (b : K) => if h : p.2.1 = q.1 then
          Finsupp.single (⟨p.1, q.2.1, p.2.2.comp (Path.castStart h q.2.2)⟩ : AnyPath Arrow)
            (c * b) else 0) =
      if h : p.2.1 = v then
        Finsupp.single (⟨p.1, w, p.2.2.comp (Path.castStart h (Path.cons a (Path.nil w)))⟩ :
          AnyPath Arrow) c
      else 0 := by
    intro p c
    rw [Finsupp.sum_single_index]
    · simp
    · split_ifs <;> simp
  unfold pathMul
  simp_rw [hinner]
  unfold Finsupp.sum
  rw [Finsupp.finsetSum_apply]
  dsimp only
  rw [Finset.sum_eq_single (⟨u, v, γ⟩ : AnyPath Arrow)]
  · rw [dif_pos rfl]
    simp [Path.castStart]
  · intro p _ hne
    split_ifs with h
    · rw [Finsupp.single_apply, if_neg]
      intro heq
      apply hne
      rcases p with ⟨p1, p2, pp⟩
      simp only at h heq
      subst h
      simp only [Path.castStart] at heq
      have hp1 : p1 = u := by
        have := congrArg (fun s : AnyPath Arrow => s.1) heq
        simpa using this
      subst hp1
      have hp_eq : pp.comp (Path.cons a (Path.nil w)) = γ.comp (Path.cons a (Path.nil w)) := by
        injection heq with _ heq2
        injection heq2
      have hpp : pp = γ := path_comp_right_inj pp γ (Path.cons a (Path.nil w)) hp_eq
      subst hpp
      rfl
    · simp
  · intro hn
    rw [Finsupp.notMem_support_iff.mp hn]
    simp

lemma pathMul_single_of_isSource {p : AnyPath Arrow} (hp : IsSource Arrow p.1)
    (r : PathAlg K Arrow) (a : K) :
    pathMul r (Finsupp.single p a) =
      Finsupp.single p (r ⟨p.1, p.1, Path.nil p.1⟩ * a) := by
  classical
  rcases p with ⟨p1, p2, pp⟩
  simp only at hp ⊢
  induction r using Finsupp.induction with
  | zero => simp [pathMul_zero_left]
  | single_add q b r' _ _ ihr =>
    rw [add_pathMul, ihr, pathMul_single_single]
    by_cases h : q.2.1 = p1
    · have hlen0 : q.2.2.length = 0 := by
        have hsrc : IsSource Arrow q.2.1 := h.symm ▸ hp
        exact length_eq_zero_of_isSource_end q.2.2 hsrc
      have hq : q = ⟨p1, p1, Path.nil p1⟩ := by
        have hq0 := e_of_len0 q hlen0
        have hq1 : q.1 = p1 := by
          have := congrArg (fun s : AnyPath Arrow => s.2.1) hq0
          simp only at this
          rw [← this, h]
        rw [hq1] at hq0
        exact hq0
      subst hq
      simp only [dif_pos rfl, Path.comp, Path.castStart, Finsupp.add_apply,
        Finsupp.single_eq_same, add_mul, Finsupp.single_add]
    · have hne : (⟨p1, p1, Path.nil p1⟩ : AnyPath Arrow) ≠ q := by
        intro hq
        apply h
        rw [← hq]
      simp only [dif_neg h, zero_add, Finsupp.add_apply, Finsupp.single_eq_of_ne hne]

lemma pathMul_single_of_isSink {p : AnyPath Arrow} (hp : IsSink Arrow p.2.1)
    (r : PathAlg K Arrow) (a : K) :
    pathMul (Finsupp.single p a) r =
      Finsupp.single p (a * r ⟨p.2.1, p.2.1, Path.nil p.2.1⟩) := by
  classical
  rcases p with ⟨p1, p2, pp⟩
  simp only at hp ⊢
  induction r using Finsupp.induction with
  | zero => simp [pathMul_zero_right]
  | single_add q b r' _ _ ihr =>
    rw [pathMul_add, ihr, pathMul_single_single]
    by_cases h : p2 = q.1
    · have hlen0 : q.2.2.length = 0 := by
        have hsnk : IsSink Arrow q.1 := h ▸ hp
        exact length_eq_zero_of_isSink_start q.2.2 hsnk
      have hq : q = ⟨p2, p2, Path.nil p2⟩ := by
        have hq0 := e_of_len0 q hlen0
        rw [← h] at hq0
        exact hq0
      subst hq
      dsimp only
      rw [dif_pos rfl]
      simp only [Path.castStart, comp_nil_right, Finsupp.add_apply,
        Finsupp.single_eq_same, mul_add, Finsupp.single_add]
    · have hne : (⟨p2, p2, Path.nil p2⟩ : AnyPath Arrow) ≠ q := by
        intro hq
        apply h
        rw [← hq]
      simp only [dif_neg h, zero_add, Finsupp.add_apply, Finsupp.single_eq_of_ne hne]

lemma minimal_left_ideal_of_isSource {p : AnyPath Arrow} (hp : IsSource Arrow p.1) :
    IsMinimalLeftIdeal ({ y : PathAlg K Arrow | ∃ a : K, y = Finsupp.single p a }) := by
  refine ⟨⟨⟨0, by simp⟩, ?_, ?_, ?_⟩, ⟨Finsupp.single p 1, ⟨1, rfl⟩, by simp⟩, ?_⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (Finsupp.single_add p a b).symm⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨-a, (Finsupp.single_neg p a).symm⟩
  · rintro r _ ⟨a, rfl⟩
    exact ⟨r ⟨p.1, p.1, Path.nil p.1⟩ * a, pathMul_single_of_isSource hp r a⟩
  · intro J hJ hJsub
    by_cases h0 : ∀ y ∈ J, y = 0
    · exact Or.inl h0
    · right
      push Not at h0
      rcases h0 with ⟨y, hyJ, hy0⟩
      rcases hJsub hyJ with ⟨a, rfl⟩
      have ha0 : a ≠ 0 := by
        intro ha; subst ha; exact hy0 (Finsupp.single_zero p)
      apply Set.Subset.antisymm hJsub
      rintro _ ⟨b, rfl⟩
      have hmul := hJ.2.2.2 (Finsupp.single ⟨p.1, p.1, Path.nil p.1⟩ (b * a⁻¹)) _ hyJ
      rw [pathMul_single_of_isSource hp, Finsupp.single_eq_same, mul_assoc,
        inv_mul_cancel₀ ha0, mul_one] at hmul
      exact hmul

lemma minimal_right_ideal_of_isSink {p : AnyPath Arrow} (hp : IsSink Arrow p.2.1) :
    IsMinimalRightIdeal ({ y : PathAlg K Arrow | ∃ a : K, y = Finsupp.single p a }) := by
  refine ⟨⟨⟨0, by simp⟩, ?_, ?_, ?_⟩, ⟨Finsupp.single p 1, ⟨1, rfl⟩, by simp⟩, ?_⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (Finsupp.single_add p a b).symm⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨-a, (Finsupp.single_neg p a).symm⟩
  · rintro _ r ⟨a, rfl⟩
    exact ⟨a * r ⟨p.2.1, p.2.1, Path.nil p.2.1⟩, pathMul_single_of_isSink hp r a⟩
  · intro J hJ hJsub
    by_cases h0 : ∀ y ∈ J, y = 0
    · exact Or.inl h0
    · right
      push Not at h0
      rcases h0 with ⟨y, hyJ, hy0⟩
      rcases hJsub hyJ with ⟨a, rfl⟩
      have ha0 : a ≠ 0 := by
        intro ha; subst ha; exact hy0 (Finsupp.single_zero p)
      apply Set.Subset.antisymm hJsub
      rintro _ ⟨b, rfl⟩
      have hmul := hJ.2.2.2 _ (Finsupp.single ⟨p.2.1, p.2.1, Path.nil p.2.1⟩ (a⁻¹ * b)) hyJ
      rw [pathMul_single_of_isSink hp, Finsupp.single_eq_same, ← mul_assoc,
        mul_inv_cancel₀ ha0, one_mul] at hmul
      exact hmul

lemma ann_left_of_inLeftSocle (hac : Acyclic Arrow) {x : PathAlg K Arrow}
    (hx : InLeftSocle x) : ∀ r : PathAlg K Arrow, InArrowIdeal r → pathMul r x = 0 := by
  induction hx with
  | zero => intro r _; exact pathMul_zero_right r
  | add _ _ ih1 ih2 =>
    intro r hr
    rw [pathMul_add, ih1 r hr, ih2 r hr, add_zero]
  | @of_minimal I hI x hxI =>
    let J : Set (PathAlg K Arrow) := { y | ∃ r : PathAlg K Arrow, InArrowIdeal r ∧ y = pathMul r x }
    have hJ : IsLeftIdeal J := by
      refine ⟨⟨0, InArrowIdeal.zero, (pathMul_zero_left x).symm⟩, ?_, ?_, ?_⟩
      · rintro _ _ ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, rfl⟩
        exact ⟨r₁ + r₂, InArrowIdeal.add hr₁ hr₂, (add_pathMul r₁ r₂ x).symm⟩
      · rintro _ ⟨r, hr, rfl⟩
        exact ⟨-r, InArrowIdeal.neg hr, (neg_pathMul r x).symm⟩
      · rintro s _ ⟨r, hr, rfl⟩
        exact ⟨pathMul s r, InArrowIdeal.mul_left s hr, (pathMul_assoc s r x).symm⟩
    have hJsub : J ⊆ I := by
      rintro _ ⟨r, _, rfl⟩
      exact hI.1.2.2.2 r x hxI
    rcases hI.2.2 J hJ hJsub with hzero | hEq
    · intro r hr
      exact hzero (pathMul r x) ⟨r, hr, rfl⟩
    · have hxJ : x ∈ J := hEq.symm ▸ hxI
      rcases hxJ with ⟨r₀, hr₀, hr₀x⟩
      have hx0 : x = 0 :=
        eq_zero_of_pathMul_eq_self_left hac (pos_of_ideal hr₀) hr₀x.symm
      intro r _
      rw [hx0, pathMul_zero_right]

lemma ann_right_of_inRightSocle (hac : Acyclic Arrow) {x : PathAlg K Arrow}
    (hx : InRightSocle x) : ∀ r : PathAlg K Arrow, InArrowIdeal r → pathMul x r = 0 := by
  induction hx with
  | zero => intro r _; exact pathMul_zero_left r
  | add _ _ ih1 ih2 =>
    intro r hr
    rw [add_pathMul, ih1 r hr, ih2 r hr, add_zero]
  | @of_minimal I hI x hxI =>
    let J : Set (PathAlg K Arrow) := { y | ∃ r : PathAlg K Arrow, InArrowIdeal r ∧ y = pathMul x r }
    have hJ : IsRightIdeal J := by
      refine ⟨⟨0, InArrowIdeal.zero, (pathMul_zero_right x).symm⟩, ?_, ?_, ?_⟩
      · rintro _ _ ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, rfl⟩
        exact ⟨r₁ + r₂, InArrowIdeal.add hr₁ hr₂, (pathMul_add x r₁ r₂).symm⟩
      · rintro _ ⟨r, hr, rfl⟩
        exact ⟨-r, InArrowIdeal.neg hr, (pathMul_neg_right x r).symm⟩
      · rintro _ s ⟨r, hr, rfl⟩
        exact ⟨pathMul r s, InArrowIdeal.mul_right s hr, pathMul_assoc x r s⟩
    have hJsub : J ⊆ I := by
      rintro _ ⟨r, _, rfl⟩
      exact hI.1.2.2.2 x r hxI
    rcases hI.2.2 J hJ hJsub with hzero | hEq
    · intro r hr
      exact hzero (pathMul x r) ⟨r, hr, rfl⟩
    · have hxJ : x ∈ J := hEq.symm ▸ hxI
      rcases hxJ with ⟨r₀, hr₀, hr₀x⟩
      have hx0 : x = 0 :=
        eq_zero_of_pathMul_eq_self_right hac (pos_of_ideal hr₀) hr₀x.symm
      intro r _
      rw [hx0, pathMul_zero_left]

lemma start_isSource_of_ann_left {x : PathAlg K Arrow}
    (hann : ∀ r : PathAlg K Arrow, InArrowIdeal r → pathMul r x = 0) :
    ∀ p ∈ x.support, IsSource Arrow p.1 := by
  intro p hp w
  refine ⟨fun a => ?_⟩
  have hmul0 := hann _ (InArrowIdeal.of_arrow a)
  have hval := congrArg (fun f : PathAlg K Arrow => f ⟨w, p.2.1, Path.cons a p.2.2⟩) hmul0
  rw [pathMul_arrow_left_apply a p.2.2 x, Finsupp.zero_apply] at hval
  exact Finsupp.mem_support_iff.mp hp hval

lemma end_isSink_of_ann_right {x : PathAlg K Arrow}
    (hann : ∀ r : PathAlg K Arrow, InArrowIdeal r → pathMul x r = 0) :
    ∀ p ∈ x.support, IsSink Arrow p.2.1 := by
  intro p hp w
  refine ⟨fun a => ?_⟩
  have hmul0 := hann _ (InArrowIdeal.of_arrow a)
  have hval := congrArg
    (fun f : PathAlg K Arrow => f ⟨p.1, w, p.2.2.comp (Path.cons a (Path.nil w))⟩) hmul0
  rw [pathMul_arrow_right_apply p.2.2 a x, Finsupp.zero_apply] at hval
  exact Finsupp.mem_support_iff.mp hp hval

lemma inLeftSocle_of_start_isSource {x : PathAlg K Arrow}
    (hsrc : ∀ p ∈ x.support, IsSource Arrow p.1) : InLeftSocle x := by
  classical
  have hsum : x = ∑ p ∈ x.support, Finsupp.single p (x p) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    rfl
  rw [hsum]
  refine Finset.sum_induction _ (fun y => InLeftSocle y)
    (fun _ _ ha hb => InLeftSocle.add ha hb) InLeftSocle.zero fun p hp => ?_
  exact InLeftSocle.of_minimal (minimal_left_ideal_of_isSource (hsrc p hp)) ⟨x p, rfl⟩

lemma inRightSocle_of_end_isSink {x : PathAlg K Arrow}
    (hsnk : ∀ p ∈ x.support, IsSink Arrow p.2.1) : InRightSocle x := by
  classical
  have hsum : x = ∑ p ∈ x.support, Finsupp.single p (x p) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    rfl
  rw [hsum]
  refine Finset.sum_induction _ (fun y => InRightSocle y)
    (fun _ _ ha hb => InRightSocle.add ha hb) InRightSocle.zero fun p hp => ?_
  exact InRightSocle.of_minimal (minimal_right_ideal_of_isSink (hsnk p hp)) ⟨x p, rfl⟩

end OMA.P_mo_283649_c2

open OMA.P_mo_283649_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_283649_c2.main := by
  constructor
  · intro K _ V Arrow hac x
    constructor
    · intro hx
      apply ideal_of_pos
      intro s hs
      by_contra hlen
      have h0 : s.2.2.length = 0 := by omega
      have hs2 := e_of_len0 s h0
      set v := s.1
      have hxe : x ⟨v, v, Path.nil v⟩ ≠ 0 := by
        rw [← hs2]; exact Finsupp.mem_support_iff.mp hs
      obtain ⟨y, hy⟩ := hx 0 (Finsupp.single ⟨v, v, Path.nil v⟩ (-(x ⟨v, v, Path.nil v⟩)⁻¹))
      have := congrArg (fun f => f ⟨v, v, Path.nil v⟩) hy
      simp only [Finsupp.add_apply, Finsupp.zero_apply, pathMul_apply_nil, zero_smul,
        Finsupp.single_eq_same] at this
      field_simp at this
      have h1 : (-1 : K) = 0 := by linear_combination this
      exact one_ne_zero (neg_eq_zero.mp h1)
    · intro hx n r
      have hz : ∀ s ∈ (n • x + pathMul r x).support, 0 < s.2.2.length := by
        classical
        intro s hs
        rcases Finset.mem_union.mp (Finsupp.support_add hs) with h | h
        · exact pos_of_ideal hx s (Finsupp.support_smul h)
        · obtain ⟨_, _, q, hq, _, rfl⟩ := mem_support_pathMul h
          have := pos_of_ideal hx q hq
          simp only [length_comp, length_castStart]; omega
      obtain ⟨m, hm⟩ := nilp _ hac hz
      exact ⟨ySeq _ m, hm⟩
  · intro K _ V Arrow hac
    constructor
    · intro x
      have h1 : InLeftSocle x → ∀ r : PathAlg K Arrow, InArrowIdeal r → pathMul r x = 0 :=
        ann_left_of_inLeftSocle hac
      have h2 : (∀ r : PathAlg K Arrow, InArrowIdeal r → pathMul r x = 0) →
          ∀ p ∈ x.support, IsSource Arrow p.1 :=
        start_isSource_of_ann_left
      have h3 : (∀ p ∈ x.support, IsSource Arrow p.1) → InLeftSocle x :=
        inLeftSocle_of_start_isSource
      exact ⟨⟨fun h => h2 (h1 h), h3⟩, ⟨h1, fun h => h3 (h2 h)⟩⟩
    · intro x
      have h1 : InRightSocle x → ∀ r : PathAlg K Arrow, InArrowIdeal r → pathMul x r = 0 :=
        ann_right_of_inRightSocle hac
      have h2 : (∀ r : PathAlg K Arrow, InArrowIdeal r → pathMul x r = 0) →
          ∀ p ∈ x.support, IsSink Arrow p.2.1 :=
        end_isSink_of_ann_right
      have h3 : (∀ p ∈ x.support, IsSink Arrow p.2.1) → InRightSocle x :=
        inRightSocle_of_end_isSink
      exact ⟨⟨fun h => h2 (h1 h), h3⟩, ⟨h1, fun h => h3 (h2 h)⟩⟩

import OMAStatements.S_mo_234616
import Mathlib.Tactic

namespace OMA.S_mo_234616

universe u1 v1 w1

theorem W30_c_one {G : Type u1} [Group G] {X : Type v1} {U : Type w1} [CommGroup U]
    {A : GroupAction G X} (c : LineBundleCocycle A U) (x : X) : c.val 1 x = 1 := by
  have h := c.val_mul 1 1 x
  rw [mul_one, A.act_one] at h
  calc c.val 1 x = c.val 1 x * c.val 1 x * (c.val 1 x)⁻¹ := by rw [mul_inv_cancel_right]
    _ = c.val 1 x * (c.val 1 x)⁻¹ := by rw [← h]
    _ = 1 := mul_inv_cancel _

theorem W30_inv {G : Type u1} [Group G] {X : Type v1} {Y : Type w1} {A : GroupAction G X}
    (q : OrbitQuotient A Y) (g : G) (x : X) : q.proj (A.act g x) = q.proj x := by
  rw [q.proj_eq_iff]
  exact ⟨g⁻¹, by rw [← A.act_mul, inv_mul_cancel, A.act_one]⟩

theorem W30_p1a {G : Type u1} [Group G] {X : Type v1} {Y : Type w1} {U : Type w1} [CommGroup U]
    {A : GroupAction G X} (q : OrbitQuotient A Y) (c : LineBundleCocycle A U)
    (h : DescendsAlong q c) : StabilizersActTrivially c := by
  obtain ⟨u, _, hu⟩ := h
  intro x g hg
  rw [← hu g x, hg, mul_inv_cancel]

theorem W30_key {G : Type u1} [Group G] {X : Type v1} {U : Type w1} [CommGroup U]
    {A : GroupAction G X} (c : LineBundleCocycle A U) (h : StabilizersActTrivially c)
    (ρ : X) (k g m : G) (hk : A.act k ρ = A.act g (A.act m ρ)) :
    c.val k ρ = c.val g (A.act m ρ) * c.val m ρ := by
  have hs : A.act (k⁻¹ * (g * m)) ρ = ρ := by
    rw [A.act_mul k⁻¹ (g * m), A.act_mul g m, ← hk, ← A.act_mul, inv_mul_cancel, A.act_one]
  have e : g * m = k * (k⁻¹ * (g * m)) := (mul_inv_cancel_left k (g * m)).symm
  rw [← c.val_mul, e, c.val_mul, hs, h ρ _ hs, mul_one]

theorem W30_p1b {G : Type u1} [Group G] {X : Type v1} {Y : Type w1} {U : Type w1} [CommGroup U]
    {A : GroupAction G X} (q : OrbitQuotient A Y) (c : LineBundleCocycle A U)
    (h : StabilizersActTrivially c) : DescendsAlong q c := by
  choose rep hrep using q.proj_surj
  have hg : ∀ x : X, ∃ g : G, A.act g (rep (q.proj x)) = x :=
    fun x => (q.proj_eq_iff _ _).1 (hrep _)
  choose gx hgx using hg
  refine ⟨fun x => c.val (gx x) (rep (q.proj x)), W30_inv q, fun g x => ?_⟩
  show c.val (gx (A.act g x)) (rep (q.proj (A.act g x))) *
      (c.val (gx x) (rep (q.proj x)))⁻¹ = c.val g x
  have hry : rep (q.proj (A.act g x)) = rep (q.proj x) := by rw [W30_inv q g x]
  have h2 : A.act (gx (A.act g x)) (rep (q.proj x)) =
      A.act g (A.act (gx x) (rep (q.proj x))) := by
    rw [hgx x, ← hry]
    exact hgx (A.act g x)
  rw [hry, W30_key c h _ _ g (gx x) h2, hgx x, mul_inv_cancel_right]

theorem W30_p1 {G : Type u1} [Group G] {X : Type v1} {Y : Type w1} {U : Type w1} [CommGroup U]
    {A : GroupAction G X} (q : OrbitQuotient A Y) (c : LineBundleCocycle A U) :
    DescendsAlong q c ↔ StabilizersActTrivially c :=
  ⟨W30_p1a q c, W30_p1b q c⟩

theorem W30_pow_c {G : Type u1} [Group G] {X : Type v1} {U : Type w1} [CommGroup U]
    {A : GroupAction G X} (c : LineBundleCocycle A U) (g : G) (x : X) (hg : A.act g x = x) :
    ∀ n : Nat, c.val (grpPow g n) x = grpPow (c.val g x) n
  | 0 => by
    show c.val 1 x = 1
    exact W30_c_one c x
  | n + 1 => by
    show c.val (grpPow g n * g) x = grpPow (c.val g x) n * c.val g x
    rw [c.val_mul, hg, W30_pow_c c g x hg n]

theorem W30_p2 {G : Type u1} [Group G] {X : Type v1} {Y : Type w1} {U : Type w1} [CommGroup U]
    (A : GroupAction G X) (q : OrbitQuotient A Y) (c : LineBundleCocycle A U) (e : Nat)
    (he : ∀ g : G, grpPow g e = 1) :
    StabilizersActTrivially (cocyclePow c e) ∧ DescendsAlong q (cocyclePow c e) := by
  have hs : StabilizersActTrivially (cocyclePow c e) := by
    intro x g hg
    show grpPow (c.val g x) e = 1
    rw [← W30_pow_c c g x hg e, he g, W30_c_one]
  exact ⟨hs, (W30_p1 q (cocyclePow c e)).2 hs⟩

theorem W30_chi_one {G : Type u1} [Group G] {R : Type v1} [CommRing R]
    (α : RingGroupAction G R) (χ : RingCocycle α) : χ.val 1 = 1 := by
  have h := χ.val_mul 1 1
  rw [mul_one, α.act_one] at h
  have hi := χ.val_inv 1
  calc χ.val 1 = χ.val 1 * (χ.val 1 * χ.inv 1) := by rw [hi, mul_one]
    _ = (χ.val 1 * χ.val 1) * χ.inv 1 := by ring
    _ = χ.val 1 * χ.inv 1 := by rw [← h]
    _ = 1 := hi

theorem W30_act_zero {G : Type u1} [Group G] {R : Type v1} [CommRing R]
    (α : RingGroupAction G R) (g : G) : α.act g 0 = 0 := by
  have h := α.act_add g 0 0
  rw [add_zero] at h
  linear_combination -h

theorem W30_fold {G : Type u1} [Group G] {R : Type v1} [CommRing R]
    (α : RingGroupAction G R) (I : RingIdeal R) (g : G) (hg : InInertiaGroup α I g) :
    ∀ terms : List (R × R),
      I.mem (terms.foldr (fun p acc => p.1 * α.act g p.2 + acc) 0 -
        terms.foldr (fun p acc => p.1 * p.2 + acc) 0)
  | [] => by
    simp only [List.foldr_nil, sub_self]
    exact I.zero_mem
  | p :: t => by
    simp only [List.foldr_cons]
    have e : p.1 * α.act g p.2 + t.foldr (fun p acc => p.1 * α.act g p.2 + acc) 0 -
        (p.1 * p.2 + t.foldr (fun p acc => p.1 * p.2 + acc) 0) =
        p.1 * (α.act g p.2 - p.2) + (t.foldr (fun p acc => p.1 * α.act g p.2 + acc) 0 -
          t.foldr (fun p acc => p.1 * p.2 + acc) 0) := by ring
    rw [e]
    exact I.add_mem (I.mul_mem_left _ (hg _)) (W30_fold α I g hg t)

theorem W30_fold2 {R : Type v1} [CommRing R] (c : R) (f : R → R) :
    ∀ terms : List (R × R), (∀ p ∈ terms, f p.2 * c = p.2) →
      c * terms.foldr (fun p acc => p.1 * f p.2 + acc) 0 =
        terms.foldr (fun p acc => p.1 * p.2 + acc) 0
  | [], _ => by simp
  | p :: t, h => by
    simp only [List.foldr_cons]
    rw [mul_add, W30_fold2 c f t (fun q hq => h q (by simp [hq]))]
    have hp : f p.2 * c = p.2 := h p (by simp)
    congr 1
    calc c * (p.1 * f p.2) = p.1 * (f p.2 * c) := by ring
      _ = p.1 * p.2 := by rw [hp]

theorem W30_p3c {G : Type u1} [Group G] {R : Type v1} [CommRing R]
    (α : RingGroupAction G R) (χ : RingCocycle α) (I : RingIdeal R)
    (hgen : GeneratedByInvariants χ) (g : G) (hg : InInertiaGroup α I g) :
    I.mem (χ.val g - 1) := by
  obtain ⟨terms, hinv, hsum⟩ := hgen
  have hS := W30_fold2 (χ.val g) (α.act g) terms (fun p hp => hinv p hp g)
  have hT := W30_fold α I g hg terms
  rw [hsum] at hS hT
  generalize terms.foldr (fun p acc => p.1 * α.act g p.2 + acc) 0 = S at hS hT
  have e : χ.val g - 1 = (-χ.val g) * (S - 1) := by linear_combination hS
  rw [e]
  exact I.mul_mem_left _ hT

theorem W30_p3 {G : Type u1} [Group G] {R : Type v1} [CommRing R]
    (α : RingGroupAction G R) (χ : RingCocycle α) :
    (∃ actM : GroupAction G R, ∀ g b, actM.act g b = α.act g b * χ.val g) ∧
      (IsInvariantSection χ 0 ∧
        (∀ b₁ b₂, IsInvariantSection χ b₁ → IsInvariantSection χ b₂ →
          IsInvariantSection χ (b₁ + b₂)) ∧
        (∀ r b, (∀ g, α.act g r = r) → IsInvariantSection χ b →
          IsInvariantSection χ (r * b))) ∧
      (∀ I : RingIdeal R, GeneratedByInvariants χ →
        ∀ g : G, InInertiaGroup α I g → I.mem (χ.val g - 1)) := by
  refine ⟨⟨⟨fun g b => α.act g b * χ.val g, ?_, ?_⟩, fun g b => rfl⟩, ⟨?_, ?_, ?_⟩,
    fun I hgen g hg => W30_p3c α χ I hgen g hg⟩
  · intro b
    show α.act 1 b * χ.val 1 = b
    rw [α.act_one, W30_chi_one, mul_one]
  · intro g h b
    show α.act (g * h) b * χ.val (g * h) = α.act g (α.act h b * χ.val h) * χ.val g
    rw [α.act_mul, χ.val_mul, α.act_ring_mul]
    ring
  · intro g
    rw [W30_act_zero, zero_mul]
  · intro b₁ b₂ h1 h2 g
    rw [α.act_add, add_mul, h1 g, h2 g]
  · intro r b hr hb g
    rw [α.act_ring_mul, hr g, mul_assoc, hb g]

theorem W30_4a : InInertiaGroup conjAction ramifiedIdeal C2.flip := by
  intro r
  refine ⟨0, ?_⟩
  show r.re - r.re = 3 * 0
  omega

theorem W30_4b : ¬ GeneratedByInvariants signCocycle := by
  intro hgen
  obtain ⟨k, hk⟩ := W30_p3c conjAction signCocycle ramifiedIdeal hgen C2.flip W30_4a
  change (-1 : Int) - 1 = 3 * k at hk
  omega

theorem W30_4c : GeneratedByInvariants (ringCocycleSq signCocycle) := by
  refine ⟨[(1, 1)], ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    intro g
    show conjAction.act g 1 * (signCocycle.val g * signCocycle.val g) = 1
    rw [conjAction.act_ring_one]
    cases g
    · show (1 : ZSqrt3) * (1 * 1) = 1
      simp
    · show (1 : ZSqrt3) * (-1 * -1) = 1
      simp
  · show (1 : ZSqrt3) * 1 + 0 = 1
    simp

end OMA.S_mo_234616

theorem OMA.solution : type_of% @OMA.S_mo_234616.main := by
  refine ⟨fun A q c => OMA.S_mo_234616.W30_p1 q c,
    fun A q c e he => OMA.S_mo_234616.W30_p2 A q c e he,
    fun α χ => OMA.S_mo_234616.W30_p3 α χ,
    OMA.S_mo_234616.W30_4a, OMA.S_mo_234616.W30_4b, OMA.S_mo_234616.W30_4c⟩

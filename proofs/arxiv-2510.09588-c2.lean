import OMAStatements.S_arxiv_2510_09588_c2

open OMA.S_arxiv_2510_09588_c2

private theorem generated_closed {G : Type} [Group G] (S : G → Prop) :
    closed (generated S) :=
  ⟨fun _ hc _ => hc.1,
   fun _ _ hx hy H hc hs => hc.2.1 _ _ (hx H hc hs) (hy H hc hs),
   fun _ hx H hc hs => hc.2.2 _ (hx H hc hs)⟩

private theorem cubic_conj {G : Type} [Group G] {a : G} (ha : a ^ 3 = 1) (g : G) :
    (g * a * g⁻¹) ^ 3 = 1 := by
  have hp (i : ℕ) : (g * a * g⁻¹) ^ i = g * a ^ i * g⁻¹ := by
    induction i with
    | zero => rw [pow_zero, pow_zero, mul_one, mul_inv_cancel]
    | succ i ih =>
      rw [pow_succ, ih, pow_succ, mul_assoc (g * a ^ i), mul_assoc g a,
        inv_mul_cancel_left, ← mul_assoc (g * a ^ i), mul_assoc g]
  rw [hp, ha, mul_one, mul_inv_cancel]

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_09588_c2.main := by
  intro G T _ _ h a d hs ha hd hgen n
  let H := fun g => tower (h a) n (h g)
  have ht : closed (tower (h a) n) := by
    cases n with
    | zero => exact ⟨trivial, fun _ _ _ _ => trivial, fun _ _ => trivial⟩
    | succ i => exact generated_closed _
  have hc : closed H := by
    unfold H
    refine ⟨by change tower (h a) n (h 1); rw [map_one]; exact ht.1, ?_, ?_⟩
    · intro x y hx hy
      rw [map_mul]
      exact ht.2.1 _ _ hx hy
    · intro x hx
      rw [map_inv]
      exact ht.2.2 _ hx
  have inc (g) (hg : ellipticPart H g) : H g := hg H hc (fun _ hu => hu.1)
  have he : closed (ellipticPart H) := generated_closed _
  let I := fun t => ∃ r, ellipticPart H r ∧ h r = t
  have ci : closed I := by
    refine ⟨⟨1, he.1, map_one h⟩, ?_, ?_⟩
    · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x * y, he.2.1 _ _ hx hy, map_mul h _ _⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x⁻¹, he.2.2 _ hx, map_inv h _⟩
  have images (g) (hg : H g) (hg3 : g ^ 3 = 1) : I (h g) :=
    ⟨g, fun _ _ hs' => hs' _ ⟨hg, hg3⟩, rfl⟩
  have lift (t) (hu : tower (h a) n t) : I t := by
    unfold I H at *
    cases n with
    | zero =>
      apply hgen t _ ci
      rintro _ (rfl | rfl)
      · exact images a trivial ha
      · exact images d trivial hd
    | succ i =>
      apply hu _ ci
      rintro _ ⟨u, hprev, rfl⟩
      obtain ⟨g, rfl⟩ := hs u
      have eq : h (g * a * g⁻¹) = h g * h a * (h g)⁻¹ := by rw [map_mul, map_inv, map_mul]
      rw [← eq]
      apply images _ _ (cubic_conj ha g)
      rw [eq]
      exact fun _ _ hsub => hsub _ ⟨h g, hprev, rfl⟩
  have ker (k) (hk : h k = 1) : H k := by
    unfold H
    rw [hk]
    exact ht.1
  have split (g) : H g ↔ ∃ r k, ellipticPart H r ∧ h k = 1 ∧ g = r * k := by
    constructor
    · intro hg
      obtain ⟨r, hr, er⟩ := lift _ hg
      exact ⟨r, r⁻¹ * g, hr, by rw [map_mul, map_inv, er, inv_mul_cancel],
        (mul_inv_cancel_left r g).symm⟩
    · rintro ⟨r, k, hr, hk, rfl⟩
      exact hc.2.1 _ _ (inc _ hr) (ker k hk)
  refine ⟨split, ?_⟩
  change H = ellipticPart H ↔ ∀ k, h k = 1 → ellipticPart H k
  constructor
  · intro eq k hk
    exact eq ▸ ker k hk
  · intro hk
    funext g
    apply propext
    refine ⟨fun hg => ?_, inc g⟩
    obtain ⟨r, k, hr, heq, rfl⟩ := (split g).mp hg
    exact he.2.1 _ _ hr (hk k heq)

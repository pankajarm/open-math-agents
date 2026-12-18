import OMAStatements.S_mo_117369
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_117369.main := by
  intro X G J H F S _ _ _ _ _ _ _ a i z deg value fiber ha hgen hi hsurj hz1 hz hcompat hcard
    hmem habel hpair hhyp
  have hfaith : ∀ h : H, (∀ t : J, h • t = -t) → h = z := by
    intro h hh
    apply eq_of_smul_eq_smul (α := J)
    intro t
    rw [hh, hz]
  have hext : ∀ h : H, (∀ p q, h • (a p - a q) = -(a p - a q)) → ∀ t : J, h • t = -t := by
    intro h hh t
    have ht : t ∈ AddSubgroup.closure {t | ∃ p q, t = a p - a q} := by rw [hgen]; trivial
    induction ht using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨p, q, rfl⟩ := hx; exact hh p q
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add, hx, hy, neg_add]
    | neg x _ hx => rw [smul_neg, hx]
  have part1 : (∃ g, i g = z) ↔ ∃ f, deg f = 2 := by
    constructor
    · rintro ⟨g, hg⟩
      have hsum : ∀ p q, a p + a (g • p) = a q + a (g • q) := by
        intro p q
        have h1 := hcompat g p q
        rw [hg, hz] at h1
        have h2 : a p + a (g • p) - (a q + a (g • q)) =
            (a (g • p) - a (g • q)) - (-(a p - a q)) := by abel
        rw [← sub_eq_zero, h2, ← h1, sub_self]
      obtain ⟨p⟩ := (inferInstance : Nonempty X)
      classical
      obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset ({p, g • p, g⁻¹ • p} : Finset X)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      obtain ⟨hrp, hrgp, hrgip⟩ := hr
      have h2 : p ≠ g • r := by intro h; apply hrgip; rw [h, inv_smul_smul]
      have h4 : g • p ≠ g • r := by intro h; apply hrp; exact (MulAction.injective g h).symm
      obtain ⟨f, u, v, hfu, hfv⟩ :=
        hpair p (g • p) r (g • r) (Ne.symm hrp) h2 (Ne.symm hrgp) h4 (hsum p r)
      refine ⟨f, ?_⟩
      rw [← hcard f u, hfu]
      simp
    · rintro ⟨f, hf⟩
      obtain ⟨g, hg⟩ := hhyp f hf
      refine ⟨g, hfaith _ (hext _ ?_)⟩
      have hfib : ∀ p, ((fiber f (value f p)).map a).sum = a p + a (g • p) := by
        intro p
        have hp : p ∈ fiber f (value f p) := (hmem f p _).mpr rfl
        obtain ⟨M', hM'⟩ := Multiset.exists_cons_of_mem hp
        have hc : Multiset.card M' = 1 := by
          have := hcard f (value f p)
          rw [hM', Multiset.card_cons, hf] at this
          omega
        obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hc
        have hxmem : x ∈ fiber f (value f p) := by rw [hM', hx]; simp
        have hgp : g • p ∈ fiber f (value f p) :=
          (hmem f _ _).mpr ((hg p (g • p)).mpr (Or.inr rfl))
        have hvx := (hmem f x _).mp hxmem
        rw [hM', hx] at hgp ⊢
        rcases (hg p x).mp hvx with h1 | h1
        · rw [h1] at hgp ⊢
          simp only [Multiset.mem_cons, Multiset.mem_singleton, or_self] at hgp
          simp [hgp]
        · rw [h1]; simp
      intro p q
      rw [hcompat]
      have := habel f (value f p) (value f q)
      rw [hfib, hfib] at this
      have h2 : a (g • p) - a (g • q) - (-(a p - a q)) =
          (a p + a (g • p)) - (a q + a (g • q)) := by abel
      rw [← sub_eq_zero, h2, this, sub_self]
  have hcomm : ∀ h : H, z * h = h * z := by
    intro h
    apply eq_of_smul_eq_smul (α := J)
    intro t
    rw [mul_smul, mul_smul, hz, hz, smul_neg]
  have hzz : z * z = 1 := by
    apply eq_of_smul_eq_smul (α := J)
    intro t
    rw [mul_smul, hz, hz, neg_neg, one_smul]
  have part2 : (∃ f, deg f = 2) → ∃ e : G ≃* H, ∀ g, e g = i g := by
    intro hf
    obtain ⟨g0, hg0⟩ := part1.mpr hf
    have hbij : Function.Bijective i := by
      refine ⟨hi, fun h => ?_⟩
      obtain ⟨g, hg | hg⟩ := hsurj h
      · exact ⟨g, hg.symm⟩
      · exact ⟨g * g0, by rw [map_mul, hg0, hg]⟩
    exact ⟨MulEquiv.ofBijective i hbij, fun g => rfl⟩
  have part3 : (¬ ∃ f, deg f = 2) →
      ∃ e : G × ℤˣ ≃* H, (∀ g, e (g, 1) = i g) ∧ e (1, -1) = z := by
    intro hnf
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    let s : ℤˣ → H := fun ε => if ε = 1 then 1 else z
    have hs1 : s 1 = 1 := if_pos rfl
    have hsm : s (-1) = z := if_neg hne
    have hsmul : ∀ ε ε' : ℤˣ, s (ε * ε') = s ε * s ε' := by
      intro ε ε'
      rcases Int.units_eq_one_or ε with rfl | rfl <;>
        rcases Int.units_eq_one_or ε' with rfl | rfl
      · rw [mul_one, hs1, mul_one]
      · rw [one_mul, hs1, one_mul]
      · rw [mul_one, hs1, mul_one]
      · rw [show ((-1 : ℤˣ) * -1) = 1 by decide, hs1, hsm, hzz]
    have hsc : ∀ (ε : ℤˣ) (h : H), s ε * h = h * s ε := by
      intro ε h
      rcases Int.units_eq_one_or ε with rfl | rfl
      · rw [hs1, one_mul, mul_one]
      · rw [hsm, hcomm]
    let φ : G × ℤˣ →* H :=
      { toFun := fun x => i x.1 * s x.2
        map_one' := by
          change i 1 * s 1 = 1
          rw [map_one, hs1, one_mul]
        map_mul' := by
          rintro ⟨g, ε⟩ ⟨g', ε'⟩
          change i (g * g') * s (ε * ε') = i g * s ε * (i g' * s ε')
          rw [map_mul, hsmul]
          simp only [mul_assoc]
          congr 1
          rw [← mul_assoc, ← mul_assoc, hsc] }
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_one]
      rintro ⟨g, ε⟩ h1
      change i g * s ε = 1 at h1
      rcases Int.units_eq_one_or ε with rfl | rfl
      · rw [hs1, mul_one] at h1
        have : g = 1 := hi (by rw [h1, map_one])
        rw [this]
        rfl
      · rw [hsm] at h1
        exfalso
        apply hnf
        apply part1.mp
        refine ⟨g, ?_⟩
        calc i g = i g * z * z := by rw [mul_assoc, hzz, mul_one]
          _ = z := by rw [h1, one_mul]
    have hsurj' : Function.Surjective φ := by
      intro h
      obtain ⟨g, hg | hg⟩ := hsurj h
      · exact ⟨(g, 1), by change i g * s 1 = h; rw [hs1, mul_one, hg]⟩
      · exact ⟨(g, -1), by change i g * s (-1) = h; rw [hsm, hg]⟩
    refine ⟨MulEquiv.ofBijective φ ⟨hinj, hsurj'⟩, fun g => ?_, ?_⟩
    · change i g * s 1 = i g
      rw [hs1, mul_one]
    · change i 1 * s (-1) = z
      rw [hsm, map_one, one_mul]
  have part4 : ∀ (B : Type) [Group B] [MulAction B J],
      (∀ t : J, ∃ b : B, ∀ x : J, b • x = t + x) → Infinite B := by
    intro B _ _ hB
    have : Infinite J := Infinite.of_injective a ha
    refine Infinite.of_surjective (fun b : B => b • (0 : J)) ?_
    intro t
    obtain ⟨b, hb⟩ := hB t
    exact ⟨b, by simp [hb]⟩
  exact ⟨part1, part2, part3, part4⟩

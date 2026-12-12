import OMAStatements.S_mo_319191
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_319191.Pf
open OMA.S_mo_319191

theorem sl_ext {g h : SL2Z} (ha : g.a = h.a) (hb : g.b = h.b) (hc : g.c = h.c) (hd : g.d = h.d) :
    g = h := by
  cases g; cases h; simp only at ha hb hc hd; subst ha hb hc hd; rfl

theorem sl_mul_assoc (a b c : SL2Z) : SL2Z.mul (SL2Z.mul a b) c = SL2Z.mul a (SL2Z.mul b c) :=
  sl_ext (by simp only [SL2Z.mul]; ring) (by simp only [SL2Z.mul]; ring)
    (by simp only [SL2Z.mul]; ring) (by simp only [SL2Z.mul]; ring)

theorem sl_one_mul (a : SL2Z) : SL2Z.mul SL2Z.one a = a :=
  sl_ext (by simp [SL2Z.mul, SL2Z.one]) (by simp [SL2Z.mul, SL2Z.one])
    (by simp [SL2Z.mul, SL2Z.one]) (by simp [SL2Z.mul, SL2Z.one])

theorem sl_mul_one (a : SL2Z) : SL2Z.mul a SL2Z.one = a :=
  sl_ext (by simp [SL2Z.mul, SL2Z.one]) (by simp [SL2Z.mul, SL2Z.one])
    (by simp [SL2Z.mul, SL2Z.one]) (by simp [SL2Z.mul, SL2Z.one])

theorem sl_inv_mul (a : SL2Z) : SL2Z.mul (SL2Z.inv a) a = SL2Z.one := sl_ext
    (by simp only [SL2Z.mul, SL2Z.inv, SL2Z.one]; linear_combination a.det_eq)
    (by simp only [SL2Z.mul, SL2Z.inv, SL2Z.one]; ring)
    (by simp only [SL2Z.mul, SL2Z.inv, SL2Z.one]; ring)
    (by simp only [SL2Z.mul, SL2Z.inv, SL2Z.one]; linear_combination a.det_eq)

instance slGroup : Group SL2Z where
  mul := SL2Z.mul
  one := SL2Z.one
  inv := SL2Z.inv
  mul_assoc := sl_mul_assoc
  one_mul := sl_one_mul
  mul_one := sl_mul_one
  inv_mul_cancel := sl_inv_mul

theorem mul_def (g h : SL2Z) : SL2Z.mul g h = g * h := rfl
theorem inv_def (g : SL2Z) : SL2Z.inv g = g⁻¹ := rfl
theorem one_def : SL2Z.one = 1 := rfl
theorem mul_c (g h : SL2Z) : (g * h).c = g.c * h.a + g.d * h.c := rfl
theorem mul_a (g h : SL2Z) : (g * h).a = g.a * h.a + g.b * h.c := rfl
theorem mul_b (g h : SL2Z) : (g * h).b = g.a * h.b + g.b * h.d := rfl
theorem mul_d (g h : SL2Z) : (g * h).d = g.c * h.b + g.d * h.d := rfl
theorem inv_c (g : SL2Z) : (g⁻¹).c = -g.c := rfl

theorem g0_mul {M : ℕ} {g h : SL2Z} (hg : InGamma0 M g) (hh : InGamma0 M h) :
    InGamma0 M (g * h) := by
  unfold InGamma0 at *; rw [mul_c]
  exact dvd_add (dvd_mul_of_dvd_left hg _) (dvd_mul_of_dvd_right hh _)

theorem g0_inv {M : ℕ} {g : SL2Z} (hg : InGamma0 M g) : InGamma0 M g⁻¹ := by
  unfold InGamma0 at *; rw [inv_c]; exact (dvd_neg).2 hg

theorem g0_inv_iff {M : ℕ} {g : SL2Z} : InGamma0 M g⁻¹ ↔ InGamma0 M g := by
  unfold InGamma0; rw [inv_c, dvd_neg]

theorem g0_of_dvd {N M : ℕ} (h : N ∣ M) {g : SL2Z} (hg : InGamma0 M g) : InGamma0 N g :=
  (Int.natCast_dvd_natCast.2 h).trans hg

theorem g0_one (M : ℕ) : InGamma0 M 1 := by
  show (M : ℤ) ∣ 0; exact dvd_zero _

theorem jF_ne (g : SL2Z) {z : ℂ} (hz : 0 < z.im) : jFactor g z ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp [jFactor] at him hre
  rcases him with hc | hc
  · rw [hc] at hre; simp at hre
    have := g.det_eq; rw [hc, hre] at this; simp at this
  · linarith

theorem im_mob (g : SL2Z) {z : ℂ} (hz : 0 < z.im) : 0 < (mobius g z).im := by
  have hne := jF_ne g hz
  have hpos : 0 < Complex.normSq (jFactor g z) := Complex.normSq_pos.2 hne
  have : (mobius g z).im = z.im / Complex.normSq (jFactor g z) := by
    rw [mobius, Complex.div_im]
    have hdet : ((g.a : ℝ) * g.d - g.b * g.c) = 1 := by exact_mod_cast g.det_eq
    field_simp
    simp [jFactor]
    linear_combination (z.im) * hdet
  rw [this]; exact div_pos hz hpos

theorem jF_mul (g h : SL2Z) {z : ℂ} (hz : 0 < z.im) :
    jFactor (g * h) z = jFactor g (mobius h z) * jFactor h z := by
  have hne := jF_ne h hz
  unfold mobius
  unfold jFactor at *
  rw [mul_c, mul_d, add_mul, mul_assoc, div_mul_cancel₀ _ hne]
  push_cast; ring

theorem mob_mul (g h : SL2Z) {z : ℂ} (hz : 0 < z.im) :
    mobius (g * h) z = mobius g (mobius h z) := by
  have hne := jF_ne h hz
  have hne2 := jF_ne g (im_mob h hz)
  have hj := jF_mul g h hz
  have hA : mobius h z * jFactor h z = (h.a : ℂ) * z + h.b := div_mul_cancel₀ _ hne
  show (((g * h).a : ℂ) * z + (g * h).b) / jFactor (g * h) z =
    ((g.a : ℂ) * mobius h z + g.b) / jFactor g (mobius h z)
  rw [hj, div_eq_div_iff (mul_ne_zero hne2 hne) hne2]
  unfold jFactor at hA ⊢
  rw [mul_a, mul_b]; push_cast
  linear_combination (-(g.a : ℂ) * (g.c * mobius h z + g.d)) * hA

theorem slash_mul (k : ℤ) (f : ℂ → ℂ) (g h : SL2Z) {z : ℂ} (hz : 0 < z.im) :
    slash k f (g * h) z = slash k (slash k f g) h z := by
  unfold slash
  rw [jF_mul g h hz, mob_mul g h hz, mul_zpow]; ring

theorem slash_inv_left {k : ℤ} {M : ℕ} {f : ℂ → ℂ} (hf : IsWeightKInvariant k M f) {m : SL2Z}
    (hm : InGamma0 M m) (g : SL2Z) {z : ℂ} (hz : 0 < z.im) :
    slash k f (m * g) z = slash k f g z := by
  rw [slash_mul k f m g hz]
  have := hf m hm _ (im_mob g hz)
  unfold slash at this ⊢
  rw [this]

end OMA.S_mo_319191.Pf

namespace OMA.S_mo_319191.Pf
open OMA.S_mo_319191

theorem tr_unique {M N : ℕ} {R : List SL2Z} (h : IsRightTransversal M N R) (δ : SL2Z)
    (hδ : InGamma0 N δ) : ∃! r, r ∈ R ∧ InGamma0 M (δ * r⁻¹) := h.2.2 δ hδ

theorem tsum_eq {M N : ℕ} {R1 R2 : List SL2Z} (h1 : IsRightTransversal M N R1)
    (h2 : IsRightTransversal M N R2) {β : Type} [AddCommMonoid β] (F : SL2Z → β)
    (hF : ∀ m g, InGamma0 M m → F (m * g) = F g) : (R1.map F).sum = (R2.map F).sum := by
  classical
  have e1 : ∀ r ∈ R1, ∃ s, s ∈ R2 ∧ InGamma0 M (r * s⁻¹) :=
    fun r hr => (tr_unique h2 r (h1.1 r hr)).exists
  have e2 : ∀ s ∈ R2, ∃ r, r ∈ R1 ∧ InGamma0 M (s * r⁻¹) :=
    fun s hs => (tr_unique h1 s (h2.1 s hs)).exists
  choose! φ hφ1 hφ2 using e1
  choose! ψ hψ1 hψ2 using e2
  rw [← List.sum_toFinset F h1.2.1, ← List.sum_toFinset F h2.2.1]
  apply Finset.sum_nbij' φ ψ
  · intro r hr; rw [List.mem_toFinset] at *; exact hφ1 r hr
  · intro s hs; rw [List.mem_toFinset] at *; exact hψ1 s hs
  · intro r hr; rw [List.mem_toFinset] at hr
    have hs := hφ1 r hr
    refine (tr_unique h1 (φ r) (h2.1 _ hs)).unique ⟨hψ1 _ hs, hψ2 _ hs⟩ ⟨hr, ?_⟩
    have := g0_inv (hφ2 r hr)
    rwa [mul_inv_rev, inv_inv] at this
  · intro s hs; rw [List.mem_toFinset] at hs
    have hr := hψ1 s hs
    refine (tr_unique h2 (ψ s) (h1.1 _ hr)).unique ⟨hφ1 _ hr, hφ2 _ hr⟩ ⟨hs, ?_⟩
    have := g0_inv (hψ2 s hs)
    rwa [mul_inv_rev, inv_inv] at this
  · intro r hr; rw [List.mem_toFinset] at hr
    have := hF (r * (φ r)⁻¹) (φ r) (hφ2 r hr)
    rw [inv_mul_cancel_right] at this
    exact this

theorem tr_length {M N : ℕ} {R1 R2 : List SL2Z} (h1 : IsRightTransversal M N R1)
    (h2 : IsRightTransversal M N R2) : R1.length = R2.length := by
  have := tsum_eq h1 h2 (fun _ => (1 : ℕ)) (fun _ _ _ => rfl)
  simpa using this

theorem tr_mul_right {M N : ℕ} {R : List SL2Z} (h : IsRightTransversal M N R) {γ : SL2Z}
    (hγ : InGamma0 N γ) : IsRightTransversal M N (R.map (· * γ)) := by
  refine ⟨?_, h.2.1.map (mul_left_injective γ), ?_⟩
  · intro r hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
    exact g0_mul (h.1 r0 hr0) hγ
  · intro δ hδ
    obtain ⟨r0, ⟨hr0, hm⟩, hu⟩ := tr_unique h (δ * γ⁻¹) (g0_mul hδ (g0_inv hγ))
    refine ⟨r0 * γ, ⟨List.mem_map.2 ⟨r0, hr0, rfl⟩, ?_⟩, ?_⟩
    · show InGamma0 M (δ * (r0 * γ)⁻¹)
      rwa [mul_inv_rev, ← mul_assoc]
    · rintro s ⟨hs, hsm⟩
      simp only [mul_def, inv_def] at hsm
      obtain ⟨r1, hr1, rfl⟩ := List.mem_map.1 hs
      have : r1 = r0 := hu r1 ⟨hr1, by rwa [mul_inv_rev, ← mul_assoc] at hsm⟩
      rw [this]

theorem list_sum_comm (L1 : List SL2Z) (L2 : List SL2Z) (F : SL2Z → SL2Z → ℂ) :
    (L1.map (fun a => (L2.map (fun b => F a b)).sum)).sum =
      (L2.map (fun b => (L1.map (fun a => F a b)).sum)).sum := by
  induction L1 with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← List.sum_map_add]

end OMA.S_mo_319191.Pf

namespace OMA.S_mo_319191.Pf
open OMA.S_mo_319191

theorem slash_tr_inv {k : ℤ} {M N : ℕ} {R : List SL2Z} (h : IsRightTransversal M N R)
    {f : ℂ → ℂ} (hf : IsWeightKInvariant k M f) : IsWeightKInvariant k N (traceOp k R f) := by
  intro γ hγ z hz
  show jFactor γ z ^ (-k) * traceOp k R f (mobius γ z) = traceOp k R f z
  unfold traceOp
  rw [← List.sum_map_mul_left]
  have e : ∀ r, jFactor γ z ^ (-k) * slash k f r (mobius γ z) = slash k f (r * γ) z := by
    intro r; rw [slash_mul k f r γ hz]; rfl
  simp only [e]
  have := tsum_eq (tr_mul_right h hγ) h (fun g => slash k f g z)
    (fun m g hm => slash_inv_left hf hm g hz)
  rw [List.map_map] at this
  exact this

theorem tr_const {k : ℤ} {M N : ℕ} {R : List SL2Z} (h : IsRightTransversal M N R)
    {g : ℂ → ℂ} (hg : IsWeightKInvariant k N g) (z : ℂ) (hz : 0 < z.im) :
    traceOp k R g z = (R.length : ℂ) * g z := by
  unfold traceOp
  rw [List.map_congr_left (fun r hr => hg r (h.1 r hr) z hz)]
  simp [List.sum_replicate]

theorem tr_proj {M N : ℕ} {R : List SL2Z} (h : IsRightTransversal M N R) (k₁ k₂ : ℤ)
    (f g : ℂ → ℂ) (hg : IsWeightKInvariant k₂ N g) (z : ℂ) (hz : 0 < z.im) :
    traceOp (k₁ + k₂) R (fun w => f w * g w) z = traceOp k₁ R f z * g z := by
  unfold traceOp
  rw [← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro r hr
  have h2 := hg r (h.1 r hr) z hz
  unfold slash at h2 ⊢
  rw [← h2, neg_add, zpow_add₀ (jF_ne r hz)]
  ring

theorem tower_U {N K M : ℕ} (hKM : K ∣ M) {R1 R2 : List SL2Z}
    (h1 : IsRightTransversal M K R1) (h2 : IsRightTransversal K N R2) {δ : SL2Z}
    (hδ : InGamma0 N δ) {r1 r1' r2 r2' : SL2Z} (hr1 : r1 ∈ R1) (hr1' : r1' ∈ R1)
    (hr2 : r2 ∈ R2) (hr2' : r2' ∈ R2) (hm : InGamma0 M (δ * (r1 * r2)⁻¹))
    (hm' : InGamma0 M (δ * (r1' * r2')⁻¹)) : r1 = r1' ∧ r2 = r2' := by
  have hk : InGamma0 K (δ * r2⁻¹) := by
    have := g0_mul (g0_of_dvd hKM hm) (h1.1 r1 hr1)
    rwa [mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel, mul_one] at this
  have hk' : InGamma0 K (δ * r2'⁻¹) := by
    have := g0_mul (g0_of_dvd hKM hm') (h1.1 r1' hr1')
    rwa [mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel, mul_one] at this
  have e2 : r2 = r2' := (tr_unique h2 δ hδ).unique ⟨hr2, hk⟩ ⟨hr2', hk'⟩
  subst e2
  refine ⟨(tr_unique h1 (δ * r2⁻¹) hk).unique ⟨hr1, ?_⟩ ⟨hr1', ?_⟩, rfl⟩
  · rwa [mul_inv_rev, ← mul_assoc] at hm
  · rwa [mul_inv_rev, ← mul_assoc] at hm'

theorem tower_tr {N K M : ℕ} (hNK : N ∣ K) (hKM : K ∣ M) {R1 R2 : List SL2Z}
    (h1 : IsRightTransversal M K R1) (h2 : IsRightTransversal K N R2) :
    IsRightTransversal M N (R1.flatMap (fun r₁ => R2.map (fun r₂ => SL2Z.mul r₁ r₂))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨r1, hr1, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨r2, hr2, rfl⟩ := List.mem_map.1 hr
    exact g0_mul (g0_of_dvd hNK (h1.1 r1 hr1)) (h2.1 r2 hr2)
  · rw [List.nodup_flatMap]
    refine ⟨fun r1 _ => h2.2.1.map (mul_right_injective r1), ?_⟩
    refine h1.2.1.pairwise_of_forall_ne ?_
    intro a ha b hb hab x hxa hxb
    obtain ⟨r2, hr2, rfl⟩ := List.mem_map.1 hxa
    obtain ⟨r2', hr2', he⟩ := List.mem_map.1 hxb
    have hδ : InGamma0 N (a * r2) := g0_mul (g0_of_dvd hNK (h1.1 a ha)) (h2.1 r2 hr2)
    have := tower_U hKM h1 h2 hδ ha hb hr2 hr2'
      (by rw [mul_inv_cancel]; exact g0_one M)
      (by show InGamma0 M (SL2Z.mul a r2 * (b * r2')⁻¹)
          rw [← he]; show InGamma0 M (b * r2' * (b * r2')⁻¹); rw [mul_inv_cancel]; exact g0_one M)
    exact hab this.1
  · intro δ hδ
    obtain ⟨r2, ⟨hr2, hk⟩, -⟩ := tr_unique h2 δ hδ
    obtain ⟨r1, ⟨hr1, hm⟩, -⟩ := tr_unique h1 (δ * r2⁻¹) hk
    refine ⟨r1 * r2, ⟨List.mem_flatMap.2 ⟨r1, hr1, List.mem_map.2 ⟨r2, hr2, rfl⟩⟩, ?_⟩, ?_⟩
    · show InGamma0 M (δ * (r1 * r2)⁻¹)
      rwa [mul_inv_rev, ← mul_assoc]
    · rintro s ⟨hs, hsm⟩
      obtain ⟨r1', hr1', hs⟩ := List.mem_flatMap.1 hs
      obtain ⟨r2', hr2', rfl⟩ := List.mem_map.1 hs
      have := tower_U hKM h1 h2 hδ hr1' hr1 hr2' hr2 hsm
        (by rwa [mul_inv_rev, ← mul_assoc])
      rw [this.1, this.2]; rfl

theorem flat_sum (L : List SL2Z) (g : SL2Z → List ℂ) :
    (L.flatMap g).sum = (L.map (fun a => (g a).sum)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem tower_sum (R1 R2 : List SL2Z) (k : ℤ) (f : ℂ → ℂ) (z : ℂ) (hz : 0 < z.im) :
    traceOp k R2 (traceOp k R1 f) z =
      traceOp k (R1.flatMap (fun r₁ => R2.map (fun r₂ => SL2Z.mul r₁ r₂))) f z := by
  unfold traceOp
  rw [List.map_flatMap, flat_sum]
  simp only [List.map_map]
  have e : ∀ r2, slash k (fun z => (R1.map (fun r => slash k f r z)).sum) r2 z =
      (R1.map (fun r1 => slash k f (r1 * r2) z)).sum := by
    intro r2
    unfold slash
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro r1 _
    rw [show jFactor (r1 * r2) z ^ (-k) * f (mobius (r1 * r2) z) = slash k f (r1 * r2) z from rfl,
      slash_mul k f r1 r2 hz]
    rfl
  simp only [Function.comp_def, e]
  exact list_sum_comm R2 R1 (fun r2 r1 => slash k f (r1 * r2) z)

end OMA.S_mo_319191.Pf

namespace OMA.S_mo_319191.Pf
open OMA.S_mo_319191

theorem canon_eq (p : ℕ) : canonicalPrimeTransversal p =
    SL2Z.one :: (List.range p).map (fun j : ℕ => SL2Z.mul SL2Z.S (SL2Z.Tpow (j : ℤ))) := by
  unfold canonicalPrimeTransversal
  congr 1
  simp [List.map_flatMap]
  induction (List.range p) with
  | nil => rfl
  | cons a L ih => simp only [List.flatMap_cons, List.map_cons, ih]; rfl

theorem canon_tr (p : ℕ) (hp : p.Prime) : IsRightTransversal p 1 (canonicalPrimeTransversal p) := by
  haveI := Fact.mk hp
  refine ⟨fun r _ => by show ((1 : ℕ) : ℤ) ∣ r.c; simp, ?_, ?_⟩
  · rw [canon_eq, List.nodup_cons]
    constructor
    · intro hmem
      obtain ⟨j, -, hj⟩ := List.mem_map.1 hmem
      have := congrArg SL2Z.c hj
      simp [SL2Z.mul, SL2Z.S, SL2Z.Tpow, SL2Z.one] at this
    · refine List.Nodup.map (fun j j' h => ?_) List.nodup_range
      have := congrArg SL2Z.d h
      simpa [SL2Z.mul, SL2Z.S, SL2Z.Tpow] using this
  · intro δ _
    rw [canon_eq]
    have key : ∀ x : SL2Z, InGamma0 p x ↔ ((x.c : ℤ) : ZMod p) = 0 := fun x =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd x.c p).symm
    have c1 : InGamma0 p (SL2Z.mul δ (SL2Z.inv SL2Z.one)) ↔ ((δ.c : ℤ) : ZMod p) = 0 := by
      rw [key]; simp [SL2Z.mul, SL2Z.inv, SL2Z.one]
    have c2 : ∀ j : ℕ, InGamma0 p (SL2Z.mul δ (SL2Z.inv (SL2Z.mul SL2Z.S (SL2Z.Tpow j)))) ↔
        ((δ.c : ℤ) : ZMod p) * (j : ZMod p) - ((δ.d : ℤ) : ZMod p) = 0 := by
      intro j; rw [key]; simp [SL2Z.mul, SL2Z.inv, SL2Z.S, SL2Z.Tpow]; ring_nf
    have hdet : ((δ.a : ℤ) : ZMod p) * ((δ.d : ℤ) : ZMod p) -
        ((δ.b : ℤ) : ZMod p) * ((δ.c : ℤ) : ZMod p) = 1 := by
      have := congrArg (fun t : ℤ => (t : ZMod p)) δ.det_eq
      push_cast at this; exact this
    by_cases hc : ((δ.c : ℤ) : ZMod p) = 0
    · refine ⟨SL2Z.one, ⟨List.mem_cons_self, c1.2 hc⟩, ?_⟩
      rintro r ⟨hr, hrm⟩
      rcases List.mem_cons.1 hr with rfl | hr
      · rfl
      · exfalso
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hr
        rw [c2, hc, zero_mul, zero_sub, neg_eq_zero] at hrm
        rw [hrm, hc] at hdet; simp at hdet
    · set j := (((δ.d : ℤ) : ZMod p) / ((δ.c : ℤ) : ZMod p)).val with hj
      refine ⟨SL2Z.mul SL2Z.S (SL2Z.Tpow j), ⟨List.mem_cons_of_mem _
        (List.mem_map.2 ⟨j, List.mem_range.2 (ZMod.val_lt _), rfl⟩), (c2 j).2 ?_⟩, ?_⟩
      · rw [hj, ZMod.natCast_zmod_val, mul_div_cancel₀ _ hc, sub_self]
      · rintro r ⟨hr, hrm⟩
        rcases List.mem_cons.1 hr with rfl | hr
        · exact absurd (c1.1 hrm) hc
        · obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hr
          rw [c2] at hrm
          have : (j' : ZMod p) = ((δ.d : ℤ) : ZMod p) / ((δ.c : ℤ) : ZMod p) := by
            rw [eq_div_iff hc]; linear_combination hrm
          have hjj : j' = j := by
            rw [hj, ← this, ZMod.val_natCast, Nat.mod_eq_of_lt (List.mem_range.1 hj')]
          rw [hjj]

theorem canon_len (p : ℕ) : (canonicalPrimeTransversal p).length = p + 1 := by
  simp [canon_eq]

theorem canon_formula (p : ℕ) (hp : p.Prime) (k : ℤ) (f : ℂ → ℂ) (z : ℂ) :
    traceOp k (canonicalPrimeTransversal p) f z =
      f z + ∑ j ∈ Finset.range p, frickeAlg k p f ((z + (j : ℂ)) / (p : ℂ)) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold traceOp
  rw [canon_eq, List.map_cons, List.sum_cons, List.map_map]
  congr 1
  · simp [slash, jFactor, mobius, SL2Z.one]
  · rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, frickeAlg, slash, jFactor, mobius, SL2Z.mul, SL2Z.S,
      SL2Z.Tpow]
    rw [mul_div_cancel₀ _ hp0]
    push_cast
    ring_nf

end OMA.S_mo_319191.Pf

namespace OMA.S_mo_319191.Pf
open OMA.S_mo_319191

theorem char_sum (p : ℕ) (hp : p.Prime) (n : ℕ) (c z : ℂ) :
    ∑ j ∈ Finset.range p, c * fourierMode n ((z + (j : ℂ)) / (p : ℂ)) =
      if p ∣ n then (p : ℂ) * c * fourierMode (n / p) z else 0 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / p) with hζ
  set E := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * z / p) with hE
  have e : ∀ j : ℕ, fourierMode n ((z + (j : ℂ)) / (p : ℂ)) = E * ζ ^ j := by
    intro j
    rw [hζ, hE, ← Complex.exp_nat_mul, ← Complex.exp_add]
    unfold fourierMode
    congr 1
    field_simp
  simp only [e]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  split_ifs with hdvd
  · obtain ⟨m, rfl⟩ := hdvd
    have hz1 : ζ = 1 := by
      rw [hζ]
      have : 2 * (Real.pi : ℂ) * Complex.I * ((p * m : ℕ) : ℂ) / p = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp
      rw [this]; exact Complex.exp_nat_mul_two_pi_mul_I m
    rw [hz1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [Nat.mul_div_cancel_left m hp.pos, hE]
    unfold fourierMode
    have : 2 * (Real.pi : ℂ) * Complex.I * ((p * m : ℕ) : ℂ) * z / p =
        2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * z := by
      push_cast; field_simp
    rw [this]; ring
  · have hz1 : ζ ≠ 1 := by
      rw [hζ]
      intro h
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have : (n : ℂ) = (m : ℂ) * p := by
        have := hm
        field_simp at this
        linear_combination this
      have hz : (n : ℤ) = m * p := by exact_mod_cast this
      exact hdvd (Int.natCast_dvd_natCast.1 ⟨m, by rw [hz]; ring⟩)
    have hzp : ζ ^ p = 1 := by
      rw [hζ, ← Complex.exp_nat_mul]
      have : (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / p) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp
      rw [this]; exact Complex.exp_nat_mul_two_pi_mul_I n
    rw [geom_sum_eq hz1, hzp, sub_self, zero_div, mul_zero, mul_zero]

theorem reindex (p : ℕ) (hp : p.Prime) (L : ℕ) (G : ℕ → ℂ) :
    ∑ n ∈ Finset.range (p * L + 1), (if p ∣ n then G n else 0) =
      ∑ m ∈ Finset.range (L + 1), G (p * m) := by
  rw [← Finset.sum_filter]
  have hp0 := hp.pos
  apply Finset.sum_nbij' (fun n => n / p) (fun m => p * m)
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_range]
    obtain ⟨h1, m, rfl⟩ := hn
    rw [Nat.mul_div_cancel_left m hp0]
    by_contra h
    have : p * (L + 1) ≤ p * m := Nat.mul_le_mul_left p (by omega)
    rw [mul_add, mul_one] at this; omega
  · intro m hm
    simp only [Finset.mem_range] at hm
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, dvd_mul_right p m⟩
    have : p * m ≤ p * L := Nat.mul_le_mul_left p (by omega)
    omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    exact Nat.mul_div_cancel' hn.2
  · intro m _
    exact Nat.mul_div_cancel_left m hp0
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    rw [Nat.mul_div_cancel' hn.2]

end OMA.S_mo_319191.Pf

open OMA.S_mo_319191 OMA.S_mo_319191.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_319191.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N M hNM R hR
    refine ⟨fun k f hf => slash_tr_inv hR hf, fun k g hg z hz => tr_const hR hg z hz,
      fun k₁ k₂ f g _ hg z hz => tr_proj hR k₁ k₂ f g hg z hz, ?_⟩
    intro K hNK hKM R₁ R₂ h1 h2
    exact ⟨tower_tr hNK hKM h1 h2, fun k f z hz => tower_sum R₁ R₂ k f z hz⟩
  · intro N M _ R₁ R₂ h1 h2
    refine ⟨tr_length h1 h2, fun k f hf z hz => ?_⟩
    exact tsum_eq h1 h2 (fun g => slash k f g z) (fun m g hm => slash_inv_left hf hm g hz)
  · intro N M _ R hR hlen
    have h1 : IsWeightKInvariant 0 M (fun _ => (1 : ℂ)) := by
      intro g _ z _; simp [slash]
    refine ⟨fun _ => 1, fun _ => 1, h1, h1, fun z hz => ?_⟩
    have e1 := tr_const hR (g := fun _ => (1 : ℂ)) (k := 0) (fun g hg z hz => by simp [slash]) z hz
    have e2 := tr_const hR (g := fun _ => (1 : ℂ) * 1) (k := 0) (fun g hg z hz => by simp [slash])
      z hz
    rw [e2, e1]
    intro h
    simp only [mul_one] at h
    have : ((R.length : ℕ) : ℂ) * 1 = (R.length : ℂ) * R.length := by rw [mul_one]; exact h
    have hne : (R.length : ℂ) ≠ 0 := by
      have : R.length ≠ 0 := by omega
      exact_mod_cast this
    have := mul_left_cancel₀ hne this
    have : R.length = 1 := by exact_mod_cast this.symm
    omega
  · intro p hp
    exact ⟨canon_tr p hp, canon_len p, fun k f z _ => canon_formula p hp k f z⟩
  · intro p hp k L a b f hf hW z hz
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    rw [canon_formula p hp k f z, hf z hz]
    have hzj : ∀ j : ℕ, 0 < ((z + (j : ℂ)) / (p : ℂ)).im := by
      intro j
      rw [Complex.div_natCast_im]
      simp only [Complex.add_im, Complex.natCast_im, add_zero]
      exact div_pos hz hp0
    rw [Finset.sum_congr rfl (fun j _ => hW _ (hzj j)), Finset.sum_comm]
    simp only [char_sum p hp]
    rw [reindex p hp L (fun n => (p : ℂ) * b n * fourierMode (n / p) z), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [Nat.mul_div_cancel_left m hp.pos]
    ring

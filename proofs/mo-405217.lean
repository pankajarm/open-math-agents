import OMAStatements.S_mo_405217
import Mathlib
namespace OMA_H_O
open OMA.S_mo_405217 Topology

section top
variable {F : Type} [TopologicalSpace F] (φ : F ≃ₜ F)

lemma cpow (n : ℤ) : Continuous (φ.toEquiv ^ n : Equiv.Perm F) := by
  cases n with
  | ofNat n =>
    have : ((φ.toEquiv ^ (Int.ofNat n) : Equiv.Perm F) : F → F) = φ^[n] := by
      simp only [Int.ofNat_eq_natCast, zpow_natCast]
      exact (Equiv.Perm.iterate_eq_pow φ.toEquiv n).symm
    rw [this]; exact φ.continuous.iterate n
  | negSucc n =>
    have : ((φ.toEquiv ^ (Int.negSucc n) : Equiv.Perm F) : F → F) = φ.symm^[n+1] := by
      rw [zpow_negSucc, ← inv_pow]
      exact (Equiv.Perm.iterate_eq_pow φ.symm.toEquiv (n+1)).symm
    rw [this]; exact φ.symm.continuous.iterate (n+1)

def mk (p : F × ℝ) : MappingTorus F φ := Quotient.mk (mappingTorusSetoid F φ) p

lemma mk_cont : Continuous (mk φ) := continuous_quotient_mk'

lemma mk_eq {p q : F × ℝ} : mk φ p = mk φ q ↔
    ∃ n : ℤ, q.1 = (φ.toEquiv ^ n) p.1 ∧ q.2 = p.2 + (n : ℝ) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

lemma mk_open : IsOpenMap (mk φ) := by
  intro V hV
  show IsOpen (mk φ ⁻¹' (mk φ '' V))
  have : mk φ ⁻¹' (mk φ '' V) = ⋃ n : ℤ, {p : F × ℝ | ((φ.toEquiv ^ n) p.1, p.2 + (n : ℝ)) ∈ V} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨q, hq, h⟩
      obtain ⟨n, h1, h2⟩ := (mk_eq φ).1 h.symm
      refine ⟨n, ?_⟩
      rw [← h1, ← h2]; exact hq
    · rintro ⟨n, hn⟩
      exact ⟨_, hn, ((mk_eq φ).2 ⟨n, rfl, rfl⟩).symm⟩
  rw [this]
  refine isOpen_iUnion (fun n => hV.preimage ?_)
  exact ((cpow φ n).comp continuous_fst).prodMk (continuous_snd.add continuous_const)

lemma coe_eq {t t' : ℝ} (h : (t : AddCircle (1 : ℝ)) = (t' : AddCircle (1 : ℝ))) :
    ∃ n : ℤ, t' = t + n := by
  obtain ⟨n, hn⟩ := QuotientAddGroup.eq.1 h
  refine ⟨n, ?_⟩
  simp at hn
  linarith

lemma pcont : Continuous (mappingTorusProj F φ) :=
  Continuous.quotient_lift ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_snd) _

abbrev I (s : ℝ) : Set ℝ := Set.Ioo (s - 1/2) (s + 1/2)
def k (s : ℝ) (t : I s) : AddCircle (1 : ℝ) := ((t : ℝ) : AddCircle (1 : ℝ))
def j (s : ℝ) (x : F × I s) : MappingTorus F φ := mk φ (x.1, (x.2 : ℝ))

lemma int0 {s : ℝ} (t t' : I s) (n : ℤ) (h : (t' : ℝ) = t + n) : n = 0 := by
  have h1 := t.2.1
  have h2 := t.2.2
  have h3 := t'.2.1
  have h4 := t'.2.2
  have a : (n : ℝ) < 1 := by linarith
  have b : (-1 : ℝ) < n := by linarith
  have a' : n < 1 := by exact_mod_cast a
  have b' : -1 < n := by exact_mod_cast b
  omega

lemma kemb (s : ℝ) : IsOpenEmbedding (k s) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val) ?_ ?_
  · intro t t' h
    obtain ⟨n, hn⟩ := coe_eq h
    have := int0 t t' n hn
    subst this
    apply Subtype.ext; simp at hn; exact hn.symm
  · exact (QuotientAddGroup.isOpenMap_coe).comp isOpen_Ioo.isOpenMap_subtype_val

lemma jemb (s : ℝ) : IsOpenEmbedding (j φ s) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((mk_cont φ).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) ?_ ?_
  · rintro ⟨x, t⟩ ⟨x', t'⟩ h
    obtain ⟨n, h1, hn⟩ := (mk_eq φ).1 h
    have := int0 t t' n hn
    subst this
    simp at h1 hn
    exact Prod.ext h1.symm (Subtype.ext hn.symm)
  · exact (mk_open φ).comp (IsOpenMap.id.prodMap isOpen_Ioo.isOpenMap_subtype_val)

lemma move (x : F) (t s : ℝ) (n : ℤ) (h : t = s + n) :
    mk φ ((φ.toEquiv ^ (-n)) x, s) = mk φ (x, t) := by
  refine (mk_eq φ).2 ⟨n, ?_, h⟩
  show x = (φ.toEquiv ^ n) ((φ.toEquiv ^ (-n)) x)
  rw [← Equiv.Perm.mul_apply, ← zpow_add]; simp

lemma rng (s : ℝ) : {q | mappingTorusProj F φ q ∈ Set.range (k s)} = Set.range (j φ s) := by
  ext q
  constructor
  · induction q using Quotient.ind with
    | _ p =>
    rintro ⟨t, ht⟩
    obtain ⟨n, hn⟩ := coe_eq (t := (t:ℝ)) (t' := p.2) ht
    exact ⟨((φ.toEquiv ^ (-n)) p.1, t), move φ p.1 p.2 t n hn⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x.2, rfl⟩

lemma rng2 (s : ℝ) : {q | mappingTorusProj F φ q = (s : AddCircle (1:ℝ))} =
    Set.range (fun x : F => mk φ (x, s)) := by
  ext q
  constructor
  · induction q using Quotient.ind with
    | _ p =>
    intro ht
    obtain ⟨n, hn⟩ := coe_eq (t := s) (t' := p.2) ht.symm
    exact ⟨(φ.toEquiv ^ (-n)) p.1, move φ p.1 p.2 s n hn⟩
  · rintro ⟨x, rfl⟩
    rfl

lemma part1 [Nonempty F] : Continuous (mappingTorusProj F φ) ∧
      Function.Surjective (mappingTorusProj F φ) ∧
      (∀ z : AddCircle (1 : ℝ),
        ∃ (U : Set (AddCircle (1 : ℝ))), IsOpen U ∧ z ∈ U ∧
          ∃ e : {q : MappingTorus F φ // mappingTorusProj F φ q ∈ U} ≃ₜ U × F,
            ∀ q, (e q).1.1 = mappingTorusProj F φ q.1) ∧
      (∀ z : AddCircle (1 : ℝ),
        Nonempty ({q : MappingTorus F φ // mappingTorusProj F φ q = z} ≃ₜ F)) := by
  refine ⟨pcont φ, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact ⟨mk φ (Classical.arbitrary F, s), rfl⟩
  · intro z
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective z
    refine ⟨Set.range (k s), (kemb s).isOpen_range, ⟨⟨s, by constructor <;> linarith⟩, rfl⟩, ?_⟩
    let J := (jemb φ s).isEmbedding.toHomeomorph
    let K := (kemb s).isEmbedding.toHomeomorph
    refine ⟨(Homeomorph.setCongr (rng φ s)).trans (J.symm.trans
      ((Homeomorph.prodComm _ _).trans (K.prodCongr (Homeomorph.refl F)))), ?_⟩
    intro q
    let q' := Homeomorph.setCongr (rng φ s) q
    have h : J (J.symm q') = q' := J.apply_symm_apply q'
    have h2 : j φ s (J.symm q') = q.1 := congrArg Subtype.val h
    show k s (J.symm q').2 = _
    rw [← h2]; rfl
  · intro z
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hs : s ∈ I s := by constructor <;> linarith
    have e1 : IsEmbedding (fun x : F => (x, (⟨s, hs⟩ : I s))) :=
      Function.LeftInverse.isEmbedding (f := Prod.fst) (fun _ => rfl) continuous_fst
        (continuous_id.prodMk continuous_const)
    have e2 : IsEmbedding (fun x : F => mk φ (x, s)) := (jemb φ s).isEmbedding.comp e1
    exact ⟨(Homeomorph.setCongr (rng2 φ s)).trans e2.toHomeomorph.symm⟩
end top

section alg
variable {G E : Type} [Group G] [Group E] (i : G →* E) (p : E →* Multiplicative ℤ)

lemma part2 (hi : Function.Injective i) (hp : Function.Surjective p) (hk : p.ker = i.range) :
      (∃ (α : Multiplicative ℤ →* MulAut G)
         (e : E ≃* SemidirectProduct G (Multiplicative ℤ) α),
        (∀ g : G, e (i g) = SemidirectProduct.inl g) ∧
        (∀ x : E, (e x).right = p x)) ∧
      (∀ t₁ t₂ : E, p t₁ = Multiplicative.ofAdd 1 → p t₂ = Multiplicative.ofAdd 1 →
        ∃ h : G, ∀ g : G, t₂ * i g * t₂⁻¹ = i h * (t₁ * i g * t₁⁻¹) * (i h)⁻¹) ∧
      (Group.FG G → Group.FG E) := by
  have kr : ∀ x, p x = 1 → ∃ g, i g = x := fun x hx => by
    have : x ∈ p.ker := hx
    rw [hk] at this; exact this
  have pi1 : ∀ g, p (i g) = 1 := fun g => by
    have : i g ∈ p.ker := by rw [hk]; exact ⟨g, rfl⟩
    exact this
  obtain ⟨t, ht⟩ := hp (Multiplicative.ofAdd 1)
  let s : Multiplicative ℤ →* E := zpowersHom E t
  have hs' : ∀ z, s z = t ^ (Multiplicative.toAdd z) := fun z => rfl
  have hs : ∀ z, p (s z) = z := fun z => by
    rw [hs', map_zpow, ht, ← ofAdd_zsmul]; simp
  refine ⟨?_, ?_, ?_⟩
  · haveI : i.range.Normal := hk ▸ p.normal_ker
    let iso : G ≃* i.range := MonoidHom.ofInjective hi
    let α : Multiplicative ℤ →* MulAut G :=
      (MulAut.congr iso.symm).toMonoidHom.comp ((MulAut.conjNormal (H := i.range)).comp s)
    have hα : ∀ z g, i (α z g) = s z * i g * (s z)⁻¹ := fun z g => by
      have : iso (α z g) = MulAut.conjNormal (s z) (iso g) := iso.apply_symm_apply _
      have := congrArg Subtype.val this
      rw [MulAut.conjNormal_apply] at this
      exact this
    let L : SemidirectProduct G (Multiplicative ℤ) α →* E :=
      SemidirectProduct.lift i s (fun z => MonoidHom.ext (fun g => hα z g))
    have hL : ∀ y, L y = i y.left * s y.right := fun y => rfl
    have pL : ∀ y, p (L y) = y.right := fun y => by rw [hL, map_mul, pi1, hs, one_mul]
    have bij : Function.Bijective L := by
      constructor
      · rw [injective_iff_map_eq_one]
        intro y hy
        have h1 : y.right = 1 := by rw [← pL, hy, map_one]
        rw [hL, h1, map_one, mul_one] at hy
        exact SemidirectProduct.ext (hi (by rw [hy]; simp)) h1
      · intro x
        obtain ⟨g, hg⟩ := kr (x * (s (p x))⁻¹) (by rw [map_mul, map_inv, hs, mul_inv_cancel])
        refine ⟨⟨g, p x⟩, ?_⟩
        rw [hL]; show i g * s (p x) = x
        rw [hg]; group
    refine ⟨α, (MulEquiv.ofBijective L bij).symm, ?_, ?_⟩
    · intro g
      rw [MulEquiv.symm_apply_eq]
      show i g = L _
      rw [hL]; simp
    · intro x
      rw [← pL]
      exact congrArg p ((MulEquiv.ofBijective L bij).apply_symm_apply x)
  · intro t₁ t₂ h1 h2
    obtain ⟨h, hh⟩ := kr (t₂ * t₁⁻¹) (by rw [map_mul, map_inv, h1, h2, mul_inv_cancel])
    refine ⟨h, fun g => ?_⟩
    rw [hh]; group
  · intro hG
    obtain ⟨S, hS, hf⟩ := Group.fg_iff.1 hG
    refine Group.fg_iff.2 ⟨insert t (i '' S), ?_, (hf.image i).insert t⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨g, hg⟩ := kr (x * (s (p x))⁻¹) (by rw [map_mul, map_inv, hs, mul_inv_cancel])
    have hx : x = i g * s (p x) := by rw [hg]; group
    rw [hx]
    refine mul_mem ?_ ?_
    · have h1 : i g ∈ (Subgroup.closure S).map i := ⟨g, by rw [hS]; trivial, rfl⟩
      rw [MonoidHom.map_closure] at h1
      exact Subgroup.closure_mono (Set.subset_insert _ _) h1
    · rw [hs']
      exact zpow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _
end alg

def A : Equiv.Perm (ℤ × Bool) := Equiv.prodCongr (Equiv.addRight 1) (Equiv.refl _)
def B : Equiv.Perm (ℤ × Bool) := Equiv.swap (0, true) (0, false)
def ρ : FreeGroup (Fin 2) →* Equiv.Perm (ℤ × Bool) :=
  FreeGroup.lift (fun i => if i = 0 then A else B)
lemma ρ0 : ρ (FreeGroup.of 0) = A := by simp [ρ]
lemma ρ1 : ρ (FreeGroup.of 1) = B := by simp [ρ]
lemma q0 : freeGroupProj (FreeGroup.of 0) = Multiplicative.ofAdd 1 := by simp [freeGroupProj]
lemma q1 : freeGroupProj (FreeGroup.of 1) = 1 := by simp [freeGroupProj]

def P (w : FreeGroup (Fin 2)) : Prop :=
  ∃ N : ℤ, ∀ n ≥ N, ∀ x, ρ w (n, x) = (n + Multiplicative.toAdd (freeGroupProj w), x)

lemma Pinv {w} (h : P w) : P w⁻¹ := by
  obtain ⟨N, h⟩ := h
  refine ⟨N + Multiplicative.toAdd (freeGroupProj w), fun n hn x => ?_⟩
  rw [map_inv, Equiv.Perm.inv_eq_iff_eq, map_inv, toAdd_inv, h _ (by omega)]
  simp

lemma Pof (i : Fin 2) : P (FreeGroup.of i) := by
  fin_cases i
  · refine ⟨0, fun n _ x => ?_⟩
    show ρ (FreeGroup.of 0) _ = (n + Multiplicative.toAdd (freeGroupProj (FreeGroup.of 0)), x)
    rw [ρ0, q0]; rfl
  · refine ⟨1, fun n hn x => ?_⟩
    show ρ (FreeGroup.of 1) _ = (n + Multiplicative.toAdd (freeGroupProj (FreeGroup.of 1)), x)
    rw [ρ1, q1, B, Equiv.swap_apply_of_ne_of_ne]
    · simp
    · intro e; have := congrArg Prod.fst e; simp at this; omega
    · intro e; have := congrArg Prod.fst e; simp at this; omega

lemma Pall (w : FreeGroup (Fin 2)) : P w := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0, fun n _ x => by simp⟩
  | of i => exact Pof i
  | inv_of i h => exact Pinv h
  | mul a b ha hb =>
    obtain ⟨N, h1⟩ := ha
    obtain ⟨M, h2⟩ := hb
    refine ⟨max M (N - Multiplicative.toAdd (freeGroupProj b)), fun n hn x => ?_⟩
    have := le_max_left M (N - Multiplicative.toAdd (freeGroupProj b))
    have := le_max_right M (N - Multiplicative.toAdd (freeGroupProj b))
    rw [map_mul, Equiv.Perm.mul_apply, h2 n (by omega), h1 _ (by omega), map_mul, toAdd_mul]
    congr 1; ring

lemma Apow (m : ℕ) (x : Bool) : (A ^ m) (0, x) = ((m : ℤ), x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp [A]

lemma part3 : Function.Surjective freeGroupProj ∧ ¬ Group.FG freeGroupProj.ker := by
  constructor
  · intro z
    refine ⟨FreeGroup.of 0 ^ (Multiplicative.toAdd z), ?_⟩
    rw [map_zpow, q0, ← ofAdd_zsmul]; simp
  · intro h
    obtain ⟨S, hS, hf⟩ := Group.fg_iff.1 h
    choose f hfN using Pall
    obtain ⟨N, hN⟩ := (hf.image (fun w => f w.1)).bddAbove
    let H : Subgroup freeGroupProj.ker :=
      { carrier := {w | ∀ n ≥ N, ∀ x, ρ w.1 (n, x) = (n, x)}
        one_mem' := fun n _ x => by simp
        mul_mem' := fun {a b} ha hb n hn x => by
          show ρ (a.1 * b.1) (n, x) = _
          rw [map_mul, Equiv.Perm.mul_apply, hb n hn, ha n hn]
        inv_mem' := fun {a} ha n hn x => by
          show ρ (a.1⁻¹) (n, x) = _
          rw [map_inv, Equiv.Perm.inv_eq_iff_eq, ha n hn] }
    have hH : Subgroup.closure S ≤ H := by
      rw [Subgroup.closure_le]
      intro w hw n hn x
      have h1 : f w.1 ≤ N := hN ⟨w, hw, rfl⟩
      have h2 := hfN w.1 n (le_trans h1 hn) x
      have h3 : freeGroupProj w.1 = 1 := w.2
      rw [h3] at h2
      simpa using h2
    let m := N.toNat
    let c : FreeGroup (Fin 2) := FreeGroup.of 0 ^ m * FreeGroup.of 1 * (FreeGroup.of 0 ^ m)⁻¹
    have hc : c ∈ freeGroupProj.ker := by
      show freeGroupProj c = 1
      simp only [c, map_mul, map_inv, q1, mul_one, mul_inv_cancel]
    have h1 : (⟨c, hc⟩ : freeGroupProj.ker) ∈ H := hH (by rw [hS]; trivial)
    have h2 : ρ c ((m : ℤ), true) = ((m : ℤ), true) := h1 m (Int.self_le_toNat N) true
    have h3 : (A ^ m)⁻¹ ((m : ℤ), true) = (0, true) := by
      rw [Equiv.Perm.inv_eq_iff_eq, Apow]
    simp only [c, map_mul, map_inv, map_pow, ρ0, ρ1, Equiv.Perm.mul_apply] at h2
    rw [h3, B, Equiv.swap_apply_left, Apow] at h2
    simp at h2

end OMA_H_O
open OMA.S_mo_405217 OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_405217.main := by
  refine ⟨?_, ?_, part3⟩
  · intro F _ _ φ
    exact part1 φ
  · intro G E _ _ i p hi hp hk
    exact part2 i p hi hp hk

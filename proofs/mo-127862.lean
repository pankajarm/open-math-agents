import OMAStatements.S_mo_127862
import Mathlib

namespace OMA_H_S
open OMA.S_mo_127862

universe u

def lft {X : Type u} {A : Set X} {H : Type*} [Group H] (f : X → H) (hf : ∀ a ∈ A, f a = 1) : Fr X A →* H :=
  QuotientGroup.lift _ (FreeGroup.lift f) (by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨a, ha, rfl⟩
    simp [hf a ha])

@[simp] theorem lft_gen {X : Type u} {A : Set X} {H : Type*} [Group H] (f : X → H) (hf : ∀ a ∈ A, f a = 1) (x : X) :
    lft f hf (gen A x) = f x := by
  show FreeGroup.lift f (FreeGroup.of x) = f x
  simp

theorem hext {X : Type u} {A : Set X} {H : Type*} [Group H] {a b : Fr X A →* H}
    (h : ∀ x, a (gen A x) = b (gen A x)) : a = b := by
  apply QuotientGroup.monoidHom_ext
  apply FreeGroup.ext_hom
  exact h

theorem gen_one {X : Type u} {A : Set X} {x : X} (h : x ∈ A) : gen A x = 1 := by
  apply (QuotientGroup.eq_one_iff _).2
  exact Subgroup.subset_normalClosure ⟨x, h, rfl⟩

variable (G : Type u) [Group G]

def e (g h : G) : Fr (G × G) (wedge G) := gen (wedge G) (g, h)

theorem e1 (h : G) : e G 1 h = 1 := gen_one (Or.inl rfl)
theorem e2 (g : G) : e G g 1 = 1 := gen_one (Or.inr rfl)

def cou : Fr G {1} →* G := lft (fun g => g) (fun a ha => ha)

theorem cou_gen (g : G) : cou G (gen {1} g) = g := by
  exact lft_gen _ _ g

def Phi : Fr (G × G) (wedge G) →* Fr G {1} :=
  lft (fun p => gen {1} p.1 * gen {1} p.2 * (gen {1} (p.1 * p.2))⁻¹) (by
    rintro ⟨g, h⟩ (rfl | rfl)
    · simp [gen_one (A := ({1} : Set G)) (Set.mem_singleton 1)]
    · simp [gen_one (A := ({1} : Set G)) (Set.mem_singleton 1)])

theorem Phi_e (g h : G) : Phi G (e G g h) = gen {1} g * gen {1} h * (gen {1} (g * h))⁻¹ := by
  simp [Phi, e]

def sig (x : G) : Fr (G × G) (wedge G) →* Fr (G × G) (wedge G) :=
  lft (fun p => e G x p.1 * e G (x * p.1) p.2 * (e G x (p.1 * p.2))⁻¹) (by
    rintro ⟨g, h⟩ (h' | h')
    · change g = 1 at h'
      subst h'; simp [e1, e2]
    · change h = 1 at h'
      subst h'; simp [e2])

theorem sig_e (x g h : G) : sig G x (e G g h) = e G x g * e G (x * g) h * (e G x (g * h))⁻¹ := by
  exact lft_gen _ _ (g, h)

theorem sig_one (k) : sig G 1 k = k := by
  have : sig G 1 = MonoidHom.id _ := by
    apply hext
    rintro ⟨g, h⟩
    change sig G 1 (e G g h) = e G g h
    simp [sig_e, e1]
  rw [this]; rfl

theorem sig_sig (x y : G) (k) : sig G x (sig G y k) = e G x y * sig G (x * y) k * (e G x y)⁻¹ := by
  have : (sig G x).comp (sig G y) = (MulAut.conj (e G x y)).toMonoidHom.comp (sig G (x*y)) := by
    apply hext
    rintro ⟨g, h⟩
    change sig G x (sig G y (e G g h)) = e G x y * sig G (x*y) (e G g h) * (e G x y)⁻¹
    simp only [sig_e, map_mul, map_inv, mul_assoc]
    group
  exact DFunLike.congr_fun this k

def T (x : G) (p : G × Fr (G × G) (wedge G)) : G × Fr (G × G) (wedge G) :=
  (x * p.1, sig G x p.2 * e G x p.1)

theorem T_bij (x : G) : Function.Bijective (T G x) := by
  constructor
  · rintro ⟨g, k⟩ ⟨g', k'⟩ h
    simp only [T, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have := mul_left_cancel h1
    subst this
    have h3 := congrArg (sig G x⁻¹) (mul_right_cancel h2)
    rw [sig_sig, sig_sig, inv_mul_cancel, sig_one, sig_one] at h3
    rw [mul_left_cancel (mul_right_cancel h3)]
  · rintro ⟨g, k⟩
    have hs : ∀ m, ∃ n, sig G x n = m := by
      intro m
      refine ⟨sig G x⁻¹ ((e G x x⁻¹)⁻¹ * m * e G x x⁻¹), ?_⟩
      rw [sig_sig, mul_inv_cancel, sig_one]
      group
    obtain ⟨n, hn⟩ := hs (k * (e G x (x⁻¹ * g))⁻¹)
    refine ⟨(x⁻¹ * g, n), ?_⟩
    simp [T, hn]

noncomputable def act : Fr G {1} →* Equiv.Perm (G × Fr (G × G) (wedge G)) :=
  lft (fun x => Equiv.ofBijective _ (T_bij G x)) (by
    intro a ha
    have : a = 1 := ha
    subst this
    apply Equiv.ext
    rintro ⟨g, k⟩
    change T G 1 (g, k) = (g, k)
    simp [T, sig_one, e1])

theorem act_gen (x : G) (p) : act G (gen {1} x) p = T G x p := by
  unfold act
  rw [lft_gen]
  rfl

theorem act_Phi (a k : Fr (G × G) (wedge G)) (g : G) : act G (Phi G a) (g, k) = (g, a * k) := by
  let S : Subgroup (Fr (G × G) (wedge G)) :=
    { carrier := {a | ∀ g k, act G (Phi G a) (g, k) = (g, a * k)}
      one_mem' := by intro g k; simp
      mul_mem' := by
        intro a b ha hb g k
        rw [map_mul, map_mul, Equiv.Perm.mul_apply, hb, ha, mul_assoc]
      inv_mem' := by
        intro a ha g k
        rw [map_inv, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, ha, mul_inv_cancel_left] }
  have gens : ∀ x y : G, e G x y ∈ S := by
    intro x y g k
    obtain ⟨⟨g', k'⟩, h⟩ := (act G (gen {1} (x * y))).surjective (g, k)
    have h' : (act G (gen {1} (x * y))).symm (g, k) = (g', k') := by
      rw [Equiv.symm_apply_eq, h]
    rw [Phi_e, map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_def, h', act_gen, act_gen]
    rw [act_gen] at h
    simp only [T, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨(mul_assoc _ _ _).symm, ?_⟩
    rw [map_mul, sig_sig, sig_e]
    group
  have : S = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective z
    induction w using FreeGroup.induction_on with
    | C1 => exact S.one_mem
    | of p => exact gens p.1 p.2
    | inv_of p ih => exact S.inv_mem (ih trivial)
    | mul a b iha ihb => exact S.mul_mem (iha trivial) (ihb trivial)
  have ha : a ∈ S := by rw [this]; trivial
  exact ha g k

theorem conjP (x : G) (k) : Phi G (sig G x k) = gen {1} x * Phi G k * (gen {1} x)⁻¹ := by
  have : (Phi G).comp (sig G x) = (MulAut.conj (gen {1} x)).toMonoidHom.comp (Phi G) := by
    apply hext
    rintro ⟨g, h⟩
    change Phi G (sig G x (e G g h)) = gen {1} x * Phi G (e G g h) * (gen {1} x)⁻¹
    simp only [sig_e, Phi_e, map_mul, map_inv, mul_assoc]
    group
  exact DFunLike.congr_fun this k

theorem step (x : G) (p) : gen {1} x * (Phi G p.2 * gen {1} p.1) = Phi G (T G x p).2 * gen {1} (T G x p).1 := by
  simp only [T, map_mul, conjP, Phi_e]
  group

theorem bij : Function.Bijective (fun p : G × Fr (G × G) (wedge G) => Phi G p.2 * gen {1} p.1) := by
  have g1 : gen ({1} : Set G) 1 = 1 := gen_one (Set.mem_singleton 1)
  constructor
  · have h : ∀ p : G × Fr (G × G) (wedge G), act G (Phi G p.2 * gen {1} p.1) (1, 1) = p := by
      rintro ⟨g, k⟩
      rw [map_mul, Equiv.Perm.mul_apply, act_gen]
      simp only [T, map_one, one_mul, mul_one, e2, act_Phi]
    intro p q hpq
    have := congrArg (fun z => act G z (1, 1)) hpq
    simpa only [h] using this
  · intro z
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective z
    have : ∀ (w : FreeGroup G) (p : G × Fr (G × G) (wedge G)), ∃ q : G × Fr (G × G) (wedge G),
        Phi G q.2 * gen {1} q.1 = QuotientGroup.mk w * (Phi G p.2 * gen {1} p.1) := by
      intro w
      induction w using FreeGroup.induction_on with
      | C1 => intro p; exact ⟨p, (one_mul _).symm⟩
      | of x => intro p; exact ⟨T G x p, (step G x p).symm⟩
      | inv_of x _ =>
        intro p
        obtain ⟨q, hq⟩ := (T_bij G x).2 p
        refine ⟨q, ?_⟩
        change _ = (gen {1} x)⁻¹ * _
        rw [eq_inv_mul_iff_mul_eq, step, hq]
      | mul a b iha ihb =>
        intro p
        obtain ⟨q, hq⟩ := ihb p
        obtain ⟨r, hr⟩ := iha q
        refine ⟨r, ?_⟩
        rw [hr, hq, QuotientGroup.mk_mul, mul_assoc]
    obtain ⟨q, hq⟩ := this w (1, 1)
    refine ⟨q, ?_⟩
    simpa [g1] using hq

end OMA_H_S

open OMA.S_mo_127862 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_127862.main := by
  refine ⟨fun G _ => cou G, fun G _ => Phi G, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ g; exact cou_gen G g
  · intro G _ g h; exact Phi_e G g h
  · intro G _
    have g1 : gen ({1} : Set G) 1 = 1 := gen_one (Set.mem_singleton 1)
    have hc : (cou G).comp (Phi G) = 1 := by
      apply hext
      rintro ⟨g, h⟩
      change cou G (Phi G (e G g h)) = 1
      simp [Phi_e, cou_gen]
    constructor
    · intro a b h
      have := congrArg (fun z => act G z (1, 1)) h
      simpa only [act_Phi, mul_one, Prod.mk.injEq, true_and] using this
    · apply le_antisymm
      · rintro _ ⟨a, rfl⟩
        exact DFunLike.congr_fun hc a
      · intro z hz
        obtain ⟨⟨g, k⟩, rfl⟩ := (bij G).2 z
        have h1 : cou G (Phi G k) = 1 := DFunLike.congr_fun hc k
        rw [MonoidHom.mem_ker, map_mul, h1, one_mul] at hz
        have : g = 1 := by simpa [cou_gen] using hz
        subst this
        exact ⟨k, by simp [g1]⟩
  · intro G _; exact bij G
  · intro G H _ _ f
    have g1 : gen ({1} : Set H) 1 = 1 := gen_one (Set.mem_singleton 1)
    let F1 : Fr G {1} →* Fr H {1} := lft (fun g => gen {1} (f g)) (by
      intro a ha
      have : a = 1 := ha
      subst this; simp [g1])
    let F2 : Fr (G × G) (wedge G) →* Fr (H × H) (wedge H) := lft (fun p => e H (f p.1) (f p.2)) (by
      rintro ⟨g, h⟩ (h' | h')
      · change g = 1 at h'
        subst h'; simp [e1]
      · change h = 1 at h'
        subst h'; simp [e2])
    have h1 : ∀ g, F1 (gen {1} g) = gen {1} (f g) := fun g => by simp [F1]
    have h2 : ∀ g h, F2 (e G g h) = e H (f g) (f h) := fun g h => by
      exact lft_gen _ _ (g, h)
    refine ⟨F1, F2, h1, h2, ?_, ?_⟩
    · have : f.comp (cou G) = (cou H).comp F1 := by
        apply hext
        intro g
        simp [h1, cou_gen]
      exact fun g => DFunLike.congr_fun this g
    · have : F1.comp (Phi G) = (Phi H).comp F2 := by
        apply hext
        rintro ⟨g, h⟩
        change F1 (Phi G (e G g h)) = Phi H (F2 (e G g h))
        simp only [h2, Phi_e, map_mul, map_inv, h1]
      exact fun k => DFunLike.congr_fun this k

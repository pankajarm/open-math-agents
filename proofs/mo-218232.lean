import OMAStatements.S_mo_218232
import Mathlib

namespace OMA_H_S
open OMA.S_mo_218232
variable {m : ℕ} {K : Type} [Field K]


def M : A m K →ₗ[K] A m K →ₗ[K] A m K :=
  LinearMap.mk₂ K mul
    (fun a b c => by
      refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul] <;> ring)
    (fun t a b => by
      refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul] <;> ring)
    (fun a b c => by
      refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul] <;> ring)
    (fun t a b => by
      refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul] <;> ring)

@[simp] theorem M_apply (a b : A m K) : M a b = mul a b := rfl

def e1 : A m K := ((1, 0), 0)
def e2 : A m K := ((0, 1), 0)

theorem z0 : (((0 : K × K), fun _ => (0:K)) : A m K) = 0 := rfl
theorem z1' : ((((0:K), (0:K)), fun _ => (0:K)) : A m K) = 0 := rfl

def Coc (c : A m K →ₗ[K] A m K →ₗ[K] A m K) : Prop :=
  ∀ a b d, mul a (c b d) - c (mul a b) d + c a (mul b d) - mul (c a b) d = 0

def dl (f : A m K →ₗ[K] A m K) : A m K →ₗ[K] A m K →ₗ[K] A m K :=
  LinearMap.mk₂ K (fun a b => mul a (f b) - f (mul a b) + mul (f a) b)
    (fun a b c => by
      simp only [← M_apply, map_add, LinearMap.add_apply]; abel)
    (fun t a b => by
      simp only [← M_apply, map_smul, LinearMap.smul_apply, smul_add, smul_sub])
    (fun a b c => by
      simp only [← M_apply, map_add, LinearMap.add_apply]; abel)
    (fun t a b => by
      simp only [← M_apply, map_smul, LinearMap.smul_apply, smul_add, smul_sub])

@[simp] theorem dl_apply (f : A m K →ₗ[K] A m K) (a b : A m K) :
    dl f a b = mul a (f b) - f (mul a b) + mul (f a) b := rfl

theorem assoc (a b c : A m K) : mul (mul a b) c = mul a (mul b c) := by
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul] <;> ring

theorem coc_sub (c : A m K →ₗ[K] A m K →ₗ[K] A m K) (hc : Coc c) (f : A m K →ₗ[K] A m K) :
    Coc (c - dl f) := by
  intro a b d
  have h := hc a b d
  have h2 : mul a (dl f b d) - dl f (mul a b) d + dl f a (mul b d) - mul (dl f a b) d = 0 := by
    simp only [dl_apply, assoc]
    simp only [← M_apply, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    simp only [M_apply, assoc]
    abel
  rw [← sub_zero (0 : A m K)]
  nth_rewrite 1 [← h]
  rw [← h2]
  simp only [LinearMap.sub_apply]
  simp only [← M_apply, map_sub, LinearMap.sub_apply]
  abel

theorem step1 (c : A m K →ₗ[K] A m K →ₗ[K] A m K) (hc : Coc c) :
    ∃ f : A m K →ₗ[K] A m K, (∀ b, (c - dl f) e1 b = 0) ∧ (∀ b, (c - dl f) e2 b = 0) := by
  refine ⟨(M e1).comp (c e1) + (M e2).comp (c e2), fun b => ?_, fun b => ?_⟩
  · have h1 := congrArg (mul e1) (hc e1 e1 b)
    have h2 := congrArg (mul e2) (hc e2 e1 b)
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
    · have k1 := congrArg (fun z => z.1.1) h1
      have k2 := congrArg (fun z => z.1.1) h2
      simp [mul, e1, e2, Prod.mk_zero_zero, z0, z1'] at k1 k2 ⊢
      linear_combination k1 + k2
    · have k1 := congrArg (fun z => z.1.2) h1
      have k2 := congrArg (fun z => z.1.2) h2
      simp [mul, e1, e2, Prod.mk_zero_zero, z0, z1'] at k1 k2 ⊢
      linear_combination k1 + k2
    · have k1 := congrArg (fun z => z.2 i) h1
      have k2 := congrArg (fun z => z.2 i) h2
      simp [mul, e1, e2, Prod.mk_zero_zero, z0, z1'] at k1 k2 ⊢
      linear_combination k1 + k2
  · have h1 := congrArg (mul e1) (hc e1 e2 b)
    have h2 := congrArg (mul e2) (hc e2 e2 b)
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
    · have k1 := congrArg (fun z => z.1.1) h1
      have k2 := congrArg (fun z => z.1.1) h2
      simp [mul, e1, e2, Prod.mk_zero_zero, z0, z1'] at k1 k2 ⊢
      linear_combination k1 + k2
    · have k1 := congrArg (fun z => z.1.2) h1
      have k2 := congrArg (fun z => z.1.2) h2
      simp [mul, e1, e2, Prod.mk_zero_zero, z0, z1'] at k1 k2 ⊢
      linear_combination k1 + k2
    · have k1 := congrArg (fun z => z.2 i) h1
      have k2 := congrArg (fun z => z.2 i) h2
      simp [mul, e1, e2, Prod.mk_zero_zero, z0, z1'] at k1 k2 ⊢
      linear_combination k1 + k2

theorem step2 (c : A m K →ₗ[K] A m K →ₗ[K] A m K) (hc : Coc c) (z1 : ∀ b, c e1 b = 0) (z2 : ∀ b, c e2 b = 0) :
    ∃ f : A m K →ₗ[K] A m K, c = dl f := by
  let f : A m K →ₗ[K] A m K := (M.flip e1).comp (c.flip e1) + (M.flip e2).comp (c.flip e2)
  refine ⟨f, ?_⟩
  have hd := coc_sub c hc f
  have f1 : f e1 = 0 := by simp [f, z1, ← M_apply]
  have f2 : f e2 = 0 := by simp [f, z2, ← M_apply]
  have hf : ∀ a, f a = mul (c a e1) e1 + mul (c a e2) e2 := fun a => rfl
  have L : ∀ e, (e = e1 ∨ e = e2) → ∀ b : A m K, (c - dl f) e b = 0 := by
    intro e he b
    have ze : ∀ b, c e b = 0 := by rcases he with rfl | rfl <;> assumption
    have fe : f e = 0 := by rcases he with rfl | rfl <;> assumption
    have h1 := congrArg (fun z => mul z e1) (hc e b e1)
    have h2 := congrArg (fun z => mul z e2) (hc e b e2)
    simp only [LinearMap.sub_apply, dl_apply, fe, ze]
    rw [hf (mul e b), hf b]
    simp only [ze] at h1 h2
    rcases he with rfl | rfl <;>
    (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
     · have k1 := congrArg (fun z => z.1.1) h1
       have k2 := congrArg (fun z => z.1.1) h2
       simp [mul, e1, e2, z0, z1'] at k1 k2 ⊢
       try first | linear_combination -k1 - k2 | exact k1 | exact k2 | linear_combination k1 + k2
     · have k1 := congrArg (fun z => z.1.2) h1
       have k2 := congrArg (fun z => z.1.2) h2
       simp [mul, e1, e2, z0, z1'] at k1 k2 ⊢
       try first | linear_combination -k1 - k2 | exact k1 | exact k2 | linear_combination k1 + k2
     · have k1 := congrArg (fun z => z.2 i) h1
       have k2 := congrArg (fun z => z.2 i) h2
       simp [mul, e1, e2, z0, z1'] at k1 k2 ⊢
       try first | linear_combination -k1 - k2 | exact k1 | exact k2 | linear_combination k1 + k2)
  have R : ∀ e, (e = e1 ∨ e = e2) → ∀ a : A m K, (c - dl f) a e = 0 := by
    intro e he a
    have ze : ∀ b, c e b = 0 := by rcases he with rfl | rfl <;> assumption
    have fe : f e = 0 := by rcases he with rfl | rfl <;> assumption
    have h1 := congrArg (fun z => mul z e1) (hc a e e1)
    have h2 := congrArg (fun z => mul z e2) (hc a e e2)
    simp only [LinearMap.sub_apply, dl_apply, fe]
    rw [hf (mul a e), hf a]
    simp only [ze] at h1 h2
    rcases he with rfl | rfl <;>
    (refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
     · have k1 := congrArg (fun z => z.1.1) h1
       have k2 := congrArg (fun z => z.1.1) h2
       simp [mul, e1, e2, Prod.mk_zero_zero, z0, z1'] at k1 k2 ⊢
       try first | linear_combination -k1 - k2 | exact k1 | exact k2 | linear_combination k1 + k2
     · have k1 := congrArg (fun z => z.1.2) h1
       have k2 := congrArg (fun z => z.1.2) h2
       simp [mul, e1, e2, Prod.mk_zero_zero, z0, z1'] at k1 k2 ⊢
       try first | linear_combination -k1 - k2 | exact k1 | exact k2 | linear_combination k1 + k2
     · have k1 := congrArg (fun z => z.2 i) h1
       have k2 := congrArg (fun z => z.2 i) h2
       simp [mul, e1, e2, Prod.mk_zero_zero, z0, z1'] at k1 k2 ⊢
       try first | linear_combination -k1 - k2 | exact k1 | exact k2 | linear_combination k1 + k2)
  have key : ∀ a b, (c - dl f) a b = 0 := by
    intro a b
    have dec : ∀ a : A m K, a = a.1.1 • e1 + a.1.2 • e2 + ((0, 0), a.2) := by
      intro a
      refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [e1, e2]
    have arr : ∀ u v : Fin m → K, (c - dl f) ((0, 0), u) ((0, 0), v) = 0 := by
      intro u v
      have h := hd ((0, 0), u) e2 ((0, 0), v)
      have q1 : mul ((0, 0), u) (e2 : A m K) = ((0, 0), u) := by
        refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, e2]
      have q2 : mul (e2 : A m K) ((0, 0), v) = 0 := by
        refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, e2]
      rw [q1, q2, L e2 (Or.inr rfl), R e2 (Or.inr rfl), map_zero] at h
      simp only [← M_apply, map_zero, LinearMap.zero_apply, zero_sub, add_zero, sub_zero] at h
      exact neg_eq_zero.mp h
    rw [dec a, dec b]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, L e1 (Or.inl rfl), L e2 (Or.inr rfl),
      R e1 (Or.inl rfl), R e2 (Or.inr rfl), arr, smul_zero, add_zero]
  refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
  exact sub_eq_zero.mp (key a b)

def D (p : (Fin m → K) × ((Fin m → K) →ₗ[K] (Fin m → K))) : A m K →ₗ[K] A m K where
  toFun a := ((0, 0), (a.1.1 - a.1.2) • p.1 + p.2 a.2)
  map_add' a b := by
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp <;> ring
  map_smul' t a := by
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp <;> ring

theorem D_mem (p : (Fin m → K) × ((Fin m → K) →ₗ[K] (Fin m → K))) : D p ∈ Der m K := by
  intro a b
  have : (mul a b).2 = a.1.1 • b.2 + b.1.2 • a.2 := by
    funext i; simp [mul]; ring
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
  · simp [D, mul]
  · simp [D, mul]
  · simp only [D, LinearMap.coe_mk, AddHom.coe_mk, this, map_add, map_smul]
    simp [mul]; ring

def Φ : ((Fin m → K) × ((Fin m → K) →ₗ[K] (Fin m → K))) →ₗ[K] Der m K where
  toFun p := ⟨D p, D_mem p⟩
  map_add' p q := by
    apply Subtype.ext
    refine LinearMap.ext fun a => ?_
    change D (p + q) a = D p a + D q a
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [D] <;> ring
  map_smul' t p := by
    apply Subtype.ext
    refine LinearMap.ext fun a => ?_
    change D (t • p) a = t • D p a
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [D] <;> ring

theorem Φ_inj : Function.Injective (Φ (m := m) (K := K)) := by
  intro p q h
  have h' : ∀ a, D p a = D q a := fun a => by
    have := congrArg (fun z : Der m K => z.1 a) h
    exact this
  refine Prod.ext ?_ (LinearMap.ext fun v => ?_)
  · have := congrArg Prod.snd (h' e1)
    simpa [D, e1] using this
  · have := congrArg Prod.snd (h' ((0, 0), v))
    simpa [D] using this

theorem Φ_surj : Function.Surjective (Φ (m := m) (K := K)) := by
  rintro ⟨E, hE⟩
  let inc : (Fin m → K) →ₗ[K] A m K := LinearMap.inr K (K × K) (Fin m → K)
  refine ⟨((E e1).2, (LinearMap.snd K (K × K) (Fin m → K)).comp (E.comp inc)), ?_⟩
  apply Subtype.ext
  have q : ∀ a b : A m K, E (mul a b) = mul a (E b) + mul (E a) b := hE
  have r11 : mul (e1 : A m K) e1 = e1 := by
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, e1]
  have r22 : mul (e2 : A m K) e2 = e2 := by
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, e2]
  have r12 : mul (e1 : A m K) e2 = 0 := by
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, e1, e2]
  have a11 := q e1 e1
  have a22 := q e2 e2
  have a12 := q e1 e2
  rw [r11] at a11
  rw [r22] at a22
  rw [r12, map_zero] at a12
  have u1 : (E e1).1.1 = 0 := by
    have := congrArg (fun z => z.1.1) a11
    simpa [mul, e1] using this
  have u2 : (E e1).1.2 = 0 := by
    have := congrArg (fun z => z.1.2) a12
    simpa [mul, e1, e2, eq_comm] using this
  have v1 : (E e2).1.1 = 0 := by
    have := congrArg (fun z => z.1.1) a12
    simpa [mul, e1, e2, eq_comm] using this
  have v2 : (E e2).1.2 = 0 := by
    have := congrArg (fun z => z.1.2) a22
    simpa [mul, e2] using this
  have v3 : (E e2).2 = -(E e1).2 := by
    funext i
    have := congrArg (fun z => z.2 i) a12
    simp [mul, e1, e2, u1, v2] at this
    change 0 = (E e2).2 i + (E e1).2 i at this
    change (E e2).2 i = -(E e1).2 i
    linear_combination -this
  have x : ∀ v : Fin m → K, (E (inc v)).1 = (0, 0) := by
    intro v
    have s : mul (e1 : A m K) (inc v) = inc v := by
      refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, e1, inc]
    have t : mul (inc v) (e2 : A m K) = inc v := by
      refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, e2, inc]
    have h1 := q e1 (inc v)
    have h2 := q (inc v) e2
    rw [s] at h1
    rw [t] at h2
    refine Prod.ext ?_ ?_
    · have := congrArg (fun z => z.1.1) h2
      simpa [mul, e2, inc] using this
    · have := congrArg (fun z => z.1.2) h1
      simpa [mul, e1, inc] using this
  refine LinearMap.ext fun a => ?_
  have dec : a = a.1.1 • e1 + a.1.2 • e2 + inc a.2 := by
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [e1, e2, inc]
  change D _ a = E a
  conv_rhs => rw [dec]
  rw [map_add, map_add, map_smul, map_smul]
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
  · simp [D, u1, v1, x]
  · simp [D, u2, v2, x]
  · simp [D, v3]; ring

theorem hh1 (hm : 0 < m) : Module.finrank K (Der m K ⧸ Inner m K) = m ^ 2 - 1 := by
  let e := LinearEquiv.ofBijective (Φ (m := m) (K := K)) ⟨Φ_inj, Φ_surj⟩
  have : Module.Finite K (Der m K) := Module.Finite.equiv e
  have hD : Module.finrank K (Der m K) = m + m * m := by
    rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_linearMap, Module.finrank_fin_fun]
  let g : ((Fin m → K) × K) →ₗ[K] Der m K :=
    Φ.comp (LinearMap.prodMap LinearMap.id (LinearMap.toSpanSingleton K _ LinearMap.id))
  have gi : Function.Injective g := by
    refine Φ_inj.comp ?_
    rintro ⟨u, s⟩ ⟨v, t⟩ h
    simp only [LinearMap.prodMap_apply, LinearMap.id_coe, id_eq, Prod.mk.injEq, LinearMap.toSpanSingleton_apply] at h
    refine Prod.ext h.1 ?_
    have := LinearMap.congr_fun h.2 (fun _ => 1)
    have := congrFun this ⟨0, hm⟩
    simpa using this
  have hI : Inner m K = LinearMap.range g := by
    have gen : ∀ (z : A m K) (a : A m K), mul z a - mul a z = D (-z.2, (z.1.1 - z.1.2) • LinearMap.id) a := by
      intro z a
      refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, D] <;> ring
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro E ⟨z, hz⟩
      refine ⟨(-z.2, z.1.1 - z.1.2), ?_⟩
      apply Subtype.ext
      refine LinearMap.ext fun a => ?_
      rw [hz a, gen]
      rfl
    · rintro E ⟨⟨u, s⟩, rfl⟩
      refine Submodule.subset_span ⟨((s, 0), -u), fun a => ?_⟩
      rw [gen]
      simp only [neg_neg, sub_zero]
      rfl
  have h2 : Module.finrank K (Inner m K) = m + 1 := by
    rw [hI, LinearMap.finrank_range_of_inj gi, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
  have h3 := Submodule.finrank_quotient_add_finrank (Inner m K)
  rw [h2, hD] at h3
  rw [pow_two]
  omega

end OMA_H_S

open OMA.S_mo_218232 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_218232.main := by
  intro K _ m hm
  refine ⟨assoc, fun a => ?_, fun z => ?_, hh1 hm, fun c hc => ?_⟩
  · constructor <;> refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one]
  · constructor
    · intro h
      have h1 := congrArg (fun w => w.2 ⟨0, hm⟩) (h ((0, 0), fun _ => 1))
      simp [mul] at h1
      have h2 : z.2 = 0 := by
        funext i
        have := congrArg (fun w => w.2 i) (h e1)
        simpa [mul, e1, eq_comm] using this
      refine ⟨z.1.1, Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)⟩
      · simp [one]
      · simp [one, h1]
      · simp [one, h2]
    · rintro ⟨t, rfl⟩ a
      refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul, one] <;> ring
  · obtain ⟨f, z1, z2⟩ := step1 c hc
    obtain ⟨g, hg⟩ := step2 _ (coc_sub c hc f) z1 z2
    refine ⟨f + g, fun a b => ?_⟩
    have := LinearMap.congr_fun (LinearMap.congr_fun hg a) b
    rw [LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_iff_eq_add] at this
    rw [this]
    simp only [dl_apply, ← M_apply, map_add, LinearMap.add_apply]
    abel

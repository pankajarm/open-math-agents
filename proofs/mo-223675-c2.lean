import OMAStatements.S_mo_223675_c2
import Mathlib

namespace OMA.P_mo_223675_c2

open Equiv

theorem inv_ap {Ω : Type*} (σ : Perm Ω) (x : Ω) : σ⁻¹ (σ x) = x := σ.symm_apply_apply x

theorem ap_inv {Ω : Type*} (σ : Perm Ω) (x : Ω) : σ (σ⁻¹ x) = x := σ.apply_symm_apply x

section Core

variable {C Ω : Type*} [Group C] [DecidableEq Ω]

/-- `Kc ψ K ω i c`: the element `c` lies in the conjugate of `K` that belongs to the point `i`. -/
def Kc (ψ : C →* Perm Ω) (K : Subgroup C) (ω i : Ω) (c : C) : Prop :=
  ∃ g : C, ψ g ω = i ∧ g⁻¹ * c * g ∈ K

/-- Standing hypotheses: `ψ` is onto with kernel `{1, t}`, `t` is a central involution, and
`K` is a complement of `⟨t⟩` in the preimage of the stabilizer of `ω`. -/
structure Data (ψ : C →* Perm Ω) (K : Subgroup C) (ω : Ω) (t : C) : Prop where
  surj : Function.Surjective ψ
  ker : ∀ c, ψ c = 1 ↔ c = 1 ∨ c = t
  cen : ∀ c, t * c = c * t
  sq : t * t = 1
  tK : t ∉ K
  stab : ∀ c, ψ c ω = ω ↔ c ∈ K ∨ c * t ∈ K
  big : ∀ a b i j : Ω, ∃ k, k ≠ a ∧ k ≠ b ∧ k ≠ i ∧ k ≠ j

variable {ψ : C →* Perm Ω} {K : Subgroup C} {ω : Ω} {t : C}

theorem Kc_of_eq (D : Data ψ K ω t) {i : Ω} {c g : C} (h : Kc ψ K ω i c) (hg : ψ g ω = i) :
    g⁻¹ * c * g ∈ K := by
  obtain ⟨g', hg', hc⟩ := h
  have h1 : ψ (g⁻¹ * g') ω = ω := by
    rw [map_mul, map_inv, Perm.mul_apply, hg', ← hg, inv_ap]
  rcases (D.stab _).1 h1 with h2 | h2
  · have := K.mul_mem (K.mul_mem h2 hc) (K.inv_mem h2)
    convert this using 1; group
  · have := K.mul_mem (K.mul_mem h2 hc) (K.inv_mem h2)
    convert this using 1
    have e : g⁻¹ * g' * t * (g'⁻¹ * c * g') * (g⁻¹ * g' * t)⁻¹
        = g⁻¹ * g' * (t * (g'⁻¹ * c * g')) * t⁻¹ * g'⁻¹ * g := by group
    rw [e, D.cen]; group

theorem Kc_conj {i : Ω} {c h : C} (hc : Kc ψ K ω i c) : Kc ψ K ω (ψ h i) (h * c * h⁻¹) := by
  obtain ⟨g, hg, hk⟩ := hc
  refine ⟨h * g, by rw [map_mul, Perm.mul_apply, hg], ?_⟩
  convert hk using 1; group

theorem Kc_mul (D : Data ψ K ω t) {i : Ω} {c d : C} (hc : Kc ψ K ω i c) (hd : Kc ψ K ω i d) :
    Kc ψ K ω i (c * d) := by
  obtain ⟨g, hg⟩ : ∃ g, ψ g ω = i := ⟨hc.choose, hc.choose_spec.1⟩
  refine ⟨g, hg, ?_⟩
  have := K.mul_mem (Kc_of_eq D hc hg) (Kc_of_eq D hd hg)
  convert this using 1; group

theorem Kc_base (D : Data ψ K ω t) {c : C} : Kc ψ K ω ω c ↔ c ∈ K := by
  constructor
  · intro h
    have := Kc_of_eq D h (g := 1) (by simp)
    simpa using this
  · intro h; exact ⟨1, by simp, by simpa using h⟩

theorem t_not_Kc (D : Data ψ K ω t) (i : Ω) : ¬ Kc ψ K ω i t := by
  rintro ⟨g, _, h⟩
  apply D.tK
  have e : g⁻¹ * t * g = t := by rw [mul_assoc, D.cen]; group
  rwa [e] at h

/-- Exactly one of `c`, `c * t` lies in the conjugate for `i`, if `c` fixes `i`. -/
theorem Kc_or (D : Data ψ K ω t) {i : Ω} {c : C} (h : ψ c i = i) :
    Kc ψ K ω i c ∨ Kc ψ K ω i (c * t) := by
  obtain ⟨g, hg⟩ := D.surj (swap ω i)
  have hgi : ψ g ω = i := by rw [hg, swap_apply_left]
  have h1 : ψ (g⁻¹ * c * g) ω = ω := by
    rw [map_mul, map_mul, map_inv, Perm.mul_apply, Perm.mul_apply, hgi, h, ← hgi,
      inv_ap]
  rcases (D.stab _).1 h1 with h2 | h2
  · exact Or.inl ⟨g, hgi, h2⟩
  · refine Or.inr ⟨g, hgi, ?_⟩
    have e : g⁻¹ * (c * t) * g = g⁻¹ * c * g * t := by
      rw [mul_assoc, mul_assoc, D.cen g]; group
    rwa [e]

theorem Kc_not_both (D : Data ψ K ω t) {i : Ω} {c : C} (h : Kc ψ K ω i c) :
    ¬ Kc ψ K ω i (c * t) := by
  intro h'
  obtain ⟨g, hg⟩ : ∃ g, ψ g ω = i := ⟨h.choose, h.choose_spec.1⟩
  have h1 := Kc_of_eq D h hg
  have h2 := Kc_of_eq D h' hg
  have := K.mul_mem (K.inv_mem h1) h2
  apply t_not_Kc D i
  refine ⟨g, hg, ?_⟩
  convert this using 1; group

theorem lift_eq (D : Data ψ K ω t) {c d : C} (h : ψ c = ψ d) : d = c ∨ d = c * t := by
  have : ψ (c⁻¹ * d) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
  rcases (D.ker _).1 this with h | h
  · left; rw [inv_mul_eq_one] at h; exact h.symm
  · right; rw [← h]; group

/-- The comparison property is symmetric and moves along swaps. -/
theorem P_move (D : Data ψ K ω t) {a b i j k : Ω} (hia : i ≠ a) (hib : i ≠ b)
    (hka : k ≠ a) (hkb : k ≠ b) (hji : j ≠ i) (hjk : j ≠ k)
    (hP : ∀ c, ψ c = swap a b → (Kc ψ K ω i c ↔ Kc ψ K ω j c)) :
    ∀ c, ψ c = swap a b → (Kc ψ K ω k c ↔ Kc ψ K ω j c) := by
  intro c hc
  obtain ⟨g, hg⟩ := D.surj (swap i k)
  have hgi : ψ g i = k := by rw [hg, swap_apply_left]
  have hgj : ψ g j = j := by rw [hg, swap_apply_of_ne_of_ne hji hjk]
  have hinv : ∀ x : Ω, ψ g⁻¹ x = ψ g x := by
    intro x; rw [map_inv, hg, swap_inv]
  have hcc : ψ (g⁻¹ * c * g) = swap a b := by
    have h1 : ψ g⁻¹ = swap i k := by rw [map_inv, hg, swap_inv]
    have h2 : swap a b * swap i k = swap i k * swap a b := by
      rw [mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne hia hib, swap_apply_of_ne_of_ne hka hkb]
    rw [map_mul, map_mul, h1, hg, hc, mul_assoc, h2, ← mul_assoc, swap_mul_self, one_mul]
  have key := hP _ hcc
  have back : g * (g⁻¹ * c * g) * g⁻¹ = c := by group
  constructor
  · intro h
    have h1 : Kc ψ K ω i (g⁻¹ * c * g) := by
      have := Kc_conj (h := g⁻¹) h
      rw [inv_inv, hinv, hg, swap_apply_right] at this; exact this
    have := Kc_conj (h := g) (key.1 h1)
    rwa [back, hgj] at this
  · intro h
    have h1 : Kc ψ K ω j (g⁻¹ * c * g) := by
      have := Kc_conj (h := g⁻¹) h
      rw [inv_inv, hinv, hgj] at this; exact this
    have := Kc_conj (h := g) (key.2 h1)
    rwa [back, hgi] at this

theorem not_P (D : Data ψ K ω t) {a b i j : Ω} (hia : i ≠ a) (hib : i ≠ b)
    (hja : j ≠ a) (hjb : j ≠ b)
    (hP : ¬ ∀ c, ψ c = swap a b → (Kc ψ K ω i c ↔ Kc ψ K ω j c)) :
    ∀ c, ψ c = swap a b → (Kc ψ K ω i c ↔ ¬ Kc ψ K ω j c) := by
  push Not at hP
  obtain ⟨d, hd, hdP⟩ := hP
  have fx : ∀ x : Ω, x ≠ a → x ≠ b → ∀ c, ψ c = swap a b → ψ c x = x := by
    intro x hxa hxb c hc; rw [hc, swap_apply_of_ne_of_ne hxa hxb]
  have hx : ∀ x : Ω, x ≠ a → x ≠ b → (Kc ψ K ω x (d * t) ↔ ¬ Kc ψ K ω x d) := by
    intro x hxa hxb
    constructor
    · intro h h'; exact Kc_not_both D h' h
    · intro h; exact (Kc_or D (fx x hxa hxb d hd)).resolve_left h
  intro c hc
  rcases lift_eq D (hd.trans hc.symm) with rfl | rfl
  · tauto
  · rw [hx i hia hib, hx j hja hjb]; tauto

/-- The good lift of a transposition does not depend on the fixed point. -/
theorem indep (D : Data ψ K ω t) {a b i j : Ω} (hia : i ≠ a) (hib : i ≠ b)
    (hja : j ≠ a) (hjb : j ≠ b) :
    ∀ c, ψ c = swap a b → (Kc ψ K ω i c ↔ Kc ψ K ω j c) := by
  by_cases hij : i = j
  · subst hij; intro c _; rfl
  by_contra hP
  obtain ⟨k, hka, hkb, hki, hkj⟩ := D.big a b i j
  have hP' : ¬ ∀ c, ψ c = swap a b → (Kc ψ K ω j c ↔ Kc ψ K ω i c) :=
    fun h => hP (fun c hc => (h c hc).symm)
  have h1 : ¬ ∀ c, ψ c = swap a b → (Kc ψ K ω k c ↔ Kc ψ K ω j c) := fun h =>
    hP (P_move D hka hkb hia hib (Ne.symm hkj) (Ne.symm hij) h)
  have h2 : ¬ ∀ c, ψ c = swap a b → (Kc ψ K ω k c ↔ Kc ψ K ω i c) := fun h =>
    hP' (P_move D hka hkb hja hjb (Ne.symm hki) hij h)
  obtain ⟨c, hc⟩ := D.surj (swap a b)
  have e1 := not_P D hka hkb hja hjb h1 c hc
  have e2 := not_P D hka hkb hia hib h2 c hc
  have e3 := not_P D hia hib hja hjb hP c hc
  tauto

/-- Good lifts of transpositions. -/
def IsL (ψ : C →* Perm Ω) (K : Subgroup C) (ω a b : Ω) (c : C) : Prop :=
  a ≠ b ∧ ψ c = swap a b ∧ ∀ i, i ≠ a → i ≠ b → Kc ψ K ω i c

theorem IsL_exists (D : Data ψ K ω t) {a b : Ω} (hab : a ≠ b) : ∃ c, IsL ψ K ω a b c := by
  obtain ⟨d, hd⟩ := D.surj (swap a b)
  obtain ⟨i, hia, hib, _, _⟩ := D.big a b a b
  have hfix : ψ d i = i := by rw [hd, swap_apply_of_ne_of_ne hia hib]
  have ht : ψ t = 1 := (D.ker t).2 (Or.inr rfl)
  rcases Kc_or D hfix with h | h
  · exact ⟨d, hab, hd, fun j hja hjb => (indep D hia hib hja hjb d hd).1 h⟩
  · have hd' : ψ (d * t) = swap a b := by rw [map_mul, ht, mul_one, hd]
    exact ⟨d * t, hab, hd', fun j hja hjb => (indep D hia hib hja hjb _ hd').1 h⟩

theorem IsL_unique (D : Data ψ K ω t) {a b : Ω} {c d : C} (hc : IsL ψ K ω a b c)
    (hd : IsL ψ K ω a b d) : c = d := by
  obtain ⟨i, hia, hib, _, _⟩ := D.big a b a b
  rcases lift_eq D (hc.2.1.trans hd.2.1.symm) with h | h
  · exact h.symm
  · exfalso
    have := hd.2.2 i hia hib
    rw [h] at this
    exact Kc_not_both D (hc.2.2 i hia hib) this

theorem IsL_conj {a b : Ω} {c : C} (hc : IsL ψ K ω a b c) (g : C) :
    IsL ψ K ω (ψ g a) (ψ g b) (g * c * g⁻¹) := by
  refine ⟨fun h => hc.1 ((ψ g).injective h), ?_, ?_⟩
  · rw [map_mul, map_mul, hc.2.1, map_inv, mul_swap_eq_swap_mul, mul_inv_cancel_right]
  · intro i hia hib
    have := Kc_conj (h := g) (hc.2.2 ((ψ g)⁻¹ i)
      (fun h => hia (by rw [← h, ap_inv]))
      (fun h => hib (by rw [← h, ap_inv])))
    rwa [ap_inv] at this

theorem IsL_sq (D : Data ψ K ω t) {a b : Ω} {c : C} (hc : IsL ψ K ω a b c) : c * c = 1 := by
  obtain ⟨i, hia, hib, _, _⟩ := D.big a b a b
  have h1 := Kc_mul D (hc.2.2 i hia hib) (hc.2.2 i hia hib)
  have h2 : ψ (c * c) = 1 := by rw [map_mul, hc.2.1, swap_mul_self]
  rcases (D.ker _).1 h2 with h | h
  · exact h
  · rw [h] at h1; exact absurd h1 (t_not_Kc D i)

/-- Membership in the complement. -/
def InD (ψ : C →* Perm Ω) (K : Subgroup C) (ω : Ω) (c : C) : Prop :=
  c ∈ K ∨ ∃ k ∈ K, ∃ a l, IsL ψ K ω ω a l ∧ c = k * l

theorem fixK (D : Data ψ K ω t) {k : C} (hk : k ∈ K) : ψ k ω = ω := (D.stab k).2 (Or.inl hk)

theorem InD_mul_K (D : Data ψ K ω t) {c k : C} (hc : InD ψ K ω c) (hk : k ∈ K) :
    InD ψ K ω (c * k) := by
  rcases hc with hc | ⟨k', hk', a, l, hl, rfl⟩
  · exact Or.inl (K.mul_mem hc hk)
  · right
    have h1 := IsL_conj hl k⁻¹
    rw [fixK D (K.inv_mem hk)] at h1
    exact ⟨k' * k, K.mul_mem hk' hk, _, _, h1, by group⟩

theorem InD_mul_L (D : Data ψ K ω t) {c l : C} {b : Ω} (hc : InD ψ K ω c)
    (hl : IsL ψ K ω ω b l) : InD ψ K ω (c * l) := by
  rcases hc with hc | ⟨k', hk', a, l', hl', rfl⟩
  · exact Or.inr ⟨c, hc, b, l, hl, rfl⟩
  · by_cases hab : a = b
    · subst hab
      left
      rw [IsL_unique D hl' hl, mul_assoc, IsL_sq D hl, mul_one]; exact hk'
    · right
      have h1 := IsL_conj hl l'
      rw [hl'.2.1, swap_apply_left, swap_apply_of_ne_of_ne (Ne.symm hl.1) (Ne.symm hab)] at h1
      have h2 : l' * l * l'⁻¹ ∈ K :=
        (Kc_base D).1 (h1.2.2 ω hl'.1 hl.1)
      exact ⟨k' * (l' * l * l'⁻¹), K.mul_mem hk' h2, a, l', hl', by group⟩

theorem InD_mul (D : Data ψ K ω t) {c d : C} (hc : InD ψ K ω c) (hd : InD ψ K ω d) :
    InD ψ K ω (c * d) := by
  rcases hd with hd | ⟨k, hk, a, l, hl, rfl⟩
  · exact InD_mul_K D hc hd
  · rw [← mul_assoc]; exact InD_mul_L D (InD_mul_K D hc hk) hl

theorem InD_inv (D : Data ψ K ω t) {c : C} (hc : InD ψ K ω c) : InD ψ K ω c⁻¹ := by
  rcases hc with hc | ⟨k, hk, a, l, hl, rfl⟩
  · exact Or.inl (K.inv_mem hc)
  · have h1 : l⁻¹ = l := inv_eq_of_mul_eq_one_left (IsL_sq D hl)
    rw [mul_inv_rev, h1]
    exact InD_mul D (Or.inr ⟨1, K.one_mem, a, l, hl, by simp⟩) (Or.inl (K.inv_mem hk))

/-- The complement in the abstract setting. -/
theorem core (D : Data ψ K ω t) : ∃ L : Subgroup C, t ∉ L ∧ ∀ c, c ∈ L ∨ c * t ∈ L := by
  refine ⟨{ carrier := {c | InD ψ K ω c}
            mul_mem' := fun ha hb => InD_mul D ha hb
            one_mem' := Or.inl K.one_mem
            inv_mem' := fun ha => InD_inv D ha }, ?_, ?_⟩
  · rintro (h | ⟨k, hk, a, l, hl, h⟩)
    · exact D.tK h
    · have ht : ψ t ω = ω := by rw [(D.ker t).2 (Or.inr rfl)]; rfl
      rw [h, map_mul, Perm.mul_apply, hl.2.1, swap_apply_left] at ht
      exact hl.1 ((ψ k).injective ((fixK D hk).trans ht.symm))
  · intro c
    by_cases hc : ψ c ω = ω
    · rcases (D.stab c).1 hc with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · obtain ⟨a, ha⟩ : ∃ a, ψ c a = ω := (ψ c).surjective ω
      have hωa : ω ≠ a := fun h => hc (by rw [← h] at ha; exact ha)
      obtain ⟨l, hl⟩ := IsL_exists D hωa
      have h1 : ψ (c * l) ω = ω := by
        rw [map_mul, Perm.mul_apply, hl.2.1, swap_apply_left, ha]
      have h2 := IsL_sq D hl
      rcases (D.stab _).1 h1 with h | h
      · exact Or.inl (Or.inr ⟨c * l, h, a, l, hl, by rw [mul_assoc, h2, mul_one]⟩)
      · refine Or.inr (Or.inr ⟨c * l * t, h, a, l, hl, ?_⟩)
        rw [mul_assoc (c * l), D.cen l, mul_assoc, ← mul_assoc l, h2, one_mul]

end Core

/-- A central element of a symmetric group on at least three points is trivial. -/
theorem central_trivial {m : ℕ} (hm : 3 ≤ m) (σ : Perm (Fin m)) (h : ∀ τ, σ * τ = τ * σ) :
    σ = 1 := by
  by_contra hne
  obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
    by_contra hcon
    push Not at hcon
    exact hne (Equiv.ext hcon)
  obtain ⟨c, hc⟩ : ∃ c : Fin m, c ∉ ({a, σ a} : Finset (Fin m)) := by
    by_contra hcon
    push Not at hcon
    have h1 : (Finset.univ : Finset (Fin m)) ⊆ {a, σ a} := fun x _ => hcon x
    have h2 := Finset.card_le_card h1
    have h3 : ({a, σ a} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  have h1 := congrArg (fun p : Perm (Fin m) => p a) (h (swap a c))
  simp only [Perm.mul_apply, swap_apply_left] at h1
  rw [swap_apply_of_ne_of_ne ha (Ne.symm hc.2)] at h1
  exact hc.1 (σ.injective h1)

/-- The positive half for an abstract central extension of `S_m`, `m ≥ 5`. -/
theorem pos {m : ℕ} (hm : 5 ≤ m) {C : Type*} [Group C] (t : C) (ht : t ≠ 1) (sq : t * t = 1)
    (cen : ∀ c, t * c = c * t) (φ : C →* Perm (Fin m)) (hφ : Function.Surjective φ)
    (hker : ∀ c, φ c = 1 ↔ c = 1 ∨ c = t) (H : Subgroup C) (e : H ≃* Perm (Fin (m - 1))) :
    ∃ L : Subgroup C, t ∉ L ∧ ∀ c, c ∈ L ∨ c * t ∈ L := by
  classical
  have htH : t ∉ H := by
    intro hmem
    have h1 : e ⟨t, hmem⟩ = 1 := by
      apply central_trivial (by omega)
      intro τ
      obtain ⟨x, rfl⟩ := e.surjective τ
      rw [← map_mul, ← map_mul]
      congr 1
      exact Subtype.ext (cen x)
    have h2 : (⟨t, hmem⟩ : H) = 1 := by
      apply e.injective; rw [h1, map_one]
    exact ht (congrArg Subtype.val h2)
  let r : H →* Perm (Fin m) := φ.comp H.subtype
  have hr : Function.Injective r := by
    rw [injective_iff_map_eq_one]
    rintro ⟨x, hx⟩ h
    rcases (hker x).1 h with h | h
    · exact Subtype.ext h
    · exact absurd (h ▸ hx) htH
  let Q : Subgroup (Perm (Fin m)) := r.range
  have hcQ : Nat.card Q = (m - 1).factorial := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hr).toEquiv, Nat.card_congr e.toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hcP : Nat.card (Perm (Fin m)) = m.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hidx : Q.index = m := by
    have h1 := Q.card_mul_index
    rw [hcQ, hcP] at h1
    have h2 : m.factorial = (m - 1).factorial * m := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [Nat.factorial_succ, Nat.add_sub_cancel]; ring
    rw [h2] at h1
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) h1
  let Ω := Perm (Fin m) ⧸ Q
  have hcΩ : Nat.card Ω = m := hidx
  have : Finite Ω := inferInstance
  let a : Perm (Fin m) →* Perm Ω := MulAction.toPermHom (Perm (Fin m)) Ω
  have hcore : Q.normalCore = ⊥ := by
    by_contra hne
    have hnt : Nontrivial Q.normalCore := (Subgroup.nontrivial_iff_ne_bot _).2 hne
    have h1 : alternatingGroup (Fin m) ≤ Q.normalCore :=
      Equiv.Perm.alternatingGroup_le_of_normal (by simpa using hm) hnt
    have h2 := Subgroup.index_dvd_of_le (h1.trans Q.normalCore_le)
    have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 (by omega)
    rw [hidx, alternatingGroup.index_eq_two] at h2
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  have hainj : Function.Injective a := by
    rw [← MonoidHom.ker_eq_bot_iff, ← hcore]
    exact (Subgroup.normalCore_eq_ker Q).symm
  have hasurj : Function.Surjective a := by
    apply (hainj.bijective_of_nat_card_le _).2
    have := Fintype.ofFinite Ω
    have h1 : Fintype.card Ω = m := by rw [← Nat.card_eq_fintype_card]; exact hcΩ
    rw [hcP, Nat.card_eq_fintype_card, Fintype.card_perm, h1]
  have D : Data (a.comp φ) H (QuotientGroup.mk 1 : Ω) t := by
    refine ⟨hasurj.comp hφ, ?_, cen, sq, htH, ?_, ?_⟩
    · intro c
      rw [← hker c, MonoidHom.comp_apply]
      constructor
      · intro h; apply hainj; rw [h, map_one]
      · intro h; rw [h, map_one]
    · intro c
      have h1 : (a.comp φ) c (QuotientGroup.mk 1 : Ω) = (QuotientGroup.mk (φ c) : Ω) := by
        change (QuotientGroup.mk (φ c * 1) : Ω) = _
        rw [mul_one]
      have h2 : ((QuotientGroup.mk (φ c) : Ω) = QuotientGroup.mk 1) ↔ φ c ∈ Q := by
        rw [eq_comm, QuotientGroup.eq, inv_one, one_mul]
      rw [h1, h2]
      constructor
      · rintro ⟨⟨h, hh⟩, he⟩
        have he' : φ h = φ c := he
        have h3 : φ (h⁻¹ * c) = 1 := by rw [map_mul, map_inv, he', inv_mul_cancel]
        rcases (hker _).1 h3 with h4 | h4
        · left; rw [inv_mul_eq_one] at h4; rwa [← h4]
        · right
          have : c = h * t := by rw [← h4]; group
          rw [this, mul_assoc, sq, mul_one]; exact hh
      · have ht1 : φ t = 1 := (hker t).2 (Or.inr rfl)
        rintro (h | h)
        · exact ⟨⟨c, h⟩, rfl⟩
        · refine ⟨⟨c * t, h⟩, ?_⟩
          change φ (c * t) = φ c
          rw [map_mul, ht1, mul_one]
    · intro x y i j
      have := Fintype.ofFinite Ω
      by_contra hcon
      push Not at hcon
      have h1 : (Finset.univ : Finset Ω) ⊆ {x, y, i, j} := by
        intro z _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hx : z = x
        · exact Or.inl hx
        by_cases hy : z = y
        · exact Or.inr (Or.inl hy)
        by_cases hi : z = i
        · exact Or.inr (Or.inr (Or.inl hi))
        · exact Or.inr (Or.inr (Or.inr (hcon z hx hy hi)))
      have h2 := Finset.card_le_card h1
      have h3 : ({x, y, i, j} : Finset Ω).card ≤ 4 := Finset.card_le_four
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcΩ] at h2
      omega
  exact core D

theorem mem_zp {G : Type*} [Group G] {t : G} (ht : orderOf t = 2) (x : G) :
    x ∈ Subgroup.zpowers t ↔ x = 1 ∨ x = t := by
  have h2 : t ^ 2 = 1 := by rw [← ht]; exact pow_orderOf_eq_one t
  constructor
  · rintro ⟨k, rfl⟩
    simp only
    rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
    · left; rw [zpow_mul]; norm_cast; rw [h2, one_zpow]
    · right; rw [zpow_add, zpow_mul]; norm_cast; rw [h2, one_zpow, one_mul, pow_one]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

/-- The claim of the question holds for `n ≥ 7`. -/
theorem splits_large {n : ℕ} (hn : 7 ≤ n) : OMA.S_mo_223675_c2.SplitsAt n := by
  intro G _ _ t ht ⟨φ, hφ, hker⟩ ⟨H, hH, ⟨e⟩⟩
  have hsq : t * t = 1 := by rw [← pow_two, ← ht]; exact pow_orderOf_eq_one t
  have ht1 : t ≠ 1 := by rintro rfl; rw [orderOf_one] at ht; omega
  have htC : t ∈ Subgroup.centralizer {t} := by
    rw [Subgroup.mem_centralizer_iff]; rintro _ rfl; rfl
  have hker' : ∀ c, φ c = 1 ↔ c = 1 ∨ c = ⟨t, htC⟩ := by
    intro c
    rw [← MonoidHom.mem_ker, hker, Subgroup.mem_subgroupOf, mem_zp ht]
    constructor
    · rintro (h | h)
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    · rintro (h | h)
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val h)
  obtain ⟨L, hL1, hL2⟩ := pos (m := n - 2) (by omega) (⟨t, htC⟩ : Subgroup.centralizer {t})
    (fun h => ht1 (congrArg Subtype.val h)) (Subtype.ext hsq)
    (fun c => Subtype.ext (Subgroup.mem_centralizer_iff.1 c.2 t rfl)) φ hφ hker'
    (H.subgroupOf (Subgroup.centralizer {t})) ((Subgroup.subgroupOfEquivOfLe hH).trans e)
  refine ⟨L.map (Subgroup.centralizer {t}).subtype, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩; exact x.2
  · rw [eq_bot_iff]
    rintro x ⟨⟨y, hy, rfl⟩, hx⟩
    rcases (mem_zp ht _).1 hx with h | h
    · exact h
    · exfalso; apply hL1
      have : y = ⟨t, htC⟩ := Subtype.ext h
      rwa [← this]
  · apply le_antisymm
    · apply sup_le
      · rintro _ ⟨x, _, rfl⟩; exact x.2
      · rw [Subgroup.zpowers_le]; exact htC
    · intro x hx
      rcases hL2 ⟨x, hx⟩ with h | h
      · exact Subgroup.mem_sup_left ⟨_, h, rfl⟩
      · have h1 : x * t ∈ L.map (Subgroup.centralizer {t}).subtype := ⟨_, h, rfl⟩
        have h2 := Subgroup.mul_mem_sup h1 (Subgroup.mem_zpowers t)
        rwa [mul_assoc, hsq, mul_one] at h2

/-- For `n = 3` the centralizer is `⟨t⟩` itself. -/
theorem splits_three : OMA.S_mo_223675_c2.SplitsAt 3 := by
  intro G _ _ t ht ⟨φ, _, hker⟩ _
  refine ⟨⊥, bot_le, bot_inf_eq _, ?_⟩
  rw [bot_sup_eq]
  apply le_antisymm
  · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]; rintro _ rfl; rfl
  · intro x hx
    have h1 : (⟨x, hx⟩ : Subgroup.centralizer {t}) ∈ φ.ker := by
      rw [MonoidHom.mem_ker]; exact Subsingleton.elim (α := Perm (Fin 1)) _ _
    rw [hker] at h1; exact h1

/-- A central involution that is a square gives a counterexample. -/
theorem no_split {n : ℕ} {G : Type} [Group G] [Finite G] {t g : G} (ht : orderOf t = 2)
    (hg : g * g = t) (cen : ∀ x, t * x = x * t) (φ : G →* Perm (Fin (n - 2)))
    (hφ : Function.Surjective φ) (hker : ∀ x, φ x = 1 ↔ x = 1 ∨ x = t)
    (H : Subgroup G) (e : Nonempty (H ≃* Perm (Fin (n - 3)))) :
    ¬ OMA.S_mo_223675_c2.SplitsAt n := by
  intro h
  have hC : ∀ x, x ∈ Subgroup.centralizer {t} := by
    intro x; rw [Subgroup.mem_centralizer_iff]; rintro _ rfl; exact cen x
  have hsq : t * t = 1 := by rw [← pow_two, ← ht]; exact pow_orderOf_eq_one t
  have ht1 : t ≠ 1 := by rintro rfl; rw [orderOf_one] at ht; omega
  obtain ⟨L, _, hL1, hL2⟩ := h G t ht
    ⟨φ.comp (Subgroup.centralizer {t}).subtype,
      fun σ => by obtain ⟨x, hx⟩ := hφ σ; exact ⟨⟨x, hC x⟩, hx⟩,
      by
        ext x
        rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_zp ht]
        exact hker x⟩
    ⟨H, fun x _ => hC x, e⟩
  have : (Subgroup.zpowers t).Normal := by
    constructor
    intro x hx y
    have : y * x * y⁻¹ = x := by
      rcases (mem_zp ht x).1 hx with rfl | rfl
      · group
      · rw [← cen]; group
    rwa [this]
  have htL : t ∉ L := by
    intro hmem
    have : t ∈ L ⊓ Subgroup.zpowers t := ⟨hmem, Subgroup.mem_zpowers t⟩
    rw [hL1] at this
    exact ht1 (Subgroup.mem_bot.1 this)
  have hgm : g ∈ L ⊔ Subgroup.zpowers t := by rw [hL2]; exact hC g
  rw [Subgroup.mem_sup_of_normal_right] at hgm
  obtain ⟨y, hy, z, hz, hyz⟩ := hgm
  apply htL
  have h1 : y * y = t := by
    rcases (mem_zp ht z).1 hz with rfl | rfl
    · rw [mul_one] at hyz; rw [hyz, hg]
    · have : y = g * z := by rw [← hyz, mul_assoc, hsq, mul_one]
      rw [this]
      calc g * z * (g * z) = g * (z * g) * z := by group
        _ = g * g * (z * z) := by rw [cen]; group
        _ = z := by rw [hsq, mul_one, hg]
  rw [← h1]; exact L.mul_mem hy hy

/-! Counterexamples for `n = 4` and `n = 5`: pairs `(σ, x)` with `x` in the cyclic group of
units modulo 5 and `x ^ 2` equal to the sign of `σ`. -/

/-- The sign with values in the units modulo 5. -/
def sg (m : ℕ) : Perm (Fin m) →* (ZMod 5)ˣ :=
  (Units.map (Int.castRingHom (ZMod 5)).toMonoidHom).comp Perm.sign

/-- The fibre product of `S_m` and the cyclic group of order 4 over the sign. -/
def Fp (m : ℕ) : Subgroup (Perm (Fin m) × (ZMod 5)ˣ) :=
  ((sg m).comp (MonoidHom.fst _ _)).eqLocus ((powMonoidHom 2).comp (MonoidHom.snd _ _))

theorem mem_Fp {m : ℕ} (x : Perm (Fin m) × (ZMod 5)ˣ) : x ∈ Fp m ↔ sg m x.1 = x.2 ^ 2 := Iff.rfl

theorem u5 : ∀ x : (ZMod 5)ˣ, 1 = x ^ 2 ↔ x = 1 ∨ x = -1 := by decide

theorem fp_no {n : ℕ} (hn : 4 ≤ n)
    (hH : ∀ t : Fp (n - 2), orderOf t = 2 → t.1 = (1, -1) →
      ∃ H : Subgroup (Fp (n - 2)), Nonempty (H ≃* Perm (Fin (n - 3)))) :
    ¬ OMA.S_mo_223675_c2.SplitsAt n := by
  let a : Fin (n - 2) := ⟨0, by omega⟩
  let b : Fin (n - 2) := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  have hs : sg (n - 2) (swap a b) = -1 := by
    rw [sg, MonoidHom.comp_apply, Perm.sign_swap hab]; decide
  let g : Fp (n - 2) := ⟨(swap a b, ⟨2, 3, by decide, by decide⟩), by
    rw [mem_Fp]; simp only; rw [hs]; decide⟩
  let t : Fp (n - 2) := ⟨(1, -1), by rw [mem_Fp]; simp only [map_one]; decide⟩
  have hgt : g * g = t := by
    apply Subtype.ext
    apply Prod.ext
    · exact swap_mul_self a b
    · change (⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ) * ⟨2, 3, by decide, by decide⟩ = -1
      decide
  have ht : orderOf t = 2 := by
    apply orderOf_eq_prime
    · apply Subtype.ext
      apply Prod.ext
      · exact one_pow 2
      · change (-1 : (ZMod 5)ˣ) ^ 2 = 1; decide
    · intro h
      have h1 := congrArg (fun x : Fp (n - 2) => x.1.2) h
      change (-1 : (ZMod 5)ˣ) = 1 at h1
      revert h1; decide
  obtain ⟨H, e⟩ := hH t ht rfl
  refine no_split (t := t) (g := g) ht hgt ?_
    ((MonoidHom.fst _ _).comp (Fp (n - 2)).subtype) ?_ ?_ H e
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · change 1 * x.1.1 = x.1.1 * 1; rw [one_mul, mul_one]
    · exact mul_comm _ _
  · intro σ
    have h1 : ∃ y : (ZMod 5)ˣ, sg (n - 2) σ = y ^ 2 := by
      rcases Int.units_eq_one_or (Perm.sign σ) with h | h
      · exact ⟨1, by rw [sg, MonoidHom.comp_apply, h]; decide⟩
      · exact ⟨⟨2, 3, by decide, by decide⟩, by rw [sg, MonoidHom.comp_apply, h]; decide⟩
    obtain ⟨y, hy⟩ := h1
    exact ⟨⟨(σ, y), hy⟩, rfl⟩
  · rintro ⟨⟨σ, y⟩, hy⟩
    change σ = 1 ↔ _
    rw [mem_Fp] at hy
    simp only at hy
    constructor
    · rintro rfl
      rw [map_one, u5] at hy
      rcases hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · exact congrArg (fun x : Fp (n - 2) => x.1.1) h
      · exact congrArg (fun x : Fp (n - 2) => x.1.1) h

theorem no_four : ¬ OMA.S_mo_223675_c2.SplitsAt 4 := by
  apply fp_no (le_refl _)
  intro _ _ _
  have : Unique (Perm (Fin (4 - 3))) := inferInstanceAs (Unique (Perm (Fin 1)))
  exact ⟨⊥, ⟨MulEquiv.ofUnique⟩⟩

theorem no_five : ¬ OMA.S_mo_223675_c2.SplitsAt 5 := by
  apply fp_no (by norm_num)
  intro t ht _
  refine ⟨Subgroup.zpowers t, ⟨mulEquivOfPrimeCardEq (p := 2) ?_ ?_⟩⟩
  · rw [Nat.card_zpowers, ht]
  · rw [Nat.card_eq_fintype_card]; decide

/-! The counterexample `GL(2,3)` for `n = 6`. -/

abbrev M := Matrix (Fin 2) (Fin 2) (ZMod 3)

/-- Representatives of the four lines of the plane over the field with three elements. -/
def ln : Fin 4 → Fin 2 → ZMod 3 := ![![1, 0], ![0, 1], ![1, 1], ![1, 2]]

/-- `A` moves the four lines as `σ` does. -/
def Rl (A : M) (σ : Perm (Fin 4)) : Prop :=
  ∀ i, A.mulVec (ln i) = ln (σ i) ∨ A.mulVec (ln i) = -ln (σ i)

instance (A : M) (σ : Perm (Fin 4)) : Decidable (Rl A σ) := by unfold Rl; infer_instance

theorem ln_inj : ∀ i j, (ln i = ln j ∨ ln i = -ln j) → i = j := by decide

theorem Rl_exists : ∀ A : M, A.det ≠ 0 → ∃ σ, Rl A σ := by decide +kernel

theorem Rl_onto : ∀ σ : Perm (Fin 4), ∃ A : M, A.det ≠ 0 ∧ Rl A σ := by decide +kernel

theorem Rl_one : ∀ A : M, Rl A 1 → A = 1 ∨ A = -1 := by decide +kernel

theorem Rl_unique {A : M} {σ τ : Perm (Fin 4)} (h1 : Rl A σ) (h2 : Rl A τ) : σ = τ := by
  ext1 i
  apply ln_inj
  rcases h1 i with h | h <;> rcases h2 i with h' | h' <;> rw [h] at h'
  · exact Or.inl h'
  · exact Or.inr h'
  · right; rw [← h', neg_neg]
  · left; exact neg_injective h'

theorem Rl_mul {A B : M} {σ τ : Perm (Fin 4)} (h1 : Rl A σ) (h2 : Rl B τ) :
    Rl (A * B) (σ * τ) := by
  intro i
  rw [← Matrix.mulVec_mulVec, Perm.mul_apply]
  rcases h2 i with h | h <;> rw [h]
  · exact h1 (τ i)
  · rw [Matrix.mulVec_neg]
    rcases h1 (τ i) with h' | h' <;> rw [h']
    · exact Or.inr rfl
    · left; rw [neg_neg]

theorem det_ne (A : Mˣ) : (A : M).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero

/-- The action on the four lines. -/
noncomputable def lact : Mˣ →* Perm (Fin 4) :=
  MonoidHom.mk' (fun A => (Rl_exists A (det_ne A)).choose) (fun A B =>
    Rl_unique (Rl_exists _ (det_ne (A * B))).choose_spec
      (Rl_mul (Rl_exists _ (det_ne A)).choose_spec (Rl_exists _ (det_ne B)).choose_spec))

theorem lact_spec (A : Mˣ) : Rl A (lact A) := (Rl_exists _ (det_ne A)).choose_spec

/-- Permutations of three points as affine maps of the field with three elements. -/
def aff : Perm (Fin 3) →* M where
  toFun σ := !![(σ 1 : ZMod 3) - (σ 0 : ZMod 3), (σ 0 : ZMod 3); 0, 1]
  map_one' := by decide
  map_mul' := by decide +kernel

theorem aff_inj : Function.Injective aff := by
  have : ∀ σ τ : Perm (Fin 3), aff σ = aff τ → σ = τ := by decide +kernel
  exact fun σ τ => this σ τ

theorem no_six : ¬ OMA.S_mo_223675_c2.SplitsAt 6 := by
  have hj : ((!![0, 2; 1, 0] : M) * !![0, 1; 2, 0] = 1) := by decide
  have hj' : ((!![0, 1; 2, 0] : M) * !![0, 2; 1, 0] = 1) := by decide
  let g : Mˣ := ⟨!![0, 2; 1, 0], !![0, 1; 2, 0], hj, hj'⟩
  have hinj : Function.Injective aff.toHomUnits := by
    intro σ τ h
    exact aff_inj (congrArg Units.val h)
  refine no_split (n := 6) (G := Mˣ) (t := -1) (g := g) ?_ ?_ ?_ lact ?_ ?_
    aff.toHomUnits.range ⟨(MonoidHom.ofInjective hinj).symm⟩
  · apply orderOf_eq_prime
    · rw [neg_one_sq]
    · intro h
      have h1 := congrArg Units.val h
      change (-1 : M) = 1 at h1
      revert h1; decide
  · apply Units.ext
    change (!![0, 2; 1, 0] : M) * !![0, 2; 1, 0] = -1
    decide
  · intro x; rw [neg_one_mul, mul_neg_one]
  · intro σ
    obtain ⟨A, hA, h⟩ := Rl_onto σ
    obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hA)
    exact ⟨u, Rl_unique (lact_spec u) h⟩
  · intro x
    constructor
    · intro h
      have h1 := lact_spec x
      rw [h] at h1
      rcases Rl_one _ h1 with h2 | h2
      · exact Or.inl (Units.ext h2)
      · exact Or.inr (Units.ext h2)
    · rintro (rfl | rfl)
      · exact map_one _
      · apply Rl_unique (lact_spec _)
        change Rl (-1 : M) 1
        decide

end OMA.P_mo_223675_c2

theorem OMA.solution : type_of% @OMA.S_mo_223675_c2.main := by
  intro n hn
  constructor
  · intro h
    by_contra hcon
    have h1 : n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases h1 with rfl | rfl | rfl
    · exact OMA.P_mo_223675_c2.no_four h
    · exact OMA.P_mo_223675_c2.no_five h
    · exact OMA.P_mo_223675_c2.no_six h
  · rintro (rfl | h)
    · exact OMA.P_mo_223675_c2.splits_three
    · exact OMA.P_mo_223675_c2.splits_large h

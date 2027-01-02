import OMAStatements.S_mo_423420_c2
import Mathlib

namespace P423420
open OMA.S_mo_423420_c2

lemma mk_mul (a b c a' b' c' : ℤ) :
    (Heis.mk a b c) * (Heis.mk a' b' c') = Heis.mk (a + a') (b + b') (c + c' + a * b') := rfl
lemma one_eq : (1 : Heis) = ⟨0, 0, 0⟩ := rfl

lemma Xpow (n : ℤ) : X ^ n = ⟨n, 0, 0⟩ := by
  let g : Multiplicative ℤ →* Heis :=
    { toFun := fun n => ⟨n.toAdd, 0, 0⟩, map_one' := rfl
      map_mul' := fun m n => by rw [mk_mul]; simp }
  have := map_zpow g (.ofAdd 1) n
  simpa [g, X, ← ofAdd_zsmul] using this.symm

lemma Ypow (n : ℤ) : Y ^ n = ⟨0, n, 0⟩ := by
  let g : Multiplicative ℤ →* Heis :=
    { toFun := fun n => ⟨0, n.toAdd, 0⟩, map_one' := rfl
      map_mul' := fun m n => by rw [mk_mul]; simp }
  have := map_zpow g (.ofAdd 1) n
  simpa [g, Y, ← ofAdd_zsmul] using this.symm

def Z : Heis := ⟨0, 0, 1⟩

lemma Zpow (n : ℤ) : Z ^ n = ⟨0, 0, n⟩ := by
  let g : Multiplicative ℤ →* Heis :=
    { toFun := fun n => ⟨0, 0, n.toAdd⟩, map_one' := rfl
      map_mul' := fun m n => by rw [mk_mul]; simp }
  have := map_zpow g (.ofAdd 1) n
  simpa [g, Z, ← ofAdd_zsmul] using this.symm

lemma normal (g : Heis) : g = Y ^ g.b * X ^ g.a * Z ^ g.c := by
  obtain ⟨a, b, c⟩ := g
  rw [Xpow, Ypow, Zpow, mk_mul, mk_mul]; simp

lemma comm_XY : X * Y * X⁻¹ * Y⁻¹ = Z := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]; rfl

lemma mem_center (g : Heis) : g ∈ Subgroup.center Heis ↔ ∃ n : ℤ, g = Z ^ n := by
  obtain ⟨a, b, c⟩ := g
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have h1 := h X
    have h2 := h Y
    simp only [X, Y, mk_mul, Heis.mk.injEq] at h1 h2
    refine ⟨c, ?_⟩
    rw [Zpow]
    congr 1 <;> omega
  · rintro ⟨n, hn⟩ ⟨a', b', c'⟩
    rw [hn, Zpow, mk_mul, mk_mul]
    congr 1 <;> ring

variable {O : Type} [Group O]

lemma swap {A B C : O} (hC : ∀ D, D * C = C * D) (h : A * B = C * (B * A)) (m n : ℤ) :
    A ^ m * B ^ n = C ^ (m * n) * (B ^ n * A ^ m) := by
  have h1 : A * B ^ n * A⁻¹ = C ^ n * B ^ n := by
    rw [← conj_zpow, show A * B * A⁻¹ = C * B by rw [h]; group]
    exact (Commute.mul_zpow (show Commute C B from (hC B).symm) n)
  have hCn : ∀ (k : ℤ) D, Commute (C ^ k) D := fun k D => (show Commute C D from (hC D).symm).zpow_left k
  have h2 : (B ^ n)⁻¹ * A * B ^ n = C ^ n * A := by
    have h3 : A * B ^ n = C ^ n * B ^ n * A := by rw [← h1]; group
    rw [mul_assoc, h3, mul_assoc, ← mul_assoc, ((hCn n _).eq).symm, mul_assoc, inv_mul_cancel_left]
  have h4 : (B ^ n)⁻¹ * A ^ m * B ^ n = C ^ (m * n) * A ^ m := by
    have := conj_zpow (i := m) (a := (B ^ n)⁻¹) (b := A)
    rw [inv_inv] at this
    rw [← this, h2, (hCn n A).mul_zpow, ← zpow_mul, mul_comm n m]
  have h5 : A ^ m * B ^ n = B ^ n * (C ^ (m * n) * A ^ m) := by rw [← h4]; group
  rw [h5, ← mul_assoc, ← (hCn _ _).eq, mul_assoc]

lemma exist {A B C : O} (hC : ∀ D, D * C = C * D) (h : A * B * A⁻¹ * B⁻¹ = C) :
    ∃ f : Heis →* O, f X = A ∧ f Y = B := by
  have h' : A * B = C * (B * A) := by rw [← h]; group
  have hCn : ∀ (k : ℤ) D, Commute (C ^ k) D := fun k D => (show Commute C D from (hC D).symm).zpow_left k
  refine ⟨MonoidHom.mk' (fun g => C ^ g.c * (B ^ g.b * A ^ g.a)) ?_, ?_, ?_⟩
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩
    rw [mk_mul]
    simp only
    calc C ^ (c + c' + a * b') * (B ^ (b + b') * A ^ (a + a'))
        = C ^ c * C ^ c' * (C ^ (a * b') * B ^ b) * B ^ b' * A ^ a * A ^ a' := by
          simp only [zpow_add, mul_assoc]
      _ = C ^ c * C ^ c' * B ^ b * (C ^ (a * b') * (B ^ b' * A ^ a)) * A ^ a' := by
          rw [(hCn (a * b') (B ^ b)).eq]; simp only [mul_assoc]
      _ = C ^ c * (C ^ c' * (B ^ b * A ^ a)) * B ^ b' * A ^ a' := by
          rw [← swap hC h']; simp only [mul_assoc]
      _ = _ := by rw [(hCn c' _).eq]; simp only [mul_assoc]
  · simp [X]
  · simp [Y]

lemma f_comm (f : Heis →* O) : f X * f Y * (f X)⁻¹ * (f Y)⁻¹ = f Z := by
  rw [← comm_XY]; simp

lemma uniq (f f' : Heis →* O) (hX : f X = f' X) (hY : f Y = f' Y) : f = f' := by
  ext g
  have hZ : f Z = f' Z := by rw [← f_comm, ← f_comm, hX, hY]
  rw [normal g]; simp [hX, hY, hZ]

lemma image_center (f : Heis →* O) : f '' (Subgroup.center Heis : Set Heis) = {w | ∃ n : ℤ, w = f Z ^ n} := by
  ext w
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨n, rfl⟩ := (mem_center g).1 hg
    exact ⟨n, map_zpow _ _ _⟩
  · rintro ⟨n, rfl⟩
    exact ⟨Z ^ n, (mem_center _).2 ⟨n, rfl⟩, map_zpow _ _ _⟩

lemma phi_zpow (φ : Multiplicative ℝ →* O) (a : ℝ) (n : ℤ) : φ (.ofAdd (n * a)) = φ (.ofAdd a) ^ n := by
  rw [← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul]

lemma inj_of (f : Heis →* O) (h : ∀ n : ℤ, f Z ^ n = 1 → n = 0) : Function.Injective f := by
  rw [injective_iff_map_eq_one]
  rintro ⟨a, b, c⟩ hg
  have ha : a = 0 := by
    apply h
    have e : Z ^ a = ⟨a, b, c⟩ * Y * (⟨a, b, c⟩)⁻¹ * Y⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq, Zpow, Y, mk_mul, mk_mul, mk_mul]
      congr 1 <;> ring
    rw [← map_zpow, e]; simp [hg]
  have hb : b = 0 := by
    apply h
    have e : Z ^ b = X * ⟨a, b, c⟩ * X⁻¹ * (⟨a, b, c⟩)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq, Zpow, X, mk_mul, mk_mul, mk_mul]
      congr 1 <;> ring
    rw [← map_zpow, e]; simp [hg]
  subst ha hb
  have hc : c = 0 := by apply h; rw [← map_zpow, Zpow, hg]
  subst hc; rfl

lemma crit (φ : Multiplicative ℝ →* O) (a : ℝ) (ha : ∀ n : ℤ, φ (.ofAdd (n * a)) = 1 → n = 0) (f : Heis →* O) :
    (Function.Injective f ∧
        (f '' (Subgroup.center Heis : Set Heis) = {w | ∃ n : ℤ, w = φ (.ofAdd (n * a))})) ↔
      (f X * f Y * (f X)⁻¹ * (f Y)⁻¹ = φ (.ofAdd a) ∨ f X * f Y * (f X)⁻¹ * (f Y)⁻¹ = φ (.ofAdd (-a))) := by
  have hn : φ (.ofAdd (-a)) = (φ (.ofAdd a))⁻¹ := by rw [ofAdd_neg, map_inv]
  simp_rw [phi_zpow] at ha ⊢
  rw [f_comm, image_center, hn]
  constructor
  · rintro ⟨-, hi⟩
    obtain ⟨n, h1⟩ : f Z ∈ {w | ∃ n : ℤ, w = φ (.ofAdd a) ^ n} := by rw [← hi]; exact ⟨1, by simp⟩
    obtain ⟨m, h2⟩ : φ (.ofAdd a) ∈ {w | ∃ n : ℤ, w = f Z ^ n} := by rw [hi]; exact ⟨1, by simp⟩
    have h3 : n * m = 1 := by
      have := ha (n * m - 1) (by rw [zpow_sub, zpow_mul, ← h1, ← h2]; simp)
      omega
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h3 with h | h
    · left; rw [h1, h]; simp
    · right; rw [h1, h]; simp
  · rintro (h | h) <;> rw [h]
    · exact ⟨inj_of f (by rw [h]; exact ha), rfl⟩
    · refine ⟨inj_of f fun n hh => ?_, ?_⟩
      · rw [h, inv_zpow, ← zpow_neg] at hh
        have := ha _ hh; omega
      · ext w
        constructor
        · rintro ⟨n, rfl⟩; exact ⟨-n, by simp⟩
        · rintro ⟨n, rfl⟩; exact ⟨-n, by simp⟩

end P423420

open P423420 OMA.S_mo_423420_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_423420_c2.main := by
  intro O _ φ a hc ha
  refine ⟨fun b A B h => ?_, crit φ a ha, fun f h1 h2 r s => ?_⟩
  · obtain ⟨f, hX, hY⟩ := exist (hc b) h
    exact ⟨f, ⟨hX, hY⟩, fun f' ⟨hX', hY'⟩ => uniq _ _ (hX'.trans hX.symm) (hY'.trans hY.symm)⟩
  · have hf := (crit φ a ha f).1 ⟨h1, h2⟩
    have e : (f X * φ (.ofAdd r)) * (f Y * φ (.ofAdd s)) * (f X * φ (.ofAdd r))⁻¹ * (f Y * φ (.ofAdd s))⁻¹ =
        f X * f Y * (f X)⁻¹ * (f Y)⁻¹ := by
      have c1 : ∀ D, Commute D (φ (.ofAdd r)) := fun D => hc r D
      have c2 : ∀ D, Commute D (φ (.ofAdd s)) := fun D => hc s D
      rw [mul_inv_rev, mul_inv_rev]
      generalize φ (.ofAdd r) = p at *
      generalize φ (.ofAdd s) = q at *
      generalize f X = A
      generalize f Y = B
      calc A * p * (B * q) * (p⁻¹ * A⁻¹) * (q⁻¹ * B⁻¹)
          = A * (p * (B * q)) * p⁻¹ * A⁻¹ * q⁻¹ * B⁻¹ := by simp only [mul_assoc]
        _ = A * B * q * A⁻¹ * q⁻¹ * B⁻¹ := by rw [← (c1 (B * q)).eq]; group
        _ = A * B * (q * A⁻¹) * q⁻¹ * B⁻¹ := by simp only [mul_assoc]
        _ = _ := by rw [← (c2 A⁻¹).eq]; group
    have ex : ∃ f' : Heis →* O, f' X = f X * φ (.ofAdd r) ∧ f' Y = f Y * φ (.ofAdd s) := by
      rcases hf with h | h
      · exact exist (hc a) (e.trans h)
      · exact exist (hc (-a)) (e.trans h)
    obtain ⟨f', hX, hY⟩ := ex
    have := (crit φ a ha f').2 (by rw [hX, hY, e]; exact hf)
    exact ⟨f', hX, hY, this.1, this.2⟩

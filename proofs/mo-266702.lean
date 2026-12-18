import OMAStatements.S_mo_266702

namespace OMA.S_mo_266702_Proof

open OMA.S_mo_266702

section FieldHelpers

variable {L : Type*} [Field L]

private lemma field_inv_mul_cancel {a : L} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, mul_inv_cancel₀ ha]

private lemma field_one_ne_zero : (1 : L) ≠ 0 := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne L
  apply hxy
  calc x = x * 1 := (mul_one x).symm
    _ = x * 0 := by rw [h]
    _ = 0 := mul_zero x
    _ = y * 0 := (mul_zero y).symm
    _ = y * 1 := by rw [h]
    _ = y := mul_one y

private lemma field_eq_neg_of_add_eq_zero_right {x y : L} (h : x + y = 0) : y = -x := by
  have h1 : -x + (x + y) = -x + 0 := by rw [h]
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h1
  exact h1

private lemma field_eq_neg_of_add_eq_zero_left {x y : L} (h : x + y = 0) : x = -y := by
  rw [add_comm] at h
  exact field_eq_neg_of_add_eq_zero_right h

private lemma field_sub_ne_zero {x y : L} (h : x ≠ y) : x - y ≠ 0 := by
  intro h0
  apply h
  have h1 : (x - y) + y = 0 + y := by rw [h0]
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at h1
  exact h1

private lemma field_neg_sub (x y : L) : -(x - y) = y - x := by
  symm
  apply field_eq_neg_of_add_eq_zero_left
  rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-x), neg_add_cancel, zero_add,
    add_neg_cancel]

private lemma field_eq_add_of_sub_eq {x y z : L} (h : x - y = z) : x = y + z := by
  have h1 : (x - y) + y = z + y := by rw [h]
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, add_comm] at h1
  exact h1

private lemma field_mul_left_cancel {a x y : L} (ha : a ≠ 0) (h : a * x = a * y) : x = y := by
  have h1 : a⁻¹ * (a * x) = a⁻¹ * (a * y) := by rw [h]
  rw [← mul_assoc, ← mul_assoc, field_inv_mul_cancel ha, one_mul, one_mul] at h1
  exact h1

private lemma field_inv_neg {a : L} (ha : a ≠ 0) : (-a)⁻¹ = -a⁻¹ := by
  have hna : -a ≠ 0 := by
    intro h0
    apply ha
    have : -a + a = 0 + a := by rw [h0]
    rw [neg_add_cancel, zero_add] at this
    exact this.symm
  have h1 : (-a) * (-a)⁻¹ = 1 := mul_inv_cancel₀ hna
  have h2 : (-a) * (-a⁻¹) = 1 := by rw [neg_mul_neg, mul_inv_cancel₀ ha]
  exact field_mul_left_cancel hna (h1.trans h2.symm)

private lemma phi_zero {φ : L → L} (hadd : ∀ x y, φ (x + y) = φ x + φ y) : φ 0 = 0 := by
  have h := hadd 0 0
  rw [add_zero] at h
  have h2 : φ 0 + φ 0 + (-φ 0) = φ 0 + (-φ 0) := by rw [← h]
  rw [add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

private lemma phi_neg {φ : L → L} (hadd : ∀ x y, φ (x + y) = φ x + φ y) (x : L) :
    φ (-x) = -φ x := by
  have h := hadd x (-x)
  rw [add_neg_cancel, phi_zero hadd] at h
  exact field_eq_neg_of_add_eq_zero_right h.symm

private lemma phi_sub {φ : L → L} (hadd : ∀ x y, φ (x + y) = φ x + φ y) (x y : L) :
    φ (x - y) = φ x - φ y := by
  rw [sub_eq_add_neg, hadd, phi_neg hadd, ← sub_eq_add_neg]

private lemma phi_one {φ : L → L} (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hmul : ∀ x y, φ (x * y) = φ x * φ y) (hinv : ∀ x, φ (φ x) = x) : φ 1 = 1 := by
  have hne : φ 1 ≠ 0 := by
    intro h0
    have h1 : φ (φ 1) = 0 := by rw [h0, phi_zero hadd]
    rw [hinv] at h1
    exact field_one_ne_zero h1
  have hsq : φ 1 * φ 1 = φ 1 := by rw [← hmul, mul_one]
  have h2 : φ 1 * φ 1 = φ 1 * 1 := by rw [mul_one]; exact hsq
  exact field_mul_left_cancel hne h2

private lemma phi_inv {φ : L → L} (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hmul : ∀ x y, φ (x * y) = φ x * φ y) (hinv : ∀ x, φ (φ x) = x) {x : L} (hx : x ≠ 0) :
    φ x⁻¹ = (φ x)⁻¹ := by
  have hne : φ x ≠ 0 := by
    intro h0
    have h1 : φ (φ x) = 0 := by rw [h0, phi_zero hadd]
    rw [hinv] at h1
    exact hx h1
  have h1 : φ x * φ x⁻¹ = 1 := by
    rw [← hmul, mul_inv_cancel₀ hx, phi_one hadd hmul hinv]
  have h2 : φ x * φ x⁻¹ = φ x * (φ x)⁻¹ := by
    rw [h1, mul_inv_cancel₀ hne]
  exact field_mul_left_cancel hne h2

private lemma part1 (L : Type*) [Field L] (φ : L → L)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hmul : ∀ x y, φ (x * y) = φ x * φ y)
    (hinv : ∀ x, φ (φ x) = x)
    (hnontriv : ∃ w : L, φ w ≠ w)
    (a b : L)
    (hF : ∀ x, a * φ (a * φ x + b) + b = x) :
    (a * φ a = 1 ∧ a * φ b + b = 0) ∧
    (∃ u v : L, u ≠ 0 ∧
      (∀ y, u * φ y + u * v = a * φ (u * y + u * v) + b) ∧
      ∃ ψ : {y : L // φ y = y} → {x : L // a * φ x + b = x},
        Function.Injective ψ ∧ Function.Surjective ψ) := by
  have h0 : φ 0 = 0 := phi_zero hadd
  have h1 : φ 1 = 1 := phi_one hadd hmul hinv
  have hcoc_b : a * φ b + b = 0 := by
    have := hF 0
    rw [h0, mul_zero, zero_add] at this
    exact this
  have hcoc_a : a * φ a = 1 := by
    have := hF 1
    rw [h1, mul_one, hadd, mul_add, add_assoc, hcoc_b, add_zero] at this
    exact this
  refine ⟨⟨hcoc_a, hcoc_b⟩, ?_⟩
  rcases hnontriv with ⟨w, hw⟩
  have hu_ex : ∃ u : L, u ≠ 0 ∧ a * φ u = u := by
    by_cases ha : a = -1
    · refine ⟨w - φ w, field_sub_ne_zero hw.symm, ?_⟩
      rw [ha, phi_sub hadd, hinv]
      rw [neg_one_mul, field_neg_sub]
    · refine ⟨1 + a, ?_, ?_⟩
      · intro h
        apply ha
        exact field_eq_neg_of_add_eq_zero_right h
      · rw [hadd, h1, mul_add, mul_one, hcoc_a, add_comm]
  rcases hu_ex with ⟨u, hu0, hu_eq⟩
  have hφu0 : φ u ≠ 0 := by
    intro h
    rw [h, mul_zero] at hu_eq
    exact hu0 hu_eq.symm
  let c : L := u⁻¹ * b
  have hc_eq : φ c = -c := by
    have ha_eq : a = u * (φ u)⁻¹ := by
      calc a = a * (φ u * (φ u)⁻¹) := by rw [mul_inv_cancel₀ hφu0, mul_one]
        _ = (a * φ u) * (φ u)⁻¹ := by rw [mul_assoc]
        _ = u * (φ u)⁻¹ := by rw [hu_eq]
    have hmul_b : u⁻¹ * (a * φ b + b) = 0 := by rw [hcoc_b, mul_zero]
    rw [mul_add, ha_eq, ← mul_assoc, ← mul_assoc, field_inv_mul_cancel hu0, one_mul] at hmul_b
    have hφc : φ c = (φ u)⁻¹ * φ b := by
      dsimp [c]
      rw [hmul, phi_inv hadd hmul hinv hu0]
    rw [← hφc] at hmul_b
    exact field_eq_neg_of_add_eq_zero_left hmul_b
  let d : L := w - φ w
  have hd0 : d ≠ 0 := field_sub_ne_zero hw.symm
  have hd_eq : φ d = -d := by
    dsimp [d]
    rw [phi_sub hadd, hinv, field_neg_sub]
  let v : L := c * d⁻¹ * w
  have hv_eq : v - φ v = c := by
    have hφd_inv : φ d⁻¹ = -d⁻¹ := by
      rw [phi_inv hadd hmul hinv hd0, hd_eq, field_inv_neg hd0]
    have hφv : φ v = c * d⁻¹ * φ w := by
      dsimp [v]
      rw [hmul, hmul, hc_eq, hφd_inv, neg_mul_neg]
    rw [hφv]
    calc c * d⁻¹ * w - c * d⁻¹ * φ w
        = c * d⁻¹ * (w - φ w) := by rw [mul_sub]
      _ = c * (d⁻¹ * d) := by rw [mul_assoc]
      _ = c := by rw [field_inv_mul_cancel hd0, mul_one]
  have hconj : ∀ y : L, u * φ y + u * v = a * φ (u * y + u * v) + b := by
    intro y
    have huv : u * v - u * φ v = b := by
      rw [← mul_sub, hv_eq]
      dsimp [c]
      rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
    have huv' : u * v = u * φ v + b := field_eq_add_of_sub_eq huv
    calc u * φ y + u * v
        = u * φ y + (u * φ v + b) := by rw [huv']
      _ = (a * φ u) * φ y + (a * φ u) * φ v + b := by rw [hu_eq, add_assoc]
      _ = a * (φ u * φ y + φ u * φ v) + b := by rw [mul_assoc, mul_assoc, ← mul_add]
      _ = a * φ (u * y + u * v) + b := by rw [← hmul, ← hmul, ← hadd]
  refine ⟨u, v, hu0, hconj, ?_⟩
  let ψ : {y : L // φ y = y} → {x : L // a * φ x + b = x} :=
    fun y => ⟨u * y.1 + u * v, by rw [← hconj y.1, y.2]⟩
  refine ⟨ψ, ?_, ?_⟩
  · intro y1 y2 h
    have hval : u * y1.1 + u * v = u * y2.1 + u * v := congrArg Subtype.val h
    have hmul_eq : u * y1.1 = u * y2.1 := add_right_cancel hval
    exact Subtype.ext (field_mul_left_cancel hu0 hmul_eq)
  · intro x
    let y : L := u⁻¹ * x.1 - v
    have hxy : u * y + u * v = x.1 := by
      dsimp [y]
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul, sub_add_cancel]
    have hφy : φ y = y := by
      have h1' : u * φ y + u * v = u * y + u * v := by
        rw [hconj y, hxy, x.2]
      exact field_mul_left_cancel hu0 (add_right_cancel h1')
    refine ⟨⟨y, hφy⟩, Subtype.ext hxy⟩

private def snocVec {α : Type*} {n : ℕ} (x : Fin n → α) (z : α) (i : Fin (n + 1)) : α :=
  if h : i.val < n then x ⟨i.val, h⟩ else z

private lemma snocVec_castSucc {α : Type*} {n : ℕ} (x : Fin n → α) (z : α) (j : Fin n) :
    snocVec x z j.castSucc = x j := by
  dsimp [snocVec]
  rw [if_pos j.isLt]

private lemma snocVec_last {α : Type*} {n : ℕ} (x : Fin n → α) (z : α) :
    snocVec x z (Fin.last n) = z := by
  dsimp [snocVec]
  rw [dif_neg (Nat.lt_irrefl n)]

private lemma part2 (L : Type*) [Field L] (φ : L → L)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hmul : ∀ x y, φ (x * y) = φ x * φ y)
    (hinv : ∀ x, φ (φ x) = x)
    (hnontriv : ∃ w : L, φ w ≠ w) :
    ∀ (n : ℕ) (a : Fin n → L) (f : (i : Fin n) → (Fin n → L) → L),
      (∀ (i : Fin n) (x y : Fin n → L),
        (∀ j : Fin n, j.val < i.val → x j = y j) → f i x = f i y) →
      (∀ x : Fin n → L, triFrob φ a f (triFrob φ a f x) = x) →
      ∃ Ψ : (Fin n → {y : L // φ y = y}) → {x : Fin n → L // triFrob φ a f x = x},
        Function.Injective Ψ ∧ Function.Surjective Ψ := by
  intro n
  induction n with
  | zero =>
    intro a f _ _
    refine ⟨fun _ => ⟨Fin.elim0, funext fun i => i.elim0⟩, ?_, ?_⟩
    · intro y1 y2 _
      exact funext fun i => i.elim0
    · intro x
      refine ⟨Fin.elim0, Subtype.ext (funext fun i => i.elim0)⟩
  | succ n ih =>
    intro a f htri hF
    let a' : Fin n → L := fun i => a i.castSucc
    let f' : (i : Fin n) → (Fin n → L) → L := fun i x' => f i.castSucc (snocVec x' 0)
    have htri' : ∀ (i : Fin n) (x' y' : Fin n → L),
        (∀ j : Fin n, j.val < i.val → x' j = y' j) → f' i x' = f' i y' := by
      intro i x' y' hxy
      apply htri i.castSucc
      intro j hj
      have hj_lt : j.val < n := Nat.lt_trans hj i.isLt
      dsimp [snocVec]
      rw [dif_pos hj_lt, dif_pos hj_lt]
      exact hxy ⟨j.val, hj_lt⟩ hj
    have hproj : ∀ (x : Fin (n + 1) → L) (i : Fin n),
        triFrob φ a f x i.castSucc = triFrob φ a' f' (fun j => x j.castSucc) i := by
      intro x i
      dsimp [triFrob, a', f']
      congr 1
      apply htri i.castSucc
      intro j hj
      have hj_lt : j.val < n := Nat.lt_trans hj i.isLt
      dsimp [snocVec]
      rw [if_pos hj_lt]
    have hF' : ∀ x' : Fin n → L, triFrob φ a' f' (triFrob φ a' f' x') = x' := by
      intro x'
      funext i
      have h1 := congrFun (hF (snocVec x' 0)) i.castSucc
      rw [hproj] at h1
      have h2 : (fun j : Fin n => triFrob φ a f (snocVec x' 0) j.castSucc) =
          triFrob φ a' f' x' := by
        funext j
        rw [hproj]
        have h3 : (fun k : Fin n => snocVec x' 0 k.castSucc) = x' := by
          funext k; exact snocVec_castSucc x' 0 k
        rw [h3]
      rw [h2, snocVec_castSucc] at h1
      exact h1
    obtain ⟨Ψ', hΨ'_inj, hΨ'_surj⟩ := ih a' f' htri' hF'
    have hfiber : ∀ x' : {x' : Fin n → L // triFrob φ a' f' x' = x'},
        ∃ ψ : {y : L // φ y = y} →
          {z : L // a (Fin.last n) * φ z + f (Fin.last n) (snocVec x'.1 0) = z},
          Function.Injective ψ ∧ Function.Surjective ψ := by
      intro x'
      have h1d : ∀ z : L,
          a (Fin.last n) * φ (a (Fin.last n) * φ z + f (Fin.last n) (snocVec x'.1 0)) +
            f (Fin.last n) (snocVec x'.1 0) = z := by
        intro z
        have hstep : triFrob φ a f (snocVec x'.1 z) =
            snocVec x'.1 (a (Fin.last n) * φ z + f (Fin.last n) (snocVec x'.1 0)) := by
          funext i
          by_cases hi : i.val < n
          · let j : Fin n := ⟨i.val, hi⟩
            have hij : i = j.castSucc := Fin.ext rfl
            rw [hij, hproj, snocVec_castSucc]
            have h3 : (fun k : Fin n => snocVec x'.1 z k.castSucc) = x'.1 := by
              funext k; exact snocVec_castSucc x'.1 z k
            rw [h3, x'.2]
          · have hil : i = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
            rw [hil, snocVec_last]
            dsimp [triFrob]
            rw [snocVec_last]
            congr 1
            apply htri (Fin.last n)
            intro j hj
            have hj' : j.val < n := hj
            dsimp [snocVec]
            rw [dif_pos hj', dif_pos hj']
        have h2 := congrFun (hF (snocVec x'.1 z)) (Fin.last n)
        rw [hstep, snocVec_last] at h2
        dsimp [triFrob] at h2
        rw [snocVec_last] at h2
        have hf_eq : f (Fin.last n)
            (snocVec x'.1 (a (Fin.last n) * φ z + f (Fin.last n) (snocVec x'.1 0))) =
            f (Fin.last n) (snocVec x'.1 0) := by
          apply htri (Fin.last n)
          intro j hj
          have hj' : j.val < n := hj
          dsimp [snocVec]
          rw [dif_pos hj', dif_pos hj']
        rw [hf_eq] at h2
        exact h2
      obtain ⟨_, _, _, _, _, ψ, hψ_inj, hψ_surj⟩ :=
        part1 L φ hadd hmul hinv hnontriv (a (Fin.last n)) (f (Fin.last n) (snocVec x'.1 0)) h1d
      exact ⟨ψ, hψ_inj, hψ_surj⟩
    let ψ := fun x' => Classical.choose (hfiber x')
    have hψ_inj : ∀ x', Function.Injective (ψ x') := fun x' => (Classical.choose_spec (hfiber x')).1
    have hψ_surj : ∀ x', Function.Surjective (ψ x') := fun x' => (Classical.choose_spec (hfiber x')).2
    let Ψ : (Fin (n + 1) → {y : L // φ y = y}) → {x : Fin (n + 1) → L // triFrob φ a f x = x} :=
      fun y =>
        let x' := Ψ' (fun j => y j.castSucc)
        let z := ψ x' (y (Fin.last n))
        ⟨snocVec x'.1 z.1, by
          funext i
          by_cases hi : i.val < n
          · let j : Fin n := ⟨i.val, hi⟩
            have hij : i = j.castSucc := Fin.ext rfl
            rw [hij, hproj, snocVec_castSucc]
            have h3 : (fun k : Fin n => snocVec x'.1 z.1 k.castSucc) = x'.1 := by
              funext k; exact snocVec_castSucc x'.1 z.1 k
            rw [h3, x'.2]
          · have hil : i = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
            rw [hil, snocVec_last]
            dsimp [triFrob]
            rw [snocVec_last]
            have hf_eq : f (Fin.last n) (snocVec x'.1 z.1) = f (Fin.last n) (snocVec x'.1 0) := by
              apply htri (Fin.last n)
              intro j hj
              have hj' : j.val < n := hj
              dsimp [snocVec]
              rw [dif_pos hj', dif_pos hj']
            rw [hf_eq]
            exact z.2⟩
    refine ⟨Ψ, ?_, ?_⟩
    · intro y1 y2 h
      have hval : (Ψ y1).1 = (Ψ y2).1 := congrArg Subtype.val h
      have hx'_eq : (Ψ' (fun j => y1 j.castSucc)) = (Ψ' (fun j => y2 j.castSucc)) := by
        apply Subtype.ext
        funext j
        have := congrFun hval j.castSucc
        dsimp [Ψ] at this
        rw [snocVec_castSucc, snocVec_castSucc] at this
        exact this
      have hy'_eq : (fun j : Fin n => y1 j.castSucc) = (fun j : Fin n => y2 j.castSucc) :=
        hΨ'_inj hx'_eq
      have hz_eq : (ψ (Ψ' (fun j => y1 j.castSucc)) (y1 (Fin.last n))).1 =
          (ψ (Ψ' (fun j => y1 j.castSucc)) (y2 (Fin.last n))).1 := by
        have := congrFun hval (Fin.last n)
        dsimp [Ψ] at this
        rw [snocVec_last, snocVec_last, ← hx'_eq] at this
        exact this
      have hyl_eq : y1 (Fin.last n) = y2 (Fin.last n) :=
        hψ_inj _ (Subtype.ext hz_eq)
      funext i
      by_cases hi : i.val < n
      · let j : Fin n := ⟨i.val, hi⟩
        have hij : i = j.castSucc := Fin.ext rfl
        rw [hij]
        exact congrFun hy'_eq j
      · have hil : i = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
        rw [hil]
        exact hyl_eq
    · intro x
      let x'_val : Fin n → L := fun j => x.1 j.castSucc
      have hx'_fix : triFrob φ a' f' x'_val = x'_val := by
        funext j
        have h1 := congrFun x.2 j.castSucc
        rw [hproj] at h1
        exact h1
      let x' : {x' : Fin n → L // triFrob φ a' f' x' = x'} := ⟨x'_val, hx'_fix⟩
      obtain ⟨y', hy'⟩ := hΨ'_surj x'
      have hz_fix : a (Fin.last n) * φ (x.1 (Fin.last n)) +
          f (Fin.last n) (snocVec x'.1 0) = x.1 (Fin.last n) := by
        have h1 := congrFun x.2 (Fin.last n)
        dsimp [triFrob] at h1
        have hf_eq : f (Fin.last n) x.1 = f (Fin.last n) (snocVec x'.1 0) := by
          apply htri (Fin.last n)
          intro j hj
          have hj' : j.val < n := hj
          dsimp [snocVec, x', x'_val]
          rw [if_pos hj']
        rw [← hf_eq]
        exact h1
      obtain ⟨yl, hyl⟩ := hψ_surj x' ⟨x.1 (Fin.last n), hz_fix⟩
      refine ⟨snocVec y' yl, Subtype.ext ?_⟩
      funext i
      dsimp [Ψ]
      have hy'_fn : (fun j : Fin n => snocVec y' yl j.castSucc) = y' := by
        funext j; exact snocVec_castSucc y' yl j
      by_cases hi : i.val < n
      · let j : Fin n := ⟨i.val, hi⟩
        have hij : i = j.castSucc := Fin.ext rfl
        rw [hij, snocVec_castSucc, hy'_fn, hy']
      · have hil : i = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
        rw [hil, snocVec_last]
        have hyl' : (ψ (Ψ' (fun j => snocVec y' yl j.castSucc)) (snocVec y' yl (Fin.last n))).1 =
            x.1 (Fin.last n) := by
          rw [hy'_fn, hy', snocVec_last, hyl]
        exact hyl'

private def f4Witness : Fin 2 × Fin 2 → {p : Fin 4 × Fin 4 // f4F1 p.1 = p.1 ∧ f4F2 p.1 p.2 = p.2}
  | (0, 0) => ⟨(1, 1), by decide⟩
  | (0, 1) => ⟨(1, 3), by decide⟩
  | (1, 0) => ⟨(2, 1), by decide⟩
  | (1, 1) => ⟨(2, 3), by decide⟩

private lemma part3 :
    (∀ x y : Fin 4, f4Frob (f4Add x y) = f4Add (f4Frob x) (f4Frob y) ∧
                     f4Frob (f4Mul x y) = f4Mul (f4Frob x) (f4Frob y)) ∧
     (∀ x : Fin 4, f4Frob (f4Frob x) = x) ∧
     (∀ x : Fin 4, f4Frob x = x ↔ x = 0 ∨ x = 1) ∧
     (∀ c d : Fin 4, ∃ x : Fin 4, f4NonLin x ≠ f4Add (f4Mul c x) d) ∧
     (∀ c d : Fin 4, ∃ x : Fin 4, f4NonLin x ≠ f4Add (f4Mul c (f4Frob x)) d) ∧
     (∀ x y : Fin 4, f4F1 (f4F1 x) = x ∧ f4F2 (f4F1 x) (f4F2 x y) = y) ∧
     (∃ x y : Fin 4, f4F1 x ≠ f4Frob x ∨ f4F2 x y ≠ f4Frob y) ∧
     ∃ e : Fin 2 × Fin 2 → {p : Fin 4 × Fin 4 // f4F1 p.1 = p.1 ∧ f4F2 p.1 p.2 = p.2},
       Function.Injective e ∧ Function.Surjective e := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  refine ⟨f4Witness, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    have hval := congrArg Subtype.val h
    match a, b, c, d with
    | 0, 0, 0, 0 => rfl
    | 0, 1, 0, 1 => rfl
    | 1, 0, 1, 0 => rfl
    | 1, 1, 1, 1 => rfl
    | 0, 0, 0, 1 | 0, 0, 1, 0 | 0, 0, 1, 1
    | 0, 1, 0, 0 | 0, 1, 1, 0 | 0, 1, 1, 1
    | 1, 0, 0, 0 | 1, 0, 0, 1 | 1, 0, 1, 1
    | 1, 1, 0, 0 | 1, 1, 0, 1 | 1, 1, 1, 0 =>
      simp [f4Witness] at hval
  · rintro ⟨⟨x, y⟩, hx, hy⟩
    have hcases : (x, y) = (1, 1) ∨ (x, y) = (1, 3) ∨ (x, y) = (2, 1) ∨ (x, y) = (2, 3) := by
      have hall : ∀ a b : Fin 4, f4F1 a = a ∧ f4F2 a b = b →
          (a, b) = (1, 1) ∨ (a, b) = (1, 3) ∨ (a, b) = (2, 1) ∨ (a, b) = (2, 3) := by decide
      exact hall x y ⟨hx, hy⟩
    rcases hcases with h | h | h | h
    · exact ⟨(0, 0), Subtype.ext h.symm⟩
    · exact ⟨(0, 1), Subtype.ext h.symm⟩
    · exact ⟨(1, 0), Subtype.ext h.symm⟩
    · exact ⟨(1, 1), Subtype.ext h.symm⟩

end FieldHelpers

end OMA.S_mo_266702_Proof

theorem OMA.solution : type_of% @OMA.S_mo_266702.main :=
  ⟨OMA.S_mo_266702_Proof.part1, OMA.S_mo_266702_Proof.part2, OMA.S_mo_266702_Proof.part3⟩

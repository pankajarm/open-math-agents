import OMAStatements.S_mo_86545

namespace OMA.S_mo_86545

variable {K : Type*} [Field K]

private lemma qBr_inv (q w : K) : qBr q⁻¹ w⁻¹ = qBr q w := by
  unfold qBr
  rw [inv_inv, inv_inv, ← neg_sub w w⁻¹, ← neg_sub q q⁻¹, neg_div_neg_eq]

private lemma qInt_inv (q : K) (n : Int) : qInt q⁻¹ n = qInt q n := by
  unfold qInt
  rw [inv_zpow, qBr_inv]

private lemma qFact_inv (q : K) : ∀ n : Nat, qFact q⁻¹ n = qFact q n
  | 0 => rfl
  | n + 1 => by simp [qFact, qFact_inv q n, qInt_inv]

private lemma qBinom_inv (q : K) (n k : Nat) : qBinom q⁻¹ n k = qBinom q n k := by
  simp [qBinom, qFact_inv]

private lemma qFact_ne_zero {q : K} (hqInt : ∀ n : Nat, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0) :
    ∀ n : Nat, qFact q n ≠ 0
  | 0 => by simp [qFact]
  | n + 1 => mul_ne_zero (qFact_ne_zero hqInt n) (hqInt (n + 1) (Nat.succ_pos n))

private lemma qBr_neg_arg (q w : K) : qBr q w⁻¹ = -qBr q w := by
  unfold qBr
  rw [inv_inv, ← neg_sub w w⁻¹, neg_div]

private lemma qInt_one {q : K} (hd : q - q⁻¹ ≠ 0) : qInt q 1 = 1 := by
  unfold qInt qBr
  rw [zpow_one, div_self hd]

private lemma qInt_two {q : K} (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0) : qInt q 2 = q + q⁻¹ := by
  unfold qInt qBr
  have h2 : q ^ (2 : Int) - (q ^ (2 : Int))⁻¹ = (q + q⁻¹) * (q - q⁻¹) := by
    rw [zpow_two, mul_inv, add_mul, mul_sub, mul_sub, mul_inv_cancel₀ hq, inv_mul_cancel₀ hq]
    rw [sub_add_sub_cancel]
  rw [h2, mul_div_cancel_right₀ _ hd]

private lemma q_fund_id {q w : K} (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0) (hw : w ≠ 0) (j k : Int) :
    qInt q j * qBr q (q ^ j * w) + qInt q k * qBr q (q ^ (-k) * w) =
      qInt q (j + k) * qBr q (q ^ (j - k) * w) := by
  unfold qInt qBr
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← add_div]
  congr 1
  have hqj : q ^ j ≠ 0 := zpow_ne_zero j hq
  have hqk : q ^ k ≠ 0 := zpow_ne_zero k hq
  have h1 : (q ^ j - (q ^ j)⁻¹) * (q ^ j * w - (q ^ j * w)⁻¹) =
      (q ^ j * q ^ j) * w - w⁻¹ - w + ((q ^ j)⁻¹ * (q ^ j)⁻¹) * w⁻¹ := by
    rw [mul_inv, sub_mul, mul_sub, mul_sub]
    have ha : q ^ j * ((q ^ j)⁻¹ * w⁻¹) = w⁻¹ := by
      rw [← mul_assoc, mul_inv_cancel₀ hqj, one_mul]
    have hb : (q ^ j)⁻¹ * (q ^ j * w) = w := by
      rw [← mul_assoc, inv_mul_cancel₀ hqj, one_mul]
    rw [ha, hb, ← mul_assoc, ← mul_assoc]
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_comm, add_left_comm]
  have h2 : (q ^ k - (q ^ k)⁻¹) * (q ^ (-k) * w - (q ^ (-k) * w)⁻¹) =
      w - (q ^ k * q ^ k) * w⁻¹ - ((q ^ k)⁻¹ * (q ^ k)⁻¹) * w + w⁻¹ := by
    rw [zpow_neg, mul_inv, inv_inv, sub_mul, mul_sub, mul_sub]
    have ha : q ^ k * ((q ^ k)⁻¹ * w) = w := by
      rw [← mul_assoc, mul_inv_cancel₀ hqk, one_mul]
    have hb : (q ^ k)⁻¹ * (q ^ k * w⁻¹) = w⁻¹ := by
      rw [← mul_assoc, inv_mul_cancel₀ hqk, one_mul]
    rw [ha, hb, ← mul_assoc, ← mul_assoc]
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_comm, add_left_comm]
  have h3 : (q ^ (j + k) - (q ^ (j + k))⁻¹) * (q ^ (j - k) * w - (q ^ (j - k) * w)⁻¹) =
      (q ^ j * q ^ j) * w - (q ^ k * q ^ k) * w⁻¹ -
        ((q ^ k)⁻¹ * (q ^ k)⁻¹) * w + ((q ^ j)⁻¹ * (q ^ j)⁻¹) * w⁻¹ := by
    rw [zpow_add₀ hq, zpow_sub₀ hq, mul_inv, mul_inv, div_eq_mul_inv, mul_inv, inv_inv,
      sub_mul, mul_sub, mul_sub]
    have ha : q ^ j * q ^ k * (q ^ j * (q ^ k)⁻¹ * w) = (q ^ j * q ^ j) * w := by
      calc q ^ j * q ^ k * (q ^ j * (q ^ k)⁻¹ * w)
          = q ^ j * q ^ j * (q ^ k * (q ^ k)⁻¹) * w := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = (q ^ j * q ^ j) * w := by rw [mul_inv_cancel₀ hqk, mul_one]
    have hb : q ^ j * q ^ k * ((q ^ j)⁻¹ * q ^ k * w⁻¹) = (q ^ k * q ^ k) * w⁻¹ := by
      calc q ^ j * q ^ k * ((q ^ j)⁻¹ * q ^ k * w⁻¹)
          = q ^ k * q ^ k * (q ^ j * (q ^ j)⁻¹) * w⁻¹ := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = (q ^ k * q ^ k) * w⁻¹ := by rw [mul_inv_cancel₀ hqj, mul_one]
    have hc : (q ^ j)⁻¹ * (q ^ k)⁻¹ * (q ^ j * (q ^ k)⁻¹ * w) = ((q ^ k)⁻¹ * (q ^ k)⁻¹) * w := by
      calc (q ^ j)⁻¹ * (q ^ k)⁻¹ * (q ^ j * (q ^ k)⁻¹ * w)
          = (q ^ k)⁻¹ * (q ^ k)⁻¹ * ((q ^ j)⁻¹ * q ^ j) * w := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = ((q ^ k)⁻¹ * (q ^ k)⁻¹) * w := by rw [inv_mul_cancel₀ hqj, mul_one]
    have hd' : (q ^ j)⁻¹ * (q ^ k)⁻¹ * ((q ^ j)⁻¹ * q ^ k * w⁻¹) =
        ((q ^ j)⁻¹ * (q ^ j)⁻¹) * w⁻¹ := by
      calc (q ^ j)⁻¹ * (q ^ k)⁻¹ * ((q ^ j)⁻¹ * q ^ k * w⁻¹)
          = (q ^ j)⁻¹ * (q ^ j)⁻¹ * ((q ^ k)⁻¹ * q ^ k) * w⁻¹ := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = ((q ^ j)⁻¹ * (q ^ j)⁻¹) * w⁻¹ := by rw [inv_mul_cancel₀ hqk, mul_one]
    rw [ha, hb, hc, hd']
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_comm, add_left_comm]
  rw [h1, h2, h3]
  have hcancel : ∀ a b c d e f : K, (a - b - c + d) + (c - e - f + b) = a - e - f + d := by
    intro a b c d e f
    simp only [sub_eq_add_neg, add_assoc]
    rw [add_left_comm (-b) (-c), add_left_comm (-b) d, add_left_comm (-c) d,
      add_left_comm (-c) (-b), ← add_assoc (-c) c, neg_add_cancel, zero_add,
      add_left_comm (-b) (-e), add_left_comm (-b) (-f), neg_add_cancel, add_zero]
    simp only [add_assoc, add_comm, add_left_comm]
  exact hcancel _ _ _ _ _ _

private lemma qBr_three_term {q u : K} (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0) :
    qBr q (q * u) - qInt q 2 * qBr q u + qBr q (q⁻¹ * u) = 0 := by
  rw [qInt_two hq hd]
  unfold qBr
  rw [mul_div_assoc', ← sub_div, ← add_div]
  have hnum : q * u - (q * u)⁻¹ - (q + q⁻¹) * (u - u⁻¹) + (q⁻¹ * u - (q⁻¹ * u)⁻¹) = 0 := by
    rw [mul_inv, mul_inv, inv_inv, add_mul, mul_sub, mul_sub]
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc]
    rw [neg_add_cancel_left, add_left_comm (q * u) (-(q⁻¹ * u)), add_left_comm (q * u) (q * u⁻¹),
      ← add_assoc (q * u) (-(q * u)), add_neg_cancel, zero_add,
      add_left_comm (-(q⁻¹ * u)) (q * u⁻¹), ← add_assoc (-(q⁻¹ * u)) (q⁻¹ * u),
      neg_add_cancel, zero_add, add_neg_cancel]
  rw [hnum, zero_div]

private lemma serre1 {q X0 Y0 Z0 : K} {F1 F2 : Int → K}
    (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0)
    (v : GTVec K) (p : GTPat) :
    E1Op (E1Op (E2Op q X0 Y0 Z0 F1 F2 v)) p -
      qInt q 2 * E1Op (E2Op q X0 Y0 Z0 F1 F2 (E1Op v)) p +
      E2Op q X0 Y0 Z0 F1 F2 (E1Op (E1Op v)) p = 0 := by
  rcases p with ⟨x, y, z⟩
  simp only [E1Op, E2Op, gtA1, gtA2]
  have h1 : x - 1 - (z - 1 - 1) + 1 = x - z + 2 := by omega
  have h2 : x - 1 - (z - 1) + 1 = x - z + 1 := by omega
  have h3 : x - 1 - z + 1 = x - z := by omega
  have h4 : y - 1 - (z - 1 - 1) + 1 = y - z + 2 := by omega
  have h5 : y - 1 - (z - 1) + 1 = y - z + 1 := by omega
  have h6 : y - 1 - z + 1 = y - z := by omega
  have hz : z - 1 - 1 = z - 2 := by omega
  rw [h1, h2, h3, h4, h5, h6, hz]
  have ht1 := qBr_three_term (u := q ^ (x - z + 1) * (X0 / Z0)) hq hd
  have ht2 := qBr_three_term (u := q ^ (y - z + 1) * (Y0 / Z0)) hq hd
  have hexp1a : q * (q ^ (x - z + 1) * (X0 / Z0)) = q ^ (x - z + 2) * (X0 / Z0) := by
    rw [← mul_assoc, ← zpow_one_add₀ hq]; congr 2; omega
  have hexp1b : q⁻¹ * (q ^ (x - z + 1) * (X0 / Z0)) = q ^ (x - z) * (X0 / Z0) := by
    rw [← mul_assoc, ← zpow_neg_one, ← zpow_add₀ hq]; congr 2; omega
  have hexp2a : q * (q ^ (y - z + 1) * (Y0 / Z0)) = q ^ (y - z + 2) * (Y0 / Z0) := by
    rw [← mul_assoc, ← zpow_one_add₀ hq]; congr 2; omega
  have hexp2b : q⁻¹ * (q ^ (y - z + 1) * (Y0 / Z0)) = q ^ (y - z) * (Y0 / Z0) := by
    rw [← mul_assoc, ← zpow_neg_one, ← zpow_add₀ hq]; congr 2; omega
  rw [hexp1a, hexp1b] at ht1
  rw [hexp2a, hexp2b] at ht2
  have hcomb : ∀ (a b c d e f g h' : K),
      a - qInt q 2 * b + c = 0 →
      d - qInt q 2 * e + f = 0 →
      (a * g + d * h') - qInt q 2 * (b * g + e * h') + (c * g + f * h') = 0 := by
    intro a b c d e f g h' hA hB
    calc (a * g + d * h') - qInt q 2 * (b * g + e * h') + (c * g + f * h')
        = (a - qInt q 2 * b + c) * g + (d - qInt q 2 * e + f) * h' := by
          rw [mul_add, add_mul, add_mul, sub_mul, sub_mul, mul_assoc, mul_assoc]
          simp only [sub_eq_add_neg, neg_add_rev, add_assoc, add_comm, add_left_comm]
      _ = 0 := by rw [hA, hB, zero_mul, zero_mul, add_zero]
  have hrew : ∀ (a b c d : K), a * b / c * d = a * (b / c * d) := by
    intro a b c d; rw [mul_div_assoc, mul_assoc]
  simp only [hrew]
  exact hcomb _ _ _ _ _ _ _ _ ht1 ht2

private lemma qBr_cross_id {q u w : K} (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0) :
    qBr q u * qBr q w - qInt q 2 * qBr q u * qBr q (q * w) + qBr q (q * u) * qBr q (q * w) =
      -qBr q (q⁻¹ * (u / w)) := by
  have h3 := qBr_three_term (u := u) hq hd
  have h3' : qBr q (q * u) - qInt q 2 * qBr q u = -qBr q (q⁻¹ * u) := by
    rw [eq_neg_iff_add_eq_zero]; exact h3
  have hlhs : qBr q u * qBr q w - qInt q 2 * qBr q u * qBr q (q * w) +
      qBr q (q * u) * qBr q (q * w) =
      qBr q u * qBr q w - qBr q (q⁻¹ * u) * qBr q (q * w) := by
    calc qBr q u * qBr q w - qInt q 2 * qBr q u * qBr q (q * w) +
          qBr q (q * u) * qBr q (q * w)
        = qBr q u * qBr q w + (qBr q (q * u) - qInt q 2 * qBr q u) * qBr q (q * w) := by
          rw [sub_mul]; simp only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
      _ = qBr q u * qBr q w - qBr q (q⁻¹ * u) * qBr q (q * w) := by
          rw [h3', neg_mul, sub_eq_add_neg]
  rw [hlhs]
  unfold qBr
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, ← neg_div]
  have hnum : (u - u⁻¹) * (w - w⁻¹) - (q⁻¹ * u - (q⁻¹ * u)⁻¹) * (q * w - (q * w)⁻¹) =
      -(q⁻¹ * (u / w) - (q⁻¹ * (u / w))⁻¹) * (q - q⁻¹) := by
    rw [mul_inv, mul_inv, inv_inv, mul_inv, inv_inv, inv_div, div_eq_mul_inv, div_eq_mul_inv]
    rw [sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub, neg_sub, sub_mul, mul_sub, mul_sub]
    have ha : q⁻¹ * u * (q * w) = u * w := by
      calc q⁻¹ * u * (q * w) = (q⁻¹ * q) * (u * w) := by simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = u * w := by rw [inv_mul_cancel₀ hq, one_mul]
    have hb : q * u⁻¹ * (q⁻¹ * w⁻¹) = u⁻¹ * w⁻¹ := by
      calc q * u⁻¹ * (q⁻¹ * w⁻¹) = (q * q⁻¹) * (u⁻¹ * w⁻¹) := by simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = u⁻¹ * w⁻¹ := by rw [mul_inv_cancel₀ hq, one_mul]
    have hc : q * (w * u⁻¹) * q⁻¹ = u⁻¹ * w := by
      calc q * (w * u⁻¹) * q⁻¹ = (q * q⁻¹) * (u⁻¹ * w) := by simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = u⁻¹ * w := by rw [mul_inv_cancel₀ hq, one_mul]
    have hd' : q⁻¹ * (u * w⁻¹) * q = u * w⁻¹ := by
      calc q⁻¹ * (u * w⁻¹) * q = (q⁻¹ * q) * (u * w⁻¹) := by simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = u * w⁻¹ := by rw [inv_mul_cancel₀ hq, one_mul]
    have he : q⁻¹ * u * (q⁻¹ * w⁻¹) = q⁻¹ * (u * w⁻¹) * q⁻¹ := by
      simp only [mul_assoc, mul_left_comm, mul_comm]
    have hf : q * u⁻¹ * (q * w) = q * (w * u⁻¹) * q := by
      simp only [mul_assoc, mul_left_comm, mul_comm]
    rw [ha, hb, hc, hd', he, hf]
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc]
    have hcancel2 : ∀ a b c d e f : K,
        a + (-b + (c + (-d + (e + (-c + (f + -a)))))) = e + (-d + (f + -b)) := by
      intro a b c d e f
      rw [add_left_comm c (-d), add_left_comm c e, ← add_assoc c (-c), add_neg_cancel, zero_add]
      rw [add_left_comm a (-b), add_left_comm a (-d), add_left_comm a e, add_left_comm a f,
        add_neg_cancel, add_zero]
      simp only [add_assoc, add_comm, add_left_comm]
    exact hcancel2 _ _ _ _ _ _
  rw [hnum, mul_div_mul_right _ _ hd]

private lemma serre2 {q X0 Y0 Z0 : K} {F1 F2 : Int → K}
    (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0) (hX : X0 ≠ 0) (hY : Y0 ≠ 0) (hZ : Z0 ≠ 0)
    (hXY : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0)
    (v : GTVec K) (p : GTPat) :
    E2Op q X0 Y0 Z0 F1 F2 (E2Op q X0 Y0 Z0 F1 F2 (E1Op v)) p -
      qInt q 2 * E2Op q X0 Y0 Z0 F1 F2 (E1Op (E2Op q X0 Y0 Z0 F1 F2 v)) p +
      E1Op (E2Op q X0 Y0 Z0 F1 F2 (E2Op q X0 Y0 Z0 F1 F2 v)) p = 0 := by
  rcases p with ⟨x, y, z⟩
  simp only [E1Op, E2Op, gtA1, gtA2]
  let u : K := q ^ (x - z) * (X0 / Z0)
  let w : K := q ^ (y - z) * (Y0 / Z0)
  have hu : u ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq) (div_ne_zero hX hZ)
  have hw : w ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq) (div_ne_zero hY hZ)
  have huv : u / w = q ^ (x - y) * (X0 / Y0) := by
    simp only [u, w]
    rw [mul_div_mul_comm, ← zpow_sub₀ hq, div_div_div_cancel_right₀ hZ]
    congr 2; omega
  have hvu : w / u = q ^ (y - x) * (Y0 / X0) := by
    simp only [u, w]
    rw [mul_div_mul_comm, ← zpow_sub₀ hq, div_div_div_cancel_right₀ hZ]
    congr 2; omega
  have hx1 : q ^ (x - 1 - z + 1) * (X0 / Z0) = u := by simp only [u]; congr 2; omega
  have hx2 : q ^ (x - 1 - 1 - z + 1) * (X0 / Z0) = q⁻¹ * u := by
    simp only [u]; rw [← mul_assoc, ← zpow_neg_one, ← zpow_add₀ hq]; congr 2; omega
  have hx3 : q ^ (x - 1 - (z - 1) + 1) * (X0 / Z0) = q * u := by
    simp only [u]; rw [← mul_assoc, ← zpow_one_add₀ hq]; congr 2; omega
  have hx4 : q ^ (x - 1 - 1 - (z - 1) + 1) * (X0 / Z0) = u := by simp only [u]; congr 2; omega
  have hy1 : q ^ (y - 1 - z + 1) * (Y0 / Z0) = w := by simp only [w]; congr 2; omega
  have hy2 : q ^ (y - 1 - 1 - z + 1) * (Y0 / Z0) = q⁻¹ * w := by
    simp only [w]; rw [← mul_assoc, ← zpow_neg_one, ← zpow_add₀ hq]; congr 2; omega
  have hy3 : q ^ (y - 1 - (z - 1) + 1) * (Y0 / Z0) = q * w := by
    simp only [w]; rw [← mul_assoc, ← zpow_one_add₀ hq]; congr 2; omega
  have hy4 : q ^ (y - 1 - 1 - (z - 1) + 1) * (Y0 / Z0) = w := by simp only [w]; congr 2; omega
  have hxy1 : q ^ (x - 1 - y) * (X0 / Y0) = q⁻¹ * (u / w) := by
    rw [huv, ← mul_assoc, ← zpow_neg_one, ← zpow_add₀ hq]; congr 2; omega
  have hxy2 : q ^ (y - 1 - (x - 1)) * (Y0 / X0) = w / u := by rw [hvu]; congr 2; omega
  have hxy3 : q ^ (y - 1 - x) * (Y0 / X0) = q⁻¹ * (w / u) := by
    rw [hvu, ← mul_assoc, ← zpow_neg_one, ← zpow_add₀ hq]; congr 2; omega
  have hxy4 : q ^ (x - 1 - (y - 1)) * (X0 / Y0) = u / w := by rw [huv]; congr 2; omega
  rw [hx1, hx2, hx3, hx4, hy1, hy2, hy3, hy4]
  have hYX : ∀ t : Int, qBr q (q ^ t * (Y0 / X0)) ≠ 0 := by
    intro t
    have hinv : q ^ t * (Y0 / X0) = (q ^ (-t) * (X0 / Y0))⁻¹ := by
      rw [mul_inv, inv_div, zpow_neg, inv_inv]
    rw [hinv, qBr_neg_arg]
    exact neg_ne_zero.mpr (hXY (-t))
  have ht1 : qBr q (q⁻¹ * u) - qInt q 2 * qBr q u + qBr q (q * u) = 0 := by
    have := qBr_three_term (u := u) hq hd
    simp only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at this ⊢
    exact this
  have ht2 : qBr q (q⁻¹ * w) - qInt q 2 * qBr q w + qBr q (q * w) = 0 := by
    have := qBr_three_term (u := w) hq hd
    simp only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at this ⊢
    exact this
  have hmix :
      (qBr q u / qBr q (q ^ (x - 1 - y) * (X0 / Y0)) *
        (qBr q w / qBr q (q ^ (y - 1 - (x - 1)) * (Y0 / X0))) +
       qBr q w / qBr q (q ^ (y - 1 - x) * (Y0 / X0)) *
        (qBr q u / qBr q (q ^ (x - 1 - (y - 1)) * (X0 / Y0)))) -
      qInt q 2 *
      (qBr q u / qBr q (q ^ (x - 1 - y) * (X0 / Y0)) *
        (qBr q (q * w) / qBr q (q ^ (y - 1 - (x - 1)) * (Y0 / X0))) +
       qBr q w / qBr q (q ^ (y - 1 - x) * (Y0 / X0)) *
        (qBr q (q * u) / qBr q (q ^ (x - 1 - (y - 1)) * (X0 / Y0)))) +
      (qBr q (q * u) / qBr q (q ^ (x - 1 - y) * (X0 / Y0)) *
        (qBr q (q * w) / qBr q (q ^ (y - 1 - (x - 1)) * (Y0 / X0))) +
       qBr q (q * w) / qBr q (q ^ (y - 1 - x) * (Y0 / X0)) *
        (qBr q (q * u) / qBr q (q ^ (x - 1 - (y - 1)) * (X0 / Y0)))) = 0 := by
    have hd1 : qBr q (q⁻¹ * (u / w)) ≠ 0 := by rw [← hxy1]; exact hXY _
    have hd3 : qBr q (q⁻¹ * (w / u)) ≠ 0 := by rw [← hxy3]; exact hYX _
    rw [hxy1, hxy2, hxy3, hxy4]
    have hwu_neg : qBr q (w / u) = -qBr q (u / w) := by
      rw [← inv_div u w, qBr_neg_arg]
    have hA :
        qBr q u / qBr q (q⁻¹ * (u / w)) * (qBr q w / qBr q (w / u)) -
        qInt q 2 * (qBr q u / qBr q (q⁻¹ * (u / w)) * (qBr q (q * w) / qBr q (w / u))) +
        qBr q (q * u) / qBr q (q⁻¹ * (u / w)) * (qBr q (q * w) / qBr q (w / u)) =
        (-1 : K) / qBr q (w / u) := by
      simp only [div_mul_div_comm]
      rw [mul_div_assoc' (qInt q 2), ← sub_div, ← add_div, ← mul_assoc, qBr_cross_id hq hd hu hw]
      rw [neg_div, div_mul_eq_div_div, div_self hd1, ← neg_div]
    have hB :
        qBr q w / qBr q (q⁻¹ * (w / u)) * (qBr q u / qBr q (u / w)) -
        qInt q 2 * (qBr q w / qBr q (q⁻¹ * (w / u)) * (qBr q (q * u) / qBr q (u / w))) +
        qBr q (q * w) / qBr q (q⁻¹ * (w / u)) * (qBr q (q * u) / qBr q (u / w)) =
        (-1 : K) / qBr q (u / w) := by
      simp only [div_mul_div_comm]
      rw [mul_div_assoc' (qInt q 2), ← sub_div, ← add_div, ← mul_assoc, qBr_cross_id hq hd hw hu]
      rw [neg_div, div_mul_eq_div_div, div_self hd3, ← neg_div]
    have hsplit : ∀ (a1 a2 b1 b2 c1 c2 : K),
        (a1 + a2) - qInt q 2 * (b1 + b2) + (c1 + c2) =
        (a1 - qInt q 2 * b1 + c1) + (a2 - qInt q 2 * b2 + c2) := by
      intro a1 a2 b1 b2 c1 c2
      rw [mul_add]; simp only [sub_eq_add_neg, neg_add_rev, add_assoc, add_comm, add_left_comm]
    rw [hsplit, hA, hB, hwu_neg, div_neg, neg_add_cancel]
  have hgrp : ∀ (a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2 k1 k2 k3 : K),
      a1 - qInt q 2 * b1 + c1 = 0 →
      d2 - qInt q 2 * e2 + f2 = 0 →
      (a2 + d1) - qInt q 2 * (b2 + e1) + (c2 + f1) = 0 →
      ((a1 * k1 + a2 * k3) + (d1 * k3 + d2 * k2)) -
        ((qInt q 2 * (b1 * k1) + qInt q 2 * (b2 * k3)) +
          (qInt q 2 * (e1 * k3) + qInt q 2 * (e2 * k2))) +
        ((c1 * k1 + c2 * k3) + (f1 * k3 + f2 * k2)) = 0 := by
    intro a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2 k1 k2 k3 h1 h2 h3
    calc ((a1 * k1 + a2 * k3) + (d1 * k3 + d2 * k2)) -
          ((qInt q 2 * (b1 * k1) + qInt q 2 * (b2 * k3)) +
            (qInt q 2 * (e1 * k3) + qInt q 2 * (e2 * k2))) +
          ((c1 * k1 + c2 * k3) + (f1 * k3 + f2 * k2))
        = (a1 - qInt q 2 * b1 + c1) * k1 +
          (d2 - qInt q 2 * e2 + f2) * k2 +
          ((a2 + d1) - qInt q 2 * (b2 + e1) + (c2 + f1)) * k3 := by
          simp only [mul_add, add_mul, neg_mul, mul_assoc, sub_eq_add_neg, neg_add_rev,
            add_assoc, add_comm, add_left_comm]
      _ = 0 := by rw [h1, h2, h3, zero_mul, zero_mul, zero_mul, add_zero, add_zero]
  have hrew1 : ∀ (A B C D E F G : K),
      A * B / C * (D * E / F * G) = (A / C * (D / F)) * (B * E * G) := by
    intro A B C D E F G
    simp only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  simp only [mul_add, hrew1]
  have hT_alg : ∀ (a b c d e : K), b - qInt q 2 * a + c = 0 →
      (a / d * (b / e)) - qInt q 2 * (a / d * (a / e)) + (c / d * (a / e)) = 0 := by
    intro a b c d e h
    calc (a / d * (b / e)) - qInt q 2 * (a / d * (a / e)) + (c / d * (a / e))
        = (b - qInt q 2 * a + c) * (a / (d * e)) := by
          rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, mul_div_assoc',
            ← sub_div, ← add_div, mul_div_assoc', add_mul, sub_mul, mul_comm b a, mul_assoc]
      _ = 0 := by rw [h, zero_mul]
  have hT1 := hT_alg (qBr q u) (qBr q (q⁻¹ * u)) (qBr q (q * u))
    (qBr q (q ^ (x - 1 - y) * (X0 / Y0))) (qBr q (q ^ (x - 1 - 1 - y) * (X0 / Y0))) ht1
  have hT2 := hT_alg (qBr q w) (qBr q (q⁻¹ * w)) (qBr q (q * w))
    (qBr q (q ^ (y - 1 - x) * (Y0 / X0))) (qBr q (q ^ (y - 1 - 1 - x) * (Y0 / X0))) ht2
  have hFcomm : F2 (y - 1) * F1 (x - 1) * v (x - 1, y - 1, z - 1) =
      F1 (x - 1) * F2 (y - 1) * v (x - 1, y - 1, z - 1) := by rw [mul_comm (F2 (y - 1))]
  rw [hFcomm]
  exact hgrp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT1 hT2 hmix

private lemma prodNat_ne_zero {f : Nat → K} (hf : ∀ n, f n ≠ 0) : ∀ n, prodNat f n ≠ 0
  | 0 => one_ne_zero
  | n + 1 => mul_ne_zero (prodNat_ne_zero hf n) (hf n)

private lemma prodNat_shift (f : Nat → K) :
    ∀ n : Nat, prodNat f (n + 1) = f 0 * prodNat (fun t => f (t + 1)) n
  | 0 => by simp [prodNat]
  | n + 1 => by
    rw [prodNat, prodNat_shift f n, mul_assoc]
    rfl

private lemma opPow_E2_support (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (x y z : Int) :
    ∀ (b : Nat) (p : GTPat),
      opPow (E2Op q X0 Y0 Z0 F1 F2) b (gtBasis (x, y, z)) p ≠ 0 →
      x ≤ p.1 ∧ y ≤ p.2.1 ∧ p.1 + p.2.1 = x + y + Int.ofNat b ∧ p.2.2 = z
  | 0, p, hp => by
    simp only [opPow, gtBasis] at hp
    split_ifs at hp with h
    · subst h; exact ⟨Int.le_refl _, Int.le_refl _, by simp, rfl⟩
    · exact absurd rfl hp
  | b + 1, p, hp => by
    simp only [opPow, E2Op] at hp
    by_cases h1 : opPow (E2Op q X0 Y0 Z0 F1 F2) b (gtBasis (x, y, z)) (p.1 - 1, p.2.1, p.2.2) ≠ 0
    · obtain ⟨hx, hy, hsum, hz⟩ := opPow_E2_support q X0 Y0 Z0 F1 F2 x y z b _ h1
      dsimp only at hx hy hsum hz
      simp only [Int.ofNat_eq_natCast] at hsum ⊢
      exact ⟨by omega, hy, by omega, hz⟩
    · push_neg at h1
      rw [h1, mul_zero, zero_add] at hp
      have h2 : opPow (E2Op q X0 Y0 Z0 F1 F2) b (gtBasis (x, y, z)) (p.1, p.2.1 - 1, p.2.2) ≠ 0 := by
        intro h; rw [h, mul_zero] at hp; exact hp rfl
      obtain ⟨hx, hy, hsum, hz⟩ := opPow_E2_support q X0 Y0 Z0 F1 F2 x y z b _ h2
      dsimp only at hx hy hsum hz
      simp only [Int.ofNat_eq_natCast] at hsum ⊢
      exact ⟨hx, by omega, by omega, hz⟩

private lemma opPow_E2_eq_zero_of_lt_x (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (x y z : Int)
    (b : Nat) (p : GTPat) (h : p.1 < x) :
    opPow (E2Op q X0 Y0 Z0 F1 F2) b (gtBasis (x, y, z)) p = 0 := by
  by_contra hne
  have := (opPow_E2_support q X0 Y0 Z0 F1 F2 x y z b p hne).1
  omega

private lemma opPow_E2_eq_zero_of_lt_y (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (x y z : Int)
    (b : Nat) (p : GTPat) (h : p.2.1 < y) :
    opPow (E2Op q X0 Y0 Z0 F1 F2) b (gtBasis (x, y, z)) p = 0 := by
  by_contra hne
  have := (opPow_E2_support q X0 Y0 Z0 F1 F2 x y z b p hne).2.1
  omega

private lemma opPow_E2_formula {q X0 Y0 Z0 : K} {F1 F2 : Int → K}
    (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0) (hX : X0 ≠ 0) (hY : Y0 ≠ 0)
    (hqInt : ∀ n : Nat, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (hXY : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0)
    (x y z : Int) :
    ∀ (b j k : Nat), j + k = b →
      opPow (E2Op q X0 Y0 Z0 F1 F2) b (gtBasis (x, y, z)) (x + Int.ofNat j, y + Int.ofNat k, z) =
        qFact q b * gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j k
  | 0, j, k, hjk => by
    have hj : j = 0 := by omega
    have hk : k = 0 := by omega
    subst hj; subst hk
    simp only [opPow, gtBasis, gtE2DivCoeff, qFact, prodNat, show Int.ofNat 0 = 0 from rfl,
      Int.add_zero, Int.sub_zero, pow_zero, one_mul, mul_one, div_one, ite_true]
    rw [div_self (hXY (x - y))]
  | b + 1, j, k, hjk => by
    simp only [opPow, E2Op]
    have hqf : ∀ n, qFact q n ≠ 0 := qFact_ne_zero hqInt
    have hPne : ∀ (a : Int) (m : Nat),
        prodNat (fun t => qBr q (q ^ (a + Int.ofNat t) * (X0 / Y0))) m ≠ 0 :=
      fun a m => prodNat_ne_zero (fun t => hXY (a + Int.ofNat t)) m
    cases j with
    | zero =>
      cases k with
      | zero => omega
      | succ k' =>
        have hzero : opPow (E2Op q X0 Y0 Z0 F1 F2) b (gtBasis (x, y, z))
            (x + Int.ofNat 0 - 1, y + Int.ofNat (k' + 1), z) = 0 :=
          opPow_E2_eq_zero_of_lt_x q X0 Y0 Z0 F1 F2 x y z b _ (by simp; omega)
        rw [hzero, mul_zero, zero_add]
        have hsub : y + Int.ofNat (k' + 1) - 1 = y + Int.ofNat k' := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [hsub, opPow_E2_formula hq hd hX hY hqInt hXY x y z b 0 k' (by omega)]
        unfold gtA2 gtE2DivCoeff
        have hb : b = k' := by omega
        subst b
        have hdenom_neg : qBr q (q ^ (y + Int.ofNat k' - (x + Int.ofNat 0)) * (Y0 / X0)) =
            -qBr q (q ^ (x - y - Int.ofNat k') * (X0 / Y0)) := by
          have hinv : q ^ (y + Int.ofNat k' - (x + Int.ofNat 0)) * (Y0 / X0) =
              (q ^ (x - y - Int.ofNat k') * (X0 / Y0))⁻¹ := by
            rw [mul_inv, inv_div, ← zpow_neg]
            congr 2; simp only [Int.ofNat_eq_natCast]; omega
          rw [hinv, qBr_neg_arg]
        rw [hdenom_neg]
        have hprod_shift :
            prodNat (fun t => qBr q (q ^ (x - y - Int.ofNat (k' + 1) + Int.ofNat t) * (X0 / Y0)))
              (0 + (k' + 1) + 1) =
            qBr q (q ^ (x - y - Int.ofNat (k' + 1)) * (X0 / Y0)) *
              prodNat (fun t => qBr q (q ^ (x - y - Int.ofNat k' + Int.ofNat t) * (X0 / Y0)))
                (0 + k' + 1) := by
          rw [show 0 + (k' + 1) + 1 = (0 + k' + 1) + 1 by omega, prodNat_shift]
          have harg0 : x - y - Int.ofNat (k' + 1) + Int.ofNat 0 =
              x - y - Int.ofNat (k' + 1) := by simp only [Int.ofNat_eq_natCast]; omega
          have harg1 : ∀ t, x - y - Int.ofNat (k' + 1) + Int.ofNat (t + 1) =
              x - y - Int.ofNat k' + Int.ofNat t := fun t => by
            simp only [Int.ofNat_eq_natCast]; omega
          simp only [harg0, harg1]
        rw [hprod_shift]
        simp only [qFact, show Int.ofNat 0 = 0 from rfl, Int.add_zero, Nat.zero_add, pow_succ,
          one_mul]
        have he1 : y + Int.ofNat k' - z + 1 = y - z + Int.ofNat k' + 1 := by omega
        rw [he1]
        have h1 := hXY (x - y - Int.ofNat k')
        have h2 := hXY (x - y - Int.ofNat (k' + 1))
        have h4 := hqf k'
        have h5 := hqInt (k' + 1) (Nat.succ_pos k')
        have hcancel1 : qFact q k' * ((-1 : K) ^ k' / qFact q k') = (-1 : K) ^ k' :=
          mul_div_cancel₀ _ h4
        have hcancel2 : (qFact q k' * qInt q (Int.ofNat (k' + 1))) *
            ((-1 : K) ^ k' * -1 / (qFact q k' * qInt q (Int.ofNat (k' + 1)))) =
            (-1 : K) ^ k' * -1 :=
          mul_div_cancel₀ _ (mul_ne_zero h4 h5)
        have hcancel3 :
            qBr q (q ^ (x - y - Int.ofNat (k' + 1)) * (X0 / Y0)) /
              (qBr q (q ^ (x - y - Int.ofNat (k' + 1)) * (X0 / Y0)) *
                prodNat (fun t => qBr q (q ^ (x - y - Int.ofNat k' + Int.ofNat t) * (X0 / Y0)))
                  (k' + 1)) =
            1 / prodNat (fun t => qBr q (q ^ (x - y - Int.ofNat k' + Int.ofNat t) * (X0 / Y0)))
              (k' + 1) := by
          rw [div_mul_eq_div_div, div_self h2]
        have hpf1 : prodNat (fun r => qBr q (q ^ (x - z + Int.ofNat r + 1) * (X0 / Z0)) * F1 (x + Int.ofNat r)) 0 = 1 := rfl
        have hpf2 : prodNat (fun s => qBr q (q ^ (y - z + Int.ofNat s + 1) * (Y0 / Z0)) * F2 (y + Int.ofNat s)) (k' + 1) =
            prodNat (fun s => qBr q (q ^ (y - z + Int.ofNat s + 1) * (Y0 / Z0)) * F2 (y + Int.ofNat s)) k' *
              (qBr q (q ^ (y - z + Int.ofNat k' + 1) * (Y0 / Z0)) * F2 (y + Int.ofNat k')) := rfl
        simp only [hpf1, hpf2, mul_one]
        rw [← mul_assoc (qFact q k' * qInt q (Int.ofNat (k' + 1))),
          ← mul_assoc (qFact q k' * qInt q (Int.ofNat (k' + 1))), hcancel2, hcancel3]
        rw [← mul_assoc (qFact q k'), ← mul_assoc (qFact q k'), hcancel1]
        rw [div_neg]
        have hfin : ∀ (a b c d e : K), b ≠ 0 →
            -(a / b) * (c * (b / d) * e) = c * -1 * (1 / d) * (e * a) := by
          intro a b c d e hb
          have hc : b⁻¹ * b = 1 := inv_mul_cancel₀ hb
          calc -(a / b) * (c * (b / d) * e)
              = -((b⁻¹ * b) * (a * c * d⁻¹ * e)) := by
                simp only [div_eq_mul_inv, mul_neg, mul_assoc, mul_left_comm, mul_comm]
            _ = c * -1 * (1 / d) * (e * a) := by
                rw [hc, one_mul]
                simp only [div_eq_mul_inv, mul_neg, mul_one, mul_assoc, mul_left_comm, mul_comm]
        exact hfin _ _ _ _ _ h1
    | succ j' =>
      cases k with
      | zero =>
        have hzero : opPow (E2Op q X0 Y0 Z0 F1 F2) b (gtBasis (x, y, z))
            (x + Int.ofNat (j' + 1), y + Int.ofNat 0 - 1, z) = 0 :=
          opPow_E2_eq_zero_of_lt_y q X0 Y0 Z0 F1 F2 x y z b _ (by simp; omega)
        rw [hzero, mul_zero, add_zero]
        have hsub : x + Int.ofNat (j' + 1) - 1 = x + Int.ofNat j' := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [hsub, opPow_E2_formula hq hd hX hY hqInt hXY x y z b j' 0 (by omega)]
        unfold gtA1 gtE2DivCoeff
        have hb : b = j' := by omega
        subst b
        have hprod_step :
            prodNat (fun t => qBr q (q ^ (x - y - Int.ofNat 0 + Int.ofNat t) * (X0 / Y0)))
              (j' + 1 + 0 + 1) =
            prodNat (fun t => qBr q (q ^ (x - y - Int.ofNat 0 + Int.ofNat t) * (X0 / Y0)))
              (j' + 0 + 1) *
              qBr q (q ^ (x - y + Int.ofNat (j' + 1)) * (X0 / Y0)) := by
          rw [show j' + 1 + 0 + 1 = (j' + 0 + 1) + 1 by omega, prodNat]
          have harg : x - y - Int.ofNat 0 + Int.ofNat (j' + 0 + 1) = x - y + Int.ofNat (j' + 1) := by
            simp only [Int.ofNat_eq_natCast]; omega
          rw [harg]
        rw [hprod_step]
        simp only [qFact, show Int.ofNat 0 = 0 from rfl, Int.add_zero, Int.sub_zero, Nat.add_zero,
          pow_zero, mul_one]
        have he1 : x + Int.ofNat j' - z + 1 = x - z + Int.ofNat j' + 1 := by omega
        have he2 : x + Int.ofNat j' - y = x - y + Int.ofNat j' := by omega
        rw [he1, he2]
        have h1 := hXY (x - y + Int.ofNat j')
        have h2 := hXY (x - y + Int.ofNat (j' + 1))
        have h4 := hqf j'
        have h5 := hqInt (j' + 1) (Nat.succ_pos j')
        have hcancel1 : qFact q j' * (1 / qFact q j') = 1 := mul_div_cancel₀ _ h4
        have hcancel2 : (qFact q j' * qInt q (Int.ofNat (j' + 1))) *
            (1 / (qFact q j' * qInt q (Int.ofNat (j' + 1)))) = 1 :=
          mul_div_cancel₀ _ (mul_ne_zero h4 h5)
        have hcancel3 :
            qBr q (q ^ (x - y + Int.ofNat (j' + 1)) * (X0 / Y0)) /
              (prodNat (fun t => qBr q (q ^ (x - y + Int.ofNat t) * (X0 / Y0))) (j' + 1) *
                qBr q (q ^ (x - y + Int.ofNat (j' + 1)) * (X0 / Y0))) =
            1 / prodNat (fun t => qBr q (q ^ (x - y + Int.ofNat t) * (X0 / Y0))) (j' + 1) := by
          rw [mul_comm (prodNat _ _), div_mul_eq_div_div, div_self h2]
        have hpf2 : prodNat (fun s => qBr q (q ^ (y - z + Int.ofNat s + 1) * (Y0 / Z0)) * F2 (y + Int.ofNat s)) 0 = 1 := rfl
        have hpf1 : prodNat (fun r => qBr q (q ^ (x - z + Int.ofNat r + 1) * (X0 / Z0)) * F1 (x + Int.ofNat r)) (j' + 1) =
            prodNat (fun r => qBr q (q ^ (x - z + Int.ofNat r + 1) * (X0 / Z0)) * F1 (x + Int.ofNat r)) j' *
              (qBr q (q ^ (x - z + Int.ofNat j' + 1) * (X0 / Z0)) * F1 (x + Int.ofNat j')) := rfl
        simp only [hpf2, hpf1, mul_one]
        rw [← mul_assoc (qFact q j' * qInt q (Int.ofNat (j' + 1))),
          ← mul_assoc (qFact q j' * qInt q (Int.ofNat (j' + 1))), hcancel2, one_mul, hcancel3]
        rw [← mul_assoc (qFact q j'), ← mul_assoc (qFact q j'), hcancel1, one_mul]
        have hcancel4 :
            (qBr q (q ^ (x - z + Int.ofNat j' + 1) * (X0 / Z0)) * F1 (x + Int.ofNat j') /
              qBr q (q ^ (x - y + Int.ofNat j') * (X0 / Y0))) *
            (qBr q (q ^ (x - y + Int.ofNat j') * (X0 / Y0)) /
              prodNat (fun t => qBr q (q ^ (x - y + Int.ofNat t) * (X0 / Y0))) (j' + 1)) =
            qBr q (q ^ (x - z + Int.ofNat j' + 1) * (X0 / Z0)) * F1 (x + Int.ofNat j') *
            (1 / prodNat (fun t => qBr q (q ^ (x - y + Int.ofNat t) * (X0 / Y0))) (j' + 1)) := by
          rw [div_mul_div_comm, mul_comm (qBr q (q ^ (x - y + Int.ofNat j') * (X0 / Y0))),
            mul_div_mul_right _ _ h1, div_eq_mul_inv, one_div]
        rw [← mul_assoc, hcancel4]
        simp only [mul_assoc, mul_left_comm, mul_comm]
      | succ k' =>
        have hsub1 : x + Int.ofNat (j' + 1) - 1 = x + Int.ofNat j' := by
          simp only [Int.ofNat_eq_natCast]; omega
        have hsub2 : y + Int.ofNat (k' + 1) - 1 = y + Int.ofNat k' := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [hsub1, hsub2,
          opPow_E2_formula hq hd hX hY hqInt hXY x y z b j' (k' + 1) (by omega),
          opPow_E2_formula hq hd hX hY hqInt hXY x y z b (j' + 1) k' (by omega)]
        unfold gtA1 gtA2 gtE2DivCoeff
        have hdenom_neg : qBr q (q ^ (y + Int.ofNat k' - (x + Int.ofNat (j' + 1))) * (Y0 / X0)) =
            -qBr q (q ^ (x - y + Int.ofNat (j' + 1) - Int.ofNat k') * (X0 / Y0)) := by
          have hinv : q ^ (y + Int.ofNat k' - (x + Int.ofNat (j' + 1))) * (Y0 / X0) =
              (q ^ (x - y + Int.ofNat (j' + 1) - Int.ofNat k') * (X0 / Y0))⁻¹ := by
            rw [mul_inv, inv_div, ← zpow_neg]
            congr 2; omega
          rw [hinv, qBr_neg_arg]
        rw [hdenom_neg]
        let P : K :=
          prodNat (fun t => qBr q (q ^ (x - y - Int.ofNat (k' + 1) + Int.ofNat t) * (X0 / Y0)))
            (j' + 1 + (k' + 1) + 1)
        have hP1 :
            prodNat (fun t => qBr q (q ^ (x - y - Int.ofNat (k' + 1) + Int.ofNat t) * (X0 / Y0)))
              (j' + (k' + 1) + 1) *
              qBr q (q ^ (x - y + Int.ofNat (j' + 1)) * (X0 / Y0)) = P := by
          symm
          dsimp only [P]
          rw [show j' + 1 + (k' + 1) + 1 = (j' + (k' + 1) + 1) + 1 by omega, prodNat]
          have harg : x - y - Int.ofNat (k' + 1) + Int.ofNat (j' + (k' + 1) + 1) =
              x - y + Int.ofNat (j' + 1) := by simp only [Int.ofNat_eq_natCast]; omega
          rw [harg]
        have hP2 :
            qBr q (q ^ (x - y - Int.ofNat (k' + 1)) * (X0 / Y0)) *
              prodNat (fun t => qBr q (q ^ (x - y - Int.ofNat k' + Int.ofNat t) * (X0 / Y0)))
                (j' + 1 + k' + 1) = P := by
          symm
          dsimp only [P]
          rw [show j' + 1 + (k' + 1) + 1 = (j' + 1 + k' + 1) + 1 by omega, prodNat_shift]
          have harg0 : x - y - Int.ofNat (k' + 1) + Int.ofNat 0 =
              x - y - Int.ofNat (k' + 1) := by simp only [Int.ofNat_eq_natCast]; omega
          have harg1 : ∀ t, x - y - Int.ofNat (k' + 1) + Int.ofNat (t + 1) =
              x - y - Int.ofNat k' + Int.ofNat t := fun t => by
            simp only [Int.ofNat_eq_natCast]; omega
          simp only [harg0, harg1]
        have hw0 : q ^ (x - y) * (X0 / Y0) ≠ 0 :=
          mul_ne_zero (zpow_ne_zero _ hq) (div_ne_zero hX hY)
        have hfund := q_fund_id hq hd hw0 (Int.ofNat (j' + 1)) (Int.ofNat (k' + 1))
        have hf1 : q ^ Int.ofNat (j' + 1) * (q ^ (x - y) * (X0 / Y0)) =
            q ^ (x - y + Int.ofNat (j' + 1)) * (X0 / Y0) := by
          rw [← mul_assoc, ← zpow_add₀ hq]; congr 2; omega
        have hf2 : q ^ (-Int.ofNat (k' + 1)) * (q ^ (x - y) * (X0 / Y0)) =
            q ^ (x - y - Int.ofNat (k' + 1)) * (X0 / Y0) := by
          rw [← mul_assoc, ← zpow_add₀ hq]; congr 2; omega
        have hf3 : q ^ (Int.ofNat (j' + 1) - Int.ofNat (k' + 1)) * (q ^ (x - y) * (X0 / Y0)) =
            q ^ (x - y + Int.ofNat (j' + 1) - Int.ofNat (k' + 1)) * (X0 / Y0) := by
          rw [← mul_assoc, ← zpow_add₀ hq]; congr 2; omega
        have hf4 : Int.ofNat (j' + 1) + Int.ofNat (k' + 1) = Int.ofNat (b + 1) := by
          simp only [Int.ofNat_eq_natCast]; omega
        rw [hf1, hf2, hf3, hf4] at hfund
        have ha1 : x + Int.ofNat j' - z + 1 = x - z + Int.ofNat j' + 1 := by omega
        have ha2 : x + Int.ofNat j' - (y + Int.ofNat (k' + 1)) =
            x - y + Int.ofNat j' - Int.ofNat (k' + 1) := by omega
        have ha3 : y + Int.ofNat k' - z + 1 = y - z + Int.ofNat k' + 1 := by omega
        rw [ha1, ha2, ha3]
        have h1 := hXY (x - y + Int.ofNat j' - Int.ofNat (k' + 1))
        have h2 := hXY (x - y + Int.ofNat (j' + 1) - Int.ofNat k')
        have h3 := hXY (x - y + Int.ofNat (j' + 1))
        have h4 := hXY (x - y - Int.ofNat (k' + 1))
        have h7 := hqInt (j' + 1) (Nat.succ_pos j')
        have h8 := hqInt (k' + 1) (Nat.succ_pos k')
        have hP1_eq :
            prodNat (fun t => qBr q (q ^ (x - y - Int.ofNat (k' + 1) + Int.ofNat t) * (X0 / Y0)))
              (j' + (k' + 1) + 1) = P / qBr q (q ^ (x - y + Int.ofNat (j' + 1)) * (X0 / Y0)) := by
          rw [← hP1, mul_div_cancel_right₀ _ h3]
        have hP2_eq :
            prodNat (fun t => qBr q (q ^ (x - y - Int.ofNat k' + Int.ofNat t) * (X0 / Y0)))
              (j' + 1 + k' + 1) = P / qBr q (q ^ (x - y - Int.ofNat (k' + 1)) * (X0 / Y0)) := by
          rw [← hP2, mul_div_cancel_left₀ _ h4]
        rw [hP1_eq, hP2_eq]
        simp only [qFact, prodNat, pow_succ]
        have hT1_alg : ∀ (a1 a2 s qb fj fk ij ik d1 p_val w1 fp1 fp2 : K),
            d1 ≠ 0 → ij ≠ 0 →
            (a1 / d1) * (qb * (((s / (fj * (fk * ik))) * (d1 / (p_val / w1))) * fp1 * (fp2 * a2))) =
            (s * qb * (fj * ij * (fk * ik))⁻¹ * p_val⁻¹ * (fp1 * a1) * (fp2 * a2)) * (ij * w1) := by
          intro a1 a2 s qb fj fk ij ik d1 p_val w1 fp1 fp2 hd1 hij
          have hc1 : d1⁻¹ * d1 = 1 := inv_mul_cancel₀ hd1
          have hc2 : ij⁻¹ * ij = 1 := inv_mul_cancel₀ hij
          calc (a1 / d1) * (qb * (((s / (fj * (fk * ik))) * (d1 / (p_val / w1))) * fp1 * (fp2 * a2)))
              = (d1⁻¹ * d1) * (s * qb * ((fj⁻¹ * (fk⁻¹ * ik⁻¹)) * p_val⁻¹) * (fp1 * a1) * (fp2 * a2) * w1) := by
                simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_assoc, mul_left_comm, mul_comm]
            _ = (ij⁻¹ * ij) * (s * qb * ((fj⁻¹ * (fk⁻¹ * ik⁻¹)) * p_val⁻¹) * (fp1 * a1) * (fp2 * a2) * w1) := by
                rw [hc1, hc2]
            _ = (s * qb * (fj * ij * (fk * ik))⁻¹ * p_val⁻¹ * (fp1 * a1) * (fp2 * a2)) * (ij * w1) := by
                simp only [mul_inv, mul_assoc, mul_left_comm, mul_comm]
        have hT2_alg : ∀ (a1 a2 s qb fj fk ij ik d2 p_val w2 fp1 fp2 : K),
            d2 ≠ 0 → ik ≠ 0 →
            (a2 / (-d2)) * (qb * (((s / (fj * ij * fk)) * (d2 / (p_val / w2))) * (fp1 * a1) * fp2)) =
            ((s * -1) * qb * (fj * ij * (fk * ik))⁻¹ * p_val⁻¹ * (fp1 * a1) * (fp2 * a2)) * (ik * w2) := by
          intro a1 a2 s qb fj fk ij ik d2 p_val w2 fp1 fp2 hd2 hik
          have hc1 : d2⁻¹ * d2 = 1 := inv_mul_cancel₀ hd2
          have hc2 : ik⁻¹ * ik = 1 := inv_mul_cancel₀ hik
          rw [div_neg]
          calc -(a2 / d2) * (qb * (((s / (fj * ij * fk)) * (d2 / (p_val / w2))) * (fp1 * a1) * fp2))
              = -((d2⁻¹ * d2) * (s * qb * ((fj⁻¹ * ij⁻¹ * fk⁻¹) * p_val⁻¹) * (fp1 * a1) * (fp2 * a2) * w2)) := by
                simp only [div_eq_mul_inv, mul_inv, inv_inv, neg_mul, mul_neg, mul_assoc, mul_left_comm, mul_comm]
            _ = -((ik⁻¹ * ik) * (s * qb * ((fj⁻¹ * ij⁻¹ * fk⁻¹) * p_val⁻¹) * (fp1 * a1) * (fp2 * a2) * w2)) := by
                rw [hc1, hc2]
            _ = ((s * -1) * qb * (fj * ij * (fk * ik))⁻¹ * p_val⁻¹ * (fp1 * a1) * (fp2 * a2)) * (ik * w2) := by
                simp only [mul_inv, mul_neg, mul_one, mul_assoc, mul_left_comm, mul_comm]
        rw [hT1_alg _ _ _ _ _ _ (qInt q (Int.ofNat (j' + 1))) _ _ _ _ _ _ h1 h7,
          hT2_alg _ _ _ _ _ _ _ (qInt q (Int.ofNat (k' + 1))) _ _ _ _ _ h2 h8,
          ← mul_add, hfund]
        have hfin : ∀ (s qb ib fj fk ij ik p_val w3 fp1 fp2 : K),
            (s * qb * (fj * ij * (fk * ik))⁻¹ * p_val⁻¹ * fp1 * fp2) * (ib * w3) =
            (qb * ib) * ((s / (fj * ij * (fk * ik))) * (w3 / p_val) * fp1 * fp2) := by
          intro s qb ib fj fk ij ik p_val w3 fp1 fp2
          simp only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
        exact hfin _ _ _ _ _ _ _ _ _ _ _

private lemma E2Div_formula {q X0 Y0 Z0 : K} {F1 F2 : Int → K}
    (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0) (hX : X0 ≠ 0) (hY : Y0 ≠ 0)
    (hqInt : ∀ n : Nat, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (hXY : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0)
    (x y z : Int) (b j k : Nat) (hjk : j + k = b) :
    E2Div q X0 Y0 Z0 F1 F2 b (gtBasis (x, y, z)) (x + Int.ofNat j, y + Int.ofNat k, z) =
      gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j k := by
  unfold E2Div
  rw [opPow_E2_formula hq hd hX hY hqInt hXY x y z b j k hjk,
    inv_mul_cancel_left₀ (qFact_ne_zero hqInt b)]

omit [Field K] in
private lemma opPow_E1 (v : GTVec K) :
    ∀ (a : Nat) (p : GTPat), opPow E1Op a v p = v (p.1, p.2.1, p.2.2 - Int.ofNat a)
  | 0, p => by simp [opPow]
  | a + 1, p => by
    simp only [opPow, E1Op, opPow_E1 v a]
    have h : p.2.2 - 1 - Int.ofNat a = p.2.2 - Int.ofNat (a + 1) := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [h]

private lemma E1Op_gtBasis (x y z : Int) (a : Nat) :
    opPow E1Op a (gtBasis (x, y, z) : GTVec K) = gtBasis (x, y, z + Int.ofNat a) := by
  funext ⟨x', y', z'⟩
  rw [opPow_E1]
  simp only [gtBasis, Prod.mk.injEq]
  by_cases h : x' = x ∧ y' = y ∧ z' - Int.ofNat a = z
  · have h' : x' = x ∧ y' = y ∧ z' = z + Int.ofNat a := ⟨h.1, h.2.1, by omega⟩
    rw [if_pos h, if_pos h']
  · have h' : ¬ (x' = x ∧ y' = y ∧ z' = z + Int.ofNat a) := by
      intro ⟨h1, h2, h3⟩; exact h ⟨h1, h2, by omega⟩
    rw [if_neg h, if_neg h']

private lemma E2Op_smul (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (c : K) (v : GTVec K) :
    E2Op q X0 Y0 Z0 F1 F2 (fun p => c * v p) = fun p => c * E2Op q X0 Y0 Z0 F1 F2 v p := by
  funext p; simp only [E2Op, mul_add, mul_left_comm]

private lemma opPow_E2_smul (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (c : K) (v : GTVec K) :
    ∀ b : Nat,
      opPow (E2Op q X0 Y0 Z0 F1 F2) b (fun p => c * v p) =
        fun p => c * opPow (E2Op q X0 Y0 Z0 F1 F2) b v p
  | 0 => rfl
  | b + 1 => by
    simp only [opPow, opPow_E2_smul q X0 Y0 Z0 F1 F2 c v b, E2Op_smul]

private lemma E2Div_smul (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (b : Nat) (c : K) (v : GTVec K) :
    E2Div q X0 Y0 Z0 F1 F2 b (fun p => c * v p) =
      fun p => c * E2Div q X0 Y0 Z0 F1 F2 b v p := by
  funext p
  simp only [E2Div, opPow_E2_smul, mul_left_comm]

private lemma E2Op_add (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (u v : GTVec K) :
    E2Op q X0 Y0 Z0 F1 F2 (fun p => u p + v p) =
      fun p => E2Op q X0 Y0 Z0 F1 F2 u p + E2Op q X0 Y0 Z0 F1 F2 v p := by
  funext p; simp only [E2Op, mul_add, add_assoc, add_left_comm]

private lemma opPow_E2_add (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (u v : GTVec K) :
    ∀ b : Nat,
      opPow (E2Op q X0 Y0 Z0 F1 F2) b (fun p => u p + v p) =
        fun p => opPow (E2Op q X0 Y0 Z0 F1 F2) b u p + opPow (E2Op q X0 Y0 Z0 F1 F2) b v p
  | 0 => rfl
  | b + 1 => by
    simp only [opPow, opPow_E2_add q X0 Y0 Z0 F1 F2 u v b, E2Op_add]

private lemma E2Div_add (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (b : Nat) (u v : GTVec K) :
    E2Div q X0 Y0 Z0 F1 F2 b (fun p => u p + v p) =
      fun p => E2Div q X0 Y0 Z0 F1 F2 b u p + E2Div q X0 Y0 Z0 F1 F2 b v p := by
  funext p; simp only [E2Div, opPow_E2_add, mul_add]

private lemma E2Div_zero (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (b : Nat) :
    E2Div q X0 Y0 Z0 F1 F2 b (fun _ => 0) = fun _ => 0 := by
  funext p
  have h := E2Div_smul q X0 Y0 Z0 F1 F2 b 0 (fun _ => 0)
  have h0 : (fun _ : GTPat => (0 : K) * 0) = fun _ => 0 := by funext _; exact mul_zero 0
  rw [h0] at h
  simpa using congrFun h p

private lemma E2Div_sumNat (q X0 Y0 Z0 : K) (F1 F2 : Int → K) (b : Nat)
    (f : Nat → GTVec K) :
    ∀ n : Nat,
      E2Div q X0 Y0 Z0 F1 F2 b (fun p => sumNat (fun i => f i p) n) =
        fun p => sumNat (fun i => E2Div q X0 Y0 Z0 F1 F2 b (f i) p) n
  | 0 => by simpa [sumNat] using E2Div_zero q X0 Y0 Z0 F1 F2 b
  | n + 1 => by
    simp only [sumNat, E2Div_add, E2Div_sumNat q X0 Y0 Z0 F1 F2 b f n]

private lemma sumNat_congr {f g : Nat → K} {n : Nat} (h : ∀ i < n, f i = g i) :
    sumNat f n = sumNat g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private lemma sumNat_eq_single {f : Nat → K} {n j : Nat} (hj : j < n)
    (h0 : ∀ i < n, i ≠ j → f i = 0) :
    sumNat f n = f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumNat]
    by_cases hjn : j = n
    · subst hjn
      have hpre : sumNat f j = 0 := by
        have := sumNat_congr (f := f) (g := fun _ => 0) (n := j)
          (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))
        rw [this]
        clear this ih h0 hj
        induction j with
        | zero => rfl
        | succ m ihm => simp [sumNat, ihm]
      rw [hpre, zero_add]
    · have hj' : j < n := by omega
      rw [ih hj' (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne),
        h0 n (Nat.lt_succ_self n) (Ne.symm hjn), add_zero]

private lemma E2Div_gtBasis_expand {q X0 Y0 Z0 : K} {F1 F2 : Int → K}
    (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0) (hX : X0 ≠ 0) (hY : Y0 ≠ 0)
    (hqInt : ∀ n : Nat, 1 ≤ n → qInt q (Int.ofNat n) ≠ 0)
    (hXY : ∀ t : Int, qBr q (q ^ t * (X0 / Y0)) ≠ 0)
    (x y z : Int) (c : Nat) :
    E2Div q X0 Y0 Z0 F1 F2 c (gtBasis (x, y, z)) =
      fun p => sumNat (fun j1 =>
        gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j1 (c - j1) *
          gtBasis (x + Int.ofNat j1, y + Int.ofNat (c - j1), z) p) (c + 1) := by
  funext ⟨x', y', z'⟩
  by_cases hsupp : x ≤ x' ∧ y ≤ y' ∧ x' + y' = x + y + Int.ofNat c ∧ z' = z
  · obtain ⟨hx, hy, hsum, hz⟩ := hsupp
    subst hz
    let j : Nat := (x' - x).toNat
    let k : Nat := (y' - y).toNat
    have hjx : x + Int.ofNat j = x' := by simp only [j, Int.ofNat_eq_natCast]; omega
    have hky : y + Int.ofNat k = y' := by simp only [k, Int.ofNat_eq_natCast]; omega
    have hjk : j + k = c := by simp only [j, k, Int.ofNat_eq_natCast] at hsum ⊢; omega
    have hj_lt : j < c + 1 := by omega
    have hk_eq : c - j = k := by omega
    rw [sumNat_eq_single hj_lt]
    · rw [hk_eq, hjx, hky, gtBasis, if_pos rfl, mul_one, ← hjx, ← hky]
      exact E2Div_formula hq hd hX hY hqInt hXY x y z' c j k hjk
    · intro i _ hne
      have hne_pat : (x', y', z') ≠ (x + Int.ofNat i, y + Int.ofNat (c - i), z') := by
        intro heq
        have := congrArg Prod.fst heq
        dsimp only at this
        simp only [j, Int.ofNat_eq_natCast] at hne this
        omega
      rw [gtBasis, if_neg hne_pat, mul_zero]
  · have hlhs : E2Div q X0 Y0 Z0 F1 F2 c (gtBasis (x, y, z)) (x', y', z') = 0 := by
      unfold E2Div
      have h0 : opPow (E2Op q X0 Y0 Z0 F1 F2) c (gtBasis (x, y, z)) (x', y', z') = 0 := by
        by_contra hne
        exact hsupp (opPow_E2_support q X0 Y0 Z0 F1 F2 x y z c (x', y', z') hne)
      rw [h0, mul_zero]
    rw [hlhs]
    symm
    have h0 : ∀ i < c + 1,
        gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z i (c - i) *
          gtBasis (x + Int.ofNat i, y + Int.ofNat (c - i), z) (x', y', z') = 0 := by
      intro i hi
      have hne_pat : (x', y', z') ≠ (x + Int.ofNat i, y + Int.ofNat (c - i), z) := by
        intro heq
        simp only [Prod.mk.injEq, Int.ofNat_eq_natCast] at heq
        apply hsupp
        simp only [Int.ofNat_eq_natCast]
        exact ⟨by omega, by omega, by omega, heq.2.2⟩
      rw [gtBasis, if_neg hne_pat, mul_zero]
    rw [sumNat_congr h0]
    clear h0 hlhs hsupp
    induction (c + 1) with
    | zero => rfl
    | succ m ih => simp [sumNat, ih]

end OMA.S_mo_86545

open OMA.S_mo_86545 in
theorem OMA.solution : type_of% @OMA.S_mo_86545.main := by
  intro K _ q X0 Y0 Z0 F1 F2 hq hd hX hY hZ hqInt hXY
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨qBr_inv q, qInt_inv q, qFact_inv q, qBinom_inv q,
      fun w j k hw => q_fund_id hq hd hw j k⟩
  · intro v p
    exact ⟨serre1 hq hd v p, serre2 hq hd hX hY hZ hXY v p⟩
  · intro x y z b j k hjk
    exact E2Div_formula hq hd hX hY hqInt hXY x y z b j k hjk
  · refine ⟨?_, ?_⟩
    · intro x y z a b c j k hjk
      unfold lusztigB1 E1Div
      rw [opPow_E1, E1Op_gtBasis, E2Div_smul]
      dsimp only
      have hz : z + Int.ofNat (a + c) - Int.ofNat a = z + Int.ofNat c := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [hz, E2Div_formula hq hd hX hY hqInt hXY x y (z + Int.ofNat c) b j k hjk,
        mul_inv, mul_comm (qFact q c)⁻¹, mul_assoc, mul_comm (gtE2DivCoeff _ _ _ _ _ _ _ _ _ _ _)]
    · intro x y z a b c J K' hJK
      unfold lusztigB2
      rw [E2Div_gtBasis_expand hq hd hX hY hqInt hXY x y z c]
      have hE1 : E1Div q b (fun p => sumNat (fun j1 =>
          gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j1 (c - j1) *
            gtBasis (x + Int.ofNat j1, y + Int.ofNat (c - j1), z) p) (c + 1)) =
          fun p => (qFact q b)⁻¹ * sumNat (fun j1 =>
            gtE2DivCoeff q X0 Y0 Z0 F1 F2 x y z j1 (c - j1) *
              gtBasis (x + Int.ofNat j1, y + Int.ofNat (c - j1), z + Int.ofNat b) p) (c + 1) := by
        funext p
        simp only [E1Div, opPow_E1]
        congr 1
        refine sumNat_congr fun j1 _ => ?_
        congr 1
        have := congrFun (E1Op_gtBasis (K := K) (x + Int.ofNat j1) (y + Int.ofNat (c - j1)) z b) p
        rw [opPow_E1] at this
        exact this
      rw [hE1, E2Div_smul, E2Div_sumNat]
      dsimp only
      congr 1
      refine sumNat_congr fun j1 hj1 => ?_
      rw [E2Div_smul]
      dsimp only
      split_ifs with hcond
      · have hx : x + Int.ofNat J = (x + Int.ofNat j1) + Int.ofNat (J - j1) := by
          simp only [Int.ofNat_eq_natCast]; omega
        have hy : y + Int.ofNat K' = (y + Int.ofNat (c - j1)) + Int.ofNat (K' - (c - j1)) := by
          simp only [Int.ofNat_eq_natCast]; omega
        have hsum : (J - j1) + (K' - (c - j1)) = a := by omega
        rw [hx, hy,
          E2Div_formula hq hd hX hY hqInt hXY
            (x + Int.ofNat j1) (y + Int.ofNat (c - j1)) (z + Int.ofNat b) a
            (J - j1) (K' - (c - j1)) hsum]
      · have h0 : E2Div q X0 Y0 Z0 F1 F2 a
            (gtBasis (x + Int.ofNat j1, y + Int.ofNat (c - j1), z + Int.ofNat b))
            (x + Int.ofNat J, y + Int.ofNat K', z + Int.ofNat b) = 0 := by
          unfold E2Div
          have hop0 : opPow (E2Op q X0 Y0 Z0 F1 F2) a
              (gtBasis (x + Int.ofNat j1, y + Int.ofNat (c - j1), z + Int.ofNat b))
              (x + Int.ofNat J, y + Int.ofNat K', z + Int.ofNat b) = 0 := by
            by_contra hne
            have hsup := opPow_E2_support q X0 Y0 Z0 F1 F2
              (x + Int.ofNat j1) (y + Int.ofNat (c - j1)) (z + Int.ofNat b) a _ hne
            dsimp only at hsup
            simp only [Int.ofNat_eq_natCast] at hsup
            apply hcond
            exact ⟨by omega, by omega⟩
          rw [hop0, mul_zero]
        rw [h0, mul_zero]
  · intro v p
    unfold lusztigB1 lusztigB2 E1Div E2Div
    simp only [opPow, qFact, one_mul]
    have hE1_smul : ∀ (c : K) (u : GTVec K),
        E1Op (fun r => c * u r) = fun r => c * E1Op u r := fun _ _ => rfl
    simp only [E2Op_smul, hE1_smul]
    have h1 := serre1 (X0 := X0) (Y0 := Y0) (Z0 := Z0) (F1 := F1) (F2 := F2) hq hd
      (E2Op q X0 Y0 Z0 F1 F2 v) p
    have h2 := serre2 (F1 := F1) (F2 := F2) hq hd hX hY hZ hXY v (p.1, p.2.1, p.2.2 - 1)
    have hstep : ∀ a b c d : K, a - b + c = 0 → c - b + d = 0 → a = d := by
      intro a b c d ha hb
      have h1' : a = b - c := by
        rw [← sub_eq_zero]
        calc a - (b - c) = a - b + c := by rw [sub_sub_eq_add_sub, add_sub_right_comm]
          _ = 0 := ha
      have h2' : d = b - c := by
        rw [← sub_eq_zero]
        calc d - (b - c) = c - b + d := by rw [sub_sub_eq_add_sub, add_comm, sub_add_eq_add_sub]
          _ = 0 := hb
      rw [h1', h2']
    have hdiff : E1Op (E2Op q X0 Y0 Z0 F1 F2 (E2Op q X0 Y0 Z0 F1 F2 (E1Op v))) p =
        E2Op q X0 Y0 Z0 F1 F2 (E1Op (E1Op (E2Op q X0 Y0 Z0 F1 F2 v))) p :=
      hstep _ _ _ _ h2 h1
    rw [hdiff]

import OMAStatements.S_mo_459654

namespace OMA.P_mo_459654

open OMA.S_mo_459654

-- ============================================================================
-- Helper lemmas for muDen, branchNum, muNum
-- ============================================================================

private lemma muDen_pos (m : List Nat) (hm : ∀ x ∈ m, 2 ≤ x) : 0 < muDen m := by
  induction m with
  | nil => simp [muDen]
  | cons a ms ih =>
    simp only [muDen]
    have ha : 2 ≤ a := hm a (List.mem_cons_self ..)
    have hms : 0 < muDen ms := ih (fun x hx => hm x (List.mem_cons_of_mem a hx))
    exact Nat.mul_pos (by omega) hms

private lemma two_mul_branchNum_ge (m : List Nat) (hm : ∀ x ∈ m, 2 ≤ x) :
    m.length * muDen m ≤ 2 * branchNum m := by
  induction m with
  | nil => simp [muDen, branchNum]
  | cons a ms ih =>
    simp only [List.length_cons, muDen, branchNum]
    have ha : 2 ≤ a := hm a (List.mem_cons_self ..)
    have hih := ih (fun x hx => hm x (List.mem_cons_of_mem a hx))
    have h1 : a * muDen ms ≤ 2 * ((a - 1) * muDen ms) := by
      have : a ≤ 2 * (a - 1) := by omega
      calc a * muDen ms ≤ (2 * (a - 1)) * muDen ms := Nat.mul_le_mul_right _ this
        _ = 2 * ((a - 1) * muDen ms) := by rw [Nat.mul_assoc]
    have h2 : ms.length * (a * muDen ms) ≤ 2 * (a * branchNum ms) := by
      calc ms.length * (a * muDen ms) = a * (ms.length * muDen ms) := by grind
        _ ≤ a * (2 * branchNum ms) := Nat.mul_le_mul_left a hih
        _ = 2 * (a * branchNum ms) := by grind
    grind

private lemma branchNum_lt_length_mul_muDen (m : List Nat) (hm : ∀ x ∈ m, 2 ≤ x) (hne : m ≠ []) :
    branchNum m < m.length * muDen m := by
  induction m with
  | nil => exact absurd rfl hne
  | cons a ms ih =>
    simp only [List.length_cons, muDen, branchNum]
    have ha : 2 ≤ a := hm a (List.mem_cons_self ..)
    have hden_pos : 0 < muDen ms := muDen_pos ms (fun x hx => hm x (List.mem_cons_of_mem a hx))
    cases ms with
    | nil =>
      simp only [List.length_nil, muDen, branchNum, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
      omega
    | cons b bs =>
      have hih := ih (fun x hx => hm x (List.mem_cons_of_mem a hx)) (by simp)
      have h1 : (a - 1) * muDen (b :: bs) < a * muDen (b :: bs) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hden_pos
      have h2 : a * branchNum (b :: bs) < a * ((b :: bs).length * muDen (b :: bs)) :=
        Nat.mul_lt_mul_of_pos_left hih (by omega)
      grind

-- ============================================================================
-- Part 1: Hurwitz's 84(g-1) bound and (2, 3, 7) characterization
-- ============================================================================

private lemma hurwitz_mu_bound (h : Nat) (m : List Nat) (hm : ∀ x ∈ m, 2 ≤ x)
    (hpos : 0 < muNum h m) :
    (muDen m : Int) ≤ 42 * muNum h m ∧
      (42 * muNum h m = (muDen m : Int) ↔ h = 0 ∧ isHurwitzTriple m) := by
  have hden_pos : 0 < muDen m := muDen_pos m hm
  by_cases hh2 : 2 ≤ h
  · have hge : 2 * (muDen m : Int) ≤ muNum h m := by
      unfold muNum
      have : (2 : Int) ≤ 2 * (h : Int) - 2 := by omega
      have h1 : 2 * (muDen m : Int) ≤ (2 * (h : Int) - 2) * (muDen m : Int) :=
        Int.mul_le_mul_of_nonneg_right this (by omega)
      omega
    exact ⟨by omega, ⟨fun heq => by omega, fun ⟨h0, _⟩ => by omega⟩⟩
  · by_cases hh1 : h = 1
    · subst hh1
      have hne : m ≠ [] := by
        intro hnil; subst hnil; simp [muNum, muDen, branchNum] at hpos
      have hlen : 1 ≤ m.length := by cases m <;> simp_all
      have h2b := two_mul_branchNum_ge m hm
      have hge : (muDen m : Int) ≤ 2 * muNum 1 m := by
        unfold muNum
        have : muDen m ≤ m.length * muDen m := Nat.le_mul_of_pos_left _ hlen
        omega
      exact ⟨by omega, ⟨fun heq => by omega, fun ⟨h0, _⟩ => by omega⟩⟩
    · have hh0 : h = 0 := by omega
      subst hh0
      have hlen_ge3 : 3 ≤ m.length := by
        by_contra hlt
        cases m with
        | nil => simp [muNum, muDen, branchNum] at hpos
        | cons a ms =>
          cases ms with
          | nil =>
            simp only [muNum, muDen, branchNum] at hpos
            have := hm a (List.mem_cons_self ..)
            omega
          | cons b bs =>
            cases bs with
            | nil =>
              have hlt' := branchNum_lt_length_mul_muDen [a, b] hm (by simp)
              simp only [List.length_cons, List.length_nil] at hlt'
              unfold muNum at hpos
              omega
            | cons c cs => simp at hlt
      by_cases hlen5 : 5 ≤ m.length
      · have h2b := two_mul_branchNum_ge m hm
        have hge : (muDen m : Int) ≤ 2 * muNum 0 m := by
          unfold muNum
          have : 5 * muDen m ≤ m.length * muDen m := Nat.mul_le_mul_right _ hlen5
          omega
        exact ⟨by omega, ⟨fun heq => by omega, fun ⟨_, ht⟩ => by
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hlen5⟩⟩
      · by_cases hlen4 : m.length = 4
        · rcases m with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hlen4
          have ha : 2 ≤ a := hm a (by simp)
          have hb : 2 ≤ b := hm b (by simp)
          have hc : 2 ≤ c := hm c (by simp)
          have hd : 2 ≤ d := hm d (by simp)
          -- Compute muDen and muNum explicitly
          have hden : muDen [a, b, c, d] = a * (b * (c * (d * 1))) := rfl
          have hnum : muNum 0 [a, b, c, d] =
              (2 * a * b * c * d : Int) - (b * c * d + a * c * d + a * b * d + a * b * c) := by
            simp [muNum, muDen, branchNum]; grind
          -- At least one of a, b, c, d is ≥ 3 (otherwise muNum = 0)
          have hge3 : 3 ≤ a ∨ 3 ≤ b ∨ 3 ≤ c ∨ 3 ≤ d := by
            by_contra hall
            have : a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 2 := by omega
            rcases this with ⟨rfl, rfl, rfl, rfl⟩
            simp [muNum, muDen, branchNum] at hpos
          have h6 : (muDen [a, b, c, d] : Int) ≤ 6 * muNum 0 [a, b, c, d] := by
            rw [hden, hnum]
            rcases hge3 with h3 | h3 | h3 | h3
            · -- a ≥ 3, b,c,d ≥ 2 ⇒ 6(2abcd - bcd - acd - abd - abc) - abcd = 11abcd - 6bcd - 6acd - 6abd - 6abc ≥ 0
              have : 0 ≤ (a - 3 : Int) * (2 * b * c * d) + (b - 2 : Int) * (a * c * d) +
                  (c - 2 : Int) * (a * b * d) + (d - 2 : Int) * (a * b * c) := by
                have h1 : 0 ≤ (a - 3 : Int) * (2 * b * c * d) := Int.mul_nonneg (by omega) (by grind)
                have h2 : 0 ≤ (b - 2 : Int) * (a * c * d) := Int.mul_nonneg (by omega) (by grind)
                have h3' : 0 ≤ (c - 2 : Int) * (a * b * d) := Int.mul_nonneg (by omega) (by grind)
                have h4 : 0 ≤ (d - 2 : Int) * (a * b * c) := Int.mul_nonneg (by omega) (by grind)
                omega
              -- Even simpler: 11abcd - 6(bcd + acd + abd + abc) ≥ 0 for a ≥ 3, b,c,d ≥ 2:
              -- Write as (2a - 6)bcd + (3b - 6)acd + (3c - 6)abd + (3d - 6)abc? Sum = 11abcd - 6bcd - 6acd - 6abd - 6abc!!
              have : (11 * a * b * c * d : Int) - 6 * (b * c * d + a * c * d + a * b * d + a * b * c) =
                  (2 * a - 6) * (b * c * d) + (3 * b - 6) * (a * c * d) +
                  (3 * c - 6) * (a * b * d) + (3 * d - 6) * (a * b * c) := by grind
              have h1 : 0 ≤ (2 * a - 6 : Int) * (b * c * d) := Int.mul_nonneg (by omega) (by grind)
              have h2 : 0 ≤ (3 * b - 6 : Int) * (a * c * d) := Int.mul_nonneg (by omega) (by grind)
              have h3' : 0 ≤ (3 * c - 6 : Int) * (a * b * d) := Int.mul_nonneg (by omega) (by grind)
              have h4 : 0 ≤ (3 * d - 6 : Int) * (a * b * c) := Int.mul_nonneg (by omega) (by grind)
              grind
            · have : (11 * a * b * c * d : Int) - 6 * (b * c * d + a * c * d + a * b * d + a * b * c) =
                  (3 * a - 6) * (b * c * d) + (2 * b - 6) * (a * c * d) +
                  (3 * c - 6) * (a * b * d) + (3 * d - 6) * (a * b * c) := by grind
              have h1 : 0 ≤ (3 * a - 6 : Int) * (b * c * d) := Int.mul_nonneg (by omega) (by grind)
              have h2 : 0 ≤ (2 * b - 6 : Int) * (a * c * d) := Int.mul_nonneg (by omega) (by grind)
              have h3' : 0 ≤ (3 * c - 6 : Int) * (a * b * d) := Int.mul_nonneg (by omega) (by grind)
              have h4 : 0 ≤ (3 * d - 6 : Int) * (a * b * c) := Int.mul_nonneg (by omega) (by grind)
              grind
            · have : (11 * a * b * c * d : Int) - 6 * (b * c * d + a * c * d + a * b * d + a * b * c) =
                  (3 * a - 6) * (b * c * d) + (3 * b - 6) * (a * c * d) +
                  (2 * c - 6) * (a * b * d) + (3 * d - 6) * (a * b * c) := by grind
              have h1 : 0 ≤ (3 * a - 6 : Int) * (b * c * d) := Int.mul_nonneg (by omega) (by grind)
              have h2 : 0 ≤ (3 * b - 6 : Int) * (a * c * d) := Int.mul_nonneg (by omega) (by grind)
              have h3' : 0 ≤ (2 * c - 6 : Int) * (a * b * d) := Int.mul_nonneg (by omega) (by grind)
              have h4 : 0 ≤ (3 * d - 6 : Int) * (a * b * c) := Int.mul_nonneg (by omega) (by grind)
              grind
            · have : (11 * a * b * c * d : Int) - 6 * (b * c * d + a * c * d + a * b * d + a * b * c) =
                  (3 * a - 6) * (b * c * d) + (3 * b - 6) * (a * c * d) +
                  (3 * c - 6) * (a * b * d) + (2 * d - 6) * (a * b * c) := by grind
              have h1 : 0 ≤ (3 * a - 6 : Int) * (b * c * d) := Int.mul_nonneg (by omega) (by grind)
              have h2 : 0 ≤ (3 * b - 6 : Int) * (a * c * d) := Int.mul_nonneg (by omega) (by grind)
              have h3' : 0 ≤ (3 * c - 6 : Int) * (a * b * d) := Int.mul_nonneg (by omega) (by grind)
              have h4 : 0 ≤ (2 * d - 6 : Int) * (a * b * c) := Int.mul_nonneg (by omega) (by grind)
              grind
          exact ⟨by omega, ⟨fun heq => by omega, fun ⟨_, ht⟩ => by
            rcases ht with h | h | h | h | h | h <;> simp at h⟩⟩
        · -- m.length = 3: m = [a, b, c]
          have hlen3 : m.length = 3 := by omega
          rcases m with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen3
          have ha : 2 ≤ a := hm a (by simp)
          have hb : 2 ≤ b := hm b (by simp)
          have hc : 2 ≤ c := hm c (by simp)
          have hden : (muDen [a, b, c] : Int) = (a * b * c : Int) := by simp [muDen]; grind
          have hnum : muNum 0 [a, b, c] = (a * b * c : Int) - (b * c + a * c + a * b) := by
            simp [muNum, muDen, branchNum]; grind
          -- Helper for ordered triple x ≤ y ≤ z
          have hord : ∀ x y z : Nat, 2 ≤ x → x ≤ y → y ≤ z →
              (x * y * z : Int) > (y * z + x * z + x * y : Int) →
              (x * y * z : Int) ≤ 42 * ((x * y * z : Int) - (y * z + x * z + x * y : Int)) ∧
              (42 * ((x * y * z : Int) - (y * z + x * z + x * y : Int)) = (x * y * z : Int) ↔
                x = 2 ∧ y = 3 ∧ z = 7) := by
            intro x y z hx hxy hyz hgt
            by_cases hx3 : 3 ≤ x
            · -- x ≥ 3, y ≥ 3, z ≥ 3, not all 3 ⇒ z ≥ 4 ⇒ 12*(xyz - yz - xz - xy) ≥ xyz
              have hz4 : 4 ≤ z := by
                by_contra hlt; have : x = 3 ∧ y = 3 ∧ z = 3 := by omega
                rcases this with ⟨rfl, rfl, rfl⟩; omega
              have h12 : (x * y * z : Int) ≤ 12 * ((x * y * z : Int) - (y * z + x * z + x * y : Int)) := by
                have : 11 * (x * y * z : Int) - 12 * (y * z + x * z + x * y) =
                    (4 * x - 12) * (y * z) + (4 * y - 12) * (x * z) + (3 * z - 12) * (x * y) := by grind
                have h1 : 0 ≤ (4 * x - 12 : Int) * (y * z) := Int.mul_nonneg (by omega) (by grind)
                have h2 : 0 ≤ (4 * y - 12 : Int) * (x * z) := Int.mul_nonneg (by omega) (by grind)
                have h3 : 0 ≤ (3 * z - 12 : Int) * (x * y) := Int.mul_nonneg (by omega) (by grind)
                grind
              exact ⟨by omega, ⟨fun heq => by omega, fun ⟨h2, _, _⟩ => by omega⟩⟩
            · have hx2 : x = 2 := by omega
              subst hx2
              by_cases hy2 : y = 2
              · subst hy2; grind
              · by_cases hy4 : 4 ≤ y
                · -- x = 2, y ≥ 4, z ≥ 4, not both 4 ⇒ z ≥ 5 ⇒ 20*(2yz - yz - 2z - 2y) ≥ 2yz
                  have hz5 : 5 ≤ z := by
                    by_contra hlt; have : y = 4 ∧ z = 4 := by omega
                    rcases this with ⟨rfl, rfl⟩; omega
                  have h20 : (2 * y * z : Int) ≤ 20 * ((2 * y * z : Int) - (y * z + 2 * z + 2 * y : Int)) := by
                    have : 18 * (y * z : Int) - 40 * z - 40 * y =
                        (10 * y - 40) * z + (8 * z - 40) * y := by grind
                    have h1 : 0 ≤ (10 * y - 40 : Int) * z := Int.mul_nonneg (by omega) (by omega)
                    have h2 : 0 ≤ (8 * z - 40 : Int) * y := Int.mul_nonneg (by omega) (by omega)
                    grind
                  exact ⟨by grind, ⟨fun heq => by grind, fun ⟨_, h3, _⟩ => by omega⟩⟩
                · have hy3 : y = 3 := by omega
                  subst hy3
                  have hz7 : 7 ≤ z := by omega
                  exact ⟨by omega, ⟨fun heq => ⟨rfl, rfl, by omega⟩, fun ⟨_, _, h7⟩ => by omega⟩⟩
          -- Sort (a, b, c) into 6 cases
          have hmain : ∀ x y z : Nat, (x = a ∧ y = b ∧ z = c ∨ x = a ∧ y = c ∧ z = b ∨
              x = b ∧ y = a ∧ z = c ∨ x = b ∧ y = c ∧ z = a ∨
              x = c ∧ y = a ∧ z = b ∨ x = c ∧ y = b ∧ z = a) →
              2 ≤ x → x ≤ y → y ≤ z →
              (muDen [a, b, c] : Int) ≤ 42 * muNum 0 [a, b, c] ∧
              (42 * muNum 0 [a, b, c] = (muDen [a, b, c] : Int) ↔ isHurwitzTriple [a, b, c]) := by
            intro x y z hperm hx hxy hyz
            have hsym_den : (muDen [a, b, c] : Int) = (x * y * z : Int) := by
              rw [hden]; rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> grind
            have hsym_num : muNum 0 [a, b, c] = (x * y * z : Int) - (y * z + x * z + x * y : Int) := by
              rw [hnum]; rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> grind
            rw [hsym_num] at hpos
            rw [hsym_den, hsym_num]
            have hr := hord x y z hx hxy hyz (by omega)
            refine ⟨hr.1, hr.2.trans ?_⟩
            unfold isHurwitzTriple
            rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
              ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            · constructor
              · rintro ⟨rfl, rfl, rfl⟩; simp
              · intro h; rcases h with h | h | h | h | h | h <;> simp at h <;> omega
          by_cases hab : a ≤ b
          · by_cases hbc : b ≤ c
            · have := hmain a b c (Or.inl ⟨rfl, rfl, rfl⟩) ha hab hbc
              exact ⟨this.1, this.2.trans ⟨fun h => ⟨rfl, h⟩, fun ⟨_, h⟩ => h⟩⟩
            · by_cases hac : a ≤ c
              · have := hmain a c b (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) ha hac (by omega)
                exact ⟨this.1, this.2.trans ⟨fun h => ⟨rfl, h⟩, fun ⟨_, h⟩ => h⟩⟩
              · have := hmain c a b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) hc (by omega) hab
                exact ⟨this.1, this.2.trans ⟨fun h => ⟨rfl, h⟩, fun ⟨_, h⟩ => h⟩⟩
          · by_cases hac : a ≤ c
            · have := hmain b a c (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) hb (by omega) hac
              exact ⟨this.1, this.2.trans ⟨fun h => ⟨rfl, h⟩, fun ⟨_, h⟩ => h⟩⟩
            · by_cases hbc : b ≤ c
              · have := hmain b c a (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) hb hbc (by omega)
                exact ⟨this.1, this.2.trans ⟨fun h => ⟨rfl, h⟩, fun ⟨_, h⟩ => h⟩⟩
              · have := hmain c b a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) hc (by omega) (by omega)
                exact ⟨this.1, this.2.trans ⟨fun h => ⟨rfl, h⟩, fun ⟨_, h⟩ => h⟩⟩

private lemma part1 (d : SurfaceGroupActionData) :
    d.groupOrder ≤ 84 * (d.genus - 1) ∧
      (d.groupOrder = 84 * (d.genus - 1) ↔
        d.quotientGenus = 0 ∧ isHurwitzTriple d.branchOrders) := by
  have hden_pos : 0 < muDen d.branchOrders := muDen_pos d.branchOrders d.branch_ge_two
  have hg : 2 ≤ d.genus := d.genus_ge_two
  have hG : 0 < d.groupOrder := d.groupOrder_pos
  have hrh := d.riemannHurwitz
  have hmu_pos : 0 < muNum d.quotientGenus d.branchOrders := by
    by_contra hle
    have h1 : (d.groupOrder : Int) * muNum d.quotientGenus d.branchOrders ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    have h2 : 0 < (2 * (d.genus : Int) - 2) * (muDen d.branchOrders : Int) :=
      Int.mul_pos (by omega) (by omega)
    omega
  rcases hurwitz_mu_bound d.quotientGenus d.branchOrders d.branch_ge_two hmu_pos with ⟨hle, hiff⟩
  have hle_mul : (d.groupOrder : Int) * (muDen d.branchOrders : Int) ≤
      (d.groupOrder : Int) * (42 * muNum d.quotientGenus d.branchOrders) :=
    Int.mul_le_mul_of_nonneg_left hle (by omega)
  have hbound_int : (d.groupOrder : Int) * (muDen d.branchOrders : Int) ≤
      (84 * ((d.genus : Int) - 1)) * (muDen d.branchOrders : Int) := by
    calc (d.groupOrder : Int) * (muDen d.branchOrders : Int)
        ≤ 42 * ((d.groupOrder : Int) * muNum d.quotientGenus d.branchOrders) := by grind
      _ = 42 * ((2 * (d.genus : Int) - 2) * (muDen d.branchOrders : Int)) := by rw [← hrh]
      _ = (84 * ((d.genus : Int) - 1)) * (muDen d.branchOrders : Int) := by grind
  have hbound : (d.groupOrder : Int) ≤ 84 * ((d.genus : Int) - 1) := by
    by_contra hgt
    have : (84 * ((d.genus : Int) - 1)) * (muDen d.branchOrders : Int) <
        (d.groupOrder : Int) * (muDen d.branchOrders : Int) :=
      Int.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  refine ⟨by omega, ?_⟩
  rw [← hiff]
  constructor
  · intro heq
    have h1 : (d.groupOrder : Int) * (42 * muNum d.quotientGenus d.branchOrders) =
        (d.groupOrder : Int) * (muDen d.branchOrders : Int) := by
      calc (d.groupOrder : Int) * (42 * muNum d.quotientGenus d.branchOrders)
          = 42 * ((d.groupOrder : Int) * muNum d.quotientGenus d.branchOrders) := by grind
        _ = 42 * ((2 * (d.genus : Int) - 2) * (muDen d.branchOrders : Int)) := by rw [← hrh]
        _ = (84 * ((d.genus : Int) - 1)) * (muDen d.branchOrders : Int) := by grind
        _ = (d.groupOrder : Int) * (muDen d.branchOrders : Int) := by
          have : (d.groupOrder : Int) = 84 * ((d.genus : Int) - 1) := by omega
          rw [this]
    exact Int.eq_of_mul_eq_mul_left (by omega : (d.groupOrder : Int) ≠ 0) h1
  · intro heq
    have h1 : (d.groupOrder : Int) * (muDen d.branchOrders : Int) =
        (84 * ((d.genus : Int) - 1)) * (muDen d.branchOrders : Int) := by
      calc (d.groupOrder : Int) * (muDen d.branchOrders : Int)
          = (d.groupOrder : Int) * (42 * muNum d.quotientGenus d.branchOrders) := by rw [heq]
        _ = 42 * ((d.groupOrder : Int) * muNum d.quotientGenus d.branchOrders) := by grind
        _ = 42 * ((2 * (d.genus : Int) - 2) * (muDen d.branchOrders : Int)) := by rw [← hrh]
        _ = (84 * ((d.genus : Int) - 1)) * (muDen d.branchOrders : Int) := by grind
    have h2 := Int.eq_of_mul_eq_mul_right (by omega : (muDen d.branchOrders : Int) ≠ 0) h1
    omega

-- ============================================================================
-- Part 2: Wiman's 4g + 2 cyclic bound and sharpness
-- ============================================================================

private lemma part2_bound (d : SurfaceGroupActionData) (hcyc : isCyclicSurfaceAction d) :
    d.groupOrder ≤ 4 * d.genus + 2 := by
  have hden_pos : 0 < muDen d.branchOrders := muDen_pos d.branchOrders d.branch_ge_two
  have hg : 2 ≤ d.genus := d.genus_ge_two
  have hG : 0 < d.groupOrder := d.groupOrder_pos
  have hrh := d.riemannHurwitz
  have hmu_pos : 0 < muNum d.quotientGenus d.branchOrders := by
    by_contra hle
    have h1 : (d.groupOrder : Int) * muNum d.quotientGenus d.branchOrders ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    have h2 : 0 < (2 * (d.genus : Int) - 2) * (muDen d.branchOrders : Int) :=
      Int.mul_pos (by omega) (by omega)
    omega
  by_cases hh2 : 2 ≤ d.quotientGenus
  · have hge : 2 * (muDen d.branchOrders : Int) ≤ muNum d.quotientGenus d.branchOrders := by
      unfold muNum
      have := Int.mul_le_mul_of_nonneg_right (by omega : (2 : Int) ≤ 2 * (d.quotientGenus : Int) - 2) (by omega : (0 : Int) ≤ muDen d.branchOrders)
      omega
    have h1 : (d.groupOrder : Int) * (2 * (muDen d.branchOrders : Int)) ≤
        (2 * (d.genus : Int) - 2) * (muDen d.branchOrders : Int) := by
      rw [hrh]; exact Int.mul_le_mul_of_nonneg_left hge (by omega)
    have h2 : (d.groupOrder : Int) ≤ (d.genus : Int) - 1 := by
      by_contra hgt
      have : (2 * (d.genus : Int) - 2) * (muDen d.branchOrders : Int) <
          (2 * (d.groupOrder : Int)) * (muDen d.branchOrders : Int) :=
        Int.mul_lt_mul_of_pos_right (by omega) (by omega)
      grind
    omega
  · by_cases hh1 : d.quotientGenus = 1
    · have hne : d.branchOrders ≠ [] := by
        intro hnil; rw [hh1, hnil] at hmu_pos; simp [muNum, muDen, branchNum] at hmu_pos
      have hlen : 1 ≤ d.branchOrders.length := by
        rcases hbr : d.branchOrders with _ | ⟨_, _⟩
        · exact absurd hbr hne
        · simp
      have h2b := two_mul_branchNum_ge d.branchOrders d.branch_ge_two
      have hge : (muDen d.branchOrders : Int) ≤ 2 * muNum d.quotientGenus d.branchOrders := by
        rw [hh1]; unfold muNum
        have : muDen d.branchOrders ≤ d.branchOrders.length * muDen d.branchOrders :=
          Nat.le_mul_of_pos_left _ hlen
        omega
      have h1 : (d.groupOrder : Int) * (muDen d.branchOrders : Int) ≤
          (4 * (d.genus : Int) - 4) * (muDen d.branchOrders : Int) := by
        calc (d.groupOrder : Int) * (muDen d.branchOrders : Int)
            ≤ 2 * ((d.groupOrder : Int) * muNum d.quotientGenus d.branchOrders) := by
              have := Int.mul_le_mul_of_nonneg_left hge (by omega : (0 : Int) ≤ d.groupOrder)
              grind
          _ = 2 * ((2 * (d.genus : Int) - 2) * (muDen d.branchOrders : Int)) := by rw [← hrh]
          _ = (4 * (d.genus : Int) - 4) * (muDen d.branchOrders : Int) := by grind
      have h2 : (d.groupOrder : Int) ≤ 4 * (d.genus : Int) - 4 := by
        by_contra hgt
        have := Int.mul_lt_mul_of_pos_right (by omega : (4 * (d.genus : Int) - 4) < d.groupOrder) (by omega : (0 : Int) < muDen d.branchOrders)
        omega
      omega
    · have hh0 : d.quotientGenus = 0 := by omega
      have hlen_ge3 : 3 ≤ d.branchOrders.length := by
        by_contra hlt
        cases hbr : d.branchOrders with
        | nil => rw [hh0, hbr] at hmu_pos; simp [muNum, muDen, branchNum] at hmu_pos
        | cons a ms =>
          cases ms with
          | nil =>
            rw [hh0, hbr] at hmu_pos
            simp only [muNum, muDen, branchNum] at hmu_pos
            have := d.branch_ge_two a (by rw [hbr]; simp)
            omega
          | cons b bs =>
            cases bs with
            | nil =>
              have hlt' := branchNum_lt_length_mul_muDen [a, b] (by rw [← hbr]; exact d.branch_ge_two) (by simp)
              simp only [List.length_cons, List.length_nil] at hlt'
              rw [hh0, hbr] at hmu_pos; unfold muNum at hmu_pos; omega
            | cons c cs => rw [hbr] at hlt; simp at hlt
      by_cases hlen5 : 5 ≤ d.branchOrders.length
      · have h2b := two_mul_branchNum_ge d.branchOrders d.branch_ge_two
        have hge : (muDen d.branchOrders : Int) ≤ 2 * muNum d.quotientGenus d.branchOrders := by
          rw [hh0]; unfold muNum
          have : 5 * muDen d.branchOrders ≤ d.branchOrders.length * muDen d.branchOrders :=
            Nat.mul_le_mul_right _ hlen5
          omega
        have h1 : (d.groupOrder : Int) * (muDen d.branchOrders : Int) ≤
            (4 * (d.genus : Int) - 4) * (muDen d.branchOrders : Int) := by
          calc (d.groupOrder : Int) * (muDen d.branchOrders : Int)
              ≤ 2 * ((d.groupOrder : Int) * muNum d.quotientGenus d.branchOrders) := by
                have := Int.mul_le_mul_of_nonneg_left hge (by omega : (0 : Int) ≤ d.groupOrder)
                grind
            _ = 2 * ((2 * (d.genus : Int) - 2) * (muDen d.branchOrders : Int)) := by rw [← hrh]
            _ = (4 * (d.genus : Int) - 4) * (muDen d.branchOrders : Int) := by grind
        have h2 : (d.groupOrder : Int) ≤ 4 * (d.genus : Int) - 4 := by
          by_contra hgt
          have := Int.mul_lt_mul_of_pos_right (by omega : (4 * (d.genus : Int) - 4) < d.groupOrder) (by omega : (0 : Int) < muDen d.branchOrders)
          omega
        omega
      · by_cases hlen4 : d.branchOrders.length = 4
        · -- Length 4: either N ≤ 10 ≤ 4g + 2, or muNum / muDen ≥ 1/2 ⇒ N ≤ 4g - 4
          by_cases hN10 : d.groupOrder ≤ 10
          · omega
          · -- If muDen ≤ 2 * muNum then N ≤ 4g - 4; otherwise at least two 2s and one 3 ⇒ lcm of those 3 = 6 ⇒ N = 6 ≤ 10!
            by_cases hhalf : (muDen d.branchOrders : Int) ≤ 2 * muNum d.quotientGenus d.branchOrders
            · have h1 : (d.groupOrder : Int) * (muDen d.branchOrders : Int) ≤
                  (4 * (d.genus : Int) - 4) * (muDen d.branchOrders : Int) := by
                calc (d.groupOrder : Int) * (muDen d.branchOrders : Int)
                    ≤ 2 * ((d.groupOrder : Int) * muNum d.quotientGenus d.branchOrders) := by
                      have := Int.mul_le_mul_of_nonneg_left hhalf (by omega : (0 : Int) ≤ d.groupOrder)
                      grind
                  _ = 2 * ((2 * (d.genus : Int) - 2) * (muDen d.branchOrders : Int)) := by rw [← hrh]
                  _ = (4 * (d.genus : Int) - 4) * (muDen d.branchOrders : Int) := by grind
              have h2 : (d.groupOrder : Int) ≤ 4 * (d.genus : Int) - 4 := by
                by_contra hgt
                have := Int.mul_lt_mul_of_pos_right (by omega : (4 * (d.genus : Int) - 4) < d.groupOrder) (by omega : (0 : Int) < muDen d.branchOrders)
                omega
              omega
            · exfalso
              -- 2 * muNum < muDen with length 4: show one of the 4 eraseAt lcms is ≤ 6
              rcases hbr : d.branchOrders with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | _⟩⟩⟩⟩ <;> simp [hbr] at hlen4
              have ha : 2 ≤ a := d.branch_ge_two a (by rw [hbr]; simp)
              have hb : 2 ≤ b := d.branch_ge_two b (by rw [hbr]; simp)
              have hc : 2 ≤ c := d.branch_ge_two c (by rw [hbr]; simp)
              have he : 2 ≤ e := d.branch_ge_two e (by rw [hbr]; simp)
              rw [hh0, hbr] at hhalf
              have hden : (muDen [a, b, c, e] : Int) = (a * b * c * e : Int) := by simp [muDen]; grind
              have hnum : muNum 0 [a, b, c, e] =
                  (2 * a * b * c * e : Int) - (b * c * e + a * c * e + a * b * e + a * b * c) := by
                simp [muNum, muDen, branchNum]; grind
              rw [hden, hnum] at hhalf
              have hlt : (3 * a * b * c * e : Int) < 2 * (b * c * e + a * c * e + a * b * e + a * b * c) := by grind
              -- Use Harvey's lcm condition at all 4 indices
              have hlcm0 : Nat.lcm b (Nat.lcm c e) = d.groupOrder := by
                have := hcyc.2 hh0 ⟨0, by rw [hbr]; simp⟩
                simpa [hbr, eraseAt, listLcm] using this
              have hlcm1 : Nat.lcm a (Nat.lcm c e) = d.groupOrder := by
                have := hcyc.2 hh0 ⟨1, by rw [hbr]; simp⟩
                simpa [hbr, eraseAt, listLcm] using this
              have hlcm2 : Nat.lcm a (Nat.lcm b e) = d.groupOrder := by
                have := hcyc.2 hh0 ⟨2, by rw [hbr]; simp⟩
                simpa [hbr, eraseAt, listLcm] using this
              have hlcm3 : Nat.lcm a (Nat.lcm b c) = d.groupOrder := by
                have := hcyc.2 hh0 ⟨3, by rw [hbr]; simp⟩
                simpa [hbr, eraseAt, listLcm] using this
              -- If any 3 of {a, b, c, e} have product ≤ 12 (e.g. {2,2,2} or {2,2,3}), their lcm ≤ 12? Even better, lcm ≤ 6!
              -- Show that if 3*abce < 2*(bce + ace + abe + abc), then some 3 of them are ≤ 3 with at least two 2s!
              have hcase : (a ≤ 3 ∧ b ≤ 3 ∧ c ≤ 3) ∨ (a ≤ 3 ∧ b ≤ 3 ∧ e ≤ 3) ∨
                  (a ≤ 3 ∧ c ≤ 3 ∧ e ≤ 3) ∨ (b ≤ 3 ∧ c ≤ 3 ∧ e ≤ 3) := by
                by_contra hnot
                -- At least two of {a, b, c, e} are ≥ 4!
                -- If at least two are ≥ 4, say x, y ≥ 4 and z, w ≥ 2, then
                -- 3xyzw - 2(yzw + xzw + xyw + xyz) = (x - 4)*(...) ≥ 0?
                -- Wait: 2*(1/2 + 1/2 + 1/4 + 1/4) = 3! So 3xyzw ≥ 2(yzw + xzw + xyw + xyz)!
                have h2ge4 : ∀ x y z w : Nat, 4 ≤ x → 4 ≤ y → 2 ≤ z → 2 ≤ w →
                    2 * (y * z * w + x * z * w + x * y * w + x * y * z : Int) ≤ 3 * (x * y * z * w : Int) := by
                  intro x y z w hx hy hz hw
                  -- Without division: multiply by 2:
                  -- 6xyzw - 4(yzw + xzw + xyw + xyz) = (x - 4)yzw + (y - 4)xzw + (2z - 4)xyw + (2w - 4)xyz
                  have hmul2 : 6 * (x * y * z * w : Int) - 4 * (y * z * w + x * z * w + x * y * w + x * y * z) =
                      (x - 4) * (y * z * w) + (y - 4) * (x * z * w) +
                      (2 * z - 4) * (x * y * w) + (2 * w - 4) * (x * y * z) := by grind
                  have h1 : 0 ≤ (x - 4 : Int) * (y * z * w) := Int.mul_nonneg (by omega) (by grind)
                  have h2 : 0 ≤ (y - 4 : Int) * (x * z * w) := Int.mul_nonneg (by omega) (by grind)
                  have h3 : 0 ≤ (2 * z - 4 : Int) * (x * y * w) := Int.mul_nonneg (by omega) (by grind)
                  have h4 : 0 ≤ (2 * w - 4 : Int) * (x * y * z) := Int.mul_nonneg (by omega) (by grind)
                  omega
                by_cases ha4 : 4 ≤ a <;> by_cases hb4 : 4 ≤ b <;> by_cases hc4 : 4 ≤ c <;> by_cases he4 : 4 ≤ e
                · have := h2ge4 a b c e ha4 hb4 hc he; grind
                · have := h2ge4 a b c e ha4 hb4 hc he; grind
                · have := h2ge4 a b c e ha4 hb4 hc he; grind
                · have := h2ge4 a b c e ha4 hb4 hc he; grind
                · have := h2ge4 a c b e ha4 hc4 hb he; grind
                · have := h2ge4 a c b e ha4 hc4 hb he; grind
                · have := h2ge4 a e b c ha4 he4 hb hc; grind
                · exact hnot (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))
                · have := h2ge4 b c a e hb4 hc4 ha he; grind
                · have := h2ge4 b c a e hb4 hc4 ha he; grind
                · have := h2ge4 b e a c hb4 he4 ha hc; grind
                · exact hnot (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
                · have := h2ge4 c e a b hc4 he4 ha hb; grind
                · exact hnot (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
                · exact hnot (Or.inl ⟨by omega, by omega, by omega⟩)
                · exact hnot (Or.inl ⟨by omega, by omega, by omega⟩)
              -- If x, y, z ∈ {2, 3}, then Nat.lcm x (Nat.lcm y z) ≤ 6!
              have hlcm6 : ∀ x y z : Nat, 2 ≤ x → x ≤ 3 → 2 ≤ y → y ≤ 3 → 2 ≤ z → z ≤ 3 →
                  Nat.lcm x (Nat.lcm y z) ≤ 6 := by
                intro x y z hx1 hx2 hy1 hy2 hz1 hz2
                rcases (by omega : x = 2 ∨ x = 3) with rfl | rfl <;>
                rcases (by omega : y = 2 ∨ y = 3) with rfl | rfl <;>
                rcases (by omega : z = 2 ∨ z = 3) with rfl | rfl <;> decide
              rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
              · have := hlcm6 a b c ha h1 hb h2 hc h3; omega
              · have := hlcm6 a b e ha h1 hb h2 he h3; omega
              · have := hlcm6 a c e ha h1 hc h2 he h3; omega
              · have := hlcm6 b c e hb h1 hc h2 he h3; omega
        · -- Length 3: m = [a, b, c], Harvey gives N = lcm(a, b) = lcm(a, c) = lcm(b, c)
          have hlen3 : d.branchOrders.length = 3 := by omega
          rcases hbr : d.branchOrders with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp [hbr] at hlen3
          have ha : 2 ≤ a := d.branch_ge_two a (by rw [hbr]; simp)
          have hb : 2 ≤ b := d.branch_ge_two b (by rw [hbr]; simp)
          have hc : 2 ≤ c := d.branch_ge_two c (by rw [hbr]; simp)
          have haN : a ∣ d.groupOrder := hcyc.1 a (by rw [hbr]; simp)
          have hbN : b ∣ d.groupOrder := hcyc.1 b (by rw [hbr]; simp)
          have hcN : c ∣ d.groupOrder := hcyc.1 c (by rw [hbr]; simp)
          have hlcm_bc : Nat.lcm b c = d.groupOrder := by
            have := hcyc.2 hh0 ⟨0, by rw [hbr]; simp⟩
            simpa [hbr, eraseAt, listLcm] using this
          have hlcm_ac : Nat.lcm a c = d.groupOrder := by
            have := hcyc.2 hh0 ⟨1, by rw [hbr]; simp⟩
            simpa [hbr, eraseAt, listLcm] using this
          have hlcm_ab : Nat.lcm a b = d.groupOrder := by
            have := hcyc.2 hh0 ⟨2, by rw [hbr]; simp⟩
            simpa [hbr, eraseAt, listLcm] using this
          -- Let A = N / a, B = N / b, C = N / c
          let N := d.groupOrder
          let A := N / a
          let B := N / b
          let C := N / c
          have hA_mul : a * A = N := Nat.mul_div_cancel' haN
          have hB_mul : b * B = N := Nat.mul_div_cancel' hbN
          have hC_mul : c * C = N := Nat.mul_div_cancel' hcN
          have hA_pos : 1 ≤ A := by
            by_contra h0; have : A = 0 := Nat.eq_zero_of_not_pos h0
            rw [this, Nat.mul_zero] at hA_mul; exact absurd hA_mul.symm (Nat.ne_of_gt hG)
          have hB_pos : 1 ≤ B := by
            by_contra h0; have : B = 0 := Nat.eq_zero_of_not_pos h0
            rw [this, Nat.mul_zero] at hB_mul; exact absurd hB_mul.symm (Nat.ne_of_gt hG)
          have hC_pos : 1 ≤ C := by
            by_contra h0; have : C = 0 := Nat.eq_zero_of_not_pos h0
            rw [this, Nat.mul_zero] at hC_mul; exact absurd hC_mul.symm (Nat.ne_of_gt hG)
          -- Pairwise coprimality of A, B, C from lcm(a, b) = N etc.
          have hcop : ∀ x y X Y : Nat, x * X = N → y * Y = N → Nat.lcm x y = N → Nat.Coprime X Y := by
            intro x y X Y hxX hyY hlcm
            rw [Nat.coprime_iff_gcd_eq_one]
            let g0 := Nat.gcd X Y
            have hg0_pos : 0 < g0 := Nat.gcd_pos_of_pos_left Y (by
              by_contra h0; have : X = 0 := by omega
              rw [this, Nat.mul_zero] at hxX; exact absurd hxX.symm (Nat.ne_of_gt hG))
            have hx_dvd : x ∣ N / g0 := by
              have hX : g0 ∣ X := Nat.gcd_dvd_left X Y
              rcases hX with ⟨X', hX'⟩
              refine ⟨X', ?_⟩
              have h1 : N = g0 * (x * X') := by rw [← hxX, hX']; grind
              rw [h1, Nat.mul_div_cancel_left _ hg0_pos]
            have hy_dvd : y ∣ N / g0 := by
              have hY : g0 ∣ Y := Nat.gcd_dvd_right X Y
              rcases hY with ⟨Y', hY'⟩
              refine ⟨Y', ?_⟩
              have h1 : N = g0 * (y * Y') := by rw [← hyY, hY']; grind
              rw [h1, Nat.mul_div_cancel_left _ hg0_pos]
            have hlcm_dvd : N ∣ N / g0 := by
              have h := Nat.lcm_dvd hx_dvd hy_dvd
              rwa [hlcm] at h
            have hle : N ≤ N / g0 := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hG (Nat.dvd_trans (Nat.gcd_dvd_left X Y) ⟨x, by rw [Nat.mul_comm]; exact hxX.symm⟩)) hg0_pos) hlcm_dvd
            have hlt : g0 = 1 := by
              by_contra hne1
              have : N / g0 < N := Nat.div_lt_self hG (by omega)
              omega
            exact hlt
          have hcopAB : Nat.Coprime A B := hcop a b A B hA_mul hB_mul hlcm_ab
          have hcopAC : Nat.Coprime A C := hcop a c A C hA_mul hC_mul hlcm_ac
          have hcopBC : Nat.Coprime B C := hcop b c B C hB_mul hC_mul hlcm_bc
          have hABC_dvd : A * B * C ∣ N := by
            have hA_dvd : A ∣ N := ⟨a, by rw [Nat.mul_comm]; exact hA_mul.symm⟩
            have hB_dvd : B ∣ N := ⟨b, by rw [Nat.mul_comm]; exact hB_mul.symm⟩
            have hC_dvd : C ∣ N := ⟨c, by rw [Nat.mul_comm]; exact hC_mul.symm⟩
            have hAB_dvd : A * B ∣ N := hcopAB.mul_dvd_of_dvd_of_dvd hA_dvd hB_dvd
            exact (hcopAC.mul_left hcopBC).mul_dvd_of_dvd_of_dvd hAB_dvd hC_dvd
          have hABC_le : A * B * C ≤ N := Nat.le_of_dvd hG hABC_dvd
          -- From Riemann-Hurwitz: 2g - 2 = N - (A + B + C)
          have hrh_eq : 2 * (d.genus : Int) - 2 = (N : Int) - (A + B + C : Int) := by
            rw [hh0, hbr] at hrh
            have hden : (muDen [a, b, c] : Int) = (a * b * c : Int) := by simp [muDen]; grind
            have hnum : muNum 0 [a, b, c] = (a * b * c : Int) - (b * c + a * c + a * b) := by
              simp [muNum, muDen, branchNum]; grind
            rw [hden, hnum] at hrh
            have h1 : (2 * (d.genus : Int) - 2) * (a * b * c : Int) =
                ((N : Int) - (A + B + C : Int)) * (a * b * c : Int) := by
              have hA' : (a : Int) * (A : Int) = (N : Int) := by exact_mod_cast hA_mul
              have hB' : (b : Int) * (B : Int) = (N : Int) := by exact_mod_cast hB_mul
              have hC' : (c : Int) * (C : Int) = (N : Int) := by exact_mod_cast hC_mul
              grind
            exact Int.eq_of_mul_eq_mul_right (by grind : (a * b * c : Int) ≠ 0) h1
          -- Goal: N ≤ 4g + 2 ↔ 2 * (A + B + C) ≤ N + 6
          have hgoal : 2 * (A + B + C) ≤ N + 6 := by
            have hsym : ∀ X Y Z : Nat, 1 ≤ X → X ≤ Y → Y ≤ Z →
                X * Y * Z ≤ N → 2 * Z ≤ N → 2 * (X + Y + Z) ≤ N + 6 := by
              intro X Y Z hX hXY hYZ hXYZ h2Z
              by_cases hX2 : 2 ≤ X
              · -- X, Y, Z ≥ 2 ⇒ 2(X + Y + Z) ≤ X*Y*Z + 6
                have : 2 * (X + Y + Z) ≤ X * Y * Z + 6 := by
                  have : X * Y * Z + 6 ≥ 2 * (X + Y + Z) := by
                    let X' := X - 2; let Y' := Y - 2; let Z' := Z - 2
                    have hX' : X = X' + 2 := by omega
                    have hY' : Y = Y' + 2 := by omega
                    have hZ' : Z = Z' + 2 := by omega
                    rw [hX', hY', hZ']; grind
                  omega
                omega
              · have hX1 : X = 1 := by omega
                subst hX1
                by_cases hY1 : Y = 1
                · subst hY1; omega
                · by_cases hY2 : Y = 2
                  · subst hY2; omega
                  · -- X = 1, Y ≥ 3, Z ≥ Y ≥ 3 ⇒ 2(1 + Y + Z) ≤ Y*Z + 6
                    let Y' := Y - 3; let Z' := Z - 3
                    have hY' : Y = Y' + 3 := by omega
                    have hZ' : Z = Z' + 3 := by omega
                    have : 2 * (1 + Y + Z) ≤ Y * Z + 6 := by rw [hY', hZ']; grind
                    have : Y * Z ≤ N := by simpa using hXYZ
                    omega
            have h2A : 2 * A ≤ N := by rw [← hA_mul]; exact Nat.mul_le_mul_right A ha
            have h2B : 2 * B ≤ N := by rw [← hB_mul]; exact Nat.mul_le_mul_right B hb
            have h2C : 2 * C ≤ N := by rw [← hC_mul]; exact Nat.mul_le_mul_right C hc
            by_cases hAB : A ≤ B
            · by_cases hBC : B ≤ C
              · exact hsym A B C hA_pos hAB hBC hABC_le h2C
              · by_cases hAC : A ≤ C
                · have := hsym A C B hA_pos hAC (by omega) (by grind) h2B; omega
                · have := hsym C A B hC_pos (by omega) hAB (by grind) h2B; omega
            · by_cases hAC : A ≤ C
              · have := hsym B A C hB_pos (by omega) hAC (by grind) h2C; omega
              · by_cases hBC : B ≤ C
                · have := hsym B C A hB_pos hBC (by omega) (by grind) h2A; omega
                · have := hsym C B A hC_pos (by omega) (by omega) (by grind) h2A; omega
          omega

private lemma part2_sharp (g : Nat) (hg : 2 ≤ g) :
    ∃ d : SurfaceGroupActionData,
      d.genus = g ∧
      d.groupOrder = 4 * g + 2 ∧
      isCyclicSurfaceAction d ∧
      rankKG0 d.branchOrders = 6 * g + 4 ∧
      rankKG1 d.quotientGenus = 0 := by
  let d : SurfaceGroupActionData := {
    genus := g
    genus_ge_two := hg
    groupOrder := 4 * g + 2
    groupOrder_pos := by omega
    quotientGenus := 0
    branchOrders := [4 * g + 2, 2 * g + 1, 2]
    branch_ge_two := by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> omega
    riemannHurwitz := by simp [muDen, muNum, branchNum]; grind
  }
  refine ⟨d, rfl, rfl, ⟨?_, ?_⟩, ?_, rfl⟩
  · intro x hx
    simp only [d, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.dvd_refl _
    · dsimp only [d]; exact ⟨2, by omega⟩
    · dsimp only [d]; exact ⟨2 * g + 1, by omega⟩
  · intro _ i
    rcases i with ⟨v, hv⟩
    simp only [d, List.length_cons, List.length_nil] at hv
    have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hv3 with rfl | rfl | rfl
    · simp only [d, eraseAt, listLcm, List.foldr, Nat.lcm_one_right]
      have hcop : Nat.Coprime (2 * g + 1) 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
      rw [Nat.Coprime.lcm_eq_mul hcop]; omega
    · simp only [d, eraseAt, listLcm, List.foldr, Nat.lcm_one_right]
      exact Nat.lcm_eq_left ⟨2 * g + 1, by omega⟩
    · simp only [d, eraseAt, listLcm, List.foldr, Nat.lcm_one_right]
      exact Nat.lcm_eq_left ⟨2, by omega⟩
  · simp only [d, rankKG0, isotropyExcess, List.foldr]; omega

-- ============================================================================
-- Part 3: Exact Mayer--Vietoris computation of K_G^*(Σ_g)
-- ============================================================================

private lemma finSum_single {n : Nat} (i0 : Fin n) (c : Int) :
    finSum (fun i : Fin n => if i = i0 then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ k ih =>
    simp only [finSum]
    by_cases h0 : i0 = ⟨0, Nat.zero_lt_succ k⟩
    · subst h0
      simp only [ite_true]
      have hrest : (fun i : Fin k => if i.succ = ⟨0, Nat.zero_lt_succ k⟩ then c else 0) = 0 := by
        funext i; simp [Fin.succ_ne_zero]
      rw [hrest]
      change c + coordSum k 0 = c
      rw [map_zero]; omega
    · rw [if_neg (Ne.symm h0), Int.zero_add]
      have hpos : 0 < i0.val := by
        by_contra hle; exact h0 (Fin.ext (by dsimp; omega))
      let i0' : Fin k := ⟨i0.val - 1, by omega⟩
      have hi0 : i0 = i0'.succ := Fin.ext (by simp [i0']; omega)
      have heq : (fun i : Fin k => if i.succ = i0 then c else 0) =
          (fun i : Fin k => if i = i0' then c else 0) := by
        funext i
        rw [hi0]
        by_cases h : i = i0'
        · subst h; simp
        · have : i.succ ≠ i0'.succ := fun h' => h (Fin.succ_inj.mp h')
          simp [h, this]
      rw [heq]
      exact ih i0'

private lemma finSum_append_last {k : Nat} (f : Fin (k + 1) → Int) :
    finSum f = finSum (fun i : Fin k => f ⟨i.val, by omega⟩) + f ⟨k, Nat.lt_succ_self k⟩ := by
  induction k with
  | zero => simp [finSum]
  | succ m ih =>
    change f ⟨0, by omega⟩ + finSum (fun i : Fin (m + 1) => f i.succ) =
      (f ⟨0, by omega⟩ + finSum (fun i : Fin m => f ⟨i.succ.val, by omega⟩)) + f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
    rw [ih (fun i => f i.succ)]
    have h1 : (fun i : Fin m => f (⟨i.val, by omega⟩ : Fin (m + 1)).succ) =
        (fun i : Fin m => f ⟨i.succ.val, by omega⟩) := by
      funext i; congr 1
    have h2 : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).succ = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
    rw [h1, h2]
    omega

private lemma part3 (h r : Nat) (hr : 1 ≤ r) (m : Fin r → Nat) (hm : ∀ i : Fin r, 2 ≤ m i) :
    Function.Surjective (mvEvenMap r m) ∧
    Nonempty ((mvEvenMap r m).ker ≃+ (Int × ((i : Fin r) → Fin (m i - 1) → Int))) ∧
    Nonempty ((mvOddMap h r).ker ≃+ (Fin (2 * h) → Int)) ∧
    Function.Surjective (coordSum r) ∧
    (∀ y : Fin r → Int, coordSum r y = 0 ↔ ∃ x, mvOddMap h r x = y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Surjectivity of mvEvenMap
    intro y
    refine ⟨(0, fun i j => if j = ⟨0, by have := hm i; omega⟩ then -y i else 0), ?_⟩
    funext i
    show (0 : Int) - finSum (fun j : Fin (m i) => if j = ⟨0, by have := hm i; omega⟩ then -y i else 0) = y i
    rw [finSum_single]
    omega
  · -- Kernel of mvEvenMap ≃+ Int × ((i : Fin r) → Fin (m i - 1) → Int)
    let toFun : (mvEvenMap r m).ker → Int × ((i : Fin r) → Fin (m i - 1) → Int) :=
      fun x => (x.1.1, fun i j => x.1.2 i ⟨j.val + 1, by omega⟩)
    let invFun : Int × ((i : Fin r) → Fin (m i - 1) → Int) → (mvEvenMap r m).ker :=
      fun p => ⟨(p.1, fun i j =>
        if hj : j.val = 0 then p.1 - finSum (p.2 i)
        else p.2 i ⟨j.val - 1, by omega⟩), by
        rw [AddMonoidHom.mem_ker]
        funext i
        show p.1 - finSum (fun j : Fin (m i) =>
          if hj : j.val = 0 then p.1 - finSum (p.2 i) else p.2 i ⟨j.val - 1, by omega⟩) = 0
        have hmi : m i = (m i - 1) + 1 := by have := hm i; omega
        have hsum : ∀ (n k : Nat) (hk : n = k + 1) (c : Int) (w : Fin k → Int),
            finSum (fun j : Fin n =>
              if hj : j.val = 0 then c - finSum w else w ⟨j.val - 1, by omega⟩) = c := by
          intro n k hk c w
          subst hk
          simp only [finSum, ↓reduceDIte]
          have hrest : (fun j : Fin k => if hj : j.succ.val = 0 then c - finSum w else w ⟨j.succ.val - 1, by omega⟩) = w := by
            funext j; simp [Fin.val_succ]
          rw [hrest]; omega
        rw [hsum (m i) (m i - 1) hmi p.1 (p.2 i)]; omega⟩
    refine ⟨{
      toFun := toFun
      invFun := invFun
      left_inv := fun ⟨⟨c, v⟩, hker⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · funext i j
          dsimp only [toFun, invFun]
          by_cases hj : j.val = 0
          · simp only [hj, ↓reduceDIte]
            rw [AddMonoidHom.mem_ker] at hker
            have hi := congrFun hker i
            change c - finSum (v i) = 0 at hi
            have hmi : m i = (m i - 1) + 1 := by have := hm i; omega
            have hsum : ∀ (n k : Nat) (hk : n = k + 1) (f : Fin n → Int),
                finSum f = f ⟨0, by omega⟩ + finSum (fun t : Fin k => f ⟨t.val + 1, by omega⟩) := by
              intro n k hk f; subst hk; rfl
            rw [hsum (m i) (m i - 1) hmi (v i)] at hi
            have hj0 : j = ⟨0, by have := hm i; omega⟩ := Fin.ext hj
            rw [hj0]; omega
          · simp only [hj, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨c, w⟩ => by
        apply Prod.ext
        · rfl
        · funext i j
          dsimp only [toFun, invFun]
          simp
      map_add' := fun _ _ => rfl
    }⟩
  · -- Kernel of mvOddMap ≃+ (Fin (2 * h) → Int)
    let toFun : (mvOddMap h r).ker → (Fin (2 * h) → Int) := fun x => x.1.1
    let invFun : (Fin (2 * h) → Int) → (mvOddMap h r).ker := fun a =>
      ⟨(a, 0), by
        rw [AddMonoidHom.mem_ker]
        funext i
        dsimp only [mvOddMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        split
        · rfl
        · change -coordSum (r - 1) 0 = 0; rw [map_zero]; rfl⟩
    refine ⟨{
      toFun := toFun
      invFun := invFun
      left_inv := fun ⟨⟨a, u⟩, hker⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · funext j
          rw [AddMonoidHom.mem_ker] at hker
          have hj := congrFun hker ⟨j.val, by omega⟩
          dsimp only [mvOddMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hj
          rw [dif_pos j.isLt] at hj
          exact hj.symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
    }⟩
  · -- Surjectivity of coordSum r
    intro z
    refine ⟨fun i => if i = ⟨0, by omega⟩ then z else 0, ?_⟩
    exact finSum_single ⟨0, by omega⟩ z
  · -- Exactness: coordSum r y = 0 ↔ ∃ x, mvOddMap h r x = y
    intro y
    have hr1 : r = (r - 1) + 1 := by omega
    have hsplit : ∀ (k : Nat) (hk : r = k + 1) (f : Fin r → Int),
        finSum f = finSum (fun i : Fin k => f ⟨i.val, by omega⟩) + f ⟨k, by omega⟩ := by
      intro k hk f; subst hk; exact finSum_append_last f
    constructor
    · intro hy
      refine ⟨(0, fun i => y ⟨i.val, by omega⟩), ?_⟩
      funext i
      dsimp only [mvOddMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      by_cases hi : i.val < r - 1
      · rw [dif_pos hi]
      · rw [dif_neg hi]
        have hilast : i = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hilast]
        have hs := hsplit (r - 1) hr1 y
        change finSum y = 0 at hy
        omega
    · rintro ⟨⟨a, u⟩, rfl⟩
      change finSum (mvOddMap h r (a, u)) = 0
      rw [hsplit (r - 1) hr1 (mvOddMap h r (a, u))]
      have h1 : (fun i : Fin (r - 1) => mvOddMap h r (a, u) ⟨i.val, by omega⟩) = u := by
        funext i
        dsimp only [mvOddMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [dif_pos i.isLt]
      have h2 : mvOddMap h r (a, u) ⟨r - 1, by omega⟩ = -finSum u := by
        dsimp only [mvOddMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [dif_neg (by omega)]
      rw [h1, h2]
      omega

-- ============================================================================
-- Part 4: Equivariant Euler characteristic excess
-- ============================================================================

private lemma part4 :
    (∀ h : Nat, ∀ m : List Nat,
      (rankKG0 m : Int) - (rankKG1 h : Int) = bredonEulerChar h + (isotropyExcess m : Int)) ∧
    (∀ m : List Nat, isHurwitzTriple m →
      rankKG0 m = 11 ∧ rankKG1 0 = 0 ∧ isotropyExcess m = 9) := by
  refine ⟨fun h m => by unfold rankKG0 rankKG1 bredonEulerChar; omega, ?_⟩
  intro m hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end OMA.P_mo_459654

theorem OMA.solution : type_of% @OMA.S_mo_459654.main :=
  ⟨OMA.P_mo_459654.part1,
   ⟨OMA.P_mo_459654.part2_bound, OMA.P_mo_459654.part2_sharp⟩,
   OMA.P_mo_459654.part3,
   OMA.P_mo_459654.part4⟩

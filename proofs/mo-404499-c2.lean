import OMAStatements.S_mo_404499_c2
import Mathlib

namespace W12c
open OMA.S_mo_404499_c2

lemma quad {A B C a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : A * a ^ 2 + B * a + C = 0) (hb : A * b ^ 2 + B * b + C = 0) (hc : A * c ^ 2 + B * c + C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have h1 : A * (a + b) + B = 0 := mul_left_cancel₀ (sub_ne_zero.2 hab) (by linear_combination ha - hb)
  have h2 : A * (a + c) + B = 0 := mul_left_cancel₀ (sub_ne_zero.2 hac) (by linear_combination ha - hc)
  have h3 : A = 0 := mul_left_cancel₀ (sub_ne_zero.2 hbc) (by linear_combination h1 - h2)
  have h4 : B = 0 := by simpa [h3] using h1
  exact ⟨h3, h4, by simpa [h3, h4] using ha⟩

lemma key {S : Finset ℂ} (hS : IsConfig S) : ∃ p q r : ℂ,
    (∀ z, z ∈ S ↔ z ^ 4 + p * z ^ 2 + q * z + r = 0) ∧ (q ≠ 0 ∨ r ≠ 0) ∧
    ∀ w, w ∈ stab S ↔ w ^ 2 * p = p ∧ w ^ 3 * q = q ∧ w ^ 4 * r = r := by
  obtain ⟨hc, hs⟩ := hS
  obtain ⟨a, T, haT, rfl, hT⟩ := Finset.card_eq_succ.1 hc
  obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_three.1 hT
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at haT
  obtain ⟨hab, hac, had⟩ := haT
  rw [Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_pair hcd] at hs
  set S : Finset ℂ := insert a {b, c, d} with hSdef
  have hd : d = -(a + b + c) := by linear_combination hs
  let p := a*b+a*c+a*d+b*c+b*d+c*d
  let q := -(a*b*c+a*b*d+a*c*d+b*c*d)
  let r := a*b*c*d
  have hP : ∀ z, z ^ 4 + p * z ^ 2 + q * z + r = (z - a) * ((z - b) * ((z - c) * (z - d))) := by
    intro z; simp only [p, q, r]; linear_combination z ^ 3 * hs
  have hm : ∀ z, z ∈ S ↔ z ^ 4 + p * z ^ 2 + q * z + r = 0 := by
    intro z; rw [hP]; simp [S, sub_eq_zero]
  have hz : q ≠ 0 ∨ r ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨hq, hr⟩ := h
    have hq' : a*b*c+a*b*d+a*c*d+b*c*d = 0 := neg_eq_zero.1 hq
    have hr' : a*b*c*d = 0 := hr
    have : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 := by simpa [or_assoc] using hr'
    have three : ∀ x y z t : ℂ, t = 0 → t ≠ x → t ≠ y → t ≠ z → x * (y * z) = 0 → False := by
      intro x y z t ht h1 h2 h3 h
      rcases mul_eq_zero.1 h with h | h
      · exact h1 (ht.trans h.symm)
      · rcases mul_eq_zero.1 h with h | h
        · exact h2 (ht.trans h.symm)
        · exact h3 (ht.trans h.symm)
    rcases this with h | h | h | h
    · exact three b c d a h hab hac had (by linear_combination hq' - (b*c+b*d+c*d)*h)
    · exact three a c d b h (Ne.symm hab) hbc hbd (by linear_combination hq' - (a*c+a*d+c*d)*h)
    · exact three a b d c h (Ne.symm hac) (Ne.symm hbc) hcd (by linear_combination hq' - (a*b+a*d+b*d)*h)
    · exact three a b c d h (Ne.symm had) (Ne.symm hbd) (Ne.symm hcd) (by linear_combination hq' - (a*b+a*c+b*c)*h)
  refine ⟨p, q, r, hm, hz, fun w => ⟨fun hw => ?_, fun ⟨h2, h3, h4⟩ => ?_⟩⟩
  · have hw' : (fun z => w * z) '' (S : Set ℂ) = S := hw
    have hmap : ∀ z ∈ S, w * z ∈ S := fun z hz => by
      have : w * z ∈ (S : Set ℂ) := hw' ▸ Set.mem_image_of_mem (fun z => w * z) (by exact_mod_cast hz)
      exact_mod_cast this
    have w0 : w ≠ 0 := by
      rintro rfl
      have : ∀ z ∈ S, z = 0 := by
        intro z hz
        have : z ∈ (fun z => (0:ℂ) * z) '' (S : Set ℂ) := hw'.symm ▸ (by exact_mod_cast hz)
        obtain ⟨y, _, hy⟩ := this
        simpa using hy.symm
      exact hab ((this a (by simp [S])).trans (this b (by simp [S])).symm)
    have e : ∀ z ∈ S, (p * (w ^ 2 - w ^ 4)) * z ^ 2 + (q * (w - w ^ 4)) * z + r * (1 - w ^ 4) = 0 := by
      intro z hz
      have h1 := (hm _).1 hz
      have h2 := (hm _).1 (hmap z hz)
      linear_combination h2 - w ^ 4 * h1
    obtain ⟨e1, e2, e3⟩ := quad hab hac hbc (e a (by simp [S])) (e b (by simp [S])) (e c (by simp [S]))
    refine ⟨mul_left_cancel₀ (pow_ne_zero 2 w0) ?_, mul_left_cancel₀ w0 ?_, ?_⟩
    · linear_combination -e1
    · linear_combination -e2
    · linear_combination -e3
  · have w0 : w ≠ 0 := by
      rintro rfl
      simp at h3 h4
      rcases hz with h | h
      · exact h h3.symm
      · exact h h4.symm
    have hsub : S.image (fun z => w * z) ⊆ S := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      have h1 := (hm _).1 hz
      rw [hm]
      linear_combination w ^ 4 * h1 - w ^ 2 * z ^ 2 * h2 - w * z * h3 - h4
    have := Finset.eq_of_subset_of_card_le hsub
      (Finset.card_image_of_injective S (mul_right_injective₀ w0)).ge
    change (fun z => w * z) '' (S : Set ℂ) = S
    exact_mod_cast this

lemma exists_omega : ∃ w : ℂ, w ^ 3 = 1 ∧ w ≠ 1 := by
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  exact ⟨_, h.pow_eq_one, h.ne_one (by norm_num)⟩

lemma fix {w p : ℂ} (h : w * p = p) (hw : w ≠ 1) : p = 0 := by
  have : (w - 1) * p = 0 := by linear_combination h
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hw)

lemma unfix {w p : ℂ} (h : w * p = p) (hp : p ≠ 0) : w = 1 := by
  by_contra hw; exact hp (fix h hw)

lemma I_sq_ne : (Complex.I) ^ 2 ≠ 1 := by rw [Complex.I_sq]; norm_num
lemma I_cu_ne : (Complex.I) ^ 3 ≠ 1 := by
  rw [Complex.I_pow_three]; intro h; simpa using congrArg Complex.re h

end W12c

open OMA.S_mo_404499_c2 W12c in
theorem OMA.solution : type_of% @OMA.S_mo_404499_c2.main := by
  intro S hS
  obtain ⟨p, q, r, hm, hqr, hw⟩ := key hS
  obtain ⟨ω, ω3, ω1⟩ := exists_omega
  have ω2 : ω ^ 2 ≠ 1 := fun h => ω1 (by linear_combination ω3 - ω * h)
  have ω4 : ω ^ 4 ≠ 1 := fun h => ω1 (by linear_combination h - ω * ω3)
  have S4 : p = 0 → q = 0 → stab S = {w | w ^ 4 = 1} := by
    intro hp hq
    have hr : r ≠ 0 := hqr.resolve_left (by simp [hq])
    ext w; rw [hw]
    exact ⟨fun h => unfix h.2.2 hr, fun h => ⟨by simp [hp], by simp [hq], by rw [show w ^ 4 = 1 from h, one_mul]⟩⟩
  have S3 : p = 0 → r = 0 → stab S = {w | w ^ 3 = 1} := by
    intro hp hr
    have hq : q ≠ 0 := hqr.resolve_right (by simp [hr])
    ext w; rw [hw]
    exact ⟨fun h => unfix h.2.1 hq, fun h => ⟨by simp [hp], by rw [show w ^ 3 = 1 from h, one_mul], by simp [hr]⟩⟩
  have S2 : p ≠ 0 → q = 0 → stab S = {w | w ^ 2 = 1} := by
    intro hp hq
    ext w; rw [hw]
    refine ⟨fun h => unfix h.1 hp, fun h => ?_⟩
    have h : w ^ 2 = 1 := h
    exact ⟨by rw [h, one_mul], by simp [hq], by linear_combination (w ^ 2 + 1) * r * h⟩
  have S1 : q ≠ 0 → (p ≠ 0 ∨ r ≠ 0) → stab S = {w | w ^ 1 = 1} := by
    intro hq hpr
    ext w; rw [hw]
    refine ⟨fun ⟨h2, h3, h4⟩ => ?_, fun h => ?_⟩
    · have h3 := unfix h3 hq
      change w ^ 1 = 1
      rcases hpr with h | h
      · have h2 := unfix h2 h
        linear_combination h3 - w * h2
      · have h4 := unfix h4 h
        linear_combination h4 - w * h3
    · have h : w = 1 := by simpa using h
      simp [h]
  have hI : stab S = {w | w ^ 4 = 1} → p = 0 ∧ q = 0 := by
    intro h
    have : Complex.I ∈ stab S := by rw [h]; exact Complex.I_pow_four
    obtain ⟨h2, h3, -⟩ := (hw _).1 this
    exact ⟨fix h2 I_sq_ne, fix h3 I_cu_ne⟩
  refine ⟨?_, ⟨fun h => ?_, fun ⟨a, ha, h⟩ => ?_⟩, ⟨fun h => ?_, fun ⟨a, ha, h⟩ => ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · by_cases hq : q = 0
    · by_cases hp : p = 0
      · exact ⟨4, by norm_num, le_rfl, S4 hp hq⟩
      · exact ⟨2, by norm_num, by norm_num, S2 hp hq⟩
    · by_cases hpr : p ≠ 0 ∨ r ≠ 0
      · exact ⟨1, le_rfl, by norm_num, S1 hq hpr⟩
      · push Not at hpr
        exact ⟨3, by norm_num, by norm_num, S3 hpr.1 hpr.2⟩
  · obtain ⟨hp, hq⟩ := hI h
    have hr : r ≠ 0 := hqr.resolve_left (by simp [hq])
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-r) (n := 4) (by norm_num)
    refine ⟨a, ?_, fun z => ?_⟩
    · rintro rfl; apply hr; simpa using ha.symm
    · rw [hm, ha, hp, hq]
      constructor <;> intro h <;> linear_combination h
  · have hmem : Complex.I ∈ stab S := by
      change (fun z => Complex.I * z) '' (S : Set ℂ) = S
      ext z
      simp only [Set.mem_image, Finset.mem_coe, h]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [mul_pow, Complex.I_pow_four, one_mul, hy]
      · intro hz
        refine ⟨-Complex.I * z, ?_, ?_⟩
        · rw [← hz]; linear_combination z ^ 4 * Complex.I_pow_four
        · linear_combination -z * Complex.I_sq
    obtain ⟨h2, h3, -⟩ := (hw _).1 hmem
    exact S4 (fix h2 I_sq_ne) (fix h3 I_cu_ne)
  · have : ω ∈ stab S := by rw [h]; exact ω3
    obtain ⟨h2, -, h4⟩ := (hw _).1 this
    have hp := fix h2 ω2
    have hr := fix h4 ω4
    have hq : q ≠ 0 := hqr.resolve_right (by simp [hr])
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-q) (n := 3) (by norm_num)
    refine ⟨a, ?_, fun z => ?_⟩
    · rintro rfl; apply hq; simpa using ha.symm
    · rw [hm, ha, hp, hr, show z ^ 4 + 0 * z ^ 2 + q * z + 0 = z * (z ^ 3 + q) by ring, mul_eq_zero,
        eq_neg_iff_add_eq_zero]
  · have hmem : ω ∈ stab S := by
      change (fun z => ω * z) '' (S : Set ℂ) = S
      ext z
      simp only [Set.mem_image, Finset.mem_coe, h]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases hy with hy | hy
        · left; simp [hy]
        · right; rw [mul_pow, ω3, one_mul, hy]
      · intro hz
        refine ⟨ω ^ 2 * z, ?_, ?_⟩
        · rcases hz with hz | hz
          · left; simp [hz]
          · right; rw [← hz]; linear_combination (ω ^ 3 + 1) * z ^ 3 * ω3
        · linear_combination z * ω3
    obtain ⟨h2, -, h4⟩ := (hw _).1 hmem
    exact S3 (fix h2 ω2) (fix h4 ω4)
  · have hneg : (-1 : ℂ) ∈ stab S := by rw [h]; exact (by norm_num : (-1 : ℂ) ^ 2 = 1)
    have hq : q = 0 := fix ((hw _).1 hneg).2.1 (by norm_num)
    have hr : r ≠ 0 := hqr.resolve_left (by simp [hq])
    have hp : p ≠ 0 := by
      intro hp
      have h4 : Complex.I ∈ stab S := by rw [S4 hp hq]; exact Complex.I_pow_four
      rw [h] at h4; exact I_sq_ne h4
    have n0 : ∀ z ∈ S, z ≠ 0 := by
      rintro z hz rfl; apply hr; simpa using (hm 0).1 hz
    have nn : ∀ z ∈ S, -z ∈ S := by
      intro z hz; rw [hm] at hz ⊢; rw [hq] at hz ⊢; linear_combination hz
    have ne : ∀ z : ℂ, z ≠ 0 → z ≠ -z := fun z hz h => hz (by linear_combination h / 2)
    obtain ⟨u, hu⟩ : S.Nonempty := Finset.card_pos.1 (by rw [hS.1]; norm_num)
    obtain ⟨v, hv, hv'⟩ : ∃ v ∈ S, v ∉ ({u, -u} : Finset ℂ) := by
      by_contra hcon
      push Not at hcon
      have := Finset.card_le_card (show S ⊆ {u, -u} from hcon)
      have h2 := Finset.card_le_two (a := u) (b := -u)
      rw [hS.1] at this; omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv'
    have u0 := n0 u hu
    have v0 := n0 v hv
    have huv : u ^ 2 ≠ v ^ 2 := by
      intro h
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
      · exact hv'.1 h.symm
      · exact hv'.2 (by rw [h, neg_neg])
    have hsum : u ^ 2 + v ^ 2 + p = 0 := by
      have h1 := (hm u).1 hu
      have h2 := (hm v).1 hv
      rw [hq] at h1 h2
      exact mul_left_cancel₀ (sub_ne_zero.2 huv) (by linear_combination h1 - h2)
    refine ⟨u, v, u0, v0, huv, fun h => hp (by linear_combination hsum - h), ?_⟩
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [hu, nn _ hu, hv, nn _ hv]
    · rw [hS.1]
      have h1 : u ≠ v := fun h => hv'.1 h.symm
      have h2 : u ≠ -v := fun h => hv'.2 (by rw [h, neg_neg])
      have h3 : -u ≠ v := fun h => hv'.2 h.symm
      have h4 : -u ≠ -v := fun h => h1 (neg_injective h)
      rw [Finset.card_insert_of_notMem (by simp [ne u u0, h1, h2]),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h3, h4⟩),
        Finset.card_pair (ne v v0)]
  · rintro ⟨u, v, u0, v0, h1, h2, hSe⟩
    have hm' : ∀ z, z ∈ S ↔ z = u ∨ z = -u ∨ z = v ∨ z = -v := by intro z; rw [hSe]; simp
    have hmem : (-1 : ℂ) ∈ stab S := by
      change (fun z => (-1 : ℂ) * z) '' (S : Set ℂ) = S
      have hs : ∀ z, z ∈ S → -z ∈ S := by
        intro z; rw [hm', hm']
        rintro (rfl | rfl | rfl | rfl) <;> simp
      ext z
      simp only [Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hs y hy
      · intro hz; exact ⟨-z, hs z hz, by ring⟩
    have hq : q = 0 := fix ((hw _).1 hmem).2.1 (by norm_num)
    refine S2 (fun hp => ?_) hq
    have h4 : Complex.I ∈ stab S := by rw [S4 hp hq]; exact Complex.I_pow_four
    have h4 : (fun z => Complex.I * z) '' (S : Set ℂ) = S := h4
    have h5 : Complex.I * u ∈ (S : Set ℂ) := h4 ▸ Set.mem_image_of_mem (fun z => Complex.I * z)
      (by exact_mod_cast (hm' u).2 (Or.inl rfl))
    have h6 := (hm' _).1 (by exact_mod_cast h5)
    have hsq : (Complex.I * u) ^ 2 = -u ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
    have u2 : u ^ 2 ≠ 0 := pow_ne_zero 2 u0
    rcases h6 with h | h | h | h <;> rw [h] at hsq
    · exact u2 (by linear_combination hsq / 2)
    · exact u2 (by linear_combination hsq / 2)
    · exact h2 (by linear_combination hsq)
    · exact h2 (by linear_combination hsq)

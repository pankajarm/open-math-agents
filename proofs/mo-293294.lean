import OMAStatements.S_mo_293294
import Mathlib

namespace W293
open OMA.S_mo_293294 Finset Filter Topology

noncomputable def G {n : ℕ} (α β : ℝ) (p q : Fin n → ℝ) : ℝ :=
  ∑ u : Fin n → Bool, min (α * mass p u) (β * mass (fun i => 1 - q i) u)

lemma bern_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (b : Bool) : 0 ≤ bern x b := by
  cases b <;> simp [bern] <;> linarith

lemma mass_nonneg {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (u : Fin n → Bool) :
    0 ≤ mass p u :=
  Finset.prod_nonneg (fun i _ => bern_nonneg (hp i).1 (hp i).2 (u i))

lemma mass_succ {n : ℕ} (p : Fin (n+1) → ℝ) (b : Bool) (u : Fin n → Bool) :
    mass p (Fin.cons b u) = bern (p 0) b * mass (fun i => p i.succ) u := by
  simp [mass, Fin.prod_univ_succ]

lemma sum_succ {n : ℕ} (F : (Fin (n+1) → Bool) → ℝ) :
    ∑ u, F u = ∑ b : Bool, ∑ u : Fin n → Bool, F (Fin.cons b u) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool)).symm _ _ (fun u => by simp)

lemma single (A B p q q' : ℝ) (_hA : 0 ≤ A) (hB : 0 ≤ B) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hqq : q ≤ q') (hq' : q' ≤ 1 - p) :
    min (A * p) (B * (1 - q)) + min (A * (1 - p)) (B * q) ≤
      min (A * p) (B * (1 - q')) + min (A * (1 - p)) (B * q') := by
  have a1 := min_le_left (A * p) (B * (1 - q))
  have a2 := min_le_right (A * p) (B * (1 - q))
  have a3 := min_le_left (A * (1 - p)) (B * q)
  have a4 := min_le_right (A * (1 - p)) (B * q)
  set L := min (A * p) (B * (1 - q)) + min (A * (1 - p)) (B * q) with hL
  have hLA : L ≤ A := by linarith
  have hLB : L ≤ B := by linarith
  have k1 : 0 ≤ (A - L) * (1 - p) := mul_nonneg (by linarith) (by linarith)
  have k2 : 0 ≤ (B - L) * p := mul_nonneg (by linarith) hp0
  have k3 : B * q ≤ B * q' := mul_le_mul_of_nonneg_left hqq hB
  have k4 : B * q' ≤ B * (1 - p) := mul_le_mul_of_nonneg_left hq' hB
  rcases min_cases (A * p) (B * (1 - q')) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases min_cases (A * (1 - p)) (B * q') with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rw [h1, h2] <;> nlinarith

lemma G_succ {n : ℕ} (α β : ℝ) (p q : Fin (n+1) → ℝ) :
    G α β p q = ∑ b : Bool, G (α * bern (p 0) b) (β * bern (1 - q 0) b)
      (fun i => p i.succ) (fun i => q i.succ) := by
  rw [G, sum_succ]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [G]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [mass_succ, mass_succ]
  simp only [mul_assoc]

lemma G_mono : ∀ (n : ℕ) (p q q' : Fin n → ℝ),
    (∀ i, 0 ≤ p i ∧ p i ≤ 1 ∧ 0 ≤ q i ∧ q i ≤ q' i ∧ q' i ≤ 1 - p i) →
    ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → G α β p q ≤ G α β p q'
  | 0, p, q, q', _, α, β, _, _ => le_of_eq (by simp [G, mass])
  | n+1, p, q, q', h, α, β, hα, hβ => by
    have ht : ∀ i : Fin n, 0 ≤ p i.succ ∧ p i.succ ≤ 1 ∧ 0 ≤ q i.succ ∧ q i.succ ≤ q' i.succ ∧
        q' i.succ ≤ 1 - p i.succ := fun i => h i.succ
    obtain ⟨h0, h1, h2, h3, h4⟩ := h 0
    have hpt : ∀ i : Fin n, 0 ≤ p i.succ ∧ p i.succ ≤ 1 := fun i => ⟨(ht i).1, (ht i).2.1⟩
    have hqt : ∀ i : Fin n, 0 ≤ 1 - q i.succ ∧ 1 - q i.succ ≤ 1 := fun i =>
      ⟨by linarith [(ht i).2.2.2.1, (ht i).2.2.2.2, (ht i).1], by linarith [(ht i).2.2.1]⟩
    rw [G_succ, G_succ]
    calc ∑ b : Bool, G (α * bern (p 0) b) (β * bern (1 - q 0) b)
          (fun i => p i.succ) (fun i => q i.succ)
        ≤ ∑ b : Bool, G (α * bern (p 0) b) (β * bern (1 - q' 0) b)
          (fun i => p i.succ) (fun i => q i.succ) := by
          simp only [G]
          rw [Finset.sum_comm, Finset.sum_comm (γ := Bool)]
          apply Finset.sum_le_sum
          intro u _
          simp only [Fintype.sum_bool, bern, if_true, Bool.false_eq_true, if_false]
          have X0 := mass_nonneg _ hpt u
          have Y0 := mass_nonneg _ hqt u
          have := single (α * mass (fun i => p i.succ) u) (β * mass (fun i => 1 - q i.succ) u)
            (p 0) (q 0) (q' 0) (mul_nonneg hα X0) (mul_nonneg hβ Y0) h0 h1 h3 h4
          have e1 : ∀ r : ℝ, α * r * mass (fun i => p i.succ) u =
              α * mass (fun i => p i.succ) u * r := fun r => by ring
          have e2 : ∀ r : ℝ, β * r * mass (fun i => 1 - q i.succ) u =
              β * mass (fun i => 1 - q i.succ) u * r := fun r => by ring
          simp only [e1, e2, sub_sub_cancel]
          exact this
      _ ≤ ∑ b : Bool, G (α * bern (p 0) b) (β * bern (1 - q' 0) b)
          (fun i => p i.succ) (fun i => q' i.succ) := by
          apply Finset.sum_le_sum
          intro b _
          exact G_mono n _ _ _ ht _ _ (mul_nonneg hα (bern_nonneg h0 h1 b))
            (mul_nonneg hβ (bern_nonneg (by linarith) (by linarith) b))

lemma risk_mono {n : ℕ} (p q q' : Fin n → ℝ)
    (h : ∀ i, 0 ≤ p i ∧ p i ≤ 1 ∧ 0 ≤ q i ∧ q i ≤ q' i ∧ q' i ≤ 1 - p i) :
    risk p q ≤ risk p q' := by
  have := G_mono n p q q' h 1 1 zero_le_one zero_le_one
  simp only [G, one_mul] at this
  unfold risk
  linarith


lemma env_ge (L : Finset (ℝ × ℝ)) (x : ℝ) (l : ℝ × ℝ) (hl : l = (0, 0) ∨ l ∈ L) :
    l.1 * x + l.2 ≤ envelope L x := by
  classical
  unfold envelope
  exact Finset.le_sup' (fun l : ℝ × ℝ => l.1 * x + l.2) (Finset.mem_insert.2 hl)

lemma env_le (L : Finset (ℝ × ℝ)) (x c : ℝ) (h0 : 0 ≤ c) (h : ∀ l ∈ L, l.1 * x + l.2 ≤ c) :
    envelope L x ≤ c := by
  classical
  unfold envelope
  refine Finset.sup'_le _ _ (fun l hl => ?_)
  rcases Finset.mem_insert.1 hl with rfl | hl
  · simpa using h0
  · exact h l hl

lemma env_nonneg (L : Finset (ℝ × ℝ)) (x : ℝ) : 0 ≤ envelope L x := by
  have := env_ge L x (0, 0) (Or.inl rfl)
  simpa using this

lemma env_cont (L : Finset (ℝ × ℝ)) : Continuous (envelope L) := by
  classical
  unfold envelope
  exact Continuous.finset_sup'_apply _ (fun l _ => by fun_prop)

lemma env_convex (L : Finset (ℝ × ℝ)) : ConvexOn ℝ Set.univ (envelope L) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  classical
  have hx := fun l (hl : l = ((0:ℝ), (0:ℝ)) ∨ l ∈ L) => env_ge L x l hl
  have hy := fun l (hl : l = ((0:ℝ), (0:ℝ)) ∨ l ∈ L) => env_ge L y l hl
  show envelope L (a * x + b * y) ≤ a * envelope L x + b * envelope L y
  unfold envelope
  refine Finset.sup'_le _ _ (fun l hl => ?_)
  have h1 := hx l (Finset.mem_insert.1 hl)
  have h2 := hy l (Finset.mem_insert.1 hl)
  unfold envelope at h1 h2
  have e : l.1 * (a * x + b * y) + l.2 = a * (l.1 * x + l.2) + b * (l.1 * y + l.2) := by
    have : l.2 = (a + b) * l.2 := by rw [hab, one_mul]
    linear_combination this
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

lemma risk_nonneg {n : ℕ} (p q : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) : 0 ≤ risk p q := by
  unfold risk
  refine div_nonneg (Finset.sum_nonneg (fun u _ => le_min (mass_nonneg p hp u)
    (mass_nonneg _ (fun i => ⟨by linarith [(hq i).2], by linarith [(hq i).1]⟩) u))) (by norm_num)

lemma bern_cont {X : Type*} [TopologicalSpace X] {g : X → ℝ} (hg : Continuous g) (b : Bool) :
    Continuous (fun y => bern (g y) b) := by
  cases b <;> simp only [bern, Bool.false_eq_true, if_false, if_true] <;> fun_prop

lemma risk_cont {n : ℕ} {X : Type*} [TopologicalSpace X] (p q : X → Fin n → ℝ)
    (hp : ∀ i, Continuous fun y => p y i) (hq : ∀ i, Continuous fun y => q y i) :
    Continuous (fun y => risk (p y) (q y)) := by
  unfold risk mass
  refine Continuous.div_const (continuous_finsetSum _ (fun u _ => Continuous.min ?_ ?_)) _
  · exact continuous_finsetProd _ (fun i _ => bern_cont (hp i) (u i))
  · exact continuous_finsetProd _ (fun i _ => bern_cont (continuous_const.sub (hq i)) (u i))

/-- three-point convexity -/
lemma conv3 {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc 0 1) f) {x y z : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) (hxy : x < y) (hyz : y < z) :
    f y * (z - x) ≤ (z - y) * f x + (y - x) * f z := by
  have hzx : 0 < z - x := by linarith
  have hsum : (z - y) / (z - x) + (y - x) / (z - x) = 1 := by field_simp; ring
  have := hf.2 hx hz (show (0:ℝ) ≤ (z - y) / (z - x) from div_nonneg (by linarith) hzx.le)
    (show (0:ℝ) ≤ (y - x) / (z - x) from div_nonneg (by linarith) hzx.le) hsum
  have hne : z - x ≠ 0 := hzx.ne'
  have e : ((z - y) / (z - x)) • x + ((y - x) / (z - x)) • z = y := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e] at this
  simp only [smul_eq_mul] at this
  have e2 : (z - y) / (z - x) * f x + (y - x) / (z - x) * f z =
      ((z - y) * f x + (y - x) * f z) / (z - x) := by field_simp
  rw [e2, le_div_iff₀ hzx] at this
  exact this

noncomputable def line (f : ℝ → ℝ) (a b : ℝ) : ℝ × ℝ :=
  ((f b - f a) / (b - a), (b * f a - a * f b) / (b - a))

lemma line_val (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) (z : ℝ) :
    (line f a b).1 * z + (line f a b).2 = ((b - z) * f a + (z - a) * f b) / (b - a) := by
  have : b - a ≠ 0 := by linarith
  simp only [line]
  field_simp
  ring

lemma chord_ge {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc 0 1) f) {a b z : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) (hab : a < b) (h1 : a ≤ z) (h2 : z ≤ b) :
    f z ≤ (line f a b).1 * z + (line f a b).2 := by
  rw [line_val f hab, le_div_iff₀ (by linarith)]
  rcases eq_or_lt_of_le h1 with rfl | h1
  · nlinarith
  rcases eq_or_lt_of_le h2 with rfl | h2
  · nlinarith
  have := conv3 hf ha hb h1 h2
  linarith

lemma chord_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc 0 1) f) {a b z : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hab : a < b) (h : z ≤ a ∨ b ≤ z) :
    (line f a b).1 * z + (line f a b).2 ≤ f z := by
  rw [line_val f hab, div_le_iff₀ (by linarith)]
  rcases h with h | h
  · rcases eq_or_lt_of_le h with rfl | h
    · nlinarith
    have := conv3 hf hz hb h hab
    linarith
  · rcases eq_or_lt_of_le h with rfl | h
    · nlinarith
    have := conv3 hf ha hz hab h
    linarith

lemma chord_le_anti {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc 0 1) f)
    (hfa : ∀ z ∈ Set.Icc (0:ℝ) 1, f z ≤ 1 - z) {a b z : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hab : a < b) : (line f a b).1 * z + (line f a b).2 ≤ 1 - z := by
  by_cases h : z ≤ a ∨ b ≤ z
  · exact (chord_le hf ha hb hz hab h).trans (hfa z hz)
  rw [not_or, not_le, not_le] at h
  rw [line_val f hab, div_le_iff₀ (by linarith)]
  have h1 := hfa a ha
  have h2 := hfa b hb
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ b - z by linarith),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ z - a by linarith)]


lemma interp (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Icc 0 1) f)
    (hf01 : ∀ z ∈ Set.Icc (0:ℝ) 1, 0 ≤ f z ∧ f z ≤ 1) (hf1 : f 1 = 0)
    (hfa : ∀ z ∈ Set.Icc (0:ℝ) 1, f z ≤ 1 - z)
    (N : Finset ℝ) (hN : ∀ c ∈ N, c ∈ Set.Icc (0:ℝ) 1) (h0 : (0:ℝ) ∈ N) (h1 : (1:ℝ) ∈ N) :
    ∃ L : Finset (ℝ × ℝ), L.card ≤ N.card - 1 ∧
      (∀ z ∈ Set.Icc (0:ℝ) 1, f z ≤ envelope L z ∧ envelope L z ≤ 1 - z) ∧
      ∀ c ∈ N, envelope L c = f c := by
  classical
  let succ : ℝ → ℝ := fun a =>
    if h : (N.filter (fun c => a < c)).Nonempty then (N.filter (fun c => a < c)).min' h else 1
  have hs : ∀ a, a < 1 → a < succ a ∧ succ a ∈ N ∧ (∀ c ∈ N, a < c → succ a ≤ c) := by
    intro a ha
    have hne : (N.filter (fun c => a < c)).Nonempty := ⟨1, Finset.mem_filter.2 ⟨h1, ha⟩⟩
    simp only [succ, dif_pos hne]
    have hm := Finset.min'_mem _ hne
    rw [Finset.mem_filter] at hm
    exact ⟨hm.2, hm.1, fun c hc hac => Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hc, hac⟩)⟩
  let L := (N.filter (fun c => c < 1)).image (fun a => line f a (succ a))
  have hline : ∀ l ∈ L, ∃ a ∈ N, a < 1 ∧ l = line f a (succ a) := by
    intro l hl
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hl
    rw [Finset.mem_filter] at ha
    exact ⟨a, ha.1, ha.2, rfl⟩
  have hcard : L.card ≤ N.card - 1 := by
    refine Finset.card_image_le.trans ?_
    rw [← Finset.card_erase_of_mem h1]
    refine Finset.card_le_card (fun c hc => ?_)
    rw [Finset.mem_filter] at hc
    exact Finset.mem_erase.2 ⟨hc.2.ne, hc.1⟩
  have upper : ∀ z ∈ Set.Icc (0:ℝ) 1, envelope L z ≤ 1 - z := by
    intro z hz
    refine env_le L z _ (by linarith [hz.2]) (fun l hl => ?_)
    obtain ⟨a, haN, ha1, rfl⟩ := hline l hl
    exact chord_le_anti hf hfa (hN a haN) (hN _ (hs a ha1).2.1) hz (hs a ha1).1
  have node : ∀ c ∈ N, envelope L c ≤ f c := by
    intro c hc
    refine env_le L c _ (hf01 c (hN c hc)).1 (fun l hl => ?_)
    obtain ⟨a, haN, ha1, rfl⟩ := hline l hl
    refine chord_le hf (hN a haN) (hN _ (hs a ha1).2.1) (hN c hc) (hs a ha1).1 ?_
    by_cases hac : a < c
    · exact Or.inr ((hs a ha1).2.2 c hc hac)
    · exact Or.inl (not_lt.1 hac)
  have lower : ∀ z ∈ Set.Icc (0:ℝ) 1, f z ≤ envelope L z := by
    intro z hz
    rcases eq_or_lt_of_le hz.2 with hz1 | hz1
    · rw [hz1, hf1]; exact env_nonneg L 1
    have hne : (N.filter (fun c => c ≤ z)).Nonempty := ⟨0, Finset.mem_filter.2 ⟨h0, hz.1⟩⟩
    set a := (N.filter (fun c => c ≤ z)).max' hne with ha_def
    have ham := Finset.max'_mem _ hne
    rw [← ha_def, Finset.mem_filter] at ham
    have ha1 : a < 1 := lt_of_le_of_lt ham.2 hz1
    have hsz : z < succ a := by
      by_contra hcon
      rw [not_lt] at hcon
      have : succ a ≤ a := Finset.le_max' _ _ (Finset.mem_filter.2 ⟨(hs a ha1).2.1, hcon⟩)
      linarith [(hs a ha1).1]
    have hl : line f a (succ a) ∈ L :=
      Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ham.1, ha1⟩, rfl⟩
    exact (chord_ge hf (hN a ham.1) (hN _ (hs a ha1).2.1) (hs a ha1).1 ham.2 hsz.le).trans
      (env_ge L z _ (Or.inr hl))
  exact ⟨L, hcard, fun z hz => ⟨lower z hz, upper z hz⟩,
    fun c hc => le_antisymm (node c hc) (lower c (hN c hc))⟩

end W293

open W293 in
theorem OMA.solution : type_of% @OMA.S_mo_293294.main := by
  intro n hn t
  have : Nonempty OMA.S_mo_293294.Rate := ⟨⟨0, by norm_num, by norm_num⟩⟩
  constructor
  · rintro ⟨θ, f, hC, ht⟩
    obtain ⟨hθ0, hθ1, hfc, hfconv, hf0, hfθ, hf1, hf01⟩ := hC
    have hfa : ∀ z ∈ Set.Icc (0:ℝ) 1, f z ≤ 1 - z := by
      intro z hz
      have := hfconv.2 (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by norm_num)
        (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 by norm_num) (show (0:ℝ) ≤ 1 - z by linarith [hz.2])
        (show (0:ℝ) ≤ z from hz.1) (by ring)
      have e : (1 - z) • (0:ℝ) + z • (1:ℝ) = z := by simp
      rw [e, hf0, hf1] at this
      simp only [smul_eq_mul] at this
      linarith
    let F : (Fin n → OMA.S_mo_293294.Rate) → ℝ :=
      fun y => OMA.S_mo_293294.risk (fun i => (y i : ℝ)) (fun i => f (y i))
    have hFc : Continuous F := risk_cont _ _
      (fun i => continuous_subtype_val.comp (continuous_apply i))
      (fun i => hfc.comp_continuous (continuous_subtype_val.comp (continuous_apply i))
        (fun y => (y i).2))
    obtain ⟨xs, -, hxs⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hFc.continuousOn
    have hxs' : ∀ y, F xs ≤ F y := fun y => hxs (Set.mem_univ y)
    have Fnn : ∀ y, 0 ≤ F y := fun y => risk_nonneg _ _ (fun i => (y i).2)
      (fun i => hf01 _ (y i).2)
    have hsep : OMA.S_mo_293294.separateError n f = F xs := by
      unfold OMA.S_mo_293294.separateError
      refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨xs, rfl⟩) (le_csInf ⟨_, ⟨xs, rfl⟩⟩ ?_)
      · rintro _ ⟨y, rfl⟩; exact Fnn y
      · rintro _ ⟨y, rfl⟩; exact hxs' y
    have hcom : ∀ z : OMA.S_mo_293294.Rate, OMA.S_mo_293294.commonError n f ≤
        OMA.S_mo_293294.risk (fun _ : Fin n => (z:ℝ)) (fun _ => f z) := by
      intro z
      unfold OMA.S_mo_293294.commonError
      refine csInf_le ⟨0, ?_⟩ ⟨z, rfl⟩
      rintro _ ⟨y, rfl⟩
      exact risk_nonneg _ _ (fun _ => y.2) (fun _ => hf01 _ y.2)
    classical
    let N : Finset ℝ := insert 0 (insert θ (insert 1 (Finset.univ.image (fun i => (xs i : ℝ)))))
    have hN : ∀ c ∈ N, c ∈ Set.Icc (0:ℝ) 1 := by
      intro c hc
      simp only [N, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hc
      rcases hc with rfl | rfl | rfl | ⟨i, rfl⟩
      · norm_num
      · exact ⟨hθ0.le, by linarith⟩
      · norm_num
      · exact (xs i).2
    have hNc : N.card ≤ n + 3 := by
      have h1 := Finset.card_insert_le (0:ℝ) (insert θ (insert 1 (Finset.univ.image (fun i => (xs i : ℝ)))))
      have h2 := Finset.card_insert_le θ (insert 1 (Finset.univ.image (fun i => (xs i : ℝ))))
      have h3 := Finset.card_insert_le (1:ℝ) (Finset.univ.image (fun i => (xs i : ℝ)))
      have h4 := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := fun i => (xs i : ℝ))
      rw [Finset.card_univ, Fintype.card_fin] at h4
      simp only [N]
      omega
    obtain ⟨L, hLc, hLz, hLn⟩ := interp f hfconv hf01 hf1 hfa N hN
      (by simp [N]) (by simp [N])
    have hnode : ∀ c ∈ N, OMA.S_mo_293294.envelope L c = f c := hLn
    refine ⟨θ, L, xs, hθ0, hθ1, by omega, ?_, ?_, ?_, ?_⟩
    · rw [hnode 0 (by simp [N]), hf0]
    · rw [hnode θ (by simp [N]), hfθ]
    · rw [hnode 1 (by simp [N]), hf1]
    · intro z
      have e1 : OMA.S_mo_293294.risk (fun i => (xs i : ℝ))
          (fun i => OMA.S_mo_293294.envelope L (xs i)) = F xs := by
        show _ = OMA.S_mo_293294.risk (fun i => (xs i : ℝ)) (fun i => f (xs i))
        congr 1
        funext i
        exact hnode _ (by simp [N])
      have hm := risk_mono (fun _ : Fin n => (z:ℝ)) (fun _ => f z)
        (fun _ => OMA.S_mo_293294.envelope L z)
        (fun _ => ⟨z.2.1, z.2.2, (hf01 z z.2).1, (hLz z z.2).1, (hLz z z.2).2⟩)
      have hg : t ≤ OMA.S_mo_293294.commonError n f - F xs := by
        have := ht
        unfold OMA.S_mo_293294.gain at this
        rwa [hsep] at this
      rw [e1]
      linarith [hcom z]
  · rintro ⟨θ, L, xs, hθ0, hθ1, _, he0, heθ, he1, hz⟩
    have hb : ∀ z ∈ Set.Icc (0:ℝ) 1, 0 ≤ OMA.S_mo_293294.envelope L z ∧
        OMA.S_mo_293294.envelope L z ≤ 1 := by
      intro z hz
      refine ⟨env_nonneg L z, ?_⟩
      have := (env_convex L).2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ))
        (show (0:ℝ) ≤ 1 - z by linarith [hz.2]) (show (0:ℝ) ≤ z from hz.1) (by ring)
      have e : (1 - z) • (0:ℝ) + z • (1:ℝ) = z := by simp
      rw [e, he0, he1] at this
      simp only [smul_eq_mul] at this
      linarith [hz.1]
    refine ⟨θ, OMA.S_mo_293294.envelope L, ⟨hθ0, hθ1, (env_cont L).continuousOn,
      (env_convex L).subset (Set.subset_univ _) (convex_Icc 0 1), he0, heθ, he1, hb⟩, ?_⟩
    unfold OMA.S_mo_293294.gain OMA.S_mo_293294.commonError OMA.S_mo_293294.separateError
    have h1 : sInf (Set.range fun x : Fin n → OMA.S_mo_293294.Rate =>
        OMA.S_mo_293294.risk (fun i => (x i : ℝ)) (fun i => OMA.S_mo_293294.envelope L (x i))) ≤
        OMA.S_mo_293294.risk (fun i => (xs i : ℝ)) (fun i => OMA.S_mo_293294.envelope L (xs i)) := by
      refine csInf_le ⟨0, ?_⟩ ⟨xs, rfl⟩
      rintro _ ⟨y, rfl⟩
      exact risk_nonneg _ _ (fun i => (y i).2) (fun i => hb _ (y i).2)
    have h2 : t + OMA.S_mo_293294.risk (fun i => (xs i : ℝ))
        (fun i => OMA.S_mo_293294.envelope L (xs i)) ≤
        sInf (Set.range fun x : OMA.S_mo_293294.Rate =>
          OMA.S_mo_293294.risk (fun _ : Fin n => (x : ℝ))
            (fun _ => OMA.S_mo_293294.envelope L x)) := by
      refine le_csInf ⟨_, ⟨⟨0, by norm_num, by norm_num⟩, rfl⟩⟩ ?_
      rintro _ ⟨z, rfl⟩
      exact hz z
    linarith


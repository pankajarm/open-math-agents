import OMAStatements.S_mo_84482
import Mathlib
-- Credit: @pankajarm

namespace OMA.X84482

open OMA.S_mo_84482

theorem eb_zero : ∀ ds : List Nat, 1 ≤ extBetti ds 0
  | [] => by simp [extBetti]
  | d :: ds => by
    have := eb_zero ds
    simp only [extBetti]
    omega

theorem eb_mono (d : Nat) (ds : List Nat) (k : Nat) : extBetti ds k ≤ extBetti (d :: ds) k := by
  simp only [extBetti]; omega

theorem eb_head (d : Nat) (ds : List Nat) : 1 ≤ extBetti (d :: ds) d := by
  have := eb_zero ds
  simp only [extBetti, le_refl, if_true, Nat.sub_self]
  omega

theorem part1 (n : Nat) (degs : List Nat) (hn : n ≥ 1) (hodd : ∀ d ∈ degs, d % 2 = 1)
    (hb : ∀ k : Nat, extBetti degs k = sphereBetti n k) :
    n % 2 = 1 ∧ degs.length = 1 ∧ degs = [n] := by
  match degs, hodd, hb with
  | [], _, hb =>
    have := hb n
    simp [extBetti, sphereBetti] at this
  | [d], hodd, hb =>
    have h1 := hb d
    have h2 := eb_head d []
    have hd := hodd d (by simp)
    simp only [sphereBetti] at h1
    have : d = n := by
      by_contra hc
      rw [if_neg hc, if_neg (by omega)] at h1
      omega
    subst this
    exact ⟨hd, rfl, rfl⟩
  | d :: d' :: ds, hodd, hb =>
    exfalso
    have hd := hodd d (by simp)
    have hd' := hodd d' (by simp)
    have h1 := hb d
    have h2 := eb_head d (d' :: ds)
    have h3 := hb (d + d')
    have h4 : 1 ≤ extBetti (d :: d' :: ds) (d + d') := by
      have h5 := eb_head d' ds
      have h6 : extBetti (d' :: ds) d' ≤ extBetti (d :: d' :: ds) (d + d') := by
        show _ ≤ extBetti (d' :: ds) (d + d') +
          (if d ≤ d + d' then extBetti (d' :: ds) (d + d' - d) else 0)
        rw [if_pos (by omega), show d + d' - d = d' by omega]; omega
      omega
    simp only [sphereBetti] at h1 h3
    have : d = n := by
      by_contra hc
      rw [if_neg hc, if_neg (by omega)] at h1
      omega
    rw [if_neg (by omega), if_neg (by omega)] at h3
    omega

theorem part2 (roots : List Rat) (h : IsReducedRootSystem1D roots) :
    roots.length = 0 ∨ roots.length = 2 := by
  obtain ⟨hnd, hnz, hneg, hint, hred⟩ := h
  by_cases h0 : roots = []
  · left; simp [h0]
  right
  obtain ⟨α, hα⟩ := List.exists_mem_of_ne_nil roots h0
  have hα0 := hnz α hα
  have key : ∀ β ∈ roots, β = α ∨ β = -α := by
    intro β hβ
    have hβ0 := hnz β hβ
    obtain ⟨m, hm⟩ := hint α hα β hβ
    obtain ⟨m', hm'⟩ := hint β hβ α hα
    have hmm : (m : ℚ) * m' = 4 := by
      have : (4 : ℚ) * α * β = (m * m') * α * β := by
        calc (4 : ℚ) * α * β = (2 * β) * (2 * α) := by ring
          _ = (m * α) * (m' * β) := by rw [hm, hm']
          _ = (m * m') * α * β := by ring
      have hab : α * β ≠ 0 := mul_ne_zero hα0 hβ0
      have := mul_right_cancel₀ hab (by linarith [this] : (4 : ℚ) * (α * β) = (m * m') * (α * β))
      linarith
    have hmmZ : m * m' = 4 := by exact_mod_cast hmm
    have hdvd : m ∣ 4 := ⟨m', hmmZ.symm⟩
    have hle := Int.le_of_dvd (by norm_num) hdvd
    have hle' : -m ≤ 4 := Int.le_of_dvd (by norm_num) (neg_dvd.mpr hdvd)
    have hm0 : m ≠ 0 := by rintro rfl; simp at hmmZ
    have hlo : -4 ≤ m := by omega
    interval_cases m
    · -- m = -4 : β = -2α
      exfalso
      have : -β = 2 * α := by push_cast at hm; linarith
      exact hred α hα (this ▸ hneg β hβ)
    · exfalso; omega
    · right; push_cast at hm; linarith
    · -- m = -1: 2β = -α
      exfalso
      have : 2 * β = -α := by push_cast at hm; linarith
      exact hred β hβ (this ▸ hneg α hα)
    · exact absurd rfl hm0
    · -- m = 1 : 2β = α
      exfalso
      have : 2 * β = α := by push_cast at hm; linarith
      exact hred β hβ (this ▸ hα)
    · left; push_cast at hm; linarith
    · exfalso; omega
    · exfalso
      have : 2 * α = β := by push_cast at hm; linarith
      exact hred α hα (this ▸ hβ)
  have hset : roots.toFinset = {α, -α} := by
    ext β
    simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact key β
    · rintro (rfl | rfl)
      · exact hα
      · exact hneg _ hα
  have hc := List.toFinset_card_of_nodup hnd
  rw [hset, Finset.card_pair (by intro h; apply hα0; linarith)] at hc
  omega

theorem ex1 : IsReducedRootSystem1D [] := by
  refine ⟨List.nodup_nil, ?_, ?_, ?_, ?_⟩ <;> simp

theorem ex2 : IsReducedRootSystem1D [1, -1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp; norm_num
  · simp
  · simp
  · intro α hα β hβ
    simp at hα hβ
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
    · exact ⟨2, by norm_num⟩
    · exact ⟨-2, by norm_num⟩
    · exact ⟨-2, by norm_num⟩
    · exact ⟨2, by norm_num⟩
  · intro α hα
    simp at hα
    rcases hα with rfl | rfl <;> norm_num

theorem part3 (n : Nat) (degs : List Nat) (roots : List Rat) (hn : n ≥ 1)
    (hodd : ∀ d ∈ degs, d % 2 = 1) (hb : ∀ k : Nat, extBetti degs k = sphereBetti n k)
    (hr : IsReducedRootSystem1D roots) (he : n = degs.length + roots.length) :
    n = 1 ∨ n = 3 := by
  have h1 := (part1 n degs hn hodd hb).2.1
  rcases part2 roots hr with h | h <;> omega

theorem qext {x y : Quat} (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.c = y.c) (h4 : x.d = y.d) :
    x = y := by
  cases x; cases y; simp_all

theorem hopf_eq (u : Quat) : hopfMap u =
    (u.a * u.a + u.b * u.b - u.c * u.c - u.d * u.d, 2 * (u.b * u.c + u.a * u.d),
      2 * (u.b * u.d - u.a * u.c)) := by
  simp only [hopfMap, qAd, qMul, qConj, qI]
  ext <;> simp <;> ring

theorem qAd_a (u : Quat) : (qAd u qI).a = 0 := by
  simp only [qAd, qMul, qConj, qI]; ring

theorem norm_mul (x y : Quat) : qNormSq (qMul x y) = qNormSq x * qNormSq y := by
  simp only [qNormSq, qMul]; ring

theorem norm_conj (x : Quat) : qNormSq (qConj x) = qNormSq x := by
  simp only [qNormSq, qConj]; ring

-- conjugating a torus element
theorem qAd_torus (v t : Quat) (hc : t.c = 0) (hd : t.d = 0) :
    qAd v t = ⟨t.a * qNormSq v, t.b * (hopfMap v).1, t.b * (hopfMap v).2.1,
      t.b * (hopfMap v).2.2⟩ := by
  rw [hopf_eq]
  apply qext <;> simp only [qAd, qMul, qConj, qNormSq, hc, hd] <;> ring

theorem qAd_mul (x y z : Quat) : qAd (qMul x y) z = qAd x (qAd y z) := by
  apply qext <;> simp only [qAd, qMul, qConj] <;> ring

theorem mul_conj_mul (u v : Quat) : qMul u (qMul (qConj u) v) =
    ⟨qNormSq u * v.a, qNormSq u * v.b, qNormSq u * v.c, qNormSq u * v.d⟩ := by
  apply qext <;> simp only [qMul, qConj, qNormSq] <;> ring

theorem part4 : onS1 cOne ∧
      (∀ x y, onS1 x → onS1 y → onS1 (cMul x y)) ∧
      (∀ x, onS1 x → onS1 (cConj x)) ∧
      (∀ x y z, cMul (cMul x y) z = cMul x (cMul y z)) ∧
      (∀ x, cMul cOne x = x ∧ cMul x cOne = x) ∧
      (∀ x, onS1 x → cMul x (cConj x) = cOne ∧ cMul (cConj x) x = cOne) ∧
      (∀ x y, cMul x y = cMul y x) ∧
      (∃ g, onS1 g ∧ g ≠ cOne) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [onS1, cOne]
  · intro x y hx hy
    simp only [onS1, cMul] at *
    linear_combination (y.1 * y.1 + y.2 * y.2) * hx + hy
  · intro x hx; simp only [onS1, cConj] at *; linear_combination hx
  · intro x y z; simp only [cMul]; ext <;> simp <;> ring
  · intro x; simp only [cMul, cOne]; constructor <;> ext <;> simp
  · intro x hx; simp only [onS1, cMul, cConj, cOne] at *
    constructor <;> ext <;> simp <;> linarith
  · intro x y; simp only [cMul]; ext <;> simp <;> ring
  · refine ⟨(0, 1), by simp [onS1], ?_⟩
    simp [cOne]

theorem part5 : onS3 qOne ∧ onS3 qI ∧ onS3 qJ ∧
      (∀ x y, onS3 x → onS3 y → onS3 (qMul x y)) ∧
      (∀ x, onS3 x → onS3 (qConj x)) ∧
      (∀ x y z, qMul (qMul x y) z = qMul x (qMul y z)) ∧
      (∀ x, qMul qOne x = x ∧ qMul x qOne = x) ∧
      (∀ x, onS3 x → qMul x (qConj x) = qOne ∧ qMul (qConj x) x = qOne) ∧
      qMul qI qJ ≠ qMul qJ qI := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [onS3, qNormSq, qOne]
  · simp [onS3, qNormSq, qI]
  · simp [onS3, qNormSq, qJ]
  · intro x y hx hy; simp only [onS3] at *; rw [norm_mul, hx, hy, one_mul]
  · intro x hx; simp only [onS3] at *; rw [norm_conj, hx]
  · intro x y z; apply qext <;> simp only [qMul] <;> ring
  · intro x; constructor <;> apply qext <;> simp [qMul, qOne]
  · intro x hx; simp only [onS3, qNormSq] at hx
    constructor <;> apply qext <;> simp only [qMul, qConj, qOne] <;>
      first | ring1 | linear_combination hx
  · intro h
    have := congrArg Quat.d h
    simp [qMul, qI, qJ] at this
    norm_num at this

theorem hopf_def (u : Quat) : hopfMap u = ((qAd u qI).b, (qAd u qI).c, (qAd u qI).d) := rfl

theorem qJ_mul (u : Quat) : qMul (qConj qJ) u = ⟨u.c, -u.d, -u.a, u.b⟩ := by
  apply qext <;> simp only [qMul, qConj, qJ] <;> ring

theorem part6 : (∀ p, onS1 p ↔ inMaxTorus (embedS1 p)) ∧
      (∀ p q, embedS1 (cMul p q) = qMul (embedS1 p) (embedS1 q)) ∧
      (∀ q, inMaxTorus q → ∃ p, onS1 p ∧ embedS1 p = q) ∧
      (∀ q, onS3 q →
        ((∀ t, inMaxTorus t → qMul q t = qMul t q) ↔ inMaxTorus q)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p; simp [onS1, inMaxTorus, onS3, qNormSq, embedS1]
  · intro p q; apply qext <;> simp [embedS1, cMul, qMul]
  · rintro q ⟨h1, h2, h3⟩
    refine ⟨(q.a, q.b), ?_, ?_⟩
    · simp only [onS3, qNormSq, h2, h3] at h1; simp only [onS1]; linarith
    · apply qext <;> simp [embedS1, h2, h3]
  · intro q hq
    constructor
    · intro h
      have e := h qI ⟨by simp [onS3, qNormSq, qI], rfl, rfl⟩
      have ec := congrArg Quat.c e
      have ed := congrArg Quat.d e
      simp only [qMul, qI] at ec ed
      exact ⟨hq, by linarith, by linarith⟩
    · rintro ⟨-, hc, hd⟩ t ⟨-, tc, td⟩
      apply qext <;> simp only [qMul, hc, hd, tc, td] <;> ring

theorem qAd_qI_torus (w : Quat) (hw : inMaxTorus w) : qAd w qI = qI := by
  obtain ⟨hn, hc, hd⟩ := hw
  simp only [onS3, qNormSq] at hn
  have h := hopf_eq w
  rw [hopf_def] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  apply qext
  · rw [qAd_a]; rfl
  · rw [h1, hc, hd]; simp [qI]; rw [hc, hd] at hn; linear_combination hn
  · rw [h2, hc, hd]; simp [qI]
  · rw [h3, hc, hd]; simp [qI]

theorem part7 : (∀ u, onS3 u → onS2 (hopfMap u)) ∧
      (∀ u v, onS3 u → onS3 v →
        (hopfMap u = hopfMap v ↔ inMaxTorus (qMul (qConj u) v))) := by
  refine ⟨?_, ?_⟩
  · intro u hu
    simp only [onS3, qNormSq] at hu
    rw [hopf_eq]; simp only [onS2]
    linear_combination (u.a * u.a + u.b * u.b + u.c * u.c + u.d * u.d + 1) * hu
  · intro u v hu hv
    have hw : onS3 (qMul (qConj u) v) := by
      simp only [onS3] at *; rw [norm_mul, norm_conj, hu, hv, one_mul]
    have huu : qMul (qConj u) u = qOne := (part5.2.2.2.2.2.2.2.1 u hu).2
    constructor
    · intro h
      have e : qAd u qI = qAd v qI := by
        rw [hopf_def, hopf_def] at h
        simp only [Prod.mk.injEq] at h
        exact qext (by rw [qAd_a, qAd_a]) h.1 h.2.1 h.2.2
      have e2 : qAd (qMul (qConj u) v) qI = qI := by
        rw [qAd_mul, ← e, ← qAd_mul, huu]
        apply qext <;> simp [qAd, qMul, qConj, qOne, qI]
      set w := qMul (qConj u) v
      have h := hopf_eq w
      rw [hopf_def, e2] at h
      simp only [Prod.mk.injEq, qI] at h
      have hn := hw
      simp only [onS3, qNormSq] at hn
      have hcd : w.c * w.c + w.d * w.d = 0 := by linarith [h.1]
      have hc : w.c = 0 := by nlinarith [mul_self_nonneg w.c, mul_self_nonneg w.d]
      have hd : w.d = 0 := by nlinarith [mul_self_nonneg w.c, mul_self_nonneg w.d]
      exact ⟨hw, hc, hd⟩
    · intro h
      have hv' : v = qMul u (qMul (qConj u) v) := by
        rw [mul_conj_mul]
        simp only [onS3] at hu
        rw [hu]; apply qext <;> simp
      rw [hv', hopf_def, hopf_def, qAd_mul, qAd_qI_torus _ h]

theorem torus_conj (u t : Quat) (hu : onS3 u) (ht : inMaxTorus t)
    (h1 : u.b * u.c + u.a * u.d = 0) (h2 : u.b * u.d - u.a * u.c = 0) : inMaxTorus (qAd u t) := by
  obtain ⟨tn, tc, td⟩ := ht
  refine ⟨?_, ?_, ?_⟩
  · simp only [onS3, qAd] at *
    rw [norm_mul, norm_mul, norm_conj, hu, tn]; ring
  · rw [qAd_torus u t tc td, hopf_eq]; simp only; rw [h1]; ring
  · rw [qAd_torus u t tc td, hopf_eq]; simp only; rw [h2]; ring

theorem transfer (u v : Quat) (hu : onS3 u) (hv : onS3 v) (ε : ℚ) (hε : ε * ε = 1)
    (h : hopfMap u = (ε * (hopfMap v).1, ε * (hopfMap v).2.1, ε * (hopfMap v).2.2)) (q : Quat) :
    (∃ t, inMaxTorus t ∧ q = qAd u t) → ∃ t, inMaxTorus t ∧ q = qAd v t := by
  rintro ⟨t, ⟨tn, tc, td⟩, rfl⟩
  refine ⟨⟨t.a, ε * t.b, 0, 0⟩, ⟨?_, rfl, rfl⟩, ?_⟩
  · simp only [onS3, qNormSq] at tn ⊢
    rw [tc, td] at tn
    linear_combination tn + (t.b * t.b) * hε
  · rw [qAd_torus u t tc td, qAd_torus v _ rfl rfl, h]
    simp only [onS3] at hu hv
    rw [hu, hv]
    apply qext <;> simp only <;> ring

theorem part8 : (∀ u, onS3 u →
        ((∀ t, inMaxTorus t → inMaxTorus (qAd u t)) ↔
          (inMaxTorus u ∨ inMaxTorus (qMul (qConj qJ) u)))) ∧
      (∀ u, ¬ (inMaxTorus u ∧ inMaxTorus (qMul (qConj qJ) u))) ∧
      (∀ u v, onS3 u → onS3 v →
        ((∀ q, (∃ t, inMaxTorus t ∧ q = qAd u t) ↔
               (∃ t, inMaxTorus t ∧ q = qAd v t)) ↔
          (hopfMap u = hopfMap v ∨ hopfMap u = s2Neg (hopfMap v)))) := by
  have hjn : ∀ u, onS3 u → onS3 (qMul (qConj qJ) u) := by
    intro u hu; simp only [onS3] at *
    rw [norm_mul, norm_conj, hu]; simp [qNormSq, qJ]
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    constructor
    · intro h
      have hI := h qI ⟨by simp [onS3, qNormSq, qI], rfl, rfl⟩
      have h1 : u.b * u.c + u.a * u.d = 0 := by
        have := hI.2.1
        have e := hopf_eq u
        rw [hopf_def] at e
        simp only [Prod.mk.injEq] at e
        rw [e.2.1] at this; linarith
      have h2 : u.b * u.d - u.a * u.c = 0 := by
        have := hI.2.2
        have e := hopf_eq u
        rw [hopf_def] at e
        simp only [Prod.mk.injEq] at e
        rw [e.2.2] at this; linarith
      by_cases hab : u.a * u.a + u.b * u.b = 0
      · have ha : u.a = 0 := by nlinarith [mul_self_nonneg u.a, mul_self_nonneg u.b]
        have hb : u.b = 0 := by nlinarith [mul_self_nonneg u.a, mul_self_nonneg u.b]
        right
        refine ⟨hjn u hu, ?_, ?_⟩ <;> rw [qJ_mul] <;> simp [ha, hb]
      · left
        have hc : u.c * (u.a * u.a + u.b * u.b) = 0 := by
          linear_combination u.b * h1 - u.a * h2
        have hd : u.d * (u.a * u.a + u.b * u.b) = 0 := by
          linear_combination u.a * h1 + u.b * h2
        exact ⟨hu, (mul_eq_zero.mp hc).resolve_right hab, (mul_eq_zero.mp hd).resolve_right hab⟩
    · rintro (⟨-, hc, hd⟩ | ⟨-, hc, hd⟩) t ht
      · exact torus_conj u t hu ht (by rw [hc, hd]; ring) (by rw [hc, hd]; ring)
      · rw [qJ_mul] at hc hd
        simp only at hc hd
        have ha : u.a = 0 := by linarith
        exact torus_conj u t hu ht (by rw [ha, hd]; ring) (by rw [ha, hd]; ring)
  · rintro u ⟨⟨hn, hc, hd⟩, -, hc', hd'⟩
    rw [qJ_mul] at hc' hd'
    simp only at hc' hd'
    simp only [onS3, qNormSq, hc, hd, hd'] at hn
    have ha : u.a = 0 := by linarith
    rw [ha] at hn; norm_num at hn
  · intro u v hu hv
    constructor
    · intro h
      obtain ⟨t, ⟨tn, tc, td⟩, e⟩ := (h (qAd u qI)).1 ⟨qI, ⟨by simp [onS3, qNormSq, qI], rfl, rfl⟩, rfl⟩
      rw [qAd_torus u qI rfl rfl, qAd_torus v t tc td] at e
      simp only [onS3] at hu hv
      rw [hu, hv] at e
      simp only [qI, Quat.mk.injEq] at e
      obtain ⟨ea, eb, ec, ed⟩ := e
      simp only [onS3, qNormSq, tc, td] at tn
      have hta : t.a = 0 := by linarith
      rw [hta] at tn
      have htb : t.b = 1 ∨ t.b = -1 := by
        have : (t.b - 1) * (t.b + 1) = 0 := by linear_combination tn
        rcases mul_eq_zero.mp this with h | h
        · left; linarith
        · right; linarith
      rcases htb with hb | hb
      · left
        ext <;> simp only [hb, one_mul] at eb ec ed ⊢ <;> linarith
      · right
        simp only [s2Neg]
        ext <;> simp only [hb] at eb ec ed ⊢ <;> linarith
    · intro h
      have key : ∃ ε : ℚ, ε * ε = 1 ∧
          hopfMap u = (ε * (hopfMap v).1, ε * (hopfMap v).2.1, ε * (hopfMap v).2.2) ∧
          hopfMap v = (ε * (hopfMap u).1, ε * (hopfMap u).2.1, ε * (hopfMap u).2.2) := by
        rcases h with h | h
        · refine ⟨1, by norm_num, ?_, ?_⟩ <;> rw [h] <;> simp
        · refine ⟨-1, by norm_num, ?_, ?_⟩
          · rw [h]; simp [s2Neg]
          · rw [h]; simp [s2Neg]
      obtain ⟨ε, hε, h1, h2⟩ := key
      intro q
      exact ⟨transfer u v hu hv ε hε h1 q, transfer v u hv hu ε hε h2 q⟩

theorem solution' : type_of% @OMA.S_mo_84482.main :=
  ⟨part1, part2, ex1, ex2, part3, part4, part5, part6, part7, part8⟩

end OMA.X84482

theorem OMA.solution : type_of% @OMA.S_mo_84482.main := OMA.X84482.solution'

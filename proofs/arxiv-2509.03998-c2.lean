import OMAStatements.S_arxiv_2509_03998_c2

open OMA.S_arxiv_2509_03998_c2

private theorem posR (x : Chart) : 0 < R x := Nat.le_max_left _ _

private theorem bound (x : Chart) (h : integral x) (ho : outside x) :
    H x ≤ (R x)^2 + 1 := by
  unfold integral at h
  have hd : x.d ≠ 0 := by
    intro hz
    have he : x.b * x.c = -1 := by rw [hz, Int.mul_zero] at h; omega
    have hm : x.b.natAbs * x.c.natAbs = 1 := by rw [← Int.natAbs_mul, he]; decide
    have hc : 0 < x.c.natAbs := by
      by_cases hc : x.c.natAbs = 0
      · simp [hc] at hm
      · omega
    have hb := Nat.le_mul_of_pos_right x.b.natAbs hc
    have hb' : x.b = 1 ∨ x.b = -1 := by
      have : x.b ≠ 0 := by intro h0; simp [h0] at he
      omega
    rcases hb' with hb' | hb'
    · exact ho.1 ⟨hb', by simpa [hb'] using he, hz⟩
    · exact ho.2 ⟨hb', by simp [hb'] at he; omega, hz⟩
  have hb : x.b.natAbs ≤ R x := by unfold R; omega
  have hc : x.c.natAbs ≤ R x := by unfold R; omega
  have ha : x.a.natAbs ≤ (R x)^2 + 1 := by
    calc
      _ ≤ x.a.natAbs * x.d.natAbs := Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hd)
      _ = (x.b * x.c + 1).natAbs := by rw [← Int.natAbs_mul, show x.a*x.d = x.b*x.c+1 by omega]
      _ ≤ (x.b * x.c).natAbs + (1 : Int).natAbs := Int.natAbs_add_le _ _
      _ ≤ _ := by rw [Int.natAbs_mul, Nat.pow_two]; exact Nat.add_le_add_right (Nat.mul_le_mul hb hc) 1
  have := Nat.le_self_pow (show (2 : Nat) ≠ 0 by decide) (R x)
  unfold H
  omega

private theorem sharp (t : Nat) (ht : 0 < t) :
    ∃ x : Chart, integral x ∧ outside x ∧ R x = t ∧ H x = t^2 + 1 := by
  refine ⟨⟨↑(t^2 + 1 : Nat), ↑t, ↑t, 1⟩, ?_, ?_, ?_, ?_⟩
  · simp [integral, Nat.pow_two]; grind
  · simp [outside, line]
  · simp only [R, Int.natAbs_natCast]; omega
  · have := Nat.le_self_pow (show (2 : Nat) ≠ 0 by decide) t
    simp only [H, R, Int.natAbs_natCast]
    omega

private theorem lowerCut (W : Chart → Prop) (k p q : Nat)
    (h : ∀ x, integral x → W x → H x ^ k ≤ 2 * (R x ^ k * H x))
    (ha : attains W p q) : k * q ≤ p := by
  obtain ⟨C, ha⟩ := ha
  obtain ⟨x,hx,hw,hn,he⟩ := ha (C^k * 2^p)
  have hr := posR x
  have hh : 0 < H x := by omega
  by_cases hqp : k*q ≤ p
  · exact hqp
  have hpow := Nat.pow_le_pow_right hh (show p+1 ≤ k*q by omega)
  have hb := Nat.pow_le_pow_left he k
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
    Nat.mul_comm q k, Nat.mul_comm p k] at hb
  have hu := Nat.pow_le_pow_left (h x hx hw) p
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hu
  have hfin : (R x ^ (k*p) * H x ^ p) * H x ≤
      (R x ^ (k*p) * H x ^ p) * (C^k * 2^p) := by
    calc
      _ = R x ^ (k*p) * H x ^ (p+1) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ R x ^ (k*p) * H x ^ (k*q) := Nat.mul_le_mul_left _ hpow
      _ ≤ C^k * H x ^ (k*p) := hb
      _ ≤ C^k * (2^p * (R x ^ (k*p) * H x ^ p)) := Nat.mul_le_mul_left _ hu
      _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm]
  have hc := Nat.le_of_mul_le_mul_left hfin (Nat.mul_pos (Nat.pow_pos hr) (Nat.pow_pos hh))
  have := Nat.le_mul_of_pos_right (C^k * 2^p) hr
  omega

private theorem upperCut (W : Chart → Prop) (k p q : Nat)
    (w : ∀ N : Nat, ∃ x, integral x ∧ W x ∧ N * R x < H x ∧ R x ^ k * H x ≤ H x ^ k)
    (hp : k*q ≤ p) : attains W p q := by
  refine ⟨1,fun N => ?_⟩
  obtain ⟨x,hx,hw,hn,h⟩ := w N
  refine ⟨x,hx,hw,hn,?_⟩
  have hq := Nat.pow_le_pow_left h q
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hq
  have hr : R x ≤ H x := Nat.le_max_right _ _
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hp
  rw [hj, Nat.pow_add, Nat.pow_add, Nat.one_mul, Nat.mul_right_comm]
  exact Nat.mul_le_mul hq (Nat.pow_le_pow_left hr j)

private theorem onLine (W : Chart → Prop) (s : Int) (hs : s = 1 ∨ s = -1)
    (hw : ∀ x, line s x → W x) (p q : Nat) : attains W p q ↔ q ≤ p := by
  rw [show (q ≤ p) = (1 * q ≤ p) by rw [Nat.one_mul]]
  constructor
  · apply lowerCut
    intro x _ _
    simp only [Nat.pow_one]
    have := Nat.le_mul_of_pos_left (H x) (posR x)
    omega
  · apply upperCut
    intro N
    let x : Chart := ⟨↑(N+1 : Nat), s, -s, 0⟩
    refine ⟨x, ?_, hw x ⟨rfl,rfl,rfl⟩, ?_, ?_⟩
    · rcases hs with h | h <;> simp [x,integral,h]
    · rcases hs with h | h <;> simp [x,H,R,h] <;> omega
    · rcases hs with h | h <;> simp [x,R,h]

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03998_c2.main := by
  refine ⟨bound,sharp,fun p q _ _ => ?_⟩
  refine ⟨onLine _ 1 (.inl rfl) (fun _ _ => trivial) p q,
    onLine _ 1 (.inl rfl) (fun _ h => h) p q,
    onLine _ (-1) (.inr rfl) (fun _ h => h) p q, ?_⟩
  constructor
  · apply lowerCut
    intro x hx hw
    have h := bound x hx hw
    have ht : 0 < R x ^ 2 := Nat.pow_pos (posR x)
    rw [Nat.pow_two (H x), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · apply upperCut
    intro N
    obtain ⟨x,hx,hw,hr,hh⟩ := sharp (N+1) (by omega)
    refine ⟨x,hx,hw,?_,?_⟩
    · rw [hr,hh,Nat.pow_two]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_right (N+1) (Nat.le_succ N))
    · rw [hr, Nat.pow_two (H x)]
      exact Nat.mul_le_mul_right _ (by omega)

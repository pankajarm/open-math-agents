import OMAStatements.S_mo_179660
import Mathlib
namespace OMA_H_O
open OMA.S_mo_179660

lemma anti {V : Type} (S : Finset V) (g : V → V → ℝ) (hg : ∀ v x, g v x = - g x v) :
    ∑ v ∈ S, ∑ x ∈ S, g v x = 0 := by
  have h : ∑ v ∈ S, ∑ x ∈ S, g v x = - ∑ v ∈ S, ∑ x ∈ S, g v x := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => hg x v
  linarith

lemma edge {L : ℕ} {Y : Type} [Fintype Y] (N : TunnelNetwork L Y) (k : ℕ) (hk : k < L) :
    N.c (Sum.inl ⟨k+1, by omega⟩) (Sum.inl ⟨k, by omega⟩) = 1 := by
  rw [N.symm]; exact N.tunnel_edge ⟨k, hk⟩

lemma step {L : ℕ} {Y : Type} [Fintype Y] (N : TunnelNetwork L Y)
    (w u : (Fin (L + 1) ⊕ Y) → ℝ) (h : IsMeanExitTime N w u) (k : ℕ) (hk : k < L) :
    u (Sum.inl ⟨k+1, by omega⟩) - u (Sum.inl ⟨k, by omega⟩) = regionWeight w +
      ∑ j ∈ Finset.univ.filter (fun j : Fin L => k + 1 ≤ j.val), w (Sum.inl j.castSucc) := by
  classical
  let P : (Fin (L + 1) ⊕ Y) → Prop := fun v => Sum.elim (fun i : Fin (L+1) => k < i.val) (fun _ => True) v
  let S : Finset (Fin (L + 1) ⊕ Y) := Finset.univ.filter P
  have hS : ∀ v, v ∈ S ↔ P v := fun v => by simp [S]
  have h1 : ∑ v ∈ S, w v = regionWeight w +
      ∑ j ∈ Finset.univ.filter (fun j : Fin L => k + 1 ≤ j.val), w (Sum.inl j.castSucc) := by
    simp only [S, P, Finset.sum_filter, Fintype.sum_sum_type, Fin.sum_univ_castSucc, regionWeight]
    simp [hk, Nat.succ_le_iff]
    rw [add_assoc, add_comm]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun x _ => ?_)
    by_cases hx : k < x.val
    · exact (if_pos hx).trans (if_pos hx).symm
    · exact (if_neg hx).trans (if_neg hx).symm
  have h2 : ∑ v ∈ S, w v = ∑ v ∈ S, ∑ x, N.c v x * (u v - u x) := by
    refine Finset.sum_congr rfl fun v hv => (h.2 v ?_).symm
    rintro rfl
    have := (hS _).1 hv
    simp [P] at this
  have h3 : ∑ v ∈ S, ∑ x, N.c v x * (u v - u x) = ∑ v ∈ S, ∑ x ∈ Sᶜ, N.c v x * (u v - u x) := by
    have t : ∑ v ∈ S, ∑ x ∈ S, N.c v x * (u v - u x) = 0 := anti S (fun v x => N.c v x * (u v - u x)) (fun v x => by
      show N.c v x * (u v - u x) = -(N.c x v * (u x - u v))
      rw [N.symm v x]; ring)
    have e : ∑ v ∈ S, ∑ x, N.c v x * (u v - u x) = ∑ v ∈ S, (∑ x ∈ S, N.c v x * (u v - u x) +
        ∑ x ∈ Sᶜ, N.c v x * (u v - u x)) :=
      Finset.sum_congr rfl fun v _ => (Finset.sum_add_sum_compl S _).symm
    rw [e, Finset.sum_add_distrib, t, zero_add]
  have key : ∀ v ∈ S, ∀ x ∈ Sᶜ, N.c v x ≠ 0 →
      v = Sum.inl ⟨k+1, by omega⟩ ∧ x = Sum.inl ⟨k, by omega⟩ := by
    intro v hv x hx hc
    rw [Finset.mem_compl, hS] at hx
    rw [hS] at hv
    rcases x with i | y
    · simp only [P, Sum.elim_inl, not_lt] at hx
      rw [N.symm] at hc
      obtain ⟨j, rfl, hj⟩ := N.tunnel_isolated i v (by omega) hc
      simp only [P, Sum.elim_inl] at hv
      constructor
      · congr 1; apply Fin.ext; show j.val = k+1; omega
      · congr 1; apply Fin.ext; show i.val = k; omega
    · exact absurd trivial hx
  have ma : (Sum.inl ⟨k+1, by omega⟩ : Fin (L + 1) ⊕ Y) ∈ S := by rw [hS]; simp [P]
  have mb : (Sum.inl ⟨k, by omega⟩ : Fin (L + 1) ⊕ Y) ∈ Sᶜ := by
    rw [Finset.mem_compl, hS]; simp [P]
  rw [← h1, h2, h3, Finset.sum_eq_single_of_mem _ ma, Finset.sum_eq_single_of_mem _ mb, edge N k hk, one_mul]
  · intro x hx hne
    by_cases hc : N.c (Sum.inl ⟨k+1, by omega⟩) x = 0
    · rw [hc, zero_mul]
    · exact absurd (key _ ma x hx hc).2 hne
  · intro v hv hne
    refine Finset.sum_eq_zero fun x hx => ?_
    by_cases hc : N.c v x = 0
    · rw [hc, zero_mul]
    · exact absurd (key v hv x hx hc).1 hne

lemma formula {L : ℕ} {Y : Type} [Fintype Y] (N : TunnelNetwork L Y)
    (w u : (Fin (L + 1) ⊕ Y) → ℝ) (h : IsMeanExitTime N w u) (m : ℕ) (hm : m < L + 1) :
    u (Sum.inl ⟨m, hm⟩) = (m : ℝ) * regionWeight w + ∑ k ∈ Finset.range m,
      ∑ j ∈ Finset.univ.filter (fun j : Fin L => k + 1 ≤ j.val), w (Sum.inl j.castSucc) := by
  induction m with
  | zero => simpa using h.1
  | succ m ih =>
    have a := ih (by omega)
    have b := step N w u h m (by omega)
    rw [Finset.sum_range_succ]
    push_cast
    linarith

lemma deg {L : ℕ} {Y : Type} [Fintype Y] (N : TunnelNetwork L Y) (j : ℕ) (hj : j + 1 < L) :
    ∑ x, N.c (Sum.inl ⟨j+1, by omega⟩) x = 2 := by
  classical
  rw [Finset.sum_eq_add (Sum.inl ⟨j, by omega⟩) (Sum.inl ⟨j+2, by omega⟩)]
  · rw [edge N j (by omega), N.symm, edge N (j+1) hj]; norm_num
  · simp
  · intro x _ hx
    by_contra hc
    obtain ⟨i, rfl, hi⟩ := N.tunnel_isolated _ x (by simpa using hj) hc
    simp only at hi
    rcases hi with hi | hi
    · exact hx.2 (by congr 1; apply Fin.ext; show i.val = j+2; omega)
    · exact hx.1 (by congr 1; apply Fin.ext; show i.val = j; omega)
  · simp
  · simp

lemma lastw {L : ℕ} (hL : 1 ≤ L) {Y : Type} [Fintype Y] (N : TunnelNetwork L Y) :
    regionWeight (fun v => ∑ x, N.c v x) = 2 * regionInternalConductance N + 1 := by
  classical
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
  have a : ∑ i : Fin (l+1), N.c (Sum.inl (Fin.last (l+1))) (Sum.inl i.castSucc) = 1 := by
    rw [Finset.sum_eq_single (Fin.last l)]
    · exact edge N l (by omega)
    · intro i _ hi
      by_contra hc
      rw [N.symm] at hc
      obtain ⟨q, hq, h⟩ := N.tunnel_isolated _ _ i.2 hc
      have := Sum.inl.inj hq
      subst this
      apply hi
      apply Fin.ext
      simp at h ⊢
      omega
    · simp
  have b : ∀ y : Y, ∑ i : Fin (l+1), N.c (Sum.inr y) (Sum.inl i.castSucc) = 0 := by
    intro y
    refine Finset.sum_eq_zero fun i _ => ?_
    by_contra hc
    rw [N.symm] at hc
    obtain ⟨q, hq, h⟩ := N.tunnel_isolated _ _ i.2 hc
    cases hq
  simp only [regionWeight, regionInternalConductance, Fintype.sum_sum_type, Fin.sum_univ_castSucc (n := l+1), a, b]
  simp only [zero_add]
  ring

lemma cnt (L k : ℕ) (hk : k < L) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin L => k + 1 ≤ j.val), (2:ℝ) = 2 * ((L:ℝ) - 1 - k) := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun j => if k + 1 ≤ j then (2:ℝ) else 0) L,
    ← Finset.sum_filter]
  have : (Finset.range L).filter (fun j => k + 1 ≤ j) = Finset.Ico (k+1) L := by
    ext; simp; omega
  rw [this, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega)]
  push_cast; ring

lemma srw {L : ℕ} (hL : 1 ≤ L) {Y : Type} [Fintype Y] (N : TunnelNetwork L Y)
    (u : (Fin (L + 1) ⊕ Y) → ℝ) (h : IsMeanExitTime N (fun v => ∑ x, N.c v x) u) (m : ℕ) (hm : m < L + 1) :
    u (Sum.inl ⟨m, hm⟩) = (m : ℝ) * (2 * regionInternalConductance N + 2 * (L : ℝ) - (m : ℝ)) := by
  induction m with
  | zero => simpa using h.1
  | succ m ih =>
    have a := ih (by omega)
    have b := step N _ u h m (by omega)
    rw [lastw hL] at b
    have c : ∑ j ∈ Finset.univ.filter (fun j : Fin L => m + 1 ≤ j.val),
        (fun v => ∑ x, N.c v x) (Sum.inl j.castSucc) = 2 * ((L:ℝ) - 1 - m) := by
      rw [← cnt L m (by omega)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := (Finset.mem_filter.1 hj).2
      obtain ⟨j, hj'⟩ := j
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by simp at hj; omega⟩
      exact deg N i hj'
    rw [c] at b
    push_cast
    linarith

lemma inj0 {L : ℕ} {Y : Type} [Fintype Y] (N : TunnelNetwork L Y)
    (u : (Fin (L + 1) ⊕ Y) → ℝ) (h : IsMeanExitTime N (fun _ => 0) u) : u = 0 := by
  have e : ∑ v, ∑ x, u v * (N.c v x * (u v - u x)) = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [← Finset.mul_sum]
    by_cases hv : v = Sum.inl 0
    · rw [hv, h.1, zero_mul]
    · rw [h.2 v hv, mul_zero]
  have e' : ∑ v, ∑ x, u x * (N.c v x * (u x - u v)) = 0 := by
    rw [Finset.sum_comm, ← e]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => ?_
    rw [N.symm]
  have s : ∑ v, ∑ x, N.c v x * (u v - u x)^2 = 0 := by
    calc _ = ∑ v, ∑ x, u v * (N.c v x * (u v - u x)) + ∑ v, ∑ x, u x * (N.c v x * (u x - u v)) := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => ?_
          ring
      _ = 0 := by rw [e, e', add_zero]
  have nn : ∀ v x, 0 ≤ N.c v x * (u v - u x)^2 := fun v x => mul_nonneg (N.nonneg v x) (sq_nonneg _)
  funext v
  refine N.connected u h.1 (fun v x hc => ?_) v
  have s1 := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => Finset.sum_nonneg fun x _ => nn v x)).1 s v (Finset.mem_univ _)
  have s2 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => nn v x)).1 s1 x (Finset.mem_univ _)
  have s3 := (mul_eq_zero.1 s2).resolve_left hc.ne'
  exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 s3)

lemma exu {L : ℕ} {Y : Type} [Fintype Y] (N : TunnelNetwork L Y)
    (w : (Fin (L + 1) ⊕ Y) → ℝ) : ∃! u, IsMeanExitTime N w u := by
  classical
  let T : ((Fin (L + 1) ⊕ Y) → ℝ) →ₗ[ℝ] ((Fin (L + 1) ⊕ Y) → ℝ) :=
    { toFun := fun u v => if v = Sum.inl 0 then u v else ∑ x, N.c v x * (u v - u x)
      map_add' := by
        intro a b; funext v
        by_cases hv : v = Sum.inl 0
        · simp [hv]
        · simp only [hv, if_false, Pi.add_apply, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => by ring
      map_smul' := by
        intro r a; funext v
        by_cases hv : v = Sum.inl 0
        · simp [hv]
        · simp only [hv, if_false, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring }
  have hT : ∀ u v, T u v = if v = Sum.inl 0 then u v else ∑ x, N.c v x * (u v - u x) := fun _ _ => rfl
  have hi : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    apply inj0 N u
    constructor
    · have := congrFun hu (Sum.inl 0)
      rw [hT, if_pos rfl] at this; exact this
    · intro v hv
      have := congrFun hu v
      rw [hT, if_neg hv] at this; exact this
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.1 hi) (fun v => if v = Sum.inl 0 then 0 else w v)
  refine ⟨u, ⟨?_, ?_⟩, ?_⟩
  · have := congrFun hu (Sum.inl 0)
    rw [hT, if_pos rfl, if_pos rfl] at this; exact this
  · intro v hv
    have := congrFun hu v
    rw [hT, if_neg hv, if_neg hv] at this; exact this
  · intro u' h'
    apply hi
    rw [hu]; funext v
    rw [hT]
    by_cases hv : v = Sum.inl 0
    · rw [if_pos hv, if_pos hv, hv, h'.1]
    · rw [if_neg hv, if_neg hv, h'.2 v hv]

lemma dl (a W x : ℝ) : HasDerivAt (fun t => a * t / W) (a / W) x := by
  simpa using ((hasDerivAt_id x).const_mul a).div_const W

lemma prof (A L W D x : ℝ) : HasDerivAt (avgExitProfile A L W D)
    (2 * A / (D * W) + 2 * L / D - (1 / D) * (2 * x)) x := by
  have := (((hasDerivAt_id x).const_mul (2 * A / (D * W))).add ((hasDerivAt_id x).const_mul (2 * L / D))).sub
    ((hasDerivAt_pow 2 x).const_mul (1 / D))
  refine this.congr_deriv ?_
  norm_num

lemma prof2 (A L W D x : ℝ) : deriv (deriv (avgExitProfile A L W D)) x = -(2 / D) := by
  have e : deriv (avgExitProfile A L W D) = fun x => 2 * A / (D * W) + 2 * L / D - (1 / D) * (2 * x) :=
    funext fun x => (prof A L W D x).deriv
  rw [e]
  have := (((hasDerivAt_id x).const_mul 2).const_mul (1 / D)).const_sub (2 * A / (D * W) + 2 * L / D)
  refine (this.congr_deriv ?_).deriv
  ring

lemma hy (W : ℝ) (n : ℕ) (x y : ℝ) : HasDerivAt (fun y => harmonicMode W n x y)
    (Real.sinh ((n : ℝ) * Real.pi * x / W) * (-Real.sin ((n : ℝ) * Real.pi * y / W) * (n * Real.pi / W))) y :=
  ((dl (n * Real.pi) W y).cos).const_mul _

lemma hx (W : ℝ) (n : ℕ) (x y : ℝ) : HasDerivAt (fun x => harmonicMode W n x y)
    (Real.cosh ((n : ℝ) * Real.pi * x / W) * (n * Real.pi / W) * Real.cos ((n : ℝ) * Real.pi * y / W)) x :=
  ((dl (n * Real.pi) W x).sinh).mul_const _

lemma lap (W : ℝ) (n : ℕ) (x y : ℝ) : deriv (deriv (fun t => harmonicMode W n t y)) x +
          deriv (deriv (fun s => harmonicMode W n x s)) y = 0 := by
  rw [funext fun t => (hx W n t y).deriv, funext fun s => (hy W n x s).deriv]
  have b : HasDerivAt (fun s => Real.sinh ((n : ℝ) * Real.pi * x / W) * (-Real.sin ((n : ℝ) * Real.pi * s / W) * (n * Real.pi / W))) _ y :=
    (((dl (n * Real.pi) W y).sin.neg).mul_const _).const_mul _
  rw [((((dl (n * Real.pi) W x).cosh).mul_const _).mul_const _).deriv, b.deriv]
  ring

lemma decay (a : ℝ) (ha : 0 < a) : Real.sinh a / Real.sinh (2 * a) ≤ Real.exp (-a) := by
  have h := Real.sinh_pos_iff.2 ha
  have hc := Real.cosh_pos a
  rw [Real.sinh_two_mul, div_le_iff₀ (by positivity)]
  have h1 : 1 ≤ Real.exp (-a) * (2 * Real.cosh a) := by
    rw [Real.cosh_eq]
    have : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-a)]
  nlinarith

lemma w3 (a b c : ℝ) : ∃ u, IsWidth3ExitTime a b c u := by
  refine ⟨![![0,0,0],
    ![(6+(a+b+c)-(2+(6*(a+b+c)+b)/19)+(a-c)/5)/2, 2+(6*(a+b+c)+b)/19, (6+(a+b+c)-(2+(6*(a+b+c)+b)/19)-(a-c)/5)/2],
    ![(9+2*(a+b+c)-(5*(2+(6*(a+b+c)+b)/19)-7-(a+b+c))+3*(a-c)/5)/2, 5*(2+(6*(a+b+c)+b)/19)-7-(a+b+c),
      (9+2*(a+b+c)-(5*(2+(6*(a+b+c)+b)/19)-7-(a+b+c))-3*(a-c)/5)/2]], ?_⟩
  simp only [IsWidth3ExitTime, Matrix.cons_val]
  refine ⟨trivial, trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

lemma w3m (a b c : ℝ) (u) (h : IsWidth3ExitTime a b c u) : u 1 1 = 2 + (6*(a+b+c)+b)/19 := by
  obtain ⟨_, _, _, h1, h2, h3, h4, h5, h6⟩ := h
  linarith

end OMA_H_O
open OMA_H_O OMA.S_mo_179660 in
theorem OMA.solution : type_of% @OMA.S_mo_179660.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro L hL Y _ N w
    exact ⟨exu N w, fun u h m => formula N w u h m.1 m.2, fun u h m => srw hL N u h m.1 m.2⟩
  · intro A L W D hA hL hW hD
    refine ⟨⟨by simp [avgExitProfile], ?_, prof2 A L W D, ?_⟩, ?_⟩
    · rw [(prof A L W D L).deriv]; ring
    · unfold avgExitProfile; field_simp; ring
    · intro n hn
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      refine ⟨fun y => by simp [harmonicMode], fun x => ⟨?_, ?_⟩, lap W n, ?_⟩
      · rw [(hy W n x 0).deriv]; simp
      · rw [(hy W n x W).deriv, mul_div_assoc _ W W, div_self hW.ne', mul_one, Real.sin_nat_mul_pi]; simp
      · have := decay ((n : ℝ) * Real.pi * L / (2 * W)) (by have := Real.pi_pos; positivity)
        have e1 : (n : ℝ) * Real.pi * (L / 2) / W = (n : ℝ) * Real.pi * L / (2 * W) := by field_simp
        have e2 : (n : ℝ) * Real.pi * L / W = 2 * ((n : ℝ) * Real.pi * L / (2 * W)) := by field_simp
        rw [e1, e2]; exact this
  · intro A hA
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b c
      obtain ⟨u, hu⟩ := w3 a b c
      refine ⟨u, hu, fun v hv => ?_⟩
      have m1 := w3m a b c u hu
      have m2 := w3m a b c v hv
      obtain ⟨p1, p2, p3, h1, h2, h3, h4, h5, h6⟩ := hu
      obtain ⟨q1, q2, q3, g1, g2, g3, g4, g5, g6⟩ := hv
      funext i j
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    · intro a b c u h hs
      have m := w3m a b c u h
      rw [hs] at m
      obtain ⟨_, _, _, h1, h2, h3, h4, h5, h6⟩ := h
      exact ⟨by linarith, m⟩
    · intro a b c u h ha hb hc hs
      have m := w3m a b c u h
      rw [hs] at m
      refine ⟨by linarith, by linarith, ⟨fun e => ⟨by linarith, by linarith, by linarith⟩, fun e => ?_⟩,
        ⟨fun e => ⟨by linarith, by linarith⟩, fun e => ?_⟩⟩
      · linarith [e.2.1]
      · linarith [e.1]
    · obtain ⟨u, hu⟩ := w3 0 A 0
      obtain ⟨v, hv⟩ := w3 (A/2) 0 (A/2)
      have m1 := w3m _ _ _ u hu
      have m2 := w3m _ _ _ v hv
      exact ⟨u, v, hu, hv, by linarith, by linarith⟩

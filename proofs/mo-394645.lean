import OMAStatements.S_mo_394645
import Mathlib
-- Credit: @pankajarm

namespace OMA.X210w6_394645

open OMA.S_mo_394645

theorem iSum_eq (n : Nat) (f : Nat → Int) : iSum n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show iSum n f + f n = _
    rw [ih, Finset.sum_range_succ]

theorem ziSum_eq (n : Nat) (f : Nat → Int × Int) :
    ziSum n f = (∑ k ∈ Finset.range n, (f k).1, ∑ k ∈ Finset.range n, (f k).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show ziAdd (ziSum n f) (f n) = _
    rw [ih, Finset.sum_range_succ, Finset.sum_range_succ]
    rfl

theorem inner_eq (N : Nat) (u v : Nat → Int × Int) :
    vecInner N u v = ∑ k ∈ Finset.range N, ((u k).1 * (v k).1 + (u k).2 * (v k).2) :=
  iSum_eq _ _

theorem inner_comm (N : Nat) (u v : Nat → Int × Int) : vecInner N u v = vecInner N v u := by
  rw [inner_eq, inner_eq]
  refine Finset.sum_congr rfl (fun k _ => by ring)

theorem inner_zero_left (N : Nat) (u v : Nat → Int × Int) (h : IsZeroVec N u) :
    vecInner N u v = 0 := by
  rw [inner_eq]
  refine Finset.sum_eq_zero (fun k hk => ?_)
  rw [h k (Finset.mem_range.1 hk)]
  simp [ziZero]

theorem inner_add_left (N : Nat) (u u' v : Nat → Int × Int) :
    vecInner N (vecAdd u u') v = vecInner N u v + vecInner N u' v := by
  rw [inner_eq, inner_eq, inner_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [vecAdd, ziAdd]
  ring

theorem inner_self_nonneg (N : Nat) (u : Nat → Int × Int) : 0 ≤ vecInner N u u := by
  rw [inner_eq]
  exact Finset.sum_nonneg (fun k _ => by nlinarith [sq_nonneg (u k).1, sq_nonneg (u k).2])

theorem inner_self_zero (N : Nat) (u : Nat → Int × Int) (h : vecInner N u u = 0) :
    IsZeroVec N u := by
  rw [inner_eq] at h
  have h' := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => by nlinarith [sq_nonneg (u k).1, sq_nonneg (u k).2])).1 h
  intro k hk
  have := h' k (Finset.mem_range.2 hk)
  have h1 : (u k).1 = 0 := by nlinarith [sq_nonneg (u k).1, sq_nonneg (u k).2]
  have h2 : (u k).2 = 0 := by nlinarith [sq_nonneg (u k).1, sq_nonneg (u k).2]
  exact Prod.ext h1 h2

/-- Real unit vector. -/
def e1 (k : Nat) (j : Nat) : Int × Int := if j = k then (1, 0) else ziZero
/-- Imaginary unit vector. -/
def e2 (k : Nat) (j : Nat) : Int × Int := if j = k then (0, 1) else ziZero

theorem inner_e1 (N : Nat) (w : Nat → Int × Int) (k : Nat) (hk : k < N) :
    vecInner N w (e1 k) = (w k).1 := by
  rw [inner_eq, Finset.sum_eq_single k]
  · simp [e1]
  · intro j _ hj; simp [e1, hj, ziZero]
  · intro h; exact absurd (Finset.mem_range.2 hk) h

theorem inner_e2 (N : Nat) (w : Nat → Int × Int) (k : Nat) (hk : k < N) :
    vecInner N w (e2 k) = (w k).2 := by
  rw [inner_eq, Finset.sum_eq_single k]
  · simp [e2]
  · intro j _ hj; simp [e2, hj, ziZero]
  · intro h; exact absurd (Finset.mem_range.2 hk) h

theorem adj_symm {N : Nat} {D Ds : (Nat → Int × Int) → (Nat → Int × Int)}
    (h : IsFormalAdjoint N D Ds) (a b : Nat → Int × Int) :
    vecInner N (Ds a) b = vecInner N a (D b) := by
  rw [inner_comm, ← h, inner_comm]

theorem adj_zero {N : Nat} {D Ds : (Nat → Int × Int) → (Nat → Int × Int)}
    (h : IsFormalAdjoint N D Ds) (a : Nat → Int × Int) (ha : IsZeroVec N a) :
    IsZeroVec N (D a) := by
  intro k hk
  have h1 : (D a k).1 = 0 := by
    rw [← inner_e1 N (D a) k hk, h, inner_zero_left N a _ ha]
  have h2 : (D a k).2 = 0 := by
    rw [← inner_e2 N (D a) k hk, h, inner_zero_left N a _ ha]
  exact Prod.ext h1 h2

theorem adjS_zero {N : Nat} {D Ds : (Nat → Int × Int) → (Nat → Int × Int)}
    (h : IsFormalAdjoint N D Ds) (a : Nat → Int × Int) (ha : IsZeroVec N a) :
    IsZeroVec N (Ds a) := by
  intro k hk
  have h1 : (Ds a k).1 = 0 := by
    rw [← inner_e1 N (Ds a) k hk, adj_symm h, inner_zero_left N a _ ha]
  have h2 : (Ds a k).2 = 0 := by
    rw [← inner_e2 N (Ds a) k hk, adj_symm h, inner_zero_left N a _ ha]
  exact Prod.ext h1 h2

theorem vecAdd_zero {N : Nat} (a b : Nat → Int × Int) (ha : IsZeroVec N a)
    (hb : IsZeroVec N b) : IsZeroVec N (vecAdd a b) := by
  intro k hk
  simp only [vecAdd, ha k hk, hb k hk]
  rfl

theorem lap_iff (N : Nat) (D Ds : (Nat → Int × Int) → (Nat → Int × Int))
    (h : IsFormalAdjoint N D Ds) (u : Nat → Int × Int) :
    IsZeroVec N (laplacian D Ds u) ↔ IsZeroVec N (D u) ∧ IsZeroVec N (Ds u) := by
  constructor
  · intro hl
    have h0 := inner_zero_left N _ u hl
    have e : laplacian D Ds u = vecAdd (D (Ds u)) (Ds (D u)) := rfl
    have t1 : vecInner N (D (Ds u)) u = vecInner N (Ds u) (Ds u) := h _ _
    have t2 : vecInner N (Ds (D u)) u = vecInner N (D u) (D u) := adj_symm h _ _
    rw [e, inner_add_left, t1, t2] at h0
    have n1 := inner_self_nonneg N (Ds u)
    have n2 := inner_self_nonneg N (D u)
    exact ⟨inner_self_zero N _ (by linarith), inner_self_zero N _ (by linarith)⟩
  · rintro ⟨h1, h2⟩
    exact vecAdd_zero _ _ (adj_zero h _ h2) (adjS_zero h _ h1)

theorem part1b : ∀ (N : Nat) (Del DelS Dbar DbarS : (Nat → Int × Int) → (Nat → Int × Int)),
      IsFormalAdjoint N Del DelS →
      IsFormalAdjoint N Dbar DbarS →
      (∀ u, EqVec N (laplacian Dbar DbarS u) (laplacian Del DelS u)) →
      ∀ u, IsZeroVec N (laplacian Dbar DbarS u) →
        IsZeroVec N (Del u) ∧ IsZeroVec N (DelS u) := by
  intro N Del DelS Dbar DbarS h1 _ heq u hu
  apply (lap_iff N Del DelS h1 u).1
  intro k hk
  rw [← heq u k hk]
  exact hu k hk

theorem part1c : ∀ (N : Nat) (Del DelS Dbar DbarS HStar : (Nat → Int × Int) → (Nat → Int × Int)),
      IsFormalAdjoint N Del DelS →
      IsFormalAdjoint N Dbar DbarS →
      (∀ u, IsZeroVec N (laplacian Dbar DbarS u) → IsZeroVec N (laplacian Dbar DbarS (HStar u))) →
      (∀ u, IsZeroVec N (DelS u) ↔ IsZeroVec N (Del (HStar u))) →
      (∀ u, IsZeroVec N (laplacian Dbar DbarS u) → IsZeroVec N (Del u)) →
      ∀ u, IsZeroVec N (laplacian Dbar DbarS u) →
        IsZeroVec N (DelS u) ∧
        IsZeroVec N (laplacian Del DelS u) ∧
        IsZeroVec N (laplacian (fun v => vecAdd (Del v) (Dbar v))
          (fun v => vecAdd (DelS v) (DbarS v)) u) := by
  intro N Del DelS Dbar DbarS HStar h1 h2 hH hstar hker u hu
  have hDelS : IsZeroVec N (DelS u) := (hstar u).2 (hker _ (hH u hu))
  have hDel : IsZeroVec N (Del u) := hker u hu
  have hb := (lap_iff N Dbar DbarS h2 u).1 hu
  refine ⟨hDelS, (lap_iff N Del DelS h1 u).2 ⟨hDel, hDelS⟩, ?_⟩
  have hs : IsZeroVec N (vecAdd (DelS u) (DbarS u)) := vecAdd_zero _ _ hDelS hb.2
  have hd : IsZeroVec N (vecAdd (Del u) (Dbar u)) := vecAdd_zero _ _ hDel hb.1
  show IsZeroVec N (vecAdd (vecAdd (Del (vecAdd (DelS u) (DbarS u))) (Dbar (vecAdd (DelS u) (DbarS u))))
    (vecAdd (DelS (vecAdd (Del u) (Dbar u))) (DbarS (vecAdd (Del u) (Dbar u)))))
  exact vecAdd_zero _ _ (vecAdd_zero _ _ (adj_zero h1 _ hs) (adj_zero h2 _ hs))
    (vecAdd_zero _ _ (adjS_zero h1 _ hd) (adjS_zero h2 _ hd))

theorem part1d :
    ((∀ u, IsZeroVec 5 (ddbarExDel (ddbarExDel u)) ∧
           IsZeroVec 5 (ddbarExDbar (ddbarExDbar u)) ∧
           IsZeroVec 5 (vecAdd (ddbarExDel (ddbarExDbar u)) (ddbarExDbar (ddbarExDel u)))) ∧
     (∀ u, IsZeroVec 5 (ddbarExDel u) → (∃ v, EqVec 5 u (ddbarExDbar v)) →
           ∃ w, EqVec 5 u (ddbarExDel (ddbarExDbar w))) ∧
     (∀ u, IsZeroVec 5 (ddbarExDbar u) → (∃ v, EqVec 5 u (ddbarExDel v)) →
           ∃ w, EqVec 5 u (ddbarExDel (ddbarExDbar w))) ∧
     (∀ u v, ddbarExMetric u v = ddbarExMetric v u) ∧
     (∀ u, 0 ≤ ddbarExMetric u u ∧ (ddbarExMetric u u = 0 ↔ IsZeroVec 5 u)) ∧
     IsZeroVec 5 (ddbarExDbar ddbarExCounterVec) ∧
     (∀ v, ddbarExMetric ddbarExCounterVec (ddbarExDbar v) = 0) ∧
     ddbarExDel ddbarExCounterVec 3 ≠ ziZero) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    refine ⟨?_, ?_, ?_⟩ <;> intro k hk <;> interval_cases k <;>
      simp [ddbarExDel, ddbarExDbar, vecAdd, ziAdd, ziZero, ziNeg]
  · rintro u hu ⟨v, hv⟩
    refine ⟨fun _ => ziNeg (v 1), ?_⟩
    have h3 := hu 3 (by norm_num)
    have v0 := hv 0 (by norm_num)
    have v1 := hv 1 (by norm_num)
    have v2 := hv 2 (by norm_num)
    have v3 := hv 3 (by norm_num)
    have v4 := hv 4 (by norm_num)
    simp only [ddbarExDel, ddbarExDbar] at h3 v0 v1 v2 v3 v4
    norm_num at h3 v0 v1 v2 v3 v4
    intro k hk
    interval_cases k <;> simp [ddbarExDel, ddbarExDbar, v0, v1, v2, v3, v4] <;>
      simp_all
  · rintro u hu ⟨v, hv⟩
    refine ⟨fun _ => v 2, ?_⟩
    have h2 := hu 2 (by norm_num)
    have h3 := hu 3 (by norm_num)
    have v0 := hv 0 (by norm_num)
    have v1 := hv 1 (by norm_num)
    have v2 := hv 2 (by norm_num)
    have v3 := hv 3 (by norm_num)
    have v4 := hv 4 (by norm_num)
    simp only [ddbarExDel, ddbarExDbar] at h2 h3 v0 v1 v2 v3 v4
    norm_num at h2 h3 v0 v1 v2 v3 v4
    intro k hk
    interval_cases k <;> simp [ddbarExDel, ddbarExDbar, v0, v1, v2, v3, v4] <;>
      simp_all [ziNeg, ziZero, Prod.ext_iff]
  · intro u v; simp only [ddbarExMetric]; ring
  · intro u
    have hid : ddbarExMetric u u = (u 0).1 ^ 2 + (u 0).2 ^ 2 + (u 1).1 ^ 2 + (u 1).2 ^ 2 +
        (u 3).1 ^ 2 + (u 3).2 ^ 2 + (u 2).1 ^ 2 + ((u 2).1 + (u 4).1) ^ 2 +
        (u 2).2 ^ 2 + ((u 2).2 + (u 4).2) ^ 2 := by
      simp only [ddbarExMetric]; ring
    have a1 := sq_nonneg (u 0).1
    have a2 := sq_nonneg (u 0).2
    have a3 := sq_nonneg (u 1).1
    have a4 := sq_nonneg (u 1).2
    have a5 := sq_nonneg (u 3).1
    have a6 := sq_nonneg (u 3).2
    have a7 := sq_nonneg ((u 2).1 + (u 4).1)
    have a8 := sq_nonneg ((u 2).2 + (u 4).2)
    have a9 := sq_nonneg (u 2).1
    have a10 := sq_nonneg (u 2).2
    rw [hid]
    refine ⟨by linarith, ?_⟩
    constructor
    · intro h k hk
      have b1 : (u 0).1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
      have b2 : (u 0).2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
      have b3 : (u 1).1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
      have b4 : (u 1).2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
      have b5 : (u 3).1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
      have b6 : (u 3).2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
      have b9 : (u 2).1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
      have b10 : (u 2).2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
      have c7 : (u 2).1 + (u 4).1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
      have c8 : (u 2).2 + (u 4).2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
      have b7 : (u 4).1 = 0 := by linarith
      have b8 : (u 4).2 = 0 := by linarith
      interval_cases k
      · exact Prod.ext b1 b2
      · exact Prod.ext b3 b4
      · exact Prod.ext b9 b10
      · exact Prod.ext b5 b6
      · exact Prod.ext b7 b8
    · intro h
      have z0 := h 0 (by norm_num)
      have z1 := h 1 (by norm_num)
      have z2 := h 2 (by norm_num)
      have z3 := h 3 (by norm_num)
      have z4 := h 4 (by norm_num)
      simp [z0, z1, z2, z3, z4, ziZero]
  · intro k hk
    interval_cases k <;> simp [ddbarExDbar, ddbarExCounterVec, ziNeg, ziZero]
  · intro v
    simp only [ddbarExMetric, ddbarExCounterVec, ddbarExDbar]
    norm_num [ziZero]
  · simp [ddbarExDel, ddbarExCounterVec, ziZero]


/-! ### Matrix representation of operators on the first 64 coordinates -/

/-- Matrix product over the first 64 indices. -/
def mm (M N : Nat → Nat → Int) (k s : Nat) : Int := ∑ mid ∈ Finset.range 64, M k mid * N mid s

/-- `F` acts on the first 64 coordinates as the matrix `M`. -/
def Rep (F : (Nat → Int × Int) → (Nat → Int × Int)) (M : Nat → Nat → Int) : Prop :=
  ∀ u k, k < 64 → F u k = applyMat64 M u k

theorem app_eq (M : Nat → Nat → Int) (u : Nat → Int × Int) (k : Nat) :
    applyMat64 M u k = (∑ s ∈ Finset.range 64, M k s * (u s).1,
      ∑ s ∈ Finset.range 64, M k s * (u s).2) := by
  unfold applyMat64; rw [ziSum_eq]; rfl

theorem app_congr_vec (M : Nat → Nat → Int) (u u' : Nat → Int × Int) (h : EqVec 64 u u')
    (k : Nat) : applyMat64 M u k = applyMat64 M u' k := by
  rw [app_eq, app_eq]
  congr 1 <;> refine Finset.sum_congr rfl (fun s hs => ?_) <;> rw [h s (Finset.mem_range.1 hs)]

theorem app_congr_mat (M M' : Nat → Nat → Int) (u : Nat → Int × Int) (k : Nat)
    (h : ∀ s, s < 64 → M k s = M' k s) : applyMat64 M u k = applyMat64 M' u k := by
  rw [app_eq, app_eq]
  congr 1 <;> refine Finset.sum_congr rfl (fun s hs => ?_) <;> rw [h s (Finset.mem_range.1 hs)]

theorem app_zero_vec (M : Nat → Nat → Int) (u : Nat → Int × Int) (h : IsZeroVec 64 u)
    (k : Nat) : applyMat64 M u k = ziZero := by
  rw [app_eq]
  simp only [ziZero, Prod.mk.injEq]
  constructor <;> refine Finset.sum_eq_zero (fun s hs => ?_) <;>
    rw [h s (Finset.mem_range.1 hs)] <;> simp [ziZero]

theorem rep_comp {F G : (Nat → Int × Int) → (Nat → Int × Int)} {M N : Nat → Nat → Int}
    (hF : Rep F M) (hG : Rep G N) : Rep (fun u => F (G u)) (mm M N) := by
  intro u k hk
  show F (G u) k = _
  rw [hF _ k hk, app_congr_vec M (G u) (applyMat64 N u) (fun s hs => hG u s hs)]
  rw [app_eq, app_eq]
  simp only [app_eq, mm, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  congr 1 <;> exact Finset.sum_comm

theorem rep_add {F G H : (Nat → Int × Int) → (Nat → Int × Int)} {M N : Nat → Nat → Int}
    (hH : ∀ u k, H u k = vecAdd (F u) (G u) k) (hF : Rep F M) (hG : Rep G N) :
    Rep H (fun k s => M k s + N k s) := by
  intro u k hk
  rw [hH, vecAdd, hF u k hk, hG u k hk, app_eq, app_eq, app_eq]
  simp only [ziAdd, add_mul, Finset.sum_add_distrib]

theorem rep_lap {D Ds : (Nat → Int × Int) → (Nat → Int × Int)} {M Mt : Nat → Nat → Int}
    (hD : Rep D M) (hDs : Rep Ds Mt) :
    Rep (laplacian D Ds) (fun k s => mm M Mt k s + mm Mt M k s) :=
  rep_add (F := fun u => D (Ds u)) (G := fun u => Ds (D u)) (fun _ _ => rfl)
    (rep_comp hD hDs) (rep_comp hDs hD)

theorem rep_congr {F : (Nat → Int × Int) → (Nat → Int × Int)} {M M' : Nat → Nat → Int}
    (hF : Rep F M) (h : ∀ k s, k < 64 → s < 64 → M k s = M' k s) : Rep F M' := by
  intro u k hk
  rw [hF u k hk]
  exact app_congr_mat M M' u k (fun s hs => h k s hk hs)

theorem rep_zero {F : (Nat → Int × Int) → (Nat → Int × Int)} {M : Nat → Nat → Int}
    (hF : Rep F M) (h : ∀ k s, k < 64 → s < 64 → M k s = 0) (u : Nat → Int × Int) :
    IsZeroVec 64 (F u) := by
  intro k hk
  rw [hF u k hk, app_eq]
  simp only [ziZero, Prod.mk.injEq]
  constructor <;> refine Finset.sum_eq_zero (fun s hs => ?_) <;>
    rw [h k s hk (Finset.mem_range.1 hs)] <;> simp

theorem rep_eq {F G : (Nat → Int × Int) → (Nat → Int × Int)} {M N : Nat → Nat → Int}
    (hF : Rep F M) (hG : Rep G N) (h : ∀ k s, k < 64 → s < 64 → M k s = N k s)
    (u : Nat → Int × Int) : EqVec 64 (F u) (G u) := by
  intro k hk
  rw [hF u k hk, hG u k hk]
  exact app_congr_mat M N u k (fun s hs => h k s hk hs)

theorem rep_smul {G : (Nat → Int × Int) → (Nat → Int × Int)} {N : Nat → Nat → Int}
    (c : Int) (hG : Rep G N) : Rep (fun u => vecSmul c (G u)) (fun k s => c * N k s) := by
  intro u k hk
  show ziSmul c (G u k) = _
  rw [hG u k hk, app_eq, app_eq]
  simp only [ziSmul, Finset.mul_sum, mul_assoc]

theorem rep_app (M : Nat → Nat → Int) : Rep (applyMat64 M) M := fun _ _ _ => rfl

theorem adj_app (M : Nat → Nat → Int) : IsFormalAdjoint 64 (applyMat64 M) (applyMat64T M) := by
  intro u v
  rw [inner_eq, inner_eq]
  have e1 : ∀ k, applyMat64 M u k = (∑ s ∈ Finset.range 64, M k s * (u s).1,
      ∑ s ∈ Finset.range 64, M k s * (u s).2) := app_eq M u
  have e2 : ∀ k, applyMat64T M v k = (∑ s ∈ Finset.range 64, M s k * (v s).1,
      ∑ s ∈ Finset.range 64, M s k * (v s).2) := app_eq (fun d s => M s d) v
  simp only [e1, e2, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => M x y * (u y).1 * (v x).1),
    Finset.sum_comm (f := fun x y => M x y * (u y).2 * (v x).2)]
  congr 1 <;> refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem mm_sparse (M N : Nat → Nat → Int) (t : Nat → Nat) (c : Nat → Int)
    (hN : ∀ mid s, mid < 64 → s < 64 → N mid s = if mid = t s then c s else 0)
    (k s : Nat) (hs : s < 64) :
    mm M N k s = if t s < 64 then M k (t s) * c s else 0 := by
  unfold mm
  rw [Finset.sum_congr rfl (fun mid hmid => by rw [hN mid s (Finset.mem_range.1 hmid) hs])]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range]

theorem mm_add_right (M N1 N2 : Nat → Nat → Int) (k s : Nat) :
    mm M (fun a b => N1 a b + N2 a b) k s = mm M N1 k s + mm M N2 k s := by
  unfold mm; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem tr_shift (n : Nat) (c : Nat → Int) (mid s : Nat) :
    (if s = mid + n then c mid else 0) =
      if mid = s - n then (if n ≤ s then c (s - n) else 0) else 0 := by
  by_cases h1 : s = mid + n
  · subst h1
    rw [if_pos rfl, if_pos (by omega), if_pos (by omega)]
    congr 1; omega
  · rw [if_neg h1]
    by_cases h2 : mid = s - n
    · rw [if_pos h2, if_neg]; omega
    · rw [if_neg h2]

/-! ### Explicit sparse forms of the Kasuya operators -/

/-- Coefficients of `∂`. -/
def cA (s : Nat) : Int := [0, 0, -1, 0, 1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, -1, 0, -2, 0, 0, 0,
  -1, 0, -1, 0, -2, 0, 0, 0, -1, 0, 1, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 2, 0, 1, 0, 0, 0, -1, 0,
  1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0].getD s 0
/-- Coefficients of `∂̄`. -/
def cB (s : Nat) : Int := [0, 0, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 2, -2, 0, 0,
  -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, -2, 2, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1,
  -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD s 0
/-- Coefficients of `∂∂̄`. -/
def cM (s : Nat) : Int := [0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -4, 0, 0, 0,
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD s 0
/-- Preimage coefficients for the first `∂∂̄`-lemma. -/
def cX1 (s : Nat) : Int := [0, 0, 0, 4, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 0, 0, 0,
  4, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, -2, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0,
  -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD s 0
/-- Correction coefficients for the first `∂∂̄`-lemma. -/
def cQ1 (s : Nat) : Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, -4, 0, -2, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, -4, 0, 4, 0, 0].getD s 0
/-- Preimage coefficients for the second `∂∂̄`-lemma. -/
def cX2 (s : Nat) : Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, -4, 0, 2, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, -2, 0, 4, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 4, 0, -4, 0, 0, 0].getD s 0
/-- Correction coefficients for the second `∂∂̄`-lemma. -/
def cQ2 (s : Nat) : Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, -4, 0, 2, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, -2, 0, 4, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 4, 0, -4, 0, 0].getD s 0

/-- A shift matrix `d = s + n` with coefficients `c`. -/
def up (n : Nat) (c : Nat → Int) (d s : Nat) : Int := if d = s + n then c s else 0
/-- A shift matrix `d = s - n` with coefficients `c`. -/
def dn (n : Nat) (c : Nat → Int) (d s : Nat) : Int := if d = s - n then c s else 0
/-- Transposed shift coefficients. -/
def trc (n : Nat) (c : Nat → Int) (s : Nat) : Int := if n ≤ s then c (s - n) else 0

theorem up_tr (n : Nat) (c : Nat → Int) (mid s : Nat) : up n c s mid = dn n (trc n c) mid s :=
  tr_shift n c mid s

set_option maxRecDepth 100000 in
theorem tabA : ∀ s, s < 64 → ∀ d, d < 64 → kasuyaDelMat d s = up 1 cA d s := by decide

set_option maxRecDepth 100000 in
theorem tabB : ∀ s, s < 64 → ∀ d, d < 64 → kasuyaDbarMat d s = up 8 cB d s := by decide

theorem repDel : Rep kasuyaDel (up 1 cA) :=
  rep_congr (rep_app _) (fun k s hk hs => tabA s hs k hk)
theorem repDbar : Rep kasuyaDbar (up 8 cB) :=
  rep_congr (rep_app _) (fun k s hk hs => tabB s hs k hk)
theorem repDelS : Rep kasuyaDelStar (dn 1 (trc 1 cA)) :=
  rep_congr (M := fun d s => kasuyaDelMat s d) (fun _ _ _ => rfl)
    (fun k s hk hs => by rw [tabA k hk s hs, up_tr])
theorem repDbarS : Rep kasuyaDbarStar (dn 8 (trc 8 cB)) :=
  rep_congr (M := fun d s => kasuyaDbarMat s d) (fun _ _ _ => rfl)
    (fun k s hk hs => by rw [tabB k hk s hs, up_tr])
theorem repD : Rep kasuyaD (fun k s => up 1 cA k s + up 8 cB k s) :=
  rep_add (fun _ _ => rfl) repDel repDbar
theorem repDS : Rep kasuyaDStar (fun k s => dn 1 (trc 1 cA) k s + dn 8 (trc 8 cB) k s) :=
  rep_add (fun _ _ => rfl) repDelS repDbarS

theorem up_sp (n : Nat) (c : Nat → Int) :
    ∀ mid s, mid < 64 → s < 64 → up n c mid s = if mid = s + n then c s else 0 :=
  fun _ _ _ _ => rfl
theorem dn_sp (n : Nat) (c : Nat → Int) :
    ∀ mid s, mid < 64 → s < 64 → dn n c mid s = if mid = s - n then c s else 0 :=
  fun _ _ _ _ => rfl

/-- Sparse evaluation of a product with an upward shift on the right. -/
def spU (M : Nat → Nat → Int) (n : Nat) (c : Nat → Int) (k s : Nat) : Int :=
  if s + n < 64 then M k (s + n) * c s else 0
/-- Sparse evaluation of a product with a downward shift on the right. -/
def spD (M : Nat → Nat → Int) (n : Nat) (c : Nat → Int) (k s : Nat) : Int :=
  if s - n < 64 then M k (s - n) * c s else 0

theorem mm_up (M : Nat → Nat → Int) (n : Nat) (c : Nat → Int) (k s : Nat) (hs : s < 64) :
    mm M (up n c) k s = spU M n c k s :=
  mm_sparse M (up n c) (fun s => s + n) c (up_sp n c) k s hs
theorem mm_dn (M : Nat → Nat → Int) (n : Nat) (c : Nat → Int) (k s : Nat) (hs : s < 64) :
    mm M (dn n c) k s = spD M n c k s :=
  mm_sparse M (dn n c) (fun s => s - n) c (dn_sp n c) k s hs

/-- `∂ ∘ ∂̄` in closed form. -/
def matM : Nat → Nat → Int := up 9 cM

set_option maxRecDepth 100000 in
theorem chkM : ∀ k, k < 64 → ∀ s, s < 64 → spU (up 1 cA) 8 cB k s = matM k s := by decide

theorem repDelDbar : Rep (fun u => kasuyaDel (kasuyaDbar u)) matM :=
  rep_congr (rep_comp repDel repDbar) (fun k s hk hs => by rw [mm_up _ _ _ _ _ hs, chkM k hk s hs])

set_option maxRecDepth 100000 in
theorem chk1 : ∀ k, k < 64 → ∀ s, s < 64 → spU (up 1 cA) 1 cA k s = 0 := by decide
set_option maxRecDepth 100000 in
theorem chk2 : ∀ k, k < 64 → ∀ s, s < 64 → spU (up 8 cB) 8 cB k s = 0 := by decide
set_option maxRecDepth 100000 in
theorem chk3 : ∀ k, k < 64 → ∀ s, s < 64 →
    spU (up 1 cA) 8 cB k s + spU (up 8 cB) 1 cA k s = 0 := by decide
set_option maxRecDepth 100000 in
theorem chk4 : ∀ k, k < 64 → ∀ s, s < 64 →
    spU (fun k s => up 1 cA k s + up 8 cB k s) 1 cA k s +
      spU (fun k s => up 1 cA k s + up 8 cB k s) 8 cB k s = 0 := by decide
set_option maxRecDepth 100000 in
theorem chk5 : ∀ k, k < 64 → ∀ s, s < 64 →
    spD (up 8 cB) 8 (trc 8 cB) k s + spU (dn 8 (trc 8 cB)) 8 cB k s =
      spD (up 1 cA) 1 (trc 1 cA) k s + spU (dn 1 (trc 1 cA)) 1 cA k s := by decide
set_option maxRecDepth 100000 in
theorem chk6 : ∀ k, k < 64 → ∀ s, s < 64 →
    (spD (fun k s => up 1 cA k s + up 8 cB k s) 1 (trc 1 cA) k s +
      spD (fun k s => up 1 cA k s + up 8 cB k s) 8 (trc 8 cB) k s) +
    (spU (fun k s => dn 1 (trc 1 cA) k s + dn 8 (trc 8 cB) k s) 1 cA k s +
      spU (fun k s => dn 1 (trc 1 cA) k s + dn 8 (trc 8 cB) k s) 8 cB k s) =
    2 * (spD (up 8 cB) 8 (trc 8 cB) k s + spU (dn 8 (trc 8 cB)) 8 cB k s) := by decide
set_option maxRecDepth 100000 in
theorem chk7 : ∀ k, k < 64 → ∀ s, s < 64 →
    4 * up 8 cB k s = spD matM 1 cX1 k s + spU (dn 1 cQ1) 9 cM k s := by decide
set_option maxRecDepth 100000 in
theorem chk8 : ∀ k, k < 64 → ∀ s, s < 64 →
    4 * up 1 cA k s = spD matM 8 cX2 k s + spU (dn 8 cQ2) 9 cM k s := by decide


theorem adjDel : IsFormalAdjoint 64 kasuyaDel kasuyaDelStar := fun u v => adj_app kasuyaDelMat u v
theorem adjDbar : IsFormalAdjoint 64 kasuyaDbar kasuyaDbarStar :=
  fun u v => adj_app kasuyaDbarMat u v

theorem lapEq (u : Nat → Int × Int) : EqVec 64 (kasuyaLapDbar u) (kasuyaLapDel u) :=
  rep_eq (F := laplacian kasuyaDbar kasuyaDbarStar) (G := laplacian kasuyaDel kasuyaDelStar)
    (rep_lap repDbar repDbarS) (rep_lap repDel repDelS) (fun k s hk hs => by
      rw [mm_dn _ _ _ _ _ hs, mm_up _ _ _ _ _ hs, mm_dn _ _ _ _ _ hs, mm_up _ _ _ _ _ hs]
      exact chk5 k hk s hs) u

theorem lapD (u : Nat → Int × Int) : EqVec 64 (kasuyaLapD u) (vecSmul 2 (kasuyaLapDbar u)) :=
  rep_eq (F := laplacian kasuyaD kasuyaDStar)
    (G := fun u => vecSmul 2 (laplacian kasuyaDbar kasuyaDbarStar u))
    (rep_lap repD repDS) (rep_smul 2 (rep_lap repDbar repDbarS)) (fun k s hk hs => by
      rw [mm_add_right, mm_add_right, mm_dn _ _ _ _ _ hs, mm_dn _ _ _ _ _ hs,
        mm_up _ _ _ _ _ hs, mm_up _ _ _ _ _ hs, mm_dn _ _ _ _ _ hs, mm_up _ _ _ _ _ hs]
      exact chk6 k hk s hs) u

theorem part2 :
    (IsFormalAdjoint 64 kasuyaDel kasuyaDelStar ∧
     IsFormalAdjoint 64 kasuyaDbar kasuyaDbarStar ∧
     (∀ u, IsZeroVec 64 (kasuyaDel (kasuyaDel u)) ∧
           IsZeroVec 64 (kasuyaDbar (kasuyaDbar u)) ∧
           IsZeroVec 64 (vecAdd (kasuyaDel (kasuyaDbar u)) (kasuyaDbar (kasuyaDel u))) ∧
           IsZeroVec 64 (kasuyaD (kasuyaD u))) ∧
     (∀ u, EqVec 64 (kasuyaLapDbar u) (kasuyaLapDel u) ∧
           EqVec 64 (kasuyaLapD u) (vecSmul 2 (kasuyaLapDbar u))) ∧
     (∀ u, IsZeroVec 64 (kasuyaLapDbar u) →
           IsZeroVec 64 (kasuyaDel u) ∧
           IsZeroVec 64 (kasuyaDelStar u) ∧
           IsZeroVec 64 (kasuyaLapDel u) ∧
           IsZeroVec 64 (kasuyaLapD u))) := by
  refine ⟨adjDel, adjDbar, fun u => ⟨?_, ?_, ?_, ?_⟩, fun u => ⟨lapEq u, lapD u⟩, ?_⟩
  · exact rep_zero (rep_comp repDel repDel)
      (fun k s hk hs => by rw [mm_up _ _ _ _ _ hs]; exact chk1 k hk s hs) u
  · exact rep_zero (rep_comp repDbar repDbar)
      (fun k s hk hs => by rw [mm_up _ _ _ _ _ hs]; exact chk2 k hk s hs) u
  · exact rep_zero (rep_add (F := fun u => kasuyaDel (kasuyaDbar u))
      (G := fun u => kasuyaDbar (kasuyaDel u))
      (H := fun u => vecAdd (kasuyaDel (kasuyaDbar u)) (kasuyaDbar (kasuyaDel u)))
      (fun _ _ => rfl) (rep_comp repDel repDbar) (rep_comp repDbar repDel))
      (fun k s hk hs => by
        rw [mm_up _ _ _ _ _ hs, mm_up _ _ _ _ _ hs]; exact chk3 k hk s hs) u
  · exact rep_zero (rep_comp repD repD)
      (fun k s hk hs => by
        rw [mm_add_right, mm_up _ _ _ _ _ hs, mm_up _ _ _ _ _ hs]; exact chk4 k hk s hs) u
  · intro u hu
    have h := part1b 64 kasuyaDel kasuyaDelStar kasuyaDbar kasuyaDbarStar adjDel adjDbar
      lapEq u hu
    refine ⟨h.1, h.2, (lap_iff 64 kasuyaDel kasuyaDelStar adjDel u).2 h, ?_⟩
    intro k hk
    rw [lapD u k hk]
    show ziSmul 2 (kasuyaLapDbar u k) = ziZero
    rw [hu k hk]
    rfl

set_option maxRecDepth 100000 in
theorem row19 : ∀ s, s < 64 → up 1 cA 19 s + up 8 cB 19 s = if s = 18 then -2 else 0 := by
  decide
set_option maxRecDepth 100000 in
theorem row37 : ∀ s, s < 64 → up 1 cA 37 s + up 8 cB 37 s = if s = 36 then 2 else 0 := by
  decide

theorem row_collapse (η : Nat → Int × Int) (k t : Nat) (c : Int) (ht : t < 64)
    (hrow : ∀ s, s < 64 → up 1 cA k s + up 8 cB k s = if s = t then c else 0) :
    applyMat64 (fun k s => up 1 cA k s + up 8 cB k s) η k = (c * (η t).1, c * (η t).2) := by
  rw [app_eq]
  have e : ∀ (f : Nat → Int), ∑ s ∈ Finset.range 64, (up 1 cA k s + up 8 cB k s) * f s =
      c * f t := by
    intro f
    rw [Finset.sum_congr rfl (fun s hs => by rw [hrow s (Finset.mem_range.1 hs)])]
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_range, ht]
  rw [e, e]

theorem part3 :
    (¬ IsZeroVec 64 (kasuyaD kasuyaStdOmega) ∧
     (∀ η, IsBidegForm 1 1 η → IsZeroVec 64 (kasuyaD η) →
           η 18 = ziZero ∧ η 36 = ziZero) ∧
     ((2 : Int) * 1 - 1 * 1 = 1 ∧ (2 : Int) + 1 > 2)) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro h
    have h19 := h 19 (by norm_num)
    exact absurd h19 (by decide)
  · intro η _ hd
    have a := hd 19 (by norm_num)
    have b := hd 37 (by norm_num)
    rw [repD η 19 (by norm_num), row_collapse η 19 18 (-2) (by norm_num) row19] at a
    rw [repD η 37 (by norm_num), row_collapse η 37 36 2 (by norm_num) row37] at b
    simp only [ziZero, Prod.mk.injEq] at a b
    constructor
    · exact Prod.ext (show (η 18).1 = 0 by linarith [a.1]) (show (η 18).2 = 0 by linarith [a.2])
    · exact Prod.ext (show (η 36).1 = 0 by linarith [b.1]) (show (η 36).2 = 0 by linarith [b.2])

theorem app_add (M N : Nat → Nat → Int) (u : Nat → Int × Int) (k : Nat) :
    applyMat64 (fun k s => M k s + N k s) u k = ziAdd (applyMat64 M u k) (applyMat64 N u k) := by
  rw [app_eq, app_eq, app_eq]
  simp only [ziAdd, add_mul, Finset.sum_add_distrib]

theorem ddbar_gen (Top : (Nat → Int × Int) → (Nat → Int × Int)) (Tm X Q : Nat → Nat → Int)
    (hT : Rep Top Tm)
    (hchk : ∀ k s, k < 64 → s < 64 → 4 * Tm k s = mm matM X k s + mm Q matM k s)
    (u v : Nat → Int × Int) (hv : EqVec 64 u (Top v)) (hz : IsZeroVec 64 (applyMat64 matM v)) :
    EqVec 64 (vecSmul 4 u) (kasuyaDel (kasuyaDbar (applyMat64 X v))) := by
  intro k hk
  have l1 : vecSmul 4 u k = applyMat64 (fun k s => 4 * Tm k s) v k := by
    show ziSmul 4 (u k) = _
    rw [hv k hk]
    exact rep_smul 4 hT v k hk
  have l0 : kasuyaDel (kasuyaDbar (applyMat64 X v)) k = applyMat64 matM (applyMat64 X v) k :=
    repDelDbar _ k hk
  rw [l1, l0, app_congr_mat _ (fun k s => mm matM X k s + mm Q matM k s) v k
    (fun s hs => hchk k s hk hs), app_add]
  have l2 : applyMat64 (mm matM X) v k = applyMat64 matM (applyMat64 X v) k :=
    (rep_comp (rep_app matM) (rep_app X) v k hk).symm
  have l3 : applyMat64 (mm Q matM) v k = ziZero := by
    rw [← rep_comp (rep_app Q) (rep_app matM) v k hk]
    exact app_zero_vec Q _ hz k
  rw [l2, l3]
  simp [ziAdd, ziZero]

theorem part4a :
    (∀ u, IsZeroVec 64 (kasuyaDel u) → (∃ v, EqVec 64 u (kasuyaDbar v)) →
           ∃ w, EqVec 64 (vecSmul 4 u) (kasuyaDel (kasuyaDbar w))) ∧
     (∀ u, IsZeroVec 64 (kasuyaDbar u) → (∃ v, EqVec 64 u (kasuyaDel v)) →
           ∃ w, EqVec 64 (vecSmul 4 u) (kasuyaDel (kasuyaDbar w))) := by
  constructor
  · rintro u hu ⟨v, hv⟩
    refine ⟨applyMat64 (dn 1 cX1) v, ddbar_gen kasuyaDbar (up 8 cB) (dn 1 cX1) (dn 1 cQ1)
      repDbar (fun k s hk hs => by
        rw [mm_dn _ _ _ _ _ hs,
          show mm (dn 1 cQ1) matM k s = spU (dn 1 cQ1) 9 cM k s from mm_up _ _ _ _ _ hs]
        exact chk7 k hk s hs) u v hv ?_⟩
    intro k hk
    rw [← repDelDbar v k hk]
    show kasuyaDel (kasuyaDbar v) k = ziZero
    rw [repDel _ k hk, app_congr_vec _ _ u (fun s hs => (hv s hs).symm), ← repDel u k hk]
    exact hu k hk
  · rintro u hu ⟨v, hv⟩
    refine ⟨applyMat64 (dn 8 cX2) v, ddbar_gen kasuyaDel (up 1 cA) (dn 8 cX2) (dn 8 cQ2)
      repDel (fun k s hk hs => by
        rw [mm_dn _ _ _ _ _ hs,
          show mm (dn 8 cQ2) matM k s = spU (dn 8 cQ2) 9 cM k s from mm_up _ _ _ _ _ hs]
        exact chk8 k hk s hs) u v hv ?_⟩
    have hneg : EqVec 64 (applyMat64 matM v) (vecSmul (-1) (kasuyaDbar (kasuyaDel v))) :=
      rep_eq (rep_app matM) (rep_smul (-1) (rep_comp repDbar repDel)) (fun k s hk hs => by
        rw [mm_up _ _ _ _ _ hs, ← chkM k hk s hs]
        have := chk3 k hk s hs
        linarith) v
    intro k hk
    rw [hneg k hk]
    show ziSmul (-1) (kasuyaDbar (kasuyaDel v) k) = ziZero
    rw [repDbar _ k hk, app_congr_vec _ _ u (fun s hs => (hv s hs).symm), ← repDbar u k hk,
      hu k hk]
    rfl

theorem bidegP_le (m : Nat) : bidegP m ≤ 3 := by
  simp only [bidegP, countBitsBelow]
  split_ifs <;> omega

theorem bidegQ_le (m : Nat) : bidegQ m ≤ 3 := by
  simp only [bidegQ, countBitsBelow]
  split_ifs <;> omega

theorem nSum_zero (n : Nat) (f : Nat → Nat) (h : ∀ m, m < n → f m = 0) : nSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show nSum n f + f n = 0
    rw [ih (fun m hm => h m (by omega)), h n (by omega)]

theorem hodge_p (p q : Nat) (hp : 4 ≤ p) : kasuyaHodge p q = 0 := by
  apply nSum_zero
  intro m _
  rw [if_neg]
  rintro ⟨h, _⟩
  have := bidegP_le m
  omega

theorem hodge_q (p q : Nat) (hq : 4 ≤ q) : kasuyaHodge p q = 0 := by
  apply nSum_zero
  intro m _
  rw [if_neg]
  rintro ⟨_, h, _⟩
  have := bidegQ_le m
  omega

set_option maxRecDepth 100000 in
theorem hodge_sym_small : ∀ p, p < 4 → ∀ q, q < 4 → kasuyaHodge p q = kasuyaHodge q p := by
  decide

set_option maxRecDepth 100000 in
theorem hodge_serre_small : ∀ p, p < 4 → ∀ q, q < 4 →
    kasuyaHodge p q = kasuyaHodge (3 - p) (3 - q) := by
  decide

set_option maxRecDepth 100000 in
theorem hodge_total : nSum 4 (fun p => nSum 4 (fun q => kasuyaHodge p q)) = 24 := by decide

set_option maxRecDepth 100000 in
theorem hodge21 : kasuyaHodge 2 1 = 3 := by decide

theorem part4 :
    ((∀ u, IsZeroVec 64 (kasuyaDel u) → (∃ v, EqVec 64 u (kasuyaDbar v)) →
           ∃ w, EqVec 64 (vecSmul 4 u) (kasuyaDel (kasuyaDbar w))) ∧
     (∀ u, IsZeroVec 64 (kasuyaDbar u) → (∃ v, EqVec 64 u (kasuyaDel v)) →
           ∃ w, EqVec 64 (vecSmul 4 u) (kasuyaDel (kasuyaDbar w))) ∧
     (∀ p q, kasuyaHodge p q = kasuyaHodge q p) ∧
     (∀ p q, p ≤ 3 → q ≤ 3 → kasuyaHodge p q = kasuyaHodge (3 - p) (3 - q)) ∧
     nSum 4 (fun p => nSum 4 (fun q => kasuyaHodge p q)) = 24 ∧
     kasuyaHodge 2 1 = 3) := by
  refine ⟨part4a.1, part4a.2, ?_, ?_, hodge_total, hodge21⟩
  · intro p q
    by_cases hp : p < 4
    · by_cases hq : q < 4
      · exact hodge_sym_small p hp q hq
      · rw [hodge_q p q (by omega), hodge_p q p (by omega)]
    · rw [hodge_p p q (by omega), hodge_q q p (by omega)]
  · intro p q hp hq
    exact hodge_serre_small p (by omega) q (by omega)

set_option maxRecDepth 100000 in
theorem iw1 : ∀ k, k < 64 → iwasawaDbar iwasawaPhi3 k = ziZero := by decide
set_option maxRecDepth 100000 in
theorem iw2 : ∀ k, k < 64 → iwasawaDbarStar iwasawaPhi3 k = ziZero := by decide
set_option maxRecDepth 100000 in
theorem iw3 : iwasawaDel iwasawaPhi3 3 = (-1, 0) := by decide

theorem part5 :
    (IsBidegForm 1 0 iwasawaPhi3 ∧
     IsZeroVec 64 (iwasawaDbar iwasawaPhi3) ∧
     IsZeroVec 64 (iwasawaDbarStar iwasawaPhi3) ∧
     iwasawaDel iwasawaPhi3 3 = (-1, 0)) := by
  refine ⟨?_, iw1, iw2, iw3⟩
  intro m _ h
  unfold iwasawaPhi3
  split_ifs with h4
  · subst h4
    exact absurd h (by decide)
  · rfl

end OMA.X210w6_394645

open OMA.X210w6_394645 in
theorem OMA.solution : type_of% @OMA.S_mo_394645.main :=
  ⟨fun N D Ds h u => lap_iff N D Ds h u, part1b, part1c, part1d, part2, part3, part4, part5⟩

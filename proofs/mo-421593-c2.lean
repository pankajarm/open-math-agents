import OMAStatements.S_mo_421593_c2
import Mathlib.Order.KonigLemma
import Mathlib.Tactic.Abel

open OMA.S_mo_421593_c2

variable {G M : Type} [Group G] [AddCommGroup M] [DistribMulAction G M]
  {p : ℕ} {x y : M} {c b : G → ℕ → M} {q r : ℕ → M}

private lemma tower (h : dividesAt p x q) (n k : ℕ) :
    (p^k : ℕ) • q (n+k) = q n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_smul, ← Nat.add_assoc, h.2, ih]

private lemma minusTower (hx : dividesAt p x q) (hy : dividesAt p y r) :
    dividesAt p (x-y) (q-r) := by
  constructor
  · exact congrArg₂ (· - ·) hx.1 hy.1
  · intro n
    simp only [Pi.sub_apply, smul_sub, hx.2, hy.2]

private lemma representative (h : Kummer p x c) : ∃ q, dividesAt p x q ∧ c = delta q := by
  obtain ⟨_,q,hq,t,ht,e⟩ := h
  refine ⟨q+t, ⟨?_,?_⟩, ?_⟩
  · simp [hq.1, ht.1]
  · intro n
    simp only [Pi.add_apply, smul_add, hq.2, ht.2]
  funext g n
  rw [e]
  simp only [delta, Pi.add_apply, smul_add]
  abel

private lemma fromTower (h : dividesAt p x q) (hx : fixedBy G x) :
    Kummer p x (delta q : G → ℕ → M) := by
  refine ⟨hx,q,h,0,⟨rfl,by simp⟩,?_⟩
  simp [delta]

private lemma compatible (hf : ∀ x : M, {y : M | p • y = x}.Finite)
    (he : ∀ n : ℕ, ∃ z, fixedBy G z ∧ (p^n : ℕ) • z = x) :
    ∃ z : ℕ → M, dividesAt p x z ∧ ∀ n, fixedBy G (z n) := by
  let D := fun n : ℕ => {z : M // fixedBy G z ∧ (p^n : ℕ) • z = x}
  have : ∀ i, Nonempty (D i) := fun i =>
    let ⟨z,hz⟩ := he i
    ⟨⟨z,hz⟩⟩
  have : Subsingleton (D 0) := ⟨by
    intro a b
    exact Subtype.ext ((show a.val = x by simpa using a.property.2).trans
      (show b.val = x by simpa using b.property.2).symm)⟩
  let proj {i j : ℕ} (h : i ≤ j) (z : D j) : D i :=
    ⟨(p^(j-i) : ℕ) • z.val, (fun g => by
      rw [smul_comm, z.property.1 g]), by
        rw [← mul_smul, ← pow_add, Nat.add_sub_of_le h, z.property.2]⟩
  have fin (i : ℕ) (a : D i) : {u : D (i+1) | proj (Nat.le_succ i) u = a}.Finite := by
    have : Finite {y : M // p • y = a.val} := (hf a.val).to_subtype
    apply Set.finite_coe_iff.mp
    let m : {u : D (i+1) // proj (Nat.le_succ i) u = a} → {y : M // p • y = a.val} :=
      fun u => ⟨u.val.val, by simpa [proj] using congrArg Subtype.val u.property⟩
    apply Finite.of_injective m
    intro u v e
    have he := congrArg (fun t : {y : M // p • y = a.val} => t.val) e
    exact Subtype.ext (Subtype.ext he)
  obtain ⟨z,hz⟩ := exists_seq_forall_proj_of_forall_finite (α := D) proj
    (by intro i a; apply Subtype.ext; simp [proj])
    (by intro i j k hij hjk a; apply Subtype.ext; dsimp [proj]
        rw [← mul_smul, ← pow_add, show j - i + (k-j) = k - i by omega]) fin
  refine ⟨fun i => (z i).val, ⟨?_,?_⟩, fun n => (z n).property.1⟩
  · simpa using (z 0).property.2
  · intro i
    simpa [proj] using congrArg Subtype.val (hz (Nat.le_succ i))

private lemma saturation [TopologicalSpace G] [TopologicalSpace M] (c : G → ℕ → M)
    (hc : cocycle p c) (k : ℕ) (hk : ∃ x, Kummer p x ((p^k : ℕ) • c)) :
    ∃ y, Kummer p y c := by
  obtain ⟨x,hx⟩ := hk
  obtain ⟨q,hq,e⟩ := representative hx
  let r := fun n => q (n+k)
  have er : c = delta r := by
    funext g n
    exact (tower (hc.2.1 g) n k).symm.trans (congrFun (congrFun e g) (n+k))
  have h0 : fixedBy G (r 0) := by
    intro g
    apply sub_eq_zero.mp
    change delta r g 0 = 0
    rw [← er]
    exact (hc.2.1 g).1
  refine ⟨r 0, ?_⟩
  rw [er]
  exact fromTower ⟨rfl,fun n => by
    dsimp [r]; rw [show n+1+k = n+k+1 by omega]; exact hq.2 _⟩ h0

theorem OMA.solution : type_of% @OMA.S_mo_421593_c2.main := by
  intro p _ G M _ _ _ _ _ _ _ sur fin
  refine ⟨?_, ?_, saturation, ?_⟩
  · intro x hx
    choose lift hlift using sur
    let q := Nat.rec (motive := fun _ => M) x (fun _ y => lift y)
    have hq : dividesAt p x q := ⟨rfl,fun n => hlift (q n)⟩
    refine ⟨delta q, ⟨?_,?_,?_⟩, fromTower hq hx⟩
    · apply continuous_pi
      intro i
      exact (continuous_id.smul (continuous_const (y := q i))).sub continuous_const
    · intro g
      refine ⟨sub_eq_zero.mpr (hx g),fun n => ?_⟩
      rw [delta, smul_sub, smul_comm, hq.2]
      rfl
    · intro g h n
      simp only [delta, mul_smul, smul_sub]
      abel
  · intro x y c b hc hb
    obtain ⟨q,hq,rfl⟩ := representative hc
    obtain ⟨r,hr,rfl⟩ := representative hb
    constructor
    · rintro ⟨t,ht,h⟩ n
      have hz := minusTower (minusTower hq hr) ht
      refine ⟨(q-r-t) n, ?_, ?_⟩
      · intro g
        have he := h g n
        simp only [delta] at he
        simp only [Pi.sub_apply, smul_sub]
        exact sub_eq_zero.mp (by rw [← sub_eq_zero] at he; convert he using 1; abel)
      · simpa [hz.1] using tower hz 0 n
    · intro h
      obtain ⟨z,hz,fix⟩ := compatible fin h
      refine ⟨q-r-z, by simpa using minusTower (minusTower hq hr) hz, ?_⟩
      intro g n
      simp only [delta, Pi.sub_apply, smul_sub, fix n g]
      abel
  · intro F hF c hc
    rw [hF c hc]
    constructor
    · rintro ⟨k,hk⟩
      exact saturation c hc k hk
    · rintro ⟨x,hx⟩
      exact ⟨0,x,by simpa using hx⟩

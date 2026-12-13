import OMAStatements.S_mo_110402
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_110402

theorem OMA.x211b_zero {A B : Type} [AddCommGroup A] [AddCommGroup B] {f : A → B}
    (hf : IsAddHom f) : f 0 = 0 := by
  have h := hf 0 0
  simp only [add_zero] at h
  exact (add_eq_left.mp h.symm)

theorem OMA.x211b_sub {A B : Type} [AddCommGroup A] [AddCommGroup B] {f : A → B}
    (hf : IsAddHom f) (x y : A) : f (x - y) = f x - f y := by
  have h := hf (x - y) y
  rw [sub_add_cancel] at h
  rw [h]; abel

theorem OMA.x211b_inj {A B : Type} [AddCommGroup A] [AddCommGroup B] {f : A → B}
    (hf : IsAddHom f) (hinj : ∀ a1 a2 : A, f a1 = f a2 → a1 = a2) (x : A) (hx : x ≠ 0) :
    f x ≠ 0 := by
  intro h
  apply hx
  apply hinj
  rw [h, OMA.x211b_zero hf]

theorem OMA.x211b_pairing {A B k : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup k]
    (pair : A → B → k) (hp : IsNonDegeneratePairing pair) :
    IsSubsingletonGroup A ↔ IsSubsingletonGroup B := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have z1 : ∀ b, pair 0 b = 0 := fun b => OMA.x211b_zero (f := fun a => pair a b)
    (fun x y => h1 x y b)
  have z2 : ∀ a, pair a 0 = 0 := fun a => OMA.x211b_zero (f := fun b => pair a b)
    (fun x y => h2 a x y)
  constructor
  · intro hA b
    apply h4
    intro a
    rw [hA a, z1]
  · intro hB a
    apply h3
    intro b
    rw [hB b, z2]

theorem OMA.x211b_part1 {H1Cred H1C Ext2 H2Cred H2C : Type}
    [AddCommGroup H1Cred] [AddCommGroup H1C] [AddCommGroup Ext2]
    [AddCommGroup H2Cred] [AddCommGroup H2C]
    (u1 : H1Cred → H1C) (δ1 : H1C → Ext2) (j2 : Ext2 → H2Cred) (u2 : H2Cred → H2C)
    (h : IsExtLES u1 δ1 j2 u2) :
    (IsSubsingletonGroup Ext2 ↔
          (∀ y : H1C, ∃ x : H1Cred, u1 x = y) ∧
          (∀ x1 x2 : H2Cred, u2 x1 = u2 x2 → x1 = x2)) ∧
       (IsSubsingletonGroup Ext2 → IsGroupIso u2) := by
  obtain ⟨hu1, hd, hj, hu2, e1, e2, e3, hs⟩ := h
  have fwd : IsSubsingletonGroup Ext2 →
      (∀ y : H1C, ∃ x : H1Cred, u1 x = y) ∧
          (∀ x1 x2 : H2Cred, u2 x1 = u2 x2 → x1 = x2) := by
    intro hE
    refine ⟨fun y => (e1 y).mp (hE _), fun x1 x2 hx => ?_⟩
    have : u2 (x1 - x2) = 0 := by rw [OMA.x211b_sub hu2, hx, sub_self]
    obtain ⟨a, ha⟩ := (e3 _).mp this
    rw [hE a, OMA.x211b_zero hj] at ha
    exact (sub_eq_zero.mp ha.symm)
  refine ⟨⟨fwd, ?_⟩, fun hE => ⟨hu2, (fwd hE).2, hs⟩⟩
  rintro ⟨hsurj, hinj⟩ x
  have hj0 : j2 x = 0 := hinj _ _ (by
    rw [OMA.x211b_zero hu2]
    exact (e3 _).mpr ⟨x, rfl⟩)
  obtain ⟨y, rfl⟩ := (e2 x).mp hj0
  obtain ⟨z, rfl⟩ := hsurj y
  exact (e1 _).mpr ⟨z, rfl⟩

theorem OMA.x211b_filt (G L : Nat → Type)
    [∀ r, AddCommGroup (G r)] [∀ r, AddCommGroup (L r)]
    (ι : ∀ r, L (r + 1) → G (r + 1)) (π : ∀ r, G (r + 1) → G r)
    (hF : IsMultiplicityFiltration G L ι π) (m : Nat)
    (hL : ∀ r : Nat, 1 ≤ r → r ≤ m → IsSubsingletonGroup (L r)) :
    ∀ r, r ≤ m → IsSubsingletonGroup (G r) := by
  obtain ⟨h0, hι, hπ, _, hex⟩ := hF
  intro r
  induction r with
  | zero => intro _; exact h0
  | succ n ih =>
    intro hn g
    have hg : π n g = 0 := ih (by omega) _
    obtain ⟨l, rfl⟩ := (hex n g).mp hg
    rw [hL (n + 1) (by omega) (by omega) l]
    exact OMA.x211b_zero (hι n)

theorem OMA.solution : type_of% @OMA.S_mo_110402.main := by
  intro H1Cred H1C Ext2 H2Cred H2C H0Fw k _ _ _ _ _ _ _ u1 δ1 j2 u2 pair hLES hP
  have p1 := OMA.x211b_part1 u1 δ1 j2 u2 hLES
  have p2 := OMA.x211b_pairing pair hP
  refine ⟨p1, ⟨p2, p2.symm.trans p1.1⟩, ?_⟩
  intro m G L _ _ ι π iso hm hF hiso
  have p3a : (∀ r : Nat, 1 ≤ r → r ≤ m - 1 → IsSubsingletonGroup (L r)) →
      IsSubsingletonGroup Ext2 := by
    intro hL
    have hG := OMA.x211b_filt G L ι π hF (m - 1) hL (m - 1) le_rfl
    apply p2.mpr
    intro y
    obtain ⟨g, rfl⟩ := hiso.2.2 y
    rw [hG g]
    exact OMA.x211b_zero hiso.1
  refine ⟨p3a, ?_, ?_⟩
  · rintro ⟨x, hx⟩ hE
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    obtain ⟨_, hι, _, hinj, _⟩ := hF
    have hx' : (x : L (n + 1)) ≠ 0 := hx
    have h1 : ι n x ≠ 0 := OMA.x211b_inj (hι n) (hinj n) x hx'
    have h2 : iso (ι n x) ≠ 0 := OMA.x211b_inj hiso.1 hiso.2.1 _ h1
    exact h2 (p2.mp hE _)
  · intro d e s he hs hL
    have key : ((d : Int) - 4) * (e : Int) < s → IsSubsingletonGroup Ext2 := by
      intro hlt
      apply p3a
      intro r hr _
      apply hL r hr
      have : (1 : Int) ≤ r := by exact_mod_cast hr
      nlinarith
    refine ⟨key, fun hd => key ?_, fun hd h1 => key ?_⟩
    · have : (d : Int) ≤ 3 := by exact_mod_cast hd
      have : (1 : Int) ≤ e := by exact_mod_cast he
      nlinarith
    · subst hd
      push_cast
      omega

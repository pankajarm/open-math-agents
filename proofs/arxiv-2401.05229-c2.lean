import OMAStatements.S_arxiv_2401_05229_c2
import Mathlib

namespace Dep
open OMA.S_arxiv_2401_05229_c2
open scoped commutatorElement

/-! ### a family of permutations of `ℤ × ℤ` -/

/-- `(t, s) ↦ (t + n, s + p t)` -/
def E (n : ℤ) (p : ℤ → ℤ) : Equiv.Perm (ℤ × ℤ) where
  toFun u := (u.1 + n, u.2 + p u.1)
  invFun u := (u.1 - n, u.2 - p (u.1 - n))
  left_inv u := by ext <;> simp
  right_inv u := by ext <;> simp

lemma E_mul (n m : ℤ) (p q : ℤ → ℤ) : E n p * E m q = E (n + m) (fun t => q t + p (t + m)) := by
  ext u <;> simp [E] <;> ring

lemma E_inv (n : ℤ) (p : ℤ → ℤ) : (E n p)⁻¹ = E (-n) (fun t => - p (t - n)) := by
  ext u <;> simp [E, Equiv.Perm.inv_def] <;> rfl

lemma E_one : E 0 0 = 1 := by
  ext u <;> simp [E]

/-- backward difference -/
def B : AddMonoid.End (ℤ → ℤ) where
  toFun p := fun t => p t - p (t - 1)
  map_zero' := by funext t; simp
  map_add' p q := by funext t; simp; ring

def Sh (n : ℤ) : AddMonoid.End (ℤ → ℤ) where
  toFun p := fun t => p (t + n)
  map_zero' := by funext t; simp
  map_add' p q := by funext t; simp

lemma B_Sh (n : ℤ) : Commute B (Sh n) := by
  ext p t
  change p (t + n) - p (t - 1 + n) = p (t + n) - p (t + n - 1)
  rw [show t - 1 + n = t + n - 1 by ring]

lemma pow_Sh (r : ℕ) (n : ℤ) (p : ℤ → ℤ) : (B ^ r) (fun t => p (t + n)) = fun t => (B ^ r) p (t + n) := by
  have h := ((B_Sh n).pow_left r).eq
  exact DFunLike.congr_fun h p

lemma const_of_B {p : ℤ → ℤ} (h : B p = 0) (t : ℤ) : p t = p 0 := by
  have h1 : ∀ t, p t = p (t - 1) := fun t => sub_eq_zero.1 (congrFun h t)
  induction t using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [h1, show (i : ℤ) + 1 - 1 = i by ring, ih]
  | pred i ih => rw [← h1, ih]

lemma drop {r : ℕ} {p : ℤ → ℤ} (h : (B ^ (r + 1)) p = 0) (m n : ℤ) :
    (B ^ r) (fun t => p (t + m) - p (t + n)) = 0 := by
  have h1 : B ((B ^ r) p) = 0 := by rw [pow_succ'] at h; exact h
  have h2 : (fun t => p (t + m) - p (t + n)) = (fun t => p (t + m)) - fun t => p (t + n) := rfl
  rw [h2, map_sub, pow_Sh, pow_Sh]
  funext t
  simp only [Pi.sub_apply, Pi.zero_apply]
  rw [const_of_B h1 (t + m), const_of_B h1 (t + n), sub_self]

/-- permutations `E n p` with `B^r p = 0`, and `n = 0` when `b` holds -/
def K (r : ℕ) (b : Prop) : Subgroup (Equiv.Perm (ℤ × ℤ)) where
  carrier := {g | ∃ n p, (b → n = 0) ∧ (B ^ r) p = 0 ∧ g = E n p}
  one_mem' := ⟨0, 0, fun _ => rfl, map_zero _, E_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨n, p, hn, hp, rfl⟩ ⟨m, q, hm, hq, rfl⟩
    refine ⟨n + m, _, fun hb => by rw [hn hb, hm hb]; rfl, ?_, E_mul _ _ _ _⟩
    have : (fun t => q t + p (t + m)) = q + fun t => p (t + m) := rfl
    rw [this, map_add, hq, pow_Sh, hp]; rfl
  inv_mem' := by
    rintro _ ⟨n, p, hn, hp, rfl⟩
    refine ⟨-n, _, fun hb => by rw [hn hb]; rfl, ?_, E_inv _ _⟩
    have : (fun t => - p (t - n)) = - fun t => p (t + -n) := rfl
    rw [this, map_neg, pow_Sh, hp]; rfl

lemma E_comm (n m : ℤ) (p q : ℤ → ℤ) : ⁅E n p, E m q⁆ =
    E 0 (fun t => (p (t + (-n)) - p (t + (-n - m))) - (q (t + (-m)) - q (t + (-m - n)))) := by
  rw [commutatorElement_def, E_inv, E_inv, E_mul, E_mul, E_mul]
  have e : n + m + -n + -m = 0 := by ring
  rw [e]
  congr 1
  funext t
  rw [show t + -m - n = t + (-m - n) by ring, show t + -m + -n = t + (-m - n) by ring,
    show t + (-m - n) + m = t + -n by ring, show t - m = t + -m by ring, show t + (-n - m) = t + (-m - n) by ring]
  ring

lemma K_comm0 (r : ℕ) (b : Prop) : ⁅K (r + 1) b, K (r + 1) False⁆ ≤ K r True := by
  rw [Subgroup.commutator_le]
  rintro _ ⟨n, p, hn, hp, rfl⟩ _ ⟨m, q, hm, hq, rfl⟩
  refine ⟨0, _, fun _ => rfl, ?_, E_comm _ _ _ _⟩
  have : ∀ a b : ℤ → ℤ, (fun t => a t - b t) = a - b := fun _ _ => rfl
  rw [this (fun t => p (t + (-n)) - p (t + (-n - m))) (fun t => q (t + (-m)) - q (t + (-m - n))), map_sub,
    drop hp, drop hq, sub_zero]

lemma K_comm (r s : ℕ) : ⁅K (r + 1) True, K s False⁆ ≤ K r True := by
  rw [Subgroup.commutator_le]
  rintro _ ⟨n, p, hn, hp, rfl⟩ _ ⟨m, q, hm, hq, rfl⟩
  obtain rfl := hn trivial
  refine ⟨0, _, fun _ => rfl, ?_, E_comm _ _ _ _⟩
  have : (fun t => (p (t + (-0)) - p (t + (-0 - m))) - (q (t + (-m)) - q (t + (-m - 0)))) =
      fun t => p (t + (-0)) - p (t + (-0 - m)) := by
    funext t; rw [sub_zero (-m), sub_self, sub_zero]
  rw [this, drop hp]

/-- the polynomials `binom (t + r) r` -/
def pol (r : ℕ) : ℤ → ℤ := fun t => Ring.choose (t + r) r

lemma pol_diff (r : ℕ) (t : ℤ) : pol (r + 1) t - pol (r + 1) (t - 1) = pol r t := by
  unfold pol
  have h := Ring.choose_succ_succ (t + (r : ℤ)) r
  rw [show t + ((r + 1 : ℕ) : ℤ) = t + (r : ℤ) + 1 by push_cast; ring, h,
    show t - 1 + ((r + 1 : ℕ) : ℤ) = t + (r : ℤ) by push_cast; ring]
  ring

lemma pol_zero : pol 0 = fun _ => 1 := by funext t; simp [pol]

lemma pol_kill (r : ℕ) : (B ^ (r + 1)) (pol r) = 0 := by
  induction r with
  | zero => rw [pol_zero]; funext t; change (1 : ℤ) - 1 = 0; norm_num
  | succ r ih =>
    rw [pow_succ]
    change (B ^ (r + 1)) (B (pol (r + 1))) = 0
    have : B (pol (r + 1)) = pol r := funext fun t => pol_diff r t
    rw [this, ih]

/-! ### the free group -/

/-- representation used for depth `r + 1` -/
def rep (r : ℕ) : F2 →* Equiv.Perm (ℤ × ℤ) := FreeGroup.lift ![E 1 0, E 0 (pol r)]

lemma rep_x (r : ℕ) : rep r x = E 1 0 := by simp [rep, x]
lemma rep_y (r : ℕ) : rep r y = E 0 (pol r) := by simp [rep, y]

lemma rep_mem (r : ℕ) (g : F2) : rep r g ∈ K (r + 1) False := by
  have h : (⊤ : Subgroup F2) ≤ (K (r + 1) False).comap (rep r) := by
    rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    change rep r (FreeGroup.of i) ∈ K (r + 1) False
    fin_cases i
    · exact ⟨1, 0, fun h => h.elim, map_zero _, rep_x r⟩
    · exact ⟨0, pol r, fun h => h.elim, pol_kill r, rep_y r⟩
  exact h (Subgroup.mem_top g)

lemma rep_L (r : ℕ) : ∀ j, j ≤ r → L F2 (j + 1) ≤ (K (r - j) True).comap (rep r) := by
  intro j
  induction j with
  | zero =>
    intro _
    change ⁅(⊤ : Subgroup F2), ⊤⁆ ≤ _
    rw [Subgroup.commutator_le]
    intro g _ h _
    rw [Subgroup.mem_comap, map_commutatorElement]
    exact K_comm0 r False (Subgroup.commutator_mem_commutator (rep_mem r g) (rep_mem r h))
  | succ j ih =>
    intro hj
    change ⁅L F2 (j + 1), ⊤⁆ ≤ _
    rw [Subgroup.commutator_le]
    intro g hg h _
    rw [Subgroup.mem_comap, map_commutatorElement]
    have h1 := ih (by omega) hg
    rw [show r - j = (r - (j + 1)) + 1 by omega] at h1
    exact K_comm _ _ (Subgroup.commutator_mem_commutator h1 (rep_mem r h))

lemma rep_kill (r : ℕ) {g : F2} (hg : g ∈ L F2 (r + 1)) : rep r g = 1 := by
  have h := rep_L r r le_rfl hg
  rw [Nat.sub_self] at h
  obtain ⟨n, p, hn, hp, h⟩ := h
  have hp' : p = 0 := hp
  rw [h, hn trivial, hp', E_one]

/-- iterated commutators -/
def c : ℕ → F2
  | 0 => ⁅y, x⁆
  | n + 1 => ⁅c n, x⁆

lemma c_mem (n : ℕ) : c n ∈ L F2 (n + 1) := by
  induction n with
  | zero => exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  | succ n ih => exact Subgroup.commutator_mem_commutator ih (Subgroup.mem_top _)

lemma step (r : ℕ) : ⁅E 0 (pol (r + 1)), E 1 0⁆ = E 0 (pol r) := by
  rw [E_comm]
  congr 1
  funext t
  simp only [Pi.zero_apply, sub_zero, neg_zero, add_zero, zero_sub]
  exact pol_diff r t

lemma rep_c (r n : ℕ) : rep (r + n + 1) (c n) = E 0 (pol r) := by
  have h : ∀ n r R, r + n + 1 = R → rep R (c n) = E 0 (pol r) := by
    intro n
    induction n with
    | zero =>
      rintro r R rfl
      change rep _ ⁅y, x⁆ = _
      rw [map_commutatorElement, rep_x, rep_y, step]
    | succ n ih =>
      rintro r R hR
      change rep _ ⁅c n, x⁆ = _
      rw [map_commutatorElement, rep_x, ih (r + 1) R (by omega), step]
  exact h n r _ rfl

lemma E_pow (n a : ℤ) (m : ℤ) : (E n fun _ => a) ^ m = E (m * n) fun _ => m * a := by
  induction m using Int.induction_on with
  | zero => simp only [zpow_zero, zero_mul]; exact E_one.symm
  | succ i ih => rw [zpow_add_one, ih, E_mul]; congr 1 <;> [ring; (funext t; ring)]
  | pred i ih => rw [zpow_sub_one, ih, E_inv, E_mul]; congr 1 <;> [ring; (funext t; ring)]

lemma E_eq_one {n : ℤ} {p : ℤ → ℤ} (h : E n p = 1) : n = 0 ∧ p 0 = 0 := by
  have h1 := congrArg (fun g : Equiv.Perm (ℤ × ℤ) => g (0, 0)) h
  simpa [E] using h1

/-- the depth of an element fixed by `M` that has infinite order modulo the next term -/
lemma depth_eq {π : Type} [Group π] (M : Subgroup (MulAut π)) (γ : π) (r : ℕ)
    (hfix : ∀ φ ∈ M, φ γ = γ) (hmem : γ ∈ L π r) (hinf : ∀ m : ℤ, γ ^ m ∈ L π (r + 1) → m = 0) :
    depth M γ = r + 1 := by
  have hset : {g | ∃ φ ∈ M, g = φ γ} = {γ} := by
    ext g
    constructor
    · rintro ⟨φ, hφ, rfl⟩; exact hfix φ hφ
    · rintro rfl; exact ⟨1, M.one_mem, rfl⟩
  have hnorm : ∀ j, (L π j).Normal := by
    intro j
    induction j with
    | zero => exact Subgroup.normal_top
    | succ j ih => exact Subgroup.commutator_normal _ _
  have hanti : Antitone (L π) := antitone_nat_of_succ_le fun j => by
    have := hnorm j
    exact Subgroup.commutator_le_left _ _
  let O := orbitSubgroup M γ
  have hO : O = Subgroup.normalClosure {γ} := by simp only [O, orbitSubgroup, hset]
  have hOn : O.Normal := by rw [hO]; infer_instance
  have hγO : γ ∈ O := by rw [hO]; exact Subgroup.subset_normalClosure rfl
  have hOL : O ≤ L π r := by
    have := hnorm r
    rw [hO]; exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 hmem)
  have hCL : ⁅O, (⊤ : Subgroup π)⁆ ≤ L π (r + 1) := Subgroup.commutator_mono hOL le_rfl
  have hCO : ⁅O, (⊤ : Subgroup π)⁆ ≤ O := Subgroup.commutator_le_left _ _
  have hCn : (⁅O, (⊤ : Subgroup π)⁆).Normal := Subgroup.commutator_normal _ _
  have hzO : Subgroup.zpowers γ ⊔ ⁅O, (⊤ : Subgroup π)⁆ ≤ O :=
    sup_le ((Subgroup.zpowers_le).2 hγO) hCO
  have hHn : (Subgroup.zpowers γ ⊔ ⁅O, (⊤ : Subgroup π)⁆).Normal := by
    constructor
    intro g hg h
    have h1 : ⁅h, g⁆ ∈ ⁅O, (⊤ : Subgroup π)⁆ := by
      rw [Subgroup.commutator_comm]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (hzO hg)
    have h2 : h * g * h⁻¹ = ⁅h, g⁆ * g := by rw [commutatorElement_def]; group
    rw [h2]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right h1) hg
  have hOle : O ≤ Subgroup.zpowers γ ⊔ ⁅O, (⊤ : Subgroup π)⁆ := by
    conv_lhs => rw [hO]
    exact Subgroup.normalClosure_le_normal
      (Set.singleton_subset_iff.2 (Subgroup.mem_sup_left (Subgroup.mem_zpowers γ)))
  apply le_antisymm
  · refine Nat.sInf_le ⟨by omega, ?_⟩
    rintro g ⟨hgO, hgL⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hOle hgO)
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
    have h1 : γ ^ m ∈ L π (r + 1) := by
      have := Subgroup.mul_mem _ hgL (Subgroup.inv_mem _ (hCL hb))
      simpa using this
    rw [hinf m h1, zpow_zero, one_mul]
    exact hb
  · refine le_csInf ⟨r + 1, by omega, ?_⟩ ?_
    · rintro g ⟨hgO, hgL⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hOle hgO)
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
      have h1 : γ ^ m ∈ L π (r + 1) := by
        have := Subgroup.mul_mem _ hgL (Subgroup.inv_mem _ (hCL hb))
        simpa using this
      rw [hinf m h1, zpow_zero, one_mul]
      exact hb
    · rintro j ⟨hj, hle⟩
      by_contra hlt
      have h1 : γ ∈ L π j := hanti (by omega : j ≤ r) hmem
      have h2 := hCL (hle ⟨hγO, h1⟩)
      have := hinf 1 (by rwa [zpow_one])
      omega

/-- `x ↦ x`, `y ↦ y x` -/
def T : MulAut F2 :=
  MonoidHom.toMulEquiv (FreeGroup.lift ![x, y * x]) (FreeGroup.lift ![x, y * x⁻¹])
    (by ext i; fin_cases i <;> simp [x, y]) (by ext i; fin_cases i <;> simp [x, y])

lemma T_x : T x = x := by
  change FreeGroup.lift ![x, y * x] (FreeGroup.of 0) = x
  simp

lemma T_y : T y = y * x := by
  change FreeGroup.lift ![x, y * x] (FreeGroup.of 1) = y * x
  simp

lemma T_pow (n : ℕ) : (T ^ n) y = y * x ^ n := by
  have hx : ∀ n : ℕ, (T ^ n) x = x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, MulAut.mul_apply, T_x, ih]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, MulAut.mul_apply, T_y, map_mul, ih, hx, mul_assoc, pow_succ]

lemma T_c (n : ℕ) : T (c n) = c n := by
  induction n with
  | zero =>
    change T ⁅y, x⁆ = ⁅y, x⁆
    rw [map_commutatorElement, T_x, T_y, commutatorElement_def, commutatorElement_def]
    group
  | succ n ih =>
    change T ⁅c n, x⁆ = ⁅c n, x⁆
    rw [map_commutatorElement, T_x, ih]

lemma x_pow {m : ℤ} (h : rep 0 (x ^ m) = 1) : m = 0 := by
  rw [map_zpow, rep_x] at h
  have h2 : E 1 0 = E 1 fun _ => 0 := rfl
  rw [h2, E_pow] at h
  simpa using (E_eq_one h).1

lemma fixed_all {γ : F2} (h : T γ = γ) : ∀ φ ∈ Subgroup.zpowers T, φ γ = γ := by
  intro φ hφ
  have h1 : Subgroup.zpowers T ≤ MulAction.stabilizer (MulAut F2) γ := by
    rw [Subgroup.zpowers_le]; exact h
  exact h1 hφ

end Dep

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_05229_c2.main := by
  refine ⟨?_, Dep.T, Dep.T_x, Dep.T_y, ?_, ?_⟩
  · intro π _ M γ h
    have h2 : (2 : ℕ) ∈ {j : ℕ | 1 ≤ j ∧ OMA.S_arxiv_2401_05229_c2.orbitSubgroup M γ ⊓
        OMA.S_arxiv_2401_05229_c2.L π j ≤ ⁅OMA.S_arxiv_2401_05229_c2.orbitSubgroup M γ, ⊤⁆} :=
      ⟨by norm_num, inf_le_right.trans (Subgroup.commutator_mono h le_rfl)⟩
    exact ⟨(Nat.sInf_mem ⟨2, h2⟩).1, Nat.sInf_le h2⟩
  · intro n hn h
    have h1 := Dep.T_pow n
    rw [h] at h1
    have h2 : OMA.S_arxiv_2401_05229_c2.x ^ n = 1 := by simpa using h1.symm
    have h3 := Dep.x_pow (m := n) (by rw [zpow_natCast, h2, map_one])
    omega
  · intro k hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
    cases r with
    | zero =>
      refine ⟨_, Dep.T_x, Dep.depth_eq _ _ 0 (Dep.fixed_all Dep.T_x) (Subgroup.mem_top _) ?_⟩
      intro m hm
      exact Dep.x_pow (Dep.rep_kill 0 hm)
    | succ n =>
      refine ⟨Dep.c n, Dep.T_c n, Dep.depth_eq _ _ (n + 1) (Dep.fixed_all (Dep.T_c n)) (Dep.c_mem n) ?_⟩
      intro m hm
      have h1 := Dep.rep_kill (n + 1) hm
      have h2 := Dep.rep_c 0 n
      rw [show 0 + n + 1 = n + 1 by omega] at h2
      rw [map_zpow, h2, Dep.pol_zero, Dep.E_pow] at h1
      simpa using (Dep.E_eq_one h1).2

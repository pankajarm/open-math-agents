import OMAStatements.S_mo_288209

open OMA.S_mo_288209

namespace OMA.P_mo_288209

/-! ### Cantor pairing properties -/

lemma unpairAux_spec : ∀ (s r : Nat),
    let p := unpairAux s r
    pair p.1 p.2 = s * (s + 1) / 2 + r := by
  intro s r
  induction r using Nat.strongRecOn generalizing s with
  | ind r ih =>
    unfold unpairAux
    by_cases h : r ≤ s
    · rw [if_pos h]
      dsimp only [pair]
      have hsum : s - r + r = s := Nat.sub_add_cancel h
      rw [hsum]
    · rw [if_neg h]
      have hlt : r - (s + 1) < r := by omega
      have hrec := ih (r - (s + 1)) hlt (s + 1)
      dsimp only at hrec ⊢
      rw [hrec]
      have htri : (s + 1) * (s + 1 + 1) / 2 = s * (s + 1) / 2 + (s + 1) := by
        have heven : (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) := by
          rw [Nat.mul_add, Nat.mul_comm (s + 1) s, Nat.mul_comm (s + 1) 2]
        have h2 : (s * (s + 1) + 2 * (s + 1)) / 2 = s * (s + 1) / 2 + (s + 1) := by
          rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
        simpa [heven] using h2
      omega

lemma pair_unpair (z : Nat) : pair (unpair1 z) (unpair2 z) = z := by
  unfold unpair1 unpair2
  have h := unpairAux_spec 0 z
  simpa using h

lemma unpair_pair_aux : ∀ (d s a b : Nat), s + d = a + b →
    unpairAux s ((a + b) * (a + b + 1) / 2 + b - s * (s + 1) / 2) = (a, b) := by
  intro d
  induction d with
  | zero =>
    intro s a b h
    have hs : s = a + b := by omega
    subst hs
    unfold unpairAux
    have hsub : (a + b) * (a + b + 1) / 2 + b - (a + b) * (a + b + 1) / 2 = b := by omega
    rw [hsub, if_pos (by omega)]
    exact Prod.ext (by omega) rfl
  | succ d ih =>
    intro s a b h
    have htri : (s + 1) * (s + 1 + 1) / 2 = s * (s + 1) / 2 + (s + 1) := by
      have heven : (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) := by
        rw [Nat.mul_add, Nat.mul_comm (s + 1) s, Nat.mul_comm (s + 1) 2]
      have h2 : (s * (s + 1) + 2 * (s + 1)) / 2 = s * (s + 1) / 2 + (s + 1) := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      simpa [heven] using h2
    have hmono : (s + 1) * (s + 1 + 1) / 2 ≤ (a + b) * (a + b + 1) / 2 := by
      have hle : s + 1 ≤ a + b := by omega
      exact Nat.div_le_div_right (Nat.mul_le_mul hle (by omega))
    unfold unpairAux
    have hgt : ¬ ((a + b) * (a + b + 1) / 2 + b - s * (s + 1) / 2 ≤ s) := by omega
    rw [if_neg hgt]
    have hsub : (a + b) * (a + b + 1) / 2 + b - s * (s + 1) / 2 - (s + 1) =
        (a + b) * (a + b + 1) / 2 + b - (s + 1) * (s + 1 + 1) / 2 := by omega
    rw [hsub]
    exact ih (s + 1) a b (by omega)

lemma unpair1_pair (a b : Nat) : unpair1 (pair a b) = a := by
  unfold unpair1 pair
  have h := unpair_pair_aux (a + b) 0 a b (by omega)
  simp only [Nat.zero_mul, Nat.zero_div, Nat.sub_zero] at h
  exact congrArg Prod.fst h

lemma unpair2_pair (a b : Nat) : unpair2 (pair a b) = b := by
  unfold unpair2 pair
  have h := unpair_pair_aux (a + b) 0 a b (by omega)
  simp only [Nat.zero_mul, Nat.zero_div, Nat.sub_zero] at h
  exact congrArg Prod.snd h

lemma pair_injective {a₁ b₁ a₂ b₂ : Nat} (h : pair a₁ b₁ = pair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨by rw [← unpair1_pair a₁ b₁, h, unpair1_pair],
   by rw [← unpair2_pair a₁ b₁, h, unpair2_pair]⟩

lemma le_pair_left (a b : Nat) : a ≤ pair a b := by
  unfold pair
  have : 2 * a ≤ (a + b) * (a + b + 1) := by
    cases h : a + b with
    | zero => omega
    | succ k =>
      have h1 : 2 * a ≤ 2 * (k + 1) := by omega
      have h2 : 2 * (k + 1) ≤ (k + 1) * (k + 2) := by
        have h' : 2 * (k + 1) ≤ (k + 2) * (k + 1) := Nat.mul_le_mul_right (k + 1) (by omega)
        rwa [Nat.mul_comm (k + 2) (k + 1)] at h'
      exact Nat.le_trans h1 h2
  omega

lemma le_pair_right (a b : Nat) : b ≤ pair a b := by
  unfold pair; omega

/-! ### Core properties of `OracleExpr` and `EvalUse` -/

lemma evalUse_det {e : OracleExpr} {X : Nat → Nat} {x v₁ v₂ u₁ u₂ : Nat}
    (h1 : EvalUse e X x v₁ u₁) (h2 : EvalUse e X x v₂ u₂) : v₁ = v₂ := by
  induction h1 generalizing v₂ u₂ with
  | zero => cases h2; rfl
  | succ => cases h2; rfl
  | id => cases h2; rfl
  | fst => cases h2; rfl
  | snd => cases h2; rfl
  | pair _ _ ih1 ih2 =>
    cases h2 with
    | pair h2a h2b => rw [ih1 h2a, ih2 h2b]
  | comp _ _ ih2 ih1 =>
    cases h2 with
    | comp h2a h2b =>
      have hv := ih2 h2a
      subst hv
      exact ih1 h2b
  | prec_zero hz _ ih =>
    cases h2 with
    | prec_zero _ h2' => exact ih h2'
    | prec_succ hs _ _ => omega
  | prec_succ hs _ _ ih1 ih2 =>
    cases h2 with
    | prec_zero hz _ => omega
    | prec_succ hs' h2a h2b =>
      have hk : _ = _ := Nat.succ.inj (hs.symm.trans hs')
      subst hk
      have hr := ih1 h2a
      subst hr
      exact ih2 h2b
  | @mu e X x v u0 u r u' hlt _ h0 _ ih_lt ih0 =>
    cases h2 with
    | mu hlt2 _ h02 _ =>
      by_cases hlt12 : v < v₂
      · have hcontra := ih0 (hlt2 v hlt12)
        omega
      · by_cases hlt21 : v₂ < v
        · have hcontra := ih_lt v₂ hlt21 h02
          omega
        · omega
  | oracle => cases h2; rfl

lemma evalUse_agree {e : OracleExpr} {X X' : Nat → Nat} {x v u : Nat}
    (h : EvalUse e X x v u) (hagree : ∀ k, k < u → X k = X' k) :
    EvalUse e X' x v u := by
  induction h with
  | zero => exact EvalUse.zero
  | succ => exact EvalUse.succ
  | id => exact EvalUse.id
  | fst => exact EvalUse.fst
  | snd => exact EvalUse.snd
  | pair _ _ ih1 ih2 =>
    exact EvalUse.pair (ih1 fun k hk => hagree k (Nat.lt_of_lt_of_le hk (Nat.le_max_left _ _)))
                       (ih2 fun k hk => hagree k (Nat.lt_of_lt_of_le hk (Nat.le_max_right _ _)))
  | comp _ _ ih2 ih1 =>
    exact EvalUse.comp (ih2 fun k hk => hagree k (Nat.lt_of_lt_of_le hk (Nat.le_max_right _ _)))
                       (ih1 fun k hk => hagree k (Nat.lt_of_lt_of_le hk (Nat.le_max_left _ _)))
  | prec_zero hz _ ih => exact EvalUse.prec_zero hz (ih hagree)
  | prec_succ hs _ _ ih1 ih2 =>
    exact EvalUse.prec_succ hs
      (ih1 fun k hk => hagree k (Nat.lt_of_lt_of_le hk (Nat.le_max_left _ _)))
      (ih2 fun k hk => hagree k (Nat.lt_of_lt_of_le hk (Nat.le_max_right _ _)))
  | mu _ hule _ hu0 ih_lt ih0 =>
    exact EvalUse.mu
      (fun k hk => ih_lt k hk (fun j hj => hagree j (Nat.lt_of_lt_of_le hj (hule k hk))))
      hule
      (ih0 fun j hj => hagree j (Nat.lt_of_lt_of_le hj hu0))
      hu0
  | @oracle X x =>
    have hx : X x = X' x := hagree x (Nat.lt_succ_self x)
    rw [hx]
    exact EvalUse.oracle

/-- Constant `OracleExpr` outputting `c`. -/
def constExpr : Nat → OracleExpr
  | 0 => OracleExpr.zero
  | c + 1 => OracleExpr.comp OracleExpr.succ (constExpr c)

lemma evalUse_constExpr (c : Nat) (X : Nat → Nat) (x : Nat) :
    EvalUse (constExpr c) X x c 0 := by
  induction c with
  | zero => exact EvalUse.zero
  | succ c ih =>
    have := EvalUse.comp ih EvalUse.succ
    simpa [constExpr] using this

/-- Substitute `e_sub` for every `OracleExpr.oracle` node in `e`. -/
def substOracle (e_sub : OracleExpr) : OracleExpr → OracleExpr
  | OracleExpr.zero => OracleExpr.zero
  | OracleExpr.succ => OracleExpr.succ
  | OracleExpr.id => OracleExpr.id
  | OracleExpr.fst => OracleExpr.fst
  | OracleExpr.snd => OracleExpr.snd
  | OracleExpr.pair e1 e2 => OracleExpr.pair (substOracle e_sub e1) (substOracle e_sub e2)
  | OracleExpr.comp e1 e2 => OracleExpr.comp (substOracle e_sub e1) (substOracle e_sub e2)
  | OracleExpr.prec e1 e2 => OracleExpr.prec (substOracle e_sub e1) (substOracle e_sub e2)
  | OracleExpr.mu e1 => OracleExpr.mu (substOracle e_sub e1)
  | OracleExpr.oracle => e_sub

lemma evalUse_substOracle {e e_sub : OracleExpr} {X Y : Nat → Nat} {x v u : Nat}
    (hsub : Computes e_sub X Y) (h : EvalUse e Y x v u) :
    ∃ u' : Nat, EvalUse (substOracle e_sub e) X x v u' := by
  induction h with
  | zero => exact ⟨0, EvalUse.zero⟩
  | succ => exact ⟨0, EvalUse.succ⟩
  | id => exact ⟨0, EvalUse.id⟩
  | fst => exact ⟨0, EvalUse.fst⟩
  | snd => exact ⟨0, EvalUse.snd⟩
  | pair _ _ ih1 ih2 =>
    rcases ih1 hsub with ⟨u1, h1⟩; rcases ih2 hsub with ⟨u2, h2⟩
    exact ⟨max u1 u2, EvalUse.pair h1 h2⟩
  | comp _ _ ih2 ih1 =>
    rcases ih2 hsub with ⟨u2, h2⟩; rcases ih1 hsub with ⟨u1, h1⟩
    exact ⟨max u1 u2, EvalUse.comp h2 h1⟩
  | prec_zero hz _ ih =>
    rcases ih hsub with ⟨u1, h1⟩
    exact ⟨u1, EvalUse.prec_zero hz h1⟩
  | prec_succ hs _ _ ih1 ih2 =>
    rcases ih1 hsub with ⟨u1, h1⟩; rcases ih2 hsub with ⟨u2, h2⟩
    exact ⟨max u1 u2, EvalUse.prec_succ hs h1 h2⟩
  | @mu e Y x v u0 u r u' hlt _ _ _ ih_lt ih0 =>
    rcases ih0 hsub with ⟨u0', h0'⟩
    have hfin : ∀ m : Nat, m ≤ v →
        ∃ (um : Nat) (um' : Nat → Nat),
          (∀ k, k < m → EvalUse (substOracle e_sub e) X (pair x k) (r k + 1) (um' k)) ∧
          (∀ k, k < m → um' k ≤ um) := by
      intro m
      induction m with
      | zero => intro _; exact ⟨0, fun _ => 0, fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
      | succ m ihm =>
        intro hm
        rcases ihm (by omega) with ⟨um, um', h1, h2⟩
        rcases ih_lt m (by omega) hsub with ⟨u_m, hu_m⟩
        refine ⟨max um u_m, fun k => if k = m then u_m else um' k, ?_, ?_⟩
        · intro k hk
          by_cases hkm : k = m
          · subst hkm; simpa using hu_m
          · simp only [hkm, ↓reduceIte]; exact h1 k (by omega)
        · intro k hk
          by_cases hkm : k = m
          · subst hkm; simp [Nat.le_max_right]
          · simp only [hkm, ↓reduceIte]; exact Nat.le_trans (h2 k (by omega)) (Nat.le_max_left _ _)
    rcases hfin v (Nat.le_refl v) with ⟨uv, uv', h1, h2⟩
    exact ⟨max uv u0', EvalUse.mu h1 (fun k hk => Nat.le_trans (h2 k hk) (Nat.le_max_left _ _))
      h0' (Nat.le_max_right _ _)⟩
  | @oracle _ x => exact hsub x

lemma computes_trans {e1 e2 : OracleExpr} {X Y Z : Nat → Nat}
    (h1 : Computes e1 Y Z) (h2 : Computes e2 X Y) :
    Computes (substOracle e2 e1) X Z := fun n => by
  rcases h1 n with ⟨u, hu⟩
  exact evalUse_substOracle h2 hu

/-! ### Part 1: Preorder properties and implication chain -/

theorem part1_med_refl (A : CountableStruct) : MedvedevStruct A A :=
  ⟨OracleExpr.oracle, fun X hX => ⟨X, hX, fun n => ⟨n + 1, EvalUse.oracle⟩⟩⟩

theorem part1_med_trans (A B C : CountableStruct)
    (hAB : MedvedevStruct A B) (hBC : MedvedevStruct B C) : MedvedevStruct A C := by
  rcases hAB with ⟨e1, he1⟩
  rcases hBC with ⟨e2, he2⟩
  refine ⟨substOracle e2 e1, fun X hX => ?_⟩
  rcases he2 X hX with ⟨Y, hY, hcomp2⟩
  rcases he1 Y hY with ⟨Z, hZ, hcomp1⟩
  exact ⟨Z, hZ, computes_trans hcomp1 hcomp2⟩

theorem part1_much_refl (A : CountableStruct) : MuchnikStruct A A :=
  fun X hX => ⟨OracleExpr.oracle, X, hX, fun n => ⟨n + 1, EvalUse.oracle⟩⟩

theorem part1_much_trans (A B C : CountableStruct)
    (hAB : MuchnikStruct A B) (hBC : MuchnikStruct B C) : MuchnikStruct A C := by
  intro X hX
  rcases hBC X hX with ⟨e2, Y, hY, hcomp2⟩
  rcases hAB Y hY with ⟨e1, Z, hZ, hcomp1⟩
  exact ⟨substOracle e2 e1, Z, hZ, computes_trans hcomp1 hcomp2⟩

theorem part1_med_imp_mod (A B : CountableStruct) (h : MedvedevStruct A B) :
    MedModParams A B := by
  rcases h with ⟨e, he⟩
  refine ⟨0, Fin.elim0, OracleExpr.comp e OracleExpr.snd, fun X f hf => ?_⟩
  rcases he X ⟨f, hf⟩ with ⟨Y, hY, hcomp⟩
  refine ⟨Y, hY, fun n => ?_⟩
  rcases hcomp n with ⟨u, hu⟩
  refine ⟨max u 0, EvalUse.comp ?_ hu⟩
  have := EvalUse.snd (X := X) (x := pair (encodeTuple (fun i : Fin 0 => f.toFun (Fin.elim0 i))) n)
  rwa [unpair2_pair] at this

theorem part1_mod_imp_much (A B : CountableStruct) (h : MedModParams A B) :
    MuchnikStruct A B := by
  rcases h with ⟨k, b, e, he⟩
  intro X ⟨f, hf⟩
  rcases he X f hf with ⟨Y, hY, hcomp⟩
  let p := encodeTuple (fun i => f.toFun (b i))
  refine ⟨OracleExpr.comp e (OracleExpr.pair (constExpr p) OracleExpr.id), Y, hY, fun n => ?_⟩
  rcases hcomp n with ⟨u, hu⟩
  exact ⟨max u (max 0 0), EvalUse.comp (EvalUse.pair (evalUse_constExpr p X n) EvalUse.id) hu⟩

/-! ### Part 2: Computable-copy collapse -/

theorem part2_comp_collapse (A B : CountableStruct)
    (hA : ∃ X, Copies A X ∧ IsComputable X) : MedvedevStruct A B := by
  rcases hA with ⟨X0, hX0, ⟨e, he⟩⟩
  refine ⟨substOracle OracleExpr.zero e, fun X _ => ⟨X0, hX0, ?_⟩⟩
  exact computes_trans he (fun _ => ⟨0, EvalUse.zero⟩)

/-! ### Part 3: Encoding `OracleExpr` and non-computable binary set -/

def encodeExpr : OracleExpr → Nat
  | OracleExpr.zero => pair 0 0
  | OracleExpr.succ => pair 1 0
  | OracleExpr.id => pair 2 0
  | OracleExpr.fst => pair 3 0
  | OracleExpr.snd => pair 4 0
  | OracleExpr.pair e1 e2 => pair 5 (pair (encodeExpr e1) (encodeExpr e2))
  | OracleExpr.comp e1 e2 => pair 6 (pair (encodeExpr e1) (encodeExpr e2))
  | OracleExpr.prec e1 e2 => pair 7 (pair (encodeExpr e1) (encodeExpr e2))
  | OracleExpr.mu e1 => pair 8 (encodeExpr e1)
  | OracleExpr.oracle => pair 9 0

lemma encodeExpr_injective : Function.Injective encodeExpr := by
  intro e1 e2 h
  induction e1 generalizing e2 with
  | zero => cases e2 with | zero => rfl | _ => simp [encodeExpr] at h; have := (pair_injective h).1; omega
  | succ => cases e2 with | succ => rfl | _ => simp [encodeExpr] at h; have := (pair_injective h).1; omega
  | id => cases e2 with | id => rfl | _ => simp [encodeExpr] at h; have := (pair_injective h).1; omega
  | fst => cases e2 with | fst => rfl | _ => simp [encodeExpr] at h; have := (pair_injective h).1; omega
  | snd => cases e2 with | snd => rfl | _ => simp [encodeExpr] at h; have := (pair_injective h).1; omega
  | pair a1 b1 iha ihb =>
    cases e2 with
    | pair a2 b2 =>
      have h2 := (pair_injective h).2
      have hab := pair_injective h2
      rw [iha hab.1, ihb hab.2]
    | _ => simp [encodeExpr] at h; have := (pair_injective h).1; omega
  | comp a1 b1 iha ihb =>
    cases e2 with
    | comp a2 b2 =>
      have h2 := (pair_injective h).2
      have hab := pair_injective h2
      rw [iha hab.1, ihb hab.2]
    | _ => simp [encodeExpr] at h; have := (pair_injective h).1; omega
  | prec a1 b1 iha ihb =>
    cases e2 with
    | prec a2 b2 =>
      have h2 := (pair_injective h).2
      have hab := pair_injective h2
      rw [iha hab.1, ihb hab.2]
    | _ => simp [encodeExpr] at h; have := (pair_injective h).1; omega
  | mu a1 iha =>
    cases e2 with
    | mu a2 => rw [iha (pair_injective h).2]
    | _ => simp [encodeExpr] at h; have := (pair_injective h).1; omega
  | oracle =>
    cases e2 with
    | oracle => rfl
    | _ => simp [encodeExpr] at h; have := (pair_injective h).1; omega

noncomputable def decodeExpr (n : Nat) : OracleExpr :=
  @dite _ (∃ e : OracleExpr, encodeExpr e = n) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => OracleExpr.zero)

lemma decodeExpr_encode (e : OracleExpr) : decodeExpr (encodeExpr e) = e := by
  unfold decodeExpr
  have hex : ∃ e' : OracleExpr, encodeExpr e' = encodeExpr e := ⟨e, rfl⟩
  rw [dif_pos hex]
  exact encodeExpr_injective (Classical.choose_spec hex)

theorem part3_noncomputable :
    ∃ S : Nat → Bool, ¬ IsComputable (fun n => if S n then 1 else 0) := by
  classical
  let S : Nat → Bool := fun n => decide (∃ u : Nat, EvalUse (decodeExpr n) (fun _ => 0) n 0 u)
  refine ⟨S, ?_⟩
  rintro ⟨e, he⟩
  let n := encodeExpr e
  rcases he n with ⟨u, hu⟩
  by_cases hS : S n = true
  · dsimp only at hu
    simp only [hS, ↓reduceIte] at hu
    have hex : ∃ u' : Nat, EvalUse (decodeExpr n) (fun _ => 0) n 0 u' := by
      simpa [S] using hS
    rcases hex with ⟨u', hu'⟩
    rw [decodeExpr_encode] at hu'
    have := evalUse_det hu hu'
    omega
  · have hSf : S n = false := by cases h : S n <;> simp_all
    dsimp only at hu
    simp only [hSf, Bool.false_eq_true, ↓reduceIte] at hu
    have hnot : ¬ ∃ u' : Nat, EvalUse (decodeExpr n) (fun _ => 0) n 0 u' := by
      simpa [S] using hSf
    exact hnot ⟨u, by rwa [decodeExpr_encode]⟩

/-! ### Parts 4 & 5: Strict separation of Medvedev vs. Medvedev-mod-parameters & Muchnik -/

/-- `σ` agrees below `u` with a finite sequence of distinct finite sets `g : Fin u → Nat`. -/
def IsDistinctFinSeq (σ : Nat → Nat) (u : Nat) : Prop :=
  ∃ g : Fin u → Nat, Function.Injective g ∧
    ∀ (n x : Nat) (hx : x < u), pair n x < u → σ (pair n x) = if (g ⟨x, hx⟩).testBit n then 1 else 0

/-- Diagonalized predicate `S_diag` against all `OracleExpr` on finite sequences of distinct finite sets. -/
noncomputable def S_diag (i : Nat) : Bool := by
  classical
  exact decide (∃ (σ : Nat → Nat) (u : Nat),
    IsDistinctFinSeq σ u ∧ EvalUse (decodeExpr i) σ (pair i 0) 0 u)

/-- Structure `A_sep`: every element has predicate `S_diag n`. -/
noncomputable def A_sep : CountableStruct where
  Dom := Nat
  pred n _ := S_diag n
  enum := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

/-- Bijection `Option Nat ≃ Nat`. -/
def optionNatBij : Bij (Option Nat) Nat where
  toFun
    | none => 0
    | some n => n + 1
  invFun
    | 0 => none
    | n + 1 => some n
  left_inv a := by cases a <;> rfl
  right_inv b := by cases b <;> rfl

/-- Structure `B_sep`: `none` has predicate `S_diag n`, and `some m` has predicate `m.testBit n`. -/
noncomputable def B_sep : CountableStruct where
  Dom := Option Nat
  pred n
    | none => S_diag n
    | some m => m.testBit n
  enum := optionNatBij

private def firstTrue (p : Nat → Bool) : Nat → Nat → Nat
  | k, 0 => k
  | k, fuel + 1 => if p k then k else firstTrue p (k + 1) fuel

private lemma firstTrue_ge (p : Nat → Bool) (k fuel : Nat) : k ≤ firstTrue p k fuel := by
  induction fuel generalizing k with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    dsimp only [firstTrue]
    cases h : p k
    · exact Nat.le_trans (Nat.le_succ k) (ih (k + 1))
    · exact Nat.le_refl _

private lemma firstTrue_spec (p : Nat → Bool) (k fuel : Nat) (h : p (k + fuel) = true) :
    p (firstTrue p k fuel) = true := by
  induction fuel generalizing k with
  | zero => exact h
  | succ fuel ih =>
    dsimp only [firstTrue]
    cases hp : p k
    · apply ih (k + 1)
      have : k + 1 + fuel = k + (fuel + 1) := by omega
      rwa [this]
    · exact hp

private lemma firstTrue_min (p : Nat → Bool) (k fuel m : Nat) (hm : k ≤ m) (hpm : p m = true) :
    firstTrue p k fuel ≤ m := by
  induction fuel generalizing k with
  | zero => exact hm
  | succ fuel ih =>
    dsimp only [firstTrue]
    cases hp : p k
    · by_cases hkm : k = m
      · subst hkm; rw [hp] at hpm; cases hpm
      · exact ih (k + 1) (by omega)
    · exact hm

/-- Any injective `g : Fin u → Nat` extends to a bijection `Option Nat ≃ Nat` mapping `x < u` to `some (g x)`. -/
lemma extend_fin_bij (u : Nat) (g : Fin u → Nat) (hg : Function.Injective g) :
    ∃ f : Bij (Option Nat) Nat, ∀ (x : Nat) (hx : x < u), f.invFun x = some (g ⟨x, hx⟩) := by
  classical
  -- Count elements not in range g
  let inRange (m : Nat) : Bool := decide (∃ i : Fin u, g i = m)
  -- Define nthNotInRange k = the k-th natural number not in range g
  have hex_ge : ∀ N : Nat, ∃ m : Nat, N ≤ m ∧ inRange m = false := by
    intro N
    -- Take M = 1 + max of {N} ∪ range g
    let bound : Nat := N + 1 + (List.ofFn g).foldr max 0
    have hgt : ∀ i : Fin u, g i < bound := by
      intro i
      have hmem : g i ∈ List.ofFn g := List.mem_ofFn.mpr ⟨i, rfl⟩
      have hle : ∀ (l : List Nat) (a : Nat), a ∈ l → a ≤ l.foldr max 0 := by
        intro l
        induction l with
        | nil => intro _ h; cases h
        | cons hd tl ih =>
          intro a ha
          simp only [List.mem_cons] at ha
          rcases ha with rfl | ha
          · exact Nat.le_max_left _ _
          · exact Nat.le_trans (ih a ha) (Nat.le_max_right _ _)
      have := hle _ _ hmem
      omega
    refine ⟨bound, by omega, ?_⟩
    have hnot : ¬ ∃ i : Fin u, g i = bound := by
      rintro ⟨i, hi⟩; have := hgt i; omega
    simp [inRange, hnot]
  -- Define strictly increasing enumeration of complement of range g
  let nextOut (N : Nat) : Nat :=
    firstTrue (fun m => !inRange m) N (Classical.choose (hex_ge N) - N)
  have hnext_ge : ∀ N, N ≤ nextOut N := fun N => firstTrue_ge _ _ _
  have hnext_out : ∀ N, inRange (nextOut N) = false := by
    intro N
    have hspec := Classical.choose_spec (hex_ge N)
    have hadd : N + (Classical.choose (hex_ge N) - N) = Classical.choose (hex_ge N) := by omega
    have h1 := firstTrue_spec (fun m => !inRange m) N (Classical.choose (hex_ge N) - N)
      (by rw [hadd, hspec.2]; rfl)
    cases h : inRange (nextOut N)
    · rfl
    · simp [nextOut, h] at h1
  have hnext_min : ∀ N m, N ≤ m → inRange m = false → nextOut N ≤ m := fun N m hm1 hm2 =>
    firstTrue_min (fun m => !inRange m) N _ m hm1 (by simp [hm2])
  let enumOut : Nat → Nat := Nat.rec (nextOut 0) (fun _ prev => nextOut (prev + 1))
  have henum_out : ∀ k, inRange (enumOut k) = false := by
    intro k; cases k with | zero => exact hnext_out 0 | succ k => exact hnext_out _
  have henum_strict : ∀ k, enumOut k < enumOut (k + 1) := fun k => by
    have := hnext_ge (enumOut k + 1)
    change enumOut k < nextOut (enumOut k + 1)
    omega
  have henum_mono : ∀ k₁ k₂, k₁ < k₂ → enumOut k₁ < enumOut k₂ := by
    intro k₁ k₂ hlt
    induction k₂ with
    | zero => omega
    | succ k₂ ih =>
      by_cases h : k₁ = k₂
      · subst h; exact henum_strict k₁
      · exact Nat.lt_trans (ih (by omega)) (henum_strict k₂)
  have henum_inj : Function.Injective enumOut := by
    intro k₁ k₂ h
    by_cases h1 : k₁ < k₂
    · have := henum_mono k₁ k₂ h1; omega
    · by_cases h2 : k₂ < k₁
      · have := henum_mono k₂ k₁ h2; omega
      · omega
  have henum_surj : ∀ m, inRange m = false → ∃ k, enumOut k = m := by
    intro m hm
    have hge : ∀ k, k ≤ enumOut k := by
      intro k
      induction k with
      | zero => omega
      | succ k ih => have := henum_strict k; omega
    let k := firstTrue (fun t => Nat.ble m (enumOut t)) 0 m
    have hk_ge : m ≤ enumOut k := by
      have h1 := firstTrue_spec (fun t => Nat.ble m (enumOut t)) 0 m
        (Nat.ble_eq.mpr (by simpa using hge m))
      exact Nat.ble_eq.mp h1
    refine ⟨k, ?_⟩
    cases hk0 : k with
    | zero =>
      have hle : nextOut 0 ≤ m := hnext_min 0 m (Nat.zero_le m) hm
      rw [hk0] at hk_ge
      change m ≤ nextOut 0 at hk_ge
      change nextOut 0 = m
      omega
    | succ k' =>
      have hlt : enumOut k' < m := by
        apply Classical.byContradiction
        intro hnot
        have hle' : m ≤ enumOut k' := by omega
        have hmin := firstTrue_min (fun t => Nat.ble m (enumOut t)) 0 m k' (Nat.zero_le _) (Nat.ble_eq.mpr hle')
        change k ≤ k' at hmin
        omega
      have hle : nextOut (enumOut k' + 1) ≤ m := hnext_min (enumOut k' + 1) m (by omega) hm
      rw [hk0] at hk_ge
      change m ≤ nextOut (enumOut k' + 1) at hk_ge
      change nextOut (enumOut k' + 1) = m
      omega
  -- Build the bijection f : Option Nat ≃ Nat
  let invF : Nat → Option Nat := fun x =>
    if hx : x < u then some (g ⟨x, hx⟩)
    else if x = u then none
    else some (enumOut (x - (u + 1)))
  let toF : Option Nat → Nat
    | none => u
    | some m =>
      if h : ∃ i : Fin u, g i = m then (Classical.choose h).val
      else u + 1 + Classical.choose (henum_surj m (by simp [inRange, h]))
  refine ⟨⟨toF, invF, ?_, ?_⟩, fun x hx => by simp [invF, hx]⟩
  · intro a
    cases a with
    | none => simp [toF, invF]
    | some m =>
      dsimp only [toF]
      by_cases h : ∃ i : Fin u, g i = m
      · rw [dif_pos h]
        have hlt : (Classical.choose h).val < u := (Classical.choose h).isLt
        simp only [invF, hlt, ↓reduceDIte, Fin.eta]
        exact congrArg some (Classical.choose_spec h)
      · rw [dif_neg h]
        let k := Classical.choose (henum_surj m (by simp [inRange, h]))
        have hnotlt : ¬ (u + 1 + k < u) := by omega
        have hne : u + 1 + k ≠ u := by omega
        have hsub : u + 1 + k - (u + 1) = k := by omega
        dsimp only [invF]
        rw [dif_neg hnotlt, if_neg hne, hsub]
        exact congrArg some (Classical.choose_spec (henum_surj m (by simp [inRange, h])))
  · intro x
    dsimp only [invF]
    by_cases hx : x < u
    · rw [dif_pos hx]
      dsimp only [toF]
      have hex : ∃ i : Fin u, g i = g ⟨x, hx⟩ := ⟨⟨x, hx⟩, rfl⟩
      rw [dif_pos hex]
      have := hg (Classical.choose_spec hex)
      exact congrArg Fin.val this
    · rw [dif_neg hx]
      by_cases hxu : x = u
      · rw [if_pos hxu]; subst hxu; rfl
      · rw [if_neg hxu]
        dsimp only [toF]
        have hnot : ¬ ∃ i : Fin u, g i = enumOut (x - (u + 1)) := by
          have h1 := henum_out (x - (u + 1))
          simpa [inRange] using h1
        rw [dif_neg hnot]
        have heq := henum_inj (Classical.choose_spec (henum_surj (enumOut (x - (u + 1))) (by simp [inRange, hnot])))
        omega

/-- Replacing `none` in a copy `(X, f)` of `B_sep` below `u` by a fresh finite set produces an
    `IsDistinctFinSeq` agreeing with `X` below `u`. -/
lemma copy_B_to_distinctFinSeq (X : Nat → Nat) (f : Bij (Option Nat) Nat)
    (hX : IsCopyVia B_sep f X) (u : Nat) :
    ∃ σ : Nat → Nat, IsDistinctFinSeq σ u ∧ ∀ z, z < u → X z = σ z := by
  classical
  -- Collect all `m` such that `f.invFun x = some m` for some `x < u`
  let getM (x : Fin u) : Nat := match f.invFun x.val with | none => 0 | some m => m
  let M : Nat := u + 1 + (List.ofFn getM).foldr max 0
  have hM_gt : ∀ x : Fin u, getM x < M := by
    intro x
    have hmem : getM x ∈ List.ofFn getM := List.mem_ofFn.mpr ⟨x, rfl⟩
    have hle : ∀ (l : List Nat) (a : Nat), a ∈ l → a ≤ l.foldr max 0 := by
      intro l
      induction l with
      | nil => intro _ h; cases h
      | cons hd tl ih =>
        intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih a ha) (Nat.le_max_right _ _)
    have := hle _ _ hmem
    omega
  -- Construct F whose bits < u match S_diag, and F ≥ 2^M > getM x for all x < u
  let lowBits : Nat → Nat := Nat.rec 0 (fun n acc => acc + if S_diag n then 2 ^ n else 0)
  have hlow_lt : ∀ k, lowBits k < 2 ^ k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      change lowBits k + (if S_diag k then 2 ^ k else 0) < 2 ^ (k + 1)
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      cases hS : S_diag k <;> simp <;> omega
  have hlow_bit : ∀ k n, n < k → (lowBits k).testBit n = S_diag n := by
    intro k
    induction k with
    | zero => intro _ hn; omega
    | succ k ih =>
      intro n hn
      change (lowBits k + (if S_diag k then 2 ^ k else 0)).testBit n = S_diag n
      by_cases hnk : n = k
      · subst hnk
        cases hS : S_diag n
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact Nat.testBit_lt_two_pow (hlow_lt n)
        · simp only [↓reduceIte]
          rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (hlow_lt n)]
          rfl
      · have hlt : n < k := by omega
        cases hS : S_diag k
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ih n hlt
        · simp only [↓reduceIte]
          rw [Nat.add_comm, Nat.testBit_two_pow_add_gt (by omega)]
          exact ih n hlt
  let F : Nat := 2 ^ M + lowBits u
  have hF_bit : ∀ n, n < u → F.testBit n = S_diag n := by
    intro n hn
    have hltM : n < M := by omega
    dsimp only [F]
    rw [Nat.testBit_two_pow_add_gt hltM]
    exact hlow_bit u n hn
  have hF_gt : ∀ x : Fin u, getM x < F := by
    intro x
    have h1 := hM_gt x
    have h2 : M < 2 ^ M := Nat.lt_two_pow_self
    dsimp only [F]; omega
  let g : Fin u → Nat := fun x =>
    match f.invFun x.val with
    | none => F
    | some m => m
  have hg_inj : Function.Injective g := by
    intro x₁ x₂ heq
    dsimp only [g] at heq
    cases h1 : f.invFun x₁.val with
    | none =>
      cases h2 : f.invFun x₂.val with
      | none =>
        have : x₁.val = x₂.val := by
          rw [← f.right_inv x₁.val, ← f.right_inv x₂.val, h1, h2]
        exact Fin.ext this
      | some m₂ =>
        rw [h1, h2] at heq
        dsimp only at heq
        have hgt := hF_gt x₂
        simp only [getM, h2] at hgt
        omega
    | some m₁ =>
      cases h2 : f.invFun x₂.val with
      | none =>
        rw [h1, h2] at heq
        dsimp only at heq
        have hgt := hF_gt x₁
        simp only [getM, h1] at hgt
        omega
      | some m₂ =>
        rw [h1, h2] at heq
        subst heq
        have : x₁.val = x₂.val := by
          rw [← f.right_inv x₁.val, ← f.right_inv x₂.val, h1, h2]
        exact Fin.ext this
  let σ : Nat → Nat := fun z =>
    if hx : unpair2 z < u then if (g ⟨unpair2 z, hx⟩).testBit (unpair1 z) then 1 else 0 else 0
  refine ⟨σ, ⟨g, hg_inj, ?_⟩, ?_⟩
  · intro n x hx _
    simp [σ, unpair1_pair, unpair2_pair, hx]
  · intro z hz
    have h1 : unpair1 z < u := Nat.lt_of_le_of_lt (by have := le_pair_left (unpair1 z) (unpair2 z); rwa [pair_unpair] at this) hz
    have h2 : unpair2 z < u := Nat.lt_of_le_of_lt (by have := le_pair_right (unpair1 z) (unpair2 z); rwa [pair_unpair] at this) hz
    rw [← pair_unpair z, hX (unpair1 z) (unpair2 z)]
    simp only [σ, unpair1_pair, unpair2_pair, h2, ↓reduceDIte, g]
    cases hf : f.invFun (unpair2 z) with
    | none =>
      simp only [B_sep, hF_bit (unpair1 z) h1]; rfl
    | some m =>
      simp only [B_sep]; rfl

theorem part4_separation :
    ∃ A B : CountableStruct, MedModParams A B ∧ ¬ MedvedevStruct A B := by
  refine ⟨A_sep, B_sep, ?_, ?_⟩
  · -- MedModParams A_sep B_sep with k = 1, b 0 = none
    let e : OracleExpr :=
      OracleExpr.comp OracleExpr.oracle
        (OracleExpr.pair
          (OracleExpr.comp OracleExpr.fst OracleExpr.snd)
          (OracleExpr.comp OracleExpr.fst OracleExpr.fst))
    refine ⟨1, fun _ => none, e, fun X f hf => ?_⟩
    let Y : Nat → Nat := fun z => if S_diag (unpair1 z) then 1 else 0
    have hY : Copies A_sep Y := ⟨⟨id, id, fun _ => rfl, fun _ => rfl⟩, fun n x => by
      simp [Y, A_sep, unpair1_pair]; rfl⟩
    refine ⟨Y, hY, fun z => ?_⟩
    let p := encodeTuple (fun _ : Fin 1 => f.toFun none)
    have hp1 : unpair1 p = f.toFun none := by
      dsimp only [p, encodeTuple]
      exact unpair1_pair _ _
    have hval : X (pair (unpair1 z) (unpair1 p)) = Y z := by
      have hinv : f.invFun (f.toFun (none : B_sep.Dom)) = none := f.left_inv none
      rw [hp1, hf (unpair1 z) (f.toFun (none : B_sep.Dom)), hinv]
      rfl
    refine ⟨pair (unpair1 z) (unpair1 p) + 1, ?_⟩
    have hfst_snd : EvalUse (OracleExpr.comp OracleExpr.fst OracleExpr.snd) X (pair p z) (unpair1 z) 0 := by
      have h1 : EvalUse OracleExpr.snd X (pair p z) z 0 := by
        have := EvalUse.snd (X := X) (x := pair p z); rwa [unpair2_pair] at this
      exact EvalUse.comp h1 EvalUse.fst
    have hfst_fst : EvalUse (OracleExpr.comp OracleExpr.fst OracleExpr.fst) X (pair p z) (unpair1 p) 0 := by
      have h1 : EvalUse OracleExpr.fst X (pair p z) p 0 := by
        have := EvalUse.fst (X := X) (x := pair p z); rwa [unpair1_pair] at this
      exact EvalUse.comp h1 EvalUse.fst
    have hpair : EvalUse (OracleExpr.pair (OracleExpr.comp OracleExpr.fst OracleExpr.snd)
        (OracleExpr.comp OracleExpr.fst OracleExpr.fst)) X (pair p z) (pair (unpair1 z) (unpair1 p)) 0 :=
      EvalUse.pair hfst_snd hfst_fst
    have hor : EvalUse OracleExpr.oracle X (pair (unpair1 z) (unpair1 p)) (Y z) (pair (unpair1 z) (unpair1 p) + 1) := by
      rw [← hval]; exact EvalUse.oracle
    have hcomp := EvalUse.comp hpair hor
    simpa [e] using hcomp
  · -- ¬ MedvedevStruct A_sep B_sep
    rintro ⟨e, he⟩
    let i := encodeExpr e
    by_cases hS : S_diag i = true
    · -- S_diag i = true → ∃ σ u, IsDistinctFinSeq σ u ∧ EvalUse e σ (pair i 0) 0 u
      have hex : ∃ (σ : Nat → Nat) (u : Nat),
          IsDistinctFinSeq σ u ∧ EvalUse (decodeExpr i) σ (pair i 0) 0 u := by
        simpa [S_diag] using hS
      rcases hex with ⟨σ, u, ⟨g, hg, hσ⟩, hu⟩
      rw [decodeExpr_encode] at hu
      rcases extend_fin_bij u g hg with ⟨f, hf⟩
      let X : Nat → Nat := fun z => if B_sep.pred (unpair1 z) (f.invFun (unpair2 z)) then 1 else 0
      have hX : IsCopyVia B_sep f X := fun n x => by simp [X, unpair1_pair, unpair2_pair]
      have hagree : ∀ z, z < u → σ z = X z := by
        intro z hz
        have h2 : unpair2 z < u := Nat.lt_of_le_of_lt (by have := le_pair_right (unpair1 z) (unpair2 z); rwa [pair_unpair] at this) hz
        rw [← pair_unpair z]
        have hσz := hσ (unpair1 z) (unpair2 z) h2 (by rwa [pair_unpair])
        rw [hσz, hX, hf (unpair2 z) h2]
        rfl
      have huX : EvalUse e X (pair i 0) 0 u := evalUse_agree hu hagree
      rcases he X ⟨f, hX⟩ with ⟨Y, ⟨fY, hfY⟩, hcomp⟩
      rcases hcomp (pair i 0) with ⟨u', hu'⟩
      have hY0 : Y (pair i 0) = 1 := by
        rw [hfY i 0]; simp [A_sep, hS]
      rw [hY0] at hu'
      have := evalUse_det huX hu'
      omega
    · -- S_diag i = false
      have hSf : S_diag i = false := by cases h : S_diag i <;> simp_all
      have hnot : ¬ ∃ (σ : Nat → Nat) (u : Nat),
          IsDistinctFinSeq σ u ∧ EvalUse (decodeExpr i) σ (pair i 0) 0 u := by
        simpa [S_diag] using hSf
      let X : Nat → Nat := fun z => if B_sep.pred (unpair1 z) (optionNatBij.invFun (unpair2 z)) then 1 else 0
      have hX : IsCopyVia B_sep optionNatBij X := fun n x => by simp [X, unpair1_pair, unpair2_pair]
      rcases he X ⟨optionNatBij, hX⟩ with ⟨Y, ⟨fY, hfY⟩, hcomp⟩
      rcases hcomp (pair i 0) with ⟨u, hu⟩
      have hY0 : Y (pair i 0) = 0 := by
        rw [hfY i 0]; simp [A_sep, hSf]
      rw [hY0] at hu
      rcases copy_B_to_distinctFinSeq X optionNatBij hX u with ⟨σ, hσ, hagree⟩
      have huσ : EvalUse e σ (pair i 0) 0 u := evalUse_agree hu hagree
      exact hnot ⟨σ, u, hσ, by rwa [decodeExpr_encode]⟩

theorem part5_mass_separation :
    ∃ P Q : (Nat → Nat) → Prop,
      (∃ X, P X) ∧ (∃ Y, Q Y) ∧ MuchnikMass P Q ∧ ¬ MedvedevMass P Q := by
  rcases part4_separation with ⟨A, B, hMod, hNotMed⟩
  refine ⟨Copies A, Copies B, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun z => if A.pred (unpair1 z) (A.enum.invFun (unpair2 z)) then 1 else 0,
      A.enum, fun n x => by simp [unpair1_pair, unpair2_pair]⟩
  · exact ⟨fun z => if B.pred (unpair1 z) (B.enum.invFun (unpair2 z)) then 1 else 0,
      B.enum, fun n x => by simp [unpair1_pair, unpair2_pair]⟩
  · exact part1_mod_imp_much A B hMod
  · exact hNotMed

end OMA.P_mo_288209

theorem OMA.solution : type_of% @OMA.S_mo_288209.main :=
  ⟨⟨OMA.P_mo_288209.part1_med_refl,
    OMA.P_mo_288209.part1_med_trans,
    OMA.P_mo_288209.part1_much_refl,
    OMA.P_mo_288209.part1_much_trans,
    OMA.P_mo_288209.part1_med_imp_mod,
    OMA.P_mo_288209.part1_mod_imp_much⟩,
   OMA.P_mo_288209.part2_comp_collapse,
   OMA.P_mo_288209.part3_noncomputable,
   OMA.P_mo_288209.part4_separation,
   OMA.P_mo_288209.part5_mass_separation⟩

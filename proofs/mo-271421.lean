import OMAStatements.S_mo_271421

namespace OMA.S_mo_271421

/-! ### Part 1: Equivalence of the Four Formulations of Quasi-Splitness -/

private theorem areConj_refl {G : Grp0} {X : Type 0} (act : GrpAct G X) (x : X) :
    AreConjugate act x x :=
  ⟨G.one, act.one_smul x⟩

private theorem areConj_symm {G : Grp0} {X : Type 0} {act : GrpAct G X} {x y : X}
    (h : AreConjugate act x y) : AreConjugate act y x := by
  rcases h with ⟨g, rfl⟩
  refine ⟨G.inv g, ?_⟩
  rw [← act.mul_smul, G.inv_mul_cancel, act.one_smul]

private theorem areConj_trans {G : Grp0} {X : Type 0} {act : GrpAct G X} {x y z : X}
    (h₁ : AreConjugate act x y) (h₂ : AreConjugate act y z) : AreConjugate act x z := by
  rcases h₁ with ⟨g₁, rfl⟩
  rcases h₂ with ⟨g₂, rfl⟩
  exact ⟨G.mul g₂ g₁, act.mul_smul g₂ g₁ x⟩

private theorem qs_iff_form1Every (S : ReductiveParabolicSystem) :
    IsQuasiSplit S ↔ Form1EveryMinSolvable S := by
  constructor
  · rintro ⟨b, hb, hbfix⟩ p ⟨hpfix, hpmin⟩
    have hbmin : ∀ q, IsFixed S.galAct q → S.le q b → q = b :=
      fun q _ hq => S.borel_minimal b q hb hq
    rcases S.minFParabolic_conj b p hbfix hbmin hpfix hpmin with ⟨g, rfl⟩
    exact S.isBorel_of_conj g b hb
  · intro h
    rcases S.minFParabolic_exists with ⟨p, hpfix, hpmin⟩
    exact ⟨p, h p ⟨hpfix, hpmin⟩, hpfix⟩

private theorem qs_iff_form1Some (S : ReductiveParabolicSystem) :
    IsQuasiSplit S ↔ Form1SomeMinSolvable S := by
  constructor
  · rintro ⟨b, hb, hbfix⟩
    exact ⟨b, ⟨hbfix, fun q _ hq => S.borel_minimal b q hb hq⟩, hb⟩
  · rintro ⟨p, ⟨hpfix, _⟩, hpb⟩
    exact ⟨p, hpb, hpfix⟩

private theorem qs_iff_form2 (S : ReductiveParabolicSystem) (T : TitsIndexData S) :
    IsQuasiSplit S ↔ Form2NoTrivialSimpleRoot T := by
  rcases S.minFParabolic_exists with ⟨p, hpfix, hpmin⟩
  have hp : IsMinFParabolic S p := ⟨hpfix, hpmin⟩
  constructor
  · intro hqs
    have hpb : S.isBorel p := (qs_iff_form1Every S).mp hqs p hp
    exact (T.minParabolic_isBorel_iff p hp).mp hpb
  · intro h2
    have hpb : S.isBorel p := (T.minParabolic_isBorel_iff p hp).mpr h2
    exact ⟨p, hpb, hpfix⟩

private theorem qs_iff_form3 (S : ReductiveParabolicSystem) :
    IsQuasiSplit S ↔ Form3GaloisConjClass S := by
  constructor
  · rintro ⟨b, hb, hbfix⟩ p hgal
    rcases S.borel_le_of_parabolic p with ⟨b', hb', hb'p⟩
    rcases S.borel_conj b' b hb' hb with ⟨g, hgb'⟩
    refine ⟨S.conj.smul g p, ?_, ⟨g, rfl⟩⟩
    intro γ
    have hbq : S.le b (S.conj.smul g p) := by
      rw [← hgb']
      exact S.conj_le g b' p hb'p
    have hbgq : S.le b (S.galAct.smul γ (S.conj.smul g p)) := by
      rw [← hbfix γ]
      exact S.gal_le γ b (S.conj.smul g p) hbq
    have hpq : AreConjugate S.conj p (S.conj.smul g p) := ⟨g, rfl⟩
    have hgp_gq : AreConjugate S.conj (S.galAct.smul γ p) (S.galAct.smul γ (S.conj.smul g p)) :=
      S.gal_conj_preserve γ p (S.conj.smul g p) hpq
    have hgq_q : AreConjugate S.conj (S.galAct.smul γ (S.conj.smul g p)) (S.conj.smul g p) :=
      areConj_trans (areConj_symm hgp_gq) (areConj_trans (hgal γ) hpq)
    exact S.std_conj_unique b (S.galAct.smul γ (S.conj.smul g p)) (S.conj.smul g p) hb hbgq hbq hgq_q
  · intro h3
    rcases S.borel_exists with ⟨b, hb⟩
    have hgal : ∀ γ : S.gal.Carrier, AreConjugate S.conj (S.galAct.smul γ b) b :=
      fun γ => S.borel_conj (S.galAct.smul γ b) b (S.isBorel_of_gal γ b hb) hb
    rcases h3 b hgal with ⟨q, hqfix, ⟨g, rfl⟩⟩
    exact ⟨S.conj.smul g b, S.isBorel_of_conj g b hb, hqfix⟩

/-! ### Part 2: Lang-Steinberg, Smooth Lifting Towers, Global-to-Local -/

private theorem lang_fixed_borel (H : FrobGrp) (hL : LangSurjective H) (B : FrobBorelVariety H) :
    ∃ b : B.Pt, B.frobPt b = b := by
  rcases B.nonempty with ⟨b₀, _⟩
  rcases B.transitive (B.frobPt b₀) b₀ with ⟨h, hh⟩
  rcases hL h with ⟨g, hg⟩
  refine ⟨B.act.smul g b₀, ?_⟩
  rw [B.frob_compat g b₀]
  have hfg : H.frob g = H.grp.mul g h := by
    rw [← hg]
    unfold langMap
    rw [← H.grp.mul_assoc, H.grp.mul_inv_cancel, H.grp.one_mul]
  rw [hfg, B.act.mul_smul, hh]

private def towerSeq (T : SmoothLiftingTower) (x₀ : T.pts 0) : ∀ n, T.pts n
  | 0 => x₀
  | n + 1 => T.liftStep n (towerSeq T x₀ n)

private theorem tower_lift (T : SmoothLiftingTower) (x₀ : T.pts 0) :
    ∃ L : TowerLimitPoint T, L.val 0 = x₀ :=
  ⟨⟨towerSeq T x₀, fun n => T.proj_liftStep n (towerSeq T x₀ n)⟩, rfl⟩

private theorem global_to_local (Place : Type 0) (M : GlobalReductiveModel Place)
    (v : Place) (hv : v ∉ M.badPlaces) :
    IsQuasiSplit (M.localSys v) ∧
    Form1EveryMinSolvable (M.localSys v) ∧
    Form2NoTrivialSimpleRoot (M.localTits v) ∧
    Form3GaloisConjClass (M.localSys v) := by
  rcases M.goodData v hv with ⟨D, hsys⟩
  rcases lang_fixed_borel D.frobG D.langSurj D.frobBorel with ⟨b₀, hb₀⟩
  let x₀ := D.specialFiberToTower b₀ hb₀
  rcases tower_lift D.borelTower x₀ with ⟨L, _⟩
  rcases D.integralToRationalBorel L with ⟨b, hb, hbfix⟩
  have hqsD : IsQuasiSplit D.sys := ⟨b, hb, hbfix⟩
  have hqs : IsQuasiSplit (M.localSys v) := hsys ▸ hqsD
  exact ⟨hqs,
    (qs_iff_form1Every (M.localSys v)).mp hqs,
    (qs_iff_form2 (M.localSys v) (M.localTits v)).mp hqs,
    (qs_iff_form3 (M.localSys v)).mp hqs⟩

/-! ### Part 3a: Constructive Hensel-Newton Lemma -/

private theorem evalPoly_derivAux_succ (k : Nat) (cs : List Int) (x : Int) :
    evalPoly (derivPolyAux (k + 1) cs) x = evalPoly (derivPolyAux k cs) x + evalPoly cs x := by
  induction cs generalizing k with
  | nil => simp [derivPolyAux, evalPoly]
  | cons c cs ih =>
    simp only [derivPolyAux, evalPoly]
    rw [ih (k + 1)]
    have hk : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
    rw [hk]
    have hmul : (Int.ofNat k + 1) * c = Int.ofNat k * c + c := by rw [Int.add_mul, Int.one_mul]
    have h1 : x * (evalPoly (derivPolyAux (k + 1) cs) x + evalPoly cs x) =
        x * evalPoly (derivPolyAux (k + 1) cs) x + x * evalPoly cs x := Int.mul_add x _ _
    omega

private theorem evalPoly_derivAux_zero (cs : List Int) (x : Int) :
    evalPoly (derivPolyAux 0 cs) x = x * evalPoly (derivPoly cs) x := by
  cases cs with
  | nil => simp [derivPolyAux, derivPoly, evalPoly]
  | cons c cs =>
    simp [derivPolyAux, derivPoly, evalPoly]

private theorem evalPoly_deriv_cons (c : Int) (cs : List Int) (x : Int) :
    evalPoly (derivPoly (c :: cs)) x = evalPoly cs x + x * evalPoly (derivPoly cs) x := by
  change evalPoly (derivPolyAux 1 cs) x = evalPoly cs x + x * evalPoly (derivPoly cs) x
  rw [evalPoly_derivAux_succ 0 cs x, evalPoly_derivAux_zero cs x]
  omega

private theorem evalPoly_taylor (f : List Int) (x d : Int) :
    ∃ q : Int, evalPoly f (x + d) = evalPoly f x + d * evalPoly (derivPoly f) x + d * d * q := by
  induction f with
  | nil =>
    exact ⟨0, by simp [evalPoly, derivPoly]⟩
  | cons c cs ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨evalPoly (derivPoly cs) x + (x + d) * q, ?_⟩
    simp only [evalPoly]
    rw [hq, evalPoly_deriv_cons]
    have h1 : (x + d) * (evalPoly cs x + d * evalPoly (derivPoly cs) x + d * d * q) =
        x * evalPoly cs x + d * (evalPoly cs x + x * evalPoly (derivPoly cs) x) +
        d * d * (evalPoly (derivPoly cs) x + (x + d) * q) := by
      have e1 := Int.add_mul x d (evalPoly cs x + d * evalPoly (derivPoly cs) x + d * d * q)
      have e2 := Int.mul_add x (evalPoly cs x + d * evalPoly (derivPoly cs) x) (d * d * q)
      have e3 := Int.mul_add x (evalPoly cs x) (d * evalPoly (derivPoly cs) x)
      have e4 := Int.mul_add d (evalPoly cs x + d * evalPoly (derivPoly cs) x) (d * d * q)
      have e5 := Int.mul_add d (evalPoly cs x) (d * evalPoly (derivPoly cs) x)
      have e6 := Int.mul_add d (evalPoly cs x) (x * evalPoly (derivPoly cs) x)
      have e7 := Int.mul_add (d * d) (evalPoly (derivPoly cs) x) ((x + d) * q)
      have e8 := Int.add_mul x d q
      have e9 : d * d * ((x + d) * q) = d * d * (x * q) + d * d * (d * q) := by
        rw [e8, Int.mul_add]
      have a1 : x * (d * evalPoly (derivPoly cs) x) = d * (x * evalPoly (derivPoly cs) x) := by
        rw [← Int.mul_assoc, Int.mul_comm x d, Int.mul_assoc]
      have a2 : d * (d * evalPoly (derivPoly cs) x) = d * d * evalPoly (derivPoly cs) x := by
        rw [Int.mul_assoc]
      have a3 : x * (d * d * q) = d * d * (x * q) := by
        rw [← Int.mul_assoc, Int.mul_comm x (d * d), Int.mul_assoc]
      have a4 : d * (d * d * q) = d * d * (d * q) := by
        rw [← Int.mul_assoc, Int.mul_comm d (d * d), Int.mul_assoc]
      omega
    omega

private theorem dvd_evalPoly_sub (g : List Int) (m x y : Int) (h : m ∣ (x - y)) :
    m ∣ (evalPoly g x - evalPoly g y) := by
  rcases h with ⟨k, hk⟩
  have hx : x = y + m * k := by omega
  rw [hx]
  rcases evalPoly_taylor g y (m * k) with ⟨q, hq⟩
  rw [hq]
  refine ⟨k * evalPoly (derivPoly g) y + m * k * k * q, ?_⟩
  have h1 : m * k * evalPoly (derivPoly g) y = m * (k * evalPoly (derivPoly g) y) := Int.mul_assoc _ _ _
  have h2 : m * k * (m * k) * q = m * (m * k * k * q) := by ac_rfl
  have h3 := Int.mul_add m (k * evalPoly (derivPoly g) y) (m * k * k * q)
  omega

private theorem ofNat_pow_dvd_of_le (m a b : Nat) (h : a ≤ b) :
    Int.ofNat (m ^ a) ∣ Int.ofNat (m ^ b) := by
  refine ⟨Int.ofNat (m ^ (b - a)), ?_⟩
  have hp : m ^ a * m ^ (b - a) = m ^ b := by
    rw [← Nat.pow_add, Nat.add_sub_of_le h]
  rw [← hp]
  rfl

private def newtonSeq (f : List Int) (a₀ u : Int) : Nat → Int
  | 0 => a₀
  | n + 1 => newtonSeq f a₀ u n - u * evalPoly f (newtonSeq f a₀ u n)

private theorem hensel_newton (f : List Int) (m : Nat) (a₀ u : Int)
    (hm : Int.ofNat m ∣ evalPoly f a₀)
    (hu : Int.ofNat m ∣ (u * evalPoly (derivPoly f) a₀ - 1)) :
    ∃ a : Nat → Int,
      a 0 = a₀ ∧
      (∀ n : Nat, Int.ofNat (m ^ (n + 1)) ∣ evalPoly f (a n)) ∧
      (∀ n : Nat, Int.ofNat (m ^ (n + 1)) ∣ (a (n + 1) - a n)) := by
  let a := newtonSeq f a₀ u
  have hmain : ∀ n : Nat,
      Int.ofNat (m ^ (n + 1)) ∣ evalPoly f (a n) ∧ Int.ofNat m ∣ (a n - a₀) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ⟨0, by simp [a, newtonSeq]⟩⟩
      simpa [a, newtonSeq] using hm
    | succ n ih =>
      rcases ih with ⟨hfn, hmod⟩
      have hstep : a (n + 1) - a n = -(u * evalPoly f (a n)) := by
        simp only [a, newtonSeq]
        omega
      have hstep_dvd : Int.ofNat (m ^ (n + 1)) ∣ (a (n + 1) - a n) := by
        rw [hstep]
        rcases hfn with ⟨k, hk⟩
        refine ⟨-(u * k), ?_⟩
        rw [hk]
        have h1 : u * (Int.ofNat (m ^ (n + 1)) * k) = Int.ofNat (m ^ (n + 1)) * (u * k) := by
          rw [← Int.mul_assoc, Int.mul_comm u, Int.mul_assoc]
        have h2 : Int.ofNat (m ^ (n + 1)) * -(u * k) = -(Int.ofNat (m ^ (n + 1)) * (u * k)) :=
          Int.mul_neg _ _
        omega
      have hm_dvd_pow : Int.ofNat m ∣ Int.ofNat (m ^ (n + 1)) := by
        have h1 := ofNat_pow_dvd_of_le m 1 (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
        simpa using h1
      have hmod' : Int.ofNat m ∣ (a (n + 1) - a₀) := by
        have h1 : Int.ofNat m ∣ (a (n + 1) - a n) := Int.dvd_trans hm_dvd_pow hstep_dvd
        rcases h1 with ⟨k₁, hk₁⟩
        rcases hmod with ⟨k₂, hk₂⟩
        refine ⟨k₁ + k₂, ?_⟩
        have hmul := Int.mul_add (Int.ofNat m) k₁ k₂
        omega
      have hderiv_mod : Int.ofNat m ∣ (evalPoly (derivPoly f) (a n) - evalPoly (derivPoly f) a₀) :=
        dvd_evalPoly_sub (derivPoly f) (Int.ofNat m) (a n) a₀ hmod
      have hu' : Int.ofNat m ∣ (u * evalPoly (derivPoly f) (a n) - 1) := by
        rcases hderiv_mod with ⟨k₁, hk₁⟩
        rcases hu with ⟨k₂, hk₂⟩
        refine ⟨u * k₁ + k₂, ?_⟩
        have h1 : u * (evalPoly (derivPoly f) (a n) - evalPoly (derivPoly f) a₀) =
            u * evalPoly (derivPoly f) (a n) - u * evalPoly (derivPoly f) a₀ := Int.mul_sub _ _ _
        have h1' : u * (evalPoly (derivPoly f) (a n) - evalPoly (derivPoly f) a₀) =
            u * (Int.ofNat m * k₁) := by rw [hk₁]
        have h2 : u * (Int.ofNat m * k₁) = Int.ofNat m * (u * k₁) := by ac_rfl
        have h3 := Int.mul_add (Int.ofNat m) (u * k₁) k₂
        omega
      refine ⟨?_, hmod'⟩
      have ha_eq : a (n + 1) = a n + (-(u * evalPoly f (a n))) := by
        simp only [a, newtonSeq]
        omega
      rw [ha_eq]
      rcases evalPoly_taylor f (a n) (-(u * evalPoly f (a n))) with ⟨q, hq⟩
      rw [hq]
      rcases hfn with ⟨k₁, hk₁⟩
      rcases hu' with ⟨k₂, hk₂⟩
      have hpow_mul : Int.ofNat (m ^ (n + 2)) = Int.ofNat (m ^ (n + 1)) * Int.ofNat m := by
        have hp : m ^ (n + 2) = m ^ (n + 1) * m := Nat.pow_succ m (n + 1)
        rw [hp]
        rfl
      have hterm1 : evalPoly f (a n) + -(u * evalPoly f (a n)) * evalPoly (derivPoly f) (a n) =
          -(evalPoly f (a n) * (u * evalPoly (derivPoly f) (a n) - 1)) := by
        have e1 : -(u * evalPoly f (a n)) * evalPoly (derivPoly f) (a n) =
            -(u * evalPoly f (a n) * evalPoly (derivPoly f) (a n)) := Int.neg_mul _ _
        have e2 : evalPoly f (a n) * (u * evalPoly (derivPoly f) (a n) - 1) =
            evalPoly f (a n) * (u * evalPoly (derivPoly f) (a n)) - evalPoly f (a n) * 1 :=
          Int.mul_sub _ _ _
        have e3 : evalPoly f (a n) * (u * evalPoly (derivPoly f) (a n)) =
            u * evalPoly f (a n) * evalPoly (derivPoly f) (a n) := by
          rw [← Int.mul_assoc, Int.mul_comm (evalPoly f (a n)) u]
        omega
      have hdvd1 : Int.ofNat (m ^ (n + 2)) ∣
          (evalPoly f (a n) + -(u * evalPoly f (a n)) * evalPoly (derivPoly f) (a n)) := by
        rw [hterm1, hk₁, hk₂, hpow_mul]
        refine ⟨-(k₁ * k₂), ?_⟩
        have e1 : Int.ofNat (m ^ (n + 1)) * k₁ * (Int.ofNat m * k₂) =
            Int.ofNat (m ^ (n + 1)) * Int.ofNat m * (k₁ * k₂) := by
          rw [Int.mul_assoc, ← Int.mul_assoc k₁ (Int.ofNat m) k₂, Int.mul_comm k₁ (Int.ofNat m),
            Int.mul_assoc (Int.ofNat m) k₁ k₂, ← Int.mul_assoc]
        have e2 := Int.mul_neg (Int.ofNat (m ^ (n + 1)) * Int.ofNat m) (k₁ * k₂)
        omega
      have hdvd2 : Int.ofNat (m ^ (n + 2)) ∣
          (-(u * evalPoly f (a n)) * -(u * evalPoly f (a n)) * q) := by
        have hdd : -(u * evalPoly f (a n)) * -(u * evalPoly f (a n)) =
            (u * evalPoly f (a n)) * (u * evalPoly f (a n)) := Int.neg_mul_neg _ _
        rw [hdd, hk₁]
        have hle : n + 2 ≤ (n + 1) + (n + 1) := by omega
        rcases ofNat_pow_dvd_of_le m (n + 2) ((n + 1) + (n + 1)) hle with ⟨r, hr⟩
        have hpow2 : Int.ofNat (m ^ ((n + 1) + (n + 1))) =
            Int.ofNat (m ^ (n + 1)) * Int.ofNat (m ^ (n + 1)) := by
          rw [Nat.pow_add]
          rfl
        refine ⟨r * (u * k₁) * (u * k₁) * q, ?_⟩
        have e1 : u * (Int.ofNat (m ^ (n + 1)) * k₁) = Int.ofNat (m ^ (n + 1)) * (u * k₁) := by
          rw [← Int.mul_assoc, Int.mul_comm u, Int.mul_assoc]
        rw [e1]
        have e2 : Int.ofNat (m ^ (n + 1)) * (u * k₁) * (Int.ofNat (m ^ (n + 1)) * (u * k₁)) =
            (Int.ofNat (m ^ (n + 1)) * Int.ofNat (m ^ (n + 1))) * ((u * k₁) * (u * k₁)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (u * k₁) (Int.ofNat (m ^ (n + 1))) (u * k₁),
            Int.mul_comm (u * k₁) (Int.ofNat (m ^ (n + 1))),
            Int.mul_assoc (Int.ofNat (m ^ (n + 1))) (u * k₁) (u * k₁), ← Int.mul_assoc]
        rw [e2, ← hpow2, hr]
        ac_rfl
      rcases hdvd1 with ⟨c₁, hc₁⟩
      rcases hdvd2 with ⟨c₂, hc₂⟩
      refine ⟨c₁ + c₂, ?_⟩
      have hmul := Int.mul_add (Int.ofNat (m ^ (n + 2))) c₁ c₂
      change _ = Int.ofNat (m ^ (n + 2)) * (c₁ + c₂)
      omega
  refine ⟨a, rfl, fun n => (hmain n).1, fun n => ?_⟩
  have hstep : a (n + 1) - a n = -(u * evalPoly f (a n)) := by
    simp only [a, newtonSeq]
    omega
  rw [hstep]
  rcases (hmain n).1 with ⟨k, hk⟩
  refine ⟨-(u * k), ?_⟩
  rw [hk]
  have h1 : u * (Int.ofNat (m ^ (n + 1)) * k) = Int.ofNat (m ^ (n + 1)) * (u * k) := by
    rw [← Int.mul_assoc, Int.mul_comm u, Int.mul_assoc]
  have h2 := Int.mul_neg (Int.ofNat (m ^ (n + 1))) (u * k)
  omega

/-! ### Part 3b: Concrete Split and Anisotropic Systems -/

private def unitGrp : Grp0 where
  Carrier := Unit
  one := ()
  mul := fun _ _ => ()
  inv := fun _ => ()
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  inv_mul_cancel := fun _ => rfl
  mul_inv_cancel := fun _ => rfl

private def splitSys : ReductiveParabolicSystem where
  geomG := unitGrp
  gal := unitGrp
  P := Unit
  le := fun _ _ => True
  isBorel := fun _ => True
  top := ()
  conj := ⟨fun _ _ => (), fun _ => rfl, fun _ _ _ => rfl⟩
  galAct := ⟨fun _ _ => (), fun _ => rfl, fun _ _ _ => rfl⟩
  le_refl := fun _ => trivial
  le_antisymm := fun _ _ _ _ => rfl
  le_trans := fun _ _ _ _ _ => trivial
  le_top := fun _ => trivial
  top_fixed := fun _ => rfl
  borel_exists := ⟨(), trivial⟩
  borel_minimal := fun _ _ _ _ => rfl
  borel_le_of_parabolic := fun _ => ⟨(), trivial, trivial⟩
  borel_conj := fun _ _ _ _ => ⟨(), rfl⟩
  isBorel_of_conj := fun _ _ _ => trivial
  isBorel_of_gal := fun _ _ _ => trivial
  gal_le := fun _ _ _ _ => trivial
  conj_le := fun _ _ _ _ => trivial
  gal_conj_preserve := fun _ _ _ _ => ⟨(), rfl⟩
  std_conj_unique := fun _ _ _ _ _ _ _ => rfl
  minFParabolic_exists := ⟨(), fun _ => rfl, fun _ _ _ => rfl⟩
  minFParabolic_conj := fun _ _ _ _ _ _ => ⟨(), rfl⟩

private def splitTits : TitsIndexData splitSys where
  Delta := Empty
  resTrivial := Empty.elim
  minParabolic_isBorel_iff := fun _ _ => ⟨fun _ α => Empty.elim α, fun _ => trivial⟩

private theorem splitSys_qs : IsQuasiSplit splitSys :=
  ⟨(), trivial, fun _ => rfl⟩

private def boolGrp : Grp0 where
  Carrier := Bool
  one := false
  mul := xor
  inv := id
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  inv_mul_cancel := by intro a; cases a <;> rfl
  mul_inv_cancel := by intro a; cases a <;> rfl

private def optBoolAct : GrpAct boolGrp (Option Bool) where
  smul := fun g x => match x with | none => none | some b => some (xor g b)
  one_smul := by intro x; cases x with | none => rfl | some b => cases b <;> rfl
  mul_smul := by
    intro g h x
    cases x with
    | none => rfl
    | some b => cases g <;> cases h <;> cases b <;> rfl

private def anisoSys : ReductiveParabolicSystem where
  geomG := boolGrp
  gal := boolGrp
  P := Option Bool
  le := fun x y => x = y ∨ y = none
  isBorel := fun x => x ≠ none
  top := none
  conj := optBoolAct
  galAct := optBoolAct
  le_refl := fun _ => Or.inl rfl
  le_antisymm := by
    intro x y h₁ h₂
    rcases h₁ with rfl | rfl
    · rfl
    · rcases h₂ with rfl | rfl <;> rfl
  le_trans := by
    intro x y z h₁ h₂
    rcases h₁ with rfl | rfl
    · exact h₂
    · rcases h₂ with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
  le_top := fun _ => Or.inr rfl
  top_fixed := fun _ => rfl
  borel_exists := ⟨some false, by simp⟩
  borel_minimal := by
    intro b x hb hxb
    rcases hxb with rfl | hnone
    · rfl
    · exact False.elim (hb hnone)
  borel_le_of_parabolic := by
    intro x
    cases x with
    | none => exact ⟨some false, by simp, Or.inr rfl⟩
    | some b => exact ⟨some b, by simp, Or.inl rfl⟩
  borel_conj := by
    intro b₁ b₂ hb₁ hb₂
    cases b₁ with
    | none => exact False.elim (hb₁ rfl)
    | some x =>
      cases b₂ with
      | none => exact False.elim (hb₂ rfl)
      | some y =>
        refine ⟨xor x y, ?_⟩
        cases x <;> cases y <;> rfl
  isBorel_of_conj := by
    intro g x hx
    cases x with
    | none => exact False.elim (hx rfl)
    | some b => simp [optBoolAct]
  isBorel_of_gal := by
    intro γ x hx
    cases x with
    | none => exact False.elim (hx rfl)
    | some b => simp [optBoolAct]
  gal_le := by
    intro γ x y hxy
    rcases hxy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  conj_le := by
    intro g x y hxy
    rcases hxy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  gal_conj_preserve := by
    intro γ x y ⟨g, hg⟩
    refine ⟨g, ?_⟩
    subst hg
    cases x with
    | none => rfl
    | some b => cases γ <;> cases g <;> cases b <;> rfl
  std_conj_unique := by
    intro b x y hb hbx hby ⟨g, hg⟩
    cases b with
    | none => exact False.elim (hb rfl)
    | some c =>
      rcases hbx with rfl | rfl
      · rcases hby with rfl | rfl
        · rfl
        · cases g <;> cases c <;> simp [optBoolAct] at hg
      · rcases hby with rfl | rfl
        · simp [optBoolAct] at hg
        · rfl
  minFParabolic_exists := by
    refine ⟨none, fun _ => rfl, fun q hq _ => ?_⟩
    cases q with
    | none => rfl
    | some b =>
      have h := hq true
      cases b <;> simp [optBoolAct] at h
  minFParabolic_conj := by
    intro p₁ p₂ hp₁ _ hp₂ _
    have h1 : p₁ = none := by
      cases p₁ with
      | none => rfl
      | some b =>
        have h := hp₁ true
        cases b <;> simp [optBoolAct] at h
    have h2 : p₂ = none := by
      cases p₂ with
      | none => rfl
      | some b =>
        have h := hp₂ true
        cases b <;> simp [optBoolAct] at h
    subst h1; subst h2
    exact ⟨false, rfl⟩

private def anisoTits : TitsIndexData anisoSys where
  Delta := Unit
  resTrivial := fun _ => True
  minParabolic_isBorel_iff := by
    intro p ⟨hpfix, _⟩
    have hp : p = none := by
      cases p with
      | none => rfl
      | some b =>
        have h := hpfix true
        dsimp [anisoSys, optBoolAct] at h
        cases b <;> cases h
    subst hp
    constructor
    · intro h; exact False.elim (h rfl)
    · intro h; exact False.elim (h () trivial)

private theorem anisoSys_not_qs : ¬ IsQuasiSplit anisoSys := by
  rintro ⟨b, hb, hbfix⟩
  cases b with
  | none => exact hb rfl
  | some c =>
    have h := hbfix true
    dsimp [anisoSys, optBoolAct] at h
    cases c <;> cases h

/-! ### Part 3c: Concrete Global Model on `Nat` -/

private def unitFrobGrp : FrobGrp where
  grp := unitGrp
  frob := fun _ => ()
  frob_one := rfl
  frob_mul := fun _ _ => rfl

private def unitFrobBorel : FrobBorelVariety unitFrobGrp where
  Pt := Unit
  act := ⟨fun _ _ => (), fun _ => rfl, fun _ _ _ => rfl⟩
  frobPt := fun _ => ()
  nonempty := ⟨(), trivial⟩
  transitive := fun _ _ => ⟨(), rfl⟩
  frob_compat := fun _ _ => rfl

private def unitTower : SmoothLiftingTower where
  pts := fun _ => Unit
  proj := fun _ _ => ()
  liftStep := fun _ _ => ()
  proj_liftStep := fun _ _ => rfl

private def splitGoodData : GoodReductionLocalData where
  sys := splitSys
  tits := splitTits
  frobG := unitFrobGrp
  langSurj := fun _ => ⟨(), rfl⟩
  frobBorel := unitFrobBorel
  borelTower := unitTower
  specialFiberToTower := fun _ _ => ()
  integralToRationalBorel := fun _ => ⟨(), trivial, fun _ => rfl⟩

private def concreteLocalSys : Nat → ReductiveParabolicSystem
  | 0 => anisoSys
  | 1 => anisoSys
  | _ + 2 => splitSys

private def concreteLocalTits : ∀ v, TitsIndexData (concreteLocalSys v)
  | 0 => anisoTits
  | 1 => anisoTits
  | _ + 2 => splitTits

private def concreteGlobalModel : GlobalReductiveModel Nat where
  badPlaces := [0, 1]
  localSys := concreteLocalSys
  localTits := concreteLocalTits
  goodData := fun v hv =>
    match v with
    | 0 => False.elim (hv (by simp))
    | 1 => False.elim (hv (by simp))
    | _ + 2 => ⟨splitGoodData, rfl⟩

end OMA.S_mo_271421

theorem OMA.solution : type_of% @OMA.S_mo_271421.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro S T
    exact ⟨OMA.S_mo_271421.qs_iff_form1Every S,
      OMA.S_mo_271421.qs_iff_form1Some S,
      OMA.S_mo_271421.qs_iff_form2 S T,
      OMA.S_mo_271421.qs_iff_form3 S⟩
  · intro H
    exact ⟨Iff.rfl, OMA.S_mo_271421.lang_fixed_borel H⟩
  · exact OMA.S_mo_271421.tower_lift
  · exact OMA.S_mo_271421.global_to_local
  · exact OMA.S_mo_271421.hensel_newton
  · exact ⟨OMA.S_mo_271421.splitSys, OMA.S_mo_271421.splitTits,
      OMA.S_mo_271421.anisoSys, OMA.S_mo_271421.anisoTits,
      OMA.S_mo_271421.splitSys_qs, OMA.S_mo_271421.anisoSys_not_qs⟩
  · refine ⟨OMA.S_mo_271421.concreteGlobalModel, rfl,
      OMA.S_mo_271421.anisoSys_not_qs, OMA.S_mo_271421.anisoSys_not_qs, ?_⟩
    intro v h0 h1
    match v with
    | 0 => exact False.elim (h0 rfl)
    | 1 => exact False.elim (h1 rfl)
    | _ + 2 => exact OMA.S_mo_271421.splitSys_qs

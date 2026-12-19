import OMAStatements.S_mo_266447
import Mathlib
-- Credit: @pankajarm
namespace OMA.S_mo_266447

def acg {A : RingData} (M : ModData A) : AddCommGroup M.Carrier :=
  letI : Zero M.Carrier := ⟨M.zero⟩
  letI : Add M.Carrier := ⟨M.add⟩
  letI : Neg M.Carrier := ⟨M.neg⟩
  { add_assoc := M.add_assoc
    zero_add := M.zero_add
    add_zero := fun x => (M.add_comm x M.zero).trans (M.zero_add x)
    add_comm := M.add_comm
    neg_add_cancel := M.add_left_neg
    nsmul := nsmulRec
    zsmul := zsmulRec }

theorem finSum_eq {A : RingData} (M : ModData A) (n : Nat) (f : Fin n → M.Carrier) :
    finSum M n f = @Finset.sum (Fin n) M.Carrier (acg M).toAddCommMonoid Finset.univ f := by
  letI := acg M
  induction n with
  | zero => rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
  | succ k ih => rw [Fin.sum_univ_castSucc, ← ih]; rfl

def ahom {A B : RingData} (M : ModData A) (N : ModData B) (f : M.Carrier → N.Carrier)
    (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) :
    letI := acg M; letI := acg N; M.Carrier →+ N.Carrier := by
  letI := acg M; letI := acg N; exact AddMonoidHom.mk' f hf

theorem addf_zero {A B : RingData} (M : ModData A) (N : ModData B) (f : M.Carrier → N.Carrier)
    (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) : f M.zero = N.zero := by
  letI := acg M; letI := acg N; exact map_zero (ahom M N f hf)

theorem addf_neg {A B : RingData} (M : ModData A) (N : ModData B) (f : M.Carrier → N.Carrier)
    (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) (x : M.Carrier) : f (M.neg x) = N.neg (f x) := by
  letI := acg M; letI := acg N; exact map_neg (ahom M N f hf) x

theorem addf_finSum {A B : RingData} (M : ModData A) (N : ModData B) (f : M.Carrier → N.Carrier)
    (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) (n : Nat) (v : Fin n → M.Carrier) :
    f (finSum M n v) = finSum N n (fun i => f (v i)) := by
  letI := acg M; letI := acg N
  rw [finSum_eq, finSum_eq]; exact map_sum (ahom M N f hf) v Finset.univ

theorem finSum_add {A : RingData} (M : ModData A) (n : Nat) (f g : Fin n → M.Carrier) :
    finSum M n (fun i => M.add (f i) (g i)) = M.add (finSum M n f) (finSum M n g) := by
  letI := acg M
  rw [finSum_eq, finSum_eq, finSum_eq]; exact Finset.sum_add_distrib

theorem finSum_zero {A : RingData} (M : ModData A) (n : Nat) :
    finSum M n (fun _ => M.zero) = M.zero := by
  letI := acg M
  rw [finSum_eq]; exact Finset.sum_const_zero

theorem finSum_comm {A : RingData} (M : ModData A) (n m : Nat) (f : Fin n → Fin m → M.Carrier) :
    finSum M n (fun i => finSum M m (fun j => f i j)) =
      finSum M m (fun j => finSum M n (fun i => f i j)) := by
  letI := acg M
  simp only [finSum_eq]; exact Finset.sum_comm

theorem finSum_append {A : RingData} (M : ModData A) (n m : Nat) (h : Fin (n + m) → M.Carrier) :
    finSum M (n + m) h = M.add (finSum M n (fun i => h (Fin.castAdd m i)))
      (finSum M m (fun i => h (Fin.natAdd n i))) := by
  letI := acg M
  simp only [finSum_eq]; exact Fin.sum_univ_add h

theorem finSum_prod {A : RingData} (M : ModData A) (n m : Nat) (f : Fin n → Fin m → M.Carrier) :
    finSum M (n * m) (fun k => f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) =
      finSum M n (fun i => finSum M m (fun j => f i j)) := by
  letI := acg M
  simp only [finSum_eq]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)

theorem finSum_restrict {R : CommRingData} (A : RAlgebra R) (M : ModData A.ring) (n : Nat)
    (f : Fin n → M.Carrier) : finSum (restrictMod A M) n f = finSum M n f := by
  induction n with
  | zero => rfl
  | succ k ih => show M.add _ _ = M.add _ _; rw [ih]

theorem finSum_neg {A : RingData} (M : ModData A) (n : Nat) (f : Fin n → M.Carrier) :
    finSum M n (fun i => M.neg (f i)) = M.neg (finSum M n f) := by
  letI := acg M
  simp only [finSum_eq]; exact Finset.sum_neg_distrib (f := f)

theorem smul_finSum {A : RingData} (M : ModData A) (a : A.Carrier) (n : Nat) (f : Fin n → M.Carrier) :
    M.smul a (finSum M n f) = finSum M n (fun i => M.smul a (f i)) :=
  addf_finSum M M (M.smul a) (M.smul_add a) n f

theorem finSum_smul {A : RingData} (M : ModData A) (n : Nat) (c : Fin n → A.Carrier) (x : M.Carrier) :
    M.smul (finSum (regMod A) n c) x = finSum M n (fun i => M.smul (c i) x) :=
  addf_finSum (regMod A) M (fun a => M.smul a x) (fun a b => M.add_smul a b x) n c

theorem smul_zero' {A : RingData} (M : ModData A) (a : A.Carrier) : M.smul a M.zero = M.zero :=
  addf_zero M M (M.smul a) (M.smul_add a)

theorem eq_of_add_neg {A : RingData} (M : ModData A) (x y : M.Carrier) (h : M.add x (M.neg y) = M.zero) :
    x = y := by
  letI := acg M; exact sub_eq_zero.mp h

theorem add_neg_self' {A : RingData} (M : ModData A) (x : M.Carrier) : M.add x (M.neg x) = M.zero := by
  letI := acg M; exact add_neg_cancel x

theorem add_zero' {A : RingData} (M : ModData A) (x : M.Carrier) : M.add x M.zero = x := by
  letI := acg M; exact add_zero x

theorem neg_mul' (A : RingData) (a b : A.Carrier) : A.mul (A.neg a) b = A.neg (A.mul a b) :=
  addf_neg (regMod A) (regMod A) (fun x => A.mul x b) (fun x y => A.right_distrib x y b) a

theorem ModHom.ext' {A : RingData} {M N : ModData A} (φ ψ : ModHom M N) (h : ∀ x, φ.fn x = ψ.fn x) :
    φ = ψ := by
  cases φ; cases ψ; congr 1; funext x; exact h x

end OMA.S_mo_266447
namespace OMA.S_mo_266447

theorem azumaya_sep (R : CommRingData) (A : RAlgebra R) (h : IsAzumaya A) :
    IsFGProjective (restrictMod A (regMod A.ring)) ∧ IsSeparable A := by
  obtain ⟨hfg, ⟨m, q, g, hg⟩, hsurj, hinj⟩ := h
  refine ⟨hfg, ?_⟩
  let t : A.ring.Carrier → R.Carrier := fun z =>
    finSum (regMod R.toRingData) m (fun j => (g j).fn (A.ring.mul (q j) z))
  have tadd : ∀ z w, t (A.ring.add z w) = R.add (t z) (t w) := by
    intro z w
    show finSum (regMod R.toRingData) m _ = (regMod R.toRingData).add _ _
    rw [← finSum_add]; congr 1; funext j; rw [A.ring.left_distrib, (g j).map_add]
  have tsmul : ∀ r z, t (A.ring.mul (A.algMap r) z) = R.mul r (t z) := by
    intro r z
    show finSum (regMod R.toRingData) m _ = (regMod R.toRingData).smul r (finSum _ _ _)
    rw [smul_finSum]
    congr 1; funext j
    rw [← A.ring.mul_assoc, ← A.map_central, A.ring.mul_assoc]; exact (g j).map_smul r _
  have t1 : t A.ring.one = R.one := by
    show finSum (regMod R.toRingData) m _ = _
    simp only [A.ring.mul_one]; exact hg
  let α : ModHom (restrictMod A (regMod A.ring)) (restrictMod A (regMod A.ring)) :=
    { fn := fun z => A.algMap (t z)
      map_add := fun z w => by
        show A.algMap (t (A.ring.add z w)) = A.ring.add _ _
        rw [tadd, A.map_add]
      map_smul := fun r z => by
        show A.algMap (t (A.ring.mul (A.algMap r) z)) = A.ring.mul (A.algMap r) (A.algMap (t z))
        rw [tsmul, A.map_mul] }
  obtain ⟨s, u, v, huv⟩ := hsurj α
  refine ⟨s, u, v, ?_, ?_⟩
  · have h1 := huv A.ring.one
    simp only [A.ring.mul_one] at h1
    rw [h1]; show A.algMap (t A.ring.one) = _; rw [t1, A.map_one]
  · intro N B a
    have key := hinj (s + s) (Fin.append (fun k => A.ring.mul a (u k)) (fun k => A.ring.neg (u k)))
      (Fin.append v (fun k => A.ring.mul (v k) a)) ?_ N B
    · rw [finSum_append] at key
      simp only [Fin.append_left, Fin.append_right] at key
      have hneg : ∀ k, B.fn (A.ring.neg (u k)) (A.ring.mul (v k) a) =
          N.neg (B.fn (u k) (A.ring.mul (v k) a)) := fun k =>
        addf_neg (regMod A.ring) N (fun p => B.fn p (A.ring.mul (v k) a))
          (fun p p' => B.map_add_left p p' _) (u k)
      simp only [hneg, finSum_neg] at key
      exact eq_of_add_neg N _ _ key
    · intro z
      rw [finSum_append]
      simp only [Fin.append_left, Fin.append_right]
      have e1 : ∀ k, A.ring.mul (A.ring.mul (A.ring.mul a (u k)) z) (v k) =
          (regMod A.ring).smul a (A.ring.mul (A.ring.mul (u k) z) (v k)) := by
        intro k; show _ = A.ring.mul a _; rw [A.ring.mul_assoc, A.ring.mul_assoc, A.ring.mul_assoc]
      have e2 : ∀ k, A.ring.mul (A.ring.mul (A.ring.neg (u k)) z) (A.ring.mul (v k) a) =
          A.ring.neg (A.ring.mul (A.ring.mul (A.ring.mul (u k) z) (v k)) a) := by
        intro k; rw [neg_mul', neg_mul', ← A.ring.mul_assoc (A.ring.mul (u k) z) (v k) a]
      simp only [e1, e2]
      rw [← smul_finSum, finSum_neg (regMod A.ring),
        ← addf_finSum (regMod A.ring) (regMod A.ring) (fun w => A.ring.mul w a)
          (fun w w' => A.ring.right_distrib w w' a), huv z]
      show A.ring.add (A.ring.mul a (A.algMap (t z))) (A.ring.neg (A.ring.mul (A.algMap (t z)) a)) = _
      rw [← A.map_central]; exact add_neg_self' (regMod A.ring) _

end OMA.S_mo_266447
namespace OMA.S_mo_266447

theorem fg_of_double {B : RingData} (M : ModData B) (n m : Nat) (u : Fin n → Fin m → M.Carrier)
    (lam : Fin n → Fin m → ModHom M (regMod B))
    (h : ∀ x, finSum M n (fun i => finSum M m (fun j => M.smul ((lam i j).fn x) (u i j))) = x) :
    IsFGProjective M :=
  ⟨n * m, fun k => u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2,
    fun k => lam (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2,
    fun x => (finSum_prod M n m (fun i j => M.smul ((lam i j).fn x) (u i j))).trans (h x)⟩

theorem fg_restrict (R : CommRingData) (A : RAlgebra R)
    (hA : IsFGProjective (restrictMod A (regMod A.ring))) (M : ModData A.ring)
    (hM : IsFGProjective M) : IsFGProjective (restrictMod A M) := by
  obtain ⟨n, u, lam, hu⟩ := hM
  obtain ⟨m, w, mu, hw⟩ := hA
  refine fg_of_double (restrictMod A M) n m (fun i j => M.smul (w j) (u i))
    (fun i j => { fn := fun x => (mu j).fn ((lam i).fn x)
                  map_add := fun x y => by
                    show (mu j).fn ((lam i).fn (M.add x y)) = R.add _ _
                    rw [(lam i).map_add, (mu j).map_add]
                  map_smul := fun r x => by
                    show (mu j).fn ((lam i).fn (M.smul (A.algMap r) x)) = R.mul r _
                    rw [(lam i).map_smul]; exact (mu j).map_smul r _ }) ?_
  intro x
  rw [finSum_restrict]
  conv_rhs => rw [← hu x]
  congr 1; funext i
  rw [finSum_restrict]
  show finSum M m (fun j => M.smul (A.algMap ((mu j).fn ((lam i).fn x))) (M.smul (w j) (u i))) = _
  simp only [← M.mul_smul]
  rw [← finSum_smul]
  congr 1
  have := hw ((lam i).fn x)
  rw [finSum_restrict] at this
  exact this

theorem fg_of_restrict (R : CommRingData) (A : RAlgebra R) (hS : IsSeparable A)
    (M : ModData A.ring) (hM : IsFGProjective (restrictMod A M)) : IsFGProjective M := by
  obtain ⟨n, u, nu, hu⟩ := hM
  obtain ⟨r, x, y, hxy, hsep⟩ := hS
  let lam : Fin n → ModHom M (regMod A.ring) := fun i =>
    { fn := fun z => finSum (regMod A.ring) r
        (fun k => A.ring.mul (x k) (A.algMap ((nu i).fn (M.smul (y k) z))))
      map_add := fun z z' => by
        rw [← finSum_add]; congr 1; funext k
        rw [M.smul_add]
        show A.ring.mul (x k) (A.algMap ((nu i).fn ((restrictMod A M).add _ _))) = _
        rw [(nu i).map_add, A.map_add, A.ring.left_distrib]
      map_smul := fun a z => by
        let B : RBilinear A (restrictMod A (regMod A.ring)) :=
          { fn := fun p q => A.ring.mul p (A.algMap ((nu i).fn (M.smul q z)))
            map_add_left := fun p p' q => A.ring.right_distrib _ _ _
            map_add_right := fun p q q' => by
              show A.ring.mul p (A.algMap ((nu i).fn (M.smul (A.ring.add q q') z))) = _
              rw [M.add_smul]
              show A.ring.mul p (A.algMap ((nu i).fn ((restrictMod A M).add _ _))) = _
              rw [(nu i).map_add, A.map_add, A.ring.left_distrib]
            map_smul_left := fun r p q => A.ring.mul_assoc _ _ _
            map_smul_right := fun r p q => by
              show A.ring.mul p (A.algMap ((nu i).fn (M.smul (A.ring.mul (A.algMap r) q) z))) =
                A.ring.mul (A.algMap r) (A.ring.mul p (A.algMap ((nu i).fn (M.smul q z))))
              rw [M.mul_smul]
              have := (nu i).map_smul r (M.smul q z)
              change (nu i).fn (M.smul (A.algMap r) (M.smul q z)) = R.mul r _ at this
              rw [this, A.map_mul, ← A.ring.mul_assoc, ← A.map_central r p, A.ring.mul_assoc] }
        have hs := hsep _ B a
        rw [finSum_restrict, finSum_restrict] at hs
        show _ = A.ring.mul a (finSum (regMod A.ring) r _)
        have e : A.ring.mul a (finSum (regMod A.ring) r
            (fun k => A.ring.mul (x k) (A.algMap ((nu i).fn (M.smul (y k) z))))) =
            (regMod A.ring).smul a (finSum (regMod A.ring) r
            (fun k => A.ring.mul (x k) (A.algMap ((nu i).fn (M.smul (y k) z))))) := rfl
        rw [e, smul_finSum]
        refine Eq.trans ?_ (Eq.trans hs.symm ?_)
        · congr 1; funext k; show _ = A.ring.mul (x k) (A.algMap ((nu i).fn (M.smul _ z)))
          rw [M.mul_smul]
        · congr 1; funext k; show A.ring.mul (A.ring.mul a (x k)) _ = _
          rw [A.ring.mul_assoc] }
  refine ⟨n, u, lam, fun z => ?_⟩
  show finSum M n (fun i => M.smul (finSum (regMod A.ring) r
    (fun k => A.ring.mul (x k) (A.algMap ((nu i).fn (M.smul (y k) z))))) (u i)) = z
  simp only [finSum_smul, M.mul_smul]
  rw [finSum_comm]
  simp only [← smul_finSum]
  have h2 : ∀ k, finSum M n (fun i => M.smul (A.algMap ((nu i).fn (M.smul (y k) z))) (u i)) =
      M.smul (y k) z := by
    intro k; have := hu (M.smul (y k) z); rw [finSum_restrict] at this; exact this
  simp only [h2, ← M.mul_smul]
  rw [← finSum_smul, hxy, M.one_smul]

theorem fg_iff (R : CommRingData) (A : RAlgebra R)
    (hA : IsFGProjective (restrictMod A (regMod A.ring))) (hS : IsSeparable A)
    (M : ModData A.ring) : IsFGProjective M ↔ IsFGProjective (restrictMod A M) :=
  ⟨fg_restrict R A hA M, fg_of_restrict R A hS M⟩

end OMA.S_mo_266447
namespace OMA.S_mo_266447

theorem smul_central {R : CommRingData} (A : RAlgebra R) (Mo : ModData A.ring) (p : A.ring.Carrier)
    (r : R.Carrier) (v : Mo.Carrier) :
    Mo.smul p (Mo.smul (A.algMap r) v) = Mo.smul (A.algMap r) (Mo.smul p v) := by
  rw [← Mo.mul_smul, ← Mo.mul_smul, A.map_central]

theorem qi_iff (R : CommRingData) (A : RAlgebra R) (M N : ChainComplex A.ring) (f : ChainMap M N) :
    IsQuasiIso f ↔ IsQuasiIso (restrictChainMap A f) := Iff.rfl

theorem bdd_iff (R : CommRingData) (A : RAlgebra R)
    (hA : IsFGProjective (restrictMod A (regMod A.ring))) (hS : IsSeparable A)
    (P : ChainComplex A.ring) : IsBoundedFGProj P ↔ IsBoundedFGProj (restrictComplex A P) :=
  ⟨fun ⟨hb, hf⟩ => ⟨hb, fun n => fg_restrict R A hA _ (hf n)⟩,
   fun ⟨hb, hf⟩ => ⟨hb, fun n => fg_of_restrict R A hS _ (hf n)⟩⟩

theorem retract (R : CommRingData) (A : RAlgebra R) (hS : IsSeparable A) (M : ChainComplex A.ring) :
    ∃ (η : ChainMap M (homComplex A (restrictComplex A M)))
      (ρ : ChainMap (homComplex A (restrictComplex A M)) M),
      ∀ (n : Int) (x : (M.obj n).Carrier), (ρ.f n).fn ((η.f n).fn x) = x := by
  obtain ⟨r, x, y, hxy, hsep⟩ := hS
  let η : ChainMap M (homComplex A (restrictComplex A M)) :=
    { f := fun n =>
        { fn := fun xx =>
            { fn := fun b => (M.obj n).smul b xx
              map_add := fun b b' => (M.obj n).add_smul b b' xx
              map_smul := fun r b => (M.obj n).mul_smul _ _ _ }
          map_add := fun xx xx' => ModHom.ext' _ _ (fun b => (M.obj n).smul_add b xx xx')
          map_smul := fun a xx => ModHom.ext' _ _ (fun b => ((M.obj n).mul_smul b a xx).symm) }
      comm := fun n xx => ModHom.ext' _ _ (fun b => (M.d n).map_smul b xx) }
  let ρ : ChainMap (homComplex A (restrictComplex A M)) M :=
    { f := fun n =>
        { fn := fun φ => finSum (M.obj n) r (fun k => (M.obj n).smul (x k) (φ.fn (y k)))
          map_add := fun φ ψ => by
            rw [← finSum_add]; congr 1; funext k; exact (M.obj n).smul_add _ _ _
          map_smul := fun a φ => by
            let B : RBilinear A (restrictMod A (M.obj n)) :=
              { fn := fun p q => (M.obj n).smul p (φ.fn q)
                map_add_left := fun p p' q => (M.obj n).add_smul _ _ _
                map_add_right := fun p q q' => by
                  show (M.obj n).smul p (φ.fn (A.ring.add q q')) = _
                  rw [φ.map_add]; exact (M.obj n).smul_add _ _ _
                map_smul_left := fun r p q => (M.obj n).mul_smul _ _ _
                map_smul_right := fun r p q => by
                  show (M.obj n).smul p (φ.fn (A.ring.mul (A.algMap r) q)) =
                    (M.obj n).smul (A.algMap r) ((M.obj n).smul p (φ.fn q))
                  rw [φ.map_smul]
                  exact smul_central A (M.obj n) p r _ }
            have hs := hsep _ B a
            rw [finSum_restrict, finSum_restrict] at hs
            show _ = (M.obj n).smul a (finSum (M.obj n) r _)
            rw [smul_finSum]
            refine Eq.trans ?_ (Eq.trans hs.symm ?_)
            · rfl
            · congr 1; funext k; exact (M.obj n).mul_smul _ _ _ }
      comm := fun n φ => by
        show (M.d n).fn (finSum (M.obj n) r _) = _
        rw [addf_finSum (M.obj n) (M.obj (n - 1)) (M.d n).fn (M.d n).map_add]
        congr 1; funext k; exact (M.d n).map_smul _ _ }
  refine ⟨η, ρ, fun n xx => ?_⟩
  show finSum (M.obj n) r (fun k => (M.obj n).smul (x k) ((M.obj n).smul (y k) xx)) = xx
  simp only [← (M.obj n).mul_smul]
  rw [← finSum_smul, hxy, (M.obj n).one_smul]

end OMA.S_mo_266447
namespace OMA.S_mo_266447

def mkHom {R : CommRingData} (A : RAlgebra R) {m : Nat}
    (mu : Fin m → ModHom (restrictMod A (regMod A.ring)) (regMod R.toRingData))
    (P : ModData R.toRingData) (v : Fin m → P.Carrier) :
    ModHom (restrictMod A (regMod A.ring)) P where
  fn := fun a => finSum P m (fun j => P.smul ((mu j).fn a) (v j))
  map_add := fun a b => by
    rw [← finSum_add]; congr 1; funext j
    rw [(mu j).map_add]; exact P.add_smul _ _ _
  map_smul := fun r a => by
    show _ = P.smul r (finSum P m _)
    rw [smul_finSum]; congr 1; funext j
    rw [(mu j).map_smul]; exact P.mul_smul _ _ _

theorem expand {R : CommRingData} (A : RAlgebra R) {m : Nat} (w : Fin m → A.ring.Carrier)
    (mu : Fin m → ModHom (restrictMod A (regMod A.ring)) (regMod R.toRingData))
    (hw : ∀ a, finSum (restrictMod A (regMod A.ring)) m
      (fun j => (restrictMod A (regMod A.ring)).smul ((mu j).fn a) (w j)) = a)
    (P : ModData R.toRingData) (φ : ModHom (restrictMod A (regMod A.ring)) P) (a : A.ring.Carrier) :
    φ.fn a = finSum P m (fun j => P.smul ((mu j).fn a) (φ.fn (w j))) := by
  conv_lhs => rw [← hw a]
  rw [addf_finSum _ P φ.fn φ.map_add]
  congr 1; funext j; exact φ.map_smul _ _

theorem cast_fn_hom {R : CommRingData} (A : RAlgebra R) (C : ChainComplex R.toRingData) {k n : Int}
    (e : k = n)
    (h1 : ((homComplex A C).obj k).Carrier = ((homComplex A C).obj n).Carrier)
    (h2 : (C.obj k).Carrier = (C.obj n).Carrier)
    (φ : ModHom (restrictMod A (regMod A.ring)) (C.obj k)) (b : A.ring.Carrier) :
    (cast h1 φ : ModHom (restrictMod A (regMod A.ring)) (C.obj n)).fn b = cast h2 (φ.fn b) := by
  subst e; rfl

theorem cast_finSum_smul {B : RingData} (F : Int → ModData B) {k n : Int} (e : k = n)
    (h : (F k).Carrier = (F n).Carrier) (m : Nat) (c : Fin m → B.Carrier) (v : Fin m → (F k).Carrier) :
    cast h (finSum (F k) m (fun j => (F k).smul (c j) (v j))) =
      finSum (F n) m (fun j => (F n).smul (c j) (cast h (v j))) := by
  subst e; rfl

theorem finSum_smul_sub {B : RingData} (P : ModData B) (m : Nat) (c : Fin m → B.Carrier)
    (u v : Fin m → P.Carrier) :
    finSum P m (fun j => P.smul (c j) (P.add (u j) (P.neg (v j)))) =
      P.add (finSum P m (fun j => P.smul (c j) (u j))) (P.neg (finSum P m (fun j => P.smul (c j) (v j)))) := by
  have : ∀ j, P.smul (c j) (P.add (u j) (P.neg (v j))) =
      P.add (P.smul (c j) (u j)) (P.neg (P.smul (c j) (v j))) := by
    intro j; rw [P.smul_add, addf_neg P P (P.smul (c j)) (P.smul_add (c j))]
  simp only [this]
  rw [finSum_add, finSum_neg]

theorem hom_qi (R : CommRingData) (A : RAlgebra R)
    (hA : IsFGProjective (restrictMod A (regMod A.ring)))
    (Q N : ChainComplex R.toRingData) (g : ChainMap Q N) (hq : IsQuasiIso g) :
    IsQuasiIso (homChainMap A g) := by
  obtain ⟨m, w, mu, hw⟩ := hA
  intro n
  obtain ⟨hs, hi⟩ := hq n
  have e1 : n + 1 - 1 = n := Int.add_sub_cancel n 1
  constructor
  · intro z hz
    have hz' : ∀ b, (N.d n).fn (z.fn b) = (N.obj (n - 1)).zero := fun b =>
      congrArg (fun φ : ModHom (restrictMod A (regMod A.ring)) (N.obj (n - 1)) => φ.fn b) hz
    choose xs bs hxs hbs using fun j => hs (z.fn (w j)) (hz' (w j))
    refine ⟨mkHom A mu (Q.obj n) xs, mkHom A mu (N.obj (n + 1)) bs, ?_, ?_⟩
    · apply ModHom.ext'; intro a
      show (Q.d n).fn (finSum (Q.obj n) m _) = (Q.obj (n - 1)).zero
      rw [addf_finSum _ _ (Q.d n).fn (Q.d n).map_add]
      simp only [(Q.d n).map_smul, hxs, smul_zero']
      exact finSum_zero _ _
    · apply ModHom.ext'; intro a
      refine Eq.trans ?_ (cast_fn_hom A N e1 _ (by rw [e1]) _ a).symm
      show (N.obj n).add ((g.f n).fn (finSum (Q.obj n) m _)) ((N.obj n).neg (z.fn a)) =
        cast _ ((N.d (n + 1)).fn (finSum (N.obj (n + 1)) m _))
      rw [addf_finSum _ _ (N.d (n + 1)).fn (N.d (n + 1)).map_add]
      simp only [(N.d (n + 1)).map_smul]
      rw [cast_finSum_smul N.obj e1]
      simp only [← hbs]
      rw [finSum_smul_sub, addf_finSum _ _ (g.f n).fn (g.f n).map_add, expand A w mu hw _ z a]
      simp only [(g.f n).map_smul]
  · intro X Bb hX hXB
    have hX' : ∀ b, (Q.d n).fn (X.fn b) = (Q.obj (n - 1)).zero := fun b =>
      congrArg (fun φ : ModHom (restrictMod A (regMod A.ring)) (Q.obj (n - 1)) => φ.fn b) hX
    have hXB' : ∀ b, (g.f n).fn (X.fn b) = cast (by rw [e1]) ((N.d (n + 1)).fn (Bb.fn b)) := by
      intro b
      have := congrArg (fun φ : ModHom (restrictMod A (regMod A.ring)) (N.obj n) => φ.fn b) hXB
      exact this.trans (cast_fn_hom A N e1 _ (by rw [e1]) _ b)
    choose cs hcs using fun j => hi (X.fn (w j)) (Bb.fn (w j)) (hX' (w j)) (hXB' (w j))
    refine ⟨mkHom A mu (Q.obj (n + 1)) cs, ?_⟩
    apply ModHom.ext'; intro a
    refine Eq.trans ?_ (cast_fn_hom A Q e1 _ (by rw [e1]) _ a).symm
    show X.fn a = cast _ ((Q.d (n + 1)).fn (finSum (Q.obj (n + 1)) m _))
    rw [addf_finSum _ _ (Q.d (n + 1)).fn (Q.d (n + 1)).map_add]
    simp only [(Q.d (n + 1)).map_smul]
    rw [cast_finSum_smul Q.obj e1]
    simp only [← hcs]
    exact expand A w mu hw _ X a

theorem finSum_fn {R : CommRingData} (A : RAlgebra R) (P : ModData R.toRingData) (n : Nat)
    (F : Fin n → (homMod A P).Carrier) (a : A.ring.Carrier) :
    (finSum (homMod A P) n F).fn a = finSum P n (fun i => (F i).fn a) := by
  induction n with
  | zero => rfl
  | succ k ih => show P.add _ _ = P.add _ _; rw [ih]

theorem hom_fg_R {R : CommRingData} (A : RAlgebra R)
    (hA : IsFGProjective (restrictMod A (regMod A.ring))) (P : ModData R.toRingData)
    (hP : IsFGProjective P) : IsFGProjective (restrictMod A (homMod A P)) := by
  obtain ⟨m, w, mu, hw⟩ := hA
  obtain ⟨p, e, nu, he⟩ := hP
  refine fg_of_double (restrictMod A (homMod A P)) m p
    (fun j i => ({ fn := fun a => P.smul ((mu j).fn a) (e i)
                   map_add := fun a b => by rw [(mu j).map_add]; exact P.add_smul _ _ _
                   map_smul := fun r a => by rw [(mu j).map_smul]; exact P.mul_smul _ _ _ } :
                   ModHom (restrictMod A (regMod A.ring)) P))
    (fun j i => { fn := fun φ => (nu i).fn (φ.fn (w j))
                  map_add := fun φ ψ => (nu i).map_add _ _
                  map_smul := fun r φ => by
                    show (nu i).fn (φ.fn (A.ring.mul (w j) (A.algMap r))) = R.mul r _
                    rw [← A.map_central]
                    exact (congrArg (nu i).fn (φ.map_smul r (w j))).trans ((nu i).map_smul _ _) }) ?_
  intro φ
  apply ModHom.ext'; intro a
  rw [finSum_restrict, finSum_fn]
  simp only [finSum_restrict, finSum_fn]
  show finSum P m (fun j => finSum P p (fun i =>
    P.smul ((mu j).fn (A.ring.mul a (A.algMap ((nu i).fn (φ.fn (w j)))))) (e i))) = φ.fn a
  have h1 : ∀ j i, P.smul ((mu j).fn (A.ring.mul a (A.algMap ((nu i).fn (φ.fn (w j)))))) (e i) =
      P.smul ((mu j).fn a) (P.smul ((nu i).fn (φ.fn (w j))) (e i)) := by
    intro j i
    rw [← A.map_central]
    rw [(mu j).map_smul, ← P.mul_smul]
    show P.smul (R.mul _ _) _ = _
    rw [R.mul_comm]
  simp only [h1, ← smul_finSum, he]
  exact (expand A w mu hw P φ a).symm

theorem hom_bdd (R : CommRingData) (A : RAlgebra R)
    (hA : IsFGProjective (restrictMod A (regMod A.ring))) (hS : IsSeparable A)
    (Q : ChainComplex R.toRingData) (hQ : IsBoundedFGProj Q) : IsBoundedFGProj (homComplex A Q) := by
  obtain ⟨⟨a, b, hab⟩, hf⟩ := hQ
  exact ⟨⟨a, b, fun n hn φ => ModHom.ext' _ _ (fun c => hab n hn (φ.fn c))⟩,
    fun n => fg_of_restrict R A hS _ (hom_fg_R A hA _ (hf n))⟩

end OMA.S_mo_266447
namespace OMA.S_mo_266447

theorem ds_finSum_val {B : RingData} (I : Type) (F : I → ChainComplex B) (k : Int) (n : Nat)
    (v : Fin n → ((directSumComplex I F).obj k).Carrier) (i : I) :
    (finSum ((directSumComplex I F).obj k) n v).val i = finSum ((F i).obj k) n (fun j => (v j).val i) := by
  induction n with
  | zero => rfl
  | succ k ih => show ((F i).obj _).add _ _ = ((F i).obj _).add _ _; rw [ih]

theorem common_support {B : RingData} (I : Type) (F : I → ChainComplex B) (k : Int) (m : Nat)
    (v : Fin m → ((directSumComplex I F).obj k).Carrier) :
    ∃ S : List I, ∀ i, i ∉ S → ∀ j, (v j).val i = ((F i).obj k).zero := by
  choose S hS using fun j => (v j).property
  refine ⟨(List.finRange m).flatMap S, fun i hi j => hS j i (fun h => hi ?_)⟩
  exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, h⟩

theorem cast_val {B : RingData} (I : Type) (F : I → ChainComplex B) {k n : Int} (e : k = n)
    (h1 : ((directSumComplex I F).obj k).Carrier = ((directSumComplex I F).obj n).Carrier) (i : I)
    (h2 : ((F i).obj k).Carrier = ((F i).obj n).Carrier)
    (v : ((directSumComplex I F).obj k).Carrier) :
    (cast h1 v).val i = cast h2 (v.val i) := by
  subst e; rfl

theorem cast_val_fn {R : CommRingData} (A : RAlgebra R) (I : Type) (G : I → ChainComplex R.toRingData)
    {k n : Int} (e : k = n)
    (h1 : ((directSumComplex I (fun i => homComplex A (G i))).obj k).Carrier =
      ((directSumComplex I (fun i => homComplex A (G i))).obj n).Carrier) (i : I)
    (h2 : ((G i).obj k).Carrier = ((G i).obj n).Carrier)
    (v : ((directSumComplex I (fun i => homComplex A (G i))).obj k).Carrier) (b : A.ring.Carrier) :
    ((cast h1 v).val i : ModHom (restrictMod A (regMod A.ring)) ((G i).obj n)).fn b =
      cast h2 ((v.val i : ModHom (restrictMod A (regMod A.ring)) ((G i).obj k)).fn b) := by
  subst e; rfl

def avgHom {R : CommRingData} (A : RAlgebra R) {r : Nat} (x y : Fin r → A.ring.Carrier)
    (hsep : ∀ (N : ModData R.toRingData) (B : RBilinear A N) (a : A.ring.Carrier),
      finSum N r (fun k => B.fn (A.ring.mul a (x k)) (y k)) =
      finSum N r (fun k => B.fn (x k) (A.ring.mul (y k) a)))
    (Mo P : ModData A.ring) (φ : Mo.Carrier → P.Carrier)
    (hadd : ∀ u v, φ (Mo.add u v) = P.add (φ u) (φ v))
    (hR : ∀ c v, φ (Mo.smul (A.algMap c) v) = P.smul (A.algMap c) (φ v)) : ModHom Mo P where
  fn := fun v => finSum P r (fun k => P.smul (x k) (φ (Mo.smul (y k) v)))
  map_add := fun u v => by
    rw [← finSum_add]; congr 1; funext k; rw [Mo.smul_add, hadd, P.smul_add]
  map_smul := fun a v => by
    let B : RBilinear A (restrictMod A P) :=
      { fn := fun p q => P.smul p (φ (Mo.smul q v))
        map_add_left := fun p p' q => P.add_smul _ _ _
        map_add_right := fun p q q' => by
          show P.smul p (φ (Mo.smul (A.ring.add q q') v)) = _
          rw [Mo.add_smul, hadd]; exact P.smul_add _ _ _
        map_smul_left := fun c p q => P.mul_smul _ _ _
        map_smul_right := fun c p q => by
          show P.smul p (φ (Mo.smul (A.ring.mul (A.algMap c) q) v)) =
            P.smul (A.algMap c) (P.smul p (φ (Mo.smul q v)))
          rw [Mo.mul_smul, hR]
          exact smul_central A P p c _ }
    have hs := hsep _ B a
    rw [finSum_restrict, finSum_restrict] at hs
    show _ = P.smul a (finSum P r _)
    rw [smul_finSum]
    refine Eq.trans ?_ (Eq.trans hs.symm ?_)
    · congr 1; funext k; show _ = P.smul (x k) (φ (Mo.smul _ v)); rw [Mo.mul_smul]
    · congr 1; funext k; exact P.mul_smul _ _ _

theorem compact_fwd (R : CommRingData) (A : RAlgebra R)
    (hA : IsFGProjective (restrictMod A (regMod A.ring))) (M : ChainComplex A.ring)
    (hM : IsCompactInK M) : IsCompactInK (restrictComplex A M) := by
  obtain ⟨m, w, mu, hw⟩ := hA
  intro I G f
  let F' : I → ChainComplex A.ring := fun i => homComplex A (G i)
  let DS : Int → ModData R.toRingData := fun n => (directSumComplex I G).obj n
  let fN : ∀ n, (M.obj n).Carrier → (DS n).Carrier := fun n => (f.f n).fn
  have fadd : ∀ n x y, fN n ((M.obj n).add x y) = (DS n).add (fN n x) (fN n y) :=
    fun n x y => (f.f n).map_add x y
  have fsmul : ∀ n r x, fN n ((M.obj n).smul (A.algMap r) x) = (DS n).smul r (fN n x) :=
    fun n r x => (f.f n).map_smul r x
  have fexp : ∀ n x b i, (fN n ((M.obj n).smul b x)).val i = finSum ((G i).obj n) m
      (fun j => ((G i).obj n).smul ((mu j).fn b) ((fN n ((M.obj n).smul (w j) x)).val i)) := by
    intro n x b i
    have hb : finSum (regMod A.ring) m (fun j => A.ring.mul (A.algMap ((mu j).fn b)) (w j)) = b := by
      have := hw b; rw [finSum_restrict] at this; exact this
    conv_lhs => rw [← hb]
    rw [finSum_smul]
    simp only [(M.obj n).mul_smul]
    rw [addf_finSum (M.obj n) (DS n) (fN n) (fadd n), ds_finSum_val]
    simp only [fsmul]
    rfl
  let hb : ∀ n (x : (M.obj n).Carrier) (i : I), ModHom (restrictMod A (regMod A.ring)) ((G i).obj n) :=
    fun n x i =>
    { fn := fun b => (fN n ((M.obj n).smul b x)).val i
      map_add := fun b b' => by
        show (fN n ((M.obj n).smul (A.ring.add b b') x)).val i = _
        rw [(M.obj n).add_smul, fadd]; rfl
      map_smul := fun r b => by
        show (fN n ((M.obj n).smul (A.ring.mul (A.algMap r) b) x)).val i = _
        rw [(M.obj n).mul_smul, fsmul]; rfl }
  have hb_zero : ∀ n x i, (∀ j, (fN n ((M.obj n).smul (w j) x)).val i = ((G i).obj n).zero) →
      hb n x i = (homMod A ((G i).obj n)).zero := by
    intro n x i h
    apply ModHom.ext'; intro b
    show (fN n ((M.obj n).smul b x)).val i = ((G i).obj n).zero
    rw [fexp]; simp only [h, smul_zero']; exact finSum_zero _ _
  let fb : ChainMap M (directSumComplex I F') :=
    { f := fun n =>
        { fn := fun x => ⟨fun i => hb n x i, by
              obtain ⟨S, hS⟩ := common_support I G n m (fun j => fN n ((M.obj n).smul (w j) x))
              exact ⟨S, fun i hi => hb_zero n x i (hS i hi)⟩⟩
          map_add := fun x y => Subtype.ext (funext fun i => ModHom.ext' _ _ (fun b => by
              show (fN n ((M.obj n).smul b ((M.obj n).add x y))).val i = ((G i).obj n).add _ _
              rw [(M.obj n).smul_add, fadd]; rfl))
          map_smul := fun a x => Subtype.ext (funext fun i => ModHom.ext' _ _ (fun b => by
              show (fN n ((M.obj n).smul b ((M.obj n).smul a x))).val i =
                (fN n ((M.obj n).smul (A.ring.mul b a) x)).val i
              rw [(M.obj n).mul_smul])) }
      comm := fun n x => Subtype.ext (funext fun i => ModHom.ext' _ _ (fun b => by
          show ((G i).d n).fn ((fN n ((M.obj n).smul b x)).val i) =
            (fN (n - 1) ((M.obj (n - 1)).smul b ((M.d n).fn x))).val i
          rw [← (M.d n).map_smul]
          exact congrArg (fun v : ((directSumComplex I G).obj (n - 1)).Carrier => v.val i)
            (f.comm n ((M.obj n).smul b x)))) }
  obtain ⟨S, gb, hgbS, ⟨H⟩⟩ := hM I F' fb
  let ev : ∀ n (v : ((directSumComplex I F').obj n).Carrier) (i : I), ((G i).obj n).Carrier :=
    fun n v i => (v.val i : ModHom (restrictMod A (regMod A.ring)) ((G i).obj n)).fn A.ring.one
  have ev_add : ∀ n u v i, ev n (((directSumComplex I F').obj n).add u v) i =
      ((G i).obj n).add (ev n u i) (ev n v i) := fun _ _ _ _ => rfl
  have ev_smul : ∀ n (v : ((directSumComplex I F').obj n).Carrier) r i,
      ev n (((directSumComplex I F').obj n).smul (A.algMap r) v) i = ((G i).obj n).smul r (ev n v i) := by
    intro n v r i
    show (v.val i : ModHom (restrictMod A (regMod A.ring)) ((G i).obj n)).fn
      (A.ring.mul A.ring.one (A.algMap r)) = _
    rw [← A.map_central]
    exact (v.val i : ModHom (restrictMod A (regMod A.ring)) ((G i).obj n)).map_smul r A.ring.one
  have ev_supp : ∀ n (v : ((directSumComplex I F').obj n).Carrier),
      ∃ T : List I, ∀ i, i ∉ T → ev n v i = ((G i).obj n).zero := by
    intro n v
    obtain ⟨T, hT⟩ := v.property
    exact ⟨T, fun i hi => congrArg
      (fun φ : ModHom (restrictMod A (regMod A.ring)) ((G i).obj n) => φ.fn A.ring.one) (hT i hi)⟩
  let evd : ∀ n, ((directSumComplex I F').obj n).Carrier → ((directSumComplex I G).obj n).Carrier :=
    fun n v => ⟨fun i => ev n v i, ev_supp n v⟩
  let g : ChainMap (restrictComplex A M) (directSumComplex I G) :=
    { f := fun n =>
        { fn := fun x => evd n ((gb.f n).fn x)
          map_add := fun x y => Subtype.ext (funext fun i =>
            congrArg (fun v => ev n v i) ((gb.f n).map_add x y))
          map_smul := fun r x => Subtype.ext (funext fun i =>
            (congrArg (fun v => ev n v i) ((gb.f n).map_smul (A.algMap r) x)).trans
              (ev_smul n _ r i)) }
      comm := fun n x => Subtype.ext (funext fun i =>
          congrArg (fun v => ev (n - 1) v i) (gb.comm n x)) }
  let h : ∀ n, ModHom ((restrictComplex A M).obj n) ((directSumComplex I G).obj (n + 1)) := fun n =>
    { fn := fun x => evd (n + 1) ((H.h n).fn x)
      map_add := fun x y => Subtype.ext (funext fun i =>
        congrArg (fun v => ev (n + 1) v i) ((H.h n).map_add x y))
      map_smul := fun r x => Subtype.ext (funext fun i =>
        (congrArg (fun v => ev (n + 1) v i) ((H.h n).map_smul (A.algMap r) x)).trans
          (ev_smul (n + 1) _ r i)) }
  refine ⟨S, g, ?_, ⟨⟨h, ?_⟩⟩⟩
  · intro n x i hi
    exact congrArg (fun φ : ModHom (restrictMod A (regMod A.ring)) ((G i).obj n) => φ.fn A.ring.one)
      (hgbS n x i hi)
  · intro n x
    apply Subtype.ext; funext i
    have e1 : n + 1 - 1 = n := Int.add_sub_cancel n 1
    have e2 : n - 1 + 1 = n := Int.sub_add_cancel n 1
    have hh := congrArg (fun v : ((directSumComplex I F').obj n).Carrier => ev n v i) (H.homotopy n x)
    have l1 : ev n (((directSumComplex I F').obj n).add ((fb.f n).fn x)
        (((directSumComplex I F').obj n).neg ((gb.f n).fn x))) i =
        ((G i).obj n).add ((fN n x).val i) (((G i).obj n).neg (ev n ((gb.f n).fn x) i)) := by
      exact congrArg (fun t : (M.obj n).Carrier => ((G i).obj n).add ((fN n t).val i)
        (((G i).obj n).neg (ev n ((gb.f n).fn x) i))) ((M.obj n).one_smul x)
    rw [l1] at hh
    refine hh.trans ?_
    refine Eq.trans (congrArg₂ ((G i).obj n).add
      (cast_val_fn A I G e1 _ i (by rw [e1]) _ A.ring.one)
      (cast_val_fn A I G e2 _ i (by rw [e2]) _ A.ring.one)) ?_
    exact (congrArg₂ ((G i).obj n).add
      (cast_val I G e1 (by rw [e1]) i (by rw [e1]) (((directSumComplex I G).d (n + 1)).fn ((h n).fn x)))
      (cast_val I G e2 (by rw [e2]) i (by rw [e2])
        ((h (n - 1)).fn (((restrictComplex A M).d n).fn x)))).symm

end OMA.S_mo_266447
namespace OMA.S_mo_266447

theorem compact_bwd (R : CommRingData) (A : RAlgebra R) (hS : IsSeparable A) (M : ChainComplex A.ring)
    (hM : IsCompactInK (restrictComplex A M)) : IsCompactInK M := by
  obtain ⟨r, x, y, hxy, hsep⟩ := hS
  intro I F f
  let G : I → ChainComplex R.toRingData := fun i => restrictComplex A (F i)
  let f' : ChainMap (restrictComplex A M) (directSumComplex I G) :=
    { f := fun n => { fn := (f.f n).fn, map_add := (f.f n).map_add,
                      map_smul := fun c v => (f.f n).map_smul (A.algMap c) v }
      comm := f.comm }
  obtain ⟨S, g', hg'S, ⟨H'⟩⟩ := hM I G f'
  let gN : ∀ n, (M.obj n).Carrier → ((directSumComplex I F).obj (n)).Carrier := fun n => (g'.f n).fn
  have gadd : ∀ n u v, gN n ((M.obj n).add u v) = ((directSumComplex I F).obj (n)).add (gN n u) (gN n v) :=
    fun n u v => (g'.f n).map_add u v
  have gR : ∀ n c v, gN n ((M.obj n).smul (A.algMap c) v) = ((directSumComplex I F).obj (n)).smul (A.algMap c) (gN n v) :=
    fun n c v => (g'.f n).map_smul c v
  let hN : ∀ n, (M.obj n).Carrier → ((directSumComplex I F).obj ((n + 1))).Carrier := fun n => (H'.h n).fn
  have hadd : ∀ n u v, hN n ((M.obj n).add u v) = ((directSumComplex I F).obj ((n + 1))).add (hN n u) (hN n v) :=
    fun n u v => (H'.h n).map_add u v
  have hR : ∀ n c v, hN n ((M.obj n).smul (A.algMap c) v) =
      ((directSumComplex I F).obj ((n + 1))).smul (A.algMap c) (hN n v) :=
    fun n c v => (H'.h n).map_smul c v
  let dF : ∀ n, ((directSumComplex I F).obj (n)).Carrier → ((directSumComplex I F).obj ((n - 1))).Carrier := fun n => ((directSumComplex I F).d n).fn
  have dadd : ∀ n u v, dF n (((directSumComplex I F).obj (n)).add u v) = ((directSumComplex I F).obj ((n - 1))).add (dF n u) (dF n v) :=
    fun n => ((directSumComplex I F).d n).map_add
  have dsmul : ∀ n a u, dF n (((directSumComplex I F).obj (n)).smul a u) = ((directSumComplex I F).obj ((n - 1))).smul a (dF n u) :=
    fun n => ((directSumComplex I F).d n).map_smul
  have gcomm : ∀ n v, dF n (gN n v) = gN (n - 1) ((M.d n).fn v) := g'.comm
  have hom : ∀ n v, ((directSumComplex I F).obj (n)).add ((f.f n).fn v) (((directSumComplex I F).obj (n)).neg (gN n v)) =
      ((directSumComplex I F).obj (n)).add (cast (by rw [Int.add_sub_cancel]) (dF (n + 1) (hN n v)))
        (cast (by rw [Int.sub_add_cancel]) (hN (n - 1) ((M.d n).fn v))) := H'.homotopy
  let gA : ∀ n, ModHom (M.obj n) ((directSumComplex I F).obj (n)) := fun n =>
    avgHom A x y hsep (M.obj n) ((directSumComplex I F).obj (n)) (gN n) (gadd n) (gR n)
  let hA' : ∀ n, ModHom (M.obj n) ((directSumComplex I F).obj ((n + 1))) := fun n =>
    avgHom A x y hsep (M.obj n) ((directSumComplex I F).obj ((n + 1))) (hN n) (hadd n) (hR n)
  have dfin : ∀ n (c : Fin r → A.ring.Carrier) (u : Fin r → ((directSumComplex I F).obj (n)).Carrier),
      dF n (finSum ((directSumComplex I F).obj (n)) r (fun k => ((directSumComplex I F).obj (n)).smul (c k) (u k))) =
        finSum ((directSumComplex I F).obj ((n - 1))) r (fun k => ((directSumComplex I F).obj ((n - 1))).smul (c k) (dF n (u k))) := by
    intro n c u; rw [addf_finSum ((directSumComplex I F).obj (n)) ((directSumComplex I F).obj ((n - 1))) (dF n) (dadd n)]; simp only [dsmul]
  let g : ChainMap M (directSumComplex I F) :=
    { f := gA
      comm := fun n v => by
        show dF n (finSum ((directSumComplex I F).obj (n)) r _) = finSum ((directSumComplex I F).obj ((n - 1))) r _
        rw [dfin]; congr 1; funext k; rw [gcomm, (M.d n).map_smul] }
  refine ⟨S, g, ?_, ⟨⟨hA', ?_⟩⟩⟩
  · intro n v i hi
    show (finSum ((directSumComplex I F).obj (n)) r _).val i = _
    refine (ds_finSum_val I F n r _ i).trans ?_
    have : ∀ k, ((((directSumComplex I F).obj (n)).smul (x k) (gN n ((M.obj n).smul (y k) v))).val i) = ((F i).obj n).zero :=
      fun k => (congrArg (((F i).obj n).smul (x k)) (hg'S n _ i hi)).trans (smul_zero' _ _)
    simp only [this]; exact finSum_zero _ _
  · intro n v
    have e1 : n + 1 - 1 = n := Int.add_sub_cancel n 1
    have e2 : n - 1 + 1 = n := Int.sub_add_cancel n 1
    show ((directSumComplex I F).obj (n)).add ((f.f n).fn v) (((directSumComplex I F).obj (n)).neg
        (finSum ((directSumComplex I F).obj (n)) r (fun k => ((directSumComplex I F).obj (n)).smul (x k) (gN n ((M.obj n).smul (y k) v))))) =
      ((directSumComplex I F).obj (n)).add (cast (by rw [e1]) (dF (n + 1) (finSum ((directSumComplex I F).obj ((n + 1))) r
          (fun k => ((directSumComplex I F).obj ((n + 1))).smul (x k) (hN n ((M.obj n).smul (y k) v))))))
        (cast (by rw [e2]) (finSum ((directSumComplex I F).obj ((n - 1 + 1))) r (fun k => ((directSumComplex I F).obj ((n - 1 + 1))).smul (x k)
          (hN (n - 1) ((M.obj (n - 1)).smul (y k) ((M.d n).fn v))))))
    rw [dfin, cast_finSum_smul (directSumComplex I F).obj e1, cast_finSum_smul (directSumComplex I F).obj e2, ← finSum_add]
    simp only [← ((directSumComplex I F).obj (n)).smul_add]
    have hk : ∀ k, ((directSumComplex I F).obj (n)).add (cast (by rw [e1]) (dF (n + 1) (hN n ((M.obj n).smul (y k) v))))
        (cast (by rw [e2]) (hN (n - 1) ((M.obj (n - 1)).smul (y k) ((M.d n).fn v)))) =
        ((directSumComplex I F).obj (n)).add ((f.f n).fn ((M.obj n).smul (y k) v)) (((directSumComplex I F).obj (n)).neg (gN n ((M.obj n).smul (y k) v))) := by
      intro k; rw [← (M.d n).map_smul]; exact (hom n _).symm
    simp only [hk]
    rw [finSum_smul_sub]
    congr 1
    simp only [(f.f n).map_smul, ← ((directSumComplex I F).obj (n)).mul_smul]
    rw [← finSum_smul, hxy, ((directSumComplex I F).obj (n)).one_smul]

theorem compact_iff (R : CommRingData) (A : RAlgebra R)
    (hA : IsFGProjective (restrictMod A (regMod A.ring))) (hS : IsSeparable A)
    (M : ChainComplex A.ring) : IsCompactInK M ↔ IsCompactInK (restrictComplex A M) :=
  ⟨compact_fwd R A hA M, compact_bwd R A hS M⟩

theorem OMA_sol_aux : type_of% @OMA.S_mo_266447.main :=
  ⟨fun R A h => azumaya_sep R A h,
   fun R A hA hS M => fg_iff R A hA hS M,
   fun R A hA hS => ⟨fun M N f => qi_iff R A M N f, fun P => bdd_iff R A hA hS P,
     fun M => retract R A hS M, fun Q N g hg => hom_qi R A hA Q N g hg,
     fun Q hQ => hom_bdd R A hA hS Q hQ⟩,
   fun R A hA hS M => compact_iff R A hA hS M⟩

end OMA.S_mo_266447

theorem OMA.solution : type_of% @OMA.S_mo_266447.main := OMA.S_mo_266447.OMA_sol_aux

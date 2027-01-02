import OMAStatements.S_mo_365980_c2
open OMA.S_mo_365980_c2 WeierstrassCurve
open scoped Classical
namespace DivisionComparison
noncomputable section
variable {k : Type} [Field k] {W : Affine k}
variable {N B : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [Group B]
variable {S : GroupExtension N B (Gal k)} (D : DivisionCovers W S)

private lemma trivialAct (t : Points W) : galois W 1 t = t := by
  cases t <;> rfl

private lemma translate (d : ℕ) (hd : 0 < d) (x : N) (t : Points W) :
    D.act d (S.inl x) t = D.act d (S.inl x) 0 + t := by
  rw [D.affine d hd, S.rightHom_inl, trivialAct]

private def mon (d : ℕ) (hd : 0 < d) : Additive N →+ Points W where
  toFun x := D.act d (S.inl x.toMul) 0
  map_zero' := by simp
  map_add' x y := by
    change D.act d (S.inl (x.toMul * y.toMul)) 0 = _
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, translate D d hd]

private lemma equivariant (d : ℕ) (hd : 0 < d) (e : B) (x : N) :
    D.act d (S.inl (S.conjAct e x)) 0 =
    galois W (S.rightHom e) (D.act d (S.inl x) 0) := by
  have h : S.inl (S.conjAct e x) * e = e * S.inl x := by
    rw [S.inl_conjAct_comm, mul_assoc, inv_mul_cancel, mul_one]
  have eq := congrArg (fun b => D.act d b 0) h
  rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    translate D d hd, D.affine d hd e (D.act d (S.inl x) 0), add_comm] at eq
  exact add_left_cancel eq

private lemma killed {A : Type} [AddCommGroup A] {a b : ℕ}
    (hc : Nat.Coprime a b) {x : A} (ha : a • x = 0) (hb : b • x = 0) : x = 0 := by
  obtain ⟨u,v,huv⟩ := hc.isCoprime
  have e := congrArg (fun r : ℤ => r • x) huv
  simpa only [add_smul, mul_smul, natCast_zsmul, ha, hb, smul_zero, add_zero, one_smul] using e.symm

private lemma allLevels (x : N)
    (h : ∀ (p : Nat.Primes) (n : ℕ), D.act (p.val^n) (S.inl x) 0 = 0)
    (d : ℕ) : 0 < d → D.act d (S.inl x) 0 = 0 := by
  induction d using Nat.recOnPrimeCoprime with
  | zero => intro hd; omega
  | prime_pow p n hp => exact fun _ => h ⟨p,hp⟩ n
  | coprime a b ha hb hc ia ib =>
    intro _
    apply killed hc
    · rw [D.transition a b (by omega) (by omega), ib (by omega)]
    · rw [Nat.mul_comm, D.transition b a (by omega) (by omega), ia (by omega)]

private def package (x : N) : Towers W := fun p =>
  ⟨fun n => D.act (p.val^n) (S.inl x) 0, fun n => D.torsion _ (pow_pos p.property.pos n) _,
   fun n => by
    dsimp only
    rw [pow_succ', D.transition _ _ p.property.pos (pow_pos p.property.pos n)]⟩

private def comparison : N →* Multiplicative (Towers W) where
  toFun x := Multiplicative.ofAdd (package D x)
  map_one' := by
    apply Multiplicative.toAdd.injective
    change package D 1 = 0
    funext p
    apply Subtype.ext
    funext n
    change D.act _ (S.inl 1) 0 = 0
    simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    change package D (x*y) = package D x + package D y
    funext p
    apply Subtype.ext
    funext n
    exact map_add (mon D (p.val^n) (pow_pos p.property.pos n))
      (Additive.ofMul x) (Additive.ofMul y)

-- Patch one new prime at a time without changing previously prescribed values.
private lemma patch {V A : Type} [AddCommGroup A] [AddGroup V]
    (m : Nat.Primes → ℕ) (f : Nat.Primes → V →+ A)
    (kill : ∀ p x, m p • f p x = 0)
    (cop : ∀ p q, p ≠ q → (m p).Coprime (m q))
    (y : Nat.Primes → A) (hits : ∀ p, ∃ x, f p x = y p)
    (s : Finset Nat.Primes) : ∃ x, ∀ p ∈ s, f p x = y p := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p s hp ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨z,hz⟩ := hits p
    let b := ∏ q ∈ s, m q
    have hb : (m p).Coprime b :=
      Nat.coprime_prod_right_iff.mpr fun q hq => cop p q (by rintro rfl; contradiction)
    obtain ⟨u,v,h⟩ := hb.isCoprime
    let w := z - x
    refine ⟨x + v • (b • w), ?_⟩
    intro q hq
    rw [map_add, map_zsmul, map_nsmul]
    rcases Finset.mem_insert.mp hq with rfl | hq
    · have e := congrArg (fun r : ℤ => r • f q w) h
      simp only [add_smul, mul_smul, natCast_zsmul, kill, smul_zero, zero_add, one_smul] at e
      rw [e]
      simp [w,hz]
    · have dz : b • f q w = 0 := by
        have hd : m q ∣ b := Finset.dvd_prod_of_mem m hq
        obtain ⟨t,ht⟩ := hd
        rw [ht, Nat.mul_comm, mul_smul, kill, smul_zero]
      rw [dz,smul_zero,add_zero,hx q hq]

private lemma descendLevel {A : Type} [AddCommGroup A] {p : Nat.Primes}
    (x y : ↥(tate A p)) {m n : ℕ} (h : m ≤ n) (he : x.val n = y.val n) :
    x.val m = y.val m := by
  induction h with
  | refl => exact he
  | step h ih =>
    apply ih
    rw [← x.property.2 _, ← y.property.2 _, he]

private lemma onto [CompactSpace N] (y : Towers W) :
    ∃ x, package D x = y := by
  let C (i : Nat.Primes × ℕ) := {x : N | (package D x i.1).val i.2 = (y i.1).val i.2}
  have closed : ∀ i, IsClosed (C i) := fun i =>
    (D.clopenFiber _ (pow_pos i.1.property.pos i.2) _).isClosed
  have compact : (⋂ i, C i).Nonempty := by
    apply CompactSpace.iInter_nonempty closed
    intro s
    let n := s.sup Prod.snd
    let m (p : Nat.Primes) := p.val ^ n
    have pos (p : Nat.Primes) : 0 < m p := pow_pos p.property.pos _
    let f (p : Nat.Primes) := mon D (m p) (pos p)
    have hit (p : Nat.Primes) : ∃ z, f p z = (y p).val n := by
      obtain ⟨z,hz⟩ := D.connected (m p) (pos p) _ ((y p).property.1 n)
      exact ⟨Additive.ofMul z,hz⟩
    obtain ⟨z,hz⟩ := patch m f (fun p x => D.torsion _ (pos p) _)
      (fun p q h => Nat.coprime_pow_primes n n p.property q.property
        (fun e => h (Nat.Primes.coe_nat_injective e))) (fun p => (y p).val n) hit (s.image Prod.fst)
    refine ⟨z.toMul, ?_⟩
    simp only [Set.mem_iInter]
    intro i hi
    exact descendLevel (package D z.toMul i.1) (y i.1) (Finset.le_sup (f := Prod.snd) hi)
      (hz i.1 (Finset.mem_image_of_mem Prod.fst hi))
  obtain ⟨x,hx⟩ := compact
  refine ⟨x, ?_⟩
  funext p
  apply Subtype.ext
  funext n
  exact Set.mem_iInter.mp hx (p,n)

private lemma memKer (x : N) : x ∈ (comparison D).ker ↔
    ∀ (p : Nat.Primes) (n : ℕ), D.act (p.val^n) (S.inl x) 0 = 0 := by
  change package D x = 0 ↔ _
  constructor
  · intro e p n
    exact congrArg (fun t : Towers W => (t p).val n) e
  · intro h
    funext p
    apply Subtype.ext
    funext n
    exact h p n

private lemma closedKer : IsClosed ((comparison D).ker : Set N) := by
  have e : ((comparison D).ker : Set N) = ⋂ p : Nat.Primes, ⋂ n : ℕ,
      {x : N | D.act (p.val^n) (S.inl x) 0 = 0} := by
    ext x
    simp only [SetLike.mem_coe, memKer, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [e]
  exact isClosed_iInter fun p => isClosed_iInter fun n =>
    (D.clopenFiber _ (pow_pos p.property.pos n) _).isClosed

private def descend : TopologicalAbelianization N →* Multiplicative (Towers W) :=
  QuotientGroup.lift _ (comparison D) ((commutator N).topologicalClosure_minimal
    (Abelianization.commutator_subset_ker _) (closedKer D))

private lemma dual {A T : Type} [AddCommGroup A] [AddCommGroup T] (f : A →+ T)
    (hf : Function.Surjective f) :
    ∃ g : T →+ A, (∀ P, f (g P) = Nat.card f.ker • P) ∧
      ∀ Q, g (f Q) = Nat.card f.ker • Q := by
  let d := Nat.card f.ker
  have hd (x : A) (hx : f x = 0) : d • x = 0 := by
    have e := card_nsmul_eq_zero' (x := (⟨x,hx⟩ : f.ker))
    exact congrArg (fun a : f.ker => (a : A)) e
  have he (x y : A) (h : f x = f y) : d • x = d • y := by
    have h0 := hd (x-y) (by rw [map_sub,h,sub_self])
    rwa [smul_sub, sub_eq_zero] at h0
  choose s hs using hf
  let g : T →+ A := {
    toFun := fun P => d • s P
    map_zero' := (he (s 0) 0 (by rw [hs,map_zero])).trans (smul_zero _)
    map_add' := by
      intro x y
      change d • s (x+y) = d • s x + d • s y
      rw [← smul_add]
      exact he _ _ (by rw [hs,map_add,hs,hs]) }
  refine ⟨g, ?_, fun Q => he _ _ (hs (f Q))⟩
  intro P
  change f (d • s P) = _
  rw [map_nsmul,hs]

private lemma detect [CompactSpace N] [TotallyDisconnectedSpace N] (x : N)
    (hx : x ∈ (comparison D).ker) : ab N x = 1 := by
  apply (QuotientGroup.eq_one_iff (N := (commutator N).topologicalClosure) _).mpr
  let V : ClosedSubgroup N := ⟨(commutator N).topologicalClosure, isClosed_closure⟩
  change x ∈ V.toSubgroup
  rw [ProfiniteGrp.closedSubgroup_eq_sInf_open V]
  apply Subgroup.mem_sInf.mpr
  rintro U ⟨hopen,hU⟩
  obtain ⟨C,hC,f,hf,hfin,a,ha,hstab,hnat⟩ := D.isogenies U hopen hU
  obtain ⟨g,hg,_⟩ := dual f hf
  have hd : 0 < Nat.card f.ker := Nat.card_pos
  have e := hnat _ hd g hg x 0 (by simp)
  rw [allLevels D x ((memKer D x).mp hx) _ hd, map_zero, add_zero] at e
  exact (hstab x).mp e.symm


private lemma bij [CompactSpace N] [TotallyDisconnectedSpace N] :
    Function.Bijective (descend D) := by
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    intro x hx
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ x
    exact detect D x hx
  · intro t
    obtain ⟨x,hx⟩ := onto D t.toAdd
    exact ⟨ab N x, Multiplicative.toAdd.injective hx⟩

private lemma continuous_descend :
    letI : TopologicalSpace (Points W) := ⊥
    Continuous (descend D) := by
  let _ : TopologicalSpace (Points W) := ⊥
  apply (QuotientGroup.isQuotientMap_mk (commutator N).topologicalClosure).continuous_iff.mpr
  change Continuous (package D)
  apply continuous_pi
  intro p
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_nhds_of_eventually_eq
  exact (D.clopenFiber _ (pow_pos p.property.pos n) (D.act (p.val^n) (S.inl x) 0)).isOpen.mem_nhds rfl

private def iso [CompactSpace N] [TotallyDisconnectedSpace N] :
    letI : TopologicalSpace (Points W) := ⊥
    TopologicalAbelianization N ≃ₜ* Multiplicative (Towers W) := by
  letI : TopologicalSpace (Points W) := ⊥
  letI : DiscreteTopology (Points W) := ⟨rfl⟩
  letI : T2Space (Multiplicative (Towers W)) := inferInstanceAs (T2Space (Towers W))
  exact { (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (descend D) (bij D)) (continuous_descend D)) with
    map_mul' := (descend D).map_mul' }

-- Descend conjugation along both quotient maps. Equality after transport to
-- the Tate modules supplies the independence of the two representatives.
private lemma action [CompactSpace N] [TotallyDisconnectedSpace N] :
    ∃! ρ : Gal k →* MulAut (TopologicalAbelianization N),
      (∀ e x, ρ (S.rightHom e) (ab N x) = ab N (S.conjAct e x)) ∧
      ∀ σ z (p : Nat.Primes) n, ((descend D (ρ σ z)).toAdd p).val n =
        galois W σ (((descend D z).toAdd p).val n) := by
  have surj : Function.Surjective (ab N) := QuotientGroup.mk'_surjective _
  choose lift hlift using S.rightHom_surjective
  choose rep hrep using (show Function.Surjective (ab N) from surj)
  let r (σ : Gal k) (z : TopologicalAbelianization N) :=
    ab N (S.conjAct (lift σ) (rep z))
  have natural (σ z) (p : Nat.Primes) (n : ℕ) :
      ((descend D (r σ z)).toAdd p).val n = galois W σ (((descend D z).toAdd p).val n) := by
    have h : ((descend D (r σ z)).toAdd p).val n =
        galois W (S.rightHom (lift σ)) (((descend D (ab N (rep z))).toAdd p).val n) :=
      equivariant D (p.val^n) (pow_pos p.property.pos n) (lift σ) (rep z)
    rwa [hlift,hrep] at h
  have onRep (e : B) (x : N) : r (S.rightHom e) (ab N x) = ab N (S.conjAct e x) := by
    apply (bij D).1
    apply Multiplicative.toAdd.injective
    funext p
    apply Subtype.ext
    funext n
    exact (natural _ _ p n).trans (equivariant D (p.val^n) (pow_pos p.property.pos n) e x).symm
  have one (z) : r 1 z = z := by
    obtain ⟨x,rfl⟩ := surj z
    simpa using onRep 1 x
  have comp (σ τ z) : r (σ * τ) z = r σ (r τ z) := by
    obtain ⟨e,rfl⟩ := S.rightHom_surjective σ
    obtain ⟨f,rfl⟩ := S.rightHom_surjective τ
    obtain ⟨x,rfl⟩ := surj z
    rw [← map_mul, onRep (e * f) x, onRep f x, onRep e (S.conjAct f x), map_mul]
    rfl
  let auto (σ : Gal k) : MulAut (TopologicalAbelianization N) := {
    toFun := r σ
    invFun := r σ⁻¹
    left_inv := fun z => by rw [← comp, inv_mul_cancel, one]
    right_inv := fun z => by rw [← comp, mul_inv_cancel, one]
    map_mul' := by
      intro z w
      obtain ⟨x,rfl⟩ := surj z
      obtain ⟨y,rfl⟩ := surj w
      obtain ⟨e,rfl⟩ := S.rightHom_surjective σ
      rw [← map_mul, onRep, onRep, onRep, map_mul, map_mul] }
  let ρ : Gal k →* MulAut (TopologicalAbelianization N) := {
    toFun := auto
    map_one' := MulEquiv.ext one
    map_mul' := fun σ τ => MulEquiv.ext (comp σ τ) }
  refine ⟨ρ, ⟨onRep,natural⟩, ?_⟩
  intro ψ h
  apply MonoidHom.ext
  intro σ
  apply MulEquiv.ext
  intro z
  obtain ⟨e,rfl⟩ := S.rightHom_surjective σ
  obtain ⟨x,rfl⟩ := surj z
  exact (h.1 e x).trans (onRep e x).symm

end
end DivisionComparison
open DivisionComparison

theorem OMA.solution : type_of% @OMA.S_mo_365980_c2.main := by
  intro K _ _ W _ P H _ _ _ _ _ _ _ S D
  refine ⟨fun _ _ f hf _ => dual f hf, ?_⟩
  let _ : TopologicalSpace (Points W) := ⊥
  let Φ := iso D
  refine ⟨Φ, ⟨fun _ _ _ => rfl, action D⟩, ?_⟩
  · intro Ψ h
    apply ContinuousMulEquiv.ext
    intro x
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ x
    apply Multiplicative.toAdd.injective
    funext p
    apply Subtype.ext
    funext n
    exact h.1 x p n

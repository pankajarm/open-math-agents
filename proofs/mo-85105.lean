import OMAStatements.S_mo_85105
namespace M85
lemma Pma {α:Type*} (f g:Equiv.Perm α) (x:α):(f*g) x=f (g x):=rfl
lemma FmI {α:Type*} [DecidableEq α] {a b:α} {s:Finset α} : a∈insert b s↔a=b∨a∈s:=Finset.mem_insert
lemma FmS {α:Type*} {a b:α} : a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
lemma FmU {α:Type*} [Fintype α] (x:α):x∈(Finset.univ:Finset α):=Finset.mem_univ x
lemma FcI {α:Type*} [DecidableEq α] {a:α} {s:Finset α} (h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma FcE {α:Type*} [DecidableEq α] {a:α} {s:Finset α} (h:a∈s):(s.erase a).card=s.card-1:=Finset.card_erase_of_mem h
lemma FcU {α:Type*} [Fintype α]:(Finset.univ:Finset α).card=Fintype.card α:=Finset.card_univ
lemma FcS {α:Type*} (a:α):({a}:Finset α).card=1:=Finset.card_singleton a
lemma FmE {α:Type*} [DecidableEq α] {a b:α} {s:Finset α} : a∈s.erase b↔a≠b∧a∈s:=Finset.mem_erase
lemma FmF {α:Type*} {p:α→Prop} [DecidablePred p] {s:Finset α} {a:α} : a∈s.filter p↔a∈s∧p a:=Finset.mem_filter
lemma FmUn {α:Type*} [DecidableEq α] {a:α} {s t:Finset α} : a∈s∪t↔a∈s∨a∈t:=Finset.mem_union
lemma SmN {V:Type*} (G:SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v w:V):w∈G.neighborFinset v↔G.Adj v w:=SimpleGraph.mem_neighborFinset G v w
lemma NmL {a b:ℕ} (h:a<b):a%b=a:=Nat.mod_eq_of_lt h
end M85
namespace M85
open Classical
def pS {α : Type*} (π : Equiv.Perm α):Setoid α where
  r x y:=∃ k:ℤ,(π ^ k) x=y
  iseqv:={
    refl:=fun x=>⟨0,by simp⟩
    symm:=by rintro x y ⟨k,rfl⟩;exact ⟨-k,by rw [← Pma,← zpow_add,neg_add_cancel,zpow_zero,Equiv.Perm.one_apply]⟩
    trans:=by
      rintro x y z ⟨k,rfl⟩ ⟨l,rfl⟩
      exact ⟨l+k,by rw [zpow_add,Pma]⟩ }
noncomputable def nO {α : Type*} [Fintype α] (π : Equiv.Perm α):ℕ :=
  Fintype.card (Quotient (pS π))
lemma pSn {α : Type*} [Finite α] (π : Equiv.Perm α) (x y : α) :
    (pS π).r x y↔ ∃ k:ℕ,(π ^ k) x=y:=by
  constructor
  . rintro ⟨k,rfl⟩
    have hfin:IsOfFinOrder π:=isOfFinOrder_of_finite π;set o:=orderOf π
    have ho:0 < o:=orderOf_pos_iff.mpr hfin
    have hpow : π ^ o=1:=pow_orderOf_eq_one π;let m:ℕ:=Int.toNat (k % (o:ℤ));have hm_nonneg:0≤ k % (o:ℤ):=Int.emod_nonneg k (by omega);have hm:(m:ℤ)=k % (o:ℤ):=Int.toNat_of_nonneg hm_nonneg
    refine ⟨m,?_⟩
    have hdiv:k=(o:ℤ)*(k / (o:ℤ))+(m:ℤ):=by rw [hm,add_comm,Int.emod_add_mul_ediv]
    conv_rhs=>rw [hdiv,zpow_add,zpow_mul,zpow_natCast,hpow,one_zpow,one_mul,zpow_natCast]
  . rintro ⟨k,rfl⟩
    exact ⟨k,by simp⟩
lemma permSetoid_apply_left {α : Type*} (π : Equiv.Perm α) (x : α) :
    (pS π).r (π x) x :=
  ⟨-1,by simp⟩
lemma permSetoid_apply_right {α : Type*} (π : Equiv.Perm α) (x : α) :
    (pS π).r x (π x) :=
  ⟨1,by simp⟩
lemma card_subtype_ne_add_one {β : Type*} [Fintype β] [DecidableEq β] (b : β) :
    Fintype.card {x : β // x≠b}+1=Fintype.card β:=by
  have heq:{x : β // x≠b}≃{x : β // x∈(Finset.univ.erase b)}:={
    toFun:=fun x=>⟨x.1,FmE.mpr ⟨x.2,FmU _⟩⟩
    invFun:=fun x=>⟨x.1,(FmE.mp x.2).1⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
  rw [Fintype.card_congr heq,Fintype.card_coe,FcE (FmU b),FcU]
  have hpos:0 < Fintype.card β:=Fintype.card_pos_iff.mpr ⟨b⟩;omega
lemma numOrbits_swap_mul {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) {a b : α} (hab:a≠b) :
    ((pS π).r a b→ nO (Equiv.swap a b*π)=nO π+1) ∧(¬ (pS π).r a b→ nO (Equiv.swap a b*π)+1=nO π):=by
  have hmerge:∀ (ρ : Equiv.Perm α),¬ (pS ρ).r a b →
      nO (Equiv.swap a b*ρ)+1=nO ρ:=by
    intro ρ hnot;set τ:=Equiv.swap a b*ρ
    have hτ_eq:∀ x,τ x=if ρ x=a then b else if ρ x=b then a else ρ x:=by intro x;simp only [τ,Pma,Equiv.swap_apply_def]
    have hrel:∀ x y,(pS τ).r x y ↔
        (pS ρ).r x y ∨((pS ρ).r x a∧(pS ρ).r y b) ∨((pS ρ).r x b∧(pS ρ).r y a):=by
      let R : α→ α→ Prop:=fun x y =>
        (pS ρ).r x y ∨((pS ρ).r x a∧(pS ρ).r y b) ∨((pS ρ).r x b∧(pS ρ).r y a)
      have hR_refl:∀ x,R x x:=fun x=>Or.inl ((pS ρ).refl x)
      have hR_trans:∀ x y z,R x y→ R y z→ R x z:=by
        intro x y z hxy hyz;rcases hxy with h1|⟨h1,h2⟩|⟨h1,h2⟩<;>rcases hyz with g1|⟨g1,g2⟩|⟨g1,g2⟩
        . exact Or.inl ((pS ρ).trans h1 g1)
        . exact Or.inr (Or.inl ⟨(pS ρ).trans h1 g1,g2⟩)
        . exact Or.inr (Or.inr ⟨(pS ρ).trans h1 g1,g2⟩)
        . exact Or.inr (Or.inl ⟨h1,(pS ρ).trans ((pS ρ).symm g1) h2⟩)
        . exfalso;exact hnot ((pS ρ).trans ((pS ρ).symm g1) h2)
        . exact Or.inl ((pS ρ).trans h1 ((pS ρ).symm g2))
        . exact Or.inr (Or.inr ⟨h1,(pS ρ).trans ((pS ρ).symm g1) h2⟩)
        . exact Or.inl ((pS ρ).trans h1 ((pS ρ).symm g2))
        . exfalso;exact hnot ((pS ρ).trans ((pS ρ).symm h2) g1)
      have hτ_step:∀ x,R x (τ x):=by
        intro x;rw [hτ_eq x]
        by_cases ha : ρ x=a
        . simp only [ha,↓reduceIte]
          exact Or.inr (Or.inl ⟨⟨1,by simpa using ha⟩,(pS ρ).refl b⟩)
        . simp only [ha,↓reduceIte]
          by_cases hb : ρ x=b
          . simp only [hb,↓reduceIte]
            exact Or.inr (Or.inr ⟨⟨1,by simpa using hb⟩,(pS ρ).refl a⟩)
          . simp only [hb,↓reduceIte]
            exact Or.inl (permSetoid_apply_right ρ x)
      have hfwd:∀ x y,(pS τ).r x y→ R x y:=by
        intro x y h;rw [pSn] at h;rcases h with ⟨k,rfl⟩
        induction k generalizing x with
        | zero=>exact hR_refl x
        | succ k ih =>
          rw [pow_succ,Pma];exact hR_trans x (τ x) ((τ ^ k) (τ x)) (hτ_step x) (ih (τ x))
      have hab_τ : (pS τ).r a b:=by
        have hfin:IsOfFinOrder ρ:=isOfFinOrder_of_finite ρ
        have hex:∃ m:ℕ,0 < m∧(ρ ^ m) a=a :=
          ⟨orderOf ρ,orderOf_pos_iff.mpr hfin,by rw [pow_orderOf_eq_one];rfl⟩
        let m:=Nat.find hex;have hm_spec:0 < m∧(ρ ^ m) a=a:=Nat.find_spec hex
        have hstep:∀ j≤ m - 1,(τ ^ j) a=(ρ ^ j) a:=by
          intro j hj
          induction j with
          | zero=>simp
          | succ j ih =>
            have hj':j≤ m - 1:=by omega
            conv_lhs=>rw [pow_succ',Pma,ih hj',hτ_eq]
            conv_rhs=>rw [pow_succ',Pma]
            have hne_a : ρ ((ρ ^ j) a)≠a:=by
              intro hEq
              have hlt:j+1 < m:=by omega
              have h1:(ρ ^ (j+1)) a=a:=by rw [pow_succ',Pma];exact hEq
              exact Nat.find_min hex hlt ⟨Nat.succ_pos j,h1⟩
            have hne_b : ρ ((ρ ^ j) a)≠b:=by intro hEq;exact hnot ⟨((j+1:ℕ):ℤ),by rw [zpow_natCast,pow_succ',Pma];exact hEq⟩
            simp [hne_a,hne_b]
        have hm1:(τ ^ (m - 1)) a=(ρ ^ (m - 1)) a:=hstep (m - 1) le_rfl
        have hτm:(τ ^ m) a=b:=by
          have hm_eq:m=(m - 1)+1:=by omega
          conv_lhs=>rw [hm_eq,pow_succ',Pma,hm1,hτ_eq]
          have hρm : ρ ((ρ ^ (m - 1)) a)=a:=by rw [← Pma,← pow_succ',← hm_eq];exact hm_spec.2
          simp [hρm]
        exact (pSn τ a b).mpr ⟨m,hτm⟩
      have hρ_step:∀ x,(pS τ).r x (ρ x):=by
        intro x
        by_cases ha : ρ x=a
        . have h1 : τ x=b:=by rw [hτ_eq,if_pos ha]
          rw [ha];exact (pS τ).trans (h1▸permSetoid_apply_right τ x) ((pS τ).symm hab_τ)
        . by_cases hb : ρ x=b
          . have h1 : τ x=a:=by rw [hτ_eq,if_neg ha,if_pos hb]
            rw [hb];exact (pS τ).trans (h1▸permSetoid_apply_right τ x) hab_τ
          . have h1 : τ x=ρ x:=by rw [hτ_eq,if_neg ha,if_neg hb]
            exact h1▸permSetoid_apply_right τ x
      have hρ_to_τ : ∀ x y,(pS ρ).r x y→ (pS τ).r x y:=by
        intro x y h;rw [pSn] at h;rcases h with ⟨k,rfl⟩
        induction k generalizing x with
        | zero=>exact (pS τ).refl x
        | succ k ih =>
          rw [pow_succ,Pma];exact (pS τ).trans (hρ_step x) (ih (ρ x))
      intro x y
      refine ⟨hfwd x y,?_⟩
      rintro (h|⟨h1,h2⟩|⟨h1,h2⟩)
      . exact hρ_to_τ x y h
      . exact (pS τ).trans (hρ_to_τ x a h1)
          ((pS τ).trans hab_τ ((pS τ).symm (hρ_to_τ y b h2)))
      . exact (pS τ).trans (hρ_to_τ x b h1)
          ((pS τ).trans ((pS τ).symm hab_τ) ((pS τ).symm (hρ_to_τ y a h2)))
    let q:Quotient (pS ρ)→ Quotient (pS τ) :=
      Quotient.lift (fun x=>Quotient.mk (pS τ) x) (fun x y hxy =>
        Quotient.sound ((hrel x y).mpr (Or.inl hxy)))
    let qa:Quotient (pS ρ):=Quotient.mk (pS ρ) a;let qb:Quotient (pS ρ):=Quotient.mk (pS ρ) b
    have hqab:qa≠qb:=fun h=>hnot (Quotient.exact h)
    have hbij:Function.Bijective (fun c:{c:Quotient (pS ρ) // c≠qb}=>q c.1):=by
      constructor
      . rintro ⟨c1,hc1⟩ ⟨c2,hc2⟩ hEq
        refine Subtype.ext ?_
        induction c1 using Quotient.ind with|_ x =>
        induction c2 using Quotient.ind with|_ y =>
        have hτxy:(pS τ).r x y:=Quotient.exact hEq;rw [hrel] at hτxy;rcases hτxy with h|⟨_,h2⟩|⟨h1,_⟩
        . exact Quotient.sound h
        . exact absurd (Quotient.sound h2) hc2
        . exact absurd (Quotient.sound h1) hc1
      . intro z
        induction z using Quotient.ind with|_ x =>
        by_cases hx:(pS ρ).r x b
        . refine ⟨⟨qa,hqab⟩,?_⟩
          exact Quotient.sound ((hrel a x).mpr (Or.inr (Or.inl ⟨(pS ρ).refl a,hx⟩)))
        . refine ⟨⟨Quotient.mk (pS ρ) x,fun h=>hx (Quotient.exact h)⟩,rfl⟩
    have hcard_eq:Fintype.card {c:Quotient (pS ρ) // c≠qb}=nO τ :=
      Fintype.card_of_bijective hbij
    have hcard_sub:Fintype.card {c:Quotient (pS ρ) // c≠qb}+1=nO ρ :=
      card_subtype_ne_add_one qb
    omega
  constructor
  . intro hsame
    set τ:=Equiv.swap a b*π
    have hπ : Equiv.swap a b*τ=π:=by simp [τ,← mul_assoc]
    by_cases hτ : (pS τ).r a b
    . exfalso
      have hex1:∃ m:ℕ,0 < m∧(π ^ m) a=b:=by
        obtain ⟨k,hk⟩:=(pSn π a b).mp hsame
        cases k with
        | zero=>exact absurd hk hab
        | succ k=>exact ⟨k+1,Nat.succ_pos k,hk⟩
      let m:=Nat.find hex1;have hm:0 < m∧(π ^ m) a=b:=Nat.find_spec hex1
      have hloop:∀ k≤ m - 1,(τ ^ k) a=(π ^ k) a:=by
        intro k hk
        induction k with
        | zero=>simp
        | succ k ih =>
          have hk':k≤ m - 1:=by omega
          rw [pow_succ',Pma,ih hk']
          have hne_b : π ((π ^ k) a)≠b:=by intro hEq;exact Nat.find_min hex1 (by omega) ⟨Nat.succ_pos k,by rw [pow_succ',Pma];exact hEq⟩
          have hne_a : π ((π ^ k) a)≠a:=by
            intro hEq
            have hlt:k+1 < m:=by omega
            have h1:(π ^ (k+1)) a=a:=by rw [pow_succ',Pma];exact hEq
            have h2:(π ^ (m - (k+1))) a=b:=by
              have hm_eq:m=(m - (k+1))+(k+1):=by omega
              calc (π ^ (m - (k+1))) a
                  = (π ^ (m - (k+1))) ((π ^ (k+1)) a):=by rw [h1]
                _=((π ^ (m - (k+1)))*(π ^ (k+1))) a:=rfl
                _=(π ^ ((m - (k+1))+(k+1))) a:=by rw [← pow_add]
                _=(π ^ m) a:=by rw [← hm_eq]
                _=b:=hm.2
            exact Nat.find_min hex1 (by omega) ⟨by omega,h2⟩
          simp [τ,Pma,Equiv.swap_apply_of_ne_of_ne hne_a hne_b,pow_succ']
      have hτm:(τ ^ m) a=a:=by
        have hm_eq:m=(m - 1)+1:=by omega
        conv_lhs=>rw [hm_eq,pow_succ',Pma,hloop (m - 1) le_rfl]
        have hπm : π ((π ^ (m - 1)) a)=b:=by rw [← Pma,← pow_succ',← hm_eq];exact hm.2
        simp [τ,Pma,hπm]
      obtain ⟨k,hk⟩:=(pSn τ a b).mp hτ
      have hmod:(τ ^ (k % m)) a=b:=by
        have hdiv:k=m*(k / m)+k % m:=(Nat.div_add_mod k m).symm
        have hpow_mul:∀ q:ℕ,(τ ^ (m*q)) a=a:=by
          intro q
          induction q with
          | zero=>simp
          | succ q ih=>rw [Nat.mul_succ,pow_add,Pma,hτm,ih]
        calc (τ ^ (k % m)) a
            = (τ ^ (k % m)) ((τ ^ (m*(k / m))) a):=by rw [hpow_mul]
          _=(τ ^ (k % m+m*(k / m))) a:=by rw [pow_add,Pma]
          _=(τ ^ k) a:=by rw [add_comm,← hdiv]
          _=b:=hk
      have hr_lt:k % m < m:=Nat.mod_lt k hm.1
      have hval:(π ^ (k % m)) a=b:=by rw [← hloop (k % m) (by omega),hmod]
      by_cases hr0:k % m=0
      . rw [hr0] at hval;exact hab hval
      . exact Nat.find_min hex1 hr_lt ⟨Nat.pos_of_ne_zero hr0,hval⟩
    . have h:=hmerge τ hτ
      rw [hπ] at h;omega
  . exact hmerge π
lemma numOrbits_remove_fixed {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (x : α) (hx : π x=x) :
    let β:={y : α // y≠x}
    let π':Equiv.Perm β:={
      toFun:=fun y=>⟨π y.1,fun h=>y.2 (π.injective (h.trans hx.symm))⟩
      invFun:=fun y=>⟨π.symm y.1,fun h=>y.2 (by
        have h1 : π (π.symm y.1)=π x:=congrArg π h
        simpa [hx] using h1)⟩
      left_inv:=fun y=>Subtype.ext (π.symm_apply_apply y.1)
      right_inv:=fun y=>Subtype.ext (π.apply_symm_apply y.1) }
    nO π'+1=nO π:=by
  intro β π'
  have hpow:∀ (k:ℤ) (y : β),((π' ^ k) y).1=(π ^ k) y.1:=by
    intro k y
    induction k using Int.induction_on with
    | zero=>simp
    | succ k ih =>
      rw [add_comm (k:ℤ) 1,zpow_add,zpow_one,Pma,zpow_add,zpow_one,Pma]
      exact congrArg π ih
    | pred k ih =>
      rw [show (-(k:ℤ)) - 1=(-1:ℤ)+(-(k:ℤ)) by ring,zpow_add,zpow_neg_one,Pma,zpow_add,zpow_neg_one,Pma]
      exact congrArg π.symm ih
  have hrel:∀ y z : β,(pS π').r y z↔ (pS π).r y.1 z.1:=by
    intro y z;constructor
    . rintro ⟨k,hk⟩;exact ⟨k,by rw [← hpow,hk]⟩
    . rintro ⟨k,hk⟩;exact ⟨k,Subtype.ext (by rw [hpow,hk])⟩
  have hfix:∀ y : α,(pS π).r y x→ y=x:=by
    rintro y ⟨k,hk⟩
    have h1:∀ n:ℤ,(π ^ n) x=x:=by
      intro n
      induction n using Int.induction_on with
      | zero=>simp
      | succ n ih =>
        rw [add_comm (n:ℤ) 1,zpow_add,zpow_one,Pma,ih,hx]
      | pred n ih =>
        rw [show (-(n:ℤ)) - 1=(-1:ℤ)+(-(n:ℤ)) by ring,zpow_add,zpow_neg_one,Pma,ih]
        exact π.injective (by simp [hx])
    calc y=(π ^ (-k)) ((π ^ k) y):=by rw [← Pma,← zpow_add,neg_add_cancel,zpow_zero];rfl
      _=(π ^ (-k)) x:=by rw [hk]
      _=x:=h1 (-k)
  let qx:Quotient (pS π):=Quotient.mk (pS π) x
  let f:Quotient (pS π')→ {c:Quotient (pS π) // c≠qx} :=
    Quotient.lift (fun y : β=>⟨Quotient.mk (pS π) y.1,fun h=>y.2 (hfix y.1 (Quotient.exact h))⟩)
      (fun y z hyz=>Subtype.ext (Quotient.sound ((hrel y z).mp hyz)))
  have hbij:Function.Bijective f:=by
    constructor
    . intro c1 c2 hEq
      induction c1 using Quotient.ind with|_ y =>
      induction c2 using Quotient.ind with|_ z =>
      exact Quotient.sound ((hrel y z).mpr (Quotient.exact (congrArg Subtype.val hEq)))
    . rintro ⟨c,hc⟩
      induction c using Quotient.ind with|_ y =>
      have hy:y≠x:=fun h=>hc (by rw [h])
      exact ⟨Quotient.mk (pS π') ⟨y,hy⟩,rfl⟩
  have h1:nO π'=Fintype.card {c:Quotient (pS π) // c≠qx} :=
    Fintype.card_of_bijective hbij
  have h2:Fintype.card {c:Quotient (pS π) // c≠qx}+1=nO π :=
    card_subtype_ne_add_one qx
  omega
structure CM where
  V:Type
  fintypeV:Fintype V
  decEqV:DecidableEq V
  D:Type
  fintypeD:Fintype D
  decEqD:DecidableEq D
  src:D→ V
  rev:Equiv.Perm D
  rot:Equiv.Perm D
  rI:∀ d,rev (rev d)=d
  rev_ne:∀ d,rev d≠d
  sR:∀ d,src (rot d)=src d
  no_loop:∀ d,src (rev d)≠src d
  vC:∀ d₁ d₂,src d₁=src d₂→ (pS rot).r d₁ d₂
local instance (M:CM):Fintype M.V:=M.fintypeV
local instance (M:CM):DecidableEq M.V:=M.decEqV
local instance (M:CM):Fintype M.D:=M.fintypeD
local instance (M:CM):DecidableEq M.D:=M.decEqD
namespace CM
def dst (M:CM) (d:M.D):M.V:=M.src (M.rev d)
def fN (M:CM):Equiv.Perm M.D:=M.rot*M.rev
def tG (M:CM):SimpleGraph M.V where
  Adj u v:=∃ d:M.D,M.src d=u∧M.dst d=v
  symm:=⟨by
    intro u v h;rcases h with ⟨d,h1,h2⟩
    exact ⟨M.rev d,h2,by simp [dst,M.rI,h1]⟩⟩
  loopless:=⟨by
    intro u h;rcases h with ⟨d,h1,h2⟩
    exact M.no_loop d (h2.trans h1.symm)⟩
lemma card_D_even (M:CM):Even (Fintype.card M.D):=by
  let S:Setoid M.D:={
    r:=fun d₁ d₂=>d₁=d₂∨d₁=M.rev d₂
    iseqv:={
      refl:=fun d=>Or.inl rfl
      symm:=by
        rintro d₁ d₂ (rfl|rfl)
        . exact Or.inl rfl
        . exact Or.inr (M.rI d₂).symm
      trans:=by
        rintro d₁ d₂ d₃ (rfl|rfl) (rfl|rfl)
        . exact Or.inl rfl
        . exact Or.inr rfl
        . exact Or.inr rfl
        . exact Or.inl (M.rI d₃) } }
  have hfib:∀ q:Quotient S,(Finset.univ.filter fun d:M.D=>Quotient.mk S d=q).card=2:=by
    intro q
    induction q using Quotient.ind with|_ d =>
    have hset:(Finset.univ.filter fun x:M.D=>Quotient.mk S x=Quotient.mk S d)={d,M.rev d}:=by
      ext x;simp only [FmF,FmU,true_and,FmI,FmS]
      exact ⟨fun h=>Quotient.exact h,fun h=>Quotient.sound h⟩
    rw [hset,Finset.card_pair (M.rev_ne d).symm]
  have hsum:Fintype.card M.D=∑ q:Quotient S,(Finset.univ.filter fun d:M.D=>Quotient.mk S d=q).card:=by
    rw [← FcU,Finset.card_eq_sum_card_fiberwise (f:=Quotient.mk S) (t:=Finset.univ)
      (fun _ _=>FmU _)]
  rw [hsum];simp only [hfib,Finset.sum_const,FcU,smul_eq_mul];exact ⟨Fintype.card (Quotient S),by ring⟩
def nE (M:CM):ℕ:=Fintype.card M.D / 2
lemma e2 (M:CM):2*M.nE=Fintype.card M.D:=by obtain ⟨k,hk⟩:=M.card_D_even;unfold nE;omega
def iIs (M:CM) (v:M.V):Prop:=∀ d:M.D,M.src d≠v
noncomputable def nI (M:CM):ℕ:=Fintype.card {v:M.V // M.iIs v}
noncomputable def nF (M:CM):ℕ:=nO M.fN+M.nI
noncomputable def nC (M:CM):ℕ:=Fintype.card M.tG.ConnectedComponent
def dRF (M:CM) (d₀:M.D) (d:M.D):M.D :=
  if M.rot d=d₀ then M.rot d₀
  else if M.rot d=M.rev d₀ then M.rot (M.rev d₀)
  else M.rot d
def delRotInv (M:CM) (d₀:M.D) (d:M.D):M.D :=
  if M.rot.symm d=d₀ then M.rot.symm d₀
  else if M.rot.symm d=M.rev d₀ then M.rot.symm (M.rev d₀)
  else M.rot.symm d
lemma sRs (M:CM) (d:M.D):M.src (M.rot.symm d)=M.src d:=by
  conv_rhs=>rw [← M.rot.apply_symm_apply d,M.sR]
lemma delRotFun_mem (M:CM) (d₀:M.D) {d:M.D} (hd1:d≠d₀) (hd2:d≠M.rev d₀) :
    M.dRF d₀ d≠d₀∧M.dRF d₀ d≠M.rev d₀:=by
  have hsrc_ne:M.src d₀≠M.src (M.rev d₀):=(M.no_loop d₀).symm
  have hrot_d0_ne_rev:M.rot d₀≠M.rev d₀:=fun h=>hsrc_ne (by rw [← M.sR d₀,h])
  have hrot_rev_ne_d0:M.rot (M.rev d₀)≠d₀:=fun h=>hsrc_ne ((congrArg M.src h).symm.trans (M.sR (M.rev d₀)))
  unfold dRF
  by_cases h1:M.rot d=d₀
  . rw [if_pos h1]
    exact ⟨fun h=>hd1 (M.rot.injective (h1.trans h.symm)),hrot_d0_ne_rev⟩
  . rw [if_neg h1]
    by_cases h2:M.rot d=M.rev d₀
    . rw [if_pos h2]
      exact ⟨hrot_rev_ne_d0,fun h=>hd2 (M.rot.injective (h2.trans h.symm))⟩
    . rw [if_neg h2]
      exact ⟨h1,h2⟩
lemma delRotInv_mem (M:CM) (d₀:M.D) {d:M.D} (hd1:d≠d₀) (hd2:d≠M.rev d₀) :
    M.delRotInv d₀ d≠d₀∧M.delRotInv d₀ d≠M.rev d₀:=by
  have hsrc_ne:M.src d₀≠M.src (M.rev d₀):=(M.no_loop d₀).symm
  have hs1:M.rot.symm d₀≠M.rev d₀:=fun h=>hsrc_ne (by rw [← M.sRs d₀,h])
  have hs2:M.rot.symm (M.rev d₀)≠d₀:=fun h=>hsrc_ne ((congrArg M.src h).symm.trans (M.sRs (M.rev d₀)))
  unfold delRotInv
  by_cases h1:M.rot.symm d=d₀
  . rw [if_pos h1]
    exact ⟨fun h=>hd1 (M.rot.symm.injective (h1.trans h.symm)),hs1⟩
  . rw [if_neg h1]
    by_cases h2:M.rot.symm d=M.rev d₀
    . rw [if_pos h2]
      exact ⟨hs2,fun h=>hd2 (M.rot.symm.injective (h2.trans h.symm))⟩
    . rw [if_neg h2]
      exact ⟨h1,h2⟩
lemma delRotInv_delRotFun (M:CM) (d₀:M.D) {d:M.D} (hd1:d≠d₀) (hd2:d≠M.rev d₀) :
    M.delRotInv d₀ (M.dRF d₀ d)=d:=by
  unfold delRotInv dRF
  by_cases h1:M.rot d=d₀
  . rw [if_pos h1,Equiv.symm_apply_apply,if_pos rfl,← h1,Equiv.symm_apply_apply]
  . rw [if_neg h1]
    by_cases h2:M.rot d=M.rev d₀
    . rw [if_pos h2,Equiv.symm_apply_apply,if_neg (M.rev_ne d₀),if_pos rfl,← h2,Equiv.symm_apply_apply]
    . rw [if_neg h2,Equiv.symm_apply_apply,if_neg hd1,if_neg hd2]
lemma delRotFun_delRotInv (M:CM) (d₀:M.D) {d:M.D} (hd1:d≠d₀) (hd2:d≠M.rev d₀) :
    M.dRF d₀ (M.delRotInv d₀ d)=d:=by
  unfold dRF delRotInv
  by_cases h1:M.rot.symm d=d₀
  . rw [if_pos h1,Equiv.apply_symm_apply,if_pos rfl,← h1,Equiv.apply_symm_apply]
  . rw [if_neg h1]
    by_cases h2:M.rot.symm d=M.rev d₀
    . rw [if_pos h2,Equiv.apply_symm_apply,if_neg (M.rev_ne d₀),if_pos rfl,← h2,Equiv.apply_symm_apply]
    . rw [if_neg h2,Equiv.apply_symm_apply,if_neg hd1,if_neg hd2]
lemma src_delRotFun (M:CM) (d₀ d:M.D):M.src (M.dRF d₀ d)=M.src d:=by
  unfold dRF
  by_cases h1:M.rot d=d₀
  . rw [if_pos h1,M.sR,← h1,M.sR]
  . rw [if_neg h1]
    by_cases h2:M.rot d=M.rev d₀
    . rw [if_pos h2,M.sR,← h2,M.sR]
    . rw [if_neg h2,M.sR]
def delRotPerm (M:CM) (d₀:M.D):Equiv.Perm {d:M.D // d≠d₀∧d≠M.rev d₀} where
  toFun d:=⟨M.dRF d₀ d.1,M.delRotFun_mem d₀ d.2.1 d.2.2⟩
  invFun d:=⟨M.delRotInv d₀ d.1,M.delRotInv_mem d₀ d.2.1 d.2.2⟩
  left_inv d:=Subtype.ext (M.delRotInv_delRotFun d₀ d.2.1 d.2.2);right_inv d:=Subtype.ext (M.delRotFun_delRotInv d₀ d.2.1 d.2.2)
def delE (M:CM) (d₀:M.D):CM where
  V:=M.V
  fintypeV:=M.fintypeV
  decEqV:=M.decEqV
  D:={d:M.D // d≠d₀∧d≠M.rev d₀}
  fintypeD:=inferInstance
  decEqD:=inferInstance
  src d:=M.src d.1
  rev:={
    toFun:=fun d=>⟨M.rev d.1,fun h=>d.2.2 (by rw [← M.rI d.1,h]),fun h=>d.2.1 (M.rev.injective h)⟩
    invFun:=fun d=>⟨M.rev d.1,fun h=>d.2.2 (by rw [← M.rI d.1,h]),fun h=>d.2.1 (M.rev.injective h)⟩
    left_inv:=fun d=>Subtype.ext (M.rI d.1)
    right_inv:=fun d=>Subtype.ext (M.rI d.1) }
  rot:=M.delRotPerm d₀
  rI d:=Subtype.ext (M.rI d.1)
  rev_ne d h:=M.rev_ne d.1 (congrArg Subtype.val h)
  sR d:=M.src_delRotFun d₀ d.1
  no_loop d:=M.no_loop d.1
  vC:=by
    intro d₁ d₂ hsrc;obtain ⟨k,hk⟩:=(pSn M.rot d₁.1 d₂.1).mp (M.vC d₁.1 d₂.1 hsrc)
    have hreach:∀ (n:ℕ) (x:{d:M.D // d≠d₀∧d≠M.rev d₀}),(M.rot ^ n) x.1=d₂.1 →
        ∃ m:ℕ,((M.delRotPerm d₀) ^ m) x=d₂:=by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro x hxn
        cases n with
        | zero=>exact ⟨0,Subtype.ext hxn⟩
        | succ n =>
          rw [pow_succ,Pma] at hxn
          by_cases h1:M.rot x.1=d₀
          . cases n with
            | zero=>exact absurd (h1.symm.trans hxn) d₂.2.1.symm
            | succ n =>
              rw [pow_succ,Pma,h1] at hxn;let x':=M.delRotPerm d₀ x
              have hx':x'.1=M.rot d₀:=by simp [x',delRotPerm,dRF,h1]
              obtain ⟨m,hm⟩:=ih n (by omega) x' (hx'.symm▸hxn);exact ⟨m+1,by rw [pow_succ,Pma];exact hm⟩
          . by_cases h2:M.rot x.1=M.rev d₀
            . cases n with
              | zero=>exact absurd (h2.symm.trans hxn) d₂.2.2.symm
              | succ n =>
                rw [pow_succ,Pma,h2] at hxn;let x':=M.delRotPerm d₀ x
                have hx':x'.1=M.rot (M.rev d₀):=by
                  show M.dRF d₀ x.1=M.rot (M.rev d₀)
                  rw [dRF,if_neg h1,if_pos h2]
                obtain ⟨m,hm⟩:=ih n (by omega) x' (hx'.symm▸hxn);exact ⟨m+1,by rw [pow_succ,Pma];exact hm⟩
            . let x':=M.delRotPerm d₀ x
              have hx':x'.1=M.rot x.1:=by simp [x',delRotPerm,dRF,h1,h2]
              obtain ⟨m,hm⟩:=ih n (by omega) x' (hx'.symm▸hxn);exact ⟨m+1,by rw [pow_succ,Pma];exact hm⟩
    exact (pSn _ d₁ d₂).mpr (hreach k d₁ hk)
lemma nEdE (M:CM) (d₀:M.D) :
    (M.delE d₀).nE+1=M.nE:=by
  have hcard:Fintype.card (M.delE d₀).D+2=Fintype.card M.D:=by
    change Fintype.card {d:M.D // d≠d₀∧d≠M.rev d₀}+2=Fintype.card M.D
    have heq:{d:M.D // d≠d₀∧d≠M.rev d₀} ≃
        {d:M.D // d∈((Finset.univ.erase d₀).erase (M.rev d₀))}:={
      toFun:=fun d=>⟨d.1,FmE.mpr ⟨d.2.2,FmE.mpr ⟨d.2.1,FmU _⟩⟩⟩
      invFun:=fun d=>⟨d.1,(FmE.mp (FmE.mp d.2).2).1,(FmE.mp d.2).1⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
    rw [Fintype.card_congr heq,Fintype.card_coe,FcE (FmE.mpr ⟨M.rev_ne d₀,FmU _⟩),FcE (FmU d₀),FcU]
    have h2:2≤ Fintype.card M.D:=by
      have:=Finset.card_le_univ ({d₀,M.rev d₀} : Finset M.D)
      rw [Finset.card_pair (M.rev_ne d₀).symm] at this;simpa using this
    omega
  have h1:=M.e2;have h2:=(M.delE d₀).e2;omega
lemma nOdE (M:CM) (d₀:M.D) :
    let d₁:=M.rev d₀
    (M.rot d₀=d₀∧M.rot d₁=d₁→ nO (M.delE d₀).fN+1=nO M.fN) ∧(M.rot d₀=d₀∧M.rot d₁≠d₁→ nO (M.delE d₀).fN=nO M.fN) ∧(M.rot d₀≠d₀∧M.rot d₁=d₁→ nO (M.delE d₀).fN=nO M.fN) ∧(M.rot d₀≠d₀∧M.rot d₁≠d₁ →
      ((pS M.fN).r d₀ d₁→ nO (M.delE d₀).fN=nO M.fN+1) ∧(¬ (pS M.fN).r d₀ d₁→ nO (M.delE d₀).fN+1=nO M.fN)):=by
  intro d₁;have hne:d₀≠d₁:=(M.rev_ne d₀).symm;have hsrc_ne:M.src d₀≠M.src d₁:=(M.no_loop d₀).symm;let σ₀:Equiv.Perm M.D:=Equiv.swap d₀ (M.rot d₀);let σ₁:Equiv.Perm M.D:=Equiv.swap d₁ (M.rot d₁);let rotExt:Equiv.Perm M.D:=σ₀*σ₁*M.rot;let πExt:Equiv.Perm M.D:=Equiv.swap d₀ d₁*(rotExt*M.rev)
  have hdisj01:∀ x:M.D,x=d₀∨x=M.rot d₀→ x≠d₁∧x≠M.rot d₁:=by
    intro x hx
    have hs:M.src x=M.src d₀:=by rcases hx with rfl|rfl;rfl;exact M.sR d₀
    exact ⟨fun h=>hsrc_ne (hs.symm.trans (congrArg M.src h)),fun h=>hsrc_ne (hs.symm.trans ((congrArg M.src h).trans (M.sR d₁)))⟩
  have hσ₁_on0:∀ x:M.D,x=d₀∨x=M.rot d₀→ σ₁ x=x:=fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (hdisj01 x hx).1 (hdisj01 x hx).2
  have hσ₀_on1:∀ x:M.D,x=d₁∨x=M.rot d₁→ σ₀ x=x:=by
    intro x hx
    have hs:M.src x=M.src d₁:=by rcases hx with rfl|rfl;rfl;exact M.sR d₁
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h=>hsrc_ne ((congrArg M.src h).symm.trans hs))
      (fun h=>hsrc_ne ((M.sR d₀).symm.trans ((congrArg M.src h).symm.trans hs)))
  have hrotExt_d0:rotExt d₀=d₀:=by simp only [rotExt,Pma,hσ₁_on0 (M.rot d₀) (Or.inr rfl),σ₀,Equiv.swap_apply_right]
  have hrotExt_d1:rotExt d₁=d₁:=by simp only [rotExt,Pma,σ₁,Equiv.swap_apply_right,hσ₀_on1 d₁ (Or.inl rfl)]
  have hrotExt_del:∀ d:M.D,d≠d₀→ d≠d₁→ rotExt d=M.dRF d₀ d:=by
    intro d hd0 hd1;simp only [rotExt,Pma,dRF]
    by_cases h1:M.rot d=d₀
    . rw [if_pos h1,h1,hσ₁_on0 d₀ (Or.inl rfl),Equiv.swap_apply_left]
    . rw [if_neg h1]
      by_cases h2:M.rot d=d₁
      . rw [if_pos h2,h2,Equiv.swap_apply_left,hσ₀_on1 (M.rot d₁) (Or.inr rfl)]
      . rw [if_neg h2]
        have hne_rd0:M.rot d≠M.rot d₀:=fun h=>hd0 (M.rot.injective h)
        have hne_rd1:M.rot d≠M.rot d₁:=fun h=>hd1 (M.rot.injective h)
        rw [Equiv.swap_apply_of_ne_of_ne h2 hne_rd1,Equiv.swap_apply_of_ne_of_ne h1 hne_rd0]
  have hπExt_d0 : πExt d₀=d₀:=by simp [πExt,d₁,hrotExt_d1]
  have hπExt_d1 : πExt d₁=d₁:=by simp [πExt,d₁,M.rI,hrotExt_d0]
  have hπExt_del:∀ d:(M.delE d₀).D,πExt d.1=((M.delE d₀).fN d).1:=by
    intro d
    have hrev_ne0:M.rev d.1≠d₀:=fun h=>d.2.2 (by rw [← M.rI d.1,h])
    have hrev_ne1:M.rev d.1≠d₁:=fun h=>d.2.1 (M.rev.injective h)
    have hmem:M.dRF d₀ (M.rev d.1)≠d₀∧M.dRF d₀ (M.rev d.1)≠d₁ :=
      M.delRotFun_mem d₀ hrev_ne0 hrev_ne1
    simp only [πExt,Pma,hrotExt_del (M.rev d.1) hrev_ne0 hrev_ne1];rw [Equiv.swap_apply_of_ne_of_ne hmem.1 hmem.2];rfl
  have hcard_ext:nO (M.delE d₀).fN+2=nO πExt:=by
    have hstep1:=numOrbits_remove_fixed πExt d₀ hπExt_d0;set β₁:={y:M.D // y≠d₀}
    let π₁:Equiv.Perm β₁:={
      toFun:=fun y=>⟨πExt y.1,fun h=>y.2 (πExt.injective (h.trans hπExt_d0.symm))⟩
      invFun:=fun y=>⟨πExt.symm y.1,fun h=>y.2 (by
        have h1 : πExt (πExt.symm y.1)=πExt d₀:=congrArg πExt h
        simpa [hπExt_d0] using h1)⟩
      left_inv:=fun y=>Subtype.ext (πExt.symm_apply_apply y.1)
      right_inv:=fun y=>Subtype.ext (πExt.apply_symm_apply y.1) }
    have hπ₁_d1 : π₁ ⟨d₁,hne.symm⟩=⟨d₁,hne.symm⟩:=Subtype.ext hπExt_d1;have hstep2:=numOrbits_remove_fixed π₁ ⟨d₁,hne.symm⟩ hπ₁_d1;let β₂:={y : β₁ // y≠⟨d₁,hne.symm⟩}
    let π₂:Equiv.Perm β₂:={
      toFun:=fun y=>⟨π₁ y.1,fun h=>y.2 (π₁.injective (h.trans hπ₁_d1.symm))⟩
      invFun:=fun y=>⟨π₁.symm y.1,fun h=>y.2 (by
        have h1 : π₁ (π₁.symm y.1)=π₁ ⟨d₁,hne.symm⟩:=congrArg π₁ h
        simpa [hπ₁_d1] using h1)⟩
      left_inv:=fun y=>Subtype.ext (π₁.symm_apply_apply y.1)
      right_inv:=fun y=>Subtype.ext (π₁.apply_symm_apply y.1) }
    let e:(M.delE d₀).D≃β₂:={
      toFun:=fun d=>⟨⟨d.1,d.2.1⟩,fun h=>d.2.2 (congrArg Subtype.val h)⟩
      invFun:=fun y=>⟨y.1.1,y.1.2,fun h=>y.2 (Subtype.ext h)⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
    have hconj:∀ d:(M.delE d₀).D,e ((M.delE d₀).fN d)=π₂ (e d):=by intro d;apply Subtype.ext;apply Subtype.ext;exact (hπExt_del d).symm
    have hconj_pow:∀ (k:ℤ) (d:(M.delE d₀).D),e ((((M.delE d₀).fN) ^ k) d)=(π₂ ^ k) (e d):=by
      intro k d
      induction k using Int.induction_on with
      | zero=>simp
      | succ k ih =>
        rw [add_comm (k:ℤ) 1,zpow_add,zpow_one,Pma,hconj,ih,zpow_add,zpow_one,Pma]
      | pred k ih =>
        rw [show (-(k:ℤ)) - 1=(-1:ℤ)+(-(k:ℤ)) by ring,zpow_add,zpow_neg_one,Pma,zpow_add,zpow_neg_one,Pma]
        apply π₂.injective
        have hπ₂_inv:∀ x,π₂ (π₂⁻¹ x)=x:=fun x=>by rw [← Pma,mul_inv_cancel];rfl
        have hfn_inv:∀ x,(M.delE d₀).fN (((M.delE d₀).fN)⁻¹ x)=x:=fun x=>by
          rw [← Pma,mul_inv_cancel];rfl
        rw [hπ₂_inv,← hconj,hfn_inv,ih]
    have hq_eq:nO (M.delE d₀).fN=nO π₂:=by
      unfold nO
      refine Fintype.card_congr {
        toFun:=Quotient.lift (fun d=>Quotient.mk (pS π₂) (e d)) (by
          rintro a b ⟨k,rfl⟩;exact Quotient.sound ⟨k,(hconj_pow k a).symm⟩)
        invFun:=Quotient.lift (fun y=>Quotient.mk (pS (M.delE d₀).fN) (e.symm y)) (by
          rintro a b ⟨k,rfl⟩
          refine Quotient.sound ⟨k,e.injective ?_⟩
          rw [hconj_pow,Equiv.apply_symm_apply,Equiv.apply_symm_apply])
        left_inv:=fun q=>by induction q using Quotient.ind with|_ d=>simp
        right_inv:=fun q=>by induction q using Quotient.ind with|_ y=>simp }
    change nO π₁+1=nO πExt at hstep1;change nO π₂+1=nO π₁ at hstep2;omega
  have hπ_eq : πExt=Equiv.swap d₀ d₁*(σ₀*(σ₁*M.fN)):=by simp only [πExt,rotExt,fN,mul_assoc]
  have hτ_d0:M.fN d₀=M.rot d₁:=by simp [fN,d₁]
  have hτ_d1:M.fN d₁=M.rot d₀:=by simp [fN,d₁,M.rI]
  refine ⟨?_,?_,?_,?_⟩
  . rintro ⟨hr0,hr1⟩
    have hσ0_id : σ₀=1:=by simp [σ₀,hr0];rfl
    have hσ1_id : σ₁=1:=by simp [σ₁,hr1];rfl
    rw [hπ_eq,hσ0_id,hσ1_id,one_mul,one_mul] at hcard_ext;have hsame:(pS M.fN).r d₀ d₁:=⟨1,by simpa [hτ_d0] using hr1⟩;have h1:=(numOrbits_swap_mul M.fN hne).1 hsame;omega
  . rintro ⟨hr0,hr1⟩
    have hσ0_id : σ₀=1:=by simp [σ₀,hr0];rfl
    rw [hπ_eq,hσ0_id,one_mul] at hcard_ext
    have hsame1:(pS M.fN).r d₁ (M.rot d₁):=by
      refine ⟨2,?_⟩
      change M.fN (M.fN d₁)=M.rot d₁;rw [hτ_d1,hr0,hτ_d0]
    have h1:=(numOrbits_swap_mul M.fN hr1.symm).1 hsame1;set τ₁:=σ₁*M.fN
    have hsame2:(pS τ₁).r d₀ d₁:=by
      refine ⟨1,?_⟩
      simp [τ₁,σ₁,hτ_d0]
    have h2:=(numOrbits_swap_mul τ₁ hne).1 hsame2;omega
  . rintro ⟨hr0,hr1⟩
    have hσ1_id : σ₁=1:=by simp [σ₁,hr1];rfl
    rw [hπ_eq,hσ1_id,one_mul] at hcard_ext
    have hsame1:(pS M.fN).r d₀ (M.rot d₀):=by
      refine ⟨2,?_⟩
      change M.fN (M.fN d₀)=M.rot d₀;rw [hτ_d0,hr1,hτ_d1]
    have h1:=(numOrbits_swap_mul M.fN hr0.symm).1 hsame1;set τ₁:=σ₀*M.fN
    have hsame2:(pS τ₁).r d₀ d₁:=by
      refine ⟨1,?_⟩
      simp [τ₁,σ₀,hτ_d0,hr1,hσ₀_on1 d₁ (Or.inl rfl)]
    have h2:=(numOrbits_swap_mul τ₁ hne).1 hsame2;omega
  . rintro ⟨hr0,hr1⟩
    set τ₁:=σ₁*M.fN;set τ₂:=σ₀*τ₁
    have hτ₁_d0 : τ₁ d₀=d₁:=by simp [τ₁,σ₁,hτ_d0]
    have hτ₁_d1 : τ₁ d₁=M.rot d₀:=by simp [τ₁,hτ_d1,hσ₁_on0 (M.rot d₀) (Or.inr rfl)]
    have hsame_τ1:(pS τ₁).r d₀ (M.rot d₀):=by
      refine ⟨2,?_⟩
      change τ₁ (τ₁ d₀)=M.rot d₀;rw [hτ₁_d0,hτ₁_d1]
    have h2:=(numOrbits_swap_mul τ₁ hr0.symm).1 hsame_τ1
    have hτ₂_d0 : τ₂ d₀=d₁:=by simp [τ₂,hτ₁_d0,hσ₀_on1 d₁ (Or.inl rfl)]
    have hsame_τ2:(pS τ₂).r d₀ d₁:=⟨1,by simpa using hτ₂_d0⟩;have h3:=(numOrbits_swap_mul τ₂ hne).1 hsame_τ2
    have hrel_equiv:(pS M.fN).r d₁ (M.rot d₁)↔ (pS M.fN).r d₀ d₁:=by
      rw [← hτ_d0];constructor
      . intro h;exact (pS M.fN).symm ((pS M.fN).trans h (permSetoid_apply_left M.fN d₀))
      . intro h;exact (pS M.fN).trans ((pS M.fN).symm h) (permSetoid_apply_right M.fN d₀)
    have hcard_ext':nO (M.delE d₀).fN+2=nO (Equiv.swap d₀ d₁*τ₂):=by simpa [hπ_eq,τ₁,τ₂] using hcard_ext
    constructor
    . intro hsame
      have h1:=(numOrbits_swap_mul M.fN hr1.symm).1 (hrel_equiv.mpr hsame);change nO τ₁=nO M.fN+1 at h1;change nO τ₂=nO τ₁+1 at h2;omega
    . intro hdiff
      have h1:=(numOrbits_swap_mul M.fN hr1.symm).2 (fun h=>hdiff (hrel_equiv.mp h))
      change nO τ₁+1=nO M.fN at h1;change nO τ₂=nO τ₁+1 at h2;omega
end CM
end M85
namespace M85
open Classical
local instance (M:CM):Fintype M.V:=M.fintypeV
local instance (M:CM):DecidableEq M.V:=M.decEqV
local instance (M:CM):Fintype M.D:=M.fintypeD
local instance (M:CM):DecidableEq M.D:=M.decEqD
namespace CM
lemma rEsI (M:CM) (d₀:M.D) :
    M.rot d₀=d₀↔ ∀ d:M.D,M.src d=M.src d₀→ d=d₀:=by
  constructor
  . intro hrot d hsrc
    obtain ⟨k,hk⟩:=M.vC d₀ d hsrc.symm
    have hfix:∀ n:ℤ,(M.rot ^ n) d₀=d₀:=by
      intro n
      induction n using Int.induction_on with
      | zero=>simp
      | succ n ih =>
        rw [add_comm (n:ℤ) 1,zpow_add,zpow_one,Pma,ih,hrot]
      | pred n ih =>
        rw [show (-(n:ℤ)) - 1=(-1:ℤ)+(-(n:ℤ)) by ring,zpow_add,zpow_neg_one,Pma,ih]
        apply M.rot.injective
        have hinv:M.rot (M.rot⁻¹ d₀)=d₀:=by rw [← Pma,mul_inv_cancel];rfl
        rw [hinv,hrot]
    rw [← hk,hfix]
  . intro hall
    exact hall (M.rot d₀) (M.sR d₀)
lemma nIdE (M:CM) (d₀:M.D) :
    let d₁:=M.rev d₀;let M':=M.delE d₀
    (M.rot d₀=d₀∧M.rot d₁=d₁→ M'.nI=M.nI+2) ∧(M.rot d₀=d₀∧M.rot d₁≠d₁→ M'.nI=M.nI+1) ∧(M.rot d₀≠d₀∧M.rot d₁=d₁→ M'.nI=M.nI+1) ∧(M.rot d₀≠d₀∧M.rot d₁≠d₁→ M'.nI=M.nI):=by
  intro d₁ M';have hsrc_ne:M.src d₀≠M.src d₁:=(M.no_loop d₀).symm
  have hnot_iso0:¬ M.iIs (M.src d₀):=fun h=>h d₀ rfl
  have hnot_iso1:¬ M.iIs (M.src d₁):=fun h=>h d₁ rfl
  have hiso_iff:∀ v:M.V,M'.iIs v ↔
      M.iIs v∨(v=M.src d₀∧M.rot d₀=d₀)∨(v=M.src d₁∧M.rot d₁=d₁):=by
    intro v;constructor
    . intro hv
      by_cases h0:M.iIs v
      . exact Or.inl h0
      . unfold iIs at h0
        push Not at h0;rcases h0 with ⟨d,hd⟩
        by_cases hd0:d=d₀
        . subst hd0
          refine Or.inr (Or.inl ⟨hd.symm,(M.rEsI d).mpr fun x hx=>?_⟩)
          by_contra hx0
          have hx1:x≠d₁:=fun h=>hsrc_ne (hx.symm.trans (congrArg M.src h))
          exact hv ⟨x,hx0,hx1⟩ (hx.trans hd)
        . by_cases hd1:d=d₁
          . subst hd1
            refine Or.inr (Or.inr ⟨hd.symm,(M.rEsI d₁).mpr fun x hx=>?_⟩)
            by_contra hx1
            have hx0:x≠d₀:=fun h=>hsrc_ne ((congrArg M.src h).symm.trans hx)
            exact hv ⟨x,hx0,hx1⟩ (hx.trans hd)
          . exact absurd hd (hv ⟨d,hd0,hd1⟩)
    . rintro (h|⟨rfl,hr0⟩|⟨rfl,hr1⟩)
      . intro d;exact h d.1
      . intro d hd
        exact d.2.1 ((M.rEsI d₀).mp hr0 d.1 hd)
      . intro d hd
        exact d.2.2 ((M.rEsI d₁).mp hr1 d.1 hd)
  have hcard_fin:∀ (S T:Finset M.V),(∀ v,v∈S↔ M.iIs v) →
      (∀ v,v∈T↔ M'.iIs v) →
      M.nI=S.card∧M'.nI=T.card:=by
    intro S T hS hT;constructor
    . unfold nI
      rw [Fintype.card_subtype];congr 1;ext v;simp [hS]
    . unfold nI
      rw [Fintype.card_subtype];congr 1;ext v;simp only [FmF,FmU,true_and];exact (hT v).symm
  let S:Finset M.V:=Finset.univ.filter fun v=>M.iIs v
  let T:Finset M.V:=Finset.univ.filter fun v=>M'.iIs v
  have hS:∀ v,v∈S↔ M.iIs v:=fun v=>by simp [S]
  have hT:∀ v,v∈T↔ M'.iIs v:=fun v=>by simp [T]
  obtain ⟨hcS,hcT⟩:=hcard_fin S T hS hT
  have h0S:M.src d₀∉S:=by rw [hS];exact hnot_iso0
  have h1S:M.src d₁∉S:=by rw [hS];exact hnot_iso1
  refine ⟨?_,?_,?_,?_⟩
  . rintro ⟨hr0,hr1⟩
    have hTeq:T=insert (M.src d₀) (insert (M.src d₁) S):=by ext v;simp [hT,hS,hiso_iff,hr0,hr1];tauto
    rw [hcT,hTeq,FcI (by simp [hsrc_ne,h0S]),FcI h1S,hcS]
  . rintro ⟨hr0,hr1⟩
    have hTeq:T=insert (M.src d₀) S:=by ext v;simp [hT,hS,hiso_iff,hr0,hr1];tauto
    rw [hcT,hTeq,FcI h0S,hcS]
  . rintro ⟨hr0,hr1⟩
    have hTeq:T=insert (M.src d₁) S:=by ext v;simp [hT,hS,hiso_iff,hr0,hr1];tauto
    rw [hcT,hTeq,FcI h1S,hcS]
  . rintro ⟨hr0,hr1⟩
    have hTeq:T=S:=by ext v;simp [hT,hS,hiso_iff,hr0,hr1]
    rw [hcT,hTeq,hcS]
def iBr (M:CM) (d₀:M.D):Prop :=
  ¬ (M.delE d₀).tG.Reachable (M.src d₀) (M.dst d₀)
lemma deleteEdge_toGraph_le (M:CM) (d₀:M.D) :
    (M.delE d₀).tG≤ M.tG:=by
  intro u v ⟨d,h1,h2⟩;exact ⟨d.1,h1,h2⟩
lemma reach_deleteEdge_of_reach_not_bridge (M:CM) (d₀:M.D)
    (hnb:¬ M.iBr d₀) {x y:M.V} (h:M.tG.Reachable x y) :
    (M.delE d₀).tG.Reachable x y:=by
  unfold iBr at hnb;push Not at hnb;rcases h with ⟨p⟩
  induction p with
  | nil=>exact SimpleGraph.Reachable.refl _
  | @cons a b c hab _ ih =>
    rcases hab with ⟨d,h1,h2⟩
    have hstep:(M.delE d₀).tG.Reachable a b:=by
      by_cases hd0:d=d₀
      . subst hd0;rw [← h1,← h2];exact hnb
      . by_cases hd1:d=M.rev d₀
        . subst hd1
          have ha:a=M.dst d₀:=h1.symm
          have hb:b=M.src d₀:=by rw [← h2,dst,M.rI]
          rw [ha,hb];exact hnb.symm
        . exact SimpleGraph.Adj.reachable ⟨⟨d,hd0,hd1⟩,h1,h2⟩
    exact hstep.trans ih
lemma reach_deleteEdge_or_endpoints (M:CM) (d₀:M.D) {x y:M.V}
    (h:M.tG.Reachable x y) :
    (M.delE d₀).tG.Reachable x y ∨((M.delE d₀).tG.Reachable x (M.src d₀) ∧(M.delE d₀).tG.Reachable (M.dst d₀) y) ∨((M.delE d₀).tG.Reachable x (M.dst d₀) ∧(M.delE d₀).tG.Reachable (M.src d₀) y):=by
  rcases h with ⟨p⟩
  induction p with
  | nil=>exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons a b c hab _ ih =>
    rcases hab with ⟨d,h1,h2⟩
    by_cases hd0:d=d₀
    . subst hd0
      have ha:a=M.src d:=h1.symm;have hb:b=M.dst d:=h2.symm;subst ha;subst hb;rcases ih with hbc|⟨hbu,hvc⟩|⟨hbv,huc⟩
      . exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _,hbc⟩)
      . exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _,hvc⟩)
      . exact Or.inl huc
    . by_cases hd1:d=M.rev d₀
      . subst hd1
        have ha:a=M.dst d₀:=h1.symm
        have hb:b=M.src d₀:=by rw [← h2,dst,M.rI]
        subst ha;subst hb;rcases ih with hbc|⟨hbu,hvc⟩|⟨hbv,huc⟩
        . exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _,hbc⟩)
        . exact Or.inl hvc
        . exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _,huc⟩)
      . have hab':(M.delE d₀).tG.Reachable a b :=
          SimpleGraph.Adj.reachable ⟨⟨d,hd0,hd1⟩,h1,h2⟩
        rcases ih with hbc|⟨hbu,hvc⟩|⟨hbv,huc⟩
        . exact Or.inl (hab'.trans hbc)
        . exact Or.inr (Or.inl ⟨hab'.trans hbu,hvc⟩)
        . exact Or.inr (Or.inr ⟨hab'.trans hbv,huc⟩)
lemma nCdE (M:CM) (d₀:M.D) :
    (¬ M.iBr d₀→ (M.delE d₀).nC=M.nC) ∧(M.iBr d₀→ (M.delE d₀).nC=M.nC+1):=by
  let M':=M.delE d₀
  let mapC:M'.tG.ConnectedComponent→ M.tG.ConnectedComponent :=
    Quot.lift (fun v=>M.tG.connectedComponentMk v) (fun _ _ h =>
      Quot.sound (h.mono (M.deleteEdge_toGraph_le d₀)))
  have hmap_mk:∀ v:M.V,mapC (M'.tG.connectedComponentMk v) =
      M.tG.connectedComponentMk v:=fun _=>rfl
  have hsurj:Function.Surjective mapC:=by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with|_ v =>
    exact ⟨M'.tG.connectedComponentMk v,rfl⟩
  constructor
  . intro hnb
    have hinj:Function.Injective mapC:=by
      intro c1 c2 hEq
      induction c1 using SimpleGraph.ConnectedComponent.ind with|_ u =>
      induction c2 using SimpleGraph.ConnectedComponent.ind with|_ v =>
      have hr:M.tG.Reachable u v:=SimpleGraph.ConnectedComponent.exact hEq;exact SimpleGraph.ConnectedComponent.sound (M.reach_deleteEdge_of_reach_not_bridge d₀ hnb hr)
    unfold nC;exact Fintype.card_congr (Equiv.ofBijective mapC ⟨hinj,hsurj⟩)
  . intro hbr
    let cu:=M'.tG.connectedComponentMk (M.src d₀);let cv:=M'.tG.connectedComponentMk (M.dst d₀)
    have hcuv:cu≠cv:=fun h=>hbr (SimpleGraph.ConnectedComponent.exact h)
    have hmap_uv:mapC cu=mapC cv:=by
      rw [hmap_mk,hmap_mk]
      exact SimpleGraph.ConnectedComponent.sound
        (SimpleGraph.Adj.reachable ⟨d₀,rfl,rfl⟩)
    let f:{c:M'.tG.ConnectedComponent // c≠cv}→ M.tG.ConnectedComponent :=
      fun c=>mapC c.1
    have hbij:Function.Bijective f:=by
      constructor
      . intro c1 c2 hEq
        apply Subtype.ext;rcases c1 with ⟨c1,hc1⟩;rcases c2 with ⟨c2,hc2⟩
        induction c1 using SimpleGraph.ConnectedComponent.ind with|_ x =>
        induction c2 using SimpleGraph.ConnectedComponent.ind with|_ y =>
        have hr:M.tG.Reachable x y:=SimpleGraph.ConnectedComponent.exact hEq;rcases M.reach_deleteEdge_or_endpoints d₀ hr with hxy|⟨hxu,hvy⟩|⟨hxv,huy⟩
        . exact SimpleGraph.ConnectedComponent.sound hxy
        . exfalso;exact hc2 (SimpleGraph.ConnectedComponent.sound hvy.symm)
        . exfalso;exact hc1 (SimpleGraph.ConnectedComponent.sound hxv)
      . intro c
        induction c using SimpleGraph.ConnectedComponent.ind with|_ x =>
        by_cases hxv:M'.tG.connectedComponentMk x=cv
        . refine ⟨⟨cu,hcuv⟩,?_⟩
          show mapC cu=M.tG.connectedComponentMk x
          rw [hmap_uv,← hxv,hmap_mk]
        . exact ⟨⟨M'.tG.connectedComponentMk x,hxv⟩,rfl⟩
    unfold nC;change Fintype.card M'.tG.ConnectedComponent=Fintype.card M.tG.ConnectedComponent+1;have hc1:=card_subtype_ne_add_one cv;have hc2:=Fintype.card_congr (Equiv.ofBijective f hbij);omega
lemma isBridge_of_rot_eq_self (M:CM) (d₀:M.D) (hr:M.rot d₀=d₀) :
    M.iBr d₀:=by
  intro ⟨p⟩
  generalize hv:M.dst d₀=v at p
  cases p with
  | nil=>exact M.no_loop d₀ hv
  | @cons u w _ huw _ =>
    rcases huw with ⟨d,h1,_⟩;exact d.2.1 ((M.rEsI d₀).mp hr d.1 h1)
lemma isBridge_rev_iff (M:CM) (d₀:M.D) :
    M.iBr (M.rev d₀)↔ M.iBr d₀:=by
  have heq:(M.delE (M.rev d₀)).tG=(M.delE d₀).tG:=by
    ext u v;constructor
    . rintro ⟨⟨d,h1,h2⟩,hs,hd⟩
      rw [M.rI] at h2;exact ⟨⟨d,h2,h1⟩,hs,hd⟩
    . rintro ⟨⟨d,h1,h2⟩,hs,hd⟩
      exact ⟨⟨d,h2,by rw [M.rI];exact h1⟩,hs,hd⟩
  unfold iBr;rw [heq];have h1:M.src (M.rev d₀)=M.dst d₀:=rfl
  have h2:M.dst (M.rev d₀)=M.src d₀:=by simp [dst,M.rI]
  rw [h1,h2]
  exact ⟨fun h hr=>h hr.symm,fun h hr=>h hr.symm⟩
lemma same_face_of_isBridge (M:CM) (d₀:M.D) (hbr:M.iBr d₀) :
    (pS M.fN).r d₀ (M.rev d₀):=by
  by_contra hnot
  let M':=M.delE d₀;let u:=M.src d₀;let v:=M.dst d₀
  let S:M.V→ Prop:=fun w=>M'.tG.Reachable u w
  have hSu:S u:=SimpleGraph.Reachable.refl u;have hSv:¬ S v:=hbr
  have hinv:∀ k:ℕ,¬ S (M.dst ((M.fN ^ k) d₀)):=by
    intro k
    induction k with
    | zero=>simpa [S,v] using hSv
    | succ k ih =>
      set d:=(M.fN ^ k) d₀;set d':=M.fN d
      have hd'_eq:(M.fN ^ (k+1)) d₀=d':=by rw [pow_succ',Pma]
      rw [hd'_eq]
      have hsrc_d':M.src d'=M.dst d:=by simp [d',fN,M.sR,dst]
      have hne0:d'≠d₀:=fun h=>ih (by rw [← hsrc_d',h];exact hSu)
      have hne1:d'≠M.rev d₀:=fun h =>
        hnot ((pSn M.fN d₀ (M.rev d₀)).mpr ⟨k+1,hd'_eq.trans h⟩)
      have hadj':M'.tG.Adj (M.src d') (M.dst d') :=
        ⟨⟨d',hne0,hne1⟩,rfl,rfl⟩
      intro hSdst;exact ih (by rw [← hsrc_d'];exact hSdst.trans (SimpleGraph.Adj.reachable hadj').symm)
  have hfin:IsOfFinOrder M.fN:=isOfFinOrder_of_finite M.fN;set o:=orderOf M.fN
  have ho:0 < o:=orderOf_pos_iff.mpr hfin
  set x:=(M.fN ^ (o - 1)) d₀
  have hfx:M.fN x=d₀:=by
    have:(M.fN ^ o) d₀=d₀:=by rw [pow_orderOf_eq_one];rfl
    rw [show o=(o - 1)+1 by omega,pow_succ',Pma] at this
    exact this
  have hdst_x:M.dst x=u:=by
    have:M.src (M.fN x)=M.dst x:=by simp [fN,M.sR,dst]
    rw [← this,hfx]
  exact hinv (o - 1) (by rw [hdst_x];exact hSu)
lemma eS (M:CM) (d₀:M.D) :
    let M':=M.delE d₀
    ((M.iBr d₀∨¬ (pS M.fN).r d₀ (M.rev d₀)) →
      (Fintype.card M'.V:ℤ)+M'.nF - M'.nE - 2*M'.nC =
      (Fintype.card M.V:ℤ)+M.nF - M.nE - 2*M.nC) ∧((¬ M.iBr d₀∧(pS M.fN).r d₀ (M.rev d₀)) →
      (Fintype.card M'.V:ℤ)+M'.nF - M'.nE - 2*M'.nC =
      (Fintype.card M.V:ℤ)+M.nF - M.nE - 2*M.nC+2):=by
  intro M';have hV:Fintype.card M'.V=Fintype.card M.V:=rfl;have hE:M'.nE+1=M.nE:=M.nEdE d₀;have horb:=M.nOdE d₀;have hiso:=M.nIdE d₀;have hcmp:=M.nCdE d₀
  change (M.rot d₀=d₀∧M.rot (M.rev d₀)=M.rev d₀→ nO M'.fN+1=nO M.fN) ∧(M.rot d₀=d₀∧M.rot (M.rev d₀)≠M.rev d₀→ nO M'.fN=nO M.fN) ∧(M.rot d₀≠d₀∧M.rot (M.rev d₀)=M.rev d₀→ nO M'.fN=nO M.fN) ∧(M.rot d₀≠d₀∧M.rot (M.rev d₀)≠M.rev d₀ →
      ((pS M.fN).r d₀ (M.rev d₀)→ nO M'.fN=nO M.fN+1) ∧(¬(pS M.fN).r d₀ (M.rev d₀)→ nO M'.fN+1=nO M.fN)) at horb
  change (M.rot d₀=d₀∧M.rot (M.rev d₀)=M.rev d₀→ M'.nI=M.nI+2) ∧(M.rot d₀=d₀∧M.rot (M.rev d₀)≠M.rev d₀→ M'.nI=M.nI+1) ∧(M.rot d₀≠d₀∧M.rot (M.rev d₀)=M.rev d₀→ M'.nI=M.nI+1) ∧(M.rot d₀≠d₀∧M.rot (M.rev d₀)≠M.rev d₀→ M'.nI=M.nI) at hiso
  change (¬M.iBr d₀→ M'.nC=M.nC)∧(M.iBr d₀→ M'.nC=M.nC+1) at hcmp;set d₁:=M.rev d₀
  by_cases hr0:M.rot d₀=d₀<;>by_cases hr1:M.rot d₁=d₁
  . have hbr:M.iBr d₀:=M.isBridge_of_rot_eq_self d₀ hr0
    have h1:=horb.1 ⟨hr0,hr1⟩;have h2:=hiso.1 ⟨hr0,hr1⟩;have h3:=hcmp.2 hbr
    have hF:M'.nF=M.nF+1:=by unfold nF;omega
    exact ⟨fun _=>by omega,fun h=>absurd hbr h.1⟩
  . have hbr:M.iBr d₀:=M.isBridge_of_rot_eq_self d₀ hr0
    have h1:=horb.2.1 ⟨hr0,hr1⟩;have h2:=hiso.2.1 ⟨hr0,hr1⟩;have h3:=hcmp.2 hbr
    have hF:M'.nF=M.nF+1:=by unfold nF;omega
    exact ⟨fun _=>by omega,fun h=>absurd hbr h.1⟩
  . have hbr:M.iBr d₀:=(M.isBridge_rev_iff d₀).mp (M.isBridge_of_rot_eq_self d₁ hr1)
    have h1:=horb.2.2.1 ⟨hr0,hr1⟩;have h2:=hiso.2.2.1 ⟨hr0,hr1⟩;have h3:=hcmp.2 hbr
    have hF:M'.nF=M.nF+1:=by unfold nF;omega
    exact ⟨fun _=>by omega,fun h=>absurd hbr h.1⟩
  . have h1:=horb.2.2.2 ⟨hr0,hr1⟩
    have h2:=hiso.2.2.2 ⟨hr0,hr1⟩;constructor
    . rintro (hbr|hdiff)
      . have hsame:=M.same_face_of_isBridge d₀ hbr
        have h1':=h1.1 hsame;have h3:=hcmp.2 hbr
        have hF:M'.nF=M.nF+1:=by unfold nF;omega
        omega
      . have hnb:¬ M.iBr d₀:=fun hbr=>hdiff (M.same_face_of_isBridge d₀ hbr)
        have h1':=h1.2 hdiff;have h3:=hcmp.1 hnb
        have hF:M'.nF+1=M.nF:=by unfold nF;omega
        omega
    . rintro ⟨hnb,hsame⟩
      have h1':=h1.1 hsame;have h3:=hcmp.1 hnb
      have hF:M'.nF=M.nF+1:=by unfold nF;omega
      omega
lemma eB (M:CM) (hE:M.nE=0) :
    Fintype.card M.V+M.nF=M.nE+2*M.nC:=by
  have hD0:Fintype.card M.D=0:=by have:=M.e2;omega
  have hemp:IsEmpty M.D:=Fintype.card_eq_zero_iff.mp hD0
  have horb0:nO M.fN=0:=by
    unfold nO;rw [Fintype.card_eq_zero_iff]
    exact ⟨fun q=>Quotient.inductionOn q fun d=>hemp.false d⟩
  have hiso:M.nI=Fintype.card M.V:=by
    unfold nI
    have heq:{v:M.V // M.iIs v}≃M.V:={
      toFun:=Subtype.val
      invFun:=fun v=>⟨v,fun d=>hemp.elim d⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
    exact Fintype.card_congr heq
  have hcmp:M.nC=Fintype.card M.V:=by
    unfold nC
    have hbij:Function.Bijective M.tG.connectedComponentMk:=by
      constructor
      . intro u v hEq
        obtain ⟨p⟩:=SimpleGraph.ConnectedComponent.exact hEq
        cases p with
        | nil=>rfl
        | @cons _ _ _ hab _=>rcases hab with ⟨d,_,_⟩;exact hemp.elim d
      . intro c
        induction c using SimpleGraph.ConnectedComponent.ind with|_ v=>exact ⟨v,rfl⟩
    exact (Fintype.card_congr (Equiv.ofBijective _ hbij)).symm
  unfold nF;omega
theorem eL (M:CM) :
    Fintype.card M.V+M.nF≤ M.nE+2*M.nC:=by
  suffices ∀ k:ℕ,∀ M:CM,M.nE=k →
      Fintype.card M.V+M.nF≤ M.nE+2*M.nC from this M.nE M rfl
  intro k
  induction k with
  | zero =>
    intro M hE;exact le_of_eq (M.eB hE)
  | succ k ih =>
    intro M hE
    have hDpos:0 < Fintype.card M.D:=by have:=M.e2;omega
    obtain ⟨d₀⟩:=Fintype.card_pos_iff.mp hDpos
    have hE':(M.delE d₀).nE=k:=by
      have:=M.nEdE d₀;omega
    have hIH:=ih (M.delE d₀) hE';have hst:=M.eS d₀
    by_cases hcond:M.iBr d₀∨¬ (pS M.fN).r d₀ (M.rev d₀)
    . have heq:=hst.1 hcond;omega
    . push Not at hcond
      have heq:=hst.2 hcond;omega
def iSph (M:CM):Prop :=
  Fintype.card M.V+M.nF=M.nE+2*M.nC
lemma sph_dE (M:CM) (hsph:M.iSph) (d₀:M.D) :
    (M.delE d₀).iSph:=by
  have hle:=(M.delE d₀).eL;have hst:=M.eS d₀;unfold iSph at hsph ⊢
  by_cases hcond:M.iBr d₀∨¬ (pS M.fN).r d₀ (M.rev d₀)
  . have heq:=hst.1 hcond;omega
  . push Not at hcond
    have heq:=hst.2 hcond;omega
lemma sph_iBr (M:CM) (hsph:M.iSph) (d₀:M.D) :
    M.iBr d₀↔ (pS M.fN).r d₀ (M.rev d₀):=by
  constructor
  . exact M.same_face_of_isBridge d₀
  . intro hsame
    by_contra hnb
    have hle:=(M.delE d₀).eL;have hst:=(M.eS d₀).2 ⟨hnb,hsame⟩;unfold iSph at hsph;omega
def iSim (M:CM):Prop :=
  ∀ d₁ d₂:M.D,M.src d₁=M.src d₂→ M.dst d₁=M.dst d₂→ d₁=d₂
lemma dE_sim (M:CM) (hsim:M.iSim) (d₀:M.D) :
    (M.delE d₀).iSim:=by
  intro d₁ d₂ h1 h2;exact Subtype.ext (hsim d₁.1 d₂.1 h1 h2)
lemma nE_tGe (M:CM) (hsim:M.iSim) :
    M.nE=M.tG.edgeFinset.card:=by
  let f:M.D→ Sym2 M.V:=fun d=>s(M.src d,M.dst d)
  have hmem:∀ d:M.D,f d∈M.tG.edgeFinset:=fun d=>by
    rw [SimpleGraph.mem_edgeFinset];exact ⟨d,rfl,rfl⟩
  have hfib:∀ e∈M.tG.edgeFinset,(Finset.univ.filter fun d:M.D=>f d=e).card=2:=by
    intro e he;rw [SimpleGraph.mem_edgeFinset] at he
    cases e using Sym2.ind with|_ u v =>
    rcases he with ⟨d,h1,h2⟩
    have hset:(Finset.univ.filter fun x:M.D=>f x=s(u,v))={d,M.rev d}:=by
      ext x
      simp only [FmF,FmU,true_and,FmI,FmS,f,Sym2.eq_iff]
      constructor
      . rintro (⟨hx1,hx2⟩|⟨hx1,hx2⟩)
        . exact Or.inl (hsim x d (hx1.trans h1.symm) (hx2.trans h2.symm))
        . exact Or.inr (hsim x (M.rev d) (hx1.trans h2.symm) (by
            show M.src (M.rev x)=M.src (M.rev (M.rev d))
            rw [M.rI,h1];exact hx2))
      . rintro (rfl|rfl)
        . exact Or.inl ⟨h1,h2⟩
        . exact Or.inr ⟨h2,by simp [dst,M.rI,h1]⟩
    rw [hset,Finset.card_pair (M.rev_ne d).symm]
  have hsum:=Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=M.tG.edgeFinset)
    (f:=f) (fun d _=>hmem d)
  rw [FcU] at hsum
  have hsum2 : ∑ e∈M.tG.edgeFinset,(Finset.univ.filter fun d:M.D=>f d=e).card =
      2*M.tG.edgeFinset.card:=by
    rw [Finset.sum_congr rfl hfib,Finset.sum_const,smul_eq_mul,mul_comm]
  have h2E:=M.e2;omega
def dIV (M:CM) (v₀:M.V) (hv₀:M.iIs v₀):CM where
  V:={v:M.V // v≠v₀}
  fintypeV:=inferInstance
  decEqV:=inferInstance
  D:=M.D
  fintypeD:=M.fintypeD
  decEqD:=M.decEqD
  src:=fun d=>⟨M.src d,hv₀ d⟩
  rev:=M.rev
  rot:=M.rot
  rI:=M.rI
  rev_ne:=M.rev_ne
  sR:=fun d=>Subtype.ext (M.sR d)
  no_loop:=fun d h=>M.no_loop d (congrArg Subtype.val h)
  vC:=fun d₁ d₂ h=>M.vC d₁ d₂ (congrArg Subtype.val h)
lemma dIVp (M:CM) (v₀:M.V) (hv₀:M.iIs v₀) :
    let M':=M.dIV v₀ hv₀
    Fintype.card M'.V+1=Fintype.card M.V ∧M'.nE=M.nE ∧M'.nF+1=M.nF ∧M'.nC+1=M.nC ∧(M.iSim→ M'.iSim):=by
  intro M'
  refine ⟨card_subtype_ne_add_one v₀,rfl,?_,?_,?_⟩
  . have horb:nO M'.fN=nO M.fN:=rfl
    have hiso:M'.nI+1=M.nI:=by
      unfold nI
      have heq:{v:M'.V // M'.iIs v} ≃
          {x:{v:M.V // M.iIs v} // x≠⟨v₀,hv₀⟩}:={
        toFun:=fun x=>⟨⟨x.1.1,fun d h=>x.2 d (Subtype.ext h)⟩,fun h=>x.1.2 (congrArg Subtype.val h)⟩
        invFun:=fun x=>⟨⟨x.1.1,fun h=>x.2 (Subtype.ext h)⟩,fun d h=>x.1.2 d (congrArg Subtype.val h)⟩
        left_inv:=fun _=>rfl
        right_inv:=fun _=>rfl }
      rw [Fintype.card_congr heq];exact card_subtype_ne_add_one (⟨v₀,hv₀⟩:{v:M.V // M.iIs v})
    unfold nF;omega
  . unfold nC
    let c0:=M.tG.connectedComponentMk v₀
    have heq:M'.tG.ConnectedComponent≃{c:M.tG.ConnectedComponent // c≠c0}:=by
      let toF:M'.tG.ConnectedComponent→ {c:M.tG.ConnectedComponent // c≠c0} :=
        Quot.lift (fun v:M'.V=>⟨M.tG.connectedComponentMk v.1,by
          intro hEq;obtain ⟨p⟩:=SimpleGraph.ConnectedComponent.exact hEq;have hrev:=p.reverse
          generalize hu:v.1=u at hrev
          cases hrev with
          | nil=>exact v.2 hu
          | @cons _ _ _ hba _=>rcases hba with ⟨d',h1,_⟩;exact hv₀ d' h1⟩) (by
          intro u v hr;apply Subtype.ext;apply SimpleGraph.ConnectedComponent.sound;rcases hr with ⟨p⟩
          let hom:M'.tG →g M.tG:={
            toFun:=Subtype.val
            map_rel':=fun ⟨d,h1,h2⟩=>⟨d,congrArg Subtype.val h1,congrArg Subtype.val h2⟩ }
          exact ⟨p.map hom⟩)
      have hbij:Function.Bijective toF:=by
        constructor
        . intro c1 c2 hEq
          induction c1 using SimpleGraph.ConnectedComponent.ind with|_ u =>
          induction c2 using SimpleGraph.ConnectedComponent.ind with|_ v =>
          have hr:M.tG.Reachable u.1 v.1 :=
            SimpleGraph.ConnectedComponent.exact (congrArg Subtype.val hEq)
          apply SimpleGraph.ConnectedComponent.sound;rcases hr with ⟨p⟩
          suffices ∀ {a b:M.V} (q:M.tG.Walk a b) (ha:a≠v₀) (hb:b≠v₀),M'.tG.Reachable ⟨a,ha⟩ ⟨b,hb⟩ from this p u.2 v.2
          intro a b q
          induction q with
          | nil=>intro ha hb;exact SimpleGraph.Reachable.refl _
          | @cons a b c hab _ ih =>
            intro ha hc;rcases hab with ⟨d,h1,h2⟩
            have hb:b≠v₀:=fun h=>hv₀ (M.rev d) (h2.trans h)
            have hstep:M'.tG.Adj ⟨a,ha⟩ ⟨b,hb⟩ :=
              ⟨d,Subtype.ext h1,Subtype.ext h2⟩
            exact (SimpleGraph.Adj.reachable hstep).trans (ih hb hc)
        . rintro ⟨c,hc⟩
          induction c using SimpleGraph.ConnectedComponent.ind with|_ v =>
          have hv:v≠v₀:=fun h=>hc (by rw [h])
          exact ⟨M'.tG.connectedComponentMk ⟨v,hv⟩,rfl⟩
      exact Equiv.ofBijective toF hbij
    rw [Fintype.card_congr heq];exact card_subtype_ne_add_one c0
  . intro hsim d₁ d₂ h1 h2
    exact hsim d₁ d₂ (congrArg Subtype.val h1) (congrArg Subtype.val h2)
lemma fOc3 (M:CM) (hsim:M.iSim) (hdeg2:∀ d:M.D,M.rot d≠d)
    (q:Quotient (pS M.fN)) :
    3≤ (Finset.univ.filter fun d:M.D=>Quotient.mk (pS M.fN) d=q).card:=by
  induction q using Quotient.ind with|_ d =>
  let d1:=M.fN d;let d2:=M.fN d1
  have hne01:d≠d1:=by
    intro h;have hsrc:M.src d=M.src d1:=congrArg M.src h
    have hsrc1:M.src d1=M.dst d:=by simp [d1,fN,M.sR,dst]
    exact M.no_loop d (hsrc1.symm.trans hsrc.symm)
  have hne12:d1≠d2:=by
    intro h;have hsrc:M.src d1=M.src d2:=congrArg M.src h
    have hsrc2:M.src d2=M.dst d1:=by simp [d2,fN,M.sR,dst]
    exact M.no_loop d1 (hsrc2.symm.trans hsrc.symm)
  have hne02:d≠d2:=by
    intro h
    have hsrc_d1:M.src d1=M.dst d:=by simp [d1,fN,M.sR,dst]
    have hdst_d1:M.dst d1=M.src d:=by
      have hsrc2:M.src d2=M.dst d1:=by simp [d2,fN,M.sR,dst]
      rw [← hsrc2,← h]
    have hd1_eq:d1=M.rev d:=hsim d1 (M.rev d) hsrc_d1 (by
      show M.src (M.rev d1)=M.src (M.rev (M.rev d))
      rw [M.rI];exact hdst_d1)
    exact hdeg2 (M.rev d) hd1_eq
  have hsub:({d,d1,d2} : Finset M.D) ⊆
      Finset.univ.filter fun x:M.D=>Quotient.mk (pS M.fN) x=Quotient.mk (pS M.fN) d:=by
    intro x hx;simp only [FmI,FmS] at hx;simp only [FmF,FmU,true_and];rcases hx with rfl|rfl|rfl
    . rfl
    . exact Quotient.sound ((pS M.fN).symm (permSetoid_apply_right M.fN d))
    . exact Quotient.sound ⟨-2,by
        show ((M.fN ^ (-2:ℤ)) (M.fN (M.fN d)))=d
        rw [show (-2:ℤ)=-(2:ℕ) by rfl,zpow_neg,zpow_natCast]
        have:M.fN (M.fN d)=(M.fN ^ (2:ℕ)) d:=by rw [pow_two,Pma]
        rw [this,← Pma,inv_mul_cancel];rfl⟩
  have h3:({d,d1,d2} : Finset M.D).card=3:=by rw [FcI (by simp [hne01,hne02]),FcI (by simp [hne12]),FcS]
  have hle:=Finset.card_le_card hsub;omega
theorem sph_eb (M:CM) (hsim:M.iSim) (hsph:M.iSph)
    (hV:3≤ Fintype.card M.V):M.nE≤ 3*Fintype.card M.V - 6:=by
  suffices ∀ n:ℕ,∀ M:CM,Fintype.card M.V=n→ M.iSim→ M.iSph →
      3≤ n→ M.nE≤ 3*n - 6 from this (Fintype.card M.V) M rfl hsim hsph hV
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M hVn hsim hsph hn3
    by_cases hV3:n=3
    . have hE:M.nE=M.tG.edgeFinset.card:=M.nE_tGe hsim
      have hdeg:=SimpleGraph.sum_degrees_eq_twice_card_edges M.tG
      have hle_deg:∀ v:M.V,M.tG.degree v≤ n - 1:=by
        intro v;rw [SimpleGraph.degree,SimpleGraph.neighborFinset_def]
        have hsub:(M.tG.neighborSet v).toFinset⊆Finset.univ.erase v:=by intro w hw;simp only [Set.mem_toFinset,SimpleGraph.mem_neighborSet] at hw;exact FmE.mpr ⟨(M.tG.ne_of_adj hw).symm,FmU w⟩
        have hc:=Finset.card_le_card hsub;rw [FcE (FmU v),FcU,hVn] at hc;exact hc
      have hsum : ∑ v:M.V,M.tG.degree v≤ ∑ _v:M.V,(n - 1) :=
        Finset.sum_le_sum fun v _=>hle_deg v
      rw [Finset.sum_const,FcU,hVn,smul_eq_mul] at hsum
      have hsum_val:n*(n - 1)=6:=by rw [hV3]
      omega
    . by_cases hiso:∃ v:M.V,M.iIs v
      . rcases hiso with ⟨v₀,hv₀⟩
        have hp:=M.dIVp v₀ hv₀;let M':=M.dIV v₀ hv₀
        change Fintype.card M'.V+1=Fintype.card M.V∧M'.nE=M.nE ∧M'.nF+1=M.nF∧M'.nC+1=M.nC∧(M.iSim→ M'.iSim) at hp
        have hsph':M'.iSph:=by unfold iSph at hsph ⊢;omega
        have hIH:=ih (n - 1) (by omega) M' (by omega) (hp.2.2.2.2 hsim) hsph' (by omega);omega
      . push Not at hiso
        by_cases hleaf:∃ d₀:M.D,M.rot d₀=d₀
        . rcases hleaf with ⟨d₀,hr0⟩
          let M1:=M.delE d₀;have hsph1:M1.iSph:=M.sph_dE hsph d₀;have hsim1:M1.iSim:=M.dE_sim hsim d₀
          have hiso1:M1.iIs (M.src d₀):=by intro d hd;exact d.2.1 ((M.rEsI d₀).mp hr0 d.1 hd)
          have hp:=M1.dIVp (M.src d₀) hiso1;let M2:=M1.dIV (M.src d₀) hiso1
          change Fintype.card M2.V+1=Fintype.card M1.V∧M2.nE=M1.nE ∧M2.nF+1=M1.nF∧M2.nC+1=M1.nC∧(M1.iSim→ M2.iSim) at hp
          have hsph2:M2.iSph:=by unfold iSph at hsph1 ⊢;omega
          have hE1:M1.nE+1=M.nE:=M.nEdE d₀;have hV1:Fintype.card M1.V=n:=hVn;have hIH:=ih (n - 1) (by omega) M2 (by omega) (hp.2.2.2.2 hsim1) hsph2 (by omega);omega
        . push Not at hleaf
          have hiso0:M.nI=0:=by
            unfold nI;rw [Fintype.card_eq_zero_iff]
            exact ⟨fun ⟨v,hv⟩=>hiso v hv⟩
          have hsum:=Finset.card_eq_sum_card_fiberwise (s:=Finset.univ)
            (t:=(Finset.univ:Finset (Quotient (pS M.fN))))
            (f:=Quotient.mk (pS M.fN)) (fun _ _=>FmU _)
          rw [FcU] at hsum
          have h3F:3*nO M.fN≤ Fintype.card M.D:=by
            rw [hsum]
            have hle:=Finset.sum_le_sum (s:=(Finset.univ:Finset (Quotient (pS M.fN))))
              (fun q _=>M.fOc3 hsim hleaf q)
            simp only [Finset.sum_const,FcU,smul_eq_mul] at hle;unfold nO;linarith
          have h2E:=M.e2
          have hCpos:1≤ M.nC:=by unfold nC;obtain ⟨v⟩:=Fintype.card_pos_iff.mp (by omega:0 < Fintype.card M.V);exact Fintype.card_pos_iff.mpr ⟨M.tG.connectedComponentMk v⟩
          unfold iSph nF at hsph;omega
def aFT (M:CM):Prop :=
  M.nI=0∧(∀ d:M.D,M.rot d≠d) ∧∀ d:M.D,M.fN (M.fN (M.fN d))=d
lemma aFT_e (M:CM) (hsim:M.iSim) (hsph:M.iSph)
    (hconn:M.nC=1) (hV:3≤ Fintype.card M.V) (hE:M.nE=3*Fintype.card M.V - 6) :
    M.aFT:=by
  have hiso:∀ v:M.V,¬ M.iIs v:=by
    intro v hv
    by_cases hV3:Fintype.card M.V=3
    . have hE0:M.nE=3:=by omega
      have hE_card:=M.nE_tGe hsim;have hdeg:=SimpleGraph.sum_degrees_eq_twice_card_edges M.tG
      have hdeg_v:M.tG.degree v=0:=by rw [SimpleGraph.degree,SimpleGraph.neighborFinset_def,Finset.card_eq_zero];ext w;simp only [Set.mem_toFinset,SimpleGraph.mem_neighborSet,Finset.notMem_empty,iff_false];rintro ⟨d,h1,_⟩;exact hv d h1
      have hdeg_le:∀ w:M.V,M.tG.degree w≤ 1:=by
        intro w
        by_cases hwv:w=v
        . rw [hwv,hdeg_v];omega
        . rw [SimpleGraph.degree,SimpleGraph.neighborFinset_def]
          have hsub:(M.tG.neighborSet w).toFinset⊆(Finset.univ.erase w).erase v:=by
            intro x hx;simp only [Set.mem_toFinset,SimpleGraph.mem_neighborSet] at hx;have hxw:x≠w:=(M.tG.ne_of_adj hx).symm
            have hxv:x≠v:=fun h=>by rcases hx with ⟨d,_,h2⟩;exact hv (M.rev d) (h2.trans h)
            exact FmE.mpr ⟨hxv,FmE.mpr ⟨hxw,FmU x⟩⟩
          have hc:=Finset.card_le_card hsub
          rw [FcE (FmE.mpr ⟨Ne.symm hwv,FmU v⟩),FcE (FmU w),FcU,hV3] at hc
          exact hc
      have hsum : ∑ w:M.V,M.tG.degree w≤ ∑ _w:M.V,1 :=
        Finset.sum_le_sum fun w _=>hdeg_le w
      rw [Finset.sum_const,FcU,hV3,smul_eq_mul] at hsum;omega
    . have hp:=M.dIVp v hv
      let M':=M.dIV v hv
      change Fintype.card M'.V+1=Fintype.card M.V∧M'.nE=M.nE ∧M'.nF+1=M.nF∧M'.nC+1=M.nC∧(M.iSim→ M'.iSim) at hp
      have hsph':M'.iSph:=by unfold iSph at hsph ⊢;omega
      have hb:=M'.sph_eb (hp.2.2.2.2 hsim) hsph' (by omega);omega
  have hleaf:∀ d₀:M.D,M.rot d₀≠d₀:=by
    intro d₀ hr0
    by_cases hV3:Fintype.card M.V=3
    . have hE0:M.nE=3:=by omega
      have hE_card:=M.nE_tGe hsim;have hdeg:=SimpleGraph.sum_degrees_eq_twice_card_edges M.tG
      have hdeg0:M.tG.degree (M.src d₀)≤ 1:=by
        rw [SimpleGraph.degree,SimpleGraph.neighborFinset_def]
        have hsub:(M.tG.neighborSet (M.src d₀)).toFinset⊆{M.dst d₀}:=by intro w hw;simp only [Set.mem_toFinset,SimpleGraph.mem_neighborSet,FmS] at hw ⊢;rcases hw with ⟨d,h1,h2⟩;rw [← h2,(M.rEsI d₀).mp hr0 d h1]
        exact (Finset.card_le_card hsub).trans (by simp)
      have hdeg_le:∀ w:M.V,M.tG.degree w≤ 2:=by
        intro w;rw [SimpleGraph.degree,SimpleGraph.neighborFinset_def]
        have hsub:(M.tG.neighborSet w).toFinset⊆Finset.univ.erase w:=by intro x hx;simp only [Set.mem_toFinset,SimpleGraph.mem_neighborSet] at hx;exact FmE.mpr ⟨(M.tG.ne_of_adj hx).symm,FmU x⟩
        have hc:=Finset.card_le_card hsub;rw [FcE (FmU w),FcU,hV3] at hc;exact hc
      have hsum : ∑ w:M.V,M.tG.degree w =
          M.tG.degree (M.src d₀)+∑ w∈Finset.univ.erase (M.src d₀),M.tG.degree w :=
        (Finset.add_sum_erase Finset.univ _ (FmU _)).symm
      have hsum2 : ∑ w∈Finset.univ.erase (M.src d₀),M.tG.degree w ≤
          ∑ _w∈Finset.univ.erase (M.src d₀),2 :=
        Finset.sum_le_sum fun w _=>hdeg_le w
      rw [Finset.sum_const,FcE (FmU _),FcU,hV3,smul_eq_mul] at hsum2
      omega
    . let M1:=M.delE d₀
      have hsph1:M1.iSph:=M.sph_dE hsph d₀;have hsim1:M1.iSim:=M.dE_sim hsim d₀
      have hiso1:M1.iIs (M.src d₀):=fun d hd=>d.2.1 ((M.rEsI d₀).mp hr0 d.1 hd)
      have hp:=M1.dIVp (M.src d₀) hiso1;let M2:=M1.dIV (M.src d₀) hiso1
      change Fintype.card M2.V+1=Fintype.card M1.V∧M2.nE=M1.nE ∧M2.nF+1=M1.nF∧M2.nC+1=M1.nC∧(M1.iSim→ M2.iSim) at hp
      have hsph2:M2.iSph:=by unfold iSph at hsph1 ⊢;omega
      have hE1:M1.nE+1=M.nE:=M.nEdE d₀;have hV1:Fintype.card M1.V=Fintype.card M.V:=rfl;have hb:=M2.sph_eb (hp.2.2.2.2 hsim1) hsph2 (by omega);omega
  have hiso0:M.nI=0:=by
    unfold nI;rw [Fintype.card_eq_zero_iff];exact ⟨fun ⟨v,hv⟩=>hiso v hv⟩
  refine ⟨hiso0,hleaf,?_⟩
  have hsum:=Finset.card_eq_sum_card_fiberwise (s:=Finset.univ)
    (t:=(Finset.univ:Finset (Quotient (pS M.fN))))
    (f:=Quotient.mk (pS M.fN)) (fun _ _=>FmU _)
  rw [FcU] at hsum;have h2E:=M.e2
  have h3F_eq : ∑ q:Quotient (pS M.fN),(Finset.univ.filter fun x:M.D=>Quotient.mk (pS M.fN) x=q).card =
      ∑ _q:Quotient (pS M.fN),3:=by
    rw [← hsum,Finset.sum_const,FcU,smul_eq_mul];unfold iSph nF nO at hsph;omega
  have hall3:∀ q:Quotient (pS M.fN),(Finset.univ.filter fun x:M.D=>Quotient.mk (pS M.fN) x=q).card=3:=by
    intro q
    by_contra hne
    have hge:=M.fOc3 hsim hleaf q
    have hgt:3 < (Finset.univ.filter fun x:M.D=>Quotient.mk (pS M.fN) x=q).card:=by omega
    have hlt:=Finset.sum_lt_sum (s:=Finset.univ)
      (fun x _=>M.fOc3 hsim hleaf x)
      ⟨q,FmU q,hgt⟩
    omega
  intro d;let q:=Quotient.mk (pS M.fN) d;let d1:=M.fN d;let d2:=M.fN d1;let d3:=M.fN d2
  have hne01:d≠d1:=fun h=>M.no_loop d (by
    have h1:M.src d1=M.dst d:=by simp [d1,fN,M.sR,dst]
    exact h1.symm.trans (congrArg M.src h.symm))
  have hne12:d1≠d2:=fun h=>M.no_loop d1 (by
    have h1:M.src d2=M.dst d1:=by simp [d2,fN,M.sR,dst]
    exact h1.symm.trans (congrArg M.src h.symm))
  have hne02:d≠d2:=fun h=>by
    have h1:M.src d1=M.dst d:=by simp [d1,fN,M.sR,dst]
    have h2:M.dst d1=M.src d:=by
      have:M.src d2=M.dst d1:=by simp [d2,fN,M.sR,dst]
      exact this.symm.trans (congrArg M.src h.symm)
    exact hleaf (M.rev d) (hsim d1 (M.rev d) h1 (by
      show M.src (M.rev d1)=M.src (M.rev (M.rev d))
      rw [M.rI];exact h2))
  let orb:=Finset.univ.filter fun x:M.D=>Quotient.mk (pS M.fN) x=q
  have hmem0:d∈orb:=by simp [orb,q]
  have hmem1:d1∈orb:=by simp only [orb,FmF,FmU,true_and,q];exact Quotient.sound ((pS M.fN).symm (permSetoid_apply_right M.fN d))
  have hmem2:d2∈orb:=by
    simp only [orb,FmF,FmU,true_and,q]
    exact Quotient.sound ((pS M.fN).symm
      ((pS M.fN).trans (permSetoid_apply_right M.fN d)
        (permSetoid_apply_right M.fN d1)))
  have hmem3:d3∈orb:=by
    simp only [orb,FmF,FmU,true_and,q]
    exact Quotient.sound ((pS M.fN).symm
      ((pS M.fN).trans
        ((pS M.fN).trans (permSetoid_apply_right M.fN d)
          (permSetoid_apply_right M.fN d1))
        (permSetoid_apply_right M.fN d2)))
  have hsub:({d,d1,d2} : Finset M.D)⊆orb:=by intro x hx;simp only [FmI,FmS] at hx;rcases hx with rfl|rfl|rfl<;>assumption
  have hcard3:({d,d1,d2} : Finset M.D).card=3:=by rw [FcI (by simp [hne01,hne02]),FcI (by simp [hne12]),FcS]
  have heq_orb:({d,d1,d2} : Finset M.D)=orb :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard3,hall3 q])
  rw [← heq_orb] at hmem3;simp only [FmI,FmS] at hmem3;rcases hmem3 with h|h|h
  . exact h
  . exact absurd (M.fN.injective h) hne02.symm
  . exact absurd (M.fN.injective h) hne12.symm
def dAdj (M:CM) (f₁ f₂:Quotient (pS M.fN)):Prop :=
  ∃ d:M.D,Quotient.mk (pS M.fN) d=f₁ ∧Quotient.mk (pS M.fN) (M.rev d)=f₂
lemma dAdj_s (M:CM) {f₁ f₂:Quotient (pS M.fN)}
    (h:M.dAdj f₁ f₂):M.dAdj f₂ f₁:=by
  rcases h with ⟨d,h1,h2⟩;exact ⟨M.rev d,h2,by rw [M.rI];exact h1⟩
lemma dConn (M:CM) (hconn:M.tG.Preconnected) :
    ∀ f₁ f₂:Quotient (pS M.fN),Relation.ReflTransGen M.dAdj f₁ f₂:=by
  have hrot_step:∀ d:M.D,Relation.ReflTransGen M.dAdj
      (Quotient.mk (pS M.fN) d)
      (Quotient.mk (pS M.fN) (M.rot d)):=by
    intro d
    have heq:Quotient.mk (pS M.fN) (M.rev d) =
        Quotient.mk (pS M.fN) (M.rot d):=by
      apply Quotient.sound;exact ⟨1,by show M.fN (M.rev d)=M.rot d;simp [fN,M.rI]⟩
    rw [← heq];exact Relation.ReflTransGen.single ⟨d,rfl,rfl⟩
  have hsame_src:∀ d₁ d₂:M.D,M.src d₁=M.src d₂ →
      Relation.ReflTransGen M.dAdj
        (Quotient.mk (pS M.fN) d₁)
        (Quotient.mk (pS M.fN) d₂):=by
    intro d₁ d₂ hsrc;obtain ⟨k,hk⟩:=(pSn M.rot d₁ d₂).mp (M.vC d₁ d₂ hsrc);rw [← hk]
    suffices ∀ m:ℕ,Relation.ReflTransGen M.dAdj
        (Quotient.mk (pS M.fN) d₁)
        (Quotient.mk (pS M.fN) ((M.rot ^ m) d₁)) from this k
    intro m
    induction m with
    | zero=>exact Relation.ReflTransGen.refl
    | succ m ih =>
      rw [pow_succ',Pma];exact ih.trans (hrot_step _)
  intro f₁ f₂
  induction f₁ using Quotient.ind with|_ d₁ =>
  induction f₂ using Quotient.ind with|_ d₂ =>
  obtain ⟨p⟩:=hconn (M.src d₁) (M.src d₂)
  suffices ∀ {u v:M.V} (p:M.tG.Walk u v) (x y:M.D),M.src x=u→ M.src y=v →
      Relation.ReflTransGen M.dAdj
        (Quotient.mk (pS M.fN) x)
        (Quotient.mk (pS M.fN) y) from this p d₁ d₂ rfl rfl
  intro u v p
  induction p with
  | nil=>intro x y hx hy;exact hsame_src x y (hx.trans hy.symm)
  | @cons a b c hab _ ih =>
    intro x y hx hy;rcases hab with ⟨e,he1,he2⟩;have h1:=hsame_src x e (hx.trans he1.symm)
    have h2:Relation.ReflTransGen M.dAdj
        (Quotient.mk (pS M.fN) e)
        (Quotient.mk (pS M.fN) (M.rev e)) :=
      Relation.ReflTransGen.single ⟨e,rfl,rfl⟩
    have h3:=ih (M.rev e) y he2 hy;exact (Relation.ReflTransGen.trans h1 h2).trans h3
end CM
end M85
namespace M85
open Classical
local instance (M:CM):Fintype M.V:=M.fintypeV
local instance (M:CM):DecidableEq M.V:=M.decEqV
local instance (M:CM):Fintype M.D:=M.fintypeD
local instance (M:CM):DecidableEq M.D:=M.decEqD
abbrev K4:=ZMod 2×ZMod 2
lemma k4as (x:K4):x+x=0:=by
  rcases x with ⟨a,b⟩
  fin_cases a<;>fin_cases b<;>rfl
lemma k4ez (x y:K4):x+y=0↔ x=y:=by
  rcases x with ⟨a1,b1⟩;rcases y with ⟨a2,b2⟩
  fin_cases a1<;>fin_cases b1<;>fin_cases a2<;>fin_cases b2<;>decide
lemma k4cl (x y:K4):x+(x+y)=y:=by rw [← add_assoc,k4as,zero_add]
lemma k4_add_cancel_right (x y:K4):(x+y)+y=x:=by rw [add_assoc,k4as,add_zero]
def f3K (c:Fin 3):K4 :=
  match c with
  | 0=>(0,1)
  | 1=>(1,0)
  | 2=>(1,1)
def K3f (x:K4):Fin 3 :=
  if x=(0,1) then 0 else if x=(1,0) then 1 else 2
lemma f3nz (c:Fin 3):f3K c≠0:=by
  fin_cases c<;>decide
lemma k3f3 (c:Fin 3):K3f (f3K c)=c:=by
  fin_cases c<;>decide
lemma f3k3 {x:K4} (hx:x≠0):f3K (K3f x)=x:=by
  rcases x with ⟨a,b⟩
  fin_cases a<;>fin_cases b<;>first|exact absurd rfl hx|decide
lemma f3in:Function.Injective f3K:=by intro a b h;have:=congrArg K3f h;simpa [k3f3] using this
lemma f3rb (a b c:Fin 3) :
    (a≠b∧b≠c∧c≠a)↔ f3K a+f3K b+f3K c=0:=by
  fin_cases a<;>fin_cases b<;>fin_cases c<;>decide
namespace CM
noncomputable def fO (M:CM) (d₀:M.D):Finset M.D :=
  Finset.univ.filter fun d=>(pS M.fN).r d₀ d
lemma mfO (M:CM) (d₀ d:M.D) :
    d∈M.fO d₀↔ (pS M.fN).r d₀ d:=by
  simp [fO]
lemma faceOrbitFinset_eq_of_rel (M:CM) {d₁ d₂:M.D}
    (h:(pS M.fN).r d₁ d₂) :
    M.fO d₁=M.fO d₂:=by
  ext d;simp only [mfO]
  exact ⟨fun h1=>(pS M.fN).trans ((pS M.fN).symm h) h1,fun h2=>(pS M.fN).trans h h2⟩
lemma sFO_cb (M:CM) (φ : M.V→ K4) (d₀:M.D) :
    ∑ d∈M.fO d₀,(φ (M.src d)+φ (M.dst d))=0:=by
  rw [Finset.sum_add_distrib]
  have hdst:∀ d:M.D,M.dst d=M.src (M.fN d):=fun d=>by
    simp [fN,M.sR,dst]
  have hperm : ∑ d∈M.fO d₀,φ (M.dst d) =
      ∑ d∈M.fO d₀,φ (M.src d):=by
    simp_rw [hdst]
    refine Finset.sum_bij (fun d _=>M.fN d) ?_ ?_ ?_ (fun _ _=>rfl)
    . intro d hd
      rw [mfO] at hd ⊢;exact (pS M.fN).trans hd (permSetoid_apply_right M.fN d)
    . intro d₁ _ d₂ _ h;exact M.fN.injective h
    . intro d hd
      refine ⟨M.fN.symm d,?_,M.fN.apply_symm_apply d⟩
      rw [mfO] at hd ⊢
      have hback:(pS M.fN).r d (M.fN.symm d) :=
        ⟨-1,by show (M.fN ^ (-1:ℤ)) d=M.fN.symm d;rw [zpow_neg_one];rfl⟩
      exact (pS M.fN).trans hd hback
  rw [hperm,k4as]
lemma fInt (M:CM) (hbr:∀ d:M.D,M.iBr d)
    (w:M.D→ K4) (hw:∀ d,w (M.rev d)=w d) :
    ∃ φ : M.V→ K4,∀ d:M.D,φ (M.src d)+φ (M.dst d)=w d:=by
  suffices ∀ k:ℕ,∀ M:CM,M.nE=k→ (∀ d:M.D,M.iBr d) →
      ∀ (w:M.D→ K4),(∀ d,w (M.rev d)=w d) →
      ∃ φ : M.V→ K4,∀ d:M.D,φ (M.src d)+φ (M.dst d)=w d
    from this M.nE M rfl hbr w hw
  intro k
  induction k with
  | zero =>
    intro M hE _ _ _
    have hD0:Fintype.card M.D=0:=by have:=M.e2;omega
    have hemp:IsEmpty M.D:=Fintype.card_eq_zero_iff.mp hD0
    exact ⟨fun _=>0,fun d=>hemp.elim d⟩
  | succ k ih =>
    intro M hE hbr w hw
    have hDpos:0 < Fintype.card M.D:=by have:=M.e2;omega
    obtain ⟨d₀⟩:=Fintype.card_pos_iff.mp hDpos;let M':=M.delE d₀
    have hE':M'.nE=k:=by
      have:=M.nEdE d₀
      change M'.nE+1=M.nE at this;omega
    have hbr':∀ d:M'.D,M'.iBr d:=by
      intro d hr;apply hbr d.1
      have hle:(M'.delE d).tG≤ (M.delE d.1).tG:=by
        intro u v ⟨e,h1,h2⟩
        exact ⟨⟨e.1.1,fun h=>e.2.1 (Subtype.ext h),fun h=>e.2.2 (Subtype.ext h)⟩,h1,h2⟩
      exact hr.mono hle
    obtain ⟨φ',hφ'⟩:=ih M' hE' hbr' (fun d=>w d.1) (fun d=>hw d.1)
    let shift:K4:=φ' (M.src d₀)+φ' (M.dst d₀)+w d₀
    let φ : M.V→ K4:=fun v =>
      if M'.tG.Reachable (M.dst d₀) v then φ' v+shift else φ' v
    refine ⟨φ,fun d=>?_⟩
    by_cases hd0:d=d₀
    . subst hd0
      have h1:¬ M'.tG.Reachable (M.dst d) (M.src d):=fun hr=>hbr d hr.symm
      have h2:M'.tG.Reachable (M.dst d) (M.dst d):=SimpleGraph.Reachable.refl _;simp only [φ,h1,h2,↓reduceIte,shift]
      calc φ' (M.src d)+(φ' (M.dst d)+(φ' (M.src d)+φ' (M.dst d)+w d))
          = (φ' (M.src d)+φ' (M.dst d))+((φ' (M.src d)+φ' (M.dst d))+w d):=by abel
        _=w d:=k4cl _ _
    . by_cases hd1:d=M.rev d₀
      . subst hd1
        have hsrc:M.src (M.rev d₀)=M.dst d₀:=rfl
        have hdst:M.dst (M.rev d₀)=M.src d₀:=by simp [dst,M.rI]
        have h1:¬ M'.tG.Reachable (M.dst d₀) (M.src d₀):=fun hr=>hbr d₀ hr.symm
        have h2:M'.tG.Reachable (M.dst d₀) (M.dst d₀):=SimpleGraph.Reachable.refl _;rw [hsrc,hdst,hw d₀];simp only [φ,h1,h2,↓reduceIte,shift]
        calc φ' (M.dst d₀)+(φ' (M.src d₀)+φ' (M.dst d₀)+w d₀)+φ' (M.src d₀)
            = (φ' (M.src d₀)+φ' (M.dst d₀))+((φ' (M.src d₀)+φ' (M.dst d₀))+w d₀):=by abel
          _=w d₀:=k4cl _ _
      . have hadj:M'.tG.Adj (M.src d) (M.dst d):=⟨⟨d,hd0,hd1⟩,rfl,rfl⟩
        have hiff:M'.tG.Reachable (M.dst d₀) (M.src d) ↔
            M'.tG.Reachable (M.dst d₀) (M.dst d) :=
          ⟨fun h=>h.trans (SimpleGraph.Adj.reachable hadj),fun h=>h.trans (SimpleGraph.Adj.reachable hadj).symm⟩
        have hw' : φ' (M.src d)+φ' (M.dst d)=w d:=hφ' ⟨d,hd0,hd1⟩
        by_cases hr:M'.tG.Reachable (M.dst d₀) (M.src d)
        . have hr2:M'.tG.Reachable (M.dst d₀) (M.dst d):=hiff.mp hr
          simp only [φ,hr,hr2,↓reduceIte]
          calc φ' (M.src d)+shift+(φ' (M.dst d)+shift)
              = (φ' (M.src d)+φ' (M.dst d))+(shift+shift):=by abel
            _=w d:=by rw [hw',k4as,add_zero]
        . have hr2:¬ M'.tG.Reachable (M.dst d₀) (M.dst d):=fun h=>hr (hiff.mpr h)
          simp only [φ,hr,hr2,↓reduceIte];exact hw'
theorem tInt (M:CM) (hsph:M.iSph) (w:M.D→ K4)
    (hw:∀ d,w (M.rev d)=w d)
    (hface:∀ d₀:M.D,∑ d∈M.fO d₀,w d=0) :
    ∃ φ : M.V→ K4,∀ d:M.D,φ (M.src d)+φ (M.dst d)=w d:=by
  suffices ∀ k:ℕ,∀ M:CM,M.nE=k→ M.iSph →
      ∀ (w:M.D→ K4),(∀ d,w (M.rev d)=w d) →
      (∀ d₀:M.D,∑ d∈M.fO d₀,w d=0) →
      ∃ φ : M.V→ K4,∀ d:M.D,φ (M.src d)+φ (M.dst d)=w d
    from this M.nE M rfl hsph w hw hface
  intro k
  induction k with
  | zero =>
    intro M hE _ _ _ _
    have hD0:Fintype.card M.D=0:=by have:=M.e2;omega
    have hemp:IsEmpty M.D:=Fintype.card_eq_zero_iff.mp hD0
    exact ⟨fun _=>0,fun d=>hemp.elim d⟩
  | succ k ih =>
    intro M hE hsph w hw hface
    by_cases hall_br:∀ d:M.D,M.iBr d
    . exact M.fInt hall_br w hw
    . push Not at hall_br
      rcases hall_br with ⟨d₀,hnb⟩;set d₁:=M.rev d₀
      have hdiff:¬ (pS M.fN).r d₀ d₁ :=
        fun hsame=>hnb ((M.sph_iBr hsph d₀).mpr hsame)
      have hr0:M.rot d₀≠d₀:=fun h=>hnb (M.isBridge_of_rot_eq_self d₀ h)
      have hr1:M.rot d₁≠d₁:=fun h =>
        hnb ((M.isBridge_rev_iff d₀).mp (M.isBridge_of_rot_eq_self d₁ h))
      have hE':(M.delE d₀).nE=k:=by
        have:=M.nEdE d₀;omega
      have hsph':(M.delE d₀).iSph:=M.sph_dE hsph d₀
      let R:Setoid (M.delE d₀).D:={
        r:=fun x y =>
          (pS M.fN).r x.1 y.1 ∨(((pS M.fN).r d₀ x.1∨(pS M.fN).r d₁ x.1) ∧((pS M.fN).r d₀ y.1∨(pS M.fN).r d₁ y.1))
        iseqv:={
          refl:=fun x=>Or.inl ((pS M.fN).refl x.1)
          symm:=by
            rintro x y (h|⟨h1,h2⟩)
            . exact Or.inl ((pS M.fN).symm h)
            . exact Or.inr ⟨h2,h1⟩
          trans:=by
            rintro x y z (h1|⟨hx,hy1⟩) (h2|⟨hy2,hz⟩)
            . exact Or.inl ((pS M.fN).trans h1 h2)
            . refine Or.inr ⟨?_,hz⟩
              rcases hy2 with h|h
              . exact Or.inl ((pS M.fN).trans h ((pS M.fN).symm h1))
              . exact Or.inr ((pS M.fN).trans h ((pS M.fN).symm h1))
            . refine Or.inr ⟨hx,?_⟩
              rcases hy1 with h|h
              . exact Or.inl ((pS M.fN).trans h h2)
              . exact Or.inr ((pS M.fN).trans h h2)
            . exact Or.inr ⟨hx,hz⟩ } }
      have hR_step:∀ x:(M.delE d₀).D,R.r x ((M.delE d₀).fN x):=by
        intro x;have hfn_val:((M.delE d₀).fN x).1=M.dRF d₀ (M.rev x.1):=rfl;unfold dRF at hfn_val
        by_cases h1:M.rot (M.rev x.1)=d₀
        . rw [if_pos h1] at hfn_val
          refine Or.inr ⟨Or.inl ⟨-1,?_⟩,Or.inr ⟨1,?_⟩⟩
          . have hfx:M.fN x.1=d₀:=h1
            have hinv:M.fN.symm (M.fN x.1)=x.1:=M.fN.symm_apply_apply x.1
            calc (M.fN ^ (-1:ℤ)) d₀=M.fN.symm d₀:=by rw [zpow_neg_one];rfl
              _=M.fN.symm (M.fN x.1):=congrArg M.fN.symm hfx.symm
              _=x.1:=hinv
          . show M.fN d₁=((M.delE d₀).fN x).1
            rw [hfn_val];simp [fN,d₁,M.rI]
        . rw [if_neg h1] at hfn_val
          by_cases h2:M.rot (M.rev x.1)=d₁
          . rw [if_pos h2] at hfn_val
            refine Or.inr ⟨Or.inr ⟨-1,?_⟩,Or.inl ⟨1,?_⟩⟩
            . have hfx:M.fN x.1=d₁:=h2
              have hinv:M.fN.symm (M.fN x.1)=x.1:=M.fN.symm_apply_apply x.1
              calc (M.fN ^ (-1:ℤ)) d₁=M.fN.symm d₁:=by rw [zpow_neg_one];rfl
                _=M.fN.symm (M.fN x.1):=congrArg M.fN.symm hfx.symm
                _=x.1:=hinv
            . show M.fN d₀=((M.delE d₀).fN x).1
              rw [hfn_val];simp [fN]
          . rw [if_neg h2] at hfn_val
            exact Or.inl ⟨1,by show M.fN x.1=((M.delE d₀).fN x).1;rw [hfn_val];rfl⟩
      have hfn_imp_R:∀ x y:(M.delE d₀).D,(pS (M.delE d₀).fN).r x y→ R.r x y:=by
        intro x y h;obtain ⟨n,rfl⟩:=(pSn (M.delE d₀).fN x y).mp h
        suffices ∀ (m:ℕ) (z:(M.delE d₀).D),R.r z (((M.delE d₀).fN ^ m) z) from this n x
        intro m
        induction m with
        | zero=>intro z;exact R.refl z
        | succ m ih =>
          intro z;rw [pow_succ,Pma];exact R.trans (hR_step z) (ih ((M.delE d₀).fN z))
      have hcard_R:Fintype.card (Quotient R)+1=nO M.fN:=by
        let q1:=Quotient.mk (pS M.fN) d₁;let q0:=Quotient.mk (pS M.fN) d₀
        have hq01:q0≠q1:=fun h=>hdiff (Quotient.exact h)
        let f:Quotient R→ {q:Quotient (pS M.fN) // q≠q1} :=
          Quotient.lift (fun x:(M.delE d₀).D =>
            if h:Quotient.mk (pS M.fN) x.1=q1 then ⟨q0,hq01⟩
            else ⟨Quotient.mk (pS M.fN) x.1,h⟩) (by
              intro x y hxy;rcases hxy with h|⟨hx,hy⟩
              . have heq:Quotient.mk (pS M.fN) x.1 =
                    Quotient.mk (pS M.fN) y.1:=Quotient.sound h
                by_cases h1:Quotient.mk (pS M.fN) x.1=q1
                . simp [h1,← heq]
                . simp [h1,← heq]
              . have hx':Quotient.mk (pS M.fN) x.1=q0 ∨Quotient.mk (pS M.fN) x.1=q1:=by
                  rcases hx with h|h
                  . exact Or.inl (Quotient.sound ((pS M.fN).symm h))
                  . exact Or.inr (Quotient.sound ((pS M.fN).symm h))
                have hy':Quotient.mk (pS M.fN) y.1=q0 ∨Quotient.mk (pS M.fN) y.1=q1:=by
                  rcases hy with h|h
                  . exact Or.inl (Quotient.sound ((pS M.fN).symm h))
                  . exact Or.inr (Quotient.sound ((pS M.fN).symm h))
                rcases hx' with hx'|hx'<;>rcases hy' with hy'|hy' <;>
                  simp [hx',hy',hq01])
        have hbij:Function.Bijective f:=by
          constructor
          . intro a b hEq
            induction a using Quotient.ind with|_ x =>
            induction b using Quotient.ind with|_ y =>
            apply Quotient.sound
            change (if h:Quotient.mk (pS M.fN) x.1=q1 then (⟨q0,hq01⟩:{q // q≠q1})
              else ⟨Quotient.mk (pS M.fN) x.1,h⟩) =
              (if h:Quotient.mk (pS M.fN) y.1=q1 then ⟨q0,hq01⟩
              else ⟨Quotient.mk (pS M.fN) y.1,h⟩) at hEq
            by_cases hx1:Quotient.mk (pS M.fN) x.1=q1 <;>
              by_cases hy1:Quotient.mk (pS M.fN) y.1=q1
            . exact Or.inl (Quotient.exact (hx1.trans hy1.symm))
            . simp only [hx1,hy1,↓reduceDIte] at hEq
              have hy0:Quotient.mk (pS M.fN) y.1=q0:=(congrArg Subtype.val hEq).symm;exact Or.inr ⟨Or.inr (Quotient.exact hx1.symm),Or.inl (Quotient.exact hy0.symm)⟩
            . simp only [hx1,hy1,↓reduceDIte] at hEq
              have hx0:Quotient.mk (pS M.fN) x.1=q0:=congrArg Subtype.val hEq;exact Or.inr ⟨Or.inl (Quotient.exact hx0.symm),Or.inr (Quotient.exact hy1.symm)⟩
            . simp only [hx1,hy1,↓reduceDIte] at hEq
              exact Or.inl (Quotient.exact (congrArg Subtype.val hEq))
          . rintro ⟨q,hq⟩
            induction q using Quotient.ind with|_ d =>
            by_cases hd0:d=d₀
            . have hne0:M.fN d₀≠d₀:=fun h=>M.no_loop d₀ (by
                have h1:M.src (M.fN d₀)=M.dst d₀:=by simp [fN,M.sR,dst]
                exact h1.symm.trans (congrArg M.src h))
              have hne1:M.fN d₀≠d₁:=hr1
              refine ⟨Quotient.mk R ⟨M.fN d₀,hne0,hne1⟩,?_⟩
              have hqeq:Quotient.mk (pS M.fN) (M.fN d₀)=q0 :=
                Quotient.sound ((pS M.fN).symm (permSetoid_apply_right M.fN d₀))
              apply Subtype.ext
              show (if h:Quotient.mk (pS M.fN) (M.fN d₀)=q1 then (⟨q0,hq01⟩:{q // q≠q1})
                else ⟨Quotient.mk (pS M.fN) (M.fN d₀),h⟩).1=Quotient.mk (pS M.fN) d
              rw [hd0];simp [hqeq,hq01,q0]
            . have hd1:d≠d₁:=fun h=>hq (by rw [h])
              refine ⟨Quotient.mk R ⟨d,hd0,hd1⟩,?_⟩
              show (if h:Quotient.mk (pS M.fN) d=q1 then (⟨q0,hq01⟩:{q // q≠q1})
                else ⟨Quotient.mk (pS M.fN) d,h⟩)=⟨Quotient.mk (pS M.fN) d,hq⟩
              simp [hq]
        rw [Fintype.card_congr (Equiv.ofBijective f hbij)];exact card_subtype_ne_add_one q1
      have horb_M':nO (M.delE d₀).fN+1=nO M.fN :=
        ((M.nOdE d₀).2.2.2 ⟨hr0,hr1⟩).2 hdiff
      let proj:Quotient (pS (M.delE d₀).fN)→ Quotient R :=
        Quotient.lift (Quotient.mk R) (fun _ _ h=>Quotient.sound (hfn_imp_R _ _ h))
      have hproj_surj:Function.Surjective proj:=fun q =>
        Quotient.inductionOn q fun x=>⟨Quotient.mk _ x,rfl⟩
      have hproj_bij:Function.Bijective proj:=by
        have hcard_eq:Fintype.card (Quotient (pS (M.delE d₀).fN))=Fintype.card (Quotient R):=by unfold nO at horb_M' hcard_R;omega
        exact (Fintype.bijective_iff_surjective_and_card proj).mpr ⟨hproj_surj,hcard_eq⟩
      have hR_iff:∀ x y:(M.delE d₀).D,(pS (M.delE d₀).fN).r x y↔ R.r x y:=by
        intro x y
        exact ⟨hfn_imp_R x y,fun h=>Quotient.exact (hproj_bij.1 (Quotient.sound h))⟩
      have hface':∀ x₀:(M.delE d₀).D,∑ x∈(M.delE d₀).fO x₀,w x.1=0:=by
        intro x₀
        by_cases hx01:(pS M.fN).r d₀ x₀.1∨(pS M.fN).r d₁ x₀.1
        . have hdisj:Disjoint (M.fO d₀) (M.fO d₁):=by
            rw [Finset.disjoint_left];intro d h1 h2;rw [mfO] at h1 h2;exact hdiff ((pS M.fN).trans h1 ((pS M.fN).symm h2))
          have hsum_eq : ∑ x∈(M.delE d₀).fO x₀,w x.1 =
              ∑ d∈(M.fO d₀).erase d₀,w d +∑ d∈(M.fO d₁).erase d₁,w d:=by
            have hdisj':Disjoint ((M.fO d₀).erase d₀) ((M.fO d₁).erase d₁) :=
              hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
            rw [← Finset.sum_union hdisj']
            refine Finset.sum_bij (fun x _=>x.1) ?_ (fun _ _ _ _ h=>Subtype.ext h) ?_ (fun _ _=>rfl)
            . intro x hx
              rw [mfO,hR_iff] at hx
              have hx':(pS M.fN).r d₀ x.1∨(pS M.fN).r d₁ x.1:=by
                rcases hx with h|⟨_,h⟩
                . rcases hx01 with h0|h1
                  . exact Or.inl ((pS M.fN).trans h0 h)
                  . exact Or.inr ((pS M.fN).trans h1 h)
                . exact h
              rw [FmUn];rcases hx' with h0|h1
              . exact Or.inl (FmE.mpr ⟨x.2.1,(M.mfO d₀ x.1).mpr h0⟩)
              . exact Or.inr (FmE.mpr ⟨x.2.2,(M.mfO d₁ x.1).mpr h1⟩)
            . intro d hd
              rw [FmUn] at hd
              have hne0:d≠d₀:=by
                rcases hd with h|h
                . exact (FmE.mp h).1
                . intro heq
                  have hrel:(pS M.fN).r d₀ d:=by rw [heq]
                  exact Finset.disjoint_left.mp hdisj ((M.mfO d₀ d).mpr hrel)
                    (Finset.erase_subset _ _ h)
              have hne1:d≠d₁:=by
                rcases hd with h|h
                . intro heq
                  have hrel:(pS M.fN).r d₁ d:=by rw [heq]
                  exact Finset.disjoint_left.mp hdisj (Finset.erase_subset _ _ h)
                    ((M.mfO d₁ d).mpr hrel)
                . exact (FmE.mp h).1
              let x:(M.delE d₀).D:=⟨d,hne0,hne1⟩
              refine ⟨x,?_,rfl⟩
              rw [(M.delE d₀).mfO,hR_iff]
              refine Or.inr ⟨hx01,?_⟩
              rcases hd with h|h
              . exact Or.inl ((M.mfO d₀ d).mp (Finset.erase_subset _ _ h))
              . exact Or.inr ((M.mfO d₁ d).mp (Finset.erase_subset _ _ h))
          rw [hsum_eq];have h0_mem:d₀∈M.fO d₀:=(M.mfO d₀ d₀).mpr ((pS M.fN).refl d₀);have h1_mem:d₁∈M.fO d₁:=(M.mfO d₁ d₁).mpr ((pS M.fN).refl d₁)
          have hs0:w d₀+∑ d∈(M.fO d₀).erase d₀,w d=0:=by rw [Finset.add_sum_erase _ _ h0_mem];exact hface d₀
          have hs1:w d₁+∑ d∈(M.fO d₁).erase d₁,w d=0:=by rw [Finset.add_sum_erase _ _ h1_mem];exact hface d₁
          have hwd1:w d₁=w d₀:=hw d₀
          have hsum0 : ∑ d∈(M.fO d₀).erase d₀,w d=w d₀ :=
            ((k4ez _ _).mp hs0).symm
          have hsum1 : ∑ d∈(M.fO d₁).erase d₁,w d=w d₀:=by rw [hwd1] at hs1;exact ((k4ez _ _).mp hs1).symm
          rw [hsum0,hsum1,k4as]
        . push Not at hx01
          have hsum_eq : ∑ x∈(M.delE d₀).fO x₀,w x.1=∑ d∈M.fO x₀.1,w d:=by
            refine Finset.sum_bij (fun x _=>x.1) ?_ (fun _ _ _ _ h=>Subtype.ext h) ?_ (fun _ _=>rfl)
            . intro x hx
              rw [mfO,hR_iff] at hx;rw [mfO];rcases hx with h|⟨h,_⟩
              . exact h
              . rcases h with h0|h1
                . exact absurd h0 hx01.1
                . exact absurd h1 hx01.2
            . intro d hd
              rw [mfO] at hd
              have hne0:d≠d₀:=fun h=>by
                have hrel:(pS M.fN).r d x₀.1:=(pS M.fN).symm hd;rw [h] at hrel;exact hx01.1 hrel
              have hne1:d≠d₁:=fun h=>by
                have hrel:(pS M.fN).r d x₀.1:=(pS M.fN).symm hd;rw [h] at hrel;exact hx01.2 hrel
              let x:(M.delE d₀).D:=⟨d,hne0,hne1⟩
              refine ⟨x,?_,rfl⟩
              rw [(M.delE d₀).mfO,hR_iff];exact Or.inl hd
          rw [hsum_eq,hface x₀.1]
      obtain ⟨φ,hφ⟩:=ih (M.delE d₀) hE' hsph' (fun x=>w x.1) (fun x=>hw x.1) hface'
      have hd0_eq : φ (M.src d₀)+φ (M.dst d₀)=w d₀:=by
        have h0_mem:d₀∈M.fO d₀:=(M.mfO d₀ d₀).mpr ((pS M.fN).refl d₀);have hcob:=M.sFO_cb φ d₀;rw [← Finset.add_sum_erase _ _ h0_mem] at hcob;have hwsum:=hface d₀;rw [← Finset.add_sum_erase _ _ h0_mem] at hwsum
        have hrest : ∑ x∈(M.fO d₀).erase d₀,(φ (M.src x)+φ (M.dst x)) =
            ∑ x∈(M.fO d₀).erase d₀,w x:=by
          refine Finset.sum_congr rfl fun x hx=>?_
          have hx_ne0:x≠d₀:=(FmE.mp hx).1
          have hx_rel:(pS M.fN).r d₀ x :=
            (M.mfO d₀ x).mp (Finset.erase_subset _ _ hx)
          have hx_ne1:x≠d₁:=fun h=>hdiff (by rw [← h];exact hx_rel)
          exact hφ ⟨x,hx_ne0,hx_ne1⟩
        rw [hrest] at hcob;exact ((k4ez _ _).mp hcob).trans ((k4ez _ _).mp hwsum).symm
      refine ⟨φ,fun d=>?_⟩
      by_cases hd0:d=d₀
      . rw [hd0];exact hd0_eq
      . by_cases hd1:d=d₁
        . rw [hd1]
          have hsrc:M.src d₁=M.dst d₀:=rfl
          have hdst:M.dst d₁=M.src d₀:=by simp [d₁,dst,M.rI]
          rw [hsrc,hdst,add_comm,hd0_eq,hw d₀]
        . exact hφ ⟨d,hd0,hd1⟩
end CM
abbrev Pr4 {V:Type*} (G:SimpleGraph V):Type _ :=
  {φ : V→ K4 // ∀ u v:V,G.Adj u v→ φ u≠φ v}
end M85
namespace M85
open Classical
local instance (M:CM):Fintype M.V:=M.fintypeV
local instance (M:CM):DecidableEq M.V:=M.decEqV
local instance (M:CM):Fintype M.D:=M.fintypeD
local instance (M:CM):DecidableEq M.D:=M.decEqD
namespace CM
lemma aFT_nsfr (M:CM) (htri:M.aFT) :
    ∀ d:M.D,¬ (pS M.fN).r d (M.rev d):=by
  intro d hrel;obtain ⟨k,hk⟩:=(pSn M.fN d (M.rev d)).mp hrel
  have h3:∀ x:M.D,(M.fN ^ 3) x=x:=fun x=>by
    show M.fN (M.fN (M.fN x))=x;exact htri.2.2 x
  have hmod:(M.fN ^ (k % 3)) d=M.rev d:=by
    have hpow:∀ q:ℕ,(M.fN ^ (3*q)) d=d:=by
      intro q;induction q with
      | zero=>simp
      | succ q ih=>rw [Nat.mul_succ,pow_add,Pma,h3,ih]
    have hdiv:=Nat.div_add_mod k 3
    calc (M.fN ^ (k % 3)) d
        = (M.fN ^ (k % 3)) ((M.fN ^ (3*(k / 3))) d):=by rw [hpow]
      _=(M.fN ^ (k % 3+3*(k / 3))) d:=by rw [pow_add,Pma]
      _=(M.fN ^ k) d:=by rw [add_comm,hdiv]
      _=M.rev d:=hk
  have hlt:k % 3 < 3:=Nat.mod_lt k (by omega);rcases (by omega:k % 3=0∨k % 3=1∨k % 3=2) with h0|h1|h2
  . rw [h0] at hmod;exact M.rev_ne d hmod.symm
  . rw [h1] at hmod;exact htri.2.1 (M.rev d) hmod
  . rw [h2] at hmod
    have hstep:M.fN (M.rev d)=M.fN ((M.fN ^ 2) d):=congrArg M.fN hmod.symm
    have hlhs:M.fN (M.rev d)=M.rot d:=by simp [fN,M.rI]
    have hrhs:M.fN ((M.fN ^ 2) d)=d:=by
      show M.fN (M.fN (M.fN d))=d;exact htri.2.2 d
    exact htri.2.1 d (hlhs.symm.trans (hstep.trans hrhs))
noncomputable def dualMap (M:CM) (hnb:∀ d:M.D,¬ (pS M.fN).r d (M.rev d)) :
    CM where
  V:=Quotient (pS M.fN)
  fintypeV:=inferInstance
  decEqV:=inferInstance
  D:=M.D
  fintypeD:=M.fintypeD
  decEqD:=M.decEqD
  src:=Quotient.mk (pS M.fN)
  rev:=M.rev
  rot:=M.fN
  rI:=M.rI
  rev_ne:=M.rev_ne
  sR:=fun d=>Quotient.sound ((pS M.fN).symm (permSetoid_apply_right M.fN d))
  no_loop:=fun d h=>hnb d (Quotient.exact h.symm)
  vC:=fun _ _ h=>Quotient.exact h
lemma dualMap_faceNext (M:CM) (hnb:∀ d:M.D,¬ (pS M.fN).r d (M.rev d)) :
    (M.dualMap hnb).fN=M.rot:=by
  ext d
  show M.rot (M.rev (M.rev d))=M.rot d
  exact congrArg M.rot (M.rI d)
lemma dualMap_numIso (M:CM) (hnb:∀ d:M.D,¬ (pS M.fN).r d (M.rev d)) :
    (M.dualMap hnb).nI=0:=by
  unfold nI;rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨q,hq⟩=>?_⟩
  induction q using Quotient.ind with|_ d =>
  exact hq d rfl
lemma numOrbits_rot_eq_card_V (M:CM) (hiso0:M.nI=0) :
    nO M.rot=Fintype.card M.V:=by
  have hnot_iso:∀ v:M.V,∃ d:M.D,M.src d=v:=by
    intro v
    by_contra h
    push Not at h;have h0:IsEmpty {w:M.V // M.iIs w}:=Fintype.card_eq_zero_iff.mp hiso0;exact h0.false ⟨v,h⟩
  let f:Quotient (pS M.rot)→ M.V :=
    Quotient.lift M.src (by
      rintro d₁ d₂ ⟨k,rfl⟩
      induction k using Int.induction_on with
      | zero=>simp
      | succ k ih =>
        rw [add_comm (k:ℤ) 1,zpow_add,zpow_one,Pma,M.sR,ih]
      | pred k ih =>
        rw [show (-(k:ℤ)) - 1=(-1:ℤ)+(-(k:ℤ)) by ring,zpow_add,zpow_neg_one,Pma]
        have:M.src (M.rot⁻¹ ((M.rot ^ (-(k:ℤ))) d₁))=M.src ((M.rot ^ (-(k:ℤ))) d₁) :=
          M.sRs _
        exact ih.trans this.symm)
  have hbij:Function.Bijective f:=by
    constructor
    . intro a b hEq
      induction a using Quotient.ind with|_ d₁ =>
      induction b using Quotient.ind with|_ d₂ =>
      exact Quotient.sound (M.vC d₁ d₂ hEq)
    . intro v
      obtain ⟨d,hd⟩:=hnot_iso v;exact ⟨Quotient.mk _ d,hd⟩
  exact Fintype.card_congr (Equiv.ofBijective f hbij)
lemma dualMap_isSpherical (M:CM) (hsph:M.iSph) (hiso0:M.nI=0)
    (hconn:M.tG.Preconnected) (hD:Nonempty M.D)
    (hnb:∀ d:M.D,¬ (pS M.fN).r d (M.rev d)) :
    (M.dualMap hnb).iSph:=by
  have hC:M.nC=1:=by
    unfold nC;obtain ⟨d₀⟩:=hD
    have huniq:Unique M.tG.ConnectedComponent:={
      default:=M.tG.connectedComponentMk (M.src d₀)
      uniq:=fun c=>by
        induction c using SimpleGraph.ConnectedComponent.ind with|_ v =>
        exact SimpleGraph.ConnectedComponent.sound (hconn v (M.src d₀)) }
    exact Fintype.card_unique
  have hCdual:(M.dualMap hnb).nC=1:=by
    unfold nC;obtain ⟨d₀⟩:=hD
    have hpre:(M.dualMap hnb).tG.Preconnected:=by
      intro f₁ f₂;have hrt:=M.dConn hconn f₁ f₂
      induction hrt with
      | refl=>exact SimpleGraph.Reachable.refl _
      | @tail b c _ hbc ih =>
        rcases hbc with ⟨d,h1,h2⟩;exact ih.trans (SimpleGraph.Adj.reachable ⟨d,h1,h2⟩)
    have huniq:Unique (M.dualMap hnb).tG.ConnectedComponent:={
      default:=(M.dualMap hnb).tG.connectedComponentMk (Quotient.mk _ d₀)
      uniq:=fun c=>by
        induction c using SimpleGraph.ConnectedComponent.ind with|_ f =>
        exact SimpleGraph.ConnectedComponent.sound (hpre f (Quotient.mk _ d₀)) }
    exact Fintype.card_unique
  have hFdual:(M.dualMap hnb).nF=Fintype.card M.V:=by unfold nF;rw [M.dualMap_faceNext hnb,M.dualMap_numIso hnb,add_zero];exact M.numOrbits_rot_eq_card_V hiso0
  have hVdual:Fintype.card (M.dualMap hnb).V=M.nF:=by change nO M.fN=nO M.fN+M.nI;omega
  have hEdual:(M.dualMap hnb).nE=M.nE:=rfl;unfold iSph at hsph ⊢;omega
theorem csc (M:CM) (hsph:M.iSph) (hiso0:M.nI=0)
    (hconn:M.tG.Preconnected) (hD:Nonempty M.D)
    (hnb:∀ d:M.D,¬ (pS M.fN).r d (M.rev d))
    (inC:M.D→ ZMod 2) (hsym:∀ d,inC (M.rev d)=inC d)
    (heven:∀ v:M.V,∑ d∈Finset.univ.filter (fun d:M.D=>M.src d=v),inC d=0) :
    ∃ side:Quotient (pS M.fN)→ ZMod 2,∀ d:M.D,side (Quotient.mk (pS M.fN) d) +side (Quotient.mk (pS M.fN) (M.rev d))=inC d:=by
  let Md:=M.dualMap hnb;have hsphd:Md.iSph:=M.dualMap_isSpherical hsph hiso0 hconn hD hnb
  let w:Md.D→ K4:=fun d=>(inC d,0)
  have hw:∀ d:Md.D,w (Md.rev d)=w d:=fun d=>Prod.ext (hsym d) rfl
  have hface:∀ d₀:Md.D,∑ d∈Md.fO d₀,w d=0:=by
    intro d₀
    have horb_eq:Md.fO d₀=Finset.univ.filter (fun d:Md.D=>M.src d=M.src d₀):=by
      ext d;rw [Md.mfO,FmF];simp only [FmU,true_and];have hfn:Md.fN=M.rot:=M.dualMap_faceNext hnb;rw [hfn];constructor
      . rintro ⟨k,rfl⟩
        show M.src ((M.rot ^ k) d₀)=M.src d₀
        induction k using Int.induction_on with
        | zero=>rfl
        | succ k ih =>
          rw [add_comm (k:ℤ) 1,zpow_add,zpow_one];change M.src (M.rot ((M.rot ^ (k:ℤ)) d₀))=M.src d₀;rw [M.sR,ih]
        | pred k ih =>
          rw [show (-(k:ℤ)) - 1=(-1:ℤ)+(-(k:ℤ)) by ring,zpow_add,zpow_neg_one]
          change M.src (M.rot⁻¹ ((M.rot ^ (-(k:ℤ))) d₀))=M.src d₀;exact (M.sRs _).trans ih
      . intro hsrc
        exact M.vC d₀ d hsrc.symm
    rw [horb_eq];apply Prod.ext
    . dsimp only [w]
      rw [Prod.fst_sum,Prod.fst_zero];dsimp only [Md,CM.dualMap];convert heven (M.src d₀) using 2;apply Finset.filter_congr_decidable
    . dsimp only [w]
      rw [Prod.snd_sum];simp
  obtain ⟨φ,hφ⟩:=Md.tInt hsphd w hw hface
  refine ⟨fun f=>(φ f).1,fun d=>?_⟩
  have h:=congrArg Prod.fst (hφ d);exact h
end CM
end M85
namespace M85
open Classical
noncomputable def cS {α : Type*} [DecidableEq α] (S:Finset α) (key : α→ ℝ) (x : α) : α :=
  if hx:x∈S then
    let above:=S.filter fun y=>key x < key y
    if hab:above.Nonempty then
      have hmem:(above.image key).min' (hab.image key)∈above.image key:=Finset.min'_mem _ _
      Classical.choose (Finset.mem_image.mp hmem)
    else
      have hne:S.Nonempty:=⟨x,hx⟩;have hmem:(S.image key).min' (hne.image key)∈S.image key:=Finset.min'_mem _ _
      Classical.choose (Finset.mem_image.mp hmem)
  else x
lemma cycSucc_spec {α : Type*} [DecidableEq α] (S:Finset α) (key : α→ ℝ)
    {x : α} (hx:x∈S) :
    let y:=cS S key x
    y∈S ∧((key x < key y∧∀ z∈S,¬ (key x < key z∧key z < key y)) ∨((∀ z∈S,key z≤ key x)∧(∀ z∈S,key y≤ key z))):=by
  dsimp only;unfold cS;rw [dif_pos hx]
  set above:=S.filter fun y=>key x < key y
  by_cases hab:above.Nonempty
  . rw [dif_pos hab]
    have hmem:(above.image key).min' (hab.image key)∈above.image key:=Finset.min'_mem _ _;have hsp:=Classical.choose_spec (Finset.mem_image.mp hmem);set y:=Classical.choose (Finset.mem_image.mp hmem);have hy_above:y∈above:=hsp.1;have hy_key:key y=(above.image key).min' (hab.image key):=hsp.2;have hyS:y∈S:=(FmF.mp hy_above).1;have hxy:key x < key y:=(FmF.mp hy_above).2
    refine ⟨hyS,Or.inl ⟨hxy,fun z hz ⟨hxz,hzy⟩=>?_⟩⟩
    have hz_ab:z∈above:=FmF.mpr ⟨hz,hxz⟩
    have hle:(above.image key).min' (hab.image key)≤ key z :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem key hz_ab)
    linarith
  . rw [dif_neg hab]
    have hne:S.Nonempty:=⟨x,hx⟩;have hmem:(S.image key).min' (hne.image key)∈S.image key:=Finset.min'_mem _ _;have hsp:=Classical.choose_spec (Finset.mem_image.mp hmem);set y:=Classical.choose (Finset.mem_image.mp hmem);have hyS:y∈S:=hsp.1;have hy_key:key y=(S.image key).min' (hne.image key):=hsp.2
    refine ⟨hyS,Or.inr ⟨?_,?_⟩⟩
    . intro z hz
      by_contra hlt
      push Not at hlt;exact hab ⟨z,FmF.mpr ⟨hz,hlt⟩⟩
    . intro z hz
      rw [hy_key];exact Finset.min'_le _ _ (Finset.mem_image_of_mem key hz)
lemma cycSucc_mem {α : Type*} [DecidableEq α] (S:Finset α) (key : α→ ℝ)
    {x : α} (hx:x∈S):cS S key x∈S :=
  (cycSucc_spec S key hx).1
lemma cycSucc_injOn {α : Type*} [DecidableEq α] (S:Finset α) (key : α→ ℝ)
    (hinj:Set.InjOn key S) :
    Set.InjOn (cS S key) S:=by
  intro x₁ hx₁ x₂ hx₂ hEq;have h1:=cycSucc_spec S key hx₁;have h2:=cycSucc_spec S key hx₂;rw [hEq] at h1
  rcases h1.2 with ⟨hlt1,hno1⟩|⟨hmax1,hmin1⟩ <;>
    rcases h2.2 with ⟨hlt2,hno2⟩|⟨hmax2,hmin2⟩
  . have hkeq:key x₁=key x₂:=by
      rcases lt_trichotomy (key x₁) (key x₂) with h|h|h
      . exact absurd ⟨h,hlt2⟩ (hno1 x₂ hx₂)
      . exact h
      . exact absurd ⟨h,hlt1⟩ (hno2 x₁ hx₁)
    exact hinj hx₁ hx₂ hkeq
  . have:=hmin2 x₁ hx₁;linarith
  . have:=hmin1 x₂ hx₂;linarith
  . have hkeq:key x₁=key x₂:=le_antisymm (hmax2 x₁ hx₁) (hmax1 x₂ hx₂)
    exact hinj hx₁ hx₂ hkeq
noncomputable def cSP {α : Type*} [DecidableEq α] (S:Finset α) (key : α→ ℝ)
    (hinj:Set.InjOn key S):Equiv.Perm {x : α // x∈S} :=
  let f:{x : α // x∈S}→ {x : α // x∈S}:=fun x=>⟨cS S key x.1,cycSucc_mem S key x.2⟩
  have hf_inj:Function.Injective f:=fun x₁ x₂ h =>
    Subtype.ext (cycSucc_injOn S key hinj x₁.2 x₂.2 (congrArg Subtype.val h))
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
lemma cycSuccPerm_cyclic {α : Type*} [DecidableEq α] (S:Finset α) (key : α→ ℝ)
    (hinj:Set.InjOn key S) (x y:{z : α // z∈S}) :
    (pS (cSP S key hinj)).r x y:=by
  set π:=cSP S key hinj
  have hto_max:∀ z:{w : α // w∈S},∃ m:{w : α // w∈S},(∀ w∈S,key w≤ key m.1)∧(pS π).r z m:=by
    intro z
    suffices ∀ k:ℕ,∀ z:{w : α // w∈S},(S.filter fun w=>key z.1 < key w).card=k →
        ∃ m:{w : α // w∈S},(∀ w∈S,key w≤ key m.1)∧(pS π).r z m
      from this _ z rfl
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro z hk;have hsp:=cycSucc_spec S key z.2;rcases hsp.2 with ⟨hlt,_⟩|⟨hmax,_⟩
      . have hsub:(S.filter fun w=>key (π z).1 < key w) ⊂ (S.filter fun w=>key z.1 < key w):=by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw=>?_,fun hEq=>?_⟩
          . rw [FmF] at hw ⊢
            exact ⟨hw.1,lt_trans hlt hw.2⟩
          . have hmem:(π z).1∈S.filter fun w=>key z.1 < key w :=
              FmF.mpr ⟨(π z).2,hlt⟩
            rw [← hEq,FmF] at hmem;exact lt_irrefl _ hmem.2
        have hlt_card:(S.filter fun w=>key (π z).1 < key w).card < k:=by rw [← hk];exact Finset.card_lt_card hsub
        obtain ⟨m,hm_max,hm_rel⟩:=ih _ hlt_card (π z) rfl;exact ⟨m,hm_max,(pS π).trans (permSetoid_apply_right π z) hm_rel⟩
      . exact ⟨z,hmax,(pS π).refl z⟩
  obtain ⟨m₁,hm1_max,hr1⟩:=hto_max x;obtain ⟨m₂,hm2_max,hr2⟩:=hto_max y;have hm_eq:m₁=m₂:=Subtype.ext (hinj m₁.2 m₂.2 (le_antisymm (hm2_max m₁.1 m₁.2) (hm1_max m₂.1 m₂.2)));rw [hm_eq] at hr1;exact (pS π).trans hr1 ((pS π).symm hr2)
lemma cycSucc_erase {α : Type*} [DecidableEq α] (S:Finset α) (key : α→ ℝ)
    (hinj:Set.InjOn key S) {x₀ x : α} (hx₀:x₀∈S) (hx:x∈S.erase x₀) :
    cS (S.erase x₀) key x =
      if cS S key x=x₀ then cS S key x₀ else cS S key x:=by
  have hxS:x∈S:=Finset.erase_subset _ _ hx;have hx_ne:x≠x₀:=(FmE.mp hx).1;have hsp_er:=cycSucc_spec (S.erase x₀) key hx;have hsp_x:=cycSucc_spec S key hxS;have hsp_0:=cycSucc_spec S key hx₀;set y:=cS (S.erase x₀) key x;set yx:=cS S key x;set y0:=cS S key x₀;have hyS:y∈S:=Finset.erase_subset _ _ hsp_er.1;have hy_ne:y≠x₀:=(FmE.mp hsp_er.1).1
  by_cases hhit:yx=x₀
  . rw [if_pos hhit]
    by_cases h0_eq:y0=x₀
    ·
      exfalso;rcases hsp_0.2 with ⟨hlt,_⟩|⟨hmax,hmin⟩
      . rw [h0_eq] at hlt;exact lt_irrefl _ hlt
      . have:=le_antisymm (hmax x hxS) (by rw [← h0_eq];exact hmin x hxS)
        exact hx_ne (hinj hxS hx₀ this)
    . have hy0_er:y0∈S.erase x₀:=FmE.mpr ⟨h0_eq,hsp_0.1⟩
      rcases hsp_x.2 with ⟨h1_lt,h1_no⟩|⟨h1_max,h1_min⟩
      . rw [hhit] at h1_lt h1_no
        rcases hsp_0.2 with ⟨h0_lt,h0_no⟩|⟨h0_max,h0_min⟩
        . have hx_lt_y0:key x < key y0:=lt_trans h1_lt h0_lt
          rcases hsp_er.2 with ⟨hy_lt,hy_no⟩|⟨hy_max,_⟩
          . apply hinj hyS hsp_0.1
            rcases lt_trichotomy (key y) (key y0) with h|h|h
            . rcases lt_trichotomy (key y) (key x₀) with h'|h'|h'
              . exact absurd ⟨hy_lt,h'⟩ (h1_no y hyS)
              . exact absurd (hinj hyS hx₀ h') hy_ne
              . exact absurd ⟨h',h⟩ (h0_no y hyS)
            . exact h
            . exact absurd ⟨hx_lt_y0,h⟩ (hy_no y0 hy0_er)
          . have:=hy_max y0 hy0_er;linarith
        ·
          rcases hsp_er.2 with ⟨hy_lt,_⟩|⟨_,hy_min⟩
          . exfalso
            have hle:key y≤ key x₀:=h0_max y hyS
            have hne:key y≠key x₀:=fun h=>hy_ne (hinj hyS hx₀ h)
            exact h1_no y hyS ⟨hy_lt,lt_of_le_of_ne hle hne⟩
          . exact hinj hyS hsp_0.1 (le_antisymm (hy_min y0 hy0_er) (h0_min y hyS))
      ·
        rw [hhit] at h1_min
        rcases hsp_er.2 with ⟨hy_lt,_⟩|⟨_,hy_min⟩
        . have:=h1_max y hyS;linarith
        . rcases hsp_0.2 with ⟨h0_lt,h0_no⟩|⟨h0_max,_⟩
          . apply hinj hyS hsp_0.1
            have hle1:key y≤ key y0:=hy_min y0 hy0_er;rcases eq_or_lt_of_le hle1 with h|h
            . exact h
            . exfalso
              have hge:key x₀≤ key y:=h1_min y hyS
              have hne:key x₀≠key y:=fun heq=>hy_ne (hinj hyS hx₀ heq.symm)
              exact h0_no y hyS ⟨lt_of_le_of_ne hge hne,h⟩
          . exfalso
            have:=le_antisymm (h0_max x hxS) (h1_min x hxS)
            exact hx_ne (hinj hxS hx₀ this)
  . rw [if_neg hhit]
    have hyx_er:yx∈S.erase x₀:=FmE.mpr ⟨hhit,hsp_x.1⟩;rcases hsp_x.2 with ⟨h1_lt,h1_no⟩|⟨h1_max,h1_min⟩
    . rcases hsp_er.2 with ⟨hy_lt,hy_no⟩|⟨hy_max,_⟩
      . apply hinj hyS hsp_x.1
        rcases lt_trichotomy (key y) (key yx) with h|h|h
        . exact absurd ⟨hy_lt,h⟩ (h1_no y hyS)
        . exact h
        . exact absurd ⟨h1_lt,h⟩ (hy_no yx hyx_er)
      . have:=hy_max yx hyx_er;linarith
    . rcases hsp_er.2 with ⟨hy_lt,_⟩|⟨_,hy_min⟩
      . have:=h1_max y hyS;linarith
      . exact hinj hyS hsp_x.1 (le_antisymm (hy_min yx hyx_er) (h1_min y hyS))
def pC (p:EuclideanSpace ℝ (Fin 2)):ℂ:=⟨p 0,p 1⟩
lemma planeToC_sub (a b:EuclideanSpace ℝ (Fin 2)) :
    pC a - pC b=⟨a 0 - b 0,a 1 - b 1⟩:=rfl
lemma pC_snz {a b:EuclideanSpace ℝ (Fin 2)} (hab:a≠b) :
    pC a - pC b≠0:=by
  intro h;apply hab;ext i;fin_cases i
  . have:=congrArg Complex.re h;simp [pC] at this;change a 0=b 0;linarith
  . have:=congrArg Complex.im h;simp [pC] at this;change a 1=b 1;linarith
noncomputable def dA {n:ℕ} (f:Fin n→ EuclideanSpace ℝ (Fin 2)) (u v:Fin n):ℝ :=
  Complex.arg (pC (f v) - pC (f u))
def vD {n:ℕ} (G:SimpleGraph (Fin n)) (f:Fin n→ EuclideanSpace ℝ (Fin 2)):Prop :=
  Function.Injective f ∧(∀ u v,G.Adj u v→ ∀ w,f w∈segment ℝ (f u) (f v)→ w=u∨w=v) ∧(∀ u v u' v',G.Adj u v→ G.Adj u' v'→ u≠u'→ u≠v'→ v≠u'→ v≠v' →
    Disjoint (segment ℝ (f u) (f v)) (segment ℝ (f u') (f v')))
lemma vD_m {n:ℕ} {G H:SimpleGraph (Fin n)} (hGH:H≤ G)
    {f:Fin n→ EuclideanSpace ℝ (Fin 2)} (hf:vD G f):vD H f :=
  ⟨hf.1,fun u v huv=>hf.2.1 u v (hGH huv),fun u v u' v' huv huv'=>hf.2.2 u v u' v' (hGH huv) (hGH huv')⟩
lemma dA_inj {n:ℕ} {G:SimpleGraph (Fin n)} {f:Fin n→ EuclideanSpace ℝ (Fin 2)}
    (hf:vD G f) (u:Fin n) :
    Set.InjOn (dA f u) (G.neighborFinset u):=by
  intro v₁ hv₁ v₂ hv₂ harg;rw [Finset.mem_coe,SmN] at hv₁ hv₂;set z₁:=pC (f v₁) - pC (f u);set z₂:=pC (f v₂) - pC (f u)
  have hz1:z₁≠0:=pC_snz (fun h=>G.ne_of_adj hv₁ (hf.1 h).symm)
  have hz2:z₂≠0:=pC_snz (fun h=>G.ne_of_adj hv₂ (hf.1 h).symm)
  have hn1:0 < ‖z₁‖:=norm_pos_iff.mpr hz1;have hn2:0 < ‖z₂‖:=norm_pos_iff.mpr hz2
  have heq_pol:(‖z₂‖ : ℂ)*z₁=(‖z₁‖ : ℂ)*z₂:=by
    conv_lhs=>rw [← Complex.norm_mul_exp_arg_mul_I z₁]
    conv_rhs=>rw [← Complex.norm_mul_exp_arg_mul_I z₂]
    have ha:Complex.arg z₁=Complex.arg z₂:=harg;rw [ha];ring
  have hre : ‖z₂‖*(f v₁ 0 - f u 0)=‖z₁‖*(f v₂ 0 - f u 0):=by
    have:=congrArg Complex.re heq_pol
    simpa [z₁,z₂,pC] using this
  have him : ‖z₂‖*(f v₁ 1 - f u 1)=‖z₁‖*(f v₂ 1 - f u 1):=by
    have:=congrArg Complex.im heq_pol
    simpa [z₁,z₂,pC] using this
  by_cases hle : ‖z₁‖≤ ‖z₂‖
  . let t:ℝ:=‖z₁‖ / ‖z₂‖
    have ht0:0≤ t:=div_nonneg hn1.le hn2.le;have ht1:t≤ 1:=(div_le_one hn2).mpr hle
    have hmem:f v₁∈segment ℝ (f u) (f v₂):=by
      refine ⟨1 - t,t,by linarith,ht0,by ring,?_⟩
      ext i;fin_cases i
      . change (1 - t)*f u 0+t*f v₂ 0=f v₁ 0
        have hdiv:t*(f v₂ 0 - f u 0)=f v₁ 0 - f u 0:=by dsimp [t];rw [div_mul_eq_mul_div,← hre,mul_div_cancel_left₀ _ (ne_of_gt hn2)]
        linarith
      . change (1 - t)*f u 1+t*f v₂ 1=f v₁ 1
        have hdiv:t*(f v₂ 1 - f u 1)=f v₁ 1 - f u 1:=by dsimp [t];rw [div_mul_eq_mul_div,← him,mul_div_cancel_left₀ _ (ne_of_gt hn2)]
        linarith
    rcases hf.2.1 u v₂ hv₂ v₁ hmem with h|h
    . exact absurd h.symm (G.ne_of_adj hv₁)
    . exact h
  . push Not at hle
    let t:ℝ:=‖z₂‖ / ‖z₁‖;have ht0:0≤ t:=div_nonneg hn2.le hn1.le;have ht1:t≤ 1:=(div_le_one hn1).mpr hle.le
    have hmem:f v₂∈segment ℝ (f u) (f v₁):=by
      refine ⟨1 - t,t,by linarith,ht0,by ring,?_⟩
      ext i;fin_cases i
      . change (1 - t)*f u 0+t*f v₁ 0=f v₂ 0
        have hdiv:t*(f v₁ 0 - f u 0)=f v₂ 0 - f u 0:=by dsimp [t];rw [div_mul_eq_mul_div,hre,mul_div_cancel_left₀ _ (ne_of_gt hn1)]
        linarith
      . change (1 - t)*f u 1+t*f v₁ 1=f v₂ 1
        have hdiv:t*(f v₁ 1 - f u 1)=f v₂ 1 - f u 1:=by dsimp [t];rw [div_mul_eq_mul_div,him,mul_div_cancel_left₀ _ (ne_of_gt hn1)]
        linarith
    rcases hf.2.1 u v₁ hv₁ v₂ hmem with h|h
    . exact absurd h.symm (G.ne_of_adj hv₂)
    . exact h.symm
noncomputable def dRot {n:ℕ} (G:SimpleGraph (Fin n))
    (f:Fin n→ EuclideanSpace ℝ (Fin 2)) (hf:vD G f) :
    Equiv.Perm {p:Fin n×Fin n // G.Adj p.1 p.2} :=
  let rotF:{p:Fin n×Fin n // G.Adj p.1 p.2}→ {p:Fin n×Fin n // G.Adj p.1 p.2} :=
    fun d=>⟨(d.1.1,cS (G.neighborFinset d.1.1) (dA f d.1.1) d.1.2),(SmN G d.1.1 _).mp
        (cycSucc_mem _ _ ((SmN G d.1.1 d.1.2).mpr d.2))⟩
  have hinj:Function.Injective rotF:=by
    rintro ⟨⟨u₁,v₁⟩,h1⟩ ⟨⟨u₂,v₂⟩,h2⟩ hEq
    have hu:u₁=u₂:=congrArg (fun x=>x.1.1) hEq
    subst hu
    have hv:cS (G.neighborFinset u₁) (dA f u₁) v₁ =
        cS (G.neighborFinset u₁) (dA f u₁) v₂:=congrArg (fun x=>x.1.2) hEq
    have hv_eq:=cycSucc_injOn _ _ (dA_inj hf u₁)
      ((SmN G u₁ v₁).mpr h1)
      ((SmN G u₁ v₂).mpr h2) hv
    subst hv_eq;rfl
  Equiv.ofBijective rotF (Finite.injective_iff_bijective.mp hinj)
noncomputable def dM {n:ℕ} (G:SimpleGraph (Fin n))
    (f:Fin n→ EuclideanSpace ℝ (Fin 2)) (hf:vD G f):CM where
  V:=Fin n
  fintypeV:=inferInstance
  decEqV:=inferInstance
  D:={p:Fin n×Fin n // G.Adj p.1 p.2}
  fintypeD:=inferInstance
  decEqD:=inferInstance
  src:=fun d=>d.1.1
  rev:={
    toFun:=fun d=>⟨(d.1.2,d.1.1),d.2.symm⟩
    invFun:=fun d=>⟨(d.1.2,d.1.1),d.2.symm⟩
    left_inv:=fun ⟨⟨_,_⟩,_⟩=>rfl
    right_inv:=fun ⟨⟨_,_⟩,_⟩=>rfl }
  rot:=dRot G f hf
  rI:=fun ⟨⟨_,_⟩,_⟩=>rfl
  rev_ne:=fun ⟨⟨u,v⟩,h⟩ hEq=>G.ne_of_adj h (congrArg (fun x=>x.1.1) hEq).symm
  sR:=fun _=>rfl
  no_loop:=fun ⟨⟨u,v⟩,h⟩ hEq=>G.ne_of_adj h hEq.symm
  vC:=by
    rintro ⟨⟨u₁,v₁⟩,h1⟩ ⟨⟨u₂,v₂⟩,h2⟩ hsrc;dsimp only at hsrc;subst hsrc
    have hcyc:=cycSuccPerm_cyclic (G.neighborFinset u₁) (dA f u₁) (dA_inj hf u₁)
      ⟨v₁,(SmN G u₁ v₁).mpr h1⟩
      ⟨v₂,(SmN G u₁ v₂).mpr h2⟩
    obtain ⟨k,hk⟩:=(pSn _ _ _).mp hcyc
    refine (pSn _ _ _).mpr ⟨k,?_⟩
    have hpow:∀ m:ℕ,∀ (v:Fin n) (hv:G.Adj u₁ v),((dRot G f hf ^ m) ⟨(u₁,v),hv⟩).1 =
        (u₁,((cSP (G.neighborFinset u₁) (dA f u₁) (dA_inj hf u₁) ^ m)
          ⟨v,(SmN G u₁ v).mpr hv⟩).1):=by
      intro m
      induction m with
      | zero=>intro v hv;simp
      | succ m ih =>
        intro v hv;rw [pow_succ',Pma,pow_succ',Pma];have hstep:=ih v hv;rcases hprev:(dRot G f hf ^ m) ⟨(u₁,v),hv⟩ with ⟨⟨a,b⟩,hab⟩;rw [hprev] at hstep;have ha:a=u₁:=congrArg Prod.fst hstep
        have hb:b=((cSP (G.neighborFinset u₁) (dA f u₁) (dA_inj hf u₁) ^ m)
            ⟨v,(SmN G u₁ v).mpr hv⟩).1:=congrArg Prod.snd hstep
        subst ha;subst hb;rfl
    apply Subtype.ext;rw [hpow k v₁ h1,hk]
lemma dM_tG {n:ℕ} (G:SimpleGraph (Fin n))
    (f:Fin n→ EuclideanSpace ℝ (Fin 2)) (hf:vD G f) :
    (dM G f hf).tG=G:=by
  ext u v;constructor
  . rintro ⟨⟨⟨a,b⟩,hab⟩,h1,h2⟩
    dsimp [dM,CM.dst] at h1 h2;rw [← h1,← h2];exact hab
  . intro huv
    exact ⟨⟨(u,v),huv⟩,rfl,rfl⟩
lemma dM_sim {n:ℕ} (G:SimpleGraph (Fin n))
    (f:Fin n→ EuclideanSpace ℝ (Fin 2)) (hf:vD G f) :
    (dM G f hf).iSim:=by
  rintro ⟨⟨u₁,v₁⟩,_⟩ ⟨⟨u₂,v₂⟩,_⟩ h1 h2;dsimp [dM,CM.dst] at h1 h2;subst h1;subst h2;rfl
end M85
namespace M85
open Classical
abbrev P2:=EuclideanSpace ℝ (Fin 2)
def mP2 (x y:ℝ):P2:=(WithLp.equiv 2 (Fin 2→ ℝ)).symm ![x,y]
lemma mkPt2_0 (x y:ℝ):mP2 x y 0=x:=rfl
lemma mkPt2_1 (x y:ℝ):mP2 x y 1=y:=rfl
def shY (m:ℝ) (p:P2):ℝ:=p 1 - m*p 0
def o2d (p a b:P2):ℝ :=
  (a 0 - p 0)*(b 1 - p 1) - (a 1 - p 1)*(b 0 - p 0)
lemma orient2d_swap (p a b:P2):o2d p b a=-o2d p a b:=by unfold o2d;ring
lemma orient2d_shearY (m:ℝ) (p a b:P2) :
    o2d p a b =
      (a 0 - p 0)*(shY m b - shY m p) - (b 0 - p 0)*(shY m a - shY m p):=by
  unfold o2d shY;ring
lemma cShY (m:ℝ):Continuous (shY m):=by unfold shY;exact ((PiLp.continuous_apply 2 _ 1).sub (continuous_const.mul (PiLp.continuous_apply 2 _ 0)))
lemma continuous_orient2d (a b:P2):Continuous (fun p=>o2d p a b):=by
  unfold o2d
  have h0:Continuous (fun p:P2=>p 0):=PiLp.continuous_apply 2 _ 0
  have h1:Continuous (fun p:P2=>p 1):=PiLp.continuous_apply 2 _ 1
  exact ((continuous_const.sub h0).mul (continuous_const.sub h1)).sub
    ((continuous_const.sub h1).mul (continuous_const.sub h0))
lemma o2d_zms {m:ℝ} {p a b:P2}
    (hne:shY m a≠shY m b)
    (hlo:min (shY m a) (shY m b)≤ shY m p)
    (hhi:shY m p≤ max (shY m a) (shY m b))
    (hor:o2d p a b=0) :
    p∈segment ℝ a b:=by
  let t:ℝ:=(shY m p - shY m a) / (shY m b - shY m a);have hden:shY m b - shY m a≠0:=sub_ne_zero.mpr hne.symm
  have ht0:0≤ t:=by
    dsimp [t];rcases lt_or_gt_of_ne hne with hlt|hgt
    . rw [min_eq_left hlt.le] at hlo
      exact div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hlt).le
    . rw [max_eq_left hgt.le] at hhi
      exact div_nonneg_of_nonpos (sub_nonpos.mpr hhi) (sub_neg.mpr hgt).le
  have ht1:t≤ 1:=by
    dsimp [t];rcases lt_or_gt_of_ne hne with hlt|hgt
    . rw [max_eq_right hlt.le] at hhi
      exact (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
    . rw [min_eq_right hgt.le] at hlo
      have hneg:shY m b - shY m a < 0:=sub_neg.mpr hgt;rw [div_le_iff_of_neg hneg];linarith
  have h1t:1 - t=(shY m b - shY m p) / (shY m b - shY m a):=by dsimp [t];field_simp [hden];ring
  have hor':=orient2d_shearY m p a b;rw [hor] at hor'
  have hx:p 0=(1 - t)*a 0+t*b 0:=by rw [h1t];dsimp [t];field_simp [hden];linarith
  have hy_shear:shY m p=(1 - t)*shY m a+t*shY m b:=by rw [h1t];dsimp [t];field_simp [hden];ring
  have hy:p 1=(1 - t)*a 1+t*b 1:=by unfold shY at hy_shear;have hmx:m*p 0=m*((1 - t)*a 0+t*b 0):=congrArg (m*·) hx;linarith
  refine ⟨1 - t,t,by linarith,ht0,by ring,?_⟩
  ext i;fin_cases i
  . simp [PiLp.add_apply,PiLp.smul_apply,hx]
  . simp [PiLp.add_apply,PiLp.smul_apply,hy]
lemma ex_gsh {n:ℕ} (f:Fin n→ P2) (hf:Function.Injective f) :
    ∃ m:ℝ,∀ u v:Fin n,u≠v→ shY m (f u)≠shY m (f v):=by
  let bad:Finset ℝ :=
    (Finset.univ ×ˢ Finset.univ).image fun p:Fin n×Fin n =>
      (f p.1 1 - f p.2 1) / (f p.1 0 - f p.2 0)
  obtain ⟨m,hm⟩:=Set.Infinite.exists_notMem_finset Set.infinite_univ bad
  refine ⟨m,fun u v huv hEq=>?_⟩
  unfold shY at hEq
  by_cases hx:f u 0=f v 0
  . have hy:f u 1=f v 1:=by rw [hx] at hEq;linarith
    apply huv;apply hf;ext i;fin_cases i<;>assumption
  . have hm_eq:m=(f u 1 - f v 1) / (f u 0 - f v 0):=by
      have hne:f u 0 - f v 0≠0:=sub_ne_zero.mpr hx
      field_simp [hne];linarith
    apply hm.2;rw [hm_eq];exact Finset.mem_image.mpr ⟨(u,v),Finset.mem_product.mpr ⟨FmU _,FmU _⟩,rfl⟩
noncomputable def sC (m:ℝ) (a b p:P2):ZMod 2 :=
  if shY m a < shY m b then
    if shY m a≤ shY m p∧shY m p < shY m b∧0 < o2d p a b then 1 else 0
  else if shY m b < shY m a then
    if shY m b≤ shY m p∧shY m p < shY m a∧o2d p a b < 0 then 1 else 0
  else 0
lemma sC_sym (m:ℝ) (a b p:P2):sC m a b p=sC m b a p:=by
  unfold sC
  by_cases h1:shY m a < shY m b
  . have h2:¬ shY m b < shY m a:=not_lt.mpr h1.le
    simp [h1,h2,orient2d_swap p b a]
  . by_cases h2:shY m b < shY m a
    . simp [h1,h2,orient2d_swap p b a]
    . simp [h1,h2]
lemma sC_lca {m:ℝ} {a b p₀:P2}
    (hnot:p₀∉segment ℝ a b)
    (ha:shY m a≠shY m p₀) (hb:shY m b≠shY m p₀) :
    ∃ r > 0,∀ p∈Metric.ball p₀ r,sC m a b p=sC m a b p₀:=by
  have hcont_y:=cShY m;have hcont_o:=continuous_orient2d a b
  have open_lt:∀ c:ℝ,shY m p₀ < c→ ∃ r > 0,∀ p∈Metric.ball p₀ r,shY m p < c:=by intro c hc;have hopen:IsOpen {p:P2|shY m p < c}:=isOpen_lt hcont_y continuous_const;exact Metric.isOpen_iff.mp hopen p₀ hc
  have open_gt:∀ c:ℝ,c < shY m p₀→ ∃ r > 0,∀ p∈Metric.ball p₀ r,c < shY m p:=by intro c hc;have hopen:IsOpen {p:P2|c < shY m p}:=isOpen_lt continuous_const hcont_y;exact Metric.isOpen_iff.mp hopen p₀ hc
  have hcase:∀ x y:P2,p₀∉segment ℝ x y →
      shY m x < shY m y→ shY m x≠shY m p₀→ shY m y≠shY m p₀ →
      ∃ r > 0,∀ p∈Metric.ball p₀ r,sC m x y p=sC m x y p₀:=by
    intro x y hno hxy hx hy
    by_cases hlow:shY m p₀ < shY m x
    . obtain ⟨r,hr,hball⟩:=open_lt (shY m x) hlow
      refine ⟨r,hr,fun p hp=>?_⟩
      have hp':=hball p hp;simp [sC,hxy,not_le.mpr hlow,not_le.mpr hp']
    . by_cases hhigh:shY m y < shY m p₀
      . obtain ⟨r,hr,hball⟩:=open_gt (shY m y) hhigh
        refine ⟨r,hr,fun p hp=>?_⟩
        have hp':=hball p hp;simp [sC,hxy,not_lt.mpr hhigh.le,not_lt.mpr hp'.le]
      . have hgt:shY m x < shY m p₀:=lt_of_le_of_ne (not_lt.mp hlow) hx
        have hlt:shY m p₀ < shY m y:=lt_of_le_of_ne (not_lt.mp hhigh) hy.symm;obtain ⟨r1,hr1,hb1⟩:=open_gt (shY m x) hgt;obtain ⟨r2,hr2,hb2⟩:=open_lt (shY m y) hlt
        have hor_ne:o2d p₀ x y≠0:=fun hor =>
          hno (o2d_zms (ne_of_lt hxy) (by rw [min_eq_left hxy.le];exact hgt.le)
            (by rw [max_eq_right hxy.le];exact hlt.le) hor)
        rcases lt_or_gt_of_ne hor_ne with hneg|hpos
        . have hopen:IsOpen {p:P2|o2d p x y < 0} :=
            isOpen_lt (continuous_orient2d x y) continuous_const
          obtain ⟨r3,hr3,hb3⟩:=Metric.isOpen_iff.mp hopen p₀ hneg
          refine ⟨min (min r1 r2) r3,lt_min (lt_min hr1 hr2) hr3,fun p hp=>?_⟩
          have hp1:=hb1 p (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)) hp);have hp2:=hb2 p (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _)) hp);have hp3:o2d p x y < 0:=hb3 (Metric.ball_subset_ball (min_le_right _ _) hp);simp [sC,hxy,hgt.le,hlt,not_lt.mpr hneg.le,hp1.le,hp2,not_lt.mpr hp3.le]
        . have hopen:IsOpen {p:P2|0 < o2d p x y} :=
            isOpen_lt continuous_const (continuous_orient2d x y)
          obtain ⟨r3,hr3,hb3⟩:=Metric.isOpen_iff.mp hopen p₀ hpos
          refine ⟨min (min r1 r2) r3,lt_min (lt_min hr1 hr2) hr3,fun p hp=>?_⟩
          have hp1:=hb1 p (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)) hp);have hp2:=hb2 p (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _)) hp);have hp3:0 < o2d p x y:=hb3 (Metric.ball_subset_ball (min_le_right _ _) hp);simp [sC,hxy,hgt.le,hlt,hpos,hp1.le,hp2,hp3]
  rcases lt_trichotomy (shY m a) (shY m b) with h|h|h
  . exact hcase a b hnot h ha hb
  . refine ⟨1,zero_lt_one,fun p _=>by simp [sC,h]⟩
  . have hnot':p₀∉segment ℝ b a:=by rwa [segment_symm]
    obtain ⟨r,hr,hb_ball⟩:=hcase b a hnot' h hb ha
    refine ⟨r,hr,fun p hp=>by rw [sC_sym m a b p,sC_sym m a b p₀];exact hb_ball p hp⟩
lemma sC_plcv {m:ℝ} {u v w p₀:P2}
    (hv:shY m v=shY m p₀) (hpv:p₀≠v)
    (hu:shY m u≠shY m v) (hw:shY m w≠shY m v) :
    ∃ r > 0,∀ p∈Metric.ball p₀ r,sC m u v p+sC m v w p=sC m u v p₀+sC m v w p₀:=by
  have hx_ne:v 0≠p₀ 0:=by
    intro h0;apply hpv
    have h1:v 1=p₀ 1:=by unfold shY at hv;rw [h0] at hv;linarith
    ext i;fin_cases i
    . exact h0.symm
    . exact h1.symm
  have hcont_y:=cShY m
  have open_side:∀ c:ℝ,c≠shY m p₀ →
      ∃ r > 0,∀ p∈Metric.ball p₀ r,(c < shY m p₀→ c < shY m p)∧(shY m p₀ < c→ shY m p < c):=by
    intro c hc;rcases lt_or_gt_of_ne hc with hlt|hgt
    . obtain ⟨r,hr,hb⟩:=Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont_y) p₀ hlt
      exact ⟨r,hr,fun p hp=>⟨fun _=>hb hp,fun h=>absurd h (not_lt.mpr hlt.le)⟩⟩
    . obtain ⟨r,hr,hb⟩:=Metric.isOpen_iff.mp (isOpen_lt hcont_y continuous_const) p₀ hgt
      exact ⟨r,hr,fun p hp=>⟨fun h=>absurd h (not_lt.mpr hgt.le),fun _=>hb hp⟩⟩
  have open_or:∀ a b:P2,o2d p₀ a b≠0 →
      ∃ r > 0,∀ p∈Metric.ball p₀ r,(0 < o2d p₀ a b→ 0 < o2d p a b)∧(o2d p₀ a b < 0→ o2d p a b < 0):=by
    intro a b hne;rcases lt_or_gt_of_ne hne with hneg|hpos
    . obtain ⟨r,hr,hb⟩:=Metric.isOpen_iff.mp (isOpen_lt (continuous_orient2d a b) continuous_const) p₀ hneg
      exact ⟨r,hr,fun p hp=>⟨fun h=>absurd h (not_lt.mpr hneg.le),fun _=>hb hp⟩⟩
    . obtain ⟨r,hr,hb⟩:=Metric.isOpen_iff.mp (isOpen_lt continuous_const (continuous_orient2d a b)) p₀ hpos
      exact ⟨r,hr,fun p hp=>⟨fun _=>hb hp,fun h=>absurd h (not_lt.mpr hpos.le)⟩⟩
  have hor_uv:o2d p₀ u v=(v 0 - p₀ 0)*(shY m v - shY m u):=by rw [orient2d_shearY m,hv];ring
  have hor_vw:o2d p₀ v w=(v 0 - p₀ 0)*(shY m w - shY m v):=by rw [orient2d_shearY m,hv];ring
  have hor_uv_ne:o2d p₀ u v≠0:=by rw [hor_uv];exact mul_ne_zero (sub_ne_zero.mpr hx_ne) (sub_ne_zero.mpr hu.symm)
  have hor_vw_ne:o2d p₀ v w≠0:=by rw [hor_vw];exact mul_ne_zero (sub_ne_zero.mpr hx_ne) (sub_ne_zero.mpr hw)
  obtain ⟨r1,hr1,hb1⟩:=open_side (shY m u) (hv▸hu);obtain ⟨r2,hr2,hb2⟩:=open_side (shY m w) (hv▸hw);obtain ⟨r3,hr3,hb3⟩:=open_or u v hor_uv_ne;obtain ⟨r4,hr4,hb4⟩:=open_or v w hor_vw_ne
  refine ⟨min (min r1 r2) (min r3 r4),lt_min (lt_min hr1 hr2) (lt_min hr3 hr4),fun p hp=>?_⟩
  have hs1:=hb1 p (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)) hp);have hs2:=hb2 p (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _)) hp);have ho1:=hb3 p (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _)) hp);have ho2:=hb4 p (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hp);rcases lt_or_gt_of_ne hx_ne with hleft|hright
  ·
    have huv0:sC m u v p=0∧sC m u v p₀=0:=by
      rcases lt_or_gt_of_ne hu with hlt|hgt
      . have hneg:o2d p₀ u v < 0:=by rw [hor_uv];nlinarith
        have hnegp:o2d p u v < 0:=ho1.2 hneg;simp [sC,hlt,not_lt.mpr hneg.le,not_lt.mpr hnegp.le]
      . have hpos:0 < o2d p₀ u v:=by rw [hor_uv];nlinarith
        have hposp:0 < o2d p u v:=ho1.1 hpos;simp [sC,hgt,not_lt.mpr hgt.le,not_lt.mpr hpos.le,not_lt.mpr hposp.le]
    have hvw0:sC m v w p=0∧sC m v w p₀=0:=by
      rcases lt_or_gt_of_ne hw with hlt|hgt
      . have hpos:0 < o2d p₀ v w:=by rw [hor_vw];nlinarith
        have hposp:0 < o2d p v w:=ho2.1 hpos;simp [sC,hlt,not_lt.mpr hlt.le,not_lt.mpr hpos.le,not_lt.mpr hposp.le]
      . have hneg:o2d p₀ v w < 0:=by rw [hor_vw];nlinarith
        have hnegp:o2d p v w < 0:=ho2.2 hneg;simp [sC,hgt,not_lt.mpr hneg.le,not_lt.mpr hnegp.le]
    rw [huv0.1,huv0.2,hvw0.1,hvw0.2]
  ·
    have huv_p:sC m u v p =
        if shY m u < shY m v then (if shY m p < shY m v then 1 else 0)
        else (if shY m v≤ shY m p then 1 else 0):=by
      rcases lt_or_gt_of_ne hu with hlt|hgt
      . have hpos:0 < o2d p₀ u v:=by rw [hor_uv];nlinarith
        have hposp:0 < o2d p u v:=ho1.1 hpos;have hup:shY m u < shY m p:=hs1.1 (hv▸hlt);simp [sC,hlt,hup.le,hposp]
      . have hneg:o2d p₀ u v < 0:=by rw [hor_uv];nlinarith
        have hnegp:o2d p u v < 0:=ho1.2 hneg;have hup:shY m p < shY m u:=hs1.2 (hv▸hgt);simp [sC,hgt,not_lt.mpr hgt.le,hup,hnegp]
    have huv_p0:sC m u v p₀ =
        if shY m u < shY m v then (if shY m p₀ < shY m v then 1 else 0)
        else (if shY m v≤ shY m p₀ then 1 else 0):=by
      rcases lt_or_gt_of_ne hu with hlt|hgt
      . have hpos:0 < o2d p₀ u v:=by rw [hor_uv];nlinarith
        have hlt':shY m u < shY m p₀:=hv▸hlt;simp only [sC,hv,hlt',↓reduceIte,lt_irrefl,hlt'.le,hpos,and_false,and_true]
      . have hneg:o2d p₀ u v < 0:=by rw [hor_uv];nlinarith
        have hgt':shY m p₀ < shY m u:=hv▸hgt;simp only [sC,hv,not_lt.mpr hgt'.le,hgt',↓reduceIte,le_refl,hneg,and_self]
    have hvw_p:sC m v w p =
        if shY m w < shY m v then (if shY m p < shY m v then 1 else 0)
        else (if shY m v≤ shY m p then 1 else 0):=by
      rcases lt_or_gt_of_ne hw with hlt|hgt
      . have hneg:o2d p₀ v w < 0:=by rw [hor_vw];nlinarith
        have hnegp:o2d p v w < 0:=ho2.2 hneg;have hwp:shY m w < shY m p:=hs2.1 (hv▸hlt);simp [sC,hlt,not_lt.mpr hlt.le,hwp.le,hnegp]
      . have hpos:0 < o2d p₀ v w:=by rw [hor_vw];nlinarith
        have hposp:0 < o2d p v w:=ho2.1 hpos;have hwp:shY m p < shY m w:=hs2.2 (hv▸hgt);simp [sC,hgt,not_lt.mpr hgt.le,hwp,hposp]
    have hvw_p0:sC m v w p₀ =
        if shY m w < shY m v then (if shY m p₀ < shY m v then 1 else 0)
        else (if shY m v≤ shY m p₀ then 1 else 0):=by
      rcases lt_or_gt_of_ne hw with hlt|hgt
      . have hneg:o2d p₀ v w < 0:=by rw [hor_vw];nlinarith
        have hlt':shY m w < shY m p₀:=hv▸hlt;simp only [sC,hv,not_lt.mpr hlt'.le,hlt',↓reduceIte,lt_irrefl,hlt'.le,hneg,and_false,and_true]
      . have hpos:0 < o2d p₀ v w:=by rw [hor_vw];nlinarith
        have hgt':shY m p₀ < shY m w:=hv▸hgt;simp only [sC,hv,not_lt.mpr hgt'.le,hgt',↓reduceIte,le_refl,hpos,and_self]
    rw [huv_p,huv_p0,hvw_p,hvw_p0];rw [hv]
    by_cases h1:shY m u < shY m p₀<;>by_cases h2:shY m w < shY m p₀ <;>
      by_cases hp_lt:shY m p < shY m p₀
    . simp [h1,h2,hp_lt,show (1:ZMod 2)+1=0 by decide]
    . simp [h1,h2,hp_lt]
    . simp [h1,h2,hp_lt,not_le.mpr hp_lt]
    . simp [h1,h2,hp_lt,not_lt.mp hp_lt]
    . simp [h1,h2,hp_lt,not_le.mpr hp_lt]
    . simp [h1,h2,hp_lt,not_lt.mp hp_lt]
    . simp [h1,h2,hp_lt,not_le.mpr hp_lt,show (1:ZMod 2)+1=0 by decide]
    . simp [h1,h2,hp_lt,not_lt.mp hp_lt]
noncomputable def rP {L:ℕ} [NeZero L] (c:Fin L→ P2) (m:ℝ) (p:P2):ZMod 2 :=
  ∑ i:Fin L,sC m (c i) (c (i+1)) p
lemma rP_lc {L:ℕ} [NeZero L] (hL:3≤ L) (c:Fin L→ P2) (m:ℝ)
    (hinjY:Function.Injective (fun i:Fin L=>shY m (c i)))
    {p₀:P2} (hnot:∀ i:Fin L,p₀∉segment ℝ (c i) (c (i+1))) :
    ∃ r > 0,∀ p∈Metric.ball p₀ r,rP c m p=rP c m p₀:=by
  by_cases hex:∃ i₀:Fin L,shY m (c i₀)=shY m p₀
  . rcases hex with ⟨i₀,hi₀⟩
    have huniq:∀ j:Fin L,shY m (c j)=shY m p₀→ j=i₀ :=
      fun j hj=>hinjY (hj.trans hi₀.symm)
    let jprev:Fin L:=i₀ - 1;have hjp1:jprev+1=i₀:=sub_add_cancel i₀ 1
    have hjp_ne:jprev≠i₀:=by
      intro h
      have h1:(1:Fin L)=0:=by
        have:=congrArg (fun x=>x - i₀) hjp1
        simpa [h] using this
      have:(1:ℕ) % L=0:=congrArg Fin.val h1
      rw [NmL (by omega)] at this;omega
    have hi0_p1_ne:i₀+1≠i₀:=by
      intro h
      have h1:(1:Fin L)=0:=by
        have:=congrArg (fun x=>x - i₀) h
        simpa using this
      have:(1:ℕ) % L=0:=congrArg Fin.val h1
      rw [NmL (by omega)] at this;omega
    have hpv:p₀≠c i₀:=fun h=>hnot i₀ (by rw [h];exact left_mem_segment ℝ (c i₀) (c (i₀+1)))
    obtain ⟨r_pair,hr_pair,hb_pair⟩:=sC_plcv hi₀ hpv
      (fun h=>hjp_ne (hinjY h)) (fun h=>hi0_p1_ne (hinjY h))
    let rest:Finset (Fin L):=(Finset.univ.erase i₀).erase jprev
    have hrest_loc:∀ i∈rest,∃ r > 0,∀ p∈Metric.ball p₀ r,sC m (c i) (c (i+1)) p=sC m (c i) (c (i+1)) p₀:=by
      intro i hi;have hne_jp:i≠jprev:=(FmE.mp hi).1;have hne_i0:i≠i₀:=(FmE.mp (FmE.mp hi).2).1
      have hne_p1:i+1≠i₀:=fun h=>hne_jp (by
        have:=congrArg (fun x=>x - 1) h;simpa [jprev] using this)
      exact sC_lca (hnot i) (fun h=>hne_i0 (huniq i h))
        (fun h=>hne_p1 (huniq (i+1) h))
    have hrest_all:∀ s:Finset (Fin L),s⊆rest→ ∃ r > 0,∀ i∈s,∀ p∈Metric.ball p₀ r,sC m (c i) (c (i+1)) p=sC m (c i) (c (i+1)) p₀:=by
      intro s
      induction s using Finset.induction_on with
      | empty=>intro _;exact ⟨1,zero_lt_one,fun _ h=>absurd h (Finset.notMem_empty _)⟩
      | @insert a s ha ih =>
        intro hs;obtain ⟨r1,hr1,hb1⟩:=hrest_loc a (hs (Finset.mem_insert_self a s))
        obtain ⟨r2,hr2,hb2⟩:=ih (fun i hi=>hs (Finset.mem_insert_of_mem hi))
        refine ⟨min r1 r2,lt_min hr1 hr2,fun i hi p hp=>?_⟩
        rcases FmI.mp hi with rfl|his
        . exact hb1 p (Metric.ball_subset_ball (min_le_left _ _) hp)
        . exact hb2 i his p (Metric.ball_subset_ball (min_le_right _ _) hp)
    obtain ⟨r_rest,hr_rest,hb_rest⟩:=hrest_all rest (Finset.Subset.refl _)
    refine ⟨min r_pair r_rest,lt_min hr_pair hr_rest,fun p hp=>?_⟩
    unfold rP
    have hsplit:(Finset.univ:Finset (Fin L))=insert jprev (insert i₀ rest):=by ext x;simp only [FmU,FmI,rest,FmE,and_true,true_iff];tauto
    have hnot1:jprev∉insert i₀ rest:=by simp [rest,hjp_ne]
    have hnot2:i₀∉rest:=by simp [rest]
    rw [hsplit,Finset.sum_insert hnot1,Finset.sum_insert hnot2,← add_assoc,Finset.sum_insert hnot1,Finset.sum_insert hnot2,← add_assoc]
    have hpair_eq:sC m (c jprev) (c (jprev+1)) p+sC m (c i₀) (c (i₀+1)) p =
        sC m (c jprev) (c (jprev+1)) p₀+sC m (c i₀) (c (i₀+1)) p₀:=by
      rw [hjp1];exact hb_pair p (Metric.ball_subset_ball (min_le_left _ _) hp)
    have hrest_eq : ∑ i∈rest,sC m (c i) (c (i+1)) p =
        ∑ i∈rest,sC m (c i) (c (i+1)) p₀ :=
      Finset.sum_congr rfl fun i hi=>hb_rest i hi p (Metric.ball_subset_ball (min_le_right _ _) hp)
    rw [hpair_eq,hrest_eq]
  . push Not at hex
    have hall:∀ i:Fin L,∃ r > 0,∀ p∈Metric.ball p₀ r,sC m (c i) (c (i+1)) p=sC m (c i) (c (i+1)) p₀ :=
      fun i=>sC_lca (hnot i) (hex i) (hex (i+1))
    have hall_fin:∀ s:Finset (Fin L),∃ r > 0,∀ i∈s,∀ p∈Metric.ball p₀ r,sC m (c i) (c (i+1)) p=sC m (c i) (c (i+1)) p₀:=by
      intro s
      induction s using Finset.induction_on with
      | empty=>exact ⟨1,zero_lt_one,fun _ h=>absurd h (Finset.notMem_empty _)⟩
      | @insert a s _ ih =>
        obtain ⟨r1,hr1,hb1⟩:=hall a;obtain ⟨r2,hr2,hb2⟩:=ih
        refine ⟨min r1 r2,lt_min hr1 hr2,fun i hi p hp=>?_⟩
        rcases FmI.mp hi with rfl|his
        . exact hb1 p (Metric.ball_subset_ball (min_le_left _ _) hp)
        . exact hb2 i his p (Metric.ball_subset_ball (min_le_right _ _) hp)
    obtain ⟨r,hr,hb⟩:=hall_fin Finset.univ
    refine ⟨r,hr,fun p hp=>Finset.sum_congr rfl fun i _=>hb i (FmU i) p hp⟩
lemma rP_cp {L:ℕ} [NeZero L] (hL:3≤ L) (c:Fin L→ P2) (m:ℝ)
    (hinjY:Function.Injective (fun i:Fin L=>shY m (c i)))
    (γ : ℝ→ P2) (hcont:ContinuousOn γ (Set.Icc 0 1))
    (havoid:∀ t∈Set.Icc (0:ℝ) 1,∀ i:Fin L,γ t∉segment ℝ (c i) (c (i+1))) :
    rP c m (γ 0)=rP c m (γ 1):=by
  let f:Set.Icc (0:ℝ) 1→ ZMod 2:=fun t=>rP c m (γ t.1)
  have hloc:IsLocallyConstant f:=by
    rw [IsLocallyConstant.iff_eventually_eq];intro t;obtain ⟨r,hr,hball⟩:=rP_lc hL c m hinjY (havoid t.1 t.2)
    have hcont':Continuous (fun s:Set.Icc (0:ℝ) 1=>γ s.1) :=
      continuousOn_iff_continuous_restrict.mp hcont
    have hmem:(fun s:Set.Icc (0:ℝ) 1=>γ s.1) ⁻¹' Metric.ball (γ t.1) r∈nhds t :=
      hcont'.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
    exact Filter.mem_of_superset hmem fun s hs=>hball (γ s.1) hs
  have hconn:PreconnectedSpace (Set.Icc (0:ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact hloc.apply_eq_of_isPreconnected (isPreconnected_univ)
    (Set.mem_univ ⟨0,by norm_num⟩) (Set.mem_univ ⟨1,by norm_num⟩)
end M85
namespace M85
open Classical
local instance (M:CM):Fintype M.V:=M.fintypeV
local instance (M:CM):DecidableEq M.V:=M.decEqV
local instance (M:CM):Fintype M.D:=M.fintypeD
local instance (M:CM):DecidableEq M.D:=M.decEqD
noncomputable def dV (θ : ℝ):P2:=mP2 (Real.cos θ) (Real.sin θ)
noncomputable def rV (θ : ℝ):P2:=mP2 (Real.sin θ) (-Real.cos θ)
lemma dirVec_sub_alpha (θ α : ℝ) :
    dV (θ - α)=Real.cos α • dV θ+Real.sin α • rV θ:=by
  ext i;fin_cases i
  . change Real.cos (θ - α)=Real.cos α*Real.cos θ+Real.sin α*Real.sin θ
    rw [Real.cos_sub];ring
  . change Real.sin (θ - α)=Real.cos α*Real.sin θ+Real.sin α*(-Real.cos θ)
    rw [Real.sin_sub];ring
lemma dirVec_add_alpha (θ α : ℝ) :
    dV (θ+α)=Real.cos α • dV θ - Real.sin α • rV θ:=by
  ext i;fin_cases i
  . change Real.cos (θ+α)=Real.cos α*Real.cos θ - Real.sin α*Real.sin θ
    rw [Real.cos_add];ring
  . change Real.sin (θ+α)=Real.cos α*Real.sin θ - Real.sin α*(-Real.cos θ)
    rw [Real.sin_add];ring
lemma pC_dV (θ : ℝ):pC (dV θ)=Complex.exp (θ*Complex.I):=by
  apply Complex.ext
  . simp [pC,dV,mkPt2_0]
  . simp [pC,dV,mkPt2_1]
lemma n_dV (θ : ℝ) : ‖dV θ‖=1:=by
  have hsq : ‖dV θ‖ ^ 2=1:=by rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)];simp [Fin.sum_univ_two,dV,mkPt2_0,mkPt2_1,Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (dV θ)]
lemma n_rV (θ : ℝ) : ‖rV θ‖=1:=by
  have hsq : ‖rV θ‖ ^ 2=1:=by rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)];simp [Fin.sum_univ_two,rV,mkPt2_0,mkPt2_1,Real.sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (rV θ)]
lemma sub_ldV {n:ℕ} (f:Fin n→ P2) (u v:Fin n) :
    f v - f u=‖pC (f v) - pC (f u)‖ • dV (dA f u v):=by
  have hpol:=Complex.norm_mul_exp_arg_mul_I (pC (f v) - pC (f u));ext i;fin_cases i
  . have hre:=congrArg Complex.re hpol
    change f v 0 - f u 0=‖pC (f v) - pC (f u)‖*Real.cos (dA f u v);simpa [pC,dA] using hre.symm
  . have him:=congrArg Complex.im hpol
    change f v 1 - f u 1=‖pC (f v) - pC (f u)‖*Real.sin (dA f u v);simpa [pC,dA] using him.symm
lemma dV_dAs {n:ℕ} {f:Fin n→ P2} {u v:Fin n} (huv:f u≠f v) :
    dV (dA f v u)=-dV (dA f u v):=by
  have h1:=sub_ldV f u v;have h2:=sub_ldV f v u
  have hnorm_eq : ‖pC (f u) - pC (f v)‖=‖pC (f v) - pC (f u)‖:=by rw [← norm_neg,neg_sub]
  have hpos:0 < ‖pC (f v) - pC (f u)‖ :=
    norm_pos_iff.mpr (pC_snz huv.symm)
  rw [hnorm_eq] at h2;have hneg:f u - f v=-(f v - f u):=(neg_sub _ _).symm;rw [h1,h2,← smul_neg] at hneg;exact smul_right_injective P2 (ne_of_gt hpos) hneg
lemma dirVec_dartAngle_symm_add {n:ℕ} {f:Fin n→ P2} {u v:Fin n} (huv:f u≠f v) (α : ℝ) :
    dV (dA f v u+α)=-Real.cos α • dV (dA f u v)+Real.sin α • rV (dA f u v):=by
  have hsym:=dV_dAs huv
  have hcos:Real.cos (dA f v u)=-Real.cos (dA f u v):=by
    have:=congrArg (fun p:P2=>p 0) hsym
    simpa [dV,mkPt2_0] using this
  have hsin:Real.sin (dA f v u)=-Real.sin (dA f u v):=by
    have:=congrArg (fun p:P2=>p 1) hsym
    simpa [dV,mkPt2_1] using this
  ext i;fin_cases i
  . change Real.cos (dA f v u+α) =
      -Real.cos α*Real.cos (dA f u v)+Real.sin α*Real.sin (dA f u v)
    rw [Real.cos_add,hcos,hsin];ring
  . change Real.sin (dA f v u+α) =
      -Real.cos α*Real.sin (dA f u v)+Real.sin α*(-Real.cos (dA f u v))
    rw [Real.sin_add,hcos,hsin];ring
lemma o2d_par {n:ℕ} (f:Fin n→ P2) (u v:Fin n) (t d:ℝ) :
    o2d (((1 - t) • f u+t • f v)+d • rV (dA f u v)) (f u) (f v) =
      -‖pC (f v) - pC (f u)‖*d:=by
  have hsub:=sub_ldV f u v
  have hx:f v 0 - f u 0=‖pC (f v) - pC (f u)‖*Real.cos (dA f u v):=by
    have:=congrArg (fun p:P2=>p 0) hsub;simpa [dV,mkPt2_0] using this
  have hy:f v 1 - f u 1=‖pC (f v) - pC (f u)‖*Real.sin (dA f u v):=by
    have:=congrArg (fun p:P2=>p 1) hsub;simpa [dV,mkPt2_1] using this
  set θ:=dA f u v;set L:=‖pC (f v) - pC (f u)‖
  have hfv0:f v 0=f u 0+L*Real.cos θ:=by linarith
  have hfv1:f v 1=f u 1+L*Real.sin θ:=by linarith
  unfold o2d;simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,rV,mkPt2_0,mkPt2_1];rw [hfv0,hfv1];have hcs:=Real.cos_sq_add_sin_sq θ
  have hcalc :
      (f u 0 - ((1 - t)*f u 0+t*(f u 0+L*Real.cos θ)+d*Real.sin θ)) *(f u 1+L*Real.sin θ - ((1 - t)*f u 1+t*(f u 1+L*Real.sin θ)+d*-Real.cos θ)) -
      (f u 1 - ((1 - t)*f u 1+t*(f u 1+L*Real.sin θ)+d*-Real.cos θ)) *(f u 0+L*Real.cos θ - ((1 - t)*f u 0+t*(f u 0+L*Real.cos θ)+d*Real.sin θ)) =
      -L*d*(Real.cos θ ^ 2+Real.sin θ ^ 2):=by ring
  rw [hcalc,hcs,mul_one]
noncomputable def sPt {n:ℕ} (f:Fin n→ P2) (u v:Fin n) (r α : ℝ):P2 :=
  f u+r • dV (dA f u v - α)
noncomputable def ePt {n:ℕ} (f:Fin n→ P2) (u v:Fin n) (r α : ℝ):P2 :=
  f v+r • dV (dA f v u+α)
lemma s_se_eq {n:ℕ} {f:Fin n→ P2} {u v:Fin n} (huv:f u≠f v)
    (r α s:ℝ) :
    let L:=‖pC (f v) - pC (f u)‖;let t:=(r*Real.cos α) / L+s*(1 - 2*(r*Real.cos α) / L)
    (1 - s) • sPt f u v r α+s • ePt f u v r α =
      ((1 - t) • f u+t • f v)+(r*Real.sin α) • rV (dA f u v):=by
  intro L t;have hL:L≠0:=ne_of_gt (norm_pos_iff.mpr (pC_snz huv.symm));have hsub:=sub_ldV f u v
  have hdir:dV (dA f u v)=L⁻¹ • (f v - f u):=by rw [hsub,smul_smul,inv_mul_cancel₀ hL,one_smul]
  unfold sPt ePt;rw [dirVec_sub_alpha,dirVec_dartAngle_symm_add huv,hdir];ext i;simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,t]
  field_simp [hL]
  ring
lemma exists_pos_dist_of_disjoint_compact {α : Type*} [MetricSpace α] {A B:Set α}
    (hA:IsCompact A) (hB:IsCompact B) (hdisj:Disjoint A B) :
    ∃ δ > 0,∀ a∈A,∀ b∈B,δ≤ dist a b:=by
  by_cases hAe:A.Nonempty
  . by_cases hBe:B.Nonempty
    . have hAB:IsCompact (A ×ˢ B):=hA.prod hB
      have hne:(A ×ˢ B).Nonempty:=hAe.prod hBe
      have hcont:ContinuousOn (fun p : α×α=>dist p.1 p.2) (A ×ˢ B) :=
        continuous_dist.continuousOn
      obtain ⟨⟨a₀,b₀⟩,hmem,hmin⟩:=hAB.exists_isMinOn hne hcont
      have hpos:0 < dist a₀ b₀:=dist_pos.mpr fun hEq =>
        Set.disjoint_left.mp hdisj hmem.1 (by rw [hEq];exact hmem.2)
      exact ⟨dist a₀ b₀,hpos,fun a ha b hb=>hmin (Set.mk_mem_prod ha hb)⟩
    . refine ⟨1,zero_lt_one,fun _ _ b hb=>absurd ⟨b,hb⟩ hBe⟩
  . refine ⟨1,zero_lt_one,fun a ha _ _=>absurd ⟨a,ha⟩ hAe⟩
lemma iC_seg (x y:P2):IsCompact (segment ℝ x y):=by
  rw [segment_eq_image]
  exact isCompact_Icc.image
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
lemma c_dV:Continuous dV:=by
  have hcomp:dV=fun θ : ℝ=>(EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos θ,Real.sin θ]:=by ext θ i;fin_cases i<;>rfl
  rw [hcomp]
  have:Continuous (fun θ : ℝ=>![Real.cos θ,Real.sin θ]):=by
    rw [continuous_pi_iff];intro i;fin_cases i
    . exact Real.continuous_cos
    . exact Real.continuous_sin
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp this
lemma cO_arc (p:P2) (r a b:ℝ) :
    ContinuousOn (fun s:ℝ=>p+r • dV ((1 - s)*a+s*b)) (Set.Icc 0 1):=by
  have hlin:Continuous (fun s:ℝ=>(1 - s)*a+s*b):=by fun_prop
  exact (continuous_const.add ((c_dV.comp hlin).const_smul r)).continuousOn
lemma noor {p₀:P2} {θ φ α a b c:ℝ}
    (hα0:0 < α) (hα1 : α < Real.pi / 2)
    (ha:0 < a) (hb:0 < b) (hba:b*Real.cos α≤ a*Real.sin α) (hc:0≤ c)
    (hcos:Real.cos (φ - θ) < Real.cos α) :
    p₀+a • dV θ+b • rV θ≠p₀+c • dV φ:=by
  intro hEq
  have hdiff:a • dV θ+b • rV θ=c • dV φ:=by
    have:=congrArg (fun x=>x - p₀) hEq
    simpa [add_assoc] using this
  have h0:a*Real.cos θ+b*Real.sin θ=c*Real.cos φ:=by
    have:=congrArg (fun x:P2=>x 0) hdiff
    simpa [dV,rV,mkPt2_0] using this
  have h1:a*Real.sin θ - b*Real.cos θ=c*Real.sin φ:=by
    have:=congrArg (fun x:P2=>x 1) hdiff
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,dV,rV,mkPt2_1] at this;linarith
  have hdot:c*Real.cos (φ - θ)=a:=by
    rw [Real.cos_sub];have hcs:=Real.cos_sq_add_sin_sq θ
    have hlin:c*(Real.cos φ*Real.cos θ+Real.sin φ*Real.sin θ) =
        (c*Real.cos φ)*Real.cos θ+(c*Real.sin φ)*Real.sin θ:=by ring
    rw [hlin,← h0,← h1]
    have hlin2:(a*Real.cos θ+b*Real.sin θ)*Real.cos θ +(a*Real.sin θ - b*Real.cos θ)*Real.sin θ =
        a*(Real.cos θ ^ 2+Real.sin θ ^ 2):=by ring
    rw [hlin2,hcs,mul_one]
  have hsq:c ^ 2=a ^ 2+b ^ 2:=by
    have hcs1:=Real.cos_sq_add_sin_sq θ;have hcs2:=Real.cos_sq_add_sin_sq φ
    have hsum:(c*Real.cos φ) ^ 2+(c*Real.sin φ) ^ 2 =
        (a*Real.cos θ+b*Real.sin θ) ^ 2+(a*Real.sin θ - b*Real.cos θ) ^ 2:=by
      rw [h0,h1]
    have hL:(c*Real.cos φ) ^ 2+(c*Real.sin φ) ^ 2=c ^ 2*(Real.cos φ ^ 2+Real.sin φ ^ 2):=by ring
    have hR:(a*Real.cos θ+b*Real.sin θ) ^ 2+(a*Real.sin θ - b*Real.cos θ) ^ 2 =
        (a ^ 2+b ^ 2)*(Real.cos θ ^ 2+Real.sin θ ^ 2):=by ring
    rw [hL,hR,hcs1,hcs2,mul_one,mul_one] at hsum;exact hsum
  have hca_pos:0 < Real.cos α:=Real.cos_pos_of_mem_Ioo ⟨by linarith,hα1⟩;have hsa_pos:0 < Real.sin α:=Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hc_pos:0 < c:=by
    by_contra hle;push Not at hle
    have hc0:c=0:=le_antisymm hle hc;rw [hc0] at hdot;linarith
  have hca_le:c*Real.cos α≤ a:=by
    have h1':(c*Real.cos α) ^ 2≤ a ^ 2:=by
      have hb_sq:(b*Real.cos α) ^ 2≤ (a*Real.sin α) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hb.le hca_pos.le) hba 2
      have hcsa:=Real.cos_sq_add_sin_sq α
      have hL:(c*Real.cos α) ^ 2=a ^ 2*Real.cos α ^ 2+(b*Real.cos α) ^ 2:=by rw [mul_pow,hsq];ring
      have hR:a ^ 2=a ^ 2*Real.cos α ^ 2+(a*Real.sin α) ^ 2:=by
        calc a ^ 2=a ^ 2*(Real.cos α ^ 2+Real.sin α ^ 2):=by rw [hcsa,mul_one]
          _=a ^ 2*Real.cos α ^ 2+(a*Real.sin α) ^ 2:=by ring
      linarith
    nlinarith [mul_pos hc_pos hca_pos]
  nlinarith [mul_lt_mul_of_pos_left hcos hc_pos]
lemma noor_n {θ φ α a b c:ℝ}
    (hα0:0 < α) (hα1 : α < Real.pi / 2)
    (ha:0 < a) (hb:0 < b) (hba:b*Real.cos α≤ a*Real.sin α) (hc:0≤ c)
    (hcos:Real.cos (φ - θ) < Real.cos α) :
    a • dV θ - b • rV θ≠c • dV φ:=by
  intro hdiff
  have h0:a*Real.cos θ - b*Real.sin θ=c*Real.cos φ:=by
    have:=congrArg (fun x:P2=>x 0) hdiff
    simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,dV,rV,mkPt2_0] at this;linarith
  have h1:a*Real.sin θ+b*Real.cos θ=c*Real.sin φ:=by
    have:=congrArg (fun x:P2=>x 1) hdiff
    simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,dV,rV,mkPt2_1] at this;linarith
  have hdot:c*Real.cos (φ - θ)=a:=by
    rw [Real.cos_sub];have hcs:=Real.cos_sq_add_sin_sq θ
    have hlin:c*(Real.cos φ*Real.cos θ+Real.sin φ*Real.sin θ) =
        (c*Real.cos φ)*Real.cos θ+(c*Real.sin φ)*Real.sin θ:=by ring
    rw [hlin,← h0,← h1]
    have hlin2:(a*Real.cos θ - b*Real.sin θ)*Real.cos θ +(a*Real.sin θ+b*Real.cos θ)*Real.sin θ =
        a*(Real.cos θ ^ 2+Real.sin θ ^ 2):=by ring
    rw [hlin2,hcs,mul_one]
  have hsq:c ^ 2=a ^ 2+b ^ 2:=by
    have hcs1:=Real.cos_sq_add_sin_sq θ;have hcs2:=Real.cos_sq_add_sin_sq φ
    have hsum:(c*Real.cos φ) ^ 2+(c*Real.sin φ) ^ 2 =
        (a*Real.cos θ - b*Real.sin θ) ^ 2+(a*Real.sin θ+b*Real.cos θ) ^ 2:=by
      rw [h0,h1]
    have hL:(c*Real.cos φ) ^ 2+(c*Real.sin φ) ^ 2=c ^ 2*(Real.cos φ ^ 2+Real.sin φ ^ 2):=by ring
    have hR:(a*Real.cos θ - b*Real.sin θ) ^ 2+(a*Real.sin θ+b*Real.cos θ) ^ 2 =
        (a ^ 2+b ^ 2)*(Real.cos θ ^ 2+Real.sin θ ^ 2):=by ring
    rw [hL,hR,hcs1,hcs2,mul_one,mul_one] at hsum;exact hsum
  have hca_pos:0 < Real.cos α:=Real.cos_pos_of_mem_Ioo ⟨by linarith,hα1⟩
  have hc_pos:0 < c:=by
    by_contra hle;push Not at hle
    have hc0:c=0:=le_antisymm hle hc;rw [hc0] at hdot;linarith
  have hca_le:c*Real.cos α≤ a:=by
    have h1':(c*Real.cos α) ^ 2≤ a ^ 2:=by
      have hb_sq:(b*Real.cos α) ^ 2≤ (a*Real.sin α) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hb.le hca_pos.le) hba 2
      have hcsa:=Real.cos_sq_add_sin_sq α
      have hL:(c*Real.cos α) ^ 2=a ^ 2*Real.cos α ^ 2+(b*Real.cos α) ^ 2:=by rw [mul_pow,hsq];ring
      have hR:a ^ 2=a ^ 2*Real.cos α ^ 2+(a*Real.sin α) ^ 2:=by
        calc a ^ 2=a ^ 2*(Real.cos α ^ 2+Real.sin α ^ 2):=by rw [hcsa,mul_one]
          _=a ^ 2*Real.cos α ^ 2+(a*Real.sin α) ^ 2:=by ring
      linarith
    nlinarith [mul_pos hc_pos hca_pos]
  nlinarith [mul_lt_mul_of_pos_left hcos hc_pos]
lemma ex_sc_nb {n:ℕ} (G:SimpleGraph (Fin n)) {u₀ v₀:Fin n}
    (huv:G.Adj u₀ v₀) (hreach:(G.deleteEdges {s(u₀,v₀)}).Reachable v₀ u₀) :
    ∃ (L:ℕ) (hL:3≤ L) (c:Fin L→ Fin n),Function.Injective c ∧c ⟨0,by omega⟩=u₀∧c ⟨1,by omega⟩=v₀ ∧
      letI:NeZero L:=⟨by omega⟩
      ∀ i:Fin L,G.Adj (c i) (c (i+1)):=by
  obtain ⟨p⟩:=hreach;let q:=p.toPath;let vs:=q.1.support;have hnodup:vs.Nodup:=q.2.support_nodup;have hne_nil:vs≠[]:=SimpleGraph.Walk.support_ne_nil q.1;have hhead:vs.head hne_nil=v₀:=SimpleGraph.Walk.head_support q.1;have hlast:vs.getLast hne_nil=u₀:=SimpleGraph.Walk.getLast_support q.1
  have hlen_ge:3≤ vs.length:=by
    have hlen_ge2:2≤ vs.length:=by
      cases hw:q.1 with
      | nil=>exact absurd huv (G.loopless.irrefl u₀)
      | cons _ _=>simp [vs,hw]
    by_contra hlt
    have hlen2:vs.length=2:=by omega
    cases hw:q.1 with
    | nil=>simp [vs,hw] at hlen2
    | @cons _ b _ hab p' =>
      cases p' with
      | nil =>
        exact hab.2 ⟨Set.mem_singleton_iff.mpr Sym2.eq_swap,(G.ne_of_adj huv).symm⟩
      | cons _ _=>simp [vs,hw] at hlen2
  set L:=vs.length with hL_def;have hL:3≤ L:=hlen_ge
  letI:NeZero L:=⟨by omega⟩
  let c:Fin L→ Fin n:=fun i =>
    if h:i.1=0 then u₀ else vs.get ⟨i.1 - 1,by omega⟩
  have hc_last:vs.get ⟨L - 1,by omega⟩=u₀:=by
    have:=List.getLast_eq_getElem hne_nil
    simpa [L] using this.symm.trans hlast
  have hc_eq:∀ i:Fin L,c i=vs.get ⟨(i.1+L - 1) % L,Nat.mod_lt _ (by omega)⟩:=by
    intro i;have hlt:=i.2
    by_cases hi0:i.1=0
    . simp only [c,hi0,↓reduceDIte]
      have hmod:(0+L - 1) % L=L - 1:=by rw [zero_add];exact NmL (by omega)
      have hfin:(⟨(0+L - 1) % L,Nat.mod_lt _ (by omega)⟩:Fin vs.length)=⟨L - 1,by rw [← hL_def];omega⟩:=Fin.ext hmod;rw [hfin,hc_last]
    . simp only [c,hi0,↓reduceDIte]
      have hmod:(i.1+L - 1) % L=i.1 - 1:=by
        rw [show i.1+L - 1=(i.1 - 1)+L by omega,Nat.add_mod_right,NmL (by omega)]
      congr 1;exact Fin.ext hmod.symm
  have hinj:Function.Injective c:=by
    intro i j hEq;rw [hc_eq i,hc_eq j] at hEq;have hidx:=(List.nodup_iff_injective_get.mp hnodup) hEq;have hval:=congrArg Fin.val hidx;dsimp only at hval;have hi:=i.2;have hj:=j.2
    by_cases hi0:i.1=0<;>by_cases hj0:j.1=0
    . exact Fin.ext (hi0.trans hj0.symm)
    . rw [hi0,NmL (by omega:0+L - 1 < L),show j.1+L - 1=(j.1 - 1)+L by omega,Nat.add_mod_right,NmL (by omega)] at hval;omega
    . rw [hj0,NmL (by omega:0+L - 1 < L),show i.1+L - 1=(i.1 - 1)+L by omega,Nat.add_mod_right,NmL (by omega)] at hval;omega
    . rw [show i.1+L - 1=(i.1 - 1)+L by omega,Nat.add_mod_right,NmL (by omega),show j.1+L - 1=(j.1 - 1)+L by omega,Nat.add_mod_right,NmL (by omega)] at hval
      exact Fin.ext (by omega)
  have hc0:c ⟨0,by omega⟩=u₀:=by simp [c]
  have hc1:c ⟨1,by omega⟩=v₀:=by
    simp only [c,show (1:ℕ)≠0 by omega,↓reduceDIte]
    have:=List.head_eq_getElem_zero hne_nil
    simpa using this.symm.trans hhead
  have hadj_vs:∀ k (hk:k+1 < L),G.Adj (vs.get ⟨k,by omega⟩) (vs.get ⟨k+1,hk⟩):=by intro k hk;have hchain:=SimpleGraph.Walk.isChain_adj_support q.1;have hpair:=List.isChain_iff_getElem.mp hchain k hk;exact hpair.1
  refine ⟨L,hL,c,hinj,hc0,hc1,fun i=>?_⟩
  have hilt:=i.2
  by_cases hi0:i.1=0
  . have hi_eq:i=⟨0,by omega⟩:=Fin.ext hi0
    have hip1:i+1=⟨1,by omega⟩:=by rw [hi_eq];ext;simp [NmL (by omega:1 < L)]
    rw [hip1,hi_eq,hc0,hc1];exact huv
  . by_cases hilast:i.1=L - 1
    . have hip1:i+1=⟨0,by omega⟩:=by
        ext;change (i.1+1 % L) % L=0
        rw [NmL (by omega:1 < L),show i.1+1=L by omega,Nat.mod_self]
      rw [hip1,hc0,← hc_last];simp only [c,hi0,↓reduceDIte];have h1:(⟨i.1 - 1,by rw [← hL_def];omega⟩:Fin vs.length)=⟨L - 2,by rw [← hL_def];omega⟩:=Fin.ext (by dsimp only;omega);have h2:(⟨L - 1,by rw [← hL_def];omega⟩:Fin vs.length)=⟨L - 2+1,by rw [← hL_def];omega⟩:=Fin.ext (by dsimp only;omega);rw [h1,h2];exact hadj_vs (L - 2) (by omega)
    . have hip1:i+1=⟨i.1+1,by omega⟩:=by
        ext;change (i.1+1 % L) % L=i.1+1
        rw [NmL (by omega:1 < L),NmL (by omega)]
      rw [hip1]
      simp only [c,hi0,show i.1+1≠0 by omega,↓reduceDIte]
      have h2:(⟨i.1+1 - 1,by rw [← hL_def];omega⟩:Fin vs.length)=⟨i.1 - 1+1,by rw [← hL_def];omega⟩:=Fin.ext (by dsimp only;omega);rw [h2];exact hadj_vs (i.1 - 1) (by omega)
set_option maxHeartbeats 800000 in
theorem dM_nbdf {n:ℕ} (G:SimpleGraph (Fin n))
    (f:Fin n→ P2) (hf:vD G f)
    (d₀:(dM G f hf).D) (hnb:¬ (dM G f hf).iBr d₀) :
    ¬ (pS (dM G f hf).fN).r d₀ ((dM G f hf).rev d₀):=by
  let M:=dM G f hf;rcases d₀ with ⟨⟨u₀,v₀⟩,huv₀⟩
  have hreach_del:(G.deleteEdges {s(u₀,v₀)}).Reachable v₀ u₀:=by
    unfold CM.iBr at hnb;push Not at hnb
    have hle:(M.delE ⟨(u₀,v₀),huv₀⟩).tG≤ G.deleteEdges {s(u₀,v₀)}:=by
      intro a b ⟨⟨⟨⟨x,y⟩,hxy⟩,hne0,hne1⟩,h1,h2⟩;dsimp [M,dM,CM.dst] at h1 h2;subst h1;subst h2;change (G.deleteEdges {s(u₀,v₀)}).Adj x y;rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hxy,?_⟩
      rw [Set.mem_singleton_iff,Sym2.eq_iff];rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      . exact hne0 rfl
      . exact hne1 rfl
    exact (hnb.mono hle).symm
  obtain ⟨L,hL,c,hc_inj,hc0,hc1,hc_adj⟩:=ex_sc_nb G huv₀ hreach_del
  letI:NeZero L:=⟨by omega⟩
  obtain ⟨m,hm_inj⟩:=ex_gsh f hf.1
  have hinjY:Function.Injective (fun i:Fin L=>shY m (f (c i))) :=
    fun i j h=>hc_inj (by by_contra hne;exact hm_inj _ _ hne h)
  let badT:Finset ℝ:=Finset.univ.image fun w:Fin n =>
    (shY m (f w) - shY m (f u₀)) / (shY m (f v₀) - shY m (f u₀))
  have hIoo_inf:(Set.Ioo (1 / 4:ℝ) (3 / 4)).Infinite:=Set.Ioo_infinite (by norm_num);obtain ⟨t₀,ht₀_mem,ht₀_not⟩:=hIoo_inf.exists_notMem_finset badT;let p₀:P2:=(1 - t₀) • f u₀+t₀ • f v₀
  have hp₀_y_ne:∀ w:Fin n,shY m (f w)≠shY m p₀:=by
    intro w hEq
    have hne_uv:shY m (f v₀) - shY m (f u₀)≠0 :=
      sub_ne_zero.mpr (hm_inj v₀ u₀ (G.ne_of_adj huv₀).symm)
    have hpy:shY m p₀=(1 - t₀)*shY m (f u₀)+t₀*shY m (f v₀):=by unfold shY p₀;simp [PiLp.add_apply,PiLp.smul_apply];ring
    have ht_eq:t₀=(shY m (f w) - shY m (f u₀)) / (shY m (f v₀) - shY m (f u₀)):=by
      field_simp [hne_uv];linarith
    exact ht₀_not (Finset.mem_image.mpr ⟨w,FmU w,ht_eq.symm⟩)
  have hp₀_not_other:∀ i:Fin L,i≠0→ p₀∉segment ℝ (f (c i)) (f (c (i+1))):=by
    intro i hi hmem
    have hp0_mem:p₀∈segment ℝ (f u₀) (f v₀) :=
      ⟨1 - t₀,t₀,by linarith [ht₀_mem.2],by linarith [ht₀_mem.1],by ring,rfl⟩
    have hne_u0:p₀≠f u₀:=by intro hEq;have h:=congrArg (shY m) hEq;exact hp₀_y_ne u₀ h.symm
    have hne_v0:p₀≠f v₀:=by intro hEq;have h:=congrArg (shY m) hEq;exact hp₀_y_ne v₀ h.symm
    by_cases hshare:c i=u₀∨c i=v₀∨c (i+1)=u₀∨c (i+1)=v₀
    ·
      have hseg_shared:∀ a b₁ b₂:Fin n,G.Adj a b₁→ G.Adj a b₂→ b₁≠b₂ →
          p₀∈segment ℝ (f a) (f b₁)→ p₀∈segment ℝ (f a) (f b₂)→ p₀=f a:=by
        intro a b₁ b₂ h1 h2 hne hm1 hm2
        by_contra hpa
        rw [segment_eq_image] at hm1 hm2;rcases hm1 with ⟨s1,⟨hs10,hs11⟩,hEq1⟩;rcases hm2 with ⟨s2,⟨hs20,hs21⟩,hEq2⟩
        have hs1_pos:0 < s1:=lt_of_le_of_ne hs10 (fun h=>hpa (by rw [← hEq1,← h];simp))
        have hs2_pos:0 < s2:=lt_of_le_of_ne hs20 (fun h=>hpa (by rw [← hEq2,← h];simp))
        have hcol:s1 • (f b₁ - f a)=s2 • (f b₂ - f a):=by
          have:(1 - s1) • f a+s1 • f b₁=(1 - s2) • f a+s2 • f b₂:=hEq1.trans hEq2.symm
          ext k;have hk:=congrArg (fun p:P2=>p k) this
          simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] at hk ⊢;linarith
        by_cases hle:s1≤ s2
        . have hmem2:f b₂∈segment ℝ (f a) (f b₁):=by
            refine ⟨1 - s1 / s2,s1 / s2,by linarith [(div_le_one hs2_pos).mpr hle],div_nonneg hs1_pos.le hs2_pos.le,by ring,?_⟩
            ext k;have hk:=congrArg (fun p:P2=>p k) hcol
            simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] at hk ⊢;have hs2_ne:s2≠0:=ne_of_gt hs2_pos
            field_simp [hs2_ne];linarith
          rcases hf.2.1 a b₁ h1 b₂ hmem2 with h|h
          . exact G.ne_of_adj h2 h.symm
          . exact hne h.symm
        . push Not at hle
          have hmem1:f b₁∈segment ℝ (f a) (f b₂):=by
            refine ⟨1 - s2 / s1,s2 / s1,by linarith [(div_le_one hs1_pos).mpr hle.le],div_nonneg hs2_pos.le hs1_pos.le,by ring,?_⟩
            ext k;have hk:=congrArg (fun p:P2=>p k) hcol
            simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] at hk ⊢;have hs1_ne:s1≠0:=ne_of_gt hs1_pos
            field_simp [hs1_ne];linarith
          rcases hf.2.1 a b₂ h2 b₁ hmem1 with h|h
          . exact G.ne_of_adj h1 h.symm
          . exact hne h
      have hi_ne0:i≠⟨0,by omega⟩:=hi;rcases hshare with h|h|h|h
      . exact hi_ne0 (hc_inj (h.trans hc0.symm))
      . have hci:i=⟨1,by omega⟩:=hc_inj (h.trans hc1.symm)
        have hne_next:c (i+1)≠u₀:=by intro hEq;have hi1:i+1=⟨0,by omega⟩:=hc_inj (hEq.trans hc0.symm);rw [hci] at hi1;have hval:(1+1 % L) % L=0:=congrArg Fin.val hi1;rw [NmL (by omega:1 < L),NmL (by omega:1+1 < L)] at hval;omega
        rw [segment_symm] at hp0_mem;exact hne_v0 (hseg_shared v₀ u₀ (c (i+1)) huv₀.symm (h▸hc_adj i) hne_next.symm hp0_mem (h▸hmem))
      . have hci1:i+1=⟨0,by omega⟩:=hc_inj (h.trans hc0.symm)
        have hne_ci:c i≠v₀:=by intro hEq;have hci:i=⟨1,by omega⟩:=hc_inj (hEq.trans hc1.symm);rw [hci] at hci1;have hval:(1+1 % L) % L=0:=congrArg Fin.val hci1;rw [NmL (by omega:1 < L),NmL (by omega:1+1 < L)] at hval;omega
        rw [segment_symm] at hmem;exact hne_u0 (hseg_shared u₀ v₀ (c i) huv₀ (h▸(hc_adj i).symm) hne_ci.symm hp0_mem (h▸hmem))
      . have hci1:i+1=⟨1,by omega⟩:=hc_inj (h.trans hc1.symm)
        have hi0:i=⟨0,by omega⟩:=by
          have h1eq:(⟨1,by omega⟩:Fin L)=1:=by
            ext;simp [NmL (by omega:1 < L)]
          have hsub:i=(1:Fin L) - 1:=by
            rw [h1eq] at hci1
            have:=congrArg (fun x:Fin L=>x - 1) hci1
            simpa using this
          rw [hsub,sub_self];rfl
        exact hi_ne0 hi0
    . push Not at hshare
      exact Set.disjoint_left.mp
        (hf.2.2 u₀ v₀ (c i) (c (i+1)) huv₀ (hc_adj i)
          hshare.1.symm hshare.2.2.1.symm hshare.2.1.symm hshare.2.2.2.symm)
        hp0_mem hmem
  have hp₀_ball:∃ r_p0 > 0,(∀ p∈Metric.ball p₀ r_p0,(min (shY m (f u₀)) (shY m (f v₀)) < shY m p ∧shY m p < max (shY m (f u₀)) (shY m (f v₀))) ∧∀ i:Fin L,i≠0 →
          sC m (f (c i)) (f (c (i+1))) p=sC m (f (c i)) (f (c (i+1))) p₀):=by
    have hpy:shY m p₀=(1 - t₀)*shY m (f u₀)+t₀*shY m (f v₀):=by unfold shY p₀;simp [PiLp.add_apply,PiLp.smul_apply];ring
    have hne_uv:shY m (f u₀)≠shY m (f v₀):=hm_inj u₀ v₀ (G.ne_of_adj huv₀)
    have hmid_y:min (shY m (f u₀)) (shY m (f v₀)) < shY m p₀ ∧shY m p₀ < max (shY m (f u₀)) (shY m (f v₀)):=by
      rcases lt_or_gt_of_ne hne_uv with h|h
      . rw [min_eq_left h.le,max_eq_right h.le,hpy]
        exact ⟨by nlinarith [ht₀_mem.1],by nlinarith [ht₀_mem.2]⟩
      . rw [min_eq_right h.le,max_eq_left h.le,hpy]
        exact ⟨by nlinarith [ht₀_mem.2],by nlinarith [ht₀_mem.1]⟩
    obtain ⟨ry1,hry1,hby1⟩:=Metric.isOpen_iff.mp
      (isOpen_lt continuous_const (cShY m)) p₀ hmid_y.1
    obtain ⟨ry2,hry2,hby2⟩:=Metric.isOpen_iff.mp
      (isOpen_lt (cShY m) continuous_const) p₀ hmid_y.2
    have hother:∀ s:Finset (Fin L),(∀ i∈s,i≠0) →
        ∃ r > 0,∀ i∈s,∀ p∈Metric.ball p₀ r,sC m (f (c i)) (f (c (i+1))) p=sC m (f (c i)) (f (c (i+1))) p₀:=by
      intro s
      induction s using Finset.induction_on with
      | empty=>intro _;exact ⟨1,zero_lt_one,fun _ h=>absurd h (Finset.notMem_empty _)⟩
      | @insert a s _ ih =>
        intro hs
        obtain ⟨r1,hr1,hb1⟩:=sC_lca (hp₀_not_other a (hs a (Finset.mem_insert_self a s)))
          (hp₀_y_ne (c a)) (hp₀_y_ne (c (a+1)))
        obtain ⟨r2,hr2,hb2⟩:=ih (fun i hi=>hs i (Finset.mem_insert_of_mem hi))
        refine ⟨min r1 r2,lt_min hr1 hr2,fun i hi p hp=>?_⟩
        rcases FmI.mp hi with rfl|his
        . exact hb1 p (Metric.ball_subset_ball (min_le_left _ _) hp)
        . exact hb2 i his p (Metric.ball_subset_ball (min_le_right _ _) hp)
    obtain ⟨ro,hro,hbo⟩:=hother (Finset.univ.erase 0) (fun i hi=>(FmE.mp hi).1)
    refine ⟨min (min ry1 ry2) ro,lt_min (lt_min hry1 hry2) hro,fun p hp=>?_⟩
    refine ⟨⟨hby1 (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)) hp),hby2 (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_right _ _)) hp)⟩,fun i hi=>hbo i (FmE.mpr ⟨hi,FmU i⟩) p
        (Metric.ball_subset_ball (min_le_right _ _) hp)⟩
  obtain ⟨r_p0,hr_p0,hp₀_props⟩:=hp₀_ball
  have hr_exists:∃ r₀ > 0,(∀ u v:Fin n,G.Adj u v→ r₀ < ‖pC (f v) - pC (f u)‖ / 4) ∧(∀ v a b:Fin n,G.Adj a b→ v≠a→ v≠b →
        ∀ p∈segment ℝ (f a) (f b),r₀ < dist (f v) p) ∧(∀ u v a b:Fin n,G.Adj u v→ G.Adj a b→ u≠a→ u≠b→ v≠a→ v≠b →
        ∀ p∈segment ℝ (f u) (f v),∀ q∈segment ℝ (f a) (f b),r₀ < dist p q) ∧r₀ < r_p0:=by
    have h1:∀ s:Finset (Fin n×Fin n),∃ r > 0,∀ p∈s,G.Adj p.1 p.2→ r < ‖pC (f p.2) - pC (f p.1)‖ / 4:=by
      intro s
      induction s using Finset.induction_on with
      | empty=>exact ⟨1,zero_lt_one,fun _ h=>absurd h (Finset.notMem_empty _)⟩
      | @insert x s _ ih =>
        obtain ⟨r2,hr2,h2⟩:=ih
        by_cases hadj:G.Adj x.1 x.2
        . have hpos:0 < ‖pC (f x.2) - pC (f x.1)‖ / 4:=by
            have:=norm_pos_iff.mpr (pC_snz (fun h=>G.ne_of_adj hadj (hf.1 h).symm))
            linarith
          refine ⟨min (‖pC (f x.2) - pC (f x.1)‖ / 8) r2,lt_min (by linarith) hr2,fun p hp hp_adj=>?_⟩
          rcases FmI.mp hp with rfl|hps
          . exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
          . exact lt_of_le_of_lt (min_le_right _ _) (h2 p hps hp_adj)
        . exact ⟨r2,hr2,fun p hp hp_adj=>by
            rcases FmI.mp hp with rfl|hps
            . exact absurd hp_adj hadj
            . exact h2 p hps hp_adj⟩
    have h2:∀ s:Finset (Fin n×Fin n×Fin n),∃ r > 0,∀ x∈s,G.Adj x.2.1 x.2.2→ x.1≠x.2.1→ x.1≠x.2.2 →
        ∀ p∈segment ℝ (f x.2.1) (f x.2.2),r < dist (f x.1) p:=by
      intro s
      induction s using Finset.induction_on with
      | empty=>exact ⟨1,zero_lt_one,fun _ h=>absurd h (Finset.notMem_empty _)⟩
      | @insert x s _ ih =>
        obtain ⟨r2,hr2,h2'⟩:=ih
        by_cases hcnd:G.Adj x.2.1 x.2.2∧x.1≠x.2.1∧x.1≠x.2.2
        . have hdisj:Disjoint ({f x.1} : Set P2) (segment ℝ (f x.2.1) (f x.2.2)):=by
            rw [Set.disjoint_singleton_left];intro hmem;rcases hf.2.1 x.2.1 x.2.2 hcnd.1 x.1 hmem with h|h
            . exact hcnd.2.1 h
            . exact hcnd.2.2 h
          obtain ⟨δ,hδ,hd⟩:=exists_pos_dist_of_disjoint_compact isCompact_singleton
            (iC_seg (f x.2.1) (f x.2.2)) hdisj
          refine ⟨min (δ / 2) r2,lt_min (by linarith) hr2,fun y hy ha h1' h2'' p hp=>?_⟩
          rcases FmI.mp hy with rfl|hys
          . exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hd (f y.1) rfl p hp])
          . exact lt_of_le_of_lt (min_le_right _ _) (h2' y hys ha h1' h2'' p hp)
        . exact ⟨r2,hr2,fun y hy ha h1' h2'' p hp=>by
            rcases FmI.mp hy with rfl|hys
            . exact absurd ⟨ha,h1',h2''⟩ hcnd
            . exact h2' y hys ha h1' h2'' p hp⟩
    have h3:∀ s:Finset ((Fin n×Fin n)×(Fin n×Fin n)),∃ r > 0,∀ x∈s,G.Adj x.1.1 x.1.2→ G.Adj x.2.1 x.2.2 →
        x.1.1≠x.2.1→ x.1.1≠x.2.2→ x.1.2≠x.2.1→ x.1.2≠x.2.2 →
        ∀ p∈segment ℝ (f x.1.1) (f x.1.2),∀ q∈segment ℝ (f x.2.1) (f x.2.2),r < dist p q:=by
      intro s
      induction s using Finset.induction_on with
      | empty=>exact ⟨1,zero_lt_one,fun _ h=>absurd h (Finset.notMem_empty _)⟩
      | @insert x s _ ih =>
        obtain ⟨r2,hr2,h3'⟩:=ih
        by_cases hcnd:G.Adj x.1.1 x.1.2∧G.Adj x.2.1 x.2.2 ∧x.1.1≠x.2.1∧x.1.1≠x.2.2∧x.1.2≠x.2.1∧x.1.2≠x.2.2
        . have hdisj:=hf.2.2 x.1.1 x.1.2 x.2.1 x.2.2 hcnd.1 hcnd.2.1
            hcnd.2.2.1 hcnd.2.2.2.1 hcnd.2.2.2.2.1 hcnd.2.2.2.2.2
          obtain ⟨δ,hδ,hd⟩:=exists_pos_dist_of_disjoint_compact
            (iC_seg (f x.1.1) (f x.1.2)) (iC_seg (f x.2.1) (f x.2.2)) hdisj
          refine ⟨min (δ / 2) r2,lt_min (by linarith) hr2,fun y hy h1a h2a n1 n2 n3 n4 p hp q hq=>?_⟩
          rcases FmI.mp hy with rfl|hys
          . exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hd p hp q hq])
          . exact lt_of_le_of_lt (min_le_right _ _) (h3' y hys h1a h2a n1 n2 n3 n4 p hp q hq)
        . exact ⟨r2,hr2,fun y hy h1a h2a n1 n2 n3 n4 p hp q hq=>by
            rcases FmI.mp hy with rfl|hys
            . exact absurd ⟨h1a,h2a,n1,n2,n3,n4⟩ hcnd
            . exact h3' y hys h1a h2a n1 n2 n3 n4 p hp q hq⟩
    obtain ⟨r1,hr1,h1'⟩:=h1 Finset.univ;obtain ⟨r2,hr2,h2'⟩:=h2 Finset.univ;obtain ⟨r3,hr3,h3'⟩:=h3 Finset.univ
    refine ⟨min (min r1 r2) (min r3 (r_p0 / 2)),lt_min (lt_min hr1 hr2) (lt_min hr3 (by linarith)),?_,?_,?_,?_⟩
    . intro u v huv
      exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (h1' (u,v) (FmU _) huv)
    . intro v a b hab h1v h2v p hp
      exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (h2' (v,a,b) (FmU _) hab h1v h2v p hp)
    . intro u v a b huv hab n1 n2 n3 n4 p hp q hq
      exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _))
        (h3' ((u,v),(a,b)) (FmU _) huv hab n1 n2 n3 n4 p hp q hq)
    . exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith)
  obtain ⟨r₀,hr₀,hr_len,hr_vtx,hr_disj,hr_p0'⟩:=hr_exists
  have hα_exists:∃ α > 0,α < Real.pi / 4 ∧(∀ u v w:Fin n,G.Adj u v→ G.Adj u w→ v≠w →
        Real.cos (dA f u w - dA f u v) < Real.cos α ∧2*α < |dA f u w - dA f u v| ∧2*α < 2*Real.pi - |dA f u w - dA f u v|):=by
    have hall:∀ s:Finset (Fin n×Fin n×Fin n),∃ α > 0,α < Real.pi / 4 ∧∀ x∈s,G.Adj x.1 x.2.1→ G.Adj x.1 x.2.2→ x.2.1≠x.2.2 →
          Real.cos (dA f x.1 x.2.2 - dA f x.1 x.2.1) < Real.cos α ∧2*α < |dA f x.1 x.2.2 - dA f x.1 x.2.1| ∧2*α < 2*Real.pi - |dA f x.1 x.2.2 - dA f x.1 x.2.1|:=by
      intro s
      induction s using Finset.induction_on with
      | empty=>exact ⟨Real.pi / 8,by linarith [Real.pi_pos],by linarith [Real.pi_pos],fun _ h=>absurd h (Finset.notMem_empty _)⟩
      | @insert x s _ ih =>
        obtain ⟨α2,hα2_pos,hα2_lt,hα2⟩:=ih
        by_cases hcnd:G.Adj x.1 x.2.1∧G.Adj x.1 x.2.2∧x.2.1≠x.2.2
        . set θ₁:=dA f x.1 x.2.1
          set θ₂:=dA f x.1 x.2.2
          have hne : θ₁≠θ₂:=fun h=>hcnd.2.2
            (dA_inj hf x.1 ((SmN G x.1 _).mpr hcnd.1)
              ((SmN G x.1 _).mpr hcnd.2.1) h)
          have h1_rng : -Real.pi < θ₁:=Complex.neg_pi_lt_arg (pC (f x.2.1) - pC (f x.1));have h1_le : θ₁≤ Real.pi:=Complex.arg_le_pi (pC (f x.2.1) - pC (f x.1));have h2_rng : -Real.pi < θ₂:=Complex.neg_pi_lt_arg (pC (f x.2.2) - pC (f x.1));have h2_le : θ₂≤ Real.pi:=Complex.arg_le_pi (pC (f x.2.2) - pC (f x.1));have hgap1:0 < |θ₂ - θ₁|:=abs_pos.mpr (sub_ne_zero.mpr hne.symm)
          have hgap2 : |θ₂ - θ₁| < 2*Real.pi:=by rw [abs_lt];constructor<;>linarith
          have hcos_lt:Real.cos (θ₂ - θ₁) < 1:=by
            have hcos_abs:Real.cos (θ₂ - θ₁)=Real.cos |θ₂ - θ₁|:=by
              rcases le_or_gt 0 (θ₂ - θ₁) with h|h
              . rw [abs_of_nonneg h]
              . rw [abs_of_neg h,Real.cos_neg]
            rw [hcos_abs]
            set d:=|θ₂ - θ₁|
            by_cases hpi:d≤ Real.pi
            . calc Real.cos d < Real.cos 0:=Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨hgap1.le,hpi⟩ hgap1
                _=1:=Real.cos_zero
            . push Not at hpi
              have h2d_pos:0 < 2*Real.pi - d:=by linarith
              have h2d_le:2*Real.pi - d≤ Real.pi:=by linarith
              have hceq:Real.cos d=Real.cos (2*Real.pi - d):=by rw [Real.cos_two_pi_sub]
              rw [hceq]
              calc Real.cos (2*Real.pi - d) < Real.cos 0 :=
                    Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨h2d_pos.le,h2d_le⟩ h2d_pos
                _=1:=Real.cos_zero
          have hcont:ContinuousAt Real.cos 0:=Real.continuous_cos.continuousAt
          have hmem:Real.cos ⁻¹' Set.Ioi (Real.cos (θ₂ - θ₁))∈nhds (0:ℝ) :=
            hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by simpa using hcos_lt))
          obtain ⟨δ,hδ,hball⟩:=Metric.mem_nhds_iff.mp hmem;let α1:=min (min (δ / 2) (|θ₂ - θ₁| / 4)) ((2*Real.pi - |θ₂ - θ₁|) / 4);have hα1_pos:0 < α1:=lt_min (lt_min (by linarith) (by linarith)) (by linarith);let α:=min α1 α2;have hα_pos:0 < α:=lt_min hα1_pos hα2_pos;have hα_lt : α < Real.pi / 4:=lt_of_le_of_lt (min_le_right _ _) hα2_lt
          refine ⟨α,hα_pos,hα_lt,fun y hy ha1 ha2 hne'=>?_⟩
          rcases FmI.mp hy with rfl|hys
          . have hα_le1 : α≤ α1:=min_le_left _ _
            have hα_mem : α∈Metric.ball (0:ℝ) δ:=by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hα_pos];have : α1≤ δ / 2:=le_trans (min_le_left _ _) (min_le_left _ _);linarith
            refine ⟨hball hα_mem,?_,?_⟩
            . have : α1≤ |θ₂ - θ₁| / 4:=le_trans (min_le_left _ _) (min_le_right _ _)
              linarith
            . have : α1≤ (2*Real.pi - |θ₂ - θ₁|) / 4:=min_le_right _ _
              linarith
          . have h2':=hα2 y hys ha1 ha2 hne'
            have hα_le2 : α≤ α2:=min_le_right _ _
            have hcos_mono:Real.cos α2≤ Real.cos α :=
              Real.strictAntiOn_cos.antitoneOn ⟨hα_pos.le,by linarith⟩ ⟨hα2_pos.le,by linarith⟩ hα_le2
            exact ⟨lt_of_lt_of_le h2'.1 hcos_mono,by linarith [h2'.2.1],by linarith [h2'.2.2]⟩
        . exact ⟨α2,hα2_pos,hα2_lt,fun y hy ha1 ha2 hne'=>by
            rcases FmI.mp hy with rfl|hys
            . exact absurd ⟨ha1,ha2,hne'⟩ hcnd
            . exact hα2 y hys ha1 ha2 hne'⟩
    obtain ⟨α,hα0,hα1,hall'⟩:=hall Finset.univ
    exact ⟨α,hα0,hα1,fun u v w huv huw hne=>hall' (u,v,w) (FmU _) huv huw hne⟩
  obtain ⟨α,hα0,hα1,hα_props⟩:=hα_exists;have hcos_pos:0 < Real.cos α:=Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩;have hsin_pos:0 < Real.sin α:=Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hseg_avoids:∀ (u v:Fin n),G.Adj u v→ ∀ s∈Set.Icc (0:ℝ) 1,∀ a b:Fin n,G.Adj a b →
        (1 - s) • sPt f u v r₀ α+s • ePt f u v r₀ α∉segment ℝ (f a) (f b):=by
    intro u v huv s hs a b hab hmem
    have huv_ne:f u≠f v:=fun h=>G.ne_of_adj huv (hf.1 h)
    have hL_pos:0 < ‖pC (f v) - pC (f u)‖ :=
      norm_pos_iff.mpr (pC_snz huv_ne.symm)
    have hL_gt:r₀ < ‖pC (f v) - pC (f u)‖ / 4:=hr_len u v huv;set L_e:=‖pC (f v) - pC (f u)‖;have hL_gt':r₀ < L_e / 4:=hL_gt;set t:=(r₀*Real.cos α) / L_e+s*(1 - 2*(r₀*Real.cos α) / L_e)
    have hrc_le:r₀*Real.cos α≤ r₀:=by nlinarith [Real.cos_le_one α]
    have h1_nn:0≤ 1 - 2*(r₀*Real.cos α) / L_e:=by
      have h2L:2*(r₀*Real.cos α)≤ L_e:=by linarith
      have hdiv:2*(r₀*Real.cos α) / L_e≤ 1:=(div_le_one hL_pos).mpr h2L;linarith
    have h2div:2*(r₀*Real.cos α) / L_e=2*(r₀*Real.cos α / L_e):=by ring
    have ht_lo:r₀*Real.cos α / L_e≤ t:=by dsimp [t];nlinarith [hs.1,h1_nn]
    have ht_hi:t≤ 1 - r₀*Real.cos α / L_e:=by dsimp [t];nlinarith [hs.2,h1_nn,h2div]
    have hq_eq:=s_se_eq huv_ne r₀ α s;rw [hq_eq] at hmem;set base:=(1 - t) • f u+t • f v
    have hbase_mem:base∈segment ℝ (f u) (f v):=by have hrc_pos:0 < r₀*Real.cos α / L_e:=div_pos (mul_pos hr₀ hcos_pos) hL_pos;exact ⟨1 - t,t,by linarith,by linarith,by ring,rfl⟩
    by_cases hsame:(a=u∧b=v)∨(a=v∧b=u)
    ·
      have hor_zero:o2d (base+(r₀*Real.sin α) • rV (dA f u v)) (f u) (f v)=0:=by
        have hmem_uv:base+(r₀*Real.sin α) • rV (dA f u v)∈segment ℝ (f u) (f v):=by
          rcases hsame with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          . exact hmem
          . rwa [segment_symm] at hmem
        rw [segment_eq_image] at hmem_uv;rcases hmem_uv with ⟨τ,_,hEq⟩;rw [← hEq];unfold o2d;simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
      have hor_neg:=o2d_par f u v t (r₀*Real.sin α);have hpos:0 < L_e*(r₀*Real.sin α):=mul_pos hL_pos (mul_pos hr₀ hsin_pos);linarith
    . push Not at hsame
      by_cases hau:a=u
      . subst hau
        have hbv:b≠v:=hsame.1 rfl;rw [segment_eq_image] at hmem;rcases hmem with ⟨τ,⟨hτ0,_⟩,hEq⟩;have hsub_uv:=sub_ldV f a v;have hsub_ab:=sub_ldV f a b
        have hq_lhs:base+(r₀*Real.sin α) • rV (dA f a v) =
            f a+(t*L_e) • dV (dA f a v)+(r₀*Real.sin α) • rV (dA f a v):=by
          have:base - f a=t • (f v - f a):=by ext k;simp [base,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply];ring
          have h1:base=f a+(t*L_e) • dV (dA f a v):=by rw [← add_sub_cancel (f a) base,this,hsub_uv,smul_smul]
          rw [h1]
        have hq_rhs:(1 - τ) • f a+τ • f b =
            f a+(τ*‖pC (f b) - pC (f a)‖) • dV (dA f a b):=by
          have:(1 - τ) • f a+τ • f b - f a=τ • (f b - f a):=by ext k;simp [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply];ring
          rw [← add_sub_cancel (f a) ((1 - τ) • f a+τ • f b),this,hsub_ab,smul_smul]
        have htl_ge:r₀*Real.cos α≤ t*L_e:=by
          have:=(div_le_iff₀ hL_pos).mp ht_lo;linarith
        exact noor hα0 (by linarith [Real.pi_pos])
          (lt_of_lt_of_le (mul_pos hr₀ hcos_pos) htl_ge) (mul_pos hr₀ hsin_pos)
          (by nlinarith) (mul_nonneg hτ0 (norm_nonneg _))
          (hα_props a v b huv hab hbv.symm).1 (hq_lhs.symm.trans (hEq.symm.trans hq_rhs))
      . by_cases hbu:b=u
        . subst hbu
          have hav:a≠v:=fun h=>hsame.2 h rfl
          rw [segment_symm,segment_eq_image] at hmem;rcases hmem with ⟨τ,⟨hτ0,_⟩,hEq⟩;have hsub_uv:=sub_ldV f b v;have hsub_ba:=sub_ldV f b a
          have hq_lhs:base+(r₀*Real.sin α) • rV (dA f b v) =
              f b+(t*L_e) • dV (dA f b v)+(r₀*Real.sin α) • rV (dA f b v):=by
            have:base - f b=t • (f v - f b):=by ext k;simp [base,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply];ring
            have h1:base=f b+(t*L_e) • dV (dA f b v):=by rw [← add_sub_cancel (f b) base,this,hsub_uv,smul_smul]
            rw [h1]
          have hq_rhs:(1 - τ) • f b+τ • f a =
              f b+(τ*‖pC (f a) - pC (f b)‖) • dV (dA f b a):=by
            have:(1 - τ) • f b+τ • f a - f b=τ • (f a - f b):=by ext k;simp [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply];ring
            rw [← add_sub_cancel (f b) ((1 - τ) • f b+τ • f a),this,hsub_ba,smul_smul]
          have htl_ge:r₀*Real.cos α≤ t*L_e:=by
            have:=(div_le_iff₀ hL_pos).mp ht_lo;linarith
          exact noor hα0 (by linarith [Real.pi_pos])
            (lt_of_lt_of_le (mul_pos hr₀ hcos_pos) htl_ge) (mul_pos hr₀ hsin_pos)
            (by nlinarith) (mul_nonneg hτ0 (norm_nonneg _))
            (hα_props b v a huv hab.symm hav.symm).1 (hq_lhs.symm.trans (hEq.symm.trans hq_rhs))
        . by_cases hav:a=v
          . subst hav
            have hbu':b≠u:=hsame.2 rfl;rw [segment_eq_image] at hmem;rcases hmem with ⟨τ,⟨hτ0,_⟩,hEq⟩;have hsub_vu:=sub_ldV f a u;have hsub_ab:=sub_ldV f a b
            have hnorm_sym : ‖pC (f u) - pC (f a)‖=L_e:=by
              show ‖pC (f u) - pC (f a)‖=‖pC (f a) - pC (f u)‖
              rw [← norm_neg,neg_sub]
            have hright_sym:rV (dA f u a)=-rV (dA f a u):=by
              have hsym:=dV_dAs huv_ne
              have hcos:Real.cos (dA f a u)=-Real.cos (dA f u a):=by
                have:=congrArg (fun p:P2=>p 0) hsym;simpa [dV,mkPt2_0] using this
              have hsin:Real.sin (dA f a u)=-Real.sin (dA f u a):=by
                have:=congrArg (fun p:P2=>p 1) hsym;simpa [dV,mkPt2_1] using this
              ext k;fin_cases k
              . change Real.sin (dA f u a)=-Real.sin (dA f a u);linarith
              . change -Real.cos (dA f u a)=-(-Real.cos (dA f a u));linarith
            have hq_diff:((1 - t)*L_e) • dV (dA f a u) - (r₀*Real.sin α) • rV (dA f a u) =
                (τ*‖pC (f b) - pC (f a)‖) • dV (dA f a b):=by
              have h1:base - f a=((1 - t)*L_e) • dV (dA f a u):=by
                have:base - f a=(1 - t) • (f u - f a):=by ext k;simp [base,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply];ring
                rw [this,hsub_vu,hnorm_sym,smul_smul]
              have h2:(1 - τ) • f a+τ • f b - f a=(τ*‖pC (f b) - pC (f a)‖) • dV (dA f a b):=by
                have:(1 - τ) • f a+τ • f b - f a=τ • (f b - f a):=by ext k;simp [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply];ring
                rw [this,hsub_ab,smul_smul]
              have h3:((1 - t)*L_e) • dV (dA f a u)+(r₀*Real.sin α) • rV (dA f u a) =
                  (τ*‖pC (f b) - pC (f a)‖) • dV (dA f a b):=by
                have hsub_eq:=congrArg (fun x=>x - f a) hEq
                rw [← h1,← h2]
                calc base - f a+(r₀*Real.sin α) • rV (dA f u a)
                    = base+(r₀*Real.sin α) • rV (dA f u a) - f a:=by abel
                  _=(1 - τ) • f a+τ • f b - f a:=hsub_eq.symm
              rw [hright_sym,smul_neg,← sub_eq_add_neg] at h3;exact h3
            have hA_ge:r₀*Real.cos α≤ (1 - t)*L_e:=by
              have:=(div_le_iff₀ hL_pos).mp (show r₀*Real.cos α / L_e≤ 1 - t by linarith)
              linarith
            exact noor_n hα0 (by linarith [Real.pi_pos])
              (lt_of_lt_of_le (mul_pos hr₀ hcos_pos) hA_ge) (mul_pos hr₀ hsin_pos)
              (by nlinarith) (mul_nonneg hτ0 (norm_nonneg _))
              (hα_props a u b huv.symm hab hbu'.symm).1 hq_diff
          . by_cases hbv:b=v
            . subst hbv
              have hau':a≠u:=hau;rw [segment_symm,segment_eq_image] at hmem;rcases hmem with ⟨τ,⟨hτ0,_⟩,hEq⟩;have hsub_vu:=sub_ldV f b u;have hsub_ba:=sub_ldV f b a
              have hnorm_sym : ‖pC (f u) - pC (f b)‖=L_e:=by
                show ‖pC (f u) - pC (f b)‖=‖pC (f b) - pC (f u)‖
                rw [← norm_neg,neg_sub]
              have hright_sym:rV (dA f u b)=-rV (dA f b u):=by
                have hsym:=dV_dAs huv_ne
                have hcos:Real.cos (dA f b u)=-Real.cos (dA f u b):=by
                  have:=congrArg (fun p:P2=>p 0) hsym;simpa [dV,mkPt2_0] using this
                have hsin:Real.sin (dA f b u)=-Real.sin (dA f u b):=by
                  have:=congrArg (fun p:P2=>p 1) hsym;simpa [dV,mkPt2_1] using this
                ext k;fin_cases k
                . change Real.sin (dA f u b)=-Real.sin (dA f b u);linarith
                . change -Real.cos (dA f u b)=-(-Real.cos (dA f b u));linarith
              have hq_diff:((1 - t)*L_e) • dV (dA f b u) - (r₀*Real.sin α) • rV (dA f b u) =
                  (τ*‖pC (f a) - pC (f b)‖) • dV (dA f b a):=by
                have h1:base - f b=((1 - t)*L_e) • dV (dA f b u):=by
                  have:base - f b=(1 - t) • (f u - f b):=by ext k;simp [base,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply];ring
                  rw [this,hsub_vu,hnorm_sym,smul_smul]
                have h2:(1 - τ) • f b+τ • f a - f b=(τ*‖pC (f a) - pC (f b)‖) • dV (dA f b a):=by
                  have:(1 - τ) • f b+τ • f a - f b=τ • (f a - f b):=by ext k;simp [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply];ring
                  rw [this,hsub_ba,smul_smul]
                have h3:((1 - t)*L_e) • dV (dA f b u)+(r₀*Real.sin α) • rV (dA f u b) =
                    (τ*‖pC (f a) - pC (f b)‖) • dV (dA f b a):=by
                  have hsub_eq:=congrArg (fun x=>x - f b) hEq
                  rw [← h1,← h2]
                  calc base - f b+(r₀*Real.sin α) • rV (dA f u b)
                      = base+(r₀*Real.sin α) • rV (dA f u b) - f b:=by abel
                    _=(1 - τ) • f b+τ • f a - f b:=hsub_eq.symm
                rw [hright_sym,smul_neg,← sub_eq_add_neg] at h3;exact h3
              have hA_ge:r₀*Real.cos α≤ (1 - t)*L_e:=by
                have:=(div_le_iff₀ hL_pos).mp (show r₀*Real.cos α / L_e≤ 1 - t by linarith)
                linarith
              exact noor_n hα0 (by linarith [Real.pi_pos])
                (lt_of_lt_of_le (mul_pos hr₀ hcos_pos) hA_ge) (mul_pos hr₀ hsin_pos)
                (by nlinarith) (mul_nonneg hτ0 (norm_nonneg _))
                (hα_props b u a huv.symm hab.symm hau'.symm).1 hq_diff
            ·
              have hdist_gt:=hr_disj u v a b huv hab (Ne.symm hau) (Ne.symm hbu) (Ne.symm hav) (Ne.symm hbv)
                base hbase_mem _ hmem
              have hdist_le:dist base (base+(r₀*Real.sin α) • rV (dA f u v))≤ r₀:=by
                rw [dist_eq_norm,sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos hr₀ hsin_pos),n_rV,mul_one]
                nlinarith [Real.sin_le_one α]
              linarith
  have hface_inv:∀ d:M.D,rP (fun i=>f (c i)) m (sPt f d.1.1 d.1.2 r₀ α) =
      rP (fun i=>f (c i)) m (sPt f (M.fN d).1.1 (M.fN d).1.2 r₀ α):=by
    intro d;rcases d with ⟨⟨u,v⟩,huv⟩
    have hp1:rP (fun i=>f (c i)) m (sPt f u v r₀ α) =
        rP (fun i=>f (c i)) m (ePt f u v r₀ α):=by
      let γ : ℝ→ P2:=fun s=>(1 - s) • sPt f u v r₀ α+s • ePt f u v r₀ α
      have hcont:ContinuousOn γ (Set.Icc 0 1) :=
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)).continuousOn
      have h0 : γ 0=sPt f u v r₀ α:=by simp [γ]
      have h1 : γ 1=ePt f u v r₀ α:=by simp [γ]
      rw [← h0,← h1]
      exact rP_cp hL (fun i=>f (c i)) m hinjY γ hcont
        (fun s hs i=>hseg_avoids u v huv s hs (c i) (c (i+1)) (hc_adj i))
    set w:=cS (G.neighborFinset v) (dA f v) u
    have hfn_eq:M.fN ⟨(u,v),huv⟩=⟨(v,w),(SmN G v w).mp
        (cycSucc_mem _ _ ((SmN G v u).mpr huv.symm))⟩:=rfl
    have hvw:G.Adj v w:=(SmN G v w).mp
      (cycSucc_mem _ _ ((SmN G v u).mpr huv.symm))
    have hp2:rP (fun i=>f (c i)) m (ePt f u v r₀ α) =
        rP (fun i=>f (c i)) m (sPt f v w r₀ α):=by
      set θ₁:=dA f v u;set θ₂:=dA f v w
      set θ₂':=if θ₁ < θ₂ then θ₂ else θ₂+2*Real.pi
      have hdir_end:dV (θ₂' - α)=dV (θ₂ - α):=by
        dsimp [θ₂']
        split_ifs
        . rfl
        . ext k;fin_cases k
          . change Real.cos (θ₂+2*Real.pi - α)=Real.cos (θ₂ - α)
            rw [show θ₂+2*Real.pi - α=(θ₂ - α)+2*Real.pi by ring,Real.cos_add_two_pi]
          . change Real.sin (θ₂+2*Real.pi - α)=Real.sin (θ₂ - α)
            rw [show θ₂+2*Real.pi - α=(θ₂ - α)+2*Real.pi by ring,Real.sin_add_two_pi]
      have hgap : θ₁+α < θ₂' - α:=by
        by_cases hwu:w=u
        . have hθ : θ₂=θ₁:=by simp [θ₁,θ₂,hwu]
          have hlt_f:¬ θ₁ < θ₂:=by linarith
          dsimp [θ₂'];rw [if_neg hlt_f,hθ];linarith
        . have hg:=hα_props v u w huv.symm hvw (Ne.symm hwu)
          dsimp [θ₂']
          split_ifs with hlt
          . rw [abs_of_pos (sub_pos.mpr hlt)] at hg;linarith
          . push Not at hlt
            have hne : θ₁≠θ₂:=fun h=>hwu (dA_inj hf v
              ((SmN G v w).mpr hvw)
              ((SmN G v u).mpr huv.symm) h.symm)
            have hgt : θ₂ < θ₁:=lt_of_le_of_ne hlt hne.symm;rw [abs_of_neg (sub_neg.mpr hgt)] at hg;linarith
      let γ : ℝ→ P2:=fun s=>f v+r₀ • dV ((1 - s)*(θ₁+α)+s*(θ₂' - α))
      have hcont:ContinuousOn γ (Set.Icc 0 1):=cO_arc (f v) r₀ (θ₁+α) (θ₂' - α)
      have h0 : γ 0=ePt f u v r₀ α:=by simp [γ,ePt,θ₁]
      have h1 : γ 1=sPt f v w r₀ α:=by simp [γ,sPt,hdir_end,θ₂]
      rw [← h0,← h1]
      apply rP_cp hL (fun i=>f (c i)) m hinjY γ hcont
      intro s hs i hmem;set a:=c i;set b:=c (i+1);have hab:G.Adj a b:=hc_adj i
      by_cases hshare:v=a∨v=b
      ·
        have hinc:∀ z:Fin n,G.Adj v z→ γ s∉segment ℝ (f v) (f z):=by
          intro z hvz hmz;rw [segment_eq_image] at hmz;rcases hmz with ⟨τ,⟨hτ0,_⟩,hEq⟩;set φ:=(1 - s)*(θ₁+α)+s*(θ₂' - α)
          have hφ_lo : θ₁ < φ:=by nlinarith [hs.1,hgap]
          have hφ_hi : φ < θ₂':=by nlinarith [hs.2,hgap]
          have hsub_vz:=sub_ldV f v z
          have hvec:r₀ • dV φ=(τ*‖pC (f z) - pC (f v)‖) • dV (dA f v z):=by
            have h1':(1 - τ) • f v+τ • f z - f v=τ • (f z - f v):=by ext k;simp [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply];ring
            have h2' : γ s - f v=r₀ • dV φ:=by simp [γ,φ]
            rw [← h2',← hEq,h1',hsub_vz,smul_smul]
          have hnorm_eq:r₀=τ*‖pC (f z) - pC (f v)‖:=by
            have:=congrArg norm hvec
            rw [norm_smul,norm_smul,n_dV,n_dV,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr₀,abs_of_nonneg (mul_nonneg hτ0 (norm_nonneg _))] at this
            exact this
          rw [← hnorm_eq] at hvec
          have hdir_eq:dV φ=dV (dA f v z) :=
            smul_right_injective P2 (ne_of_gt hr₀) hvec
          have hexp_eq:Complex.exp (φ*Complex.I)=Complex.exp (dA f v z*Complex.I):=by rw [← pC_dV,← pC_dV,hdir_eq]
          obtain ⟨k,hk⟩:=Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
          have hφ_eq : φ=dA f v z+(k:ℝ)*(2*Real.pi):=by
            have hI:(Complex.I:ℂ)≠0:=Complex.I_ne_zero
            have:=congrArg (fun z:ℂ=>z / Complex.I) hk
            have hc_eq:(φ : ℂ)=(dA f v z:ℂ)+(k:ℂ)*(2*(Real.pi:ℂ)):=by
              field_simp [hI] at this;linear_combination this
            exact_mod_cast hc_eq
          have hsp:=cycSucc_spec (G.neighborFinset v) (dA f v)
            ((SmN G v u).mpr huv.symm)
          have hz_mem:z∈G.neighborFinset v:=(SmN G v z).mpr hvz;have hz_lo : -Real.pi < dA f v z:=Complex.neg_pi_lt_arg (pC (f z) - pC (f v));have hz_hi:dA f v z≤ Real.pi:=Complex.arg_le_pi (pC (f z) - pC (f v));have h1_lo : -Real.pi < θ₁:=Complex.neg_pi_lt_arg (pC (f u) - pC (f v))
          have h1_hi : θ₁≤ Real.pi:=Complex.arg_le_pi (pC (f u) - pC (f v));have h2_lo : -Real.pi < θ₂:=Complex.neg_pi_lt_arg (pC (f w) - pC (f v));have h2_hi : θ₂≤ Real.pi:=Complex.arg_le_pi (pC (f w) - pC (f v));have hpi:0 < Real.pi:=Real.pi_pos;rcases hsp.2 with ⟨hlt,hno⟩|⟨hmax,hmin⟩
          . have hθ2' : θ₂'=θ₂:=if_pos hlt
            rw [hθ2'] at hφ_hi
            have hk0:k=0:=by
              have hkl:(k:ℝ) < 1:=by nlinarith
              have hkg:(-1:ℝ) < (k:ℝ):=by nlinarith
              have:k < 1:=by exact_mod_cast hkl
              have : -1 < k:=by exact_mod_cast hkg
              omega
            rw [hk0] at hφ_eq;simp at hφ_eq;exact hno z hz_mem ⟨by linarith,by linarith⟩
          . have hle : θ₂≤ θ₁:=hmax w hsp.1
            have hθ2' : θ₂'=θ₂+2*Real.pi:=if_neg (not_lt.mpr hle);rw [hθ2'] at hφ_hi
            have hk01:k=0∨k=1:=by
              have hkl:(k:ℝ) < 2:=by nlinarith
              have hkg:(-1:ℝ) < (k:ℝ):=by nlinarith
              have:k < 2:=by exact_mod_cast hkl
              have : -1 < k:=by exact_mod_cast hkg
              omega
            rcases hk01 with rfl|rfl
            . simp at hφ_eq;linarith [hmax z hz_mem]
            . simp at hφ_eq;linarith [hmin z hz_mem]
        rcases hshare with rfl|rfl
        . exact hinc b hab hmem
        . rw [segment_symm] at hmem;exact hinc a hab.symm hmem
      . push Not at hshare
        have hgt:=hr_vtx v a b hab hshare.1 hshare.2 (γ s) hmem
        have hdist:dist (f v) (γ s)=r₀:=by rw [dist_eq_norm];simp only [γ,sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hr₀,n_dV,mul_one]
        linarith
    rw [hp1,hp2,hfn_eq]
  have hjump:rP (fun i=>f (c i)) m (sPt f u₀ v₀ r₀ α) ≠
      rP (fun i=>f (c i)) m (sPt f v₀ u₀ r₀ α):=by
    have huv_ne:f u₀≠f v₀:=fun h=>G.ne_of_adj huv₀ (hf.1 h)
    set L₀:=‖pC (f v₀) - pC (f u₀)‖;have hL₀_pos:0 < L₀:=norm_pos_iff.mpr (pC_snz huv_ne.symm);have hL₀_gt:r₀ < L₀ / 4:=hr_len u₀ v₀ huv₀
    have hrc_lt:r₀*Real.cos α / L₀ < 1 / 4:=by rw [div_lt_iff₀ hL₀_pos];nlinarith [Real.cos_le_one α]
    have h2div:2*(r₀*Real.cos α) / L₀=2*(r₀*Real.cos α / L₀):=by ring
    set den:=1 - 2*(r₀*Real.cos α) / L₀
    have hden_pos:0 < den:=by dsimp [den];linarith [h2div,hrc_lt]
    set s₀:=(t₀ - r₀*Real.cos α / L₀) / den
    have hs₀_mem:s₀∈Set.Icc (0:ℝ) 1:=by
      constructor
      . exact div_nonneg (by linarith [ht₀_mem.1]) hden_pos.le
      . rw [div_le_one hden_pos];dsimp [den];linarith [ht₀_mem.2,h2div]
    have ht_eq:r₀*Real.cos α / L₀+s₀*den=t₀:=by dsimp [s₀];rw [div_mul_cancel₀ _ (ne_of_gt hden_pos)];ring
    let qR:=(1 - s₀) • sPt f u₀ v₀ r₀ α+s₀ • ePt f u₀ v₀ r₀ α
    have hqR_eq:qR=p₀+(r₀*Real.sin α) • rV (dA f u₀ v₀):=by
      have:=s_se_eq huv_ne r₀ α s₀
      simpa [qR,p₀,L₀,den,ht_eq] using this
    let qL:=s₀ • sPt f v₀ u₀ r₀ α+(1 - s₀) • ePt f v₀ u₀ r₀ α
    have hqL_eq:qL=p₀ - (r₀*Real.sin α) • rV (dA f u₀ v₀):=by
      have h1:=s_se_eq huv_ne.symm r₀ α (1 - s₀)
      have hL_sym : ‖pC (f u₀) - pC (f v₀)‖=L₀:=by
        show ‖pC (f u₀) - pC (f v₀)‖=‖pC (f v₀) - pC (f u₀)‖
        rw [← norm_neg,neg_sub]
      have ht_sym:r₀*Real.cos α / L₀+(1 - s₀)*(1 - 2*(r₀*Real.cos α) / L₀)=1 - t₀:=by
        have:r₀*Real.cos α / L₀+s₀*(1 - 2*(r₀*Real.cos α) / L₀)=t₀:=ht_eq
        linarith [h2div]
      have hright_sym:rV (dA f v₀ u₀)=-rV (dA f u₀ v₀):=by
        have hsym:=dV_dAs huv_ne
        have hcos:Real.cos (dA f v₀ u₀)=-Real.cos (dA f u₀ v₀):=by
          have:=congrArg (fun p:P2=>p 0) hsym;simpa [dV,mkPt2_0] using this
        have hsin:Real.sin (dA f v₀ u₀)=-Real.sin (dA f u₀ v₀):=by
          have:=congrArg (fun p:P2=>p 1) hsym;simpa [dV,mkPt2_1] using this
        ext k;fin_cases k
        . change Real.sin (dA f v₀ u₀)=-Real.sin (dA f u₀ v₀);exact hsin
        . change -Real.cos (dA f v₀ u₀)=-(-Real.cos (dA f u₀ v₀));linarith
      have h1':(1 - (1 - s₀)) • sPt f v₀ u₀ r₀ α+(1 - s₀) • ePt f v₀ u₀ r₀ α =
          ((1 - (1 - t₀)) • f v₀+(1 - t₀) • f u₀)+(r₀*Real.sin α) • rV (dA f v₀ u₀):=by
        simpa [hL_sym,ht_sym] using h1
      rw [show (1 - (1 - s₀):ℝ)=s₀ by ring,show (1 - (1 - t₀):ℝ)=t₀ by ring,hright_sym,smul_neg] at h1'
      rw [show qL=s₀ • sPt f v₀ u₀ r₀ α+(1 - s₀) • ePt f v₀ u₀ r₀ α from rfl,h1'];ext k;simp [p₀,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply];ring
    have hR_conn:rP (fun i=>f (c i)) m (sPt f u₀ v₀ r₀ α) =
        rP (fun i=>f (c i)) m qR:=by
      let γ : ℝ→ P2:=fun τ=>(1 - τ*s₀) • sPt f u₀ v₀ r₀ α+(τ*s₀) • ePt f u₀ v₀ r₀ α
      have hcont:ContinuousOn γ (Set.Icc 0 1) :=
        (((continuous_const.sub (continuous_id.mul continuous_const)).smul continuous_const).add
          ((continuous_id.mul continuous_const).smul continuous_const)).continuousOn
      have h0 : γ 0=sPt f u₀ v₀ r₀ α:=by simp [γ]
      have h1 : γ 1=qR:=by simp [γ,qR]
      rw [← h0,← h1]
      exact rP_cp hL (fun i=>f (c i)) m hinjY γ hcont fun τ hτ i =>
        hseg_avoids u₀ v₀ huv₀ (τ*s₀) ⟨mul_nonneg hτ.1 hs₀_mem.1,by nlinarith [hτ.1,hτ.2,hs₀_mem.1,hs₀_mem.2]⟩
          (c i) (c (i+1)) (hc_adj i)
    have hL_conn:rP (fun i=>f (c i)) m (sPt f v₀ u₀ r₀ α) =
        rP (fun i=>f (c i)) m qL:=by
      let γ : ℝ→ P2:=fun τ =>
        (1 - τ*(1 - s₀)) • sPt f v₀ u₀ r₀ α+(τ*(1 - s₀)) • ePt f v₀ u₀ r₀ α
      have hcont:ContinuousOn γ (Set.Icc 0 1) :=
        (((continuous_const.sub (continuous_id.mul continuous_const)).smul continuous_const).add
          ((continuous_id.mul continuous_const).smul continuous_const)).continuousOn
      have h0 : γ 0=sPt f v₀ u₀ r₀ α:=by simp [γ]
      have h1 : γ 1=qL:=by simp only [γ,one_mul,sub_sub_cancel];rfl
      rw [← h0,← h1]
      exact rP_cp hL (fun i=>f (c i)) m hinjY γ hcont fun τ hτ i =>
        hseg_avoids v₀ u₀ huv₀.symm (τ*(1 - s₀))
          ⟨mul_nonneg hτ.1 (by linarith [hs₀_mem.2]),by nlinarith [hτ.1,hτ.2,hs₀_mem.1,hs₀_mem.2]⟩
          (c i) (c (i+1)) (hc_adj i)
    rw [hR_conn,hL_conn]
    have hqR_ball:qR∈Metric.ball p₀ r_p0:=by
      rw [Metric.mem_ball,dist_eq_norm,hqR_eq,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos hr₀ hsin_pos),n_rV,mul_one]
      nlinarith [Real.sin_le_one α]
    have hqL_ball:qL∈Metric.ball p₀ r_p0:=by
      rw [Metric.mem_ball,dist_eq_norm,hqL_eq,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos hr₀ hsin_pos),n_rV,mul_one]
      nlinarith [Real.sin_le_one α]
    have hR_pr:=hp₀_props qR hqR_ball;have hL_pr:=hp₀_props qL hqL_ball;unfold rP
    rw [← Finset.add_sum_erase _ _ (FmU (0:Fin L)),← Finset.add_sum_erase _ _ (FmU (0:Fin L))]
    have hrest_eq : ∑ i∈Finset.univ.erase (0:Fin L),sC m (f (c i)) (f (c (i+1))) qR =
        ∑ i∈Finset.univ.erase (0:Fin L),sC m (f (c i)) (f (c (i+1))) qL :=
      Finset.sum_congr rfl fun i hi =>
        (hR_pr.2 i (FmE.mp hi).1).trans (hL_pr.2 i (FmE.mp hi).1).symm
    rw [hrest_eq];intro hEq
    have h0_eq:sC m (f (c 0)) (f (c (0+1))) qR=sC m (f (c 0)) (f (c (0+1))) qL :=
      add_right_cancel hEq
    have hc0':c (0:Fin L)=u₀:=hc0
    have hc1':c ((0:Fin L)+1)=v₀:=by
      have:((0:Fin L)+1)=⟨1,by omega⟩:=by
        ext;change (0+1 % L) % L=1
        rw [NmL (by omega:1 < L),zero_add,NmL (by omega:1 < L)]
      rw [this];exact hc1
    rw [hc0',hc1'] at h0_eq
    have horR:o2d qR (f u₀) (f v₀) < 0:=by rw [hqR_eq,o2d_par];nlinarith [mul_pos hL₀_pos (mul_pos hr₀ hsin_pos)]
    have horL:0 < o2d qL (f u₀) (f v₀):=by
      rw [hqL_eq,show p₀ - (r₀*Real.sin α) • rV (dA f u₀ v₀) =
        p₀+(-(r₀*Real.sin α)) • rV (dA f u₀ v₀) by rw [sub_eq_add_neg,← neg_smul],o2d_par]
      nlinarith [mul_pos hL₀_pos (mul_pos hr₀ hsin_pos)]
    have hne_uv:shY m (f u₀)≠shY m (f v₀):=hm_inj u₀ v₀ (G.ne_of_adj huv₀);rcases lt_or_gt_of_ne hne_uv with hlt|hgt
    . have hR1:=hR_pr.1;have hL1:=hL_pr.1
      rw [min_eq_left hlt.le,max_eq_right hlt.le] at hR1 hL1
      have hR0:sC m (f u₀) (f v₀) qR=0:=by simp [sC,hlt,not_lt.mpr horR.le]
      have hL0:sC m (f u₀) (f v₀) qL=1:=by simp [sC,hlt,hL1.1.le,hL1.2,horL]
      rw [hR0,hL0] at h0_eq;exact absurd h0_eq (by decide)
    . have hR1:=hR_pr.1;have hL1:=hL_pr.1
      rw [min_eq_right hgt.le,max_eq_left hgt.le] at hR1 hL1
      have hR0:sC m (f u₀) (f v₀) qR=1:=by simp [sC,hgt,not_lt.mpr hgt.le,hR1.1.le,hR1.2,horR]
      have hL0:sC m (f u₀) (f v₀) qL=0:=by simp [sC,hgt,not_lt.mpr hgt.le,not_lt.mpr horL.le]
      rw [hR0,hL0] at h0_eq;exact absurd h0_eq (by decide)
  intro hsame;obtain ⟨k,hk⟩:=(pSn M.fN ⟨(u₀,v₀),huv₀⟩ (M.rev ⟨(u₀,v₀),huv₀⟩)).mp hsame
  have hconst:∀ m_step:ℕ,∀ d:M.D,rP (fun i=>f (c i)) m (sPt f d.1.1 d.1.2 r₀ α) =
      rP (fun i=>f (c i)) m (sPt f ((M.fN ^ m_step) d).1.1 ((M.fN ^ m_step) d).1.2 r₀ α):=by
    intro m_step
    induction m_step with
    | zero=>intro d;simp
    | succ m_step ih =>
      intro d;rw [pow_succ',Pma];exact (ih d).trans (hface_inv _)
  have hEq:=hconst k ⟨(u₀,v₀),huv₀⟩;rw [hk] at hEq;exact hjump hEq
lemma dM_dsph {n:ℕ} (G:SimpleGraph (Fin n))
    (f:Fin n→ P2) (hf:vD G f) (d₀:(dM G f hf).D) :
    let G':=G.deleteEdges {s(d₀.1.1,d₀.1.2)};let hf':vD G' f:=vD_m (SimpleGraph.deleteEdges_le {s(d₀.1.1,d₀.1.2)}) hf
    ((dM G f hf).delE d₀).iSph↔ (dM G' f hf').iSph:=by
  intro G' hf';let M1:=(dM G f hf).delE d₀;let M2:=dM G' f hf'
  let e:M1.D≃M2.D:={
    toFun:=fun d=>⟨d.1.1,SimpleGraph.deleteEdges_adj.mpr ⟨d.1.2,by
      rw [Set.mem_singleton_iff,Sym2.eq_iff];rintro (⟨h1,h2⟩|⟨h1,h2⟩)
      . exact d.2.1 (Subtype.ext (Prod.ext h1 h2))
      . exact d.2.2 (Subtype.ext (Prod.ext h1 h2))⟩⟩
    invFun:=fun d=>⟨⟨d.1,(SimpleGraph.deleteEdges_adj.mp d.2).1⟩,fun h=>(SimpleGraph.deleteEdges_adj.mp d.2).2 (Set.mem_singleton_iff.mpr (by
        have h1:d.1.1=d₀.1.1:=congrArg (fun x:(dM G f hf).D=>x.1.1) h
        have h2:d.1.2=d₀.1.2:=congrArg (fun x:(dM G f hf).D=>x.1.2) h
        rw [h1,h2])),fun h=>(SimpleGraph.deleteEdges_adj.mp d.2).2 (Set.mem_singleton_iff.mpr (by
        have h1:d.1.1=d₀.1.2:=congrArg (fun x:(dM G f hf).D=>x.1.1) h
        have h2:d.1.2=d₀.1.1:=congrArg (fun x:(dM G f hf).D=>x.1.2) h
        rw [h1,h2,Sym2.eq_swap]))⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
  have hrev:∀ d:M1.D,e (M1.rev d)=M2.rev (e d):=fun _=>rfl
  have hrot:∀ d:M1.D,e (M1.rot d)=M2.rot (e d):=by
    intro d;rcases d with ⟨⟨⟨u,v⟩,huv⟩,hne0,hne1⟩;apply Subtype.ext;apply Prod.ext
    . have h1:=M1.sR ⟨⟨(u,v),huv⟩,hne0,hne1⟩
      have h2:=M2.sR (e ⟨⟨(u,v),huv⟩,hne0,hne1⟩);exact h1.trans h2.symm
    have hlhs:(e (M1.rot ⟨⟨(u,v),huv⟩,hne0,hne1⟩)).1.2 =
        ((dM G f hf).dRF d₀ ⟨(u,v),huv⟩).1.2:=rfl
    have hrhs:(M2.rot (e ⟨⟨(u,v),huv⟩,hne0,hne1⟩)).1.2 =
        cS (G'.neighborFinset u) (dA f u) v:=by
      let x2:{p:Fin n×Fin n // G'.Adj p.1 p.2}:=e ⟨⟨(u,v),huv⟩,hne0,hne1⟩;change (dRot G' f hf' x2).1.2=cS (G'.neighborFinset u) (dA f u) v;unfold dRot;rw [Equiv.ofBijective_apply]
      convert rfl<;>rfl
    rw [hlhs,hrhs]
    by_cases hu0:u=d₀.1.1
    . have hnbr:G'.neighborFinset u=(G.neighborFinset u).erase d₀.1.2:=by
        ext w
        simp only [SmN,FmE,G',SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff,hu0]
        constructor
        . rintro ⟨h1,h2⟩
          refine ⟨fun h=>h2 (Or.inl ⟨trivial,h⟩),h1⟩
        . rintro ⟨hw,h1⟩
          refine ⟨h1,?_⟩
          rintro (⟨_,h⟩|⟨h,_⟩)
          . exact hw h
          . exact G.ne_of_adj d₀.2 h
      rw [hnbr,cycSucc_erase _ _ (dA_inj hf u)
        ((SmN G u d₀.1.2).mpr (hu0▸d₀.2))
        (FmE.mpr ⟨fun h=>hne0 (Subtype.ext (Prod.ext hu0 h)),(SmN G u v).mpr huv⟩)]
      unfold CM.dRF
      have hnot_rev:(dM G f hf).rot ⟨(u,v),huv⟩≠(dM G f hf).rev d₀:=by
        intro hEq
        have:=congrArg (fun x=>x.1.1) hEq
        dsimp [dM,dRot] at this;exact G.ne_of_adj d₀.2 (hu0.symm.trans this)
      by_cases hhit:cS (G.neighborFinset u) (dA f u) v=d₀.1.2
      . have hrot_eq:(dM G f hf).rot ⟨(u,v),huv⟩=d₀ :=
          Subtype.ext (Prod.ext hu0 hhit)
        rw [if_pos hrot_eq,if_pos hhit];subst hu0;rfl
      . have hrot_ne:(dM G f hf).rot ⟨(u,v),huv⟩≠d₀:=fun h =>
          hhit (congrArg (fun x=>x.1.2) h)
        rw [if_neg hrot_ne,if_neg hnot_rev,if_neg hhit];rfl
    . by_cases hu1:u=d₀.1.2
      . have hnbr:G'.neighborFinset u=(G.neighborFinset u).erase d₀.1.1:=by
          ext w
          simp only [SmN,FmE,G',SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff,hu1]
          constructor
          . rintro ⟨h1,h2⟩
            refine ⟨fun h=>h2 (Or.inr ⟨trivial,h⟩),h1⟩
          . rintro ⟨hw,h1⟩
            refine ⟨h1,?_⟩
            rintro (⟨h,_⟩|⟨_,h⟩)
            . exact G.ne_of_adj d₀.2 h.symm
            . exact hw h
        rw [hnbr,cycSucc_erase _ _ (dA_inj hf u)
          ((SmN G u d₀.1.1).mpr (hu1▸d₀.2.symm))
          (FmE.mpr ⟨fun h=>hne1 (Subtype.ext (Prod.ext hu1 h)),(SmN G u v).mpr huv⟩)]
        unfold CM.dRF
        have hnot0:(dM G f hf).rot ⟨(u,v),huv⟩≠d₀:=by
          intro hEq
          have:=congrArg (fun x=>x.1.1) hEq
          dsimp [dM,dRot] at this;exact hu0 this
        by_cases hhit:cS (G.neighborFinset u) (dA f u) v=d₀.1.1
        . have hrot_eq:(dM G f hf).rot ⟨(u,v),huv⟩=(dM G f hf).rev d₀ :=
            Subtype.ext (Prod.ext hu1 hhit)
          rw [if_neg hnot0,if_pos hrot_eq,if_pos hhit];subst hu1;rfl
        . have hrot_ne:(dM G f hf).rot ⟨(u,v),huv⟩≠(dM G f hf).rev d₀:=fun h =>
            hhit (congrArg (fun x=>x.1.2) h)
          rw [if_neg hnot0,if_neg hrot_ne,if_neg hhit];rfl
      . have hnbr:G'.neighborFinset u=G.neighborFinset u:=by
          ext w
          simp only [SmN,G',SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff]
          constructor
          . exact fun h=>h.1
          . intro h1;refine ⟨h1,?_⟩
            rintro (⟨h,_⟩|⟨h,_⟩)
            . exact hu0 h
            . exact hu1 h
        rw [hnbr];unfold CM.dRF
        have hnot0:(dM G f hf).rot ⟨(u,v),huv⟩≠d₀ :=
          fun h=>hu0 (congrArg (fun x=>x.1.1) h)
        have hnot1:(dM G f hf).rot ⟨(u,v),huv⟩≠(dM G f hf).rev d₀ :=
          fun h=>hu1 (congrArg (fun x=>x.1.1) h)
        rw [if_neg hnot0,if_neg hnot1];rfl
  have hfn:∀ d:M1.D,e (M1.fN d)=M2.fN (e d):=fun d=>by
    simp only [CM.fN,Pma,hrot,hrev]
  have hfn_pow:∀ (k:ℤ) (d:M1.D),e ((M1.fN ^ k) d)=(M2.fN ^ k) (e d):=by
    intro k d
    induction k using Int.induction_on with
    | zero=>simp
    | succ k ih =>
      rw [add_comm (k:ℤ) 1,zpow_add,zpow_one,Pma,hfn,ih,zpow_add,zpow_one,Pma]
    | pred k ih =>
      rw [show (-(k:ℤ)) - 1=(-1:ℤ)+(-(k:ℤ)) by ring,zpow_add,zpow_neg_one,Pma,zpow_add,zpow_neg_one,Pma]
      apply M2.fN.injective
      have h1:M2.fN (M2.fN⁻¹ ((M2.fN ^ (-(k:ℤ))) (e d)))=(M2.fN ^ (-(k:ℤ))) (e d):=by rw [← Pma,mul_inv_cancel];rfl
      have h2:M1.fN (M1.fN⁻¹ ((M1.fN ^ (-(k:ℤ))) d))=(M1.fN ^ (-(k:ℤ))) d:=by rw [← Pma,mul_inv_cancel];rfl
      rw [← hfn,h2,h1,ih]
  have horb:nO M1.fN=nO M2.fN:=by
    unfold nO
    refine Fintype.card_congr {
      toFun:=Quotient.lift (fun d=>Quotient.mk (pS M2.fN) (e d)) (by
        rintro a b ⟨k,rfl⟩;exact Quotient.sound ⟨k,(hfn_pow k a).symm⟩)
      invFun:=Quotient.lift (fun y=>Quotient.mk (pS M1.fN) (e.symm y)) (by
        rintro a b ⟨k,rfl⟩
        refine Quotient.sound ⟨k,e.injective ?_⟩
        rw [hfn_pow,Equiv.apply_symm_apply,Equiv.apply_symm_apply])
      left_inv:=fun q=>by induction q using Quotient.ind with|_ d=>simp
      right_inv:=fun q=>by induction q using Quotient.ind with|_ y=>simp }
  have hE:M1.nE=M2.nE:=by unfold CM.nE;rw [Fintype.card_congr e]
  have hIso:M1.nI=M2.nI:=by
    unfold CM.nI
    refine Fintype.card_congr {
      toFun:=fun ⟨v,hv⟩=>⟨v,fun d hd=>hv (e.symm d) hd⟩
      invFun:=fun ⟨v,hv⟩=>⟨v,fun d hd=>hv (e d) hd⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
  have hG_eq:M1.tG=M2.tG:=by
    ext u v;constructor
    . rintro ⟨d,h1,h2⟩;exact ⟨e d,h1,h2⟩
    . rintro ⟨d,h1,h2⟩;exact ⟨e.symm d,h1,h2⟩
  have hC:M1.nC=M2.nC:=by unfold CM.nC;exact Fintype.card_congr (Equiv.cast (congrArg SimpleGraph.ConnectedComponent hG_eq))
  change M1.iSph↔ M2.iSph;unfold CM.iSph CM.nF;rw [horb,hE,hIso,hC];rfl
theorem dM_sph {n:ℕ} (G:SimpleGraph (Fin n))
    (f:Fin n→ P2) (hf:vD G f) :
    (dM G f hf).iSph:=by
  suffices ∀ k:ℕ,∀ (G:SimpleGraph (Fin n)) (hf:vD G f),(dM G f hf).nE=k→ (dM G f hf).iSph
    from this (dM G f hf).nE G hf rfl
  intro k
  induction k with
  | zero =>
    intro G hf hE;exact (dM G f hf).eB hE
  | succ k ih =>
    intro G hf hE
    have hDpos:0 < Fintype.card (dM G f hf).D:=by
      have:=(dM G f hf).e2;omega
    obtain ⟨d₀⟩:=Fintype.card_pos_iff.mp hDpos;let G':=G.deleteEdges {s(d₀.1.1,d₀.1.2)};have hf':vD G' f:=vD_m (SimpleGraph.deleteEdges_le {s(d₀.1.1,d₀.1.2)}) hf
    have hE_del:((dM G f hf).delE d₀).nE=k:=by
      have:=(dM G f hf).nEdE d₀;omega
    have hE':(dM G' f hf').nE=k:=by
      have hcard:Fintype.card ((dM G f hf).delE d₀).D =
          Fintype.card (dM G' f hf').D:=by
        refine Fintype.card_congr {
          toFun:=fun d=>⟨d.1.1,SimpleGraph.deleteEdges_adj.mpr ⟨d.1.2,by
            rw [Set.mem_singleton_iff,Sym2.eq_iff];rintro (⟨h1,h2⟩|⟨h1,h2⟩)
            . exact d.2.1 (Subtype.ext (Prod.ext h1 h2))
            . exact d.2.2 (Subtype.ext (Prod.ext h1 h2))⟩⟩
          invFun:=fun d=>⟨⟨d.1,(SimpleGraph.deleteEdges_adj.mp d.2).1⟩,fun h=>(SimpleGraph.deleteEdges_adj.mp d.2).2 (Set.mem_singleton_iff.mpr (by
              have h1:d.1.1=d₀.1.1:=congrArg (fun x:(dM G f hf).D=>x.1.1) h
              have h2:d.1.2=d₀.1.2:=congrArg (fun x:(dM G f hf).D=>x.1.2) h
              rw [h1,h2])),fun h=>(SimpleGraph.deleteEdges_adj.mp d.2).2 (Set.mem_singleton_iff.mpr (by
              have h1:d.1.1=d₀.1.2:=congrArg (fun x:(dM G f hf).D=>x.1.1) h
              have h2:d.1.2=d₀.1.1:=congrArg (fun x:(dM G f hf).D=>x.1.2) h
              rw [h1,h2,Sym2.eq_swap]))⟩
          left_inv:=fun _=>rfl
          right_inv:=fun _=>rfl }
      unfold CM.nE at hE_del ⊢;rw [← hcard];exact hE_del
    have hsph':(dM G' f hf').iSph:=ih G' hf' hE'
    have hsph_del:((dM G f hf).delE d₀).iSph :=
      (dM_dsph G f hf d₀).mpr hsph'
    have hcond:(dM G f hf).iBr d₀ ∨¬ (pS (dM G f hf).fN).r d₀ ((dM G f hf).rev d₀):=by
      by_cases hbr:(dM G f hf).iBr d₀
      . exact Or.inl hbr
      . exact Or.inr (dM_nbdf G f hf d₀ hbr)
    have hst:=((dM G f hf).eS d₀).1 hcond;unfold CM.iSph at hsph_del ⊢;omega
end M85
namespace M85
open Classical
open OMA.S_mo_85105
lemma ncE_cE {n:ℕ} (G:SimpleGraph (Fin n)) :
    Nat.card G.edgeSet=G.edgeFinset.card:=by
  rw [Nat.card_eq_fintype_card,SimpleGraph.edgeFinset,Set.toFinset_card]
noncomputable def mP (x y:ℝ):Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x,y]
lemma mP0 (x y:ℝ):mP x y 0=x:=by simp [mP]
lemma mP1 (x y:ℝ):mP x y 1=y:=by simp [mP]
lemma mkPt_inj {x₁ y₁ x₂ y₂:ℝ} (h:mP x₁ y₁=mP x₂ y₂):x₁=x₂∧y₁=y₂:=by
  constructor
  . have:=congrArg (fun p:Plane=>p 0) h;simpa [mP0] using this
  . have:=congrArg (fun p:Plane=>p 1) h;simpa [mP1] using this
lemma mSc {p a b:Plane} (h:p∈segment ℝ a b) :
    ∃ t:ℝ,0≤ t∧t≤ 1 ∧p 0=(1 - t)*a 0+t*b 0∧p 1=(1 - t)*a 1+t*b 1:=by
  rcases h with ⟨s,t,hs,ht,hst,hEq⟩
  refine ⟨t,ht,by linarith,?_,?_⟩
  . have h0:=congrArg (fun q:Plane=>q 0) hEq
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at h0
    have hs':s=1 - t:=by linarith
    rw [← h0,hs']
  . have h1:=congrArg (fun q:Plane=>q 1) hEq
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at h1
    have hs':s=1 - t:=by linarith
    rw [← h1,hs']
lemma counts_lt_three {n:ℕ} (hn:n < 3):counts n=∅:=by ext a;simp only [counts,Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false,not_exists,not_and];intro G hG _;exact absurd hG.1 (by omega)
lemma card_edgeSet_top (n:ℕ):Nat.card (⊤ : SimpleGraph (Fin n)).edgeSet=n*(n - 1) / 2:=by
  rw [ncE_cE];have h:=SimpleGraph.sum_degrees_eq_twice_card_edges (⊤ : SimpleGraph (Fin n))
  have hdeg:∀ v:Fin n,(⊤ : SimpleGraph (Fin n)).degree v=n - 1:=by
    intro v;rw [SimpleGraph.degree,SimpleGraph.neighborFinset_def]
    have heq:((⊤ : SimpleGraph (Fin n)).neighborSet v).toFinset=Finset.univ.erase v:=by ext w;simp [SimpleGraph.top_adj,ne_comm]
    rw [heq,FcE (FmU v),FcU,Fintype.card_fin]
  simp only [hdeg,Finset.sum_const,FcU,Fintype.card_fin,smul_eq_mul] at h;rw [h,Nat.mul_div_cancel_left _ (by omega)];congr 1;ext e;simp [SimpleGraph.mem_edgeFinset]
lemma eq_top_of_card_edges {n:ℕ} (G:SimpleGraph (Fin n))
    (h:Nat.card G.edgeSet=n*(n - 1) / 2):G=⊤:=by
  have hsub:G.edgeFinset⊆(⊤ : SimpleGraph (Fin n)).edgeFinset:=by
    intro e he;rw [SimpleGraph.mem_edgeFinset] at he ⊢
    cases e using Sym2.ind with|_ u v =>
    exact G.ne_of_adj he
  have hcard:G.edgeFinset.card=(⊤ : SimpleGraph (Fin n)).edgeFinset.card:=by have h1:=ncE_cE G;have h2:=ncE_cE (⊤ : SimpleGraph (Fin n));rw [card_edgeSet_top] at h2;rw [← h1,h,h2];congr 1;ext e;simp [SimpleGraph.mem_edgeFinset]
  have heq:G.edgeFinset=(⊤ : SimpleGraph (Fin n)).edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  ext u v;constructor
  . intro huv;exact G.ne_of_adj huv
  . intro huv
    have hmem:s(u,v)∈(⊤ : SimpleGraph (Fin n)).edgeFinset:=by rw [SimpleGraph.mem_edgeFinset];exact huv
    rw [← heq,SimpleGraph.mem_edgeFinset] at hmem;exact hmem
lemma counts_five_empty:counts 5=∅:=by
  ext a;simp only [counts,Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false,not_exists,not_and];intro G hG _;rcases hG with ⟨_,_,_,hcard,h4conn⟩
  have hne_top:G≠⊤:=by intro htop;rw [htop,card_edgeSet_top] at hcard;norm_num at hcard
  have hex:∃ u v:Fin 5,u≠v∧¬ G.Adj u v:=by
    by_contra hall
    push Not at hall;apply hne_top;ext u v;exact ⟨G.ne_of_adj,hall u v⟩
  rcases hex with ⟨u,v,huv,hnadj⟩;let S:Finset (Fin 5):=(Finset.univ.erase u).erase v
  have hScard:S.card≤ 3:=by have hv_mem:v∈Finset.univ.erase u:=FmE.mpr ⟨huv.symm,FmU v⟩;rw [FcE hv_mem,FcE (FmU u)];simp
  have hconn:=h4conn S hScard
  have huS:u∉S:=by simp [S]
  have hvS:v∉S:=by simp [S]
  rcases hconn ⟨u,huS⟩ ⟨v,hvS⟩ with ⟨p⟩
  cases p with
  | nil=>exact huv rfl
  | @cons x y z hxy _ =>
    have hy_eq:y.1=u∨y.1=v:=by
      by_contra h
      push Not at h;exact y.2 (by simp [S,h.1,h.2])
    have hxy':G.Adj u y.1:=hxy;rcases hy_eq with hyu|hyv
    . rw [hyu] at hxy';exact G.loopless.irrefl u hxy'
    . rw [hyv] at hxy';exact hnadj hxy'
noncomputable def permOf3 {a b c:Fin 3} (hab:a≠b) (hbc:b≠c) (hca:c≠a):Equiv.Perm (Fin 3) :=
  let f:Fin 3→ Fin 3:=fun i=>match i with|0=>a|1=>b|2=>c
  have hinj:Function.Injective f:=by
    intro i j hij
    match i,j with
    | 0,0=>rfl|1,1=>rfl|2,2=>rfl
    | 0,1=>exact absurd hij hab
    | 1,0=>exact absurd hij.symm hab
    | 1,2=>exact absurd hij hbc
    | 2,1=>exact absurd hij.symm hbc
    | 2,0=>exact absurd hij hca
    | 0,2=>exact absurd hij.symm hca
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
lemma isGreatest_counts_three:IsGreatest (counts 3) 1:=by
  have htop_card:Nat.card (Quotient (colorRel (⊤ : SimpleGraph (Fin 3))))=1:=by
    let c0:(⊤ : SimpleGraph (Fin 3)).edgeSet→ Fin 3:=fun e =>
      if e.1=s((0:Fin 3),1) then 0 else if e.1=s((1:Fin 3),2) then 1 else 2
    have hc0:rainbow (⊤ : SimpleGraph (Fin 3)) c0:=by
      intro u v w huv hvw hwu;have h1:u≠v:=huv;have h2:v≠w:=hvw;have h3:w≠u:=hwu
      fin_cases u<;>fin_cases v<;>fin_cases w <;>
        first|exact absurd rfl h1|exact absurd rfl h2|exact absurd rfl h3
              | (simp [c0,Sym2.eq_iff])
    have hsub:Subsingleton (Quotient (colorRel (⊤ : SimpleGraph (Fin 3)))):=by
      constructor;intro q1 q2
      induction q1 using Quotient.ind with|_ c1 =>
      induction q2 using Quotient.ind with|_ c2 =>
      apply Quotient.sound;let e01:(⊤ : SimpleGraph (Fin 3)).edgeSet:=⟨s(0,1),by decide⟩;let e12:(⊤ : SimpleGraph (Fin 3)).edgeSet:=⟨s(1,2),by decide⟩;let e20:(⊤ : SimpleGraph (Fin 3)).edgeSet:=⟨s(2,0),by decide⟩;have h1:=c1.2 0 1 2 (by decide) (by decide) (by decide);have h2:=c2.2 0 1 2 (by decide) (by decide) (by decide);let f1:=permOf3 (a:=c1.1 e01) (b:=c1.1 e12) (c:=c1.1 e20) h1.1 h1.2.1 h1.2.2
      let f2:=permOf3 (a:=c2.1 e01) (b:=c2.1 e12) (c:=c2.1 e20) h2.1 h2.2.1 h2.2.2
      refine ⟨f1.symm.trans f2,?_⟩
      intro e;rcases e with ⟨e,he⟩
      cases e using Sym2.ind with|_ u v =>
      have hne:u≠v:=he
      have h0:(f1.symm.trans f2) (c1.1 e01)=c2.1 e01:=by
        show f2 (f1.symm (f1 0))=f2 0;simp
      have h1':(f1.symm.trans f2) (c1.1 e12)=c2.1 e12:=by
        show f2 (f1.symm (f1 1))=f2 1;simp
      have h2':(f1.symm.trans f2) (c1.1 e20)=c2.1 e20:=by
        show f2 (f1.symm (f1 2))=f2 2;simp
      fin_cases u<;>fin_cases v
      all_goals try exact absurd rfl hne
      . rw [show (⟨s(_,_),he⟩:(⊤ : SimpleGraph (Fin 3)).edgeSet)=e01 from Subtype.ext (by simp [e01,Sym2.eq_iff])];exact h0
      . rw [show (⟨s(_,_),he⟩:(⊤ : SimpleGraph (Fin 3)).edgeSet)=e20 from Subtype.ext (by simp [e20,Sym2.eq_iff])];exact h2'
      . rw [show (⟨s(_,_),he⟩:(⊤ : SimpleGraph (Fin 3)).edgeSet)=e01 from Subtype.ext (by simp [e01,Sym2.eq_iff])];exact h0
      . rw [show (⟨s(_,_),he⟩:(⊤ : SimpleGraph (Fin 3)).edgeSet)=e12 from Subtype.ext (by simp [e12,Sym2.eq_iff])];exact h1'
      . rw [show (⟨s(_,_),he⟩:(⊤ : SimpleGraph (Fin 3)).edgeSet)=e20 from Subtype.ext (by simp [e20,Sym2.eq_iff])];exact h2'
      . rw [show (⟨s(_,_),he⟩:(⊤ : SimpleGraph (Fin 3)).edgeSet)=e12 from Subtype.ext (by simp [e12,Sym2.eq_iff])];exact h1'
    have hne:Nonempty (Quotient (colorRel (⊤ : SimpleGraph (Fin 3)))) :=
      ⟨Quotient.mk _ ⟨c0,hc0⟩⟩
    exact Nat.card_unique
  constructor
  . refine ⟨⊤,⟨le_rfl,?_,SimpleGraph.connected_top,by rw [card_edgeSet_top],?_⟩,htop_card⟩
    . let f:Fin 3→ Plane:=fun i=>match i with
        | 0=>mP 0 0|1=>mP 1 0|2=>mP 0 1
      refine ⟨f,?_,?_,?_⟩
      . intro i j hij
        fin_cases i<;>fin_cases j
        all_goals first|rfl|(exfalso;have:=mkPt_inj hij;linarith)
      . intro u v huv w hw
        by_cases hwu:w=u
        . exact Or.inl hwu
        . by_cases hwv:w=v
          . exact Or.inr hwv
          . exfalso
            obtain ⟨t,ht0,ht1,hx,hy⟩:=mSc hw;have hne:u≠v:=huv
            fin_cases u<;>fin_cases v<;>fin_cases w<;>first|exact absurd rfl hne|exact absurd rfl hwu|exact absurd rfl hwv|(simp only [f,mP0,mP1] at hx hy;linarith)
      . intro u v u' v' huv huv' h1 h2 h3 h4
        exfalso
        have:u.1 < 3∧v.1 < 3∧u'.1 < 3∧v'.1 < 3:=⟨u.2,v.2,u'.2,v'.2⟩
        have:u.1≠v.1:=Fin.val_ne_of_ne huv
        have:u'.1≠v'.1:=Fin.val_ne_of_ne huv'
        have:u.1≠u'.1:=Fin.val_ne_of_ne h1
        have:u.1≠v'.1:=Fin.val_ne_of_ne h2
        have:v.1≠u'.1:=Fin.val_ne_of_ne h3
        have:v.1≠v'.1:=Fin.val_ne_of_ne h4
        omega
    . intro S _ x y
      by_cases hxy:x=y
      . rw [hxy]
      . exact SimpleGraph.Adj.reachable (show ((⊤ : SimpleGraph (Fin 3)).induce _).Adj x y from
          fun h=>hxy (Subtype.ext h))
  . intro a ha
    rcases ha with ⟨G,hG,rfl⟩;have htop:G=⊤:=eq_top_of_card_edges G (by simpa using hG.2.2.2.1);subst htop;exact le_of_eq htop_card
lemma isGreatest_counts_four:IsGreatest (counts 4) 1:=by
  have htop_card:Nat.card (Quotient (colorRel (⊤ : SimpleGraph (Fin 4))))=1:=by
    let c0:(⊤ : SimpleGraph (Fin 4)).edgeSet→ Fin 3:=fun e =>
      if e.1=s((0:Fin 4),1)∨e.1=s((2:Fin 4),3) then 0
      else if e.1=s((0:Fin 4),2)∨e.1=s((1:Fin 4),3) then 1
      else 2
    have hc0:rainbow (⊤ : SimpleGraph (Fin 4)) c0:=by
      intro u v w huv hvw hwu;have h1:u≠v:=huv;have h2:v≠w:=hvw;have h3:w≠u:=hwu
      fin_cases u<;>fin_cases v<;>fin_cases w <;>
        first|exact absurd rfl h1|exact absurd rfl h2|exact absurd rfl h3
              | (simp [c0,Sym2.eq_iff])
    have hsub:Subsingleton (Quotient (colorRel (⊤ : SimpleGraph (Fin 4)))):=by
      constructor;intro q1 q2
      induction q1 using Quotient.ind with|_ c1 =>
      induction q2 using Quotient.ind with|_ c2 =>
      apply Quotient.sound;let e01:(⊤ : SimpleGraph (Fin 4)).edgeSet:=⟨s(0,1),by decide⟩;let e02:(⊤ : SimpleGraph (Fin 4)).edgeSet:=⟨s(0,2),by decide⟩;let e03:(⊤ : SimpleGraph (Fin 4)).edgeSet:=⟨s(0,3),by decide⟩;let e12:(⊤ : SimpleGraph (Fin 4)).edgeSet:=⟨s(1,2),by decide⟩;let e13:(⊤ : SimpleGraph (Fin 4)).edgeSet:=⟨s(1,3),by decide⟩;let e23:(⊤ : SimpleGraph (Fin 4)).edgeSet:=⟨s(2,3),by decide⟩
      have hopp:∀ (c:{c // rainbow (⊤ : SimpleGraph (Fin 4)) c}),c.1 e01≠c.1 e02∧c.1 e02≠c.1 e03∧c.1 e03≠c.1 e01 ∧c.1 e01=c.1 e23∧c.1 e02=c.1 e13∧c.1 e03=c.1 e12:=by
        intro c;have t012:=c.2 0 1 2 (by decide) (by decide) (by decide);have t013:=c.2 0 1 3 (by decide) (by decide) (by decide);have t023:=c.2 0 2 3 (by decide) (by decide) (by decide);have t123:=c.2 1 2 3 (by decide) (by decide) (by decide);have s20:(⟨s(2,0),by decide⟩:(⊤ : SimpleGraph (Fin 4)).edgeSet)=e02:=Subtype.ext Sym2.eq_swap
        have s30:(⟨s(3,0),by decide⟩:(⊤ : SimpleGraph (Fin 4)).edgeSet)=e03:=Subtype.ext Sym2.eq_swap;have s31:(⟨s(3,1),by decide⟩:(⊤ : SimpleGraph (Fin 4)).edgeSet)=e13:=Subtype.ext Sym2.eq_swap;rw [s20] at t012;rw [s30] at t013 t023;rw [s31] at t123;have ha1:c.1 e01≠c.1 e12:=t012.1;have ha2:c.1 e12≠c.1 e02:=t012.2.1;have ha3:c.1 e02≠c.1 e01:=t012.2.2;have hb1:c.1 e01≠c.1 e13:=t013.1;have hb2:c.1 e13≠c.1 e03:=t013.2.1
        have hb3:c.1 e03≠c.1 e01:=t013.2.2;have hc1:c.1 e02≠c.1 e23:=t023.1;have hc2:c.1 e23≠c.1 e03:=t023.2.1;have hc3:c.1 e03≠c.1 e02:=t023.2.2;have hd1:c.1 e12≠c.1 e23:=t123.1;have hd2:c.1 e23≠c.1 e13:=t123.2.1;have hd3:c.1 e13≠c.1 e12:=t123.2.2
        have hfin3_eq:∀ x y z w:Fin 3,x≠y→ y≠z→ z≠x→ w≠y→ w≠z→ x=w:=by
          intro x y z w hxy hyz hzx hwy hwz
          have:=x.2;have:=y.2;have:=z.2;have:=w.2
          have:=Fin.val_ne_of_ne hxy;have:=Fin.val_ne_of_ne hyz;have:=Fin.val_ne_of_ne hzx
          have:=Fin.val_ne_of_ne hwy;have:=Fin.val_ne_of_ne hwz
          exact Fin.ext (by omega)
        refine ⟨ha3.symm,hc3.symm,hb3,hfin3_eq _ _ _ _ ha3.symm hc3.symm hb3 hc1.symm hc2,hfin3_eq _ _ _ _ hc3.symm hb3 ha3.symm hb2 hb1.symm,hfin3_eq _ _ _ _ hb3 ha3.symm hc3.symm ha1.symm ha2⟩
      have ho1:=hopp c1;have ho2:=hopp c2;let f1:=permOf3 (a:=c1.1 e01) (b:=c1.1 e02) (c:=c1.1 e03) ho1.1 ho1.2.1 ho1.2.2.1;let f2:=permOf3 (a:=c2.1 e01) (b:=c2.1 e02) (c:=c2.1 e03) ho2.1 ho2.2.1 ho2.2.2.1;let σ:=f1.symm.trans f2
      have h0 : σ (c1.1 e01)=c2.1 e01:=by show f2 (f1.symm (f1 0))=f2 0;simp
      have h1 : σ (c1.1 e02)=c2.1 e02:=by show f2 (f1.symm (f1 1))=f2 1;simp
      have h2 : σ (c1.1 e03)=c2.1 e03:=by show f2 (f1.symm (f1 2))=f2 2;simp
      have h23 : σ (c1.1 e23)=c2.1 e23:=by rw [← ho1.2.2.2.1,← ho2.2.2.2.1];exact h0
      have h13 : σ (c1.1 e13)=c2.1 e13:=by rw [← ho1.2.2.2.2.1,← ho2.2.2.2.2.1];exact h1
      have h12 : σ (c1.1 e12)=c2.1 e12:=by rw [← ho1.2.2.2.2.2,← ho2.2.2.2.2.2];exact h2
      refine ⟨σ,?_⟩
      intro e;rcases e with ⟨e,he⟩;cases e using Sym2.ind with|_ u v =>
      have hne:u≠v:=he
      fin_cases u<;>fin_cases v
      all_goals try exact absurd rfl hne
      . rw [show (⟨s(_,_),he⟩:(⊤ : SimpleGraph (Fin 4)).edgeSet)=e01 from Subtype.ext (by simp [e01,Sym2.eq_iff])];exact h0
      . rw [show (⟨s(_,_),he⟩:(⊤ : SimpleGraph (Fin 4)).edgeSet)=e02 from Subtype.ext (by simp [e02,Sym2.eq_iff])];exact h1
      . rw [show (⟨s(_,_),he⟩:(⊤ : SimpleGraph (Fin 4)).edgeSet)=e03 from Subtype.ext (by simp [e03,Sym2.eq_iff])];exact h2
      . rw [show (⟨s(_,_),he⟩:(⊤ : SimpleGraph (Fin 4)).edgeSet)=e01 from Subtype.ext (by simp [e01,Sym2.eq_iff])];exact h0
      . rw [show (⟨s(_,_),he⟩:(⊤ : SimpleGraph (Fin 4)).edgeSet)=e12 from Subtype.ext (by simp [e12,Sym2.eq_iff])];exact h12
      . rw [show (⟨s(_,_),he⟩:(⊤ : SimpleGraph (Fin 4)).edgeSet)=e13 from Subtype.ext (by simp [e13,Sym2.eq_iff])];exact h13
      . rw [show (⟨s(_,_),he⟩:(⊤ : SimpleGraph (Fin 4)).edgeSet)=e02 from Subtype.ext (by simp [e02,Sym2.eq_iff])];exact h1
      . rw [show (⟨s(_,_),he⟩:(⊤ : SimpleGraph (Fin 4)).edgeSet)=e12 from Subtype.ext (by simp [e12,Sym2.eq_iff])];exact h12
      . rw [show (⟨s(_,_),he⟩:(⊤ : SimpleGraph (Fin 4)).edgeSet)=e23 from Subtype.ext (by simp [e23,Sym2.eq_iff])];exact h23
      . rw [show (⟨s(_,_),he⟩:(⊤ : SimpleGraph (Fin 4)).edgeSet)=e03 from Subtype.ext (by simp [e03,Sym2.eq_iff])];exact h2
      . rw [show (⟨s(_,_),he⟩:(⊤ : SimpleGraph (Fin 4)).edgeSet)=e13 from Subtype.ext (by simp [e13,Sym2.eq_iff])];exact h13
      . rw [show (⟨s(_,_),he⟩:(⊤ : SimpleGraph (Fin 4)).edgeSet)=e23 from Subtype.ext (by simp [e23,Sym2.eq_iff])];exact h23
    have hne:Nonempty (Quotient (colorRel (⊤ : SimpleGraph (Fin 4)))) :=
      ⟨Quotient.mk _ ⟨c0,hc0⟩⟩
    exact Nat.card_unique
  constructor
  . refine ⟨⊤,⟨by omega,?_,SimpleGraph.connected_top,by rw [card_edgeSet_top],?_⟩,htop_card⟩
    . let f:Fin 4→ Plane:=fun i=>match i with
        | 0=>mP 0 0|1=>mP 3 0|2=>mP 0 3|3=>mP 1 1
      refine ⟨f,?_,?_,?_⟩
      . intro i j hij
        fin_cases i<;>fin_cases j
        all_goals first|rfl|(exfalso;have:=mkPt_inj hij;linarith)
      . intro u v huv w hw
        by_cases hwu:w=u
        . exact Or.inl hwu
        . by_cases hwv:w=v
          . exact Or.inr hwv
          . exfalso
            obtain ⟨t,ht0,ht1,hx,hy⟩:=mSc hw;have hne:u≠v:=huv
            fin_cases u<;>fin_cases v<;>fin_cases w<;>first|exact absurd rfl hne|exact absurd rfl hwu|exact absurd rfl hwv|(simp only [f,mP0,mP1] at hx hy;linarith)
      . have hdisj3:∀ a b c d:Fin 4,a.1=0→ c.1 < d.1→ a≠b→ a≠c→ a≠d→ b≠c→ b≠d →
            Disjoint (segment ℝ (f a) (f b)) (segment ℝ (f c) (f d)):=by
          intro a b c d ha hcd hab hac had hbc hbd;have ha':a=0:=Fin.ext ha;subst ha';rw [Set.disjoint_left];intro p hp1 hp2;obtain ⟨t,ht0,ht1,hx1,hy1⟩:=mSc hp1;obtain ⟨s,hs0,hs1,hx2,hy2⟩:=mSc hp2
          have h12:(b=1∧c=2∧d=3)∨(b=2∧c=1∧d=3)∨(b=3∧c=1∧d=2):=by
            have:=b.2;have:=c.2;have:=d.2
            have:=Fin.val_ne_of_ne hab;have:=Fin.val_ne_of_ne hac;have:=Fin.val_ne_of_ne had
            have:=Fin.val_ne_of_ne hbc;have:=Fin.val_ne_of_ne hbd
            rcases (by omega:(b.1=1∧c.1=2∧d.1=3)∨(b.1=2∧c.1=1∧d.1=3)∨(b.1=3∧c.1=1∧d.1=2)) with
              ⟨hb,hc,hd⟩|⟨hb,hc,hd⟩|⟨hb,hc,hd⟩
            . exact Or.inl ⟨Fin.ext hb,Fin.ext hc,Fin.ext hd⟩
            . exact Or.inr (Or.inl ⟨Fin.ext hb,Fin.ext hc,Fin.ext hd⟩)
            . exact Or.inr (Or.inr ⟨Fin.ext hb,Fin.ext hc,Fin.ext hd⟩)
          rcases h12 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
            (simp only [f,mP0,mP1] at hx1 hy1 hx2 hy2;linarith)
        intro u v u' v' huv huv' h1 h2 h3 h4
        have hzero:u.1=0∨v.1=0∨u'.1=0∨v'.1=0:=by
          have:=u.2;have:=v.2;have:=u'.2;have:=v'.2
          have:=Fin.val_ne_of_ne huv;have:=Fin.val_ne_of_ne huv'
          have:=Fin.val_ne_of_ne h1;have:=Fin.val_ne_of_ne h2
          have:=Fin.val_ne_of_ne h3;have:=Fin.val_ne_of_ne h4;omega
        rcases hzero with h0|h0|h0|h0
        . by_cases hlt:u'.1 < v'.1
          . exact hdisj3 u v u' v' h0 hlt huv h1 h2 h3 h4
          . rw [segment_symm ℝ (f u') (f v')]
            exact hdisj3 u v v' u' h0 (by have:=Fin.val_ne_of_ne huv';omega) huv h2 h1 h4 h3
        . rw [segment_symm ℝ (f u) (f v)]
          by_cases hlt:u'.1 < v'.1
          . exact hdisj3 v u u' v' h0 hlt huv.symm h3 h4 h1 h2
          . rw [segment_symm ℝ (f u') (f v')]
            exact hdisj3 v u v' u' h0 (by have:=Fin.val_ne_of_ne huv';omega) huv.symm h4 h3 h2 h1
        . rw [disjoint_comm]
          by_cases hlt:u.1 < v.1
          . exact hdisj3 u' v' u v h0 hlt huv' h1.symm h3.symm h2.symm h4.symm
          . rw [segment_symm ℝ (f u) (f v)]
            exact hdisj3 u' v' v u h0 (by have:=Fin.val_ne_of_ne huv;omega) huv' h3.symm h1.symm h4.symm h2.symm
        . rw [disjoint_comm,segment_symm ℝ (f u') (f v')]
          by_cases hlt:u.1 < v.1
          . exact hdisj3 v' u' u v h0 hlt huv'.symm h2.symm h4.symm h1.symm h3.symm
          . rw [segment_symm ℝ (f u) (f v)]
            exact hdisj3 v' u' v u h0 (by have:=Fin.val_ne_of_ne huv;omega) huv'.symm h4.symm h2.symm h3.symm h1.symm
    . intro S _ x y
      by_cases hxy:x=y
      . rw [hxy]
      . exact SimpleGraph.Adj.reachable (show ((⊤ : SimpleGraph (Fin 4)).induce _).Adj x y from
          fun h=>hxy (Subtype.ext h))
  . intro a ha
    rcases ha with ⟨G,hG,rfl⟩;have htop:G=⊤:=eq_top_of_card_edges G (by simpa using hG.2.2.2.1);subst htop;exact le_of_eq htop_card
def bwA (n:ℕ) (u v:Fin n):Prop :=
  u≠v ∧((u.1 < 2∧2≤ v.1) ∨(2≤ u.1∧v.1 < 2) ∨(2≤ u.1∧2≤ v.1 ∧((u.1+1=v.1)∨(v.1+1=u.1) ∨(u.1=2∧v.1=n - 1)∨(u.1=n - 1∧v.1=2))))
def bw (n:ℕ):SimpleGraph (Fin n) where
  Adj:=bwA n
  symm:=⟨by
    intro u v h;rcases h with ⟨hne,h⟩
    refine ⟨hne.symm,?_⟩
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2,h3⟩
    . exact Or.inr (Or.inl ⟨h2,h1⟩)
    . exact Or.inl ⟨h2,h1⟩
    . refine Or.inr (Or.inr ⟨h2,h1,?_⟩)
      rcases h3 with h|h|⟨ha,hb⟩|⟨ha,hb⟩
      . exact Or.inr (Or.inl h)
      . exact Or.inl h
      . exact Or.inr (Or.inr (Or.inr ⟨hb,ha⟩))
      . exact Or.inr (Or.inr (Or.inl ⟨hb,ha⟩))⟩
  loopless:=⟨fun _ h=>h.1 rfl⟩
lemma bw_cn {n:ℕ} (hn:6≤ n):(bw n).Connected:=by
  haveI:Nonempty (Fin n):=⟨⟨0,by omega⟩⟩
  refine ⟨fun u v=>?_⟩
  by_cases hu:2≤ u.1<;>by_cases hv:2≤ v.1
  . exact (SimpleGraph.Adj.reachable (show (bw n).Adj u ⟨0,by omega⟩ from
      ⟨fun h=>by have:=congrArg Fin.val h;simp at this;omega,Or.inr (Or.inl ⟨hu,by simp⟩)⟩)).trans
      (SimpleGraph.Adj.reachable (show (bw n).Adj ⟨0,by omega⟩ v from
      ⟨fun h=>by have:=congrArg Fin.val h;simp at this;omega,Or.inl ⟨by simp,hv⟩⟩))
  . exact SimpleGraph.Adj.reachable ⟨fun h=>by have:=congrArg Fin.val h;omega,Or.inr (Or.inl ⟨hu,by omega⟩)⟩
  . exact SimpleGraph.Adj.reachable ⟨fun h=>by have:=congrArg Fin.val h;omega,Or.inl ⟨by omega,hv⟩⟩
  . exact (SimpleGraph.Adj.reachable (show (bw n).Adj u ⟨2,by omega⟩ from
      ⟨fun h=>by have:=congrArg Fin.val h;simp at this;omega,Or.inl ⟨by omega,le_rfl⟩⟩)).trans
      (SimpleGraph.Adj.reachable (show (bw n).Adj ⟨2,by omega⟩ v from
      ⟨fun h=>by have:=congrArg Fin.val h;simp at this;omega,Or.inr (Or.inl ⟨le_rfl,by omega⟩)⟩))
lemma bw_4c {n:ℕ} (hn:6≤ n) (S:Finset (Fin n)) (hS:S.card≤ 3) :
    ((bw n).induce {v:Fin n|v∉S}).Preconnected:=by
  have hpole:∀ p:Fin n,p.1 < 2→ p∉S→ ∀ u v:{w:Fin n // w∉S},((bw n).induce {w:Fin n|w∉S}).Reachable u v:=by
    intro p hp hpS
    have hto:∀ u:{w:Fin n // w∉S},((bw n).induce {w:Fin n|w∉S}).Reachable u ⟨p,hpS⟩:=by
      intro u
      by_cases hu:2≤ u.1.1
      . exact SimpleGraph.Adj.reachable (show ((bw n).induce _).Adj u ⟨p,hpS⟩ from
          ⟨fun h=>by have:=congrArg Fin.val h;dsimp at this;omega,Or.inr (Or.inl ⟨hu,hp⟩)⟩)
      . by_cases hup:u.1=p
        . rw [show u=⟨p,hpS⟩ from Subtype.ext hup]
        . have heq_ex:∃ w:Fin n,2≤ w.1∧w∉S:=by
            let eqSet:Finset (Fin n):=Finset.univ.filter fun w:Fin n=>2≤ w.1
            have heq_card:eqSet.card=n - 2:=by
              have hcomp:eqSet=(Finset.univ.erase ⟨0,by omega⟩).erase ⟨1,by omega⟩:=by ext w;simp [eqSet,Fin.ext_iff];omega
              rw [hcomp,FcE (by simp [Fin.ext_iff]),FcE (FmU _),FcU,Fintype.card_fin]
              omega
            have hnot_sub:¬ eqSet⊆S:=fun hsub=>by
              have:=Finset.card_le_card hsub;omega
            obtain ⟨w,hw1,hw2⟩:=Finset.not_subset.mp hnot_sub;exact ⟨w,(FmF.mp hw1).2,hw2⟩
          rcases heq_ex with ⟨w,hw2,hwS⟩
          have hu':u.1.1 < 2:=by omega
          exact (SimpleGraph.Adj.reachable (show ((bw n).induce _).Adj u ⟨w,hwS⟩ from
            ⟨fun h=>by have:=congrArg Fin.val h;dsimp at this;omega,Or.inl ⟨hu',hw2⟩⟩)).trans
            (SimpleGraph.Adj.reachable (show ((bw n).induce _).Adj ⟨w,hwS⟩ ⟨p,hpS⟩ from
              ⟨fun h=>by have:=congrArg Fin.val h;dsimp at this;omega,Or.inr (Or.inl ⟨hw2,hp⟩)⟩))
    intro u v;exact (hto u).trans (hto v).symm
  by_cases h0:(⟨0,by omega⟩:Fin n)∉S
  . exact hpole ⟨0,by omega⟩ (by simp) h0
  . by_cases h1:(⟨1,by omega⟩:Fin n)∉S
    . exact hpole ⟨1,by omega⟩ (by simp) h1
    . push Not at h0 h1
      have hcard_eq:(S.filter fun w:Fin n=>2≤ w.1).card≤ 1:=by
        have h01:({⟨0,by omega⟩,⟨1,by omega⟩} : Finset (Fin n))⊆S:=by intro x hx;simp only [FmI,FmS] at hx;rcases hx with rfl|rfl<;>assumption
        have hdisj:Disjoint ({⟨0,by omega⟩,⟨1,by omega⟩} : Finset (Fin n))
            (S.filter fun w:Fin n=>2≤ w.1):=by
          rw [Finset.disjoint_left];intro x hx1 hx2;simp only [FmI,FmS] at hx1;have hx2':=(FmF.mp hx2).2;rcases hx1 with rfl|rfl<;>simp at hx2'
        have hsub:({⟨0,by omega⟩,⟨1,by omega⟩} : Finset (Fin n)) ∪
            (S.filter fun w:Fin n=>2≤ w.1)⊆S :=
          Finset.union_subset h01 (Finset.filter_subset _ _)
        have hle:=Finset.card_le_card hsub;rw [Finset.card_union_of_disjoint hdisj,Finset.card_pair (by simp [Fin.ext_iff])] at hle;omega
      intro u v
      have hu2:2≤ u.1.1:=by
        by_contra hlt;push Not at hlt
        have hcases:u.1.1=0∨u.1.1=1:=by omega
        rcases hcases with h|h
        . exact u.2 (by rwa [show u.1=⟨0,by omega⟩ from Fin.ext h])
        . exact u.2 (by rwa [show u.1=⟨1,by omega⟩ from Fin.ext h])
      have hv2:2≤ v.1.1:=by
        by_contra hlt;push Not at hlt
        have hcases:v.1.1=0∨v.1.1=1:=by omega
        rcases hcases with h|h
        . exact v.2 (by rwa [show v.1=⟨0,by omega⟩ from Fin.ext h])
        . exact v.2 (by rwa [show v.1=⟨1,by omega⟩ from Fin.ext h])
      let cyc (k:ℕ):Fin n:=⟨2+k % (n - 2),by have:=Nat.mod_lt k (by omega:0 < n - 2);omega⟩
      have hcyc_adj:∀ k:ℕ,(bw n).Adj (cyc k) (cyc (k+1)):=by
        intro k
        have hm:0 < n - 2:=by omega
        have hlt:=Nat.mod_lt k hm
        by_cases hlast:k % (n - 2)+1=n - 2
        . have hmod:(k+1) % (n - 2)=0:=by
            rw [Nat.add_mod,show k % (n - 2)+1 % (n - 2)=n - 2 by
              rw [NmL (by omega:1 < n - 2)];exact hlast,Nat.mod_self]
          refine ⟨by simp [cyc,Fin.ext_iff,hmod];omega,Or.inr (Or.inr ⟨by simp [cyc],by simp [cyc],?_⟩)⟩
          exact Or.inr (Or.inr (Or.inr ⟨by simp [cyc];omega,by simp [cyc,hmod]⟩))
        . have hmod:(k+1) % (n - 2)=k % (n - 2)+1:=by
            rw [Nat.add_mod,NmL (by omega:1 < n - 2),NmL (by omega)]
          refine ⟨by simp [cyc,Fin.ext_iff,hmod],Or.inr (Or.inr ⟨by simp [cyc],by simp [cyc],?_⟩)⟩
          exact Or.inl (by simp [cyc,hmod];omega)
      have hwalk:∀ (a d:ℕ) (h:∀ j≤ d,cyc (a+j)∉S),((bw n).induce {w:Fin n|w∉S}).Reachable
            ⟨cyc a,by simpa using h 0 (Nat.zero_le d)⟩
            ⟨cyc (a+d),h d le_rfl⟩:=by
        intro a d
        induction d with
        | zero=>intro _;simp
        | succ d ih =>
          intro h
          have h1':=ih (fun j hj=>h j (Nat.le_succ_of_le hj))
          have hstep:((bw n).induce {w:Fin n|w∉S}).Adj
              ⟨cyc (a+d),h d (Nat.le_succ d)⟩ ⟨cyc (a+(d+1)),h (d+1) le_rfl⟩:=by
            simpa [Nat.add_assoc] using hcyc_adj (a+d)
          exact h1'.trans (SimpleGraph.Adj.reachable hstep)
      let a:=u.1.1 - 2;let b:=v.1.1 - 2
      have ha_lt:a < n - 2:=by omega
      have hb_lt:b < n - 2:=by omega
      have hca:cyc a=u.1:=by ext;simp [cyc,a,NmL ha_lt];omega
      have hcb:cyc b=v.1:=by ext;simp [cyc,b,NmL hb_lt];omega
      let d1:=(b+(n - 2) - a) % (n - 2);let d2:=(a+(n - 2) - b) % (n - 2)
      have hca_d1:cyc (a+d1)=v.1:=by
        ext;simp only [cyc,d1]
        have hmod:(a+(b+(n - 2) - a) % (n - 2)) % (n - 2)=b:=by
          rw [Nat.add_mod_mod,show a+(b+(n - 2) - a)=b+(n - 2) by omega,Nat.add_mod_right,NmL hb_lt]
        rw [hmod];omega
      have hcb_d2:cyc (b+d2)=u.1:=by
        ext;simp only [cyc,d2]
        have hmod:(b+(a+(n - 2) - b) % (n - 2)) % (n - 2)=a:=by
          rw [Nat.add_mod_mod,show b+(a+(n - 2) - b)=a+(n - 2) by omega,Nat.add_mod_right,NmL ha_lt]
        rw [hmod];omega
      by_cases hpath1:∀ j≤ d1,cyc (a+j)∉S
      . have hr:=hwalk a d1 hpath1
        convert hr using 1<;>exact Subtype.ext (by simp [hca,hca_d1])
      . push Not at hpath1
        rcases hpath1 with ⟨j1,hj1,hS1⟩
        have hpath2:∀ j≤ d2,cyc (b+j)∉S:=by
          intro j2 hj2 hS2
          have hmem1:cyc (a+j1)∈S.filter (fun w:Fin n=>2≤ w.1) :=
            FmF.mpr ⟨hS1,by simp [cyc]⟩
          have hmem2:cyc (b+j2)∈S.filter (fun w:Fin n=>2≤ w.1) :=
            FmF.mpr ⟨hS2,by simp [cyc]⟩
          have heq:cyc (a+j1)=cyc (b+j2):=by
            by_contra hne
            have h2:=Finset.card_le_card (Finset.insert_subset hmem1 (Finset.singleton_subset_iff.mpr hmem2));rw [Finset.card_pair hne] at h2;omega
          have hj1_pos:0 < j1:=by
            by_contra hle;have h0':j1=0:=by omega
            subst h0';simp [hca] at hS1;exact u.2 hS1
          have hj1_lt:j1 < d1:=by
            by_contra hge
            have hEq:j1=d1:=by omega
            rw [hEq,hca_d1] at hS1;exact v.2 hS1
          have hj2_pos:0 < j2:=by
            by_contra hle;have h0':j2=0:=by omega
            subst h0';simp [hcb] at hS2;exact v.2 hS2
          have hj2_lt:j2 < d2:=by
            by_contra hge
            have hEq:j2=d2:=by omega
            rw [hEq,hcb_d2] at hS2;exact u.2 hS2
          have hab:a≠b:=by
            intro h;have hd0:d1=0:=by simp [d1,h]
            omega
          have hd12:d1+d2=n - 2:=by
            by_cases hlt:a < b
            . have hd1:d1=b - a:=by
                simp only [d1,show b+(n - 2) - a=(b - a)+(n - 2) by omega,Nat.add_mod_right,NmL (by omega:b - a < n - 2)]
              have hd2:d2=a+(n - 2) - b:=by simp only [d2,NmL (by omega:a+(n - 2) - b < n - 2)]
              omega
            . have hd1:d1=b+(n - 2) - a:=by
                simp only [d1,NmL (by omega:b+(n - 2) - a < n - 2)]
              have hd2:d2=a - b:=by
                simp only [d2,show a+(n - 2) - b=(a - b)+(n - 2) by omega,Nat.add_mod_right,NmL (by omega:a - b < n - 2)]
              omega
          have hmod_eq:(a+j1) % (n - 2)=(b+j2) % (n - 2):=by
            have:=congrArg Fin.val heq;simp only [cyc] at this;omega
          have h1_mod:(a+d1) % (n - 2)=b:=by
            have:=congrArg Fin.val hca_d1;simp only [cyc] at this;omega
          have hcongr:(a+d1+j2) % (n - 2)=(b+j2) % (n - 2):=by rw [Nat.add_mod (a+d1) j2,h1_mod,Nat.add_mod b j2,NmL hb_lt]
          rw [← hcongr] at hmod_eq
          have hdiff:(d1+j2 - j1) % (n - 2)=0:=by
            have hsub:a+d1+j2=(a+j1)+(d1+j2 - j1):=by omega
            have hadd:=Nat.add_mod (a+j1) (d1+j2 - j1) (n - 2);rw [hsub] at hmod_eq;rw [hadd] at hmod_eq;have hx:=Nat.mod_lt (a+j1) (by omega:0 < n - 2);have hy:=Nat.mod_lt (d1+j2 - j1) (by omega:0 < n - 2);set x:=(a+j1) % (n - 2);set y:=(d1+j2 - j1) % (n - 2)
            by_cases hsum:x+y < n - 2
            . rw [NmL hsum] at hmod_eq;omega
            . rw [Nat.mod_eq_sub_mod (by omega),NmL (by omega)] at hmod_eq;omega
          rw [NmL (by omega:d1+j2 - j1 < n - 2)] at hdiff;omega
        have hr:=(hwalk b d2 hpath2).symm
        convert hr using 1<;>exact Subtype.ext (by simp [hcb,hcb_d2])
lemma bw_ce {n:ℕ} (hn:6≤ n):Nat.card (bw n).edgeSet=3*n - 6:=by
  rw [ncE_cE];have h:=SimpleGraph.sum_degrees_eq_twice_card_edges (bw n)
  have hdeg0:(bw n).degree ⟨0,by omega⟩=n - 2:=by
    rw [SimpleGraph.degree,SimpleGraph.neighborFinset_def]
    have heq:((bw n).neighborSet ⟨0,by omega⟩).toFinset =
        (Finset.univ.erase ⟨0,by omega⟩).erase ⟨1,by omega⟩:=by
      ext w;have:=w.2
      simp only [Set.mem_toFinset,SimpleGraph.mem_neighborSet,FmE,FmU,and_true]
      change bwA n ⟨0,by omega⟩ w ↔
        w≠⟨1,by omega⟩∧w≠⟨0,by omega⟩
      simp only [bwA,ne_eq,Fin.ext_iff];omega
    rw [heq,FcE (by simp [Fin.ext_iff]),FcE (FmU _),FcU,Fintype.card_fin]
    omega
  have hdeg1:(bw n).degree ⟨1,by omega⟩=n - 2:=by
    rw [SimpleGraph.degree,SimpleGraph.neighborFinset_def]
    have heq:((bw n).neighborSet ⟨1,by omega⟩).toFinset =
        (Finset.univ.erase ⟨0,by omega⟩).erase ⟨1,by omega⟩:=by
      ext w;have:=w.2
      simp only [Set.mem_toFinset,SimpleGraph.mem_neighborSet,FmE,FmU,and_true]
      change bwA n ⟨1,by omega⟩ w ↔
        w≠⟨1,by omega⟩∧w≠⟨0,by omega⟩
      simp only [bwA,ne_eq,Fin.ext_iff];omega
    rw [heq,FcE (by simp [Fin.ext_iff]),FcE (FmU _),FcU,Fintype.card_fin]
    omega
  have hdegeq:∀ v:Fin n,2≤ v.1→ (bw n).degree v=4:=by
    intro v hv;have hvlt:=v.2;rw [SimpleGraph.degree,SimpleGraph.neighborFinset_def]
    let prev:Fin n:=if hv2:v.1=2 then ⟨n - 1,by omega⟩ else ⟨v.1 - 1,by omega⟩
    let next:Fin n:=if hvn:v.1=n - 1 then ⟨2,by omega⟩ else ⟨v.1+1,by omega⟩
    have hset:((bw n).neighborSet v).toFinset =
        {⟨0,by omega⟩,⟨1,by omega⟩,prev,next}:=by
      ext w;have hwlt:=w.2
      simp only [Set.mem_toFinset,SimpleGraph.mem_neighborSet,FmI,FmS]
      change bwA n v w ↔
        w=⟨0,by omega⟩∨w=⟨1,by omega⟩∨w=prev∨w=next
      simp only [bwA,Fin.ext_iff];dsimp only [prev,next]
      split_ifs<;>dsimp only<;>omega
    rw [hset]
    have hne01:(⟨0,by omega⟩:Fin n)≠⟨1,by omega⟩:=by simp [Fin.ext_iff]
    have hne0p:(⟨0,by omega⟩:Fin n)≠prev:=by dsimp [prev];split_ifs<;>simp [Fin.ext_iff]<;>omega
    have hne0n:(⟨0,by omega⟩:Fin n)≠next:=by dsimp [next];split_ifs<;>simp [Fin.ext_iff]<;>omega
    have hne1p:(⟨1,by omega⟩:Fin n)≠prev:=by dsimp [prev];split_ifs<;>simp [Fin.ext_iff]<;>omega
    have hne1n:(⟨1,by omega⟩:Fin n)≠next:=by dsimp [next];split_ifs<;>simp [Fin.ext_iff]<;>omega
    have hnepn:prev≠next:=by dsimp [prev,next];split_ifs<;>simp [Fin.ext_iff]<;>omega
    rw [FcI (by simp [hne01,hne0p,hne0n]),FcI (by simp [hne1p,hne1n]),FcI (by simp [hnepn]),FcS]
  have hsum : ∑ v:Fin n,(bw n).degree v=6*n - 12:=by
    have hsplit:(Finset.univ:Finset (Fin n)) =
        insert ⟨0,by omega⟩ (insert ⟨1,by omega⟩ (Finset.univ.filter fun w:Fin n=>2≤ w.1)):=by
      ext w;simp [Fin.ext_iff];omega
    rw [hsplit,Finset.sum_insert (by simp [Fin.ext_iff]),Finset.sum_insert (by simp [Fin.ext_iff])];rw [hdeg0,hdeg1]
    have hsum_eq : ∑ v∈(Finset.univ.filter fun w:Fin n=>2≤ w.1),(bw n).degree v =
        4*(n - 2):=by
      rw [Finset.sum_congr rfl (fun v hv=>hdegeq v (FmF.mp hv).2),Finset.sum_const,smul_eq_mul]
      have hfin:(Finset.univ.filter fun w:Fin n=>2≤ w.1) =
          (Finset.univ.erase ⟨0,by omega⟩).erase ⟨1,by omega⟩:=by
        ext w;simp [Fin.ext_iff];omega
      rw [hfin,FcE (by simp [Fin.ext_iff]),FcE (FmU _),FcU,Fintype.card_fin]
      omega
    rw [hsum_eq];omega
  omega
noncomputable def bwT (m k:ℕ):ℝ:=(k:ℝ) / ((m - 1:ℕ):ℝ) - 1 / 2
noncomputable def bwEps (m:ℕ):ℝ:=(1 / 4 - (bwT m 1) ^ 2) / 2
lemma bwT_strictMono {m:ℕ} (hm:4≤ m):StrictMono (bwT m):=by
  intro a b hab
  have hm1:(0:ℝ) < ((m - 1:ℕ):ℝ):=by exact_mod_cast (show 0 < m - 1 by omega)
  exact sub_lt_sub_right (div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) hm1) _
lemma bwT_zero (m:ℕ):bwT m 0=-1 / 2:=by simp [bwT];norm_num
lemma bwT_last {m:ℕ} (hm:4≤ m):bwT m (m - 1)=1 / 2:=by
  have hm1:((m - 1:ℕ):ℝ)≠0:=by exact_mod_cast (show m - 1≠0 by omega)
  simp [bwT,div_self hm1];norm_num
lemma bwT_range {m k:ℕ} (hm:4≤ m) (hk:k < m) : -1 / 2≤ bwT m k∧bwT m k≤ 1 / 2:=by
  constructor
  . rw [← bwT_zero m];exact (bwT_strictMono hm).monotone (Nat.zero_le k)
  . rw [← bwT_last hm];exact (bwT_strictMono hm).monotone (by omega)
lemma bwT_one_range {m:ℕ} (hm:4≤ m) : -1 / 2 < bwT m 1∧bwT m 1 < 0:=by
  constructor
  . rw [← bwT_zero m];exact bwT_strictMono hm (by omega)
  . unfold bwT
    have h1:(3:ℝ)≤ ((m - 1:ℕ):ℝ):=by exact_mod_cast (show 3≤ m - 1 by omega)
    have h2:(1:ℝ) / ((m - 1:ℕ):ℝ)≤ 1 / 3:=one_div_le_one_div_of_le (by norm_num) h1;simp only [Nat.cast_one];linarith
lemma bwEps_bounds {m:ℕ} (hm:4≤ m):0 < bwEps m∧bwEps m < 1 / 8:=by have h1:=bwT_one_range hm;unfold bwEps;constructor<;>nlinarith
lemma bwT_sym {m k:ℕ} (hm:4≤ m) (hk:k < m):bwT m (m - 1 - k)=-bwT m k:=by
  have hm1:((m - 1:ℕ):ℝ)≠0:=by exact_mod_cast (show m - 1≠0 by omega)
  unfold bwT;rw [Nat.cast_sub (by omega),sub_div,div_self hm1];ring
lemma bwT_interior_sq {m k:ℕ} (hm:4≤ m) (hk1:1≤ k) (hk2:k≤ m - 2) :
    (bwT m k) ^ 2≤ (bwT m 1) ^ 2:=by
  have hlo:bwT m 1≤ bwT m k:=(bwT_strictMono hm).monotone hk1
  have hhi:bwT m k≤ -bwT m 1:=by rw [← bwT_sym hm (by omega:1 < m)];exact (bwT_strictMono hm).monotone (by omega)
  nlinarith [(bwT_one_range hm).2]
lemma bw_chord_above_1 {m j:ℕ} (hm:4≤ m) (hj:j+1 < m) :
    3 / 4+bwEps m < 1+bwT m j*bwT m (j+1):=by
  have hdiff:bwT m (j+1) - bwT m j=1 / ((m - 1:ℕ):ℝ):=by unfold bwT;rw [Nat.cast_add,Nat.cast_one,add_div];ring
  have hm1_pos:(0:ℝ) < ((m - 1:ℕ):ℝ):=by exact_mod_cast (show 0 < m - 1 by omega)
  have hstep_pos:0 < 1 / ((m - 1:ℕ):ℝ):=one_div_pos.mpr hm1_pos
  have hstep_le:1 / ((m - 1:ℕ):ℝ)≤ 1 / 3:=by
    have h1:(3:ℝ)≤ ((m - 1:ℕ):ℝ):=by exact_mod_cast (show 3≤ m - 1 by omega)
    exact one_div_le_one_div_of_le (by norm_num) h1
  have hsq:(bwT m (j+1) - bwT m j) ^ 2≤ 1 / 9:=by rw [hdiff];nlinarith
  have hab : -(1 / 36:ℝ)≤ bwT m j*bwT m (j+1):=by nlinarith [sq_nonneg (bwT m (j+1)+bwT m j)]
  linarith [(bwEps_bounds hm).2]
lemma bw_seg0_parab {t:ℝ} (ht : -1 / 2≤ t∧t≤ 1 / 2) {p:Plane}
    (hp:p∈segment ℝ (mP 0 2) (mP t (1 - t ^ 2))) :
    1 - (p 0) ^ 2≤ p 1∧(1 - (p 0) ^ 2=p 1→ p=mP t (1 - t ^ 2)):=by
  obtain ⟨s,hs0,hs1,hx,hy⟩:=mSc hp;simp only [mP0,mP1] at hx hy
  have hsq:t ^ 2≤ 1 / 4:=by nlinarith
  have hdiff:p 1 - (1 - (p 0) ^ 2)=(1 - s)*(1 - s*t ^ 2):=by rw [hx,hy];ring
  have hpos2:0 < 1 - s*t ^ 2:=by nlinarith
  refine ⟨by nlinarith,fun heq=>?_⟩
  have h1s:s=1:=by nlinarith
  ext i;fin_cases i
  . simp [hx,h1s,mP0]
  . simp [hy,h1s,mP1]
lemma bw_seg1_parab {m k:ℕ} (hm:4≤ m) (hk:k < m) {p:Plane}
    (hp:p∈segment ℝ (mP 0 (3 / 4+bwEps m)) (mP (bwT m k) (1 - (bwT m k) ^ 2))) :
    p 1≤ 1 - (p 0) ^ 2 ∧(p 1=1 - (p 0) ^ 2→ p=mP (bwT m k) (1 - (bwT m k) ^ 2)) ∧3 / 4≤ p 1 ∧(p 1=3 / 4→ p=mP (bwT m k) (1 - (bwT m k) ^ 2)∧(k=0∨k=m - 1)):=by
  obtain ⟨s,hs0,hs1,hx,hy⟩:=mSc hp;simp only [mP0,mP1] at hx hy;have htr:=bwT_range hm hk
  have hsq:(bwT m k) ^ 2≤ 1 / 4:=by nlinarith
  have heps:=bwEps_bounds hm
  have hdiff:(1 - (p 0) ^ 2) - p 1=(1 - s)*(1 / 4 - bwEps m+s*(bwT m k) ^ 2):=by rw [hx,hy];ring
  have hpos2:0 < 1 / 4 - bwEps m+s*(bwT m k) ^ 2:=by nlinarith [sq_nonneg (bwT m k)]
  have hy_low:p 1 - 3 / 4=(1 - s)*bwEps m+s*(1 / 4 - (bwT m k) ^ 2):=by rw [hy];ring
  refine ⟨by nlinarith,?_,by nlinarith,?_⟩
  . intro heq
    have h1s:s=1:=by nlinarith
    ext i;fin_cases i
    . simp [hx,h1s,mP0]
    . simp [hy,h1s,mP1]
  . intro heq
    have h1s:s=1:=by nlinarith
    have hsq_eq:(bwT m k) ^ 2=1 / 4:=by nlinarith
    have hp_eq:p=mP (bwT m k) (1 - (bwT m k) ^ 2):=by
      ext i;fin_cases i
      . simp [hx,h1s,mP0]
      . simp [hy,h1s,mP1]
    refine ⟨hp_eq,?_⟩
    by_contra hmid
    push Not at hmid;have hle:=bwT_interior_sq (k:=k) hm (by omega) (by omega);nlinarith [(bwT_one_range hm).1,(bwT_one_range hm).2]
lemma bw_chord_parab {a b:ℝ} (hab:a < b) {p:Plane}
    (hp:p∈segment ℝ (mP a (1 - a ^ 2)) (mP b (1 - b ^ 2))) :
    a≤ p 0∧p 0≤ b ∧p 1=1+a*b - (a+b)*p 0 ∧p 1≤ 1 - (p 0) ^ 2 ∧(p 1=1 - (p 0) ^ 2→ p=mP a (1 - a ^ 2)∨p=mP b (1 - b ^ 2)):=by
  obtain ⟨s,hs0,hs1,hx,hy⟩:=mSc hp;simp only [mP0,mP1] at hx hy
  have hline:p 1=1+a*b - (a+b)*p 0:=by rw [hx,hy];ring
  have hdiff:(1 - (p 0) ^ 2) - p 1=s*(1 - s)*(b - a) ^ 2:=by rw [hx,hy];ring
  refine ⟨by nlinarith,by nlinarith,hline,by nlinarith [hdiff,sq_nonneg (b - a),mul_nonneg hs0 (sub_nonneg.mpr hs1)],fun heq=>?_⟩
  have hmul:s*(1 - s)=0:=by nlinarith [sq_pos_of_pos (sub_pos.mpr hab)]
  rcases mul_eq_zero.mp hmul with rfl|h1s
  . left;ext i;fin_cases i<;>simp [hx,hy,mP0,mP1]
  . right
    have hs:s=1:=by linarith
    ext i;fin_cases i<;>simp [hx,hy,hs,mP0,mP1]
lemma bw_seg1_below_chord {m k j:ℕ} (hm:4≤ m) (hk:k < m) (hj:j+1 < m) {p:Plane}
    (hp:p∈segment ℝ (mP 0 (3 / 4+bwEps m)) (mP (bwT m k) (1 - (bwT m k) ^ 2))) :
    p 1≤ 1+bwT m j*bwT m (j+1) - (bwT m j+bwT m (j+1))*p 0 ∧(p 1=1+bwT m j*bwT m (j+1) - (bwT m j+bwT m (j+1))*p 0 →
      p=mP (bwT m k) (1 - (bwT m k) ^ 2)∧(k=j∨k=j+1)):=by
  obtain ⟨s,hs0,hs1,hx,hy⟩:=mSc hp;simp only [mP0,mP1] at hx hy
  have h0_pos:0 < (1+bwT m j*bwT m (j+1)) - (3 / 4+bwEps m):=by linarith [bw_chord_above_1 hm hj]
  have h1_nonneg:0≤ (bwT m k - bwT m j)*(bwT m k - bwT m (j+1)):=by
    by_cases hkj:k≤ j
    . have h1:=(bwT_strictMono hm).monotone hkj
      have h2:=(bwT_strictMono hm).monotone (show k≤ j+1 by omega)
      nlinarith
    . have h1:=(bwT_strictMono hm).monotone (show j≤ k by omega)
      have h2:=(bwT_strictMono hm).monotone (show j+1≤ k by omega)
      nlinarith
  have hlin:(1+bwT m j*bwT m (j+1) - (bwT m j+bwT m (j+1))*p 0) - p 1 =
      (1 - s)*((1+bwT m j*bwT m (j+1)) - (3 / 4+bwEps m)) +s*((bwT m k - bwT m j)*(bwT m k - bwT m (j+1))):=by
    rw [hx,hy];ring
  refine ⟨by nlinarith,fun heq=>?_⟩
  have h1s:s=1:=by nlinarith
  have hprod:(bwT m k - bwT m j)*(bwT m k - bwT m (j+1))=0:=by nlinarith
  have hp_eq:p=mP (bwT m k) (1 - (bwT m k) ^ 2):=by
    ext i;fin_cases i
    . simp [hx,h1s,mP0]
    . simp [hy,h1s,mP1]
  refine ⟨hp_eq,?_⟩
  rcases mul_eq_zero.mp hprod with h|h
  . left;exact (bwT_strictMono hm).injective (sub_eq_zero.mp h)
  . right;exact (bwT_strictMono hm).injective (sub_eq_zero.mp h)
set_option maxHeartbeats 600000 in
lemma bw_hd {n:ℕ} (hn:6≤ n):hasDrawing (bw n):=by
  let m:ℕ:=n - 2
  have hm:4≤ m:=by omega
  let f:Fin n→ Plane:=fun v =>
    if v.1=0 then mP 0 2
    else if v.1=1 then mP 0 (3 / 4+bwEps m)
    else mP (bwT m (v.1 - 2)) (1 - (bwT m (v.1 - 2)) ^ 2)
  have hfeq:∀ v:Fin n,2≤ v.1→ f v=mP (bwT m (v.1 - 2)) (1 - (bwT m (v.1 - 2)) ^ 2):=by
    intro v hv;simp [f,show v.1≠0 by omega,show v.1≠1 by omega]
  have heps:=bwEps_bounds hm
  have hf_inj:Function.Injective f:=by
    intro u v huv
    by_cases hu0:u.1=0<;>by_cases hv0:v.1=0
    . exact Fin.ext (hu0.trans hv0.symm)
    . exfalso;simp only [f,hu0,hv0,↓reduceIte] at huv
      split_ifs at huv
      . have:=(mkPt_inj huv).2;linarith
      . have:=(mkPt_inj huv).2;nlinarith [sq_nonneg (bwT m (v.1 - 2))]
    . exfalso;simp only [f,hu0,hv0,↓reduceIte] at huv
      split_ifs at huv
      . have:=(mkPt_inj huv).2;linarith
      . have:=(mkPt_inj huv).2;nlinarith [sq_nonneg (bwT m (u.1 - 2))]
    . by_cases hu1:u.1=1<;>by_cases hv1:v.1=1
      . exact Fin.ext (hu1.trans hv1.symm)
      . exfalso
        rw [show f u=mP 0 (3 / 4+bwEps m) by simp [f,hu0,hu1],hfeq v (by omega)] at huv
        have hxy:=mkPt_inj huv
        have hsq:(bwT m (v.1 - 2)) ^ 2=0:=by rw [← hxy.1];ring
        linarith
      . exfalso
        rw [hfeq u (by omega),show f v=mP 0 (3 / 4+bwEps m) by simp [f,hv0,hv1]] at huv
        have hxy:=mkPt_inj huv
        have hsq:(bwT m (u.1 - 2)) ^ 2=0:=by rw [hxy.1];ring
        linarith
      . rw [hfeq u (by omega),hfeq v (by omega)] at huv
        have htk:=(bwT_strictMono hm).injective (mkPt_inj huv).1;exact Fin.ext (by omega)
  refine ⟨f,hf_inj,?_,?_⟩
  ·
    intro u v huv w hw
    have haux:∀ a b:Fin n,(bw n).Adj a b→ a.1 < b.1 →
        ∀ c:Fin n,f c∈segment ℝ (f a) (f b)→ c=a∨c=b:=by
      intro a b hab hlt c hc
      by_cases ha0:a.1=0
      . have hb2:2≤ b.1:=by rcases hab.2 with ⟨_,h⟩|⟨h,_⟩|⟨h,_,_⟩<;>omega
        rw [show f a=mP 0 2 by simp [f,ha0],hfeq b hb2] at hc
        have hpar:=bw_seg0_parab (bwT_range hm (by omega:b.1 - 2 < m)) hc
        by_cases hc0:c.1=0
        . left;exact Fin.ext (hc0.trans ha0.symm)
        . by_cases hc1:c.1=1
          . exfalso
            rw [show f c=mP 0 (3 / 4+bwEps m) by simp [f,hc0,hc1],mP0,mP1] at hpar
            linarith
          . have hc2:2≤ c.1:=by omega
            rw [hfeq c hc2] at hpar
            have heq:1 - (mP (bwT m (c.1 - 2)) (1 - bwT m (c.1 - 2) ^ 2) 0) ^ 2 =
                mP (bwT m (c.1 - 2)) (1 - bwT m (c.1 - 2) ^ 2) 1:=by
              simp [mP0,mP1]
            right;exact hf_inj (by rw [hfeq c hc2,hfeq b hb2];exact hpar.2 heq)
      . by_cases ha1:a.1=1
        . have hb2:2≤ b.1:=by rcases hab.2 with ⟨_,h⟩|⟨h,_⟩|⟨h,_,_⟩<;>omega
          rw [show f a=mP 0 (3 / 4+bwEps m) by simp [f,ha0,ha1],hfeq b hb2] at hc
          have hpar:=bw_seg1_parab hm (by omega:b.1 - 2 < m) hc
          by_cases hc0:c.1=0
          . exfalso
            rw [show f c=mP 0 2 by simp [f,hc0],mP0,mP1] at hpar
            linarith
          . by_cases hc1:c.1=1
            . left;exact Fin.ext (hc1.trans ha1.symm)
            . have hc2:2≤ c.1:=by omega
              rw [hfeq c hc2] at hpar
              have heq:mP (bwT m (c.1 - 2)) (1 - bwT m (c.1 - 2) ^ 2) 1 =
                  1 - (mP (bwT m (c.1 - 2)) (1 - bwT m (c.1 - 2) ^ 2) 0) ^ 2:=by
                simp [mP0,mP1]
              right;exact hf_inj (by rw [hfeq c hc2,hfeq b hb2];exact hpar.2.1 heq)
        . have ha2:2≤ a.1:=by omega
          have hb2:2≤ b.1:=by omega
          rw [hfeq a ha2,hfeq b hb2] at hc;have hpar:=bw_chord_parab (bwT_strictMono hm (by omega:a.1 - 2 < b.1 - 2)) hc
          by_cases hc0:c.1=0
          . exfalso
            rw [show f c=mP 0 2 by simp [f,hc0],mP0,mP1] at hpar
            linarith
          . by_cases hc1:c.1=1
            . exfalso
              rw [show f c=mP 0 (3 / 4+bwEps m) by simp [f,hc0,hc1],mP0,mP1] at hpar
              rcases hab.2 with ⟨h,_⟩|⟨_,h⟩|⟨_,_,hcase⟩
              . omega
              . omega
              . rcases hcase with h|h|⟨h1,h2⟩|⟨h1,h2⟩
                . have hca:=bw_chord_above_1 hm (show a.1 - 2+1 < m by omega)
                  rw [show b.1 - 2=a.1 - 2+1 by omega] at hpar;linarith
                . omega
                . rw [show a.1 - 2=0 by omega,show b.1 - 2=m - 1 by omega,bwT_zero,bwT_last hm] at hpar;linarith
                . omega
            . have hc2:2≤ c.1:=by omega
              rw [hfeq c hc2] at hpar
              have heq:mP (bwT m (c.1 - 2)) (1 - bwT m (c.1 - 2) ^ 2) 1 =
                  1 - (mP (bwT m (c.1 - 2)) (1 - bwT m (c.1 - 2) ^ 2) 0) ^ 2:=by
                simp [mP0,mP1]
              rcases hpar.2.2.2.2 heq with hfa|hfb
              . left;exact hf_inj (by rw [hfeq c hc2,hfeq a ha2];exact hfa)
              . right;exact hf_inj (by rw [hfeq c hc2,hfeq b hb2];exact hfb)
    by_cases hlt:u.1 < v.1
    . exact haux u v huv hlt w hw
    . have hgt:v.1 < u.1:=by have:=Fin.val_ne_of_ne huv.1;omega
      rw [segment_symm] at hw;exact (haux v u huv.symm hgt w hw).symm
  ·
    intro u v u' v' huv huv' h1 h2 h3 h4
    have haux:∀ (a b c d:Fin n),(bw n).Adj a b→ (bw n).Adj c d →
        a.1 < b.1→ c.1 < d.1 →
        a≠c→ a≠d→ b≠c→ b≠d →
        Disjoint (segment ℝ (f a) (f b)) (segment ℝ (f c) (f d)):=by
      intro a b c d hab hcd hlt1 hlt2 hac had hbc hbd;rw [Set.disjoint_left];intro p hp1 hp2
      have hvs0:∀ (x y z w:Fin n),x.1=0→ (bw n).Adj x y→ (bw n).Adj z w →
          x≠z→ x≠w→ y≠z→ y≠w→ z.1 < w.1 →
          p∈segment ℝ (f x) (f y)→ p∈segment ℝ (f z) (f w)→ False:=by
        intro x y z w hx0 hxy hzw hxz hxw hyz hyw hzw_lt hpx hpz
        have hy2:2≤ y.1:=by rcases hxy.2 with ⟨_,h⟩|⟨h,_⟩|⟨h,_,_⟩<;>omega
        rw [show f x=mP 0 2 by simp [f,hx0],hfeq y hy2] at hpx
        have hpar0:=bw_seg0_parab (bwT_range hm (by omega:y.1 - 2 < m)) hpx
        have hz_ne0:z.1≠0:=fun h=>hxz (Fin.ext (hx0.trans h.symm))
        by_cases hz1:z.1=1
        . have hw2:2≤ w.1:=by rcases hzw.2 with ⟨_,h⟩|⟨h,_⟩|⟨h,_,_⟩<;>omega
          rw [show f z=mP 0 (3 / 4+bwEps m) by simp [f,hz_ne0,hz1],hfeq w hw2] at hpz
          have hpar1:=bw_seg1_parab hm (by omega:w.1 - 2 < m) hpz;have heq:1 - (p 0) ^ 2=p 1:=le_antisymm hpar0.1 hpar1.1;exact hyw (hf_inj (by rw [hfeq y hy2,hfeq w hw2];exact (hpar0.2 heq).symm.trans (hpar1.2.1 heq.symm)))
        . have hz2:2≤ z.1:=by omega
          have hw2:2≤ w.1:=by omega
          rw [hfeq z hz2,hfeq w hw2] at hpz;have hparC:=bw_chord_parab (bwT_strictMono hm (by omega:z.1 - 2 < w.1 - 2)) hpz;have heq:1 - (p 0) ^ 2=p 1:=le_antisymm hpar0.1 hparC.2.2.2.1;rcases hparC.2.2.2.2 heq.symm with hpz'|hpw'
          . exact hyz (hf_inj (by rw [hfeq y hy2,hfeq z hz2];exact (hpar0.2 heq).symm.trans hpz'))
          . exact hyw (hf_inj (by rw [hfeq y hy2,hfeq w hw2];exact (hpar0.2 heq).symm.trans hpw'))
      by_cases ha0:a.1=0
      . exact hvs0 a b c d ha0 hab hcd hac had hbc hbd hlt2 hp1 hp2
      . by_cases hc0:c.1=0
        . exact hvs0 c d a b hc0 hcd hab hac.symm hbc.symm had.symm hbd.symm hlt1 hp2 hp1
        . have hvs1:∀ (k x y:Fin n),2≤ k.1→ 2≤ x.1→ x.1 < y.1 →
              (bw n).Adj x y→ k≠x→ k≠y →
              p∈segment ℝ (mP 0 (3 / 4+bwEps m)) (f k) →
              p∈segment ℝ (f x) (f y)→ False:=by
            intro k x y hk2 hx2 hxy hxy_adj hkx hky hpk hpx
            have hy2:2≤ y.1:=by omega
            rw [hfeq k hk2] at hpk;rw [hfeq x hx2,hfeq y hy2] at hpx;have hparC:=bw_chord_parab (bwT_strictMono hm (by omega:x.1 - 2 < y.1 - 2)) hpx;rcases hxy_adj.2 with ⟨h,_⟩|⟨_,h⟩|⟨_,_,hcase⟩
            . omega
            . omega
            . rcases hcase with h|h|⟨h1',h2'⟩|⟨h1',h2'⟩
              . have hbelow:=bw_seg1_below_chord hm (by omega:k.1 - 2 < m) (by omega:x.1 - 2+1 < m) hpk
                rw [show y.1 - 2=x.1 - 2+1 by omega] at hparC
                rcases (hbelow.2 hparC.2.2.1).2 with h1''|h2''
                . exact hkx (Fin.ext (by omega))
                . exact hky (Fin.ext (by omega))
              . omega
              . rw [show x.1 - 2=0 by omega,show y.1 - 2=m - 1 by omega,bwT_zero,bwT_last hm] at hparC
                have hp1_eq:p 1=3 / 4:=by linarith [hparC.2.2.1]
                have hpar1:=bw_seg1_parab hm (by omega:k.1 - 2 < m) hpk;rcases (hpar1.2.2.2 hp1_eq).2 with hk0|hkm
                . exact hkx (Fin.ext (by omega))
                . exact hky (Fin.ext (by omega))
              . omega
          by_cases ha1:a.1=1
          . have hb2:2≤ b.1:=by rcases hab.2 with ⟨_,h⟩|⟨h,_⟩|⟨h,_,_⟩<;>omega
            have hc2:2≤ c.1:=by
              have:c.1≠1:=fun h=>hac (Fin.ext (ha1.trans h.symm))
              omega
            rw [show f a=mP 0 (3 / 4+bwEps m) by simp [f,ha0,ha1]] at hp1
            exact hvs1 b c d hb2 hc2 hlt2 hcd hbc hbd hp1 hp2
          . by_cases hc1:c.1=1
            . have hd2:2≤ d.1:=by rcases hcd.2 with ⟨_,h⟩|⟨h,_⟩|⟨h,_,_⟩<;>omega
              rw [show f c=mP 0 (3 / 4+bwEps m) by simp [f,hc0,hc1]] at hp2
              exact hvs1 d a b hd2 (by omega) hlt1 hab had.symm hbd.symm hp2 hp1
            . have ha2:2≤ a.1:=by omega
              have hb2:2≤ b.1:=by omega
              have hc2:2≤ c.1:=by omega
              have hd2:2≤ d.1:=by omega
              rw [hfeq a ha2,hfeq b hb2] at hp1;rw [hfeq c hc2,hfeq d hd2] at hp2;have hC1:=bw_chord_parab (bwT_strictMono hm (by omega:a.1 - 2 < b.1 - 2)) hp1;have hC2:=bw_chord_parab (bwT_strictMono hm (by omega:c.1 - 2 < d.1 - 2)) hp2
              have hshort_or_bot:∀ (x y:Fin n),2≤ x.1→ x.1 < y.1→ (bw n).Adj x y →
                  y.1=x.1+1∨(x.1=2∧y.1=n - 1):=by
                intro x y hx hlt hxy;rcases hxy.2 with ⟨h,_⟩|⟨_,h⟩|⟨_,_,hcase⟩
                . omega
                . omega
                . rcases hcase with h|h|⟨h1',h2'⟩|⟨h1',h2'⟩
                  . exact Or.inl h.symm
                  . omega
                  . exact Or.inr ⟨h1',h2'⟩
                  . omega
              rcases hshort_or_bot a b ha2 hlt1 hab with hab_s|⟨ha_2,hb_n⟩ <;>
                rcases hshort_or_bot c d hc2 hlt2 hcd with hcd_s|⟨hc_2,hd_n⟩
              . have hdisj_idx:b.1 < c.1∨d.1 < a.1:=by
                  have:=Fin.val_ne_of_ne hac;have:=Fin.val_ne_of_ne had
                  have:=Fin.val_ne_of_ne hbc;have:=Fin.val_ne_of_ne hbd;omega
                rcases hdisj_idx with hbc_lt|hda_lt
                . have:=bwT_strictMono hm (by omega:b.1 - 2 < c.1 - 2);linarith [hC1.2.1,hC2.1]
                . have:=bwT_strictMono hm (by omega:d.1 - 2 < a.1 - 2);linarith [hC2.2.1,hC1.1]
              . rw [show c.1 - 2=0 by omega,show d.1 - 2=m - 1 by omega,bwT_zero,bwT_last hm] at hC2
                have hp1_eq:p 1=3 / 4:=by linarith [hC2.2.1]
                obtain ⟨s,hs0,hs1,_,hy1⟩:=mSc hp1;simp only [mP1] at hy1
                have:=a.2;have:=b.2;have:=c.2;have:=d.2
                have:=Fin.val_ne_of_ne hac;have:=Fin.val_ne_of_ne had
                have:=Fin.val_ne_of_ne hbc;have:=Fin.val_ne_of_ne hbd
                have hya:3 / 4 < 1 - (bwT m (a.1 - 2)) ^ 2:=by have h1':=bwT_interior_sq (k:=a.1 - 2) hm (by omega) (by omega);have h2':=bwT_one_range hm;nlinarith
                have hyb:3 / 4 < 1 - (bwT m (b.1 - 2)) ^ 2:=by have h1':=bwT_interior_sq (k:=b.1 - 2) hm (by omega) (by omega);have h2':=bwT_one_range hm;nlinarith
                have hgt:3 / 4 < p 1:=by
                  rw [hy1]
                  have h1':0≤ (1 - s)*(1 - bwT m (a.1 - 2) ^ 2 - 3 / 4) :=
                    mul_nonneg (by linarith) (by linarith)
                  have h2':0≤ s*(1 - bwT m (b.1 - 2) ^ 2 - 3 / 4) :=
                    mul_nonneg hs0 (by linarith)
                  by_cases hs0':s=0
                  . rw [hs0'];linarith
                  . have hpos:0 < s*(1 - bwT m (b.1 - 2) ^ 2 - 3 / 4) :=
                      mul_pos (lt_of_le_of_ne hs0 (Ne.symm hs0')) (by linarith)
                    linarith
                linarith
              . rw [show a.1 - 2=0 by omega,show b.1 - 2=m - 1 by omega,bwT_zero,bwT_last hm] at hC1
                have hp1_eq:p 1=3 / 4:=by linarith [hC1.2.1]
                obtain ⟨s,hs0,hs1,_,hy2⟩:=mSc hp2;simp only [mP1] at hy2
                have:=a.2;have:=b.2;have:=c.2;have:=d.2
                have:=Fin.val_ne_of_ne hac;have:=Fin.val_ne_of_ne hbc
                have:=Fin.val_ne_of_ne had;have:=Fin.val_ne_of_ne hbd
                have hyc:3 / 4 < 1 - (bwT m (c.1 - 2)) ^ 2:=by have h1':=bwT_interior_sq (k:=c.1 - 2) hm (by omega) (by omega);have h2':=bwT_one_range hm;nlinarith
                have hyd:3 / 4 < 1 - (bwT m (d.1 - 2)) ^ 2:=by have h1':=bwT_interior_sq (k:=d.1 - 2) hm (by omega) (by omega);have h2':=bwT_one_range hm;nlinarith
                have hgt:3 / 4 < p 1:=by
                  rw [hy2]
                  have h1':0≤ (1 - s)*(1 - bwT m (c.1 - 2) ^ 2 - 3 / 4) :=
                    mul_nonneg (by linarith) (by linarith)
                  by_cases hs0':s=0
                  . rw [hs0'];linarith
                  . have hpos:0 < s*(1 - bwT m (d.1 - 2) ^ 2 - 3 / 4) :=
                      mul_pos (lt_of_le_of_ne hs0 (Ne.symm hs0')) (by linarith)
                    linarith
                linarith
              . exact hac (Fin.ext (ha_2.trans hc_2.symm))
    by_cases hlt1:u.1 < v.1<;>by_cases hlt2:u'.1 < v'.1
    . exact haux u v u' v' huv huv' hlt1 hlt2 h1 h2 h3 h4
    . rw [segment_symm ℝ (f u') (f v')]
      exact haux u v v' u' huv huv'.symm hlt1 (by have:=Fin.val_ne_of_ne huv'.1;omega) h2 h1 h4 h3
    . rw [segment_symm ℝ (f u) (f v)]
      exact haux v u u' v' huv.symm huv' (by have:=Fin.val_ne_of_ne huv.1;omega) hlt2 h3 h4 h1 h2
    . rw [segment_symm ℝ (f u) (f v),segment_symm ℝ (f u') (f v')]
      exact haux v u v' u' huv.symm huv'.symm
        (by have:=Fin.val_ne_of_ne huv.1;omega) (by have:=Fin.val_ne_of_ne huv'.1;omega) h4 h3 h2 h1
lemma bw_adm {n:ℕ} (hn:6≤ n):admissible (bw n) :=
  ⟨by omega,bw_hd hn,bw_cn hn,bw_ce hn,bw_4c hn⟩
lemma jac3 (k:ℕ) :
    (3*jacobsthal k:ℤ)=(2:ℤ) ^ k - (-1:ℤ) ^ k:=by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0=>simp [jacobsthal]
    | 1=>simp [jacobsthal]
    | k+2 =>
      rw [jacobsthal];have h1:=ih (k+1) (by omega);have h2:=ih k (by omega)
      push_cast
      have hpow1:(2:ℤ) ^ (k+2)=2*(2:ℤ) ^ (k+1):=by ring
      have hpow2:(2:ℤ) ^ (k+1)=2*(2:ℤ) ^ k:=by ring
      have hneg1:(-1:ℤ) ^ (k+2)=(-1:ℤ) ^ k:=by ring
      have hneg2:(-1:ℤ) ^ (k+1)=-((-1:ℤ) ^ k):=by ring
      linarith
abbrev Path3A (k:ℕ) (hk:1≤ k):Type :=
  {g:Fin (k+1)→ Fin 3 //
    g ⟨0,by omega⟩=0∧g ⟨1,by omega⟩=1 ∧(∀ i:ℕ,(hi:i+1 < k+1)→ g ⟨i,by omega⟩≠g ⟨i+1,hi⟩) ∧g ⟨k,by omega⟩=0}
abbrev Path3B (k:ℕ) (hk:1≤ k):Type :=
  {g:Fin (k+1)→ Fin 3 //
    g ⟨0,by omega⟩=0∧g ⟨1,by omega⟩=1 ∧(∀ i:ℕ,(hi:i+1 < k+1)→ g ⟨i,by omega⟩≠g ⟨i+1,hi⟩) ∧g ⟨k,by omega⟩≠0}
lemma cp3 (k:ℕ) (hk:1≤ k) :
    Nat.card (Path3A k hk)=jacobsthal (k - 1) ∧Nat.card (Path3B k hk)=jacobsthal k:=by
  classical
  induction k with
  | zero=>omega
  | succ k ih =>
    by_cases hk0:k=0
    . subst hk0
      constructor
      . rw [show jacobsthal (0+1 - 1)=0 from rfl,Nat.card_eq_fintype_card,Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨g,_,h1,_,hlast⟩=>absurd (hlast.symm.trans h1) (by decide)⟩
      . have huniq:Unique (Path3B 1 hk):={
          default:=⟨![0,1],rfl,rfl,fun i hi=>by
            have:i=0:=by omega
            subst this;simp,by simp⟩
          uniq:=by
            rintro ⟨g,h0,h1,_,_⟩;apply Subtype.ext;funext i
            match i with
            | ⟨0,_⟩=>exact h0
            | ⟨1,_⟩=>exact h1 }
        rw [Nat.card_unique];rfl
    . have hk1:1≤ k:=by omega
      obtain ⟨ihA,ihB⟩:=ih hk1
      have hA:Nat.card (Path3A (k+1) hk)=jacobsthal k:=by
        rw [← ihB]
        refine Nat.card_congr {
          toFun:=fun g=>⟨fun i=>g.1 ⟨i.1,by omega⟩,g.2.1,g.2.2.1,fun i hi=>g.2.2.2.1 i (by omega),by have:=g.2.2.2.1 k (by omega);rw [g.2.2.2.2] at this;exact this⟩
          invFun:=fun g=>⟨fun i=>if h:i.1 < k+1 then g.1 ⟨i.1,h⟩ else 0,by simpa [show 0 < k+1 by omega] using g.2.1,by simpa [show 1 < k+1 by omega] using g.2.2.1,by
              intro i hi
              by_cases hik:i+1 < k+1
              . simp [show i < k+1 by omega,hik,g.2.2.2.1 i hik]
              . have hik_eq:i=k:=by omega
                subst i
                simp [show k < k+1 by omega,g.2.2.2.2]
            ,by simp⟩
          left_inv:=by
            rintro ⟨g,h0,h1,hadj,hlast⟩;apply Subtype.ext;funext i;have hilt:=i.2
            by_cases hi:i.1 < k+1
            . simp [hi]
            . have hi_eq:i=⟨k+1,by omega⟩:=Fin.ext (show i.1=k+1 by omega)
              simp [hi,hi_eq,hlast]
          right_inv:=by
            rintro ⟨g,_,_,_,_⟩
            apply Subtype.ext;funext i;simp [i.2] }
      have hB:Nat.card (Path3B (k+1) hk)=jacobsthal (k+1):=by
        let ext1 (c:Fin 3):Fin 3:=if c=1 then 2 else 1
        have hext1_ne:∀ c:Fin 3,c≠0→ c≠ext1 c∧ext1 c≠0:=by intro c hc;fin_cases c<;>simp_all [ext1]
        have hext1_uniq:∀ c d:Fin 3,c≠0→ d≠0→ c≠d→ d=ext1 c:=by intro c d hc hd hcd;fin_cases c<;>fin_cases d<;>simp_all [ext1]
        have heq:Path3B (k+1) hk≃Path3B k hk1⊕(Path3A k hk1×Bool):={
          toFun:=fun g =>
            if h:g.1 ⟨k,by omega⟩=0 then
              Sum.inr (⟨fun i=>g.1 ⟨i.1,by omega⟩,g.2.1,g.2.2.1,fun i hi=>g.2.2.2.1 i (by omega),h⟩,decide (g.1 ⟨k+1,by omega⟩=1))
            else
              Sum.inl ⟨fun i=>g.1 ⟨i.1,by omega⟩,g.2.1,g.2.2.1,fun i hi=>g.2.2.2.1 i (by omega),h⟩
          invFun:=fun s=>match s with
            | Sum.inl g =>
              ⟨fun i=>if h:i.1 < k+1 then g.1 ⟨i.1,h⟩ else ext1 (g.1 ⟨k,by omega⟩),by simpa [show 0 < k+1 by omega] using g.2.1,by simpa [show 1 < k+1 by omega] using g.2.2.1,by
                 intro i hi
                 by_cases hik:i+1 < k+1
                 . simp [show i < k+1 by omega,hik,g.2.2.2.1 i hik]
                 . have hik_eq:i=k:=by omega
                   subst i
                   simp only [show k < k+1 by omega,↓reduceDIte,lt_irrefl]
                   exact (hext1_ne _ g.2.2.2.2).1
               ,by simp only [lt_irrefl,↓reduceDIte];exact (hext1_ne _ g.2.2.2.2).2⟩
            | Sum.inr (g,b) =>
              ⟨fun i=>if h:i.1 < k+1 then g.1 ⟨i.1,h⟩ else if b then 1 else 2,by simpa [show 0 < k+1 by omega] using g.2.1,by simpa [show 1 < k+1 by omega] using g.2.2.1,by
                 intro i hi
                 by_cases hik:i+1 < k+1
                 . simp [show i < k+1 by omega,hik,g.2.2.2.1 i hik]
                 . have hik_eq:i=k:=by omega
                   subst i
                   simp only [show k < k+1 by omega,↓reduceDIte,lt_irrefl,g.2.2.2.2]
                   cases b<;>simp
               ,by simp only [lt_irrefl,↓reduceDIte];cases b<;>simp⟩
          left_inv:=by
            rintro ⟨g,h0,h1,hadj,hlast⟩
            by_cases h:g ⟨k,by omega⟩=0
            . simp only [h,↓reduceDIte]
              apply Subtype.ext;funext i;have hilt:=i.2
              by_cases hi:i.1 < k+1
              . simp [hi]
              . have hi_eq:i=⟨k+1,by omega⟩:=Fin.ext (show i.1=k+1 by omega)
                rw [hi_eq];simp only [lt_irrefl,↓reduceDIte]
                have h12:g ⟨k+1,by omega⟩=1∨g ⟨k+1,by omega⟩=2:=by
                  have hlt:=(g ⟨k+1,by omega⟩).2;have hne:=Fin.val_ne_of_ne hlast;rcases (by omega:(g ⟨k+1,by omega⟩).1=1∨(g ⟨k+1,by omega⟩).1=2) with h1'|h2'
                  . exact Or.inl (Fin.ext h1')
                  . exact Or.inr (Fin.ext h2')
                rcases h12 with h1'|h2'
                . simp [h1']
                . simp [h2']
            . simp only [h,↓reduceDIte]
              apply Subtype.ext;funext i;have hilt:=i.2
              by_cases hi:i.1 < k+1
              . simp [hi]
              . have hi_eq:i=⟨k+1,by omega⟩:=Fin.ext (show i.1=k+1 by omega)
                rw [hi_eq];simp only [lt_irrefl,↓reduceDIte];exact (hext1_uniq _ _ h hlast (hadj k (by omega))).symm
          right_inv:=by
            intro s;rcases s with ⟨g,h0,h1,hadj,hgk⟩|⟨⟨g,h0,h1,hadj,hgk⟩,b⟩
            . simp only [show k < k+1 by omega,↓reduceDIte,hgk]
              congr 1;apply Subtype.ext;funext i;simp [i.2]
            . simp only [show k < k+1 by omega,↓reduceDIte,hgk,lt_irrefl]
              congr 1;apply Prod.ext
              . apply Subtype.ext;funext i;simp [i.2]
              . cases b<;>simp }
        rw [Nat.card_congr heq,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,ihA,ihB]
        have hk2:k+1=(k - 1)+2:=by omega
        conv_rhs=>rw [hk2,jacobsthal]
        rw [show k - 1+1=k by omega];ring
      exact ⟨hA,hB⟩
def fin3Third (a b:Fin 3):Fin 3 :=
  if a=0 then (if b=1 then 2 else 1)
  else if a=1 then (if b=0 then 2 else 0)
  else (if b=0 then 1 else 0)
lemma fin3Third_comm (a b:Fin 3):fin3Third a b=fin3Third b a:=by
  fin_cases a<;>fin_cases b<;>rfl
lemma fin3Third_iff (a b c:Fin 3) (hab:a≠b) :
    (c≠a∧c≠b)↔ c=fin3Third a b:=by
  fin_cases a<;>fin_cases b<;>fin_cases c<;>simp_all [fin3Third]
lemma fin3Third_step (a b x:Fin 3) (hab:a≠b) (h1:x≠a) (h2:x≠fin3Third a b) :
    x=b:=by
  fin_cases a<;>fin_cases b<;>fin_cases x<;>simp_all [fin3Third]
lemma bw_cc {n:ℕ} (hn:6≤ n) :
    Nat.card (Quotient (colorRel (bw n)))=jacobsthal (n - 3)+if Even n then 1 else 0:=by
  classical
  let m:=n - 2
  have hm:4≤ m:=by omega
  let e02:(bw n).edgeSet:=⟨s(⟨0,by omega⟩,⟨2,by omega⟩),⟨by simp [Fin.ext_iff],Or.inl ⟨by simp,le_rfl⟩⟩⟩
  let e03:(bw n).edgeSet:=⟨s(⟨0,by omega⟩,⟨3,by omega⟩),⟨by simp [Fin.ext_iff],Or.inl ⟨by simp,by dsimp;omega⟩⟩⟩
  let e23:(bw n).edgeSet:=⟨s(⟨2,by omega⟩,⟨3,by omega⟩),⟨by simp [Fin.ext_iff],Or.inr (Or.inr ⟨le_rfl,by dsimp;omega,Or.inl rfl⟩)⟩⟩
  let Norm:={c:{c // rainbow (bw n) c} // c.1 e02=0∧c.1 e03=1∧c.1 e23=2}
  have hq_equiv:Quotient (colorRel (bw n))≃Norm:=by
    have hbij:Function.Bijective (fun c:Norm=>Quotient.mk (colorRel (bw n)) c.1):=by
      constructor
      . intro c1 c2 hEq
        obtain ⟨σ,hσ⟩:=Quotient.exact hEq;have h0 : σ 0=0:=(congrArg σ c1.2.1.symm).trans ((hσ e02).trans c2.2.1);have h1 : σ 1=1:=(congrArg σ c1.2.2.1.symm).trans ((hσ e03).trans c2.2.2.1);have h2 : σ 2=2:=(congrArg σ c1.2.2.2.symm).trans ((hσ e23).trans c2.2.2.2)
        have hσid:∀ x:Fin 3,σ x=x:=fun x=>by fin_cases x<;>assumption
        apply Subtype.ext;apply Subtype.ext;ext e;rw [← hσ e,hσid]
      . intro q
        induction q using Quotient.ind with|_ c =>
        have h02:(bw n).Adj ⟨0,by omega⟩ ⟨2,by omega⟩:=e02.2;have h23:(bw n).Adj ⟨2,by omega⟩ ⟨3,by omega⟩:=e23.2;have h30:(bw n).Adj ⟨3,by omega⟩ ⟨0,by omega⟩:=(show (bw n).Adj ⟨0,by omega⟩ ⟨3,by omega⟩ from e03.2).symm;have htri:=c.2 ⟨0,by omega⟩ ⟨2,by omega⟩ ⟨3,by omega⟩ h02 h23 h30;have hs02:(⟨s(⟨0,by omega⟩,⟨2,by omega⟩),h02⟩:(bw n).edgeSet)=e02:=rfl
        have hs23:(⟨s(⟨2,by omega⟩,⟨3,by omega⟩),h23⟩:(bw n).edgeSet)=e23:=rfl;have hs30:(⟨s(⟨3,by omega⟩,⟨0,by omega⟩),h30⟩:(bw n).edgeSet)=e03:=Subtype.ext Sym2.eq_swap;rw [hs02,hs23,hs30] at htri;let f:=permOf3 (a:=c.1 e02) (b:=c.1 e03) (c:=c.1 e23) htri.2.2.symm htri.2.1.symm htri.1.symm;let σ:=f.symm
        have hσc:rainbow (bw n) (fun e=>σ (c.1 e)):=by
          intro u v w huv hvw hwu;have h:=c.2 u v w huv hvw hwu
          exact ⟨fun heq=>h.1 (σ.injective heq),fun heq=>h.2.1 (σ.injective heq),fun heq=>h.2.2 (σ.injective heq)⟩
        refine ⟨⟨⟨fun e=>σ (c.1 e),hσc⟩,?_,?_,?_⟩,Quotient.sound ⟨f,fun e=>by simp [σ]⟩⟩
        . show f.symm (f 0)=0;simp
        . show f.symm (f 1)=1;simp
        . show f.symm (f 2)=2;simp
    exact (Equiv.ofBijective _ hbij).symm
  rw [Nat.card_congr hq_equiv]
  let ep0 (k:Fin m):(bw n).edgeSet :=
    ⟨s(⟨0,by omega⟩,⟨k.1+2,by omega⟩),⟨by simp [Fin.ext_iff],Or.inl ⟨by simp,by dsimp;omega⟩⟩⟩
  let ep1 (k:Fin m):(bw n).edgeSet :=
    ⟨s(⟨1,by omega⟩,⟨k.1+2,by omega⟩),⟨by simp [Fin.ext_iff],Or.inl ⟨by simp,by dsimp;omega⟩⟩⟩
  let ecyc (k:ℕ) (hk:k+1 < m):(bw n).edgeSet :=
    ⟨s(⟨k+2,by omega⟩,⟨k+3,by omega⟩),⟨by simp [Fin.ext_iff],Or.inr (Or.inr ⟨by dsimp;omega,by dsimp;omega,Or.inl (by dsimp)⟩)⟩⟩
  let ewrap:(bw n).edgeSet :=
    ⟨s(⟨m+1,by omega⟩,⟨2,by omega⟩),⟨by simp [Fin.ext_iff];omega,Or.inr (Or.inr ⟨by dsimp;omega,by dsimp;omega,Or.inr (Or.inr (Or.inr ⟨by dsimp;omega,rfl⟩))⟩)⟩⟩
  have hnorm_g:∀ c:Norm,c.1.1 (ep0 ⟨0,by omega⟩)=0∧c.1.1 (ep0 ⟨1,by omega⟩)=1 ∧(∀ i:ℕ,(hi:i+1 < m)→ c.1.1 (ep0 ⟨i,by omega⟩)≠c.1.1 (ep0 ⟨i+1,hi⟩) ∧c.1.1 (ecyc i hi)=fin3Third (c.1.1 (ep0 ⟨i,by omega⟩)) (c.1.1 (ep0 ⟨i+1,hi⟩))) ∧(c.1.1 (ep0 ⟨m - 1,by omega⟩)≠0∧c.1.1 ewrap=fin3Third (c.1.1 (ep0 ⟨m - 1,by omega⟩)) 0):=by
    intro c
    refine ⟨c.2.1,c.2.2.1,?_,?_⟩
    . intro i hi
      have h1:(bw n).Adj ⟨0,by omega⟩ ⟨i+2,by omega⟩:=(ep0 ⟨i,by omega⟩).2;have h2:(bw n).Adj ⟨i+2,by omega⟩ ⟨i+3,by omega⟩:=(ecyc i hi).2
      have h3:(bw n).Adj ⟨i+3,by omega⟩ ⟨0,by omega⟩ :=
        (show (bw n).Adj ⟨0,by omega⟩ ⟨i+3,by omega⟩ from (ep0 ⟨i+1,hi⟩).2).symm
      have htri:=c.1.2 ⟨0,by omega⟩ ⟨i+2,by omega⟩ ⟨i+3,by omega⟩ h1 h2 h3
      have hsym:(⟨s(⟨i+3,by omega⟩,⟨0,by omega⟩),h3⟩:(bw n).edgeSet) =
          ep0 ⟨i+1,hi⟩:=Subtype.ext Sym2.eq_swap
      rw [hsym] at htri;have hne:c.1.1 (ep0 ⟨i,by omega⟩)≠c.1.1 (ep0 ⟨i+1,hi⟩):=htri.2.2.symm;exact ⟨hne,(fin3Third_iff _ _ _ hne).mp ⟨htri.1.symm,htri.2.1⟩⟩
    . have h1:(bw n).Adj ⟨0,by omega⟩ ⟨m+1,by omega⟩:=by
        simpa [show m - 1+2=m+1 by omega] using (show (bw n).Adj ⟨0,by omega⟩ ⟨m - 1+2,by omega⟩ from (ep0 ⟨m - 1,by omega⟩).2)
      have h2:(bw n).Adj ⟨m+1,by omega⟩ ⟨2,by omega⟩:=ewrap.2
      have h3:(bw n).Adj ⟨2,by omega⟩ ⟨0,by omega⟩ :=
        (show (bw n).Adj ⟨0,by omega⟩ ⟨2,by omega⟩ from (ep0 ⟨0,by omega⟩).2).symm
      have htri:=c.1.2 ⟨0,by omega⟩ ⟨m+1,by omega⟩ ⟨2,by omega⟩ h1 h2 h3
      have hsym:(⟨s(⟨2,by omega⟩,⟨0,by omega⟩),h3⟩:(bw n).edgeSet) =
          ep0 ⟨0,by omega⟩:=Subtype.ext Sym2.eq_swap
      have hsub1:(⟨s(⟨0,by omega⟩,⟨m+1,by omega⟩),h1⟩:(bw n).edgeSet) =
          ep0 ⟨m - 1,by omega⟩:=Subtype.ext (by simp [ep0];omega)
      rw [hsym,hsub1] at htri;have h0:c.1.1 (ep0 ⟨0,by omega⟩)=0:=c.2.1;rw [h0] at htri;have hne:c.1.1 (ep0 ⟨m - 1,by omega⟩)≠0:=htri.2.2.symm;exact ⟨hne,(fin3Third_iff _ _ _ hne).mp ⟨htri.1.symm,htri.2.1⟩⟩
  have hnorm_p1:∀ c:Norm,(c.1.1 (ep1 ⟨0,by omega⟩)=0→ ∀ k:Fin m,c.1.1 (ep1 k)=c.1.1 (ep0 k)) ∧(c.1.1 (ep1 ⟨0,by omega⟩)≠0→ Even n ∧∀ k:Fin m,c.1.1 (ep0 k)=(if Even k.1 then 0 else 1) ∧c.1.1 (ep1 k)=(if Even k.1 then 1 else 0)):=by
    intro c;have hg:=hnorm_g c
    have htri1:∀ i:ℕ,(hi:i+1 < m) →
        c.1.1 (ep1 ⟨i,by omega⟩)≠c.1.1 (ecyc i hi) ∧c.1.1 (ecyc i hi)≠c.1.1 (ep1 ⟨i+1,hi⟩) ∧c.1.1 (ep1 ⟨i+1,hi⟩)≠c.1.1 (ep1 ⟨i,by omega⟩):=by
      intro i hi;have h1:(bw n).Adj ⟨1,by omega⟩ ⟨i+2,by omega⟩:=(ep1 ⟨i,by omega⟩).2;have h2:(bw n).Adj ⟨i+2,by omega⟩ ⟨i+3,by omega⟩:=(ecyc i hi).2
      have h3:(bw n).Adj ⟨i+3,by omega⟩ ⟨1,by omega⟩ :=
        (show (bw n).Adj ⟨1,by omega⟩ ⟨i+3,by omega⟩ from (ep1 ⟨i+1,hi⟩).2).symm
      have h:=c.1.2 ⟨1,by omega⟩ ⟨i+2,by omega⟩ ⟨i+3,by omega⟩ h1 h2 h3
      have hsym:(⟨s(⟨i+3,by omega⟩,⟨1,by omega⟩),h3⟩:(bw n).edgeSet) =
          ep1 ⟨i+1,hi⟩:=Subtype.ext Sym2.eq_swap
      rwa [hsym] at h
    constructor
    . intro h0 k
      rcases k with ⟨k,hk⟩
      induction k with
      | zero=>exact h0.trans c.2.1.symm
      | succ k ih =>
        have hprev:=ih (by omega);have hstep:=htri1 k hk;have hgk:=hg.2.2.1 k hk;rw [hprev,hgk.2] at hstep;exact fin3Third_step _ _ _ hgk.1 hstep.2.2 hstep.2.1.symm
    . intro hne0
      have hstep0:=htri1 0 (by omega);have h02:c.1.1 (ecyc 0 (by omega))=2:=c.2.2.2;rw [h02] at hstep0
      have hp1_0:c.1.1 (ep1 ⟨0,by omega⟩)=1:=by have h1:=hstep0.1;exact (fin3Third_iff 0 2 _ (by decide)).mp ⟨hne0,h1⟩
      have hind:∀ k (hk:k < m),c.1.1 (ep0 ⟨k,hk⟩)=(if Even k then 0 else 1) ∧c.1.1 (ep1 ⟨k,hk⟩)=(if Even k then 1 else 0):=by
        intro k hk
        induction k with
        | zero=>exact ⟨by simpa using c.2.1,by simpa using hp1_0⟩
        | succ k ih =>
          obtain ⟨ih0,ih1⟩:=ih (by omega);have hst:=htri1 k hk;have hgk:=hg.2.2.1 k hk;rw [ih0] at hgk;rw [ih1,hgk.2] at hst
          by_cases hev:Even k
          . have hev':¬ Even (k+1):=by rw [Nat.even_add_one];exact not_not.mpr hev
            simp only [hev,↓reduceIte,hev'] at hgk hst ⊢;have hne:=hgk.1;have h1:=hst.1;have h2:=hst.2.1;have h3:=hst.2.2
            have hb:c.1.1 (ep0 ⟨k+1,hk⟩)=1:=by
              have hne2:c.1.1 (ep0 ⟨k+1,hk⟩)≠2:=fun h=>by
                rw [h] at h1;exact h1 rfl
              exact (fin3Third_iff 0 2 _ (by decide)).mp ⟨hne.symm,hne2⟩
            have hx:c.1.1 (ep1 ⟨k+1,hk⟩)=0:=by rw [hb] at h2;exact (fin3Third_iff 1 2 _ (by decide)).mp ⟨h3,h2.symm⟩
            exact ⟨hb,hx⟩
          . have hev':Even (k+1):=by rwa [Nat.even_add_one]
            simp only [hev,↓reduceIte,hev'] at hgk hst ⊢;have hne:=hgk.1;have h1:=hst.1;have h2:=hst.2.1;have h3:=hst.2.2
            have hb:c.1.1 (ep0 ⟨k+1,hk⟩)=0:=by
              have hne2:c.1.1 (ep0 ⟨k+1,hk⟩)≠2:=fun h=>by
                rw [h] at h1;exact h1 rfl
              exact (fin3Third_iff 1 2 _ (by decide)).mp ⟨hne.symm,hne2⟩
            have hx:c.1.1 (ep1 ⟨k+1,hk⟩)=1:=by rw [hb] at h2;exact (fin3Third_iff 0 2 _ (by decide)).mp ⟨h3,h2.symm⟩
            exact ⟨hb,hx⟩
      refine ⟨?_,fun k=>hind k.1 k.2⟩
      have hlast:=(hind (m - 1) (by omega)).1;have hne_last:=hg.2.2.2.1;rw [hlast] at hne_last
      have hodd:¬ Even (m - 1):=fun hev=>by simp [hev] at hne_last
      rw [Nat.even_iff] at hodd ⊢;omega
  let eC (g0 g1:Fin m→ Fin 3) (e:(bw n).edgeSet):Fin 3 :=
    Sym2.lift ⟨fun u v:Fin n =>
      if u.1=0 then g0 ⟨v.1 - 2,by omega⟩
      else if v.1=0 then g0 ⟨u.1 - 2,by omega⟩
      else if u.1=1 then g1 ⟨v.1 - 2,by omega⟩
      else if v.1=1 then g1 ⟨u.1 - 2,by omega⟩
      else fin3Third (g0 ⟨u.1 - 2,by omega⟩) (g0 ⟨v.1 - 2,by omega⟩),by
        intro u v
        by_cases hu0:u.1=0<;>by_cases hv0:v.1=0
        . simp [hu0,hv0]
        . simp [hu0,hv0]
        . simp [hu0,hv0]
        . by_cases hu1:u.1=1<;>by_cases hv1:v.1=1
          . simp [hu0,hv0,hu1,hv1]
          . simp [hu0,hv0,hu1,hv1]
          . simp [hu0,hv0,hu1,hv1]
          . simp [hu0,hv0,hu1,hv1,fin3Third_comm]⟩ e.1
  have htri_biwheel:∀ (u v w:Fin n),(bw n).Adj u v→ (bw n).Adj v w→ (bw n).Adj w u →
      (u.1 < 2∧2≤ v.1∧2≤ w.1)∨(v.1 < 2∧2≤ u.1∧2≤ w.1)∨(w.1 < 2∧2≤ u.1∧2≤ v.1):=by
    intro u v w huv hvw hwu
    have hno01:∀ a b:Fin n,(bw n).Adj a b→ ¬ (a.1 < 2∧b.1 < 2):=by intro a b hab ⟨ha,hb⟩;rcases hab.2 with ⟨_,h⟩|⟨h,_⟩|⟨h,_,_⟩<;>omega
    by_cases hu:u.1 < 2
    . exact Or.inl ⟨hu,by by_contra h;exact hno01 u v huv ⟨hu,by omega⟩,by by_contra h;exact hno01 w u hwu ⟨by omega,hu⟩⟩
    . by_cases hv:v.1 < 2
      . exact Or.inr (Or.inl ⟨hv,by omega,by by_contra h;exact hno01 v w hvw ⟨hv,by omega⟩⟩)
      . by_cases hw:w.1 < 2
        . exact Or.inr (Or.inr ⟨hw,by omega,by omega⟩)
        . exfalso
          have hcyc_ne:∀ a b:Fin n,2≤ a.1→ 2≤ b.1→ (bw n).Adj a b →
              (a.1+1=b.1∨b.1+1=a.1∨(a.1=2∧b.1=n - 1)∨(a.1=n - 1∧b.1=2)):=by
            intro a b ha hb hab;rcases hab.2 with ⟨h,_⟩|⟨_,h⟩|⟨_,_,h⟩<;>[omega;omega;exact h]
          have h1:=hcyc_ne u v (by omega) (by omega) huv;have h2:=hcyc_ne v w (by omega) (by omega) hvw;have h3:=hcyc_ne w u (by omega) (by omega) hwu
          rcases h1 with h1|h1|⟨h1a,h1b⟩|⟨h1a,h1b⟩ <;>
            rcases h2 with h2|h2|⟨h2a,h2b⟩|⟨h2a,h2b⟩ <;>
            rcases h3 with h3|h3|⟨h3a,h3b⟩|⟨h3a,h3b⟩<;>omega
  let Cyc3:=Path3B (m - 1) (by omega)
  have hm_eq:m - 1+1=m:=by omega
  let castM:Fin (m - 1+1)≃Fin m:=Fin.castOrderIso hm_eq |>.toEquiv
  let mM (g:Cyc3):Norm :=
    let g':Fin m→ Fin 3:=fun k=>g.1 (castM.symm k)
    ⟨⟨eC g' g',by
      have hcyc_adj_ne:∀ a b:Fin n,2≤ a.1→ 2≤ b.1→ (bw n).Adj a b →
          g' ⟨a.1 - 2,by omega⟩≠g' ⟨b.1 - 2,by omega⟩:=by
        intro a b ha hb hab;rcases hab.2 with ⟨h,_⟩|⟨_,h⟩|⟨_,_,h⟩
        . omega
        . omega
        . rcases h with h|h|⟨h1,h2⟩|⟨h1,h2⟩
          . have:=g.2.2.2.1 (a.1 - 2) (by omega)
            have h1':castM.symm ⟨a.1 - 2,by omega⟩=⟨a.1 - 2,by omega⟩:=Fin.ext rfl
            have h2':castM.symm ⟨b.1 - 2,by omega⟩=⟨a.1 - 2+1,by omega⟩ :=
              Fin.ext (show b.1 - 2=a.1 - 2+1 by omega)
            show g.1 (castM.symm ⟨a.1 - 2,by omega⟩)≠g.1 (castM.symm ⟨b.1 - 2,by omega⟩)
            rw [h1',h2'];exact this
          . have:=(g.2.2.2.1 (b.1 - 2) (by omega)).symm
            have h1':castM.symm ⟨a.1 - 2,by omega⟩=⟨b.1 - 2+1,by omega⟩ :=
              Fin.ext (show a.1 - 2=b.1 - 2+1 by omega)
            have h2':castM.symm ⟨b.1 - 2,by omega⟩=⟨b.1 - 2,by omega⟩:=Fin.ext rfl
            show g.1 (castM.symm ⟨a.1 - 2,by omega⟩)≠g.1 (castM.symm ⟨b.1 - 2,by omega⟩)
            rw [h1',h2'];exact this
          . have h1':castM.symm ⟨a.1 - 2,by omega⟩=⟨0,by omega⟩ :=
              Fin.ext (show a.1 - 2=0 by omega)
            have h2':castM.symm ⟨b.1 - 2,by omega⟩=⟨m - 1,by omega⟩ :=
              Fin.ext (show b.1 - 2=m - 1 by omega)
            show g.1 (castM.symm ⟨a.1 - 2,by omega⟩)≠g.1 (castM.symm ⟨b.1 - 2,by omega⟩)
            rw [h1',h2',g.2.1];exact g.2.2.2.2.symm
          . have h1':castM.symm ⟨a.1 - 2,by omega⟩=⟨m - 1,by omega⟩ :=
              Fin.ext (show a.1 - 2=m - 1 by omega)
            have h2':castM.symm ⟨b.1 - 2,by omega⟩=⟨0,by omega⟩ :=
              Fin.ext (show b.1 - 2=0 by omega)
            show g.1 (castM.symm ⟨a.1 - 2,by omega⟩)≠g.1 (castM.symm ⟨b.1 - 2,by omega⟩)
            rw [h1',h2',g.2.1];exact g.2.2.2.2
      intro u v w huv hvw hwu
      have hpair:∀ (p a b:Fin n),p.1 < 2→ 2≤ a.1→ 2≤ b.1 →
          (hpa:(bw n).Adj p a)→ (hab:(bw n).Adj a b)→ (hbp:(bw n).Adj b p) →
          eC g' g' ⟨s(p,a),hpa⟩≠eC g' g' ⟨s(a,b),hab⟩ ∧eC g' g' ⟨s(a,b),hab⟩≠eC g' g' ⟨s(b,p),hbp⟩ ∧eC g' g' ⟨s(b,p),hbp⟩≠eC g' g' ⟨s(p,a),hpa⟩:=by
        intro p a b hp ha hb hpa hab hbp;have hne:=hcyc_adj_ne a b ha hb hab
        have h1:eC g' g' ⟨s(p,a),hpa⟩=g' ⟨a.1 - 2,by omega⟩:=by
          dsimp [eC];by_cases hp0:p.1=0
          . simp [hp0]
          . simp [hp0,show a.1≠0 by omega,show p.1=1 by omega]
        have h2:eC g' g' ⟨s(b,p),hbp⟩=g' ⟨b.1 - 2,by omega⟩:=by
          dsimp [eC];by_cases hp0:p.1=0
          . simp [hp0,show b.1≠0 by omega]
          . simp [hp0,show b.1≠0 by omega,show b.1≠1 by omega,show p.1=1 by omega]
        have h3:eC g' g' ⟨s(a,b),hab⟩=fin3Third (g' ⟨a.1 - 2,by omega⟩) (g' ⟨b.1 - 2,by omega⟩):=by
          dsimp [eC];simp [show a.1≠0 by omega,show b.1≠0 by omega,show a.1≠1 by omega,show b.1≠1 by omega]
        rw [h1,h2,h3];have ht:=(fin3Third_iff _ _ _ hne).mpr rfl;exact ⟨ht.1.symm,ht.2,hne.symm⟩
      rcases htri_biwheel u v w huv hvw hwu with ⟨hu,hv,hw⟩|⟨hv,hu,hw⟩|⟨hw,hu,hv⟩
      . exact hpair u v w hu hv hw huv hvw hwu
      . have h:=hpair v w u hv hw hu hvw hwu huv;exact ⟨h.2.2,h.1,h.2.1⟩
      . have h:=hpair w u v hw hu hv hwu huv hvw;exact ⟨h.2.1,h.2.2,h.1⟩⟩,by simpa [eC,e02,g',castM] using g.2.1,by simpa [eC,e03,g',castM] using g.2.2.1,by
        have h0':g' ⟨0,by omega⟩=0:=by simpa [g',castM] using g.2.1
        have h1':g' ⟨1,by omega⟩=1:=by simpa [g',castM] using g.2.2.1
        simp [eC,e23,h0',h1',fin3Third]⟩
  let alt0:Fin m→ Fin 3:=fun k=>if Even k.1 then 0 else 1
  let alt1:Fin m→ Fin 3:=fun k=>if Even k.1 then 1 else 0
  let mS (hev:Even n):Norm :=
    ⟨⟨eC alt0 alt1,by
      have halt_ne:∀ a b:Fin n,2≤ a.1→ 2≤ b.1→ (bw n).Adj a b →
          (Even (a.1 - 2)↔ ¬ Even (b.1 - 2)):=by
        intro a b ha hb hab;rcases hab.2 with ⟨h,_⟩|⟨_,h⟩|⟨_,_,h⟩
        . omega
        . omega
        . rcases h with h|h|⟨h1,h2⟩|⟨h1,h2⟩
          . rw [show b.1 - 2=a.1 - 2+1 by omega,Nat.even_add_one];simp
          . rw [show a.1 - 2=b.1 - 2+1 by omega,Nat.even_add_one]
          . rw [Nat.even_iff] at hev ⊢;simp [h1,h2,Nat.even_iff];omega
          . rw [Nat.even_iff] at hev ⊢;simp [h1,h2,Nat.even_iff];omega
      intro u v w huv hvw hwu
      have hpair:∀ (p a b:Fin n),p.1 < 2→ 2≤ a.1→ 2≤ b.1 →
          (hpa:(bw n).Adj p a)→ (hab:(bw n).Adj a b)→ (hbp:(bw n).Adj b p) →
          eC alt0 alt1 ⟨s(p,a),hpa⟩≠eC alt0 alt1 ⟨s(a,b),hab⟩ ∧eC alt0 alt1 ⟨s(a,b),hab⟩≠eC alt0 alt1 ⟨s(b,p),hbp⟩ ∧eC alt0 alt1 ⟨s(b,p),hbp⟩≠eC alt0 alt1 ⟨s(p,a),hpa⟩:=by
        intro p a b hp ha hb hpa hab hbp;have hpar:=halt_ne a b ha hb hab
        have h3:eC alt0 alt1 ⟨s(a,b),hab⟩=2:=by
          dsimp [eC]
          simp only [show a.1≠0 by omega,show b.1≠0 by omega,show a.1≠1 by omega,show b.1≠1 by omega,↓reduceIte,alt0,fin3Third]
          by_cases hae:Even (a.1 - 2)
          . have hbe:¬ Even (b.1 - 2):=hpar.mp hae;simp [hae,hbe]
          . have hbe:Even (b.1 - 2):=by tauto
            simp [hae,hbe]
        by_cases hp0:p.1=0
        . have h1:eC alt0 alt1 ⟨s(p,a),hpa⟩=alt0 ⟨a.1 - 2,by omega⟩:=by dsimp [eC];simp [hp0]
          have h2:eC alt0 alt1 ⟨s(b,p),hbp⟩=alt0 ⟨b.1 - 2,by omega⟩:=by
            dsimp [eC];simp [hp0,show b.1≠0 by omega]
          rw [h1,h2,h3];dsimp [alt0]
          by_cases hae:Even (a.1 - 2)
          . have hbe:¬ Even (b.1 - 2):=hpar.mp hae;simp [hae,hbe]
          . have hbe:Even (b.1 - 2):=by tauto
            simp [hae,hbe]
        . have hp1:p.1=1:=by omega
          have h1:eC alt0 alt1 ⟨s(p,a),hpa⟩=alt1 ⟨a.1 - 2,by omega⟩:=by
            dsimp [eC];simp [hp0,hp1,show a.1≠0 by omega]
          have h2:eC alt0 alt1 ⟨s(b,p),hbp⟩=alt1 ⟨b.1 - 2,by omega⟩:=by
            dsimp [eC];simp [hp0,hp1,show b.1≠0 by omega,show b.1≠1 by omega]
          rw [h1,h2,h3];dsimp [alt1]
          by_cases hae:Even (a.1 - 2)
          . have hbe:¬ Even (b.1 - 2):=hpar.mp hae;simp [hae,hbe]
          . have hbe:Even (b.1 - 2):=by tauto
            simp [hae,hbe]
      rcases htri_biwheel u v w huv hvw hwu with ⟨hu,hv,hw⟩|⟨hv,hu,hw⟩|⟨hw,hu,hv⟩
      . exact hpair u v w hu hv hw huv hvw hwu
      . have h:=hpair v w u hv hw hu hvw hwu huv;exact ⟨h.2.2,h.1,h.2.1⟩
      . have h:=hpair w u v hw hu hv hwu huv hvw;exact ⟨h.2.1,h.2.2,h.1⟩⟩,by simp [eC,e02,alt0],by simp [eC,e03,alt0],by simp [eC,e23,alt0,fin3Third]⟩
  have hnorm_ext:∀ c₁ c₂:Norm,(∀ k:Fin m,c₁.1.1 (ep0 k)=c₂.1.1 (ep0 k)) →
      (∀ k:Fin m,c₁.1.1 (ep1 k)=c₂.1.1 (ep1 k))→ c₁=c₂:=by
    intro c₁ c₂ h0 h1;apply Subtype.ext;apply Subtype.ext;funext e
    rcases e with ⟨e,he⟩;cases e using Sym2.ind with|_ u v =>
    have hadj:(bw n).Adj u v:=he
    have haux:∀ a b:Fin n,(hab:(bw n).Adj a b)→ a.1 < b.1 →
        c₁.1.1 ⟨s(a,b),hab⟩=c₂.1.1 ⟨s(a,b),hab⟩:=by
      intro a b hab hlt
      by_cases ha0:a.1=0
      . have hb2:2≤ b.1:=by rcases hab.2 with ⟨_,h⟩|⟨h,_⟩|⟨h,_,_⟩<;>omega
        have heq:(⟨s(a,b),hab⟩:(bw n).edgeSet)=ep0 ⟨b.1 - 2,by omega⟩ :=
          Subtype.ext (by simp [ep0,Fin.ext_iff,ha0];omega)
        rw [heq];exact h0 ⟨b.1 - 2,by omega⟩
      . by_cases ha1:a.1=1
        . have hb2:2≤ b.1:=by rcases hab.2 with ⟨_,h⟩|⟨h,_⟩|⟨h,_,_⟩<;>omega
          have heq:(⟨s(a,b),hab⟩:(bw n).edgeSet)=ep1 ⟨b.1 - 2,by omega⟩ :=
            Subtype.ext (by simp [ep1,Fin.ext_iff,ha1];omega)
          rw [heq];exact h1 ⟨b.1 - 2,by omega⟩
        . have ha2:2≤ a.1:=by omega
          have hb2:2≤ b.1:=by omega
          rcases hab.2 with ⟨h,_⟩|⟨_,h⟩|⟨_,_,h⟩
          . omega
          . omega
          . rcases h with h|h|⟨h1',h2'⟩|⟨h1',h2'⟩
            . have heq:(⟨s(a,b),hab⟩:(bw n).edgeSet) =
                  ecyc (a.1 - 2) (by omega):=Subtype.ext (by simp [ecyc,Fin.ext_iff];omega)
              rw [heq,((hnorm_g c₁).2.2.1 (a.1 - 2) (by omega)).2,((hnorm_g c₂).2.2.1 (a.1 - 2) (by omega)).2,h0,h0]
            . omega
            . have heq:(⟨s(a,b),hab⟩:(bw n).edgeSet)=ewrap :=
                Subtype.ext (by simp [ewrap,Sym2.eq_iff,Fin.ext_iff];omega)
              rw [heq,((hnorm_g c₁).2.2.2).2,((hnorm_g c₂).2.2.2).2,h0]
            . omega
    by_cases hlt:u.1 < v.1
    . exact haux u v hadj hlt
    . have hgt:v.1 < u.1:=by have:=Fin.val_ne_of_ne hadj.1;omega
      have hsym:(⟨s(u,v),he⟩:(bw n).edgeSet)=⟨s(v,u),hadj.symm⟩ :=
        Subtype.ext Sym2.eq_swap
      rw [hsym];exact haux v u hadj.symm hgt
  let Extra:={ _u:Unit // Even n }
  have hbij:Norm≃Cyc3⊕Extra:={
    toFun:=fun c =>
      if h:c.1.1 (ep1 ⟨0,by omega⟩)=0 then
        Sum.inl ⟨fun k=>c.1.1 (ep0 (castM k)),by
            dsimp only
            have:castM ⟨0,by omega⟩=⟨0,by omega⟩:=Fin.ext rfl
            rw [this];exact (hnorm_g c).1,by
            dsimp only
            have:castM ⟨1,by omega⟩=⟨1,by omega⟩:=Fin.ext rfl
            rw [this];exact (hnorm_g c).2.1,fun i hi=>by
            dsimp only;have h1':castM ⟨i,by omega⟩=⟨i,by omega⟩:=Fin.ext rfl;have h2':castM ⟨i+1,hi⟩=⟨i+1,by omega⟩:=Fin.ext rfl
            rw [h1',h2'];exact ((hnorm_g c).2.2.1 i (by omega)).1,by
            dsimp only
            have:castM ⟨m - 1,by omega⟩=⟨m - 1,by omega⟩:=Fin.ext rfl
            rw [this];exact (hnorm_g c).2.2.2.1⟩
      else
        Sum.inr ⟨(),((hnorm_p1 c).2 h).1⟩
    invFun:=fun s=>match s with
      | Sum.inl g=>mM g
      | Sum.inr e=>mS e.2
    left_inv:=by
      intro c
      by_cases h:c.1.1 (ep1 ⟨0,by omega⟩)=0
      . simp only [h,↓reduceDIte]
        apply hnorm_ext
        . intro k;simp [mM,eC,ep0]
        . intro k
          have hk:=(hnorm_p1 c).1 h k;simp [mM,eC,ep1,hk]
      . simp only [h,↓reduceDIte]
        have h2:=((hnorm_p1 c).2 h).2;apply hnorm_ext
        . intro k;simp [mS,eC,ep0,(h2 k).1,alt0]
        . intro k;simp [mS,eC,ep1,(h2 k).2,alt1]
    right_inv:=by
      rintro (g|⟨u,hev⟩)
      . have h0:(mM g).1.1 (ep1 ⟨0,by omega⟩)=0:=by
          have:castM.symm ⟨0,by omega⟩=⟨0,by omega⟩:=Fin.ext rfl
          simpa [mM,eC,ep1,this] using g.2.1
        simp only [h0,↓reduceDIte]
        exact congrArg Sum.inl (Subtype.ext (funext fun k=>by simp [mM,eC,ep0]))
      . have hne:(mS hev).1.1 (ep1 ⟨0,by omega⟩)≠0:=by
          simp [mS,eC,ep1,alt1]
        simp only [hne,↓reduceDIte] }
  rw [Nat.card_congr hbij,Nat.card_eq_fintype_card,Fintype.card_sum]
  have hcyc_card:Fintype.card Cyc3=jacobsthal (n - 3):=by
    rw [← Nat.card_eq_fintype_card]
    have:=(cp3 (m - 1) (by omega)).2
    simpa [Cyc3,m,show m - 1=n - 3 by omega] using this
  have hextra_card:Fintype.card Extra=if Even n then 1 else 0:=by
    by_cases hev:Even n
    . simp only [hev,↓reduceIte]
      have:Unique Extra:={ default:=⟨(),hev⟩,uniq:=fun ⟨(),_⟩=>rfl }
      exact Fintype.card_unique
    . simp only [hev,↓reduceIte]
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨_,h⟩=>hev h⟩
  rw [hcyc_card,hextra_card]
lemma bw_mc {n:ℕ} (hn:6≤ n) :
    jacobsthal (n - 3)+(if Even n then 1 else 0)∈counts n :=
  ⟨bw n,bw_adm hn,bw_cc hn⟩
end M85
namespace M85
section DecidableSmall
lemma card_K4_eq:Fintype.card K4=4:=by decide
lemma k4u4:∀ x y p q r:K4,p≠q→ q≠r→ r≠p →
    x≠p→ x≠q→ x≠r→ y≠p→ y≠q→ y≠r→ x=y:=by
  intro x y p q r hpq hqr hrp hxp hxq hxr hyp hyq hyr
  have hcard4:({p,q,r,x} : Finset K4).card=4:=by rw [FcI (by simp [hpq,hrp.symm,hxp.symm]),FcI (by simp [hqr,hxq.symm]),FcI (by simp [hxr.symm]),FcS]
  have huniv:({p,q,r,x} : Finset K4)=Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [FcU,card_K4_eq,hcard4])
  have hy:y∈({p,q,r,x} : Finset K4):=huniv.symm▸FmU y;simp only [FmI,FmS] at hy;rcases hy with rfl|rfl|rfl|rfl
  . exact absurd rfl hyp
  . exact absurd rfl hyq
  . exact absurd rfl hyr
  . rfl
lemma z2eo:∀ z:ZMod 2,z=0∨z=1:=by decide
lemma z2as:∀ z:ZMod 2,z+z=0:=by decide
lemma z2a1n:∀ z:ZMod 2,z+1≠z:=by decide
lemma z2na1:∀ z:ZMod 2,z≠z+1:=by decide
lemma z2n_a1:∀ a b:ZMod 2,a≠b↔ b=a+1:=by decide
lemma z2a11:∀ z:ZMod 2,(z+1)+1=z:=by decide
lemma z2eo1:∀ a s:ZMod 2,a=s∨a+1=s:=by decide
lemma z2n2:∀ a b s:ZMod 2,a≠b→ a≠s→ b≠s→ False:=by decide
lemma z2no:∀ a b s:ZMod 2,a≠b→ a≠s∨b≠s:=by decide
lemma card_T3_eq:Fintype.card {t:K4×K4×K4 // t.1≠t.2.1∧t.2.1≠t.2.2∧t.2.2≠t.1}=24:=by decide
lemma card_C5_eq:Fintype.card {f:Fin 5→ Fin 3 // ∀ i:Fin 5,f i≠f (i+1)}=30:=by decide
lemma card_P4_eq:Fintype.card {f:Fin 4→ K4 // ∀ i j:Fin 4,i≠j→ f i≠f j}=24:=by decide
lemma card_perm_K4_eq:Fintype.card (Equiv.Perm K4)=24:=by decide
lemma card_oct_fib (p:K4×K4) :
    Fintype.card {q:(K4×K4)×(K4×K4) //
      p.1≠q.1.1∧p.1≠q.1.2∧p.1≠q.2.1∧p.1≠q.2.2 ∧p.2≠q.1.1∧p.2≠q.1.2∧p.2≠q.2.1∧p.2≠q.2.2 ∧q.1.1≠q.2.1∧q.1.1≠q.2.2∧q.1.2≠q.2.1∧q.1.2≠q.2.2} =
    if p.1=p.2 then 18 else 2:=by
  rcases p with ⟨⟨p1a,p1b⟩,⟨p2a,p2b⟩⟩
  fin_cases p1a<;>fin_cases p1b<;>fin_cases p2a<;>fin_cases p2b<;>decide
lemma sum_oct_fib_eq : ∑ p:K4×K4,(if p.1=p.2 then 18 else 2)=96:=by decide
def k4Code (p:K4):ℕ:=2*p.1.val+p.2.val
lemma k4Code_inj:Function.Injective k4Code:=by decide
end DecidableSmall
open Classical
local instance (M:CM):Fintype M.V:=M.fintypeV
local instance (M:CM):DecidableEq M.V:=M.decEqV
local instance (M:CM):Fintype M.D:=M.fintypeD
local instance (M:CM):DecidableEq M.D:=M.decEqD
lemma CM.sFN (M:CM) (d:M.D):M.src (M.fN d)=M.dst d:=by simp [CM.fN,CM.dst,M.sR]
lemma CM.aOD (M:CM) (d:M.D):M.tG.Adj (M.src d) (M.dst d) :=
  ⟨d,rfl,rfl⟩
def sB (n:ℕ):ℕ :=
  if n≤ 5 then 24
  else if Even n then 2 ^ n+32
  else 2 ^ n - 8
lemma sBm {m n:ℕ} (h:m≤ n):sB m≤ sB n:=by
  by_cases hm:m≤ 5
  . have hbm:sB m=24:=by unfold sB;simp [hm]
    rw [hbm];unfold sB
    split_ifs
    . exact le_rfl
    . have hpow:64≤ 2 ^ n:=calc 64=2 ^ 6:=by norm_num
        _≤ 2 ^ n:=Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    . have hpow:64≤ 2 ^ n:=calc 64=2 ^ 6:=by norm_num
        _≤ 2 ^ n:=Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  . have hm6:6≤ m:=by omega
    have hn6:6≤ n:=by omega
    have hm_pow:64≤ 2 ^ m:=calc 64=2 ^ 6:=by norm_num
      _≤ 2 ^ m:=Nat.pow_le_pow_right (by norm_num) hm6
    have hpow:2 ^ m≤ 2 ^ n:=Nat.pow_le_pow_right (by norm_num) h
    by_cases heq:m=n
    . subst heq;exact le_rfl
    . have hlt:m+1≤ n:=by omega
      have hpow2:2*2 ^ m≤ 2 ^ n:=calc 2*2 ^ m=2 ^ (m+1):=by rw [pow_succ,mul_comm]
        _≤ 2 ^ n:=Nat.pow_le_pow_right (by norm_num) hlt
      unfold sB
      simp only [show ¬ (m≤ 5) by omega,show ¬ (n≤ 5) by omega,↓reduceIte]
      split_ifs<;>omega
lemma sBs {n:ℕ} (hn:7≤ n) :
    sB (n - 2)+3*2 ^ (n - 2)=sB n:=by
  have h2n:4*2 ^ (n - 2)=2 ^ n:=by
    have:n=(n - 2)+2:=by omega
    conv_rhs=>rw [this,pow_add]
    ring
  by_cases h7:n=7
  . subst h7;decide
  . have hn8:8≤ n:=by omega
    have hev:Even (n - 2)↔ Even n:=by
      constructor
      . rintro ⟨k,hk⟩;exact ⟨k+1,by omega⟩
      . rintro ⟨k,hk⟩;exact ⟨k - 1,by omega⟩
    unfold sB
    have h1:¬ (n - 2≤ 5):=by omega
    have h2:¬ (n≤ 5):=by omega
    simp only [h1,h2,↓reduceIte,hev]
    have hpow:64≤ 2 ^ (n - 2):=by
      calc 64=2 ^ 6:=by norm_num
        _≤ 2 ^ (n - 2):=Nat.pow_le_pow_right (by norm_num) (by omega)
    split_ifs<;>omega
lemma sBt {n n0 n1:ℕ} (hn:6≤ n) (h0:4≤ n0) (h1:4≤ n1)
    (hsum:n0+n1=n+3) :
    sB n0*sB n1≤ 24*sB n:=by
  by_cases hs0:n0≤ 5
  . have hb0:sB n0=24:=by unfold sB;simp [hs0]
    rw [hb0];exact Nat.mul_le_mul_left 24 (sBm (by omega))
  . by_cases hs1:n1≤ 5
    . have hb1:sB n1=24:=by unfold sB;simp [hs1]
      rw [hb1,mul_comm];exact Nat.mul_le_mul_left 24 (sBm (by omega))
    . have hn0:6≤ n0:=by omega
      have hn1:6≤ n1:=by omega
      have hn9:9≤ n:=by omega
      have hb0_le:sB n0≤ 2 ^ n0+32:=by
        unfold sB;rw [if_neg (by omega)]
        by_cases he:Even n0
        . rw [if_pos he]
        . rw [if_neg he];exact le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)
      have hb1_le:sB n1≤ 2 ^ n1+32:=by
        unfold sB;rw [if_neg (by omega)]
        by_cases he:Even n1
        . rw [if_pos he]
        . rw [if_neg he];exact le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)
      have hbn_ge:2 ^ n - 8≤ sB n:=by
        unfold sB;rw [if_neg (by omega)]
        by_cases he:Even n
        . rw [if_pos he];exact le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)
        . rw [if_neg he]
      have hprod_pow:2 ^ n0*2 ^ n1=8*2 ^ n:=by rw [← pow_add,hsum,pow_add];ring
      have hp0_le:8*2 ^ n0≤ 2 ^ n:=by
        have:n0+3≤ n:=by omega
        calc 8*2 ^ n0=2 ^ (n0+3):=by rw [pow_add];ring
          _≤ 2 ^ n:=Nat.pow_le_pow_right (by norm_num) this
      have hp1_le:8*2 ^ n1≤ 2 ^ n:=by
        have:n1+3≤ n:=by omega
        calc 8*2 ^ n1=2 ^ (n1+3):=by rw [pow_add];ring
          _≤ 2 ^ n:=Nat.pow_le_pow_right (by norm_num) this
      have hpn:512≤ 2 ^ n:=by
        calc 512=2 ^ 9:=by norm_num
          _≤ 2 ^ n:=Nat.pow_le_pow_right (by norm_num) hn9
      have hmul:sB n0*sB n1≤ (2 ^ n0+32)*(2 ^ n1+32) :=
        Nat.mul_le_mul hb0_le hb1_le
      have hexp:(2 ^ n0+32)*(2 ^ n1+32)=8*2 ^ n+32*2 ^ n0+32*2 ^ n1+1024:=by
        have:(2 ^ n0+32)*(2 ^ n1+32)=2 ^ n0*2 ^ n1+32*2 ^ n0+32*2 ^ n1+1024:=by ring
        rw [this,hprod_pow]
      have h24:24*(2 ^ n - 8)=24*2 ^ n - 192:=by omega
      have htarget:8*2 ^ n+32*2 ^ n0+32*2 ^ n1+1024≤ 24*2 ^ n - 192:=by omega
      calc sB n0*sB n1
          ≤ (2 ^ n0+32)*(2 ^ n1+32):=hmul
        _≤ 24*(2 ^ n - 8):=by omega
        _≤ 24*sB n:=Nat.mul_le_mul_left 24 hbn_ge
lemma sB2 {n:ℕ} (hn:7≤ n) :
    120*2 ^ (n - 7)≤ sB n:=by
  have h1:16*2 ^ (n - 4)=2 ^ n:=by
    have:n=(n - 4)+4:=by omega
    conv_rhs=>rw [this,pow_add]
    ring
  have h2:8*2 ^ (n - 7)=2 ^ (n - 4):=by
    have:n - 4=(n - 7)+3:=by omega
    conv_rhs=>rw [this,pow_add]
    ring
  have hpow:8≤ 2 ^ (n - 4):=by
    calc 8=2 ^ 3:=by norm_num
      _≤ 2 ^ (n - 4):=Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbn:2 ^ n - 8≤ sB n:=by unfold sB;split_ifs<;>omega
  omega
abbrev P4O {V:Type*} (G:SimpleGraph V) (S:Finset V):Type _ :=
  {φ : {x:V // x∈S}→ K4 // ∀ u v:{x:V // x∈S},G.Adj u.1 v.1→ φ u≠φ v}
lemma cp4_u {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V) :
    Nat.card (P4O G Finset.univ)=Nat.card (Pr4 G):=by
  apply Nat.card_congr
  refine
    { toFun:=fun φ=>⟨fun v=>φ.1 ⟨v,FmU v⟩,fun u v huv=>φ.2 ⟨u,_⟩ ⟨v,_⟩ huv⟩
      invFun:=fun φ=>⟨fun u=>φ.1 u.1,fun u v huv=>φ.2 u.1 v.1 huv⟩
      left_inv:=fun ⟨φ,_⟩=>Subtype.ext (funext fun ⟨_,_⟩=>rfl)
      right_inv:=fun ⟨φ,_⟩=>Subtype.ext (funext fun _=>rfl) }
lemma card_proper4On_mono {V:Type*} [Fintype V] [DecidableEq V]
    {G H:SimpleGraph V} (hle:G≤ H) (S:Finset V) :
    Nat.card (P4O H S)≤ Nat.card (P4O G S):=by
  haveI:Finite (P4O G S):=by infer_instance
  refine Nat.card_le_card_of_injective
    (fun φ=>⟨φ.1,fun u v huv=>φ.2 u v (hle huv)⟩) ?_
  intro φ₁ φ₂ h
  exact Subtype.ext (congrArg (fun f:P4O G S=>f.1) h)
lemma card_proper4On_insert_triangle {V:Type*} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) (S:Finset V) {v a b:V}
    (hv:v∉S) (ha:a∈S) (hb:b∈S)
    (hab:G.Adj a b) (hav:G.Adj a v) (hbv:G.Adj b v) :
    Nat.card (P4O G (insert v S))≤ 2*Nat.card (P4O G S):=by
  let restrict:P4O G (insert v S)→ P4O G S :=
    fun φ=>⟨fun u=>φ.1 ⟨u.1,Finset.mem_insert_of_mem u.2⟩,fun u w huw=>φ.2 ⟨u.1,_⟩ ⟨w.1,_⟩ huw⟩
  have hfib:∀ ψ : P4O G S,(Finset.univ.filter (fun φ : P4O G (insert v S)=>restrict φ=ψ)).card≤ 2:=by
    intro ψ;let ca:=ψ.1 ⟨a,ha⟩;let cb:=ψ.1 ⟨b,hb⟩;have hcab:ca≠cb:=ψ.2 ⟨a,ha⟩ ⟨b,hb⟩ hab;let avail:Finset K4:=(Finset.univ.erase ca).erase cb
    have havail_card:avail.card=2:=by
      have hcb_mem:cb∈(Finset.univ:Finset K4).erase ca :=
        FmE.mpr ⟨hcab.symm,FmU cb⟩
      rw [FcE hcb_mem,FcE (FmU ca)]
      have hK4:(Finset.univ:Finset K4).card=4:=by decide
      omega
    have hinj:Set.InjOn (fun φ : P4O G (insert v S)=>φ.1 ⟨v,Finset.mem_insert_self v S⟩)
        (Finset.univ.filter (fun φ : P4O G (insert v S)=>restrict φ=ψ):Set _):=by
      intro φ₁ h₁ φ₂ h₂ hEq;have hr1:restrict φ₁=ψ:=(FmF.mp h₁).2;have hr2:restrict φ₂=ψ:=(FmF.mp h₂).2;apply Subtype.ext;funext ⟨x,hx⟩;rcases FmI.mp hx with rfl|hxS
      . exact hEq
      . have h1x:=congrArg (fun f:P4O G S=>f.1 ⟨x,hxS⟩) hr1
        have h2x:=congrArg (fun f:P4O G S=>f.1 ⟨x,hxS⟩) hr2
        exact h1x.trans h2x.symm
    have hsub:(Finset.univ.filter (fun φ : P4O G (insert v S)=>restrict φ=ψ)).image
        (fun φ : P4O G (insert v S)=>φ.1 ⟨v,Finset.mem_insert_self v S⟩)⊆avail:=by
      intro c hc;rcases Finset.mem_image.mp hc with ⟨φ,hφ,rfl⟩;have hr:restrict φ=ψ:=(FmF.mp hφ).2
      have hφa : φ.1 ⟨a,Finset.mem_insert_of_mem ha⟩=ca :=
        congrArg (fun f:P4O G S=>f.1 ⟨a,ha⟩) hr
      have hφb : φ.1 ⟨b,Finset.mem_insert_of_mem hb⟩=cb :=
        congrArg (fun f:P4O G S=>f.1 ⟨b,hb⟩) hr
      have hne_a : φ.1 ⟨v,Finset.mem_insert_self v S⟩≠ca:=by rw [← hφa];exact (φ.2 ⟨a,_⟩ ⟨v,_⟩ hav).symm
      have hne_b : φ.1 ⟨v,Finset.mem_insert_self v S⟩≠cb:=by rw [← hφb];exact (φ.2 ⟨b,_⟩ ⟨v,_⟩ hbv).symm
      exact FmE.mpr ⟨hne_b,FmE.mpr ⟨hne_a,FmU _⟩⟩
    calc (Finset.univ.filter (fun φ : P4O G (insert v S)=>restrict φ=ψ)).card
        = ((Finset.univ.filter (fun φ : P4O G (insert v S)=>restrict φ=ψ)).image
            (fun φ : P4O G (insert v S)=>φ.1 ⟨v,Finset.mem_insert_self v S⟩)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _≤ avail.card:=Finset.card_le_card hsub
      _=2:=havail_card
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  have hsum:=Finset.card_eq_sum_card_fiberwise (s:=(Finset.univ:Finset (P4O G (insert v S))))
    (t:=(Finset.univ:Finset (P4O G S))) (f:=restrict) (fun _ _=>FmU _)
  calc Fintype.card (P4O G (insert v S))
      = ∑ ψ : P4O G S,(Finset.univ.filter (fun φ=>restrict φ=ψ)).card:=hsum
    _≤ ∑ _ψ : P4O G S,2:=Finset.sum_le_sum fun ψ _=>hfib ψ
    _=2*Fintype.card (P4O G S):=by simp [mul_comm]
lemma cp4_ins {V:Type*} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) (S:Finset V) {v:V} (hv:v∉S)
    (hno2:∀ ψ : P4O G S,∃ a b c:{x:V // x∈S},G.Adj a.1 v∧G.Adj b.1 v∧G.Adj c.1 v ∧ψ.1 a≠ψ.1 b∧ψ.1 b≠ψ.1 c∧ψ.1 c≠ψ.1 a) :
    Nat.card (P4O G (insert v S))≤ Nat.card (P4O G S):=by
  let restrict:P4O G (insert v S)→ P4O G S :=
    fun φ=>⟨fun u=>φ.1 ⟨u.1,Finset.mem_insert_of_mem u.2⟩,fun u w huw=>φ.2 ⟨u.1,_⟩ ⟨w.1,_⟩ huw⟩
  have hinj:Function.Injective restrict:=by
    intro φ₁ φ₂ hEq;obtain ⟨a,b,c,ha,hb,hc,hab,hbc,hca⟩:=hno2 (restrict φ₁)
    have h1a : φ₁.1 ⟨v,Finset.mem_insert_self v S⟩≠(restrict φ₁).1 a :=
      (φ₁.2 ⟨a.1,Finset.mem_insert_of_mem a.2⟩ ⟨v,_⟩ ha).symm
    have h1b : φ₁.1 ⟨v,Finset.mem_insert_self v S⟩≠(restrict φ₁).1 b :=
      (φ₁.2 ⟨b.1,Finset.mem_insert_of_mem b.2⟩ ⟨v,_⟩ hb).symm
    have h1c : φ₁.1 ⟨v,Finset.mem_insert_self v S⟩≠(restrict φ₁).1 c :=
      (φ₁.2 ⟨c.1,Finset.mem_insert_of_mem c.2⟩ ⟨v,_⟩ hc).symm
    have h2a : φ₂.1 ⟨v,Finset.mem_insert_self v S⟩≠(restrict φ₁).1 a:=by rw [hEq];exact (φ₂.2 ⟨a.1,Finset.mem_insert_of_mem a.2⟩ ⟨v,_⟩ ha).symm
    have h2b : φ₂.1 ⟨v,Finset.mem_insert_self v S⟩≠(restrict φ₁).1 b:=by rw [hEq];exact (φ₂.2 ⟨b.1,Finset.mem_insert_of_mem b.2⟩ ⟨v,_⟩ hb).symm
    have h2c : φ₂.1 ⟨v,Finset.mem_insert_self v S⟩≠(restrict φ₁).1 c:=by rw [hEq];exact (φ₂.2 ⟨c.1,Finset.mem_insert_of_mem c.2⟩ ⟨v,_⟩ hc).symm
    have hv_eq : φ₁.1 ⟨v,Finset.mem_insert_self v S⟩=φ₂.1 ⟨v,Finset.mem_insert_self v S⟩ :=
      k4u4 _ _ _ _ _ hab hbc hca h1a h1b h1c h2a h2b h2c
    apply Subtype.ext;funext ⟨x,hx⟩;rcases FmI.mp hx with rfl|hxS
    . exact hv_eq
    . exact congrArg (fun f:P4O G S=>f.1 ⟨x,hxS⟩) hEq
  exact Nat.card_le_card_of_injective restrict hinj
lemma cp4_sh {V:Type*} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) (S U:Finset V) (hSU:S⊆U)
    (hstep:∀ T:Finset V,S⊆T→ T ⊂ U →
      ∃ v∈U,v∉T∧∃ a∈T,∃ b∈T,G.Adj a b∧G.Adj a v∧G.Adj b v) :
    Nat.card (P4O G U)≤ Nat.card (P4O G S)*2 ^ (U.card - S.card):=by
  have hmain:∀ k:ℕ,∀ T:Finset V,S⊆T→ T⊆U→ U.card - T.card=k →
      Nat.card (P4O G U)≤ Nat.card (P4O G T)*2 ^ k:=by
    intro k
    induction k with
    | zero =>
      intro T _ hTU hk
      have hEq:T=U:=Finset.eq_of_subset_of_card_le hTU (by
        have:=Finset.card_le_card hTU;omega)
      subst hEq;simp
    | succ k ih =>
      intro T hST hTU hk
      have hss:T ⊂ U:=Finset.ssubset_iff_subset_ne.mpr ⟨hTU,fun hEq=>by subst hEq;omega⟩
      obtain ⟨v,hvU,hvT,a,haT,b,hbT,hab,hav,hbv⟩:=hstep T hST hss;have hT'U:insert v T⊆U:=Finset.insert_subset hvU hTU;have hcard':(insert v T).card=T.card+1:=FcI hvT
      have hk':U.card - (insert v T).card=k:=by
        have:=Finset.card_le_card hT'U;omega
      have h1:=ih (insert v T) (hST.trans (Finset.subset_insert v T)) hT'U hk';have h2:=card_proper4On_insert_triangle G T hvT haT hbT hab hav hbv
      calc Nat.card (P4O G U)
          ≤ Nat.card (P4O G (insert v T))*2 ^ k:=h1
        _≤ (2*Nat.card (P4O G T))*2 ^ k:=Nat.mul_le_mul_right _ h2
        _=Nat.card (P4O G T)*2 ^ (k+1):=by rw [pow_succ'];ring
  exact hmain (U.card - S.card) S (Finset.Subset.refl S) hSU rfl
lemma card_proper4On_triangle {V:Type*} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) {a b c:V}
    (hab:G.Adj a b) (hbc:G.Adj b c) (hca:G.Adj c a) :
    Nat.card (P4O G {a,b,c})=24:=by
  have hne_ab:a≠b:=G.ne_of_adj hab;have hne_bc:b≠c:=G.ne_of_adj hbc;have hne_ca:c≠a:=G.ne_of_adj hca;let T3:Type:={t:K4×K4×K4 // t.1≠t.2.1∧t.2.1≠t.2.2∧t.2.2≠t.1}
  have hT3:Fintype.card T3=24:=by convert card_T3_eq
  rw [← hT3,← Nat.card_eq_fintype_card];apply Nat.card_congr
  refine
    { toFun:=fun φ =>
        ⟨(φ.1 ⟨a,by simp⟩,φ.1 ⟨b,by simp⟩,φ.1 ⟨c,by simp⟩),φ.2 ⟨a,by simp⟩ ⟨b,by simp⟩ hab,φ.2 ⟨b,by simp⟩ ⟨c,by simp⟩ hbc,φ.2 ⟨c,by simp⟩ ⟨a,by simp⟩ hca⟩
      invFun:=fun t =>
        ⟨fun x=>if x.1=a then t.1.1 else if x.1=b then t.1.2.1 else t.1.2.2,by
          intro u v huv;have hu:=u.2;have hv:=v.2;simp only [FmI,FmS] at hu hv;rcases hu with hua|hub|huc<;>rcases hv with hva|hvb|hvc
          . exact absurd (hua.trans hva.symm) (G.ne_of_adj huv)
          . simp [hua,hvb,hne_ab.symm,t.2.1]
          . simp [hua,hvc,hne_ca,hne_bc.symm,t.2.2.2.symm]
          . simp [hub,hva,hne_ab.symm,t.2.1.symm]
          . exact absurd (hub.trans hvb.symm) (G.ne_of_adj huv)
          . simp [hub,hvc,hne_ab.symm,hne_ca,hne_bc.symm,t.2.2.1]
          . simp [huc,hva,hne_ca,hne_bc.symm,t.2.2.2]
          . simp [huc,hvb,hne_ca,hne_bc.symm,hne_ab.symm,t.2.2.1.symm]
          . exact absurd (huc.trans hvc.symm) (G.ne_of_adj huv)⟩
      left_inv:=fun ⟨φ,_⟩=>by
        apply Subtype.ext;funext ⟨x,hx⟩;simp only [FmI,FmS] at hx;rcases hx with rfl|rfl|rfl
        . simp
        . simp [hne_ab.symm]
        . simp [hne_ca,hne_bc.symm]
      right_inv:=fun ⟨⟨x,y,z⟩,_⟩=>by
        apply Subtype.ext;dsimp
        simp [hne_ab.symm,hne_ca,hne_bc.symm] }
theorem p4_tri (M:CM) (hconn:M.tG.Preconnected)
    (hD:Nonempty M.D) (htri:M.aFT) :
    Nat.card (Pr4 M.tG)≤ 3*2 ^ Fintype.card M.V:=by
  obtain ⟨d₀⟩:=hD;let a:=M.src d₀;let b:=M.dst d₀;let c:=M.dst (M.fN d₀);have hsrc1:M.src (M.fN d₀)=b:=M.sFN d₀;have hsrc2:M.src (M.fN (M.fN d₀))=c:=M.sFN (M.fN d₀)
  have hdst2:M.dst (M.fN (M.fN d₀))=a:=by
    have:=M.sFN (M.fN (M.fN d₀))
    rw [htri.2.2 d₀] at this;exact this.symm
  have hab:M.tG.Adj a b:=M.aOD d₀;have hbc:M.tG.Adj b c:=hsrc1▸M.aOD (M.fN d₀);have hca:M.tG.Adj c a:=hsrc2▸hdst2▸M.aOD (M.fN (M.fN d₀));let S₀:Finset M.V:={a,b,c}
  have hS₀_card:S₀.card=3:=by
    rw [FcI,FcI,FcS]
    . simp [M.tG.ne_of_adj hbc]
    . simp [M.tG.ne_of_adj hab,(M.tG.ne_of_adj hca).symm]
  have hV3:3≤ Fintype.card M.V:=by
    have:=Finset.card_le_univ S₀;rwa [hS₀_card] at this
  have hstep:∀ T:Finset M.V,S₀⊆T→ T ⊂ Finset.univ →
      ∃ v∈(Finset.univ:Finset M.V),v∉T ∧∃ x∈T,∃ y∈T,M.tG.Adj x y∧M.tG.Adj x v∧M.tG.Adj y v:=by
    intro T hST hss;obtain ⟨w,_,hwT⟩:=Finset.exists_of_ssubset hss
    have hne_aw:a≠w:=fun h=>hwT (hST (by simp [S₀,h]))
    obtain ⟨p⟩:=hconn a w
    have hd_w:∃ dw:M.D,M.src dw=w:=by
      obtain ⟨q⟩:=hconn w a
      cases q with
      | nil=>exact absurd rfl hne_aw.symm
      | cons hadj _ =>
        rcases hadj with ⟨d,hsrc,_⟩;exact ⟨d,hsrc⟩
    obtain ⟨dw,hdw⟩:=hd_w
    let faceInT (d:M.D):Prop :=
      M.src d∈T∧M.dst d∈T∧M.dst (M.fN d)∈T
    have hface_same:∀ d:M.D,faceInT d→ faceInT (M.fN d):=by
      intro d hd
      refine ⟨?_,?_,?_⟩
      . rw [M.sFN];exact hd.2.1
      . exact hd.2.2
      . have h3:M.dst (M.fN (M.fN d))=M.src d:=by
          have:=M.sFN (M.fN (M.fN d))
          rw [htri.2.2 d] at this;exact this.symm
        rw [h3];exact hd.1
    have hface_inv:∀ d₁ d₂:M.D,(pS M.fN).r d₁ d₂→ (faceInT d₁↔ faceInT d₂):=by
      intro d₁ d₂ hr;obtain ⟨k,rfl⟩:=(pSn M.fN d₁ d₂).mp hr
      have hpow:∀ m:ℕ,∀ x:M.D,faceInT x→ faceInT ((M.fN ^ m) x):=by
        intro m
        induction m with
        | zero=>intro x hx;exact hx
        | succ m ih=>intro x hx;rw [pow_succ',Pma];exact hface_same _ (ih x hx)
      have hinv_pow:∀ m:ℕ,∀ x:M.D,faceInT ((M.fN ^ m) x)→ faceInT x:=by
        intro m x hx
        have h3:M.fN ^ 3=1:=by ext y;show M.fN (M.fN (M.fN y))=y;exact htri.2.2 y
        have h2m:=hpow (2*m) ((M.fN ^ m) x) hx
        rw [← Pma,← pow_add,show 2*m+m=3*m by omega,pow_mul,h3,one_pow] at h2m
        exact h2m
      exact ⟨hpow k d₁,hinv_pow k d₁⟩
    let qInT:Quotient (pS M.fN)→ Prop :=
      Quotient.lift faceInT (fun d₁ d₂ hr=>propext (hface_inv d₁ d₂ hr))
    have h0_in:qInT (Quotient.mk (pS M.fN) d₀) :=
      ⟨hST (by simp [S₀,a]),hST (by simp [S₀,b]),hST (by simp [S₀,c])⟩
    have hw_out:¬ qInT (Quotient.mk (pS M.fN) dw):=fun h=>hwT (hdw▸h.1)
    have hdual:=M.dConn hconn
      (Quotient.mk (pS M.fN) d₀) (Quotient.mk (pS M.fN) dw)
    have hex_cross:∃ f1 f2:Quotient (pS M.fN),M.dAdj f1 f2∧qInT f1∧¬ qInT f2:=by
      have hgen:∀ f1 f2,Relation.ReflTransGen M.dAdj f1 f2→ qInT f1→ ¬ qInT f2 →
          ∃ g1 g2,M.dAdj g1 g2∧qInT g1∧¬ qInT g2:=by
        intro f1 f2 hr
        induction hr with
        | refl=>intro h1 h2;exact absurd h1 h2
        | @tail u z _ huz ih =>
          intro h1 h2
          by_cases hu:qInT u
          . exact ⟨u,z,huz,hu,h2⟩
          . exact ih h1 hu
      exact hgen _ _ hdual h0_in hw_out
    obtain ⟨f1,f2,⟨x,rfl,rfl⟩,hx_in,hy_out⟩:=hex_cross;have hy_src:M.src (M.rev x)∈T:=hx_in.2.1
    have hy_dst:M.dst (M.rev x)∈T:=by simp [CM.dst,M.rI,hx_in.1]
    have hy_c:M.dst (M.fN (M.rev x))∉T:=fun hc=>hy_out ⟨hy_src,hy_dst,hc⟩
    let u1:=M.src (M.rev x);let u2:=M.dst (M.rev x);let v:=M.dst (M.fN (M.rev x));have hu12:M.tG.Adj u1 u2:=M.aOD (M.rev x)
    have hu2v:M.tG.Adj u2 v:=by
      have:=M.aOD (M.fN (M.rev x))
      rwa [M.sFN] at this
    have hvu1:M.tG.Adj v u1:=by
      have h1:=M.aOD (M.fN (M.fN (M.rev x)));have hs:M.src (M.fN (M.fN (M.rev x)))=v:=M.sFN _
      have hd:M.dst (M.fN (M.fN (M.rev x)))=u1:=by
        have:=M.sFN (M.fN (M.fN (M.rev x)))
        rw [htri.2.2] at this;exact this.symm
      rwa [hs,hd] at h1
    exact ⟨v,FmU v,hy_c,u1,hy_src,u2,hy_dst,hu12,hvu1.symm,hu2v⟩
  have hshell:=cp4_sh M.tG S₀ Finset.univ (Finset.subset_univ S₀) hstep;rw [cp4_u,card_proper4On_triangle M.tG hab hbc hca,FcU,hS₀_card] at hshell
  have hpow:24*2 ^ (Fintype.card M.V - 3)=3*2 ^ Fintype.card M.V:=by
    have:Fintype.card M.V=(Fintype.card M.V - 3)+3:=by omega
    conv_rhs=>rw [this,pow_add]
    ring
  omega
lemma oc5 (f:Fin 5→ K4) (h:∀ i:Fin 5,f i≠f (i+1)) :
    ∃ i j k:Fin 5,f i≠f j∧f j≠f k∧f k≠f i:=by
  by_contra hno
  push Not at hno;have h01:f 0≠f 1:=h 0;have h2:f 2=f 0:=hno 0 1 2 h01 (h 1)
  have h3:f 3=f 1:=by have h23:f 2≠f 3:=h 2;rw [h2] at h23;exact hno 1 0 3 h01.symm h23
  have h4:f 4=f 0:=by have h34:f 3≠f 4:=h 3;rw [h3] at h34;exact hno 0 1 4 h01 h34
  exact (h 4) h4
lemma cp4_w5 {V:Type*} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) (a:V) (v:Fin 5→ V)
    (hspoke:∀ i:Fin 5,G.Adj a (v i))
    (hrim:∀ i:Fin 5,G.Adj (v i) (v (i+1))) :
    Nat.card (P4O G ({a,v 0,v 1,v 2,v 3,v 4} : Finset V))≤ 120:=by
  let C5:Type:={f:Fin 5→ Fin 3 // ∀ i:Fin 5,f i≠f (i+1)}
  have hC5:Fintype.card C5=30:=by convert card_C5_eq
  have hcard:Fintype.card (K4×C5)=120:=by rw [Fintype.card_prod,hC5,card_K4_eq]
  rw [← hcard,← Nat.card_eq_fintype_card]
  haveI:Finite (K4×C5):=by infer_instance
  let S:Finset V:={a,v 0,v 1,v 2,v 3,v 4}
  have haS:a∈S:=by simp [S]
  have hvS:∀ i:Fin 5,v i∈S:=fun i=>by fin_cases i<;>simp [S]
  refine Nat.card_le_card_of_injective
    (fun φ : P4O G S =>
      (φ.1 ⟨a,haS⟩,⟨fun i=>K3f (φ.1 ⟨a,haS⟩+φ.1 ⟨v i,hvS i⟩),fun i hEq=>by
         have hne1 : φ.1 ⟨a,haS⟩+φ.1 ⟨v i,hvS i⟩≠(0,0):=by intro hz;exact φ.2 ⟨a,haS⟩ ⟨v i,hvS i⟩ (hspoke i) ((k4ez _ _).mp hz)
         have hne2 : φ.1 ⟨a,haS⟩+φ.1 ⟨v (i+1),hvS (i+1)⟩≠(0,0):=by intro hz;exact φ.2 ⟨a,haS⟩ ⟨v (i+1),hvS (i+1)⟩ (hspoke (i+1)) ((k4ez _ _).mp hz)
         have hsum_eq : φ.1 ⟨a,haS⟩+φ.1 ⟨v i,hvS i⟩=φ.1 ⟨a,haS⟩+φ.1 ⟨v (i+1),hvS (i+1)⟩:=by dsimp only at hEq;rw [← f3k3 hne1,← f3k3 hne2,hEq]
         have hv_eq : φ.1 ⟨v i,hvS i⟩=φ.1 ⟨v (i+1),hvS (i+1)⟩:=add_left_cancel hsum_eq
         exact φ.2 ⟨v i,hvS i⟩ ⟨v (i+1),hvS (i+1)⟩ (hrim i) hv_eq⟩)) ?_
  intro φ₁ φ₂ hEq;have h1 : φ₁.1 ⟨a,haS⟩=φ₂.1 ⟨a,haS⟩:=congrArg Prod.fst hEq
  have h2:∀ i:Fin 5,φ₁.1 ⟨v i,hvS i⟩=φ₂.1 ⟨v i,hvS i⟩:=by
    intro i
    have hk:=congrArg (fun p:K4×C5=>p.2.1 i) hEq
    dsimp only at hk
    have hne1 : φ₁.1 ⟨a,haS⟩+φ₁.1 ⟨v i,hvS i⟩≠(0,0):=fun hz =>
      φ₁.2 ⟨a,haS⟩ ⟨v i,hvS i⟩ (hspoke i) ((k4ez _ _).mp hz)
    have hne2 : φ₂.1 ⟨a,haS⟩+φ₂.1 ⟨v i,hvS i⟩≠(0,0):=fun hz =>
      φ₂.2 ⟨a,haS⟩ ⟨v i,hvS i⟩ (hspoke i) ((k4ez _ _).mp hz)
    have hsum : φ₁.1 ⟨a,haS⟩+φ₁.1 ⟨v i,hvS i⟩=φ₂.1 ⟨a,haS⟩+φ₂.1 ⟨v i,hvS i⟩:=by rw [← f3k3 hne1,← f3k3 hne2,hk]
    rw [h1] at hsum;exact add_left_cancel hsum
  apply Subtype.ext;funext ⟨x,hx⟩;simp only [FmI,FmS] at hx;rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  . exact h1
  . exact h2 0
  . exact h2 1
  . exact h2 2
  . exact h2 3
  . exact h2 4
lemma degree_top_eq {V:Type*} [Fintype V] [DecidableEq V] (v:V) :
    (⊤ : SimpleGraph V).degree v=Fintype.card V - 1:=by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq:(⊤ : SimpleGraph V).neighborFinset v=Finset.univ.erase v:=by ext w;simp [ne_comm]
  rw [heq,FcE (FmU v),FcU]
lemma p4b4 (M:CM) (hV:Fintype.card M.V=4)
    (hsimp:M.iSim) (hE:M.nE=6) :
    Nat.card (Pr4 M.tG)≤ 24:=by
  have hcardE:M.tG.edgeFinset.card=6:=by rw [← M.nE_tGe hsimp];exact hE
  have htop:M.tG=⊤:=by
    have hle:M.tG.edgeFinset⊆(⊤ : SimpleGraph M.V).edgeFinset :=
      SimpleGraph.edgeFinset_mono le_top
    have htop_card:(⊤ : SimpleGraph M.V).edgeFinset.card=6:=by
      have h:=SimpleGraph.sum_degrees_eq_twice_card_edges (⊤ : SimpleGraph M.V)
      have hdeg:∀ v:M.V,(⊤ : SimpleGraph M.V).degree v=3:=by intro v;rw [degree_top_eq,hV]
      simp only [hdeg,Finset.sum_const,FcU,hV,smul_eq_mul] at h;omega
    have hEq:=Finset.eq_of_subset_of_card_le hle (by omega);ext u v;constructor
    . intro huv;exact M.tG.ne_of_adj huv
    . intro huv
      have hmem:s(u,v)∈M.tG.edgeFinset:=by rw [hEq,SimpleGraph.mem_edgeFinset];exact huv
      exact SimpleGraph.mem_edgeFinset.mp hmem
  rw [htop];let e:M.V≃Fin 4:=Fintype.equivFinOfCardEq hV;let P4:Type:={f:Fin 4→ K4 // ∀ i j:Fin 4,i≠j→ f i≠f j}
  have hP4:Fintype.card P4=24:=by convert card_P4_eq
  rw [← hP4,← Nat.card_eq_fintype_card]
  haveI:Finite P4:=by infer_instance
  refine Nat.card_le_card_of_injective
    (fun φ : Pr4 (⊤ : SimpleGraph M.V) =>
      (⟨fun i=>φ.1 (e.symm i),fun i j hij=>φ.2 _ _ (by simp [e.symm.injective.ne hij])⟩:P4)) ?_
  intro φ₁ φ₂ hEq;apply Subtype.ext;funext x
  have:=congrArg (fun p:P4=>p.1 (e x)) hEq
  simpa using this
lemma p4b5 (M:CM) (hV:Fintype.card M.V=5)
    (hsimp:M.iSim) (hE:M.nE=9) :
    Nat.card (Pr4 M.tG)≤ 24:=by
  have hcardE:M.tG.edgeFinset.card=9:=by rw [← M.nE_tGe hsimp];exact hE
  have htop_card:(⊤ : SimpleGraph M.V).edgeFinset.card=10:=by
    have h:=SimpleGraph.sum_degrees_eq_twice_card_edges (⊤ : SimpleGraph M.V)
    have hdeg:∀ v:M.V,(⊤ : SimpleGraph M.V).degree v=4:=by intro v;rw [degree_top_eq,hV]
    simp only [hdeg,Finset.sum_const,FcU,hV,smul_eq_mul] at h;omega
  obtain ⟨e₀,he₀_top,he₀_not⟩:=Finset.exists_mem_notMem_of_card_lt_card
    (by omega:M.tG.edgeFinset.card < (⊤ : SimpleGraph M.V).edgeFinset.card)
  induction e₀ using Sym2.ind with|_ u v =>
  have huv_ne:u≠v:=(SimpleGraph.mem_edgeFinset.mp he₀_top)
  have hcard_er:((⊤ : SimpleGraph M.V).edgeFinset.erase s(u,v)).card=9:=by rw [FcE he₀_top,htop_card]
  have hsub_er:M.tG.edgeFinset⊆(⊤ : SimpleGraph M.V).edgeFinset.erase s(u,v):=by
    intro e he
    exact FmE.mpr ⟨fun h=>he₀_not (h▸he),SimpleGraph.edgeFinset_mono le_top he⟩
  have hEq_E:M.tG.edgeFinset=(⊤ : SimpleGraph M.V).edgeFinset.erase s(u,v) :=
    Finset.eq_of_subset_of_card_le hsub_er (by omega)
  have hadj:∀ x y:M.V,x≠y→ s(x,y)≠s(u,v)→ M.tG.Adj x y:=by
    intro x y hxy hne
    have hmem:s(x,y)∈M.tG.edgeFinset:=by rw [hEq_E];exact FmE.mpr ⟨hne,SimpleGraph.mem_edgeFinset.mpr hxy⟩
    exact SimpleGraph.mem_edgeFinset.mp hmem
  let rest:Finset M.V:=(Finset.univ.erase u).erase v
  have hrest_card:rest.card=3:=by rw [FcE (FmE.mpr ⟨huv_ne.symm,FmU v⟩),FcE (FmU u),FcU,hV]
  obtain ⟨a,b,c,hab,hac,hbc,hrest_eq⟩:=Finset.card_eq_three.mp hrest_card
  have ha_ne:a≠u∧a≠v:=by
    have:a∈rest:=by rw [hrest_eq];simp
    simp only [rest,FmE,FmU,and_true] at this;exact ⟨this.2,this.1⟩
  have hb_ne:b≠u∧b≠v:=by
    have:b∈rest:=by rw [hrest_eq];simp
    simp only [rest,FmE,FmU,and_true] at this;exact ⟨this.2,this.1⟩
  have hc_ne:c≠u∧c≠v:=by
    have:c∈rest:=by rw [hrest_eq];simp
    simp only [rest,FmE,FmU,and_true] at this;exact ⟨this.2,this.1⟩
  have htri_ab:M.tG.Adj a b:=hadj a b hab (by simp [Sym2.eq_iff,ha_ne.1,ha_ne.2]);have htri_bc:M.tG.Adj b c:=hadj b c hbc (by simp [Sym2.eq_iff,hb_ne.1,hb_ne.2]);have htri_ca:M.tG.Adj c a:=hadj c a hac.symm (by simp [Sym2.eq_iff,hc_ne.1,hc_ne.2])
  have hu_all:M.tG.Adj a u∧M.tG.Adj b u∧M.tG.Adj c u :=
    ⟨hadj a u ha_ne.1 (by simp [Sym2.eq_iff,ha_ne.2,huv_ne]),hadj b u hb_ne.1 (by simp [Sym2.eq_iff,hb_ne.2,huv_ne]),hadj c u hc_ne.1 (by simp [Sym2.eq_iff,hc_ne.2,huv_ne])⟩
  have hv_all:M.tG.Adj a v∧M.tG.Adj b v∧M.tG.Adj c v :=
    ⟨hadj a v ha_ne.2 (by simp [Sym2.eq_iff,ha_ne.1,huv_ne.symm]),hadj b v hb_ne.2 (by simp [Sym2.eq_iff,hb_ne.1,huv_ne.symm]),hadj c v hc_ne.2 (by simp [Sym2.eq_iff,hc_ne.1,huv_ne.symm])⟩
  have hS_univ:insert v (insert u ({a,b,c} : Finset M.V))=Finset.univ:=by
    ext x;simp only [FmI,FmS,FmU,iff_true]
    by_cases hxv:x=v
    . exact Or.inl hxv
    . by_cases hxu:x=u
      . exact Or.inr (Or.inl hxu)
      . have hx:x∈rest:=FmE.mpr ⟨hxv,FmE.mpr ⟨hxu,FmU x⟩⟩
        rw [hrest_eq] at hx;simp only [FmI,FmS] at hx;tauto
  have h1:=cp4_ins M.tG (insert u {a,b,c}) (by simp [huv_ne.symm,ha_ne.2.symm,hb_ne.2.symm,hc_ne.2.symm])
    (fun ψ=>⟨⟨a,by simp⟩,⟨b,by simp⟩,⟨c,by simp⟩,hv_all.1,hv_all.2.1,hv_all.2.2,ψ.2 ⟨a,by simp⟩ ⟨b,by simp⟩ htri_ab,ψ.2 ⟨b,by simp⟩ ⟨c,by simp⟩ htri_bc,ψ.2 ⟨c,by simp⟩ ⟨a,by simp⟩ htri_ca⟩)
  have h2:=cp4_ins M.tG {a,b,c} (by simp [ha_ne.1.symm,hb_ne.1.symm,hc_ne.1.symm])
    (fun ψ=>⟨⟨a,by simp⟩,⟨b,by simp⟩,⟨c,by simp⟩,hu_all.1,hu_all.2.1,hu_all.2.2,ψ.2 ⟨a,by simp⟩ ⟨b,by simp⟩ htri_ab,ψ.2 ⟨b,by simp⟩ ⟨c,by simp⟩ htri_bc,ψ.2 ⟨c,by simp⟩ ⟨a,by simp⟩ htri_ca⟩)
  rw [hS_univ,cp4_u] at h1;have h3:=card_proper4On_triangle M.tG htri_ab htri_bc htri_ca;omega
lemma p4o (M:CM) (hV:Fintype.card M.V=6)
    (hdeg4:∀ v:M.V,M.tG.degree v=4) :
    Nat.card (Pr4 M.tG)≤ 96:=by
  have hopp:∀ v:M.V,∃! w:M.V,w≠v∧¬ M.tG.Adj v w:=by
    intro v;let nonN:Finset M.V:=(Finset.univ.erase v) \ M.tG.neighborFinset v
    have hsub:M.tG.neighborFinset v⊆Finset.univ.erase v:=by intro w hw;exact FmE.mpr ⟨(M.tG.ne_of_adj ((SmN _ _ _).mp hw)).symm,FmU w⟩
    have hcard:nonN.card=1:=by rw [Finset.card_sdiff_of_subset hsub,FcE (FmU v),FcU,hV,SimpleGraph.card_neighborFinset_eq_degree,hdeg4 v]
    obtain ⟨w,hw⟩:=Finset.card_eq_one.mp hcard
    refine ⟨w,?_,?_⟩
    . have:w∈nonN:=by rw [hw];simp
      simp only [nonN,Finset.mem_sdiff,FmE,FmU,and_true,SmN] at this
      exact this
    . intro y hy
      have:y∈nonN:=Finset.mem_sdiff.mpr
        ⟨FmE.mpr ⟨hy.1,FmU y⟩,by simpa [SmN] using hy.2⟩
      rw [hw,FmS] at this;exact this
  choose opp hopp_spec hopp_uniq using hopp
  have hopp_invol:∀ v,opp (opp v)=v:=fun v =>
    (hopp_uniq (opp v) v ⟨(hopp_spec v).1.symm,fun h=>(hopp_spec v).2 h.symm⟩).symm
  have hne:Nonempty M.V:=Fintype.card_pos_iff.mp (by omega);obtain ⟨a0⟩:=hne;let b0:=opp a0;have hb0_ne:b0≠a0:=(hopp_spec a0).1
  have hrem1:((Finset.univ.erase a0).erase b0).Nonempty:=by
    rw [← Finset.card_pos,FcE (FmE.mpr ⟨hb0_ne,FmU b0⟩),FcE (FmU a0),FcU,hV]
    omega
  obtain ⟨a1,ha1_mem⟩:=hrem1;simp only [FmE,FmU,and_true] at ha1_mem;let b1:=opp a1;have hb1_ne_a1:b1≠a1:=(hopp_spec a1).1
  have hb1_ne_a0:b1≠a0:=fun h=>ha1_mem.1 (by have:=congrArg opp h;rwa [hopp_invol] at this)
  have hb1_ne_b0:b1≠b0:=fun h=>ha1_mem.2 (by have:=congrArg opp h;rwa [hopp_invol,hopp_invol] at this)
  let rem2:Finset M.V:=(((Finset.univ.erase a0).erase b0).erase a1).erase b1
  have hrem2_card:rem2.card=2:=by rw [FcE (by simp [hb1_ne_a1,hb1_ne_a0,hb1_ne_b0]),FcE (by simp [ha1_mem.1,ha1_mem.2]),FcE (by simp [hb0_ne]),FcE (FmU a0),FcU,hV]
  obtain ⟨a2,ha2_mem⟩:=Finset.card_pos.mp (by omega:0 < rem2.card);simp only [rem2,FmE,FmU,and_true] at ha2_mem;let b2:=opp a2;have hb2_ne_a2:b2≠a2:=(hopp_spec a2).1
  have hb2_ne_a0:b2≠a0:=fun h=>ha2_mem.2.2.1 (by have:=congrArg opp h;rwa [hopp_invol] at this)
  have hb2_ne_b0:b2≠b0:=fun h=>ha2_mem.2.2.2 (by have:=congrArg opp h;rwa [hopp_invol,hopp_invol] at this)
  have hb2_ne_a1:b2≠a1:=fun h=>ha2_mem.1 (by have:=congrArg opp h;rwa [hopp_invol] at this)
  have hb2_ne_b1:b2≠b1:=fun h=>ha2_mem.2.1 (by have:=congrArg opp h;rwa [hopp_invol,hopp_invol] at this)
  let idx:Fin 6→ M.V:=![a0,b0,a1,b1,a2,b2]
  have hidx_inj:Function.Injective idx:=by
    intro i j h
    fin_cases i<;>fin_cases j<;>simp [idx] at h ⊢ <;>
      first|rfl|exact absurd h hb0_ne.symm|exact absurd h hb0_ne
            | exact absurd h ha1_mem.2.symm|exact absurd h ha1_mem.2
            | exact absurd h ha1_mem.1.symm|exact absurd h ha1_mem.1
            | exact absurd h hb1_ne_a0.symm|exact absurd h hb1_ne_a0
            | exact absurd h hb1_ne_b0.symm|exact absurd h hb1_ne_b0
            | exact absurd h hb1_ne_a1.symm|exact absurd h hb1_ne_a1
            | exact absurd h ha2_mem.2.2.2.symm|exact absurd h ha2_mem.2.2.2
            | exact absurd h ha2_mem.2.2.1.symm|exact absurd h ha2_mem.2.2.1
            | exact absurd h ha2_mem.2.1.symm|exact absurd h ha2_mem.2.1
            | exact absurd h ha2_mem.1.symm|exact absurd h ha2_mem.1
            | exact absurd h hb2_ne_a0.symm|exact absurd h hb2_ne_a0
            | exact absurd h hb2_ne_b0.symm|exact absurd h hb2_ne_b0
            | exact absurd h hb2_ne_a1.symm|exact absurd h hb2_ne_a1
            | exact absurd h hb2_ne_b1.symm|exact absurd h hb2_ne_b1
            | exact absurd h hb2_ne_a2.symm|exact absurd h hb2_ne_a2
  have hidx_surj:Function.Surjective idx :=
    Finite.injective_iff_surjective_of_equiv (Fintype.equivFinOfCardEq hV).symm |>.mp (by
      intro i j h;exact hidx_inj h)
  have hidx_bij:Function.Bijective idx:=by rw [Fintype.bijective_iff_injective_and_card];exact ⟨hidx_inj,by simp [hV]⟩
  have hadj_cross:∀ i j:Fin 6,i.1 / 2≠j.1 / 2→ M.tG.Adj (idx i) (idx j):=by
    intro i j hij
    by_contra hna
    have hne_ij:idx i≠idx j:=hidx_inj.ne (fun h=>hij (by rw [h]))
    have heq:idx j=opp (idx i):=hopp_uniq (idx i) (idx j) ⟨hne_ij.symm,hna⟩
    fin_cases i<;>fin_cases j<;>simp [idx,b0,b1,b2,hopp_invol] at hij heq ⊢ <;>
      first|exact absurd heq hb0_ne|exact absurd heq hb0_ne.symm
            | exact absurd heq ha1_mem.2|exact absurd heq ha1_mem.2.symm
            | exact absurd heq ha1_mem.1|exact absurd heq ha1_mem.1.symm
            | exact absurd heq hb1_ne_a0|exact absurd heq hb1_ne_a0.symm
            | exact absurd heq hb1_ne_b0|exact absurd heq hb1_ne_b0.symm
            | exact absurd heq hb1_ne_a1|exact absurd heq hb1_ne_a1.symm
            | exact absurd heq ha2_mem.2.2.2|exact absurd heq ha2_mem.2.2.2.symm
            | exact absurd heq ha2_mem.2.2.1|exact absurd heq ha2_mem.2.2.1.symm
            | exact absurd heq ha2_mem.2.1|exact absurd heq ha2_mem.2.1.symm
            | exact absurd heq ha2_mem.1|exact absurd heq ha2_mem.1.symm
            | exact absurd heq hb2_ne_a0|exact absurd heq hb2_ne_a0.symm
            | exact absurd heq hb2_ne_b0|exact absurd heq hb2_ne_b0.symm
            | exact absurd heq hb2_ne_a1|exact absurd heq hb2_ne_a1.symm
            | exact absurd heq hb2_ne_b1|exact absurd heq hb2_ne_b1.symm
            | exact absurd heq hb2_ne_a2|exact absurd heq hb2_ne_a2.symm
  let OctPair:Type:={p:(K4×K4)×(Fin 3×Fin 3) // True};let Oct:Type:={f:Fin 6→ K4 // ∀ i j:Fin 6,i.1 / 2≠j.1 / 2→ f i≠f j}
  have hOct_card:Fintype.card Oct=96:=by
    have hsum:=Finset.card_eq_sum_card_fiberwise
      (s:=(Finset.univ:Finset Oct)) (t:=(Finset.univ:Finset (K4×K4)))
      (f:=fun x:Oct=>(x.1 0,x.1 1)) (fun _ _=>FmU _)
    have hfib:∀ p:K4×K4,(Finset.univ.filter (fun x:Oct=>(x.1 0,x.1 1)=p)).card=if p.1=p.2 then 18 else 2:=by
      intro p
      let T:Type:={q:(K4×K4)×(K4×K4) //
        p.1≠q.1.1∧p.1≠q.1.2∧p.1≠q.2.1∧p.1≠q.2.2 ∧p.2≠q.1.1∧p.2≠q.1.2∧p.2≠q.2.1∧p.2≠q.2.2 ∧q.1.1≠q.2.1∧q.1.1≠q.2.2∧q.1.2≠q.2.1∧q.1.2≠q.2.2}
      have hbij:(Finset.univ.filter (fun x:Oct=>(x.1 0,x.1 1)=p)).card=Fintype.card T:=by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun:=fun ⟨x,hx⟩ =>
              have hp:=(FmF.mp hx).2;have hp0:x.1 0=p.1:=congrArg Prod.fst hp;have hp1:x.1 1=p.2:=congrArg Prod.snd hp
              ⟨((x.1 2,x.1 3),(x.1 4,x.1 5)),⟨hp0▸x.2 0 2 (by decide),hp0▸x.2 0 3 (by decide),hp0▸x.2 0 4 (by decide),hp0▸x.2 0 5 (by decide),hp1▸x.2 1 2 (by decide),hp1▸x.2 1 3 (by decide),hp1▸x.2 1 4 (by decide),hp1▸x.2 1 5 (by decide),x.2 2 4 (by decide),x.2 2 5 (by decide),x.2 3 4 (by decide),x.2 3 5 (by decide)⟩⟩
            invFun:=fun q =>
              ⟨⟨![p.1,p.2,q.1.1.1,q.1.1.2,q.1.2.1,q.1.2.2],fun i j hij=>by
                  fin_cases i<;>fin_cases j<;>simp at hij ⊢ <;>
                    first|exact q.2.1|exact q.2.1.symm|exact q.2.2.1|exact q.2.2.1.symm
                          | exact q.2.2.2.1|exact q.2.2.2.1.symm|exact q.2.2.2.2.1|exact q.2.2.2.2.1.symm
                          | exact q.2.2.2.2.2.1|exact q.2.2.2.2.2.1.symm
                          | exact q.2.2.2.2.2.2.1|exact q.2.2.2.2.2.2.1.symm
                          | exact q.2.2.2.2.2.2.2.1|exact q.2.2.2.2.2.2.2.1.symm
                          | exact q.2.2.2.2.2.2.2.2.1|exact q.2.2.2.2.2.2.2.2.1.symm
                          | exact q.2.2.2.2.2.2.2.2.2.1|exact q.2.2.2.2.2.2.2.2.2.1.symm
                          | exact q.2.2.2.2.2.2.2.2.2.2.1|exact q.2.2.2.2.2.2.2.2.2.2.1.symm
                          | exact q.2.2.2.2.2.2.2.2.2.2.2.1|exact q.2.2.2.2.2.2.2.2.2.2.2.1.symm
                          | exact q.2.2.2.2.2.2.2.2.2.2.2.2|exact q.2.2.2.2.2.2.2.2.2.2.2.2.symm⟩,by simp⟩
            left_inv:=fun ⟨x,hx⟩=>by
              have hp:=(FmF.mp hx).2;have hp0:x.1 0=p.1:=congrArg Prod.fst hp;have hp1:x.1 1=p.2:=congrArg Prod.snd hp;apply Subtype.ext;apply Subtype.ext;funext i
              fin_cases i<;>simp [hp0,hp1]
            right_inv:=fun ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,_⟩=>rfl }
      rw [hbij];convert card_oct_fib p
    change (Finset.univ:Finset Oct).card=96;rw [hsum]
    rw [Finset.sum_congr rfl fun p _=>hfib p]
    exact sum_oct_fib_eq
  rw [← hOct_card,← Nat.card_eq_fintype_card]
  haveI:Finite Oct:=by infer_instance
  refine Nat.card_le_card_of_injective
    (fun φ : Pr4 M.tG =>
      (⟨fun i=>φ.1 (idx i),fun i j hij=>φ.2 _ _ (hadj_cross i j hij)⟩:Oct)) ?_
  intro φ₁ φ₂ hEq;apply Subtype.ext;funext x;obtain ⟨i,rfl⟩:=hidx_bij.2 x
  exact congrArg (fun p:Oct=>p.1 i) hEq
end M85
namespace M85
open Classical
local instance (M:CM):Fintype M.V:=M.fintypeV
local instance (M:CM):DecidableEq M.V:=M.decEqV
local instance (M:CM):Fintype M.D:=M.fintypeD
local instance (M:CM):DecidableEq M.D:=M.decEqD
def isT (M:CM):Prop :=
  M.iSim∧M.iSph∧M.tG.Preconnected∧M.aFT∧4≤ Fintype.card M.V
lemma nI0_pc (M:CM) (hconn:M.tG.Preconnected)
    (hV2:2≤ Fintype.card M.V):M.nI=0:=by
  unfold CM.nI;rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨v,hv⟩=>?_⟩
  have hne:∃ w:M.V,w≠v:=by
    by_contra hall;push Not at hall
    have:Fintype.card M.V≤ 1:=Fintype.card_le_one_iff.mpr fun a b=>(hall a).trans (hall b).symm
    omega
  obtain ⟨w,hwv⟩:=hne;obtain ⟨p⟩:=hconn v w
  cases p with
  | nil=>exact hwv rfl
  | cons hadj _ =>
    rcases hadj with ⟨d,hsrc,_⟩;exact hv d hsrc
lemma neD_pc (M:CM) (hconn:M.tG.Preconnected)
    (hV2:2≤ Fintype.card M.V):Nonempty M.D:=by
  obtain ⟨v⟩:=Fintype.card_pos_iff.mp (by omega:0 < Fintype.card M.V)
  have hne:∃ w:M.V,w≠v:=by
    by_contra hall;push Not at hall
    have:Fintype.card M.V≤ 1:=Fintype.card_le_one_iff.mpr fun a b=>(hall a).trans (hall b).symm
    omega
  obtain ⟨w,hwv⟩:=hne;obtain ⟨p⟩:=hconn v w
  cases p with
  | nil=>exact absurd rfl hwv
  | cons hadj _ =>
    rcases hadj with ⟨d,_,_⟩;exact ⟨d⟩
lemma nC1_pc (M:CM) (hconn:M.tG.Preconnected)
    (hV1:1≤ Fintype.card M.V):M.nC=1:=by
  unfold CM.nC;obtain ⟨v₀⟩:=Fintype.card_pos_iff.mp (by omega:0 < Fintype.card M.V)
  haveI:Subsingleton M.tG.ConnectedComponent:=⟨fun c₁ c₂=>by
    induction c₁ using SimpleGraph.ConnectedComponent.ind with|_ v =>
    induction c₂ using SimpleGraph.ConnectedComponent.ind with|_ w =>
    exact SimpleGraph.ConnectedComponent.sound (hconn v w)⟩
  haveI:Unique M.tG.ConnectedComponent :=
    uniqueOfSubsingleton (M.tG.connectedComponentMk v₀)
  exact Fintype.card_unique
lemma cDa_deg (M:CM) (hsimp:M.iSim) (v:M.V) :
    (Finset.univ.filter (fun d:M.D=>M.src d=v)).card=M.tG.degree v:=by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun d _=>M.dst d) ?_ ?_ ?_
  . intro d hd
    have hsrc:M.src d=v:=(FmF.mp hd).2;exact (SmN M.tG v (M.dst d)).mpr (hsrc▸M.aOD d)
  . intro d₁ h₁ d₂ h₂ hdst
    exact hsimp d₁ d₂ ((FmF.mp h₁).2.trans (FmF.mp h₂).2.symm) hdst
  . intro w hw
    have hadj:M.tG.Adj v w:=(SmN M.tG v w).mp hw;rcases hadj with ⟨d,hsrc,hdst⟩;exact ⟨d,FmF.mpr ⟨FmU d,hsrc⟩,hdst⟩
lemma nF3_D (M:CM) (htri:M.aFT) (hiso:M.nI=0) :
    3*M.nF=Fintype.card M.D:=by
  have hface_card:∀ d:M.D,(M.fO d).card=3:=by
    intro d;let d1:=M.fN d;let d2:=M.fN d1
    have hne01:d≠d1:=fun h=>M.no_loop d (by
      have:=congrArg M.src h;rw [M.sFN] at this;exact this.symm)
    have hne12:d1≠d2:=fun h=>M.no_loop d1 (by
      have h1:=congrArg M.src h;have h2:=M.sFN d1
      exact h2.symm.trans h1.symm)
    have hne20:d2≠d:=fun h=>M.no_loop d2 (by
      have:=congrArg M.src h
      have hs:M.src (M.fN d2)=M.dst d2:=M.sFN d2
      rw [htri.2.2 d] at hs;exact hs.symm.trans this.symm)
    have heq:M.fO d={d,d1,d2}:=by
      ext x;rw [M.mfO,pSn];simp only [FmI,FmS];constructor
      . rintro ⟨k,rfl⟩
        have hpow:∀ m:ℕ,(M.fN ^ m) d=(M.fN ^ (m % 3)) d:=by
          intro m;have hdiv:=Nat.div_add_mod m 3
          have h3:M.fN ^ 3=1:=by ext y;show M.fN (M.fN (M.fN y))=y;exact htri.2.2 y
          conv_lhs=>rw [← hdiv,pow_add,pow_mul,h3,one_pow,one_mul]
        rw [hpow k];have hlt:k % 3 < 3:=Nat.mod_lt k (by omega)
        interval_cases (k % 3)
        . left;rfl
        . right;left;rfl
        . right;right;rfl
      . rintro (rfl|rfl|rfl)
        . exact ⟨0,rfl⟩
        . exact ⟨1,rfl⟩
        . exact ⟨2,rfl⟩
    rw [heq,FcI (by simp [hne01,hne20.symm]),FcI (by simp [hne12]),FcS]
  have hpart:=Finset.card_eq_sum_card_fiberwise
    (s:=(Finset.univ:Finset M.D))
    (t:=(Finset.univ:Finset (Quotient (pS M.fN))))
    (f:=Quotient.mk (pS M.fN)) (fun _ _=>FmU _)
  have hfib:∀ q:Quotient (pS M.fN),(Finset.univ.filter (fun x:M.D=>Quotient.mk (pS M.fN) x=q)).card=3:=by
    intro q
    induction q using Quotient.ind with
    | _ d =>
      have heq:Finset.univ.filter (fun x:M.D=>Quotient.mk (pS M.fN) x =
          Quotient.mk (pS M.fN) d)=M.fO d:=by
        ext x;rw [FmF,M.mfO];simp only [FmU,true_and,Quotient.eq]
        exact ⟨fun h=>(pS M.fN).symm h,fun h=>(pS M.fN).symm h⟩
      rw [heq,hface_card d]
  have hsum:Fintype.card M.D=3*nO M.fN:=by change (Finset.univ:Finset M.D).card=_;rw [hpart];simp [hfib,nO,mul_comm]
  unfold CM.nF;omega
lemma nE_isT (M:CM) (hT:isT M) :
    M.nE=3*Fintype.card M.V - 6:=by
  obtain ⟨_,hsph,hconn,htri,hV4⟩:=hT;have hiso:=nI0_pc M hconn (by omega);have hC:=nC1_pc M hconn (by omega);have h3F:=nF3_D M htri hiso;have h2E:=M.e2;unfold CM.iSph at hsph;omega
def iFT (M:CM) (u v w:M.V):Prop :=
  ∃ d:M.D,(M.src d=u∧M.dst d=v∧M.dst (M.fN d)=w) ∨(M.src d=v∧M.dst d=u∧M.dst (M.fN d)=w)
def hST (M:CM):Prop :=
  ∃ u v w:M.V,M.tG.Adj u v∧M.tG.Adj v w∧M.tG.Adj w u ∧¬ iFT M u v w
lemma fN2_rri (M:CM) (htri:M.aFT) (d:M.D) :
    M.fN (M.fN d)=M.rev (M.rot⁻¹ d):=by
  have h1:M.rot (M.rev (M.fN (M.fN d)))=d:=htri.2.2 d
  have h2:M.rev (M.fN (M.fN d))=M.rot⁻¹ d:=by
    apply M.rot.injective;rw [h1]
    exact (show M.rot (M.rot⁻¹ d)=d by rw [← Pma,mul_inv_cancel];rfl).symm
  rw [← h2,M.rI]
lemma dFN_ri (M:CM) (htri:M.aFT) (d:M.D) :
    M.dst (M.fN d)=M.dst (M.rot⁻¹ d):=by
  have h:=M.sFN (M.fN d);rw [fN2_rri M htri d] at h;exact h.symm
lemma fNr_rot (M:CM) (d:M.D) :
    M.fN (M.rev d)=M.rot d:=by
  simp [CM.fN,M.rI]
lemma dg4_nst (M:CM) (hT:isT M)
    (hV5:5≤ Fintype.card M.V) (hno:¬ hST M) (v:M.V) :
    4≤ M.tG.degree v:=by
  obtain ⟨hsimp,hsph,hconn,htri,hV4⟩:=hT;have hiso:=nI0_pc M hconn (by omega)
  have hv_ex:∃ d₀:M.D,M.src d₀=v:=by
    by_contra hnone;push Not at hnone
    have hpos:0 < M.nI:=Fintype.card_pos_iff.mpr ⟨⟨v,hnone⟩⟩;omega
  obtain ⟨d₀,hd₀⟩:=hv_ex
  have hdeg_pos:1≤ M.tG.degree v:=by rw [← cDa_deg M hsimp v];exact Finset.card_pos.mpr ⟨d₀,FmF.mpr ⟨FmU d₀,hd₀⟩⟩
  have hclosed_all:∀ A:Finset M.D,d₀∈A →
      (∀ d∈A,M.fN d∈A)→ (∀ d∈A,M.rev d∈A) →
      ∀ x:M.V,∃ d∈A,M.src d=x:=by
    intro A hd0A hfnA hrevA x
    have hx_ex:∃ dx:M.D,M.src dx=x:=by
      by_contra hnone;push Not at hnone
      have hpos:0 < M.nI:=Fintype.card_pos_iff.mpr ⟨⟨x,hnone⟩⟩;omega
    obtain ⟨dx,hdx⟩:=hx_ex
    have hinv:∀ d₁ d₂:M.D,(pS M.fN).r d₁ d₂→ (d₁∈A↔ d₂∈A):=by
      intro d₁ d₂ hr;obtain ⟨k,rfl⟩:=(pSn M.fN d₁ d₂).mp hr
      have hpow:∀ m:ℕ,∀ y:M.D,y∈A→ (M.fN ^ m) y∈A:=by
        intro m;induction m with
        | zero=>intro y hy;exact hy
        | succ m ih=>intro y hy;rw [pow_succ',Pma];exact hfnA _ (ih y hy)
      have hinv_pow:∀ m:ℕ,∀ y:M.D,(M.fN ^ m) y∈A→ y∈A:=by
        intro m y hy
        have h3:M.fN ^ 3=1:=by ext z;show M.fN (M.fN (M.fN z))=z;exact htri.2.2 z
        have h2m:=hpow (2*m) ((M.fN ^ m) y) hy
        rw [← Pma,← pow_add,show 2*m+m=3*m by omega,pow_mul,h3,one_pow] at h2m
        exact h2m
      exact ⟨hpow k d₁,hinv_pow k d₁⟩
    let qInA:Quotient (pS M.fN)→ Prop :=
      Quotient.lift (fun d=>d∈A) (fun d₁ d₂ hr=>propext (hinv d₁ d₂ hr))
    have hreach:=M.dConn hconn
      (Quotient.mk (pS M.fN) d₀) (Quotient.mk (pS M.fN) dx)
    have hdxA:qInA (Quotient.mk (pS M.fN) dx):=by
      have hgen:∀ f1 f2,Relation.ReflTransGen M.dAdj f1 f2→ qInA f1→ qInA f2:=by
        intro f1 f2 hr
        induction hr with
        | refl=>intro h;exact h
        | @tail u z _ huz ih =>
          intro h1;have hu:=ih h1;rcases huz with ⟨e,he1,he2⟩;rw [← he2];rw [← he1] at hu;exact hrevA e hu
      exact hgen _ _ hreach hd0A
    exact ⟨dx,hdxA,hdx⟩
  by_contra hlt4
  push Not at hlt4;have hrot1:M.rot d₀≠d₀:=htri.2.1 d₀
  have hne1:M.tG.degree v≠1:=by
    intro h1
    have hcard:(Finset.univ.filter (fun d:M.D=>M.src d=v)).card=1:=by rw [cDa_deg M hsimp v,h1]
    have hmem1:d₀∈Finset.univ.filter (fun d:M.D=>M.src d=v):=by simp [hd₀]
    have hmem2:M.rot d₀∈Finset.univ.filter (fun d:M.D=>M.src d=v):=by simp [M.sR,hd₀]
    exact hrot1 (Finset.card_le_one.mp hcard.le _ hmem2 _ hmem1)
  have hrot2:M.rot (M.rot d₀)≠d₀:=by
    intro hrot;let d₁:=M.rot d₀
    have hd₁_src:M.src d₁=v:=by rw [M.sR,hd₀]
    have hrot_inv0:M.rot⁻¹ d₀=d₁:=by
      apply M.rot.injective
      rw [show M.rot (M.rot⁻¹ d₀)=d₀ by rw [← Pma,mul_inv_cancel];rfl]
      exact hrot.symm
    have hrot_inv1:M.rot⁻¹ d₁=d₀:=by
      apply M.rot.injective
      rw [show M.rot (M.rot⁻¹ d₁)=d₁ by rw [← Pma,mul_inv_cancel];rfl]
    let e0:=M.fN d₀;let e1:=M.fN d₁;have he0_src:M.src e0=M.dst d₀:=M.sFN d₀
    have he0_dst:M.dst e0=M.dst d₁:=by rw [dFN_ri M htri d₀,hrot_inv0]
    have he1_src:M.src e1=M.dst d₁:=M.sFN d₁
    have he1_dst:M.dst e1=M.dst d₀:=by rw [dFN_ri M htri d₁,hrot_inv1]
    have hrev_e0:M.rev e0=e1:=hsimp _ _ (by change M.dst e0=M.src e1;rw [he0_dst,he1_src])
      (by change M.src (M.rev (M.rev e0))=M.dst e1;rw [M.rI,he0_src,he1_dst])
    have hrev_e1:M.rev e1=e0:=by rw [← hrev_e0,M.rI]
    have hfn_e0:M.fN e0=M.rev d₁:=by rw [show M.fN e0=M.fN (M.fN d₀) from rfl,fN2_rri M htri d₀,hrot_inv0]
    have hfn_e1:M.fN e1=M.rev d₀:=by rw [show M.fN e1=M.fN (M.fN d₁) from rfl,fN2_rri M htri d₁,hrot_inv1]
    let A:Finset M.D:={d₀,d₁,M.rev d₀,M.rev d₁,e0,e1}
    have hfnA:∀ d∈A,M.fN d∈A:=by
      intro d hd;simp only [A,FmI,FmS] at hd ⊢;rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
      . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      . rw [fNr_rot];exact Or.inr (Or.inl rfl)
      . rw [fNr_rot];exact Or.inl hrot
      . rw [hfn_e0];exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      . rw [hfn_e1];exact Or.inr (Or.inr (Or.inl rfl))
    have hrevA:∀ d∈A,M.rev d∈A:=by
      intro d hd;simp only [A,FmI,FmS] at hd ⊢;rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
      . exact Or.inr (Or.inr (Or.inl rfl))
      . exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      . rw [M.rI];exact Or.inl rfl
      . rw [M.rI];exact Or.inr (Or.inl rfl)
      . rw [hrev_e0];exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      . rw [hrev_e1];exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hsub:(Finset.univ:Finset M.V)⊆{v,M.dst d₀,M.dst d₁}:=by
      intro x _;obtain ⟨d,hdA,rfl⟩:=hclosed_all A (by simp [A]) hfnA hrevA x;simp only [A,FmI,FmS] at hdA
      rcases hdA with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [hd₀,hd₁_src,CM.dst,he0_src,he1_src]
    have hcard:=Finset.card_le_card hsub
    have hle3:({v,M.dst d₀,M.dst d₁} : Finset M.V).card≤ 3 :=
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
    rw [FcU] at hcard;omega
  have hdeg3:M.tG.degree v=3:=by
    have hne2:M.tG.degree v≠2:=by
      intro h2
      have hcard:(Finset.univ.filter (fun d:M.D=>M.src d=v)).card=2:=by rw [cDa_deg M hsimp v,h2]
      have hm0:d₀∈Finset.univ.filter (fun d:M.D=>M.src d=v):=by simp [hd₀]
      have hm1:M.rot d₀∈Finset.univ.filter (fun d:M.D=>M.src d=v):=by simp [M.sR,hd₀]
      have hm2:M.rot (M.rot d₀)∈Finset.univ.filter (fun d:M.D=>M.src d=v):=by simp [M.sR,hd₀]
      have hsub:({d₀,M.rot d₀} : Finset M.D)⊆Finset.univ.filter (fun d:M.D=>M.src d=v):=by intro x hx;simp only [FmI,FmS] at hx;rcases hx with rfl|rfl<;>assumption
      have heq:=Finset.eq_of_subset_of_card_le hsub (by
        rw [FcI (by simp [hrot1.symm]),FcS];omega)
      rw [← heq] at hm2;simp only [FmI,FmS] at hm2;rcases hm2 with h|h
      . exact hrot2 h
      . exact hrot1 (M.rot.injective h)
    omega
  let d₁:=M.rot d₀;let d₂:=M.rot d₁
  have hrot3:M.rot d₂=d₀:=by
    have hcard:(Finset.univ.filter (fun d:M.D=>M.src d=v)).card=3:=by rw [cDa_deg M hsimp v,hdeg3]
    have hne01:d₀≠d₁:=hrot1.symm
    have hne12:d₁≠d₂:=fun h=>hrot1 (M.rot.injective h.symm)
    have hne02:d₀≠d₂:=hrot2.symm
    have hsub:({d₀,d₁,d₂} : Finset M.D)⊆Finset.univ.filter (fun d:M.D=>M.src d=v):=by intro x hx;simp only [FmI,FmS] at hx;rcases hx with rfl|rfl|rfl<;>simp [d₁,d₂,M.sR,hd₀]
    have hcard3:({d₀,d₁,d₂} : Finset M.D).card=3:=by rw [FcI (by simp [hne01,hne02]),FcI (by simp [hne12]),FcS]
    have heq:=Finset.eq_of_subset_of_card_le hsub (by omega)
    have hm3:M.rot d₂∈Finset.univ.filter (fun d:M.D=>M.src d=v):=by simp [d₁,d₂,M.sR,hd₀]
    rw [← heq] at hm3;simp only [FmI,FmS] at hm3;rcases hm3 with h|h|h
    . exact h
    . exact absurd (M.rot.injective h) hne02.symm
    . exact absurd (M.rot.injective h) hne12.symm
  let a:=M.dst d₀;let b:=M.dst d₁;let c:=M.dst d₂
  have hri0:M.rot⁻¹ d₀=d₂:=by
    apply M.rot.injective;rw [show M.rot (M.rot⁻¹ d₀)=d₀ by
      rw [← Pma,mul_inv_cancel];rfl];exact hrot3.symm
  have hri1:M.rot⁻¹ d₁=d₀:=by
    apply M.rot.injective;rw [show M.rot (M.rot⁻¹ d₁)=d₁ by
      rw [← Pma,mul_inv_cancel];rfl]
  have hri2:M.rot⁻¹ d₂=d₁:=by
    apply M.rot.injective;rw [show M.rot (M.rot⁻¹ d₂)=d₂ by
      rw [← Pma,mul_inv_cancel];rfl]
  let e0:=M.fN d₀;let e1:=M.fN d₁;let e2:=M.fN d₂;have he0_s:M.src e0=a:=M.sFN d₀
  have he0_d:M.dst e0=c:=by rw [dFN_ri M htri d₀,hri0]
  have he1_s:M.src e1=b:=M.sFN d₁
  have he1_d:M.dst e1=a:=by rw [dFN_ri M htri d₁,hri1]
  have he2_s:M.src e2=c:=M.sFN d₂
  have he2_d:M.dst e2=b:=by rw [dFN_ri M htri d₂,hri2]
  have hab:M.tG.Adj a b:=(he1_s▸he1_d▸M.aOD e1).symm;have hbc:M.tG.Adj b c:=(he2_s▸he2_d▸M.aOD e2).symm;have hca:M.tG.Adj c a:=(he0_s▸he0_d▸M.aOD e0).symm
  have hfac:iFT M a b c:=by
    by_contra hnf
    exact hno ⟨a,b,c,hab,hbc,hca,hnf⟩
  have hfn_e0:M.fN e0=M.rev d₂:=by rw [show M.fN e0=M.fN (M.fN d₀) from rfl,fN2_rri M htri d₀,hri0]
  have hfn_e1:M.fN e1=M.rev d₀:=by rw [show M.fN e1=M.fN (M.fN d₁) from rfl,fN2_rri M htri d₁,hri1]
  have hfn_e2:M.fN e2=M.rev d₁:=by rw [show M.fN e2=M.fN (M.fN d₂) from rfl,fN2_rri M htri d₂,hri2]
  have hvc:v≠c:=fun h=>M.no_loop d₂ (by
    change c=M.src d₂;rw [M.sR,M.sR,hd₀];exact h.symm)
  have hre_fn:M.fN (M.rev e1)=M.rev e2∧M.fN (M.rev e2)=M.rev e0 ∧M.fN (M.rev e0)=M.rev e1:=by
    rcases hfac with ⟨df,⟨hs,hd,h3⟩|⟨hs,hd,h3⟩⟩
    . have hdf:df=M.rev e1:=hsimp _ _ (by change M.src df=M.dst e1;rw [hs,he1_d])
        (by change M.dst df=M.src (M.rev (M.rev e1));rw [M.rI,hd,he1_s])
      rw [hdf] at h3
      have hfn1:M.fN (M.rev e1)=M.rev e2:=hsimp _ _
        (by rw [M.sFN];change M.src (M.rev (M.rev e1))=M.dst e2;rw [M.rI,he1_s,he2_d])
        (by rw [h3];change c=M.src (M.rev (M.rev e2));rw [M.rI,he2_s])
      have hfn2:M.fN (M.rev e2)=M.rev e0:=by
        rw [← hfn1]
        have hs':M.src (M.fN (M.fN (M.rev e1)))=c:=by rw [M.sFN,hfn1];change M.src (M.rev (M.rev e2))=c;rw [M.rI,he2_s]
        have hd':M.dst (M.fN (M.fN (M.rev e1)))=a:=by
          have:=M.sFN (M.fN (M.fN (M.rev e1)))
          rw [htri.2.2 (M.rev e1)] at this;rw [← this];exact he1_d
        exact hsimp _ _ (by rw [hs'];exact he0_d.symm)
          (by rw [hd'];change a=M.src (M.rev (M.rev e0));rw [M.rI,he0_s])
      have hfn3:M.fN (M.rev e0)=M.rev e1:=by rw [← hfn2,← hfn1,htri.2.2]
      exact ⟨hfn1,hfn2,hfn3⟩
    . have hdf:df=e1:=hsimp _ _ (hs.trans he1_s.symm) (hd.trans he1_d.symm)
      rw [hdf,hfn_e1] at h3
      have:M.dst (M.rev d₀)=v:=by simp [CM.dst,M.rI,hd₀]
      exact absurd (this.symm.trans h3) hvc
  let A:Finset M.D:={d₀,d₁,d₂,M.rev d₀,M.rev d₁,M.rev d₂,e0,e1,e2,M.rev e0,M.rev e1,M.rev e2}
  have hfnA:∀ d∈A,M.fN d∈A:=by
    intro d hd;simp only [A,FmI,FmS] at hd ⊢
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [d₁,d₂,e0,e1,e2,fNr_rot,hrot3,hfn_e0,hfn_e1,hfn_e2,hre_fn.1,hre_fn.2.1,hre_fn.2.2]
  have hrevA:∀ d∈A,M.rev d∈A:=by
    intro d hd;simp only [A,FmI,FmS] at hd ⊢
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [M.rI]
  have hsub:(Finset.univ:Finset M.V)⊆{v,a,b,c}:=by
    intro x _;obtain ⟨d,hdA,rfl⟩:=hclosed_all A (by simp [A]) hfnA hrevA x;have hse0:M.src (M.rev e0)=c:=he0_d;have hse1:M.src (M.rev e1)=a:=he1_d;have hse2:M.src (M.rev e2)=b:=he2_d;simp only [A,FmI,FmS] at hdA
    rcases hdA with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [CM.dst,hd₀,d₁,d₂,M.sR,a,b,c,he0_s,he1_s,he2_s,hse0,hse1,hse2]
  have hcard:=Finset.card_le_card hsub
  have hle4:({v,a,b,c} : Finset M.V).card≤ 4 :=
    le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
      (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
        (le_trans (Finset.card_insert_le _ _) (by simp)))))
  rw [FcU] at hcard;omega
lemma aFT_c (M:CM) (hiso:M.nI=0)
    (h3:∀ d:M.D,M.fN (M.fN (M.fN d))=d):M.aFT:=by
  refine ⟨hiso,fun d hrot=>?_,h3⟩
  have hfn:M.fN (M.rev d)=d:=by rw [fNr_rot,hrot]
  have hs:M.src (M.fN d)=M.dst d:=M.sFN d
  have hd:M.dst (M.fN d)=M.dst d:=by
    have:=M.sFN (M.fN (M.fN (M.rev d)))
    rw [h3 (M.rev d),hfn] at this;exact this.symm
  exact M.no_loop (M.fN d) (hd.trans hs.symm)
set_option maxHeartbeats 1600000 in
theorem sts (M:CM) (hT:isT M) (hV5:5≤ Fintype.card M.V)
    (hsep:hST M) :
    ∃ M0 M1:CM,isT M0∧isT M1 ∧Fintype.card M0.V+Fintype.card M1.V=Fintype.card M.V+3 ∧Fintype.card M0.V < Fintype.card M.V∧Fintype.card M1.V < Fintype.card M.V ∧Nat.card (Pr4 M.tG)*24 ≤
        Nat.card (Pr4 M0.tG)*Nat.card (Pr4 M1.tG):=by
  obtain ⟨hsimp,hsph,hconn,htri,hV4⟩:=hT;obtain ⟨u,v,w,huv,hvw,hwu,hnf⟩:=hsep;have hiso:=nI0_pc M hconn (by omega);have hD:=neD_pc M hconn (by omega);have hC:=nC1_pc M hconn (by omega);have hnb:∀ d:M.D,¬ (pS M.fN).r d (M.rev d):=M.aFT_nsfr htri;have hne_uv:u≠v:=M.tG.ne_of_adj huv;have hne_vw:v≠w:=M.tG.ne_of_adj hvw
  have hne_wu:w≠u:=M.tG.ne_of_adj hwu;rcases huv with ⟨duv,hduv_s,hduv_d⟩;rcases hvw with ⟨dvw,hdvw_s,hdvw_d⟩;rcases hwu with ⟨dwu,hdwu_s,hdwu_d⟩;let dvu:=M.rev duv;let dwv:=M.rev dvw;let duw:=M.rev dwu;have hdvu_s:M.src dvu=v:=hduv_d
  have hdvu_d:M.dst dvu=u:=by simp [dvu,CM.dst,M.rI,hduv_s]
  have hdwv_s:M.src dwv=w:=hdvw_d
  have hdwv_d:M.dst dwv=v:=by simp [dwv,CM.dst,M.rI,hdvw_s]
  have hduw_s:M.src duw=u:=hdwu_d
  have hduw_d:M.dst duw=w:=by simp [duw,CM.dst,M.rI,hdwu_s]
  let Tset:Finset M.V:={u,v,w};let Td:Finset M.D:={duv,dvu,dvw,dwv,dwu,duw}
  let inC:M.D→ ZMod 2:=fun d=>if d∈Td then 1 else 0
  have hTr:∀ d:M.D,M.rev d∈Td↔ d∈Td:=by
    intro d;simp only [Td,FmI,FmS];constructor
    . rintro (h|h|h|h|h|h)
      . rw [← M.rI d,h];right;left;rfl
      . rw [← M.rI d,h];left;exact M.rI duv
      . rw [← M.rI d,h];right;right;right;left;rfl
      . rw [← M.rI d,h];right;right;left;exact M.rI dvw
      . rw [← M.rI d,h];right;right;right;right;right;rfl
      . rw [← M.rI d,h];right;right;right;right;left;exact M.rI dwu
    . rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;>
        simp [dvu,dwv,duw,M.rI]
  have hsym:∀ d,inC (M.rev d)=inC d:=fun d=>by simp [inC,hTr]
  have hTa:∀ x:M.V,Finset.univ.filter (fun d:M.D=>M.src d=x∧d∈Td) =
      if x=u then {duv,duw} else if x=v then {dvu,dvw} else if x=w then {dwv,dwu} else ∅:=by
    intro x;ext d;simp only [FmF,FmU,true_and]
    split_ifs with h1 h2 h3
    . subst h1
      simp only [Td,FmI,FmS];constructor
      . rintro ⟨hs,rfl|rfl|rfl|rfl|rfl|rfl⟩
        . exact Or.inl rfl
        . exact absurd (hdvu_s.symm.trans hs) hne_uv.symm
        . exact absurd (hdvw_s.symm.trans hs) hne_uv.symm
        . exact absurd (hdwv_s.symm.trans hs) hne_wu
        . exact absurd (hdwu_s.symm.trans hs) hne_wu
        . exact Or.inr rfl
      . rintro (rfl|rfl)<;>simp [hduv_s,hduw_s]
    . subst h2
      simp only [Td,FmI,FmS];constructor
      . rintro ⟨hs,rfl|rfl|rfl|rfl|rfl|rfl⟩
        . exact absurd (hduv_s.symm.trans hs) hne_uv
        . exact Or.inl rfl
        . exact Or.inr rfl
        . exact absurd (hdwv_s.symm.trans hs) hne_vw.symm
        . exact absurd (hdwu_s.symm.trans hs) hne_vw.symm
        . exact absurd (hduw_s.symm.trans hs) hne_uv
      . rintro (rfl|rfl)<;>simp [hdvu_s,hdvw_s]
    . subst h3
      simp only [Td,FmI,FmS];constructor
      . rintro ⟨hs,rfl|rfl|rfl|rfl|rfl|rfl⟩
        . exact absurd (hduv_s.symm.trans hs) hne_wu.symm
        . exact absurd (hdvu_s.symm.trans hs) hne_vw
        . exact absurd (hdvw_s.symm.trans hs) hne_vw
        . exact Or.inl rfl
        . exact Or.inr rfl
        . exact absurd (hduw_s.symm.trans hs) hne_wu.symm
      . rintro (rfl|rfl)<;>simp [hdwv_s,hdwu_s]
    . simp only [Td,FmI,FmS,Finset.notMem_empty,iff_false]
      rintro ⟨hs,rfl|rfl|rfl|rfl|rfl|rfl⟩
      . exact h1 (hs.symm.trans hduv_s)
      . exact h2 (hs.symm.trans hdvu_s)
      . exact h2 (hs.symm.trans hdvw_s)
      . exact h3 (hs.symm.trans hdwv_s)
      . exact h3 (hs.symm.trans hdwu_s)
      . exact h1 (hs.symm.trans hduw_s)
  have hne_u:duv≠duw:=fun h=>hne_vw (hduv_d.symm.trans ((congrArg M.dst h).trans hduw_d))
  have hne_v:dvu≠dvw:=fun h=>hne_wu ((hdvw_d.symm.trans ((congrArg M.dst h.symm).trans hdvu_d)))
  have hne_w:dwv≠dwu:=fun h=>hne_uv (hdwu_d.symm.trans ((congrArg M.dst h.symm).trans hdwv_d))
  have heven:∀ x:M.V,∑ d∈Finset.univ.filter (fun d:M.D=>M.src d=x),inC d=0:=by
    intro x
    have hsum : ∑ d∈Finset.univ.filter (fun d:M.D=>M.src d=x),inC d =
        ∑ _d∈Finset.univ.filter (fun d:M.D=>M.src d=x∧d∈Td),(1:ZMod 2):=by
      simp only [inC,Finset.sum_ite,Finset.sum_const_zero,add_zero];congr 1;ext d;simp [and_assoc]
    rw [hsum,hTa x]
    split_ifs
    . rw [Finset.sum_pair hne_u];decide
    . rw [Finset.sum_pair hne_v];decide
    . rw [Finset.sum_pair hne_w];decide
    . simp
  obtain ⟨side,hside⟩:=M.csc hsph hiso hconn hD hnb inC hsym heven
  let sideD:M.D→ ZMod 2:=fun d=>side (Quotient.mk (pS M.fN) d)
  have hsF:∀ d:M.D,sideD (M.fN d)=sideD d:=fun d=>by
    dsimp [sideD];congr 1;exact Quotient.sound ⟨-1,by simp [Pma]⟩
  have hsV:∀ d:M.D,sideD (M.rev d)=sideD d+inC d:=fun d=>by
    have h:=hside d
    have h2:sideD d+(sideD d+sideD (M.rev d))=sideD d+inC d:=by rw [h]
    rw [← add_assoc,z2as,zero_add] at h2;exact h2
  have hsR:∀ d:M.D,sideD (M.rot d)=sideD d+inC d:=fun d=>by
    rw [← fNr_rot,hsF,hsV]
  have hsCO:∀ d₁ d₂:M.D,M.src d₁∉Tset→ M.src d₁=M.src d₂→ sideD d₁=sideD d₂:=by
    intro d₁ d₂ hout hsrc;obtain ⟨k,rfl⟩:=(pSn M.rot d₁ d₂).mp (M.vC d₁ d₂ hsrc)
    have hstep:∀ d:M.D,M.src d∉Tset→ sideD (M.rot d)=sideD d:=by
      intro d hd
      have hnotT:d∉Td:=by
        intro hmem
        have:d∈Finset.univ.filter (fun x:M.D=>M.src x=M.src d∧x∈Td):=by simp [hmem]
        rw [hTa (M.src d)] at this
        have h1:M.src d≠u:=fun h=>hd (by simp [Tset,h])
        have h2:M.src d≠v:=fun h=>hd (by simp [Tset,h])
        have h3:M.src d≠w:=fun h=>hd (by simp [Tset,h])
        simp [h1,h2,h3] at this
      rw [hsR,show inC d=0 by simp [inC,hnotT],add_zero]
    have hpow:∀ m:ℕ,sideD ((M.rot ^ m) d₁)=sideD d₁∧M.src ((M.rot ^ m) d₁)=M.src d₁:=by
      intro m
      induction m with
      | zero=>exact ⟨rfl,rfl⟩
      | succ m ih =>
        rw [pow_succ',Pma];exact ⟨(hstep _ (ih.2.symm▸hout)).trans ih.1,by rw [M.sR,ih.2]⟩
    exact (hpow k).1.symm
  have hpair_opp:∀ t₁ t₂:M.D,t₁≠t₂→ M.src t₁=M.src t₂ →
      t₁∈Td→ t₂∈Td →
      (∀ d:M.D,M.src d=M.src t₁→ d∈Td→ d=t₁∨d=t₂) →
      sideD t₁≠sideD t₂:=by
    intro t₁ t₂ hne hsrc ht1 ht2 honly;obtain ⟨k,hk⟩:=(pSn M.rot t₁ t₂).mp (M.vC t₁ t₂ hsrc)
    have hpos:0 < k:=by
      cases k with
      | zero=>exact absurd hk hne
      | succ k'=>omega
    have hex:∃ m:ℕ,0 < m∧(M.rot ^ m) t₁∈Td:=⟨k,hpos,hk▸ht2⟩;let m:=Nat.find hex;have hm_pos:0 < m:=(Nat.find_spec hex).1;have hm_in:(M.rot ^ m) t₁∈Td:=(Nat.find_spec hex).2
    have hm_min:∀ j,0 < j→ j < m→ (M.rot ^ j) t₁∉Td:=fun j hj1 hj2 =>
      fun h=>Nat.find_min hex hj2 ⟨hj1,h⟩
    have hside_walk:∀ j,1≤ j→ j≤ m→ sideD ((M.rot ^ j) t₁)=sideD t₁+1:=by
      intro j hj1
      induction j with
      | zero=>omega
      | succ j ih =>
        intro hjle
        by_cases hj0:j=0
        . subst hj0
          change sideD (M.rot t₁)=sideD t₁+1
          rw [hsR,show inC t₁=1 by simp [inC,ht1]]
        . have hnotT:(M.rot ^ j) t₁∉Td:=hm_min j (by omega) (by omega)
          rw [pow_succ',Pma,hsR,show inC ((M.rot ^ j) t₁)=0 by simp [inC,hnotT],add_zero]
          exact ih (by omega) (by omega)
    have hsrc_m:M.src ((M.rot ^ m) t₁)=M.src t₁:=by
      clear hm_pos hm_in hm_min hside_walk
      induction m with
      | zero=>rfl
      | succ j ih=>rw [pow_succ',Pma,M.sR,ih]
    have hm_side:=hside_walk m hm_pos le_rfl;rcases honly ((M.rot ^ m) t₁) hsrc_m hm_in with heq1|heq2
    . rw [heq1] at hm_side
      exact False.elim (z2na1 (sideD t₁) hm_side)
    . rw [heq2] at hm_side
      intro heq;rw [← heq] at hm_side;exact z2na1 (sideD t₁) hm_side
  have hopp_u:sideD duv≠sideD duw:=hpair_opp duv duw hne_u (hduv_s.trans hduw_s.symm)
    (by simp [Td]) (by simp [Td]) (fun d hs hT=>by
      have:d∈Finset.univ.filter (fun x:M.D=>M.src x=u∧x∈Td):=by simp [hs,hduv_s,hT]
      rw [hTa u] at this;simpa using this)
  have hopp_v:sideD dvu≠sideD dvw:=hpair_opp dvu dvw hne_v (hdvu_s.trans hdvw_s.symm)
    (by simp [Td]) (by simp [Td]) (fun d hs hT=>by
      have:d∈Finset.univ.filter (fun x:M.D=>M.src x=v∧x∈Td):=by simp [hs,hdvu_s,hT]
      rw [hTa v] at this;simp [hne_uv.symm] at this;exact this)
  have hopp_w:sideD dwv≠sideD dwu:=hpair_opp dwv dwu hne_w (hdwv_s.trans hdwu_s.symm)
    (by simp [Td]) (by simp [Td]) (fun d hs hT=>by
      have:d∈Finset.univ.filter (fun x:M.D=>M.src x=w∧x∈Td):=by simp [hs,hdwv_s,hT]
      rw [hTa w] at this;simp [hne_wu,hne_vw.symm] at this;exact this)
  have hside_T:∀ d∈Td,sideD (M.rev d)=sideD d+1:=fun d hd=>by
    rw [hsV];simp [inC,hd]
  have hs_uv_vw:sideD duv=sideD dvw:=by have h1:sideD dvu=sideD duv+1:=hside_T duv (by simp [Td]);have h2:sideD dvw=sideD dvu+1:=(z2n_a1 _ _).mp hopp_v;rw [h2,h1,z2a11]
  have hs_vw_wu:sideD dvw=sideD dwu:=by have h1:sideD dwv=sideD dvw+1:=hside_T dvw (by simp [Td]);have h2:sideD dwu=sideD dwv+1:=(z2n_a1 _ _).mp hopp_w;rw [h2,h1,z2a11]
  have hs_dvu:sideD dvu=sideD duv+1:=hside_T duv (by simp [Td])
  have hs_dwv:sideD dwv=sideD duv+1:=by rw [hs_uv_vw];exact hside_T dvw (by simp [Td])
  have hs_duw:sideD duw=sideD duv+1:=by rw [hs_uv_vw,hs_vw_wu];exact hside_T dwu (by simp [Td])
  let ptn:M.D→ M.D:=fun d =>
    if d=duv then duw else if d=duw then duv
    else if d=dvu then dvw else if d=dvw then dvu
    else if d=dwv then dwu else if d=dwu then dwv
    else d
  have h6ne:duv≠dvu∧duv≠dvw∧duv≠dwv∧duv≠dwu∧duv≠duw ∧dvu≠dvw∧dvu≠dwv∧dvu≠dwu∧dvu≠duw ∧dvw≠dwv∧dvw≠dwu∧dvw≠duw ∧dwv≠dwu∧dwv≠duw∧dwu≠duw:=by
    refine ⟨?_,?_,?_,?_,hne_u,hne_v,?_,?_,?_,?_,?_,?_,hne_w,?_,?_⟩ <;>
      intro h<;>have hs:=congrArg M.src h <;>
      simp only [hduv_s,hdvu_s,hdvw_s,hdwv_s,hdwu_s,hduw_s] at hs <;>
      first|exact hne_uv hs|exact hne_uv hs.symm
            | exact hne_vw hs|exact hne_vw hs.symm
            | exact hne_wu hs|exact hne_wu hs.symm
  have hpartner_invol:∀ d,ptn (ptn d)=d:=by
    intro d;dsimp only [ptn]
    by_cases h1:d=duv;· subst h1;simp [h6ne]
    by_cases h2:d=duw;· subst h2;simp [h6ne,Ne.symm]
    by_cases h3:d=dvu;· subst h3;simp [h6ne,Ne.symm]
    by_cases h4:d=dvw;· subst h4;simp [h6ne,Ne.symm]
    by_cases h5:d=dwv;· subst h5;simp [h6ne,Ne.symm]
    by_cases h6:d=dwu;· subst h6;simp [h6ne,Ne.symm]
    simp [h1,h2,h3,h4,h5,h6]
  have hpartner_src:∀ d,M.src (ptn d)=M.src d:=by
    intro d;dsimp only [ptn]
    split_ifs with h1 h2 h3 h4 h5 h6
    . rw [h1,hduw_s,hduv_s]
    . rw [h2,hduv_s,hduw_s]
    . rw [h3,hdvw_s,hdvu_s]
    . rw [h4,hdvu_s,hdvw_s]
    . rw [h5,hdwu_s,hdwv_s]
    . rw [h6,hdwv_s,hdwu_s]
    . rfl
  have hpartner_inT:∀ d∈Td,ptn d∈Td:=by
    intro d hd;simp only [Td,FmI,FmS] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [ptn,Td,h6ne,Ne.symm]
  have hpartner_side:∀ d∈Td,sideD (ptn d)=sideD d+1:=by
    intro d hd;simp only [Td,FmI,FmS] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [ptn,h6ne,Ne.symm,hs_uv_vw,hs_vw_wu,hs_dvu,hs_dwv,hs_duw,z2a11]
  let mSb:ZMod 2→ CM:=fun s =>
    let Vs:={x:M.V // x∈Tset∨∃ d:M.D,M.src d=x∧sideD d=s};let Ds:={d:M.D // sideD d=s∨d∈Td}
    let rotFun:Ds→ Ds:=fun d =>
      if h:sideD d.1=s∧d.1∈Td then
        ⟨ptn d.1,Or.inr (hpartner_inT d.1 h.2)⟩
      else
        ⟨M.rot d.1,by
          by_cases hT:d.1∈Td
          . have hne:sideD d.1≠s:=fun hs=>h ⟨hs,hT⟩
            have hadd:sideD d.1+1=s:=((z2n_a1 _ _).mp hne).symm
            left;rw [hsR,show inC d.1=1 by simp [inC,hT]];exact hadd
          . have hs:sideD d.1=s:=d.2.resolve_right hT
            left;rw [hsR,show inC d.1=0 by simp [inC,hT],add_zero];exact hs⟩
    let invFun:Ds→ Ds:=fun d =>
      if h:sideD d.1≠s∧d.1∈Td then
        ⟨ptn d.1,Or.inr (hpartner_inT d.1 h.2)⟩
      else
        ⟨M.rot⁻¹ d.1,by
          by_cases hT:M.rot⁻¹ d.1∈Td
          . exact Or.inr hT
          . left
            have h1:=hsR (M.rot⁻¹ d.1)
            have h2:M.rot (M.rot⁻¹ d.1)=d.1:=by rw [← Pma,mul_inv_cancel];rfl
            rw [h2,show inC (M.rot⁻¹ d.1)=0 by unfold inC;rw [if_neg hT],add_zero] at h1
            have hs:sideD d.1=s:=by
              by_contra hne
              exact h ⟨hne,d.2.resolve_left hne⟩
            exact h1.symm.trans hs⟩
    have hleft:Function.LeftInverse invFun rotFun:=by
      intro ⟨d,hd⟩;apply Subtype.ext;dsimp only [rotFun,invFun]
      by_cases h1:sideD d=s∧d∈Td
      . rw [dif_pos h1]
        have h2:sideD (ptn d)≠s∧ptn d∈Td :=
          ⟨by rw [hpartner_side d h1.2,h1.1];exact z2a1n s,hpartner_inT d h1.2⟩
        rw [dif_pos h2];exact hpartner_invol d
      . rw [dif_neg h1]
        have hrot_s:sideD (M.rot d)=s:=by
          by_cases hT:d∈Td
          . have hne:sideD d≠s:=fun hs=>h1 ⟨hs,hT⟩
            rw [hsR,show inC d=1 by simp [inC,hT]]
            exact ((z2n_a1 _ _).mp hne).symm
          . rw [hsR,show inC d=0 by simp [inC,hT],add_zero]
            exact hd.resolve_right hT
        rw [dif_neg (fun h3=>h3.1 hrot_s)]
        change M.rot⁻¹ (M.rot d)=d;rw [← Pma,inv_mul_cancel];rfl
    have hright:Function.RightInverse invFun rotFun:=by
      intro ⟨d,hd⟩;apply Subtype.ext;dsimp only [rotFun,invFun]
      by_cases h1:sideD d≠s∧d∈Td
      . rw [dif_pos h1]
        have h2:sideD (ptn d)=s∧ptn d∈Td :=
          ⟨by rw [hpartner_side d h1.2];exact ((z2n_a1 _ _).mp h1.1).symm,hpartner_inT d h1.2⟩
        rw [dif_pos h2];exact hpartner_invol d
      . rw [dif_neg h1]
        have hnot3:¬ (sideD (M.rot⁻¹ d)=s∧M.rot⁻¹ d∈Td):=by
          rintro ⟨hs_inv,hT_inv⟩;have h1':=hsR (M.rot⁻¹ d)
          have h2':M.rot (M.rot⁻¹ d)=d:=by rw [← Pma,mul_inv_cancel];rfl
          rw [h2',show inC (M.rot⁻¹ d)=1 by unfold inC;rw [if_pos hT_inv],hs_inv] at h1'
          have hs:sideD d=s:=by
            by_contra hne;exact h1 ⟨hne,hd.resolve_left hne⟩
          exact z2na1 s (hs.symm.trans h1')
        rw [dif_neg hnot3];change M.rot (M.rot⁻¹ d)=d;rw [← Pma,mul_inv_cancel];rfl
    { V:=Vs
      D:=Ds
      fintypeV:=inferInstance
      decEqV:=inferInstance
      fintypeD:=inferInstance
      decEqD:=inferInstance
      src:=fun d=>⟨M.src d.1,by
        rcases d.2 with hs|hT
        . exact Or.inr ⟨d.1,rfl,hs⟩
        . left
          have:d.1∈Finset.univ.filter (fun x:M.D=>M.src x=M.src d.1∧x∈Td):=by simp [hT]
          rw [hTa (M.src d.1)] at this
          split_ifs at this with h1 h2 h3
          . simp [Tset,h1]
          . simp [Tset,h2]
          . simp [Tset,h3]
          . simp at this⟩
      rev:={
        toFun:=fun d=>⟨M.rev d.1,by
          by_cases hT:d.1∈Td
          . exact Or.inr ((hTr d.1).mpr hT)
          . left;rw [hsV,show inC d.1=0 by simp [inC,hT],add_zero]
            exact d.2.resolve_right hT⟩
        invFun:=fun d=>⟨M.rev d.1,by
          by_cases hT:d.1∈Td
          . exact Or.inr ((hTr d.1).mpr hT)
          . left;rw [hsV,show inC d.1=0 by simp [inC,hT],add_zero]
            exact d.2.resolve_right hT⟩
        left_inv:=fun d=>Subtype.ext (M.rI d.1)
        right_inv:=fun d=>Subtype.ext (M.rI d.1) }
      rot:={
        toFun:=rotFun
        invFun:=invFun
        left_inv:=hleft
        right_inv:=hright }
      rI:=fun d=>Subtype.ext (M.rI d.1)
      rev_ne:=fun d h=>M.rev_ne d.1 (congrArg Subtype.val h)
      sR:=fun d=>by
        apply Subtype.ext
        show M.src (rotFun d).1=M.src d.1
        dsimp only [rotFun]
        split_ifs
        . exact hpartner_src d.1
        . exact M.sR d.1
        . exact M.sR d.1
      no_loop:=fun d h=>M.no_loop d.1 (congrArg Subtype.val h)
      vC:=by
        intro d₁ d₂ hsrc;have hsrc':M.src d₁.1=M.src d₂.1:=congrArg Subtype.val hsrc
        by_cases hout:M.src d₁.1∉Tset
        ·
          have hrot_eq:∀ d:Ds,M.src d.1=M.src d₁.1→ (rotFun d).1=M.rot d.1:=by
            intro d hd;dsimp only [rotFun];rw [dif_neg];rintro ⟨_,hT⟩
            have:d.1∈Finset.univ.filter (fun x:M.D=>M.src x=M.src d.1∧x∈Td):=by simp [hT]
            rw [hTa (M.src d.1)] at this
            have h1:M.src d.1≠u:=fun h=>hout (by rw [← hd,h];simp [Tset])
            have h2:M.src d.1≠v:=fun h=>hout (by rw [← hd,h];simp [Tset])
            have h3:M.src d.1≠w:=fun h=>hout (by rw [← hd,h];simp [Tset])
            simp [h1,h2,h3] at this
          obtain ⟨k,hk⟩:=(pSn M.rot d₁.1 d₂.1).mp (M.vC d₁.1 d₂.1 hsrc');let rotS:Equiv.Perm Ds:=⟨rotFun,invFun,hleft,hright⟩
          have hpow:∀ m:ℕ,((rotS ^ m) d₁).1=(M.rot ^ m) d₁.1∧M.src ((rotS ^ m) d₁).1=M.src d₁.1:=by
            intro m
            induction m with
            | zero=>exact ⟨rfl,rfl⟩
            | succ m ih =>
              rw [pow_succ',Pma,pow_succ',Pma];have h1:=hrot_eq ((rotS ^ m) d₁) ih.2
              refine ⟨h1.trans (congrArg M.rot ih.1),?_⟩
              change M.src (rotFun ((rotS ^ m) d₁)).1=M.src d₁.1;rw [h1,M.sR,ih.2]
          exact (pSn rotS d₁ d₂).mpr ⟨k,Subtype.ext ((hpow k).1.trans hk)⟩
        ·
          push Not at hout;let rotS:Equiv.Perm Ds:=⟨rotFun,invFun,hleft,hright⟩
          have hreach_enter:∀ x:Ds,M.src x.1=M.src d₁.1 →
              ∃ t_in:Ds,M.src t_in.1=M.src d₁.1∧sideD t_in.1≠s∧t_in.1∈Td ∧(pS rotS).r t_in x:=by
            intro x hx
            have hex_in:∃ t:M.D,M.src t=M.src d₁.1∧sideD t≠s∧t∈Td:=by
              simp only [Tset,FmI,FmS] at hout;rcases hout with h|h|h
              . rcases z2no (sideD duv) (sideD duw) s hopp_u with h'|h'
                . exact ⟨duv,hduv_s.trans h.symm,h',by simp [Td]⟩
                . exact ⟨duw,hduw_s.trans h.symm,h',by simp [Td]⟩
              . rcases z2no (sideD dvu) (sideD dvw) s hopp_v with h'|h'
                . exact ⟨dvu,hdvu_s.trans h.symm,h',by simp [Td]⟩
                . exact ⟨dvw,hdvw_s.trans h.symm,h',by simp [Td]⟩
              . rcases z2no (sideD dwv) (sideD dwu) s hopp_w with h'|h'
                . exact ⟨dwv,hdwv_s.trans h.symm,h',by simp [Td]⟩
                . exact ⟨dwu,hdwu_s.trans h.symm,h',by simp [Td]⟩
            obtain ⟨t,ht_src,ht_ne,ht_T⟩:=hex_in
            let tD:Ds:=⟨t,Or.inr ht_T⟩
            refine ⟨tD,ht_src,ht_ne,ht_T,?_⟩
            by_cases hxt:x.1=t
            . exact (pSn rotS tD x).mpr ⟨0,Subtype.ext hxt.symm⟩
            . obtain ⟨k,hk⟩:=(pSn M.rot t x.1).mp (M.vC t x.1 (ht_src.trans hx.symm))
              have hex_k:∃ m:ℕ,0 < m∧(M.rot ^ m) t=x.1:=by
                cases k with
                | zero=>exact absurd hk.symm hxt
                | succ k'=>exact ⟨k'+1,by omega,hk⟩
              let m:=Nat.find hex_k;have hm_pos:0 < m:=(Nat.find_spec hex_k).1;have hm_eq:(M.rot ^ m) t=x.1:=(Nat.find_spec hex_k).2
              have hm_min:∀ j,0 < j→ j < m→ (M.rot ^ j) t≠x.1:=fun j h1 h2 =>
                fun h=>Nat.find_min hex_k h2 ⟨h1,h⟩
              have hno_t:∀ j,0 < j→ j < m→ (M.rot ^ j) t≠t:=by
                intro j h1 h2 heq
                have hdiff:(M.rot ^ (m - j)) t=x.1:=by
                  have hadd:(m - j)+j=m:=by omega
                  calc (M.rot ^ (m - j)) t=(M.rot ^ (m - j)) ((M.rot ^ j) t):=by rw [heq]
                    _=(M.rot ^ ((m - j)+j)) t:=by rw [pow_add,Pma]
                    _=x.1:=by rw [hadd,hm_eq]
                exact hm_min (m - j) (by omega) (by omega) hdiff
              have hno_exit:∀ j,0 < j→ j < m→ ¬ (sideD ((M.rot ^ j) t)=s∧(M.rot ^ j) t∈Td):=by
                intro j h1 h2 ⟨hjs,hjT⟩
                have hstay:∀ r,j < r→ r≤ m→ sideD ((M.rot ^ r) t)≠s∧(M.rot ^ r) t∉Td:=by
                  intro r hr1
                  induction r with
                  | zero=>omega
                  | succ r ih =>
                    intro hrle
                    have hsrc_r:M.src ((M.rot ^ (r+1)) t)=M.src t:=by
                      clear ih hr1 hrle hno_t hm_min hm_eq hm_pos hjs hjT
                      induction (r+1) with
                      | zero=>rfl
                      | succ q ihq=>rw [pow_succ',Pma,M.sR,ihq]
                    have hstep_ne:sideD ((M.rot ^ (r+1)) t)≠s:=by
                      by_cases hrj:r=j
                      . subst hrj
                        rw [pow_succ',Pma,hsR,show inC ((M.rot ^ r) t)=1 by simp [inC,hjT],hjs]
                        exact z2a1n s
                      . have hprev:=ih (by omega) (by omega)
                        rw [pow_succ',Pma,hsR,show inC ((M.rot ^ r) t)=0 by simp [inC,hprev.2],add_zero]
                        exact hprev.1
                    refine ⟨hstep_ne,fun hTin=>?_⟩
                    have huniq:∀ y:M.D,M.src y=M.src t→ y∈Td→ sideD y≠s→ y=t:=by
                      intro y hys hyT hyne
                      have hy_mem:y∈Finset.univ.filter (fun z:M.D=>M.src z=M.src t∧z∈Td):=by simp [hys,hyT]
                      have ht_mem:t∈Finset.univ.filter (fun z:M.D=>M.src z=M.src t∧z∈Td):=by simp [ht_T]
                      rw [hTa (M.src t)] at hy_mem ht_mem
                      have hpart_eq:y=t∨y=ptn t:=by
                        rw [ht_src] at hy_mem ht_mem;simp only [Tset,FmI,FmS] at hout;rcases hout with h|h|h
                        . rw [h] at hy_mem ht_mem;simp at hy_mem ht_mem
                          rcases ht_mem with rfl|rfl<;>rcases hy_mem with rfl|rfl <;>
                            simp [ptn,h6ne,Ne.symm]
                        . rw [h] at hy_mem ht_mem;simp [hne_uv.symm] at hy_mem ht_mem
                          rcases ht_mem with rfl|rfl<;>rcases hy_mem with rfl|rfl <;>
                            simp [ptn,h6ne,Ne.symm]
                        . rw [h] at hy_mem ht_mem;simp [hne_wu,hne_vw.symm] at hy_mem ht_mem
                          rcases ht_mem with rfl|rfl<;>rcases hy_mem with rfl|rfl <;>
                            simp [ptn,h6ne,Ne.symm]
                      rcases hpart_eq with h|h
                      . exact h
                      . exfalso
                        have hps:sideD (ptn t)=s:=by rw [hpartner_side t ht_T];exact ((z2n_a1 _ _).mp ht_ne).symm
                        exact hyne (h▸hps)
                    have heq_t:=huniq _ hsrc_r hTin hstep_ne
                    by_cases hrm:r+1 < m
                    . exact hno_t (r+1) (by omega) hrm heq_t
                    . have hreq:r+1=m:=by omega
                      rw [hreq,hm_eq] at heq_t;exact hxt heq_t
                have hm_bad:=hstay m h2 le_rfl;rw [hm_eq] at hm_bad;rcases x.2 with hsx|hTx
                . exact hm_bad.1 hsx
                . exact hm_bad.2 hTx
              have hpow:∀ j,j≤ m→ ((rotS ^ j) tD).1=(M.rot ^ j) t:=by
                intro j
                induction j with
                | zero=>intro _;rfl
                | succ j ih =>
                  intro hjle;rw [pow_succ',Pma,pow_succ',Pma];have hj_eq:=ih (by omega)
                  show (rotFun ((rotS ^ j) tD)).1=M.rot ((M.rot ^ j) t)
                  dsimp only [rotFun];rw [dif_neg]
                  . exact congrArg M.rot hj_eq
                  . rw [hj_eq]
                    by_cases hj0:j=0
                    . subst hj0;rintro ⟨hs0,_⟩;exact ht_ne hs0
                    . exact hno_exit j (by omega) (by omega)
              exact (pSn rotS tD x).mpr ⟨m,Subtype.ext ((hpow m le_rfl).trans hm_eq)⟩
          obtain ⟨t1,ht1_s,ht1_ne,ht1_T,hr1⟩:=hreach_enter d₁ rfl;obtain ⟨t2,ht2_s,ht2_ne,ht2_T,hr2⟩:=hreach_enter d₂ hsrc'.symm
          have ht12:t1=t2:=by
            apply Subtype.ext
            have h1m:t1.1∈Finset.univ.filter (fun z:M.D=>M.src z=M.src d₁.1∧z∈Td):=by simp [ht1_s,ht1_T]
            have h2m:t2.1∈Finset.univ.filter (fun z:M.D=>M.src z=M.src d₁.1∧z∈Td):=by simp [ht2_s,ht2_T]
            rw [hTa (M.src d₁.1)] at h1m h2m;simp only [Tset,FmI,FmS] at hout;rcases hout with h|h|h
            . rw [h] at h1m h2m;simp at h1m h2m
              rcases h1m with h1|h1<;>rcases h2m with h2|h2
              . exact h1.trans h2.symm
              . exfalso;rw [h1] at ht1_ne;rw [h2] at ht2_ne
                exact z2n2 _ _ s hopp_u ht1_ne ht2_ne
              . exfalso;rw [h1] at ht1_ne;rw [h2] at ht2_ne
                exact z2n2 _ _ s hopp_u ht2_ne ht1_ne
              . exact h1.trans h2.symm
            . rw [h] at h1m h2m;simp [hne_uv.symm] at h1m h2m
              rcases h1m with h1|h1<;>rcases h2m with h2|h2
              . exact h1.trans h2.symm
              . exfalso;rw [h1] at ht1_ne;rw [h2] at ht2_ne
                exact z2n2 _ _ s hopp_v ht1_ne ht2_ne
              . exfalso;rw [h1] at ht1_ne;rw [h2] at ht2_ne
                exact z2n2 _ _ s hopp_v ht2_ne ht1_ne
              . exact h1.trans h2.symm
            . rw [h] at h1m h2m;simp [hne_wu,hne_vw.symm] at h1m h2m
              rcases h1m with h1|h1<;>rcases h2m with h2|h2
              . exact h1.trans h2.symm
              . exfalso;rw [h1] at ht1_ne;rw [h2] at ht2_ne
                exact z2n2 _ _ s hopp_w ht1_ne ht2_ne
              . exfalso;rw [h1] at ht1_ne;rw [h2] at ht2_ne
                exact z2n2 _ _ s hopp_w ht2_ne ht1_ne
              . exact h1.trans h2.symm
          exact (pS rotS).trans ((pS rotS).symm hr1) (ht12▸hr2) }
  let M0:=mSb 0;let M1:=mSb 1
  have hfn_side:∀ (s:ZMod 2) (d:(mSb s).D),sideD d.1=s →
      ((mSb s).fN d).1=M.fN d.1:=by
    intro s d hs;dsimp only [CM.fN,Pma,mSb]
    have hnot:¬ (sideD (M.rev d.1)=s∧M.rev d.1∈Td):=by rintro ⟨hrev_s,hrev_T⟩;have hdT:d.1∈Td:=(hTr d.1).mp hrev_T;have h1:=hside_T d.1 hdT;rw [hs] at h1;exact z2a1n s (h1.symm.trans hrev_s)
    exact congrArg Subtype.val (dif_neg hnot)
  have hfn_other:∀ (s:ZMod 2) (d:(mSb s).D),sideD d.1≠s →
      ((mSb s).fN d).1=ptn (M.rev d.1):=by
    intro s d hne;have hdT:d.1∈Td:=d.2.resolve_left hne;have hrevT:M.rev d.1∈Td:=(hTr d.1).mpr hdT
    have hrevs:sideD (M.rev d.1)=s:=by rw [hside_T d.1 hdT];exact ((z2n_a1 _ _).mp hne).symm
    dsimp only [CM.fN,Pma,mSb];exact congrArg Subtype.val (dif_pos (⟨hrevs,hrevT⟩:sideD (M.rev d.1)=s∧M.rev d.1∈Td))
  have hpr_duv:ptn (M.rev duv)=dvw:=by change ptn dvu=dvw;simp [ptn,h6ne,Ne.symm]
  have hpr_dvw:ptn (M.rev dvw)=dwu:=by change ptn dwv=dwu;simp [ptn,h6ne,Ne.symm]
  have hpr_dwu:ptn (M.rev dwu)=duv:=by change ptn duw=duv;simp [ptn,h6ne,Ne.symm]
  have hpr_dvu:ptn (M.rev dvu)=duw:=by rw [show M.rev dvu=duv from M.rI duv];simp [ptn,h6ne,Ne.symm]
  have hpr_duw:ptn (M.rev duw)=dwv:=by rw [show M.rev duw=dwu from M.rI dwu];simp [ptn,h6ne,Ne.symm]
  have hpr_dwv:ptn (M.rev dwv)=dvu:=by rw [show M.rev dwv=dvw from M.rI dvw];simp [ptn,h6ne,Ne.symm]
  have hcube_sub:∀ (s:ZMod 2) (d:(mSb s).D),(mSb s).fN ((mSb s).fN ((mSb s).fN d))=d:=by
    intro s d;apply Subtype.ext
    by_cases hs:sideD d.1=s
    . have h1:((mSb s).fN d).1=M.fN d.1:=hfn_side s d hs
      have hs1:sideD ((mSb s).fN d).1=s:=by rw [h1,hsF,hs]
      have h2:((mSb s).fN ((mSb s).fN d)).1=M.fN (M.fN d.1):=by rw [hfn_side s _ hs1,h1]
      have hs2:sideD ((mSb s).fN ((mSb s).fN d)).1=s:=by rw [h2,hsF,hsF,hs]
      rw [hfn_side s _ hs2,h2,htri.2.2 d.1]
    . have hdT:d.1∈Td:=d.2.resolve_left hs
      have hstep:∀ x:(mSb s).D,sideD x.1≠s →
          sideD ((mSb s).fN x).1≠s∧((mSb s).fN x).1=ptn (M.rev x.1):=by
        intro x hxn;have hEq:=hfn_other s x hxn
        refine ⟨?_,hEq⟩
        rw [hEq,hpartner_side _ ((hTr _).mpr (x.2.resolve_left hxn)),hside_T _ (x.2.resolve_left hxn),z2a11]
        exact hxn
      have ⟨h1n,h1e⟩:=hstep d hs;have ⟨h2n,h2e⟩:=hstep _ h1n;have ⟨_,h3e⟩:=hstep _ h2n;rw [h3e,h2e,h1e];simp only [Td,FmI,FmS] at hdT;rcases hdT with h|h|h|h|h|h<;>rw [h]
      . rw [hpr_duv,hpr_dvw,hpr_dwu]
      . rw [hpr_dvu,hpr_duw,hpr_dwv]
      . rw [hpr_dvw,hpr_dwu,hpr_duv]
      . rw [hpr_dwv,hpr_dvu,hpr_duw]
      . rw [hpr_dwu,hpr_duv,hpr_dvw]
      . rw [hpr_duw,hpr_dwv,hpr_dvu]
  have hsimp_sub:∀ s:ZMod 2,(mSb s).iSim:=by intro s d₁ d₂ h1 h2;exact Subtype.ext (hsimp d₁.1 d₂.1 (congrArg Subtype.val h1) (congrArg Subtype.val h2))
  have hconn_sub:∀ s:ZMod 2,(mSb s).tG.Preconnected:=by
    intro s x y;let u':(mSb s).V:=⟨u,Or.inl (by simp [Tset])⟩;let v':(mSb s).V:=⟨v,Or.inl (by simp [Tset])⟩;let w':(mSb s).V:=⟨w,Or.inl (by simp [Tset])⟩
    have huv':(mSb s).tG.Adj u' v':=by
      refine ⟨⟨duv,Or.inr (by simp [Td])⟩,Subtype.ext hduv_s,Subtype.ext hduv_d⟩
    have hwu':(mSb s).tG.Adj w' u':=by
      refine ⟨⟨dwu,Or.inr (by simp [Td])⟩,Subtype.ext hdwu_s,Subtype.ext hdwu_d⟩
    have hreach_u:∀ z:(mSb s).V,(mSb s).tG.Reachable z u':=by
      intro z
      by_cases hzT:z.1∈Tset
      . simp only [Tset,FmI,FmS] at hzT
        rcases hzT with h|h|h
        . rw [show z=u' from Subtype.ext h]
        . rw [show z=v' from Subtype.ext h];exact huv'.symm.reachable
        . rw [show z=w' from Subtype.ext h];exact hwu'.reachable
      ·
        obtain ⟨p⟩:=hconn z.1 u
        have hz_side:∀ d:M.D,M.src d=z.1→ sideD d=s:=by obtain ⟨dz,hdz_s,hdz_side⟩:=z.2.resolve_left hzT;intro d hd;exact (hsCO dz d (hdz_s▸hzT) (hdz_s.trans hd.symm)).symm.trans hdz_side
        have hwalk:∀ (k:ℕ) (a:M.V) (q:M.tG.Walk a u),q.length=k →
            ∀ (ha:a∈Tset∨∃ d:M.D,M.src d=a∧sideD d=s),(a∉Tset→ ∀ d:M.D,M.src d=a→ sideD d=s) →
            (mSb s).tG.Reachable ⟨a,ha⟩ u':=by
          intro k
          induction k with
          | zero =>
            intro a q hlen ha _
            cases q with
            | nil=>exact SimpleGraph.Reachable.refl u'
            | cons _ _=>simp at hlen
          | succ k ih =>
            intro a q hlen ha hside_a
            cases q with
            | nil=>simp at hlen
            | cons hab q' =>
              rename_i b
              by_cases haT:a∈Tset
              . simp only [Tset,FmI,FmS] at haT
                rcases haT with h|h|h
                . rw [show (⟨a,ha⟩:(mSb s).V)=u' from Subtype.ext h]
                . rw [show (⟨a,ha⟩:(mSb s).V)=v' from Subtype.ext h];exact huv'.symm.reachable
                . rw [show (⟨a,ha⟩:(mSb s).V)=w' from Subtype.ext h];exact hwu'.reachable
              . rcases hab with ⟨d,hd_s,hd_d⟩
                have hds:sideD d=s:=hside_a haT d hd_s
                have hdnotT:d∉Td:=by
                  intro hT
                  have:d∈Finset.univ.filter (fun x:M.D=>M.src x=a∧x∈Td):=by simp [hd_s,hT]
                  rw [hTa a] at this
                  have h1:a≠u:=fun h=>haT (by simp [Tset,h])
                  have h2:a≠v:=fun h=>haT (by simp [Tset,h])
                  have h3:a≠w:=fun h=>haT (by simp [Tset,h])
                  simp [h1,h2,h3] at this
                have hrevs:sideD (M.rev d)=s:=by
                  rw [hsV,show inC d=0 by simp [inC,hdnotT],add_zero,hds]
                have hb_mem:b∈Tset∨∃ d':M.D,M.src d'=b∧sideD d'=s :=
                  Or.inr ⟨M.rev d,hd_d,hrevs⟩
                have hadj':(mSb s).tG.Adj ⟨a,ha⟩ ⟨b,hb_mem⟩ :=
                  ⟨⟨d,Or.inl hds⟩,Subtype.ext hd_s,Subtype.ext hd_d⟩
                have hrb:=ih b q' (by cases hlen;rfl) hb_mem (fun hbnot d' hd' =>
                  (hsCO (M.rev d) d' (by change M.dst d∉Tset;rw [hd_d];exact hbnot)
                    (hd_d.trans hd'.symm)).symm.trans hrevs)
                exact hadj'.reachable.trans hrb
        exact hwalk p.length z.1 p rfl z.2 (fun _=>hz_side)
    exact (hreach_u x).trans (hreach_u y).symm
  have hV_sum:Fintype.card M0.V+Fintype.card M1.V=Fintype.card M.V+3:=by
    let P0:Finset M.V:=Finset.univ.filter (fun x=>x∈Tset∨∃ d:M.D,M.src d=x∧sideD d=0)
    let P1:Finset M.V:=Finset.univ.filter (fun x=>x∈Tset∨∃ d:M.D,M.src d=x∧sideD d=1)
    have hP0:Fintype.card M0.V=P0.card:=Fintype.card_subtype _;have hP1:Fintype.card M1.V=P1.card:=Fintype.card_subtype _
    have hunion:P0∪P1=Finset.univ:=by
      ext x;simp only [FmUn,P0,P1,FmF,FmU,true_and,iff_true]
      have hx_ex:∃ d:M.D,M.src d=x:=by
        by_contra hnone;push Not at hnone
        have hpos:0 < M.nI:=Fintype.card_pos_iff.mpr ⟨⟨x,hnone⟩⟩;omega
      obtain ⟨d,hd⟩:=hx_ex;rcases z2eo (sideD d) with h0|h1
      . exact Or.inl (Or.inr ⟨d,hd,h0⟩)
      . exact Or.inr (Or.inr ⟨d,hd,h1⟩)
    have hinter:P0∩P1=Tset:=by
      ext x;simp only [Finset.mem_inter,P0,P1,FmF,FmU,true_and];constructor
      . rintro ⟨h0,h1⟩
        by_contra hout
        obtain ⟨d0,hd0,hs0⟩:=h0.resolve_left hout;obtain ⟨d1,hd1,hs1⟩:=h1.resolve_left hout;have heq:=hsCO d0 d1 (hd0▸hout) (hd0.trans hd1.symm);rw [hs0,hs1] at heq;exact absurd heq (by decide)
      . intro hT;exact ⟨Or.inl hT,Or.inl hT⟩
    have hTcard:Tset.card=3:=by rw [FcI (by simp [hne_uv,hne_wu.symm]),FcI (by simp [hne_vw]),FcS]
    have hiu:=Finset.card_union_add_card_inter P0 P1;rw [hunion,hinter,FcU,hTcard,← hP0,← hP1] at hiu;exact hiu.symm
  have hV_ge4:∀ s:ZMod 2,4≤ Fintype.card (mSb s).V:=by
    intro s
    by_contra hlt
    have hsub:(Finset.univ.filter (fun x:M.V=>x∈Tset∨∃ d:M.D,M.src d=x∧sideD d=s))⊆Tset:=by
      have hcard_le:(Finset.univ.filter (fun x:M.V=>x∈Tset∨∃ d:M.D,M.src d=x∧sideD d=s)).card≤ 3:=by rw [← Fintype.card_subtype];change Fintype.card (mSb s).V≤ 3;omega
      have hTsub:Tset⊆Finset.univ.filter (fun x:M.V=>x∈Tset∨∃ d:M.D,M.src d=x∧sideD d=s) :=
        fun x hx=>FmF.mpr ⟨FmU x,Or.inl hx⟩
      have hTcard:Tset.card=3:=by rw [FcI (by simp [hne_uv,hne_wu.symm]),FcI (by simp [hne_vw]),FcS]
      exact (Finset.eq_of_subset_of_card_le hTsub (by omega)).symm.subset
    have hex_d:∃ d:M.D,(d=duv∨d=dvu)∧sideD d=s:=by
      rcases z2eo1 (sideD duv) s with h0|h1
      . exact ⟨duv,Or.inl rfl,h0⟩
      . exact ⟨dvu,Or.inr rfl,hs_dvu.trans h1⟩
    obtain ⟨d,hd_uv,hds⟩:=hex_d
    have hfn_side_d:sideD (M.fN d)=s:=by rw [hsF,hds]
    have h3_in_T:M.dst (M.fN d)∈Tset:=by
      have hmem:M.dst (M.fN d)∈Finset.univ.filter (fun x:M.V=>x∈Tset∨∃ d':M.D,M.src d'=x∧sideD d'=s) :=
        FmF.mpr ⟨FmU _,Or.inr ⟨M.fN (M.fN d),M.sFN _,by rw [hsF,hfn_side_d]⟩⟩
      exact hsub hmem
    have h3_ne_src:M.dst (M.fN d)≠M.src d:=by
      intro hEq
      have:=M.sFN (M.fN (M.fN d))
      rw [htri.2.2 d] at this;exact M.no_loop (M.fN (M.fN d)) (this.symm.trans (hEq.symm.trans (M.sFN _).symm))
    have h3_ne_dst:M.dst (M.fN d)≠M.dst d:=fun h =>
      M.no_loop (M.fN d) (h.trans (M.sFN d).symm)
    simp only [Tset,FmI,FmS] at h3_in_T;rcases hd_uv with rfl|rfl
    . rw [hduv_s] at h3_ne_src;rw [hduv_d] at h3_ne_dst
      have h3w:M.dst (M.fN d)=w:=by
        rcases h3_in_T with h|h|h
        . exact absurd h h3_ne_src
        . exact absurd h h3_ne_dst
        . exact h
      exact hnf ⟨d,Or.inl ⟨hduv_s,hduv_d,h3w⟩⟩
    . rw [hdvu_s] at h3_ne_src;rw [hdvu_d] at h3_ne_dst
      have h3w:M.dst (M.fN dvu)=w:=by
        rcases h3_in_T with h|h|h
        . exact absurd h h3_ne_dst
        . exact absurd h h3_ne_src
        . exact h
      exact hnf ⟨dvu,Or.inr ⟨hdvu_s,hdvu_d,h3w⟩⟩
  have hV0_ge4:4≤ Fintype.card M0.V:=hV_ge4 0;have hV1_ge4:4≤ Fintype.card M1.V:=hV_ge4 1
  have hV0_lt:Fintype.card M0.V < Fintype.card M.V:=by omega
  have hV1_lt:Fintype.card M1.V < Fintype.card M.V:=by omega
  have hD_sum:Fintype.card M0.D+Fintype.card M1.D=Fintype.card M.D+6:=by
    let D0:Finset M.D:=Finset.univ.filter (fun d=>sideD d=0∨d∈Td)
    let D1:Finset M.D:=Finset.univ.filter (fun d=>sideD d=1∨d∈Td)
    have h0:Fintype.card M0.D=D0.card:=Fintype.card_subtype _;have h1:Fintype.card M1.D=D1.card:=Fintype.card_subtype _
    have hunion:D0∪D1=Finset.univ:=by ext d;simp only [FmUn,D0,D1,FmF,FmU,true_and,iff_true];rcases z2eo (sideD d) with h|h<;>[exact Or.inl (Or.inl h);exact Or.inr (Or.inl h)]
    have hinter:D0∩D1=Td:=by
      ext d;simp only [Finset.mem_inter,D0,D1,FmF,FmU,true_and];constructor
      . rintro ⟨h0',h1'⟩
        by_contra hnot
        have:(0:ZMod 2)=1:=(h0'.resolve_right hnot).symm.trans (h1'.resolve_right hnot)
        exact absurd this (by decide)
      . intro hT;exact ⟨Or.inr hT,Or.inr hT⟩
    have hT6:Td.card=6:=by
      simp only [Td]
      rw [FcI (by simp [h6ne]),FcI (by simp [h6ne]),FcI (by simp [h6ne]),FcI (by simp [h6ne]),FcI (by simp [h6ne]),FcS]
    have hiu:=Finset.card_union_add_card_inter D0 D1;rw [hunion,hinter,FcU,hT6,← h0,← h1] at hiu;exact hiu.symm
  have hE_sum:M0.nE+M1.nE=M.nE+3:=by have h0:=M0.e2;have h1:=M1.e2;have hm:=M.e2;omega
  have hiso0:=nI0_pc M0 (hconn_sub 0) (by omega);have hiso1:=nI0_pc M1 (hconn_sub 1) (by omega);have htri0:M0.aFT:=aFT_c M0 hiso0 (hcube_sub 0);have htri1:M1.aFT:=aFT_c M1 hiso1 (hcube_sub 1)
  have hF_sum:M0.nF+M1.nF=M.nF+2:=by have h0:=nF3_D M0 htri0 hiso0;have h1:=nF3_D M1 htri1 hiso1;have hm:=nF3_D M htri hiso;omega
  have hC0:=nC1_pc M0 (hconn_sub 0) (by omega);have hC1:=nC1_pc M1 (hconn_sub 1) (by omega);have hle0:=M0.eL;have hle1:=M1.eL;unfold CM.iSph at hsph
  have hsph0:M0.iSph:=by unfold CM.iSph;omega
  have hsph1:M1.iSph:=by unfold CM.iSph;omega
  have hp4:Nat.card (Pr4 M.tG)*24 ≤
      Nat.card (Pr4 M0.tG)*Nat.card (Pr4 M1.tG):=by
    have h24:Nat.card (Equiv.Perm K4)=24:=by rw [Nat.card_eq_fintype_card];exact card_perm_K4_eq
    rw [← h24,← Nat.card_prod,← Nat.card_prod]
    haveI:Finite (Pr4 M0.tG×Pr4 M1.tG):=by infer_instance
    refine Nat.card_le_card_of_injective
      (fun p:Pr4 M.tG×Equiv.Perm K4 =>
        (⟨fun x=>p.1.1 x.1,fun x y hxy=>by
            rcases hxy with ⟨d,hs,hd⟩
            exact p.1.2 x.1 y.1 ⟨d.1,congrArg Subtype.val hs,congrArg Subtype.val hd⟩⟩,⟨fun x=>p.2 (p.1.1 x.1),fun x y hxy=>by
            rcases hxy with ⟨d,hs,hd⟩
            exact p.2.injective.ne (p.1.2 x.1 y.1 ⟨d.1,congrArg Subtype.val hs,congrArg Subtype.val hd⟩)⟩)) ?_
    rintro ⟨φ,π⟩ ⟨φ',π'⟩ hEq;have h0:=congrArg Prod.fst hEq;have h1:=congrArg Prod.snd hEq
    have hφ0:∀ x:M0.V,φ.1 x.1=φ'.1 x.1:=fun x=>congrArg (fun f:Pr4 M0.tG=>f.1 x) h0
    have hφ1:∀ x:M1.V,π (φ.1 x.1)=π' (φ'.1 x.1):=fun x=>congrArg (fun f:Pr4 M1.tG=>f.1 x) h1
    have hu_eq : φ.1 u=φ'.1 u:=hφ0 ⟨u,Or.inl (by simp [Tset])⟩;have hv_eq : φ.1 v=φ'.1 v:=hφ0 ⟨v,Or.inl (by simp [Tset])⟩;have hw_eq : φ.1 w=φ'.1 w:=hφ0 ⟨w,Or.inl (by simp [Tset])⟩;have hπu : π (φ.1 u)=π' (φ.1 u):=(hφ1 ⟨u,Or.inl (by simp [Tset])⟩).trans (congrArg π' hu_eq.symm);have hπv : π (φ.1 v)=π' (φ.1 v):=(hφ1 ⟨v,Or.inl (by simp [Tset])⟩).trans (congrArg π' hv_eq.symm)
    have hπw : π (φ.1 w)=π' (φ.1 w):=(hφ1 ⟨w,Or.inl (by simp [Tset])⟩).trans (congrArg π' hw_eq.symm)
    have hπ_eq : π=π':=by
      have hperm3:∀ (σ τ : Equiv.Perm K4) (a b c:K4),a≠b→ b≠c→ c≠a→ σ a=τ a→ σ b=τ b→ σ c=τ c→ σ=τ:=by
        intro σ τ a b c hab hbc hca ha hb hc
        refine Equiv.ext fun k=>?_
        by_cases hka:k=a;· rw [hka,ha]
        by_cases hkb:k=b;· rw [hkb,hb]
        by_cases hkc:k=c;· rw [hkc,hc]
        exact k4u4 (σ k) (τ k) (σ a) (σ b) (σ c)
          (σ.injective.ne hab) (σ.injective.ne hbc) (σ.injective.ne hca)
          (σ.injective.ne hka) (σ.injective.ne hkb) (σ.injective.ne hkc)
          (ha▸τ.injective.ne hka) (hb▸τ.injective.ne hkb) (hc▸τ.injective.ne hkc)
      exact hperm3 π π' (φ.1 u) (φ.1 v) (φ.1 w)
        (φ.2 u v ⟨duv,hduv_s,hduv_d⟩) (φ.2 v w ⟨dvw,hdvw_s,hdvw_d⟩) (φ.2 w u ⟨dwu,hdwu_s,hdwu_d⟩)
        hπu hπv hπw
    subst hπ_eq
    have hφ_eq : φ=φ':=by
      apply Subtype.ext;funext x
      have hx_ex:∃ d:M.D,M.src d=x:=by
        by_contra hnone;push Not at hnone
        have hpos:0 < M.nI:=Fintype.card_pos_iff.mpr ⟨⟨x,hnone⟩⟩;omega
      obtain ⟨d,hd⟩:=hx_ex;rcases z2eo (sideD d) with h0'|h1'
      . exact hφ0 ⟨x,Or.inr ⟨d,hd,h0'⟩⟩
      . exact π.injective (hφ1 ⟨x,Or.inr ⟨d,hd,h1'⟩⟩)
    exact Prod.ext hφ_eq rfl
  exact ⟨M0,M1,⟨hsimp_sub 0,hsph0,hconn_sub 0,htri0,hV0_ge4⟩,⟨hsimp_sub 1,hsph1,hconn_sub 1,htri1,hV1_ge4⟩,hV_sum,hV0_lt,hV1_lt,hp4⟩
end M85
namespace M85
open Classical
local instance (M:CM):Fintype M.V:=M.fintypeV
local instance (M:CM):DecidableEq M.V:=M.decEqV
local instance (M:CM):Fintype M.D:=M.fintypeD
local instance (M:CM):DecidableEq M.D:=M.decEqD
lemma lc_deg (M:CM) (hsimp:M.iSim) (htri:M.aFT)
    {v:M.V} {k:ℕ} (hk3:3≤ k) (hdeg:M.tG.degree v=k)
    (d₀:M.D) (hd₀:M.src d₀=v) :
    letI:NeZero k:=⟨by omega⟩
    let ds:Fin k→ M.D:=fun i=>(M.rot ^ i.1) d₀
    Function.Injective ds ∧(∀ i:Fin k,M.src (ds i)=v) ∧(∀ i:Fin k,M.rot (ds i)=ds (i+1)) ∧Function.Injective (fun i:Fin k=>M.dst (ds i)) ∧(∀ i:Fin k,M.tG.Adj v (M.dst (ds i))) ∧(∀ i:Fin k,M.tG.Adj (M.dst (ds i)) (M.dst (ds (i+1)))) ∧(∀ d:M.D,M.src d=v→ ∃ i:Fin k,ds i=d):=by
  letI:NeZero k:=⟨by omega⟩
  let ds:Fin k→ M.D:=fun i=>(M.rot ^ i.1) d₀
  have hsrc:∀ m:ℕ,M.src ((M.rot ^ m) d₀)=v:=by
    intro m
    induction m with
    | zero=>exact hd₀
    | succ m ih=>rw [pow_succ',Pma,M.sR,ih]
  have hcard:(Finset.univ.filter (fun d:M.D=>M.src d=v)).card=k:=by rw [cDa_deg M hsimp v,hdeg]
  have hex_per:∃ m:ℕ,0 < m∧(M.rot ^ m) d₀=d₀:=by obtain ⟨m,hm,h1⟩:=isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite M.rot);exact ⟨m,hm,by rw [h1];rfl⟩
  let per:=Nat.find hex_per;have hper_pos:0 < per:=(Nat.find_spec hex_per).1;have hper_eq:(M.rot ^ per) d₀=d₀:=(Nat.find_spec hex_per).2
  have hper_min:∀ j,0 < j→ j < per→ (M.rot ^ j) d₀≠d₀:=fun j h1 h2 h =>
    Nat.find_min hex_per h2 ⟨h1,h⟩
  have hpow_mod:∀ m:ℕ,(M.rot ^ m) d₀=(M.rot ^ (m % per)) d₀:=by
    intro m;have hdiv:=Nat.div_add_mod m per
    have hmul:∀ q:ℕ,(M.rot ^ (per*q)) d₀=d₀:=by
      intro q
      induction q with
      | zero=>rfl
      | succ q ih=>rw [Nat.mul_succ,add_comm,pow_add,Pma,ih,hper_eq]
    conv_lhs=>rw [← hdiv,add_comm,pow_add,Pma,hmul (m / per)]
  have horb_eq:Finset.univ.filter (fun d:M.D=>M.src d=v) =
      (Finset.range per).image (fun j=>(M.rot ^ j) d₀):=by
    ext d;simp only [FmF,FmU,true_and,Finset.mem_image,Finset.mem_range];constructor
    . intro hd
      obtain ⟨m,rfl⟩:=(pSn M.rot d₀ d).mp (M.vC d₀ d (hd₀.trans hd.symm));exact ⟨m % per,Nat.mod_lt m hper_pos,(hpow_mod m).symm⟩
    . rintro ⟨j,_,rfl⟩;exact hsrc j
  have hinj_range:Set.InjOn (fun j=>(M.rot ^ j) d₀) (Finset.range per:Set ℕ):=by
    intro i hi j hj hEq;simp only [Finset.mem_coe,Finset.mem_range] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hgt
    . have hdiff:(M.rot ^ (j - i)) d₀=d₀:=by
        apply (M.rot ^ i).injective
        rw [← Pma,← pow_add,show i+(j - i)=j by omega]
        exact hEq.symm
      exact hper_min (j - i) (by omega) (by omega) hdiff
    . have hdiff:(M.rot ^ (i - j)) d₀=d₀:=by
        apply (M.rot ^ j).injective
        rw [← Pma,← pow_add,show j+(i - j)=i by omega]
        exact hEq
      exact hper_min (i - j) (by omega) (by omega) hdiff
  have hper_k:per=k:=by have h1:=Finset.card_image_of_injOn hinj_range;rw [Finset.card_range] at h1;rw [horb_eq,h1] at hcard;exact hcard
  have hds_inj:Function.Injective ds:=fun i j hEq =>
    Fin.ext (hinj_range (by simp [hper_k]) (by simp [hper_k]) hEq)
  have hrot_succ:∀ i:Fin k,M.rot (ds i)=ds (i+1):=by
    intro i;change M.rot ((M.rot ^ i.1) d₀)=(M.rot ^ (i+1).1) d₀;rw [← Pma,← pow_succ',hpow_mod (i.1+1),hper_k]
    have hval:(i+1).1=(i.1+1) % k:=by change (i.1+1 % k) % k=(i.1+1) % k;rw [NmL (by omega:1 < k)]
    rw [hval]
  have hdst_inj:Function.Injective (fun i:Fin k=>M.dst (ds i)):=fun i j hEq =>
    hds_inj (hsimp _ _ ((hsrc i.1).trans (hsrc j.1).symm) hEq)
  have hrim:∀ i:Fin k,M.tG.Adj (M.dst (ds i)) (M.dst (ds (i+1))):=by
    intro i
    have hinv:M.rot⁻¹ (ds (i+1))=ds i:=by rw [← hrot_succ i];change M.rot⁻¹ (M.rot (ds i))=ds i;rw [← Pma,inv_mul_cancel];rfl
    have hadj:=M.aOD (M.fN (ds (i+1)));rw [M.sFN,dFN_ri M htri (ds (i+1)),hinv] at hadj;exact hadj.symm
  have hsurj:∀ d:M.D,M.src d=v→ ∃ i:Fin k,ds i=d:=by
    intro d hd
    have hmem:d∈Finset.univ.filter (fun x:M.D=>M.src x=v):=by simp [hd]
    rw [horb_eq,Finset.mem_image] at hmem;obtain ⟨j,hj,rfl⟩:=hmem;rw [Finset.mem_range,hper_k] at hj;exact ⟨⟨j,hj⟩,rfl⟩
  exact ⟨hds_inj,fun i=>hsrc i.1,hrot_succ,hdst_inj,fun i=>hsrc i.1▸M.aOD (ds i),hrim,hsurj⟩
set_option maxHeartbeats 4000000 in
theorem d4c1 (M:CM) (hT:isT M) (hV7:7≤ Fintype.card M.V)
    (hno:¬ hST M) {v:M.V} (hdeg4:M.tG.degree v=4)
    (d₀:M.D) (hd₀:M.src d₀=v) :
    let d₁:=M.rot d₀;let d₂:=M.rot d₁;let d₃:=M.rot d₂;let a:=M.dst d₀;let b:=M.dst d₁;let c:=M.dst d₂;let d:=M.dst d₃
    ∃ (M1:CM) (eV:M1.V≃{x:M.V // x≠v∧x≠c}),M1.iSph∧M1.tG.Preconnected∧M1.aFT∧Nonempty M1.D ∧Fintype.card M1.V=Fintype.card M.V - 2 ∧(∀ (x y:M1.V),M1.tG.Adj x y →
        M.tG.Adj (eV x).1 (eV y).1 ∨((eV x).1=a∧M.tG.Adj c (eV y).1) ∨((eV y).1=a∧M.tG.Adj (eV x).1 c)) ∧(¬ M1.iSim→ ∃ w:M.V,w≠v∧w≠a∧w≠b∧w≠c∧w≠d ∧M.tG.Adj a w∧M.tG.Adj c w):=by
  intro d₁ d₂ d₃ a b c d;obtain ⟨hsimp,hsph,hconn,htri,hV4⟩:=hT;have hiso:=nI0_pc M hconn (by omega);have hC:=nC1_pc M hconn (by omega)
  have hdeg_ge4:∀ x:M.V,4≤ M.tG.degree x :=
    dg4_nst M ⟨hsimp,hsph,hconn,htri,hV4⟩ (by omega) hno
  obtain ⟨hds_inj,hds_src,hds_rot,hdst_inj,hds_spoke,hds_rim,hds_surj⟩ :=
    lc_deg M hsimp htri (by omega:3≤ 4) hdeg4 d₀ hd₀
  have hrot3:M.rot d₃=d₀:=by have h3:=hds_rot 3;change M.rot ((M.rot ^ 3) d₀)=(M.rot ^ 0) d₀ at h3;simpa only [d₁,d₂,d₃,pow_succ',pow_zero,Pma,Equiv.Perm.one_apply] using h3
  have hd₁_s:M.src d₁=v:=by rw [M.sR,hd₀]
  have hd₂_s:M.src d₂=v:=by rw [M.sR,hd₁_s]
  have hd₃_s:M.src d₃=v:=by rw [M.sR,hd₂_s]
  have hdst_rev:∀ x:M.D,M.dst (M.rev x)=M.src x:=fun x=>by simp [CM.dst,M.rI]
  have hri0:M.rot⁻¹ d₀=d₃:=by
    apply M.rot.injective;rw [show M.rot (M.rot⁻¹ d₀)=d₀ by
      rw [← Pma,mul_inv_cancel];rfl];exact hrot3.symm
  have hri1:M.rot⁻¹ d₁=d₀:=by
    apply M.rot.injective;rw [show M.rot (M.rot⁻¹ d₁)=d₁ by
      rw [← Pma,mul_inv_cancel];rfl]
  have hri2:M.rot⁻¹ d₂=d₁:=by
    apply M.rot.injective;rw [show M.rot (M.rot⁻¹ d₂)=d₂ by
      rw [← Pma,mul_inv_cancel];rfl]
  have hri3:M.rot⁻¹ d₃=d₂:=by
    apply M.rot.injective;rw [show M.rot (M.rot⁻¹ d₃)=d₃ by
      rw [← Pma,mul_inv_cancel];rfl]
  have hva:v≠a:=M.tG.ne_of_adj (hds_spoke 0);have hvb:v≠b:=M.tG.ne_of_adj (hds_spoke 1);have hvc:v≠c:=M.tG.ne_of_adj (hds_spoke 2);have hvd:v≠d:=M.tG.ne_of_adj (hds_spoke 3);have hab_ne:a≠b:=hdst_inj.ne (by decide:(0:Fin 4)≠1);have hac_ne:a≠c:=hdst_inj.ne (by decide:(0:Fin 4)≠2);have had_ne:a≠d:=hdst_inj.ne (by decide:(0:Fin 4)≠3);have hbc_ne:b≠c:=hdst_inj.ne (by decide:(1:Fin 4)≠2)
  have hbd_ne:b≠d:=hdst_inj.ne (by decide:(1:Fin 4)≠3);have hcd_ne:c≠d:=hdst_inj.ne (by decide:(2:Fin 4)≠3)
  have hno_ac:¬ M.tG.Adj a c:=by
    intro hac
    have hfac:iFT M v a c:=by
      by_contra hnf;exact hno ⟨v,a,c,hds_spoke 0,hac,(hds_spoke 2).symm,hnf⟩
    rcases hfac with ⟨df,⟨hs,hd,h3⟩|⟨hs,hd,h3⟩⟩
    . have hdf:df=d₀:=hsimp _ _ (hs.trans hd₀.symm) hd
      rw [hdf,dFN_ri M htri d₀,hri0] at h3;exact hcd_ne h3.symm
    . have hdf:df=M.rev d₀:=hsimp _ _ hs (by change M.dst df=M.src (M.rev (M.rev d₀));rw [M.rI,hd,hd₀])
      rw [hdf,fNr_rot] at h3;exact hbc_ne h3
  let e0:=M.fN d₀;let e1:=M.fN d₁;let e2:=M.fN d₂;let e3:=M.fN d₃;let r0:=M.rev e0;let r1:=M.rev e1;let r2:=M.rev e2;let r3:=M.rev e3;have he0_s:M.src e0=a:=M.sFN d₀
  have he0_d:M.dst e0=d:=by rw [dFN_ri M htri d₀,hri0]
  have he1_s:M.src e1=b:=M.sFN d₁
  have he1_d:M.dst e1=a:=by rw [dFN_ri M htri d₁,hri1]
  have he2_s:M.src e2=c:=M.sFN d₂
  have he2_d:M.dst e2=b:=by rw [dFN_ri M htri d₂,hri2]
  have he3_s:M.src e3=d:=M.sFN d₃
  have he3_d:M.dst e3=c:=by rw [dFN_ri M htri d₃,hri3]
  have hr0_s:M.src r0=d:=he0_d
  have hr0_d:M.dst r0=a:=by simp [r0,CM.dst,M.rI,he0_s]
  have hr1_s:M.src r1=a:=he1_d
  have hr1_d:M.dst r1=b:=by simp [r1,CM.dst,M.rI,he1_s]
  have hr2_s:M.src r2=b:=he2_d
  have hr2_d:M.dst r2=c:=by simp [r2,CM.dst,M.rI,he2_s]
  have hr3_s:M.src r3=c:=he3_d
  have hr3_d:M.dst r3=d:=by simp [r3,CM.dst,M.rI,he3_s]
  have hrot_r1:M.rot r1=M.rev d₀:=by change M.fN e1=M.rev d₀;rw [show M.fN e1=M.fN (M.fN d₁) from rfl,fN2_rri M htri d₁,hri1]
  have hrot_d0':M.rot (M.rev d₀)=e0:=rfl
  have hrot_r2:M.rot r2=M.rev d₁:=by change M.fN e2=M.rev d₁;rw [show M.fN e2=M.fN (M.fN d₂) from rfl,fN2_rri M htri d₂,hri2]
  have hrot_d1':M.rot (M.rev d₁)=e1:=rfl
  have hrot_r3:M.rot r3=M.rev d₂:=by change M.fN e3=M.rev d₂;rw [show M.fN e3=M.fN (M.fN d₃) from rfl,fN2_rri M htri d₃,hri3]
  have hrot_d2':M.rot (M.rev d₂)=e2:=rfl
  have hrot_r0:M.rot r0=M.rev d₃:=by change M.fN e0=M.rev d₃;rw [show M.fN e0=M.fN (M.fN d₀) from rfl,fN2_rri M htri d₀,hri0]
  have hrot_d3':M.rot (M.rev d₃)=e3:=rfl;let Del:Finset M.D:={d₀,d₁,d₂,d₃,M.rev d₀,M.rev d₁,M.rev d₂,M.rev d₃,e0,e1,e2,e3}
  have hDs:∀ x:M.D,x∈Del ↔
      M.src x=v∨M.dst x=v ∨(M.src x=a∧M.dst x=d)∨(M.src x=b∧M.dst x=a) ∨(M.src x=c∧M.dst x=b)∨(M.src x=d∧M.dst x=c):=by
    intro x;simp only [Del,FmI,FmS];constructor
    . rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      . exact Or.inl hd₀
      . exact Or.inl hd₁_s
      . exact Or.inl hd₂_s
      . exact Or.inl hd₃_s
      . exact Or.inr (Or.inl (by rw [hdst_rev,hd₀]))
      . exact Or.inr (Or.inl (by rw [hdst_rev,hd₁_s]))
      . exact Or.inr (Or.inl (by rw [hdst_rev,hd₂_s]))
      . exact Or.inr (Or.inl (by rw [hdst_rev,hd₃_s]))
      . exact Or.inr (Or.inr (Or.inl ⟨he0_s,he0_d⟩))
      . exact Or.inr (Or.inr (Or.inr (Or.inl ⟨he1_s,he1_d⟩)))
      . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨he2_s,he2_d⟩))))
      . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨he3_s,he3_d⟩))))
    . rintro (hs|hd|⟨hs,hd⟩|⟨hs,hd⟩|⟨hs,hd⟩|⟨hs,hd⟩)
      . obtain ⟨i,rfl⟩:=hds_surj x hs
        fin_cases i<;>simp [d₁,d₂,d₃,pow_succ',pow_zero,Pma,Equiv.Perm.one_apply]
      . obtain ⟨i,hi⟩:=hds_surj (M.rev x) hd
        dsimp only at hi
        have hx:x=M.rev ((M.rot ^ i.1) d₀):=by rw [hi,M.rI]
        rw [hx];fin_cases i<;>simp [d₁,d₂,d₃,pow_succ',pow_zero,Pma,Equiv.Perm.one_apply]
      . have:x=e0:=hsimp _ _ (hs.trans he0_s.symm) (hd.trans he0_d.symm);tauto
      . have:x=e1:=hsimp _ _ (hs.trans he1_s.symm) (hd.trans he1_d.symm);tauto
      . have:x=e2:=hsimp _ _ (hs.trans he2_s.symm) (hd.trans he2_d.symm);tauto
      . have:x=e3:=hsimp _ _ (hs.trans he3_s.symm) (hd.trans he3_d.symm);tauto
  have hDel_card:Del.card=12:=by
    let pair:M.D→ M.V×M.V:=fun x=>(M.src x,M.dst x)
    have hinj:Set.InjOn pair (Del:Set M.D):=fun x _ y _ h =>
      hsimp x y (congrArg Prod.fst h) (congrArg Prod.snd h)
    have himg:Del.image pair =
        {(v,a),(v,b),(v,c),(v,d),(a,v),(b,v),(c,v),(d,v),(a,d),(b,a),(c,b),(d,c)}:=by
      ext p;simp only [Finset.mem_image,Del,FmI,FmS,pair];constructor
      . rintro ⟨x,rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl,rfl⟩
        . exact Or.inl (Prod.ext hd₀ rfl)
        . exact Or.inr (Or.inl (Prod.ext hd₁_s rfl))
        . exact Or.inr (Or.inr (Or.inl (Prod.ext hd₂_s rfl)))
        . exact Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext hd₃_s rfl))))
        . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext rfl (by rw [hdst_rev,hd₀]))))))
        . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext rfl (by rw [hdst_rev,hd₁_s])))))))
        . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext rfl (by rw [hdst_rev,hd₂_s]))))))))
        . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext rfl (by rw [hdst_rev,hd₃_s])))))))))
        . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext he0_s he0_d)))))))))
        . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext he1_s he1_d))))))))))
        . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext he2_s he2_d)))))))))))
        . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Prod.ext he3_s he3_d)))))))))))
      . rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
        . exact ⟨d₀,by simp,Prod.ext hd₀ rfl⟩
        . exact ⟨d₁,by simp,Prod.ext hd₁_s rfl⟩
        . exact ⟨d₂,by simp,Prod.ext hd₂_s rfl⟩
        . exact ⟨d₃,by simp,Prod.ext hd₃_s rfl⟩
        . exact ⟨M.rev d₀,by simp,Prod.ext rfl (by rw [hdst_rev,hd₀])⟩
        . exact ⟨M.rev d₁,by simp,Prod.ext rfl (by rw [hdst_rev,hd₁_s])⟩
        . exact ⟨M.rev d₂,by simp,Prod.ext rfl (by rw [hdst_rev,hd₂_s])⟩
        . exact ⟨M.rev d₃,by simp,Prod.ext rfl (by rw [hdst_rev,hd₃_s])⟩
        . exact ⟨e0,by simp,Prod.ext he0_s he0_d⟩
        . exact ⟨e1,by simp,Prod.ext he1_s he1_d⟩
        . exact ⟨e2,by simp,Prod.ext he2_s he2_d⟩
        . exact ⟨e3,by simp,Prod.ext he3_s he3_d⟩
    rw [← Finset.card_image_of_injOn hinj,himg];let S1:Finset (M.V×M.V):={(v,a),(v,b),(v,c),(v,d)};let S2:Finset (M.V×M.V):={(a,v),(b,v),(c,v),(d,v)};let S3:Finset (M.V×M.V):={(a,d),(b,a),(c,b),(d,c)}
    have heq_u:({(v,a),(v,b),(v,c),(v,d),(a,v),(b,v),(c,v),(d,v),(a,d),(b,a),(c,b),(d,c)} : Finset (M.V×M.V))=(S1∪S2)∪S3:=by ext p;simp only [S1,S2,S3,FmUn,FmI,FmS];tauto
    have hc1:S1.card=4:=by
      simp only [S1]
      rw [FcI (by simp [hab_ne,hac_ne,had_ne]),FcI (by simp [hbc_ne,hbd_ne]),FcI (by simp [hcd_ne]),FcS]
    have hc2:S2.card=4:=by
      simp only [S2]
      rw [FcI (by simp [hab_ne,hac_ne,had_ne]),FcI (by simp [hbc_ne,hbd_ne]),FcI (by simp [hcd_ne]),FcS]
    have hc3:S3.card=4:=by
      simp only [S3]
      rw [FcI (by simp [hab_ne,hac_ne,had_ne]),FcI (by simp [hbc_ne,hbd_ne]),FcI (by simp [hcd_ne]),FcS]
    have hd12:Disjoint S1 S2:=Finset.disjoint_left.mpr fun p hp1 hp2=>by
      simp only [S1,FmI,FmS] at hp1;simp only [S2,FmI,FmS] at hp2
      have h1:p.1=v:=by rcases hp1 with rfl|rfl|rfl|rfl<;>rfl
      rcases hp2 with rfl|rfl|rfl|rfl<;>exact absurd h1.symm (by assumption)
    have hd123:Disjoint (S1∪S2) S3:=Finset.disjoint_left.mpr fun p hp12 hp3=>by
      simp only [S3,FmI,FmS] at hp3
      have hne1:p.1≠v:=by rcases hp3 with rfl|rfl|rfl|rfl<;>exact Ne.symm (by assumption)
      have hne2:p.2≠v:=by rcases hp3 with rfl|rfl|rfl|rfl<;>exact Ne.symm (by assumption)
      rcases FmUn.mp hp12 with hp1|hp2
      . simp only [S1,FmI,FmS] at hp1
        exact hne1 (by rcases hp1 with rfl|rfl|rfl|rfl<;>rfl)
      . simp only [S2,FmI,FmS] at hp2
        exact hne2 (by rcases hp2 with rfl|rfl|rfl|rfl<;>rfl)
    rw [heq_u,Finset.card_union_of_disjoint hd123,Finset.card_union_of_disjoint hd12,hc1,hc2,hc3]
  have hr_not_Del:r0∉Del∧r1∉Del∧r2∉Del∧r3∉Del:=by
    refine ⟨?_,?_,?_,?_⟩<;>rw [hDs] <;>
      simp [hr0_s,hr0_d,hr1_s,hr1_d,hr2_s,hr2_d,hr3_s,hr3_d,hva.symm,hvb.symm,hvc.symm,hvd.symm,hab_ne,hab_ne.symm,hac_ne,hac_ne.symm,had_ne,had_ne.symm,hbc_ne,hbc_ne.symm,hbd_ne,hbd_ne.symm,hcd_ne,hcd_ne.symm]
  have hrot_e_clean:∀ (ej rj dj:M.D),M.rot rj=M.rev dj→ M.rot (M.rev dj)=ej →
      ej∈Del→ rj∉Del →
      (∀ x:M.D,M.src x=M.src ej→ x∈Del→ x=M.rev dj∨x=ej) →
      4≤ M.tG.degree (M.src ej) →
      M.rot ej∉Del∧M.rot ej≠rj:=by
    intro ej rj dj h1 h2 hej hrj honly hdeg_ge
    have hne_er:ej≠rj:=fun h=>hrj (h▸hej)
    have hne_r:M.rot ej≠rj:=by
      intro hEq
      have hsr:M.src rj=M.src ej:=by rw [← M.sR rj,h1,← M.sR (M.rev dj),h2]
      have hsub:Finset.univ.filter (fun x:M.D=>M.src x=M.src ej)⊆{rj,M.rev dj,ej}:=by
        intro x hx;have hxs:M.src x=M.src ej:=(FmF.mp hx).2;obtain ⟨k,rfl⟩:=(pSn M.rot rj x).mp (M.vC rj x (hsr.trans hxs.symm))
        have hpow3:∀ m:ℕ,(M.rot ^ m) rj∈({rj,M.rev dj,ej} : Finset M.D):=by
          intro m;induction m with
          | zero=>simp
          | succ m ih =>
            rw [pow_succ',Pma];simp only [FmI,FmS] at ih ⊢;rcases ih with h|h|h
            . rw [h,h1];exact Or.inr (Or.inl rfl)
            . rw [h,h2];exact Or.inr (Or.inr rfl)
            . rw [h,hEq];exact Or.inl rfl
        exact hpow3 k
      have hc:=Finset.card_le_card hsub;rw [cDa_deg M hsimp] at hc
      have hle3:({rj,M.rev dj,ej} : Finset M.D).card≤ 3 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
      omega
    refine ⟨fun hmem=>?_,hne_r⟩
    rcases honly (M.rot ej) (M.sR ej) hmem with h|h
    . exact hne_er (M.rot.injective (h.trans h1.symm))
    . have h2':ej=M.rev dj:=M.rot.injective (h.trans h2.symm)
      rw [← h2'] at h1;exact hne_er (M.rot.injective (h.trans h1.symm))
  have honly_a:∀ x:M.D,M.src x=a→ x∈Del→ x=M.rev d₀∨x=e0:=fun x hs hx=>by
    rw [hDs] at hx;rcases hx with hv'|hv'|⟨_,hd'⟩|⟨hs',_⟩|⟨hs',_⟩|⟨hs',_⟩
    . exact absurd (hs.symm.trans hv') hva.symm
    . left;exact hsimp _ _ hs (by change M.dst x=M.src (M.rev (M.rev d₀));rw [M.rI,hv',hd₀])
    . right;exact hsimp _ _ (hs.trans he0_s.symm) (hd'.trans he0_d.symm)
    . exact absurd (hs.symm.trans hs') hab_ne
    . exact absurd (hs.symm.trans hs') hac_ne
    . exact absurd (hs.symm.trans hs') had_ne
  have honly_b:∀ x:M.D,M.src x=b→ x∈Del→ x=M.rev d₁∨x=e1:=fun x hs hx=>by
    rw [hDs] at hx;rcases hx with hv'|hv'|⟨hs',_⟩|⟨_,hd'⟩|⟨hs',_⟩|⟨hs',_⟩
    . exact absurd (hs.symm.trans hv') hvb.symm
    . left;exact hsimp _ _ hs (by rw [hdst_rev,hd₁_s];exact hv')
    . exact absurd (hs.symm.trans hs') hab_ne.symm
    . right;exact hsimp _ _ (hs.trans he1_s.symm) (hd'.trans he1_d.symm)
    . exact absurd (hs.symm.trans hs') hbc_ne
    . exact absurd (hs.symm.trans hs') hbd_ne
  have honly_c:∀ x:M.D,M.src x=c→ x∈Del→ x=M.rev d₂∨x=e2:=fun x hs hx=>by
    rw [hDs] at hx;rcases hx with hv'|hv'|⟨hs',_⟩|⟨hs',_⟩|⟨_,hd'⟩|⟨hs',_⟩
    . exact absurd (hs.symm.trans hv') hvc.symm
    . left;exact hsimp _ _ hs (by rw [hdst_rev,hd₂_s];exact hv')
    . exact absurd (hs.symm.trans hs') hac_ne.symm
    . exact absurd (hs.symm.trans hs') hbc_ne.symm
    . right;exact hsimp _ _ (hs.trans he2_s.symm) (hd'.trans he2_d.symm)
    . exact absurd (hs.symm.trans hs') hcd_ne
  have honly_d:∀ x:M.D,M.src x=d→ x∈Del→ x=M.rev d₃∨x=e3:=fun x hs hx=>by
    rw [hDs] at hx;rcases hx with hv'|hv'|⟨hs',_⟩|⟨hs',_⟩|⟨hs',_⟩|⟨_,hd'⟩
    . exact absurd (hs.symm.trans hv') hvd.symm
    . left;exact hsimp _ _ hs (by rw [hdst_rev,hd₃_s];exact hv')
    . exact absurd (hs.symm.trans hs') had_ne.symm
    . exact absurd (hs.symm.trans hs') hbd_ne.symm
    . exact absurd (hs.symm.trans hs') hcd_ne.symm
    . right;exact hsimp _ _ (hs.trans he3_s.symm) (hd'.trans he3_d.symm)
  have hre0:=hrot_e_clean e0 r1 d₀ hrot_r1 hrot_d0' (by simp [Del]) hr_not_Del.2.1 (by rw [he0_s];exact honly_a) (hdeg_ge4 _);have hre1:=hrot_e_clean e1 r2 d₁ hrot_r2 hrot_d1' (by simp [Del]) hr_not_Del.2.2.1 (by rw [he1_s];exact honly_b) (hdeg_ge4 _);have hre2:=hrot_e_clean e2 r3 d₂ hrot_r3 hrot_d2' (by simp [Del]) hr_not_Del.2.2.2 (by rw [he2_s];exact honly_c) (hdeg_ge4 _)
  have hre3:=hrot_e_clean e3 r0 d₃ hrot_r0 hrot_d3' (by simp [Del]) hr_not_Del.1 (by rw [he3_s];exact honly_d) (hdeg_ge4 _)
  have hr_ne:r0≠r1∧r0≠r2∧r0≠r3∧r1≠r2∧r1≠r3∧r2≠r3:=by
    refine ⟨?_,?_,?_,?_,?_,?_⟩<;>intro h<;>have hs:=congrArg M.src h <;>
      simp only [hr0_s,hr1_s,hr2_s,hr3_s] at hs <;>
      first|exact had_ne hs.symm|exact hbd_ne hs.symm|exact hcd_ne hs.symm
            | exact hab_ne hs|exact hac_ne hs|exact hbc_ne hs
  have hme_ne:M.rot e0≠M.rot e1∧M.rot e0≠M.rot e2∧M.rot e0≠M.rot e3 ∧M.rot e1≠M.rot e2∧M.rot e1≠M.rot e3∧M.rot e2≠M.rot e3:=by
    refine ⟨?_,?_,?_,?_,?_,?_⟩<;>intro h<;>have hs:=congrArg M.src h <;>
      simp only [M.sR,he0_s,he1_s,he2_s,he3_s] at hs <;>
      first|exact hab_ne hs|exact hac_ne hs|exact had_ne hs
            | exact hbc_ne hs|exact hbd_ne hs|exact hcd_ne hs
  have hr_ne_s:r1≠r0∧r2≠r0∧r3≠r0∧r2≠r1∧r3≠r1∧r3≠r2 :=
    ⟨hr_ne.1.symm,hr_ne.2.1.symm,hr_ne.2.2.1.symm,hr_ne.2.2.2.1.symm,hr_ne.2.2.2.2.1.symm,hr_ne.2.2.2.2.2.symm⟩
  have hme_ne_s:M.rot e1≠M.rot e0∧M.rot e2≠M.rot e0∧M.rot e3≠M.rot e0 ∧M.rot e2≠M.rot e1∧M.rot e3≠M.rot e1∧M.rot e3≠M.rot e2 :=
    ⟨hme_ne.1.symm,hme_ne.2.1.symm,hme_ne.2.2.1.symm,hme_ne.2.2.2.1.symm,hme_ne.2.2.2.2.1.symm,hme_ne.2.2.2.2.2.symm⟩
  have hds_eq0:(M.rot ^ (0:Fin 4).val) d₀=d₀:=rfl
  have hds_eq1:(M.rot ^ (1:Fin 4).val) d₀=d₁:=by change (M.rot ^ 1) d₀=M.rot d₀;simp [pow_one]
  have hds_eq2:(M.rot ^ (2:Fin 4).val) d₀=d₂:=by change (M.rot ^ 2) d₀=M.rot (M.rot d₀);simp [pow_succ',pow_zero,Pma]
  have hds_eq3:(M.rot ^ (3:Fin 4).val) d₀=d₃:=by change (M.rot ^ 3) d₀=M.rot (M.rot (M.rot d₀));simp [pow_succ',pow_zero,Pma]
  let V1:={x:M.V // x≠v∧x≠c};let D1:={x:M.D // x∉Del}
  let qV:∀ x:M.V,x≠v→ V1:=fun x hx =>
    if hxc:x=c then ⟨a,hva.symm,hac_ne⟩ else ⟨x,hx,hxc⟩
  have hsrc_nev:∀ x:D1,M.src x.1≠v:=fun x h=>x.2 ((hDs x.1).mpr (Or.inl h))
  let src1:D1→ V1:=fun x=>qV (M.src x.1) (hsrc_nev x)
  let v1F:D1→ D1:=fun x =>
    if h1:x.1=r1 then ⟨r2,hr_not_Del.2.2.1⟩
    else if h2:x.1=r2 then ⟨r1,hr_not_Del.2.1⟩
    else if h3:x.1=r3 then ⟨r0,hr_not_Del.1⟩
    else if h0:x.1=r0 then ⟨r3,hr_not_Del.2.2.2⟩
    else ⟨M.rev x.1,fun hmem=>by
      rw [hDs] at hmem;have hx:=x.2;rw [hDs] at hx;rcases hmem with hs|hd|⟨hs,hd⟩|⟨hs,hd⟩|⟨hs,hd⟩|⟨hs,hd⟩
      . exact hx (Or.inr (Or.inl hs))
      . exact hx (Or.inl (by simpa [CM.dst,M.rI] using hd))
      . exact h0 (hsimp _ _ (((hdst_rev x.1).symm.trans hd).trans hr0_s.symm) (hs.trans hr0_d.symm))
      . exact h1 (hsimp _ _ (((hdst_rev x.1).symm.trans hd).trans hr1_s.symm) (hs.trans hr1_d.symm))
      . exact h2 (hsimp _ _ (((hdst_rev x.1).symm.trans hd).trans hr2_s.symm) (hs.trans hr2_d.symm))
      . exact h3 (hsimp _ _ (((hdst_rev x.1).symm.trans hd).trans hr3_s.symm) (hs.trans hr3_d.symm))⟩
  have hrev1_invol:∀ x:D1,v1F (v1F x)=x:=by
    intro ⟨x,hx⟩;apply Subtype.ext;dsimp only [v1F]
    by_cases h1:x=r1;· subst h1;simp only [hr_ne,hr_ne_s,↓reduceDIte,eq_self_iff_true]
    by_cases h2:x=r2;· subst h2;simp only [hr_ne,hr_ne_s,↓reduceDIte,eq_self_iff_true]
    by_cases h3:x=r3;· subst h3;simp only [hr_ne,hr_ne_s,↓reduceDIte,eq_self_iff_true]
    by_cases h0:x=r0;· subst h0;simp only [hr_ne,hr_ne_s,↓reduceDIte,eq_self_iff_true]
    have hnr1:M.rev x≠r1:=fun h=>hx (by rw [← M.rI x,h];simp [r1,M.rI,Del])
    have hnr2:M.rev x≠r2:=fun h=>hx (by rw [← M.rI x,h];simp [r2,M.rI,Del])
    have hnr3:M.rev x≠r3:=fun h=>hx (by rw [← M.rI x,h];simp [r3,M.rI,Del])
    have hnr0:M.rev x≠r0:=fun h=>hx (by rw [← M.rI x,h];simp [r0,M.rI,Del])
    simp only [h1,h2,h3,h0,hnr1,hnr2,hnr3,hnr0,↓reduceDIte,eq_self_iff_true,M.rI]
  let r1F:D1→ D1:=fun x =>
    if h1:x.1=r1 then ⟨M.rot e2,hre2.1⟩
    else if h2:x.1=r2 then ⟨M.rot e1,hre1.1⟩
    else if h3:x.1=r3 then ⟨M.rot e0,hre0.1⟩
    else if h0:x.1=r0 then ⟨M.rot e3,hre3.1⟩
    else ⟨M.rot x.1,fun hmem=>by
      rw [hDs] at hmem;have hsrc_x:M.src x.1≠v:=hsrc_nev x;rcases hmem with hs|hd|⟨hs,hd⟩|⟨hs,hd⟩|⟨hs,hd⟩|⟨hs,hd⟩
      . rw [M.sR] at hs;exact hsrc_x hs
      . obtain ⟨i,hi⟩:=hds_surj (M.rev (M.rot x.1)) hd
        dsimp only at hi
        have hmx:M.rot x.1=M.rev ((M.rot ^ i.1) d₀):=by rw [hi,M.rI]
        have hilt:=i.2
        interval_cases i.1
        . simp only [pow_zero,Equiv.Perm.one_apply] at hmx
          exact h1 (M.rot.injective (hmx.trans hrot_r1.symm))
        . simp only [pow_one] at hmx
          exact h2 (M.rot.injective (hmx.trans hrot_r2.symm))
        . simp only [pow_succ',pow_zero,Pma,Equiv.Perm.one_apply] at hmx
          exact h3 (M.rot.injective (hmx.trans hrot_r3.symm))
        . simp only [pow_succ',pow_zero,Pma,Equiv.Perm.one_apply] at hmx
          exact h0 (M.rot.injective (hmx.trans hrot_r0.symm))
      . exact x.2 ((M.rot.injective ((hsimp _ _ (hs.trans he0_s.symm) (hd.trans he0_d.symm)).trans hrot_d0'.symm))▸by simp [Del])
      . exact x.2 ((M.rot.injective ((hsimp _ _ (hs.trans he1_s.symm) (hd.trans he1_d.symm)).trans hrot_d1'.symm))▸by simp [Del])
      . exact x.2 ((M.rot.injective ((hsimp _ _ (hs.trans he2_s.symm) (hd.trans he2_d.symm)).trans hrot_d2'.symm))▸by simp [Del])
      . exact x.2 ((M.rot.injective ((hsimp _ _ (hs.trans he3_s.symm) (hd.trans he3_d.symm)).trans hrot_d3'.symm))▸by simp [Del])⟩
  let i1F:D1→ D1:=fun x =>
    if h2:x.1=M.rot e2 then ⟨r1,hr_not_Del.2.1⟩
    else if h1:x.1=M.rot e1 then ⟨r2,hr_not_Del.2.2.1⟩
    else if h0:x.1=M.rot e0 then ⟨r3,hr_not_Del.2.2.2⟩
    else if h3:x.1=M.rot e3 then ⟨r0,hr_not_Del.1⟩
    else ⟨M.rot⁻¹ x.1,fun hmem=>by
      rw [hDs] at hmem;have hsrc_x:M.src x.1≠v:=hsrc_nev x
      have hrm:M.rot (M.rot⁻¹ x.1)=x.1:=by rw [← Pma,mul_inv_cancel];rfl
      rcases hmem with hs|hd|⟨hs,hd⟩|⟨hs,hd⟩|⟨hs,hd⟩|⟨hs,hd⟩
      . exact hsrc_x ((M.sRs x.1).symm.trans hs)
      . obtain ⟨i,hi⟩:=hds_surj (M.rev (M.rot⁻¹ x.1)) hd
        dsimp only at hi
        have hx_eq:x.1=M.rot (M.rev ((M.rot ^ i.1) d₀)):=by rw [← hrm,← M.rI (M.rot⁻¹ x.1),hi]
        have hilt:=i.2
        interval_cases i.1
        . simp only [pow_zero,Equiv.Perm.one_apply] at hx_eq
          exact x.2 (by rw [hx_eq,hrot_d0'];simp [Del])
        . simp only [pow_one] at hx_eq
          exact x.2 (by rw [hx_eq,hrot_d1'];simp [Del])
        . simp only [pow_succ',pow_zero,Pma,Equiv.Perm.one_apply] at hx_eq
          exact x.2 (by rw [hx_eq,hrot_d2'];simp [Del])
        . simp only [pow_succ',pow_zero,Pma,Equiv.Perm.one_apply] at hx_eq
          exact x.2 (by rw [hx_eq,hrot_d3'];simp [Del])
      . exact h0 (by rw [← hrm,hsimp _ _ (hs.trans he0_s.symm) (hd.trans he0_d.symm)])
      . exact h1 (by rw [← hrm,hsimp _ _ (hs.trans he1_s.symm) (hd.trans he1_d.symm)])
      . exact h2 (by rw [← hrm,hsimp _ _ (hs.trans he2_s.symm) (hd.trans he2_d.symm)])
      . exact h3 (by rw [← hrm,hsimp _ _ (hs.trans he3_s.symm) (hd.trans he3_d.symm)])⟩
  have hrot1_left:Function.LeftInverse i1F r1F:=by
    intro ⟨x,hx⟩;apply Subtype.ext;dsimp only [r1F,i1F]
    by_cases h1:x=r1;· subst h1;simp only [hr_ne,hr_ne_s,hme_ne,hme_ne_s,↓reduceDIte,eq_self_iff_true]
    by_cases h2:x=r2;· subst h2;simp only [hr_ne,hr_ne_s,hme_ne,hme_ne_s,↓reduceDIte,eq_self_iff_true]
    by_cases h3:x=r3;· subst h3;simp only [hr_ne,hr_ne_s,hme_ne,hme_ne_s,↓reduceDIte,eq_self_iff_true]
    by_cases h0:x=r0;· subst h0;simp only [hr_ne,hr_ne_s,hme_ne,hme_ne_s,↓reduceDIte,eq_self_iff_true]
    have hn0:M.rot x≠M.rot e0:=fun h=>hx (M.rot.injective h▸by simp [Del])
    have hn1:M.rot x≠M.rot e1:=fun h=>hx (M.rot.injective h▸by simp [Del])
    have hn2:M.rot x≠M.rot e2:=fun h=>hx (M.rot.injective h▸by simp [Del])
    have hn3:M.rot x≠M.rot e3:=fun h=>hx (M.rot.injective h▸by simp [Del])
    simp only [h1,h2,h3,h0,hn0,hn1,hn2,hn3,↓reduceDIte,eq_self_iff_true];change M.rot⁻¹ (M.rot x)=x;rw [← Pma,inv_mul_cancel];rfl
  have hrot1_right:Function.RightInverse i1F r1F:=by
    intro ⟨x,hx⟩;apply Subtype.ext;dsimp only [r1F,i1F]
    by_cases h2:x=M.rot e2;· subst h2;simp only [hr_ne,hr_ne_s,hme_ne,hme_ne_s,↓reduceDIte,eq_self_iff_true]
    by_cases h1:x=M.rot e1;· subst h1;simp only [hr_ne,hr_ne_s,hme_ne,hme_ne_s,↓reduceDIte,eq_self_iff_true]
    by_cases h0:x=M.rot e0;· subst h0;simp only [hr_ne,hr_ne_s,hme_ne,hme_ne_s,↓reduceDIte,eq_self_iff_true]
    by_cases h3:x=M.rot e3;· subst h3;simp only [hr_ne,hr_ne_s,hme_ne,hme_ne_s,↓reduceDIte,eq_self_iff_true]
    have hnr1:M.rot⁻¹ x≠r1:=fun h=>hx (by
      have:=congrArg M.rot h
      rw [show M.rot (M.rot⁻¹ x)=x by rw [← Pma,mul_inv_cancel];rfl,hrot_r1] at this
      rw [this];simp [Del])
    have hnr2:M.rot⁻¹ x≠r2:=fun h=>hx (by
      have:=congrArg M.rot h
      rw [show M.rot (M.rot⁻¹ x)=x by rw [← Pma,mul_inv_cancel];rfl,hrot_r2] at this
      rw [this];simp [Del])
    have hnr3:M.rot⁻¹ x≠r3:=fun h=>hx (by
      have:=congrArg M.rot h
      rw [show M.rot (M.rot⁻¹ x)=x by rw [← Pma,mul_inv_cancel];rfl,hrot_r3] at this
      rw [this];simp [Del])
    have hnr0:M.rot⁻¹ x≠r0:=fun h=>hx (by
      have:=congrArg M.rot h
      rw [show M.rot (M.rot⁻¹ x)=x by rw [← Pma,mul_inv_cancel];rfl,hrot_r0] at this
      rw [this];simp [Del])
    simp only [h2,h1,h0,h3,hnr1,hnr2,hnr3,hnr0,↓reduceDIte,eq_self_iff_true];change M.rot (M.rot⁻¹ x)=x;rw [← Pma,mul_inv_cancel];rfl
  let r1P:Equiv.Perm D1:=⟨r1F,i1F,hrot1_left,hrot1_right⟩
  have harc:∀ (ej rj dj:M.D),M.rot rj=M.rev dj→ M.rot (M.rev dj)=ej →
      M.rev dj∈Del→ ej∈Del →
      (∀ z:M.D,M.src z=M.src ej→ z∈({r0,r1,r2,r3} : Finset M.D)→ z=rj) →
      ∀ (hstart:M.rot ej∉Del) (y:D1),M.src y.1=M.src ej →
        (pS r1P).r ⟨M.rot ej,hstart⟩ y:=by
    intro ej rj dj h1 h2 hdel_dj hdel_ej honly_r hstart y hy
    by_cases hy0:y.1=M.rot ej
    . exact (pSn r1P _ _).mpr ⟨0,Subtype.ext hy0.symm⟩
    . obtain ⟨k,hk⟩:=(pSn M.rot (M.rot ej) y.1).mp
        (M.vC (M.rot ej) y.1 ((M.sR ej).trans hy.symm))
      have hex_m:∃ m:ℕ,0 < m∧(M.rot ^ m) (M.rot ej)=y.1:=by
        cases k with
        | zero=>exact absurd hk.symm hy0
        | succ k'=>exact ⟨k'+1,by omega,hk⟩
      let m:=Nat.find hex_m;have hm_eq:(M.rot ^ m) (M.rot ej)=y.1:=(Nat.find_spec hex_m).2
      have hm_min:∀ j,0 < j→ j < m→ (M.rot ^ j) (M.rot ej)≠y.1 :=
        fun j ha hb h=>Nat.find_min hex_m hb ⟨ha,h⟩
      have hno_rj:∀ j,j < m→ (M.rot ^ j) (M.rot ej)≠rj:=by
        intro j hjm hEq
        have hj3:(M.rot ^ (j+3)) (M.rot ej)=M.rot ej:=by rw [pow_succ',Pma,pow_succ',Pma,pow_succ',Pma,hEq,h1,h2]
        by_cases hlt3:j+3 < m
        . have hsh:(M.rot ^ (m - (j+3))) (M.rot ej)=y.1:=by
            conv_rhs=>rw [← hm_eq,← show (m - (j+3))+(j+3)=m by omega]
            rw [pow_add,Pma,hj3]
          exact hm_min (m - (j+3)) (by omega) (by omega) hsh
        . have hcases:m=j+1∨m=j+2∨m=j+3:=by omega
          rcases hcases with h'|h'|h'
          . have hy':y.1=M.rev dj:=by
              rw [← hm_eq,h',pow_succ',Pma,hEq,h1]
            exact y.2 (hy'▸hdel_dj)
          . have hy':y.1=ej:=by
              rw [← hm_eq,h',pow_succ',Pma,pow_succ',Pma,hEq,h1,h2]
            exact y.2 (hy'▸hdel_ej)
          . rw [h',hj3] at hm_eq;exact hy0 hm_eq.symm
      have hpow:∀ j,j≤ m→ ((r1P ^ j) ⟨M.rot ej,hstart⟩).1=(M.rot ^ j) (M.rot ej):=by
        intro j;induction j with
        | zero=>intro _;rfl
        | succ j ih =>
          intro hjle;rw [pow_succ',Pma,pow_succ',Pma];have hj_eq:=ih (by omega)
          have hsrc_j:M.src ((M.rot ^ j) (M.rot ej))=M.src ej:=by
            clear ih hjle hj_eq hno_rj hm_min hm_eq
            induction j with
            | zero=>exact M.sR ej
            | succ q ihq=>rw [pow_succ',Pma,M.sR,ihq]
          have hnot_r:(M.rot ^ j) (M.rot ej)∉({r0,r1,r2,r3} : Finset M.D):=fun hmem =>
            hno_rj j (by omega) (honly_r _ hsrc_j hmem)
          simp only [FmI,FmS,not_or] at hnot_r
          show (r1F ((r1P ^ j) ⟨M.rot ej,hstart⟩)).1=M.rot ((M.rot ^ j) (M.rot ej))
          dsimp only [r1F]
          rw [dif_neg (by rw [hj_eq];exact hnot_r.2.1),dif_neg (by rw [hj_eq];exact hnot_r.2.2.1),dif_neg (by rw [hj_eq];exact hnot_r.2.2.2),dif_neg (by rw [hj_eq];exact hnot_r.1)]
          exact congrArg M.rot hj_eq
      exact (pSn r1P _ _).mpr ⟨m,Subtype.ext ((hpow m le_rfl).trans hm_eq)⟩
  let rev1Perm:Equiv.Perm D1:=⟨v1F,v1F,hrev1_invol,hrev1_invol⟩
  have hM1_rev_ne:∀ d:D1,rev1Perm d≠d:=by
    intro ⟨x,hx⟩ hEq;have hv:(v1F ⟨x,hx⟩).1=x:=congrArg Subtype.val hEq;dsimp only [v1F] at hv
    by_cases h1:x=r1
    . rw [dif_pos h1] at hv;exact hr_ne.2.2.2.1 (h1.symm.trans hv.symm)
    by_cases h2:x=r2
    . rw [dif_neg h1,dif_pos h2] at hv;exact hr_ne.2.2.2.1 (hv.trans h2)
    by_cases h3:x=r3
    . rw [dif_neg h1,dif_neg h2,dif_pos h3] at hv;exact hr_ne.2.2.1 (hv.trans h3)
    by_cases h0:x=r0
    . rw [dif_neg h1,dif_neg h2,dif_neg h3,dif_pos h0] at hv;exact hr_ne.2.2.1 (h0.symm.trans hv.symm)
    rw [dif_neg h1,dif_neg h2,dif_neg h3,dif_neg h0] at hv;exact M.rev_ne x hv
  have hM1_src_rot:∀ d:D1,src1 (r1P d)=src1 d:=by
    intro ⟨x,hx⟩;apply Subtype.ext;change (src1 (r1F ⟨x,hx⟩)).1=(src1 ⟨x,hx⟩).1;dsimp only [r1F]
    by_cases h1:x=r1
    . rw [dif_pos h1];subst h1;simp [src1,qV,hr1_s,M.sR,he2_s,hac_ne]
    by_cases h2:x=r2
    . rw [dif_neg h1,dif_pos h2];subst h2;simp [src1,qV,hr2_s,M.sR,he1_s,hbc_ne]
    by_cases h3:x=r3
    . rw [dif_neg h1,dif_neg h2,dif_pos h3];subst h3;simp [src1,qV,hr3_s,M.sR,he0_s,hac_ne]
    by_cases h0:x=r0
    . rw [dif_neg h1,dif_neg h2,dif_neg h3,dif_pos h0];subst h0;simp [src1,qV,hr0_s,M.sR,he3_s,hcd_ne.symm]
    rw [dif_neg h1,dif_neg h2,dif_neg h3,dif_neg h0];simp [src1,M.sR]
  have hM1_no_loop:∀ d:D1,src1 (rev1Perm d)≠src1 d:=by
    intro ⟨x,hx⟩ hEq;have hv:(src1 (v1F ⟨x,hx⟩)).1=(src1 ⟨x,hx⟩).1:=congrArg Subtype.val hEq;dsimp only [v1F] at hv
    by_cases h1:x=r1
    . rw [dif_pos h1] at hv;subst h1;simp [src1,qV,hr1_s,hr2_s,hac_ne,hbc_ne,hab_ne.symm] at hv
    by_cases h2:x=r2
    . rw [dif_neg h1,dif_pos h2] at hv;subst h2;simp [src1,qV,hr1_s,hr2_s,hac_ne,hbc_ne,hab_ne] at hv
    by_cases h3:x=r3
    . rw [dif_neg h1,dif_neg h2,dif_pos h3] at hv;subst h3;simp [src1,qV,hr3_s,hr0_s,hcd_ne.symm,had_ne.symm] at hv
    by_cases h0:x=r0
    . rw [dif_neg h1,dif_neg h2,dif_neg h3,dif_pos h0] at hv;subst h0;simp [src1,qV,hr3_s,hr0_s,hcd_ne.symm,had_ne] at hv
    rw [dif_neg h1,dif_neg h2,dif_neg h3,dif_neg h0] at hv;dsimp only [src1,qV] at hv
    by_cases hc1:M.src (M.rev x)=c<;>by_cases hc2:M.src x=c
    . exact M.no_loop x (hc1.trans hc2.symm)
    . rw [dif_pos hc1,dif_neg hc2] at hv;dsimp only at hv
      have h':M.tG.Adj (M.src x) (M.src (M.rev x)):=M.aOD x;rw [← hv,hc1] at h';exact hno_ac h'
    . rw [dif_neg hc1,dif_pos hc2] at hv;dsimp only at hv
      have h':M.tG.Adj (M.src (M.rev x)) (M.src x):=(M.aOD x).symm;rw [hv,hc2] at h';exact hno_ac h'
    . rw [dif_neg hc1,dif_neg hc2] at hv;exact M.no_loop x hv
  have hM1_vcyc:∀ x y:D1,src1 x=src1 y→ (pS r1P).r x y:=by
      intro x y hsrc;have hqv:(src1 x).1=(src1 y).1:=congrArg Subtype.val hsrc
      by_cases hxa:(src1 x).1=a
      ·
        have hstep_ac:(pS r1P).r ⟨M.rot e0,hre0.1⟩ ⟨M.rot e2,hre2.1⟩:=by
          have hr1_reach:(pS r1P).r ⟨M.rot e0,hre0.1⟩ ⟨r1,hr_not_Del.2.1⟩ :=
            harc e0 r1 d₀ hrot_r1 hrot_d0' (by simp [Del]) (by simp [Del])
              (fun z hs hm=>by
                simp only [FmI,FmS] at hm;rcases hm with rfl|rfl|rfl|rfl
                . exact absurd (hr0_s.symm.trans (hs.trans he0_s)) had_ne.symm
                . rfl
                . exact absurd (hr2_s.symm.trans (hs.trans he0_s)) hab_ne.symm
                . exact absurd (hr3_s.symm.trans (hs.trans he0_s)) hac_ne.symm)
              hre0.1 ⟨r1,hr_not_Del.2.1⟩ (hr1_s.trans he0_s.symm)
          have hjump:r1P ⟨r1,hr_not_Del.2.1⟩=⟨M.rot e2,hre2.1⟩:=by apply Subtype.ext;simp [r1P,r1F]
          exact (pS r1P).trans hr1_reach ⟨1,by rw [zpow_one];exact hjump⟩
        have hreach_e0:∀ z:D1,(src1 z).1=a→ (pS r1P).r ⟨M.rot e0,hre0.1⟩ z:=by
          intro z hz;dsimp only [src1,qV] at hz
          by_cases hzc:M.src z.1=c
          . have hz2:=harc e2 r3 d₂ hrot_r3 hrot_d2' (by simp [Del]) (by simp [Del])
              (fun w hs hm=>by
                simp only [FmI,FmS] at hm;rcases hm with rfl|rfl|rfl|rfl
                . exact absurd (hr0_s.symm.trans (hs.trans he2_s)) hcd_ne.symm
                . exact absurd (hr1_s.symm.trans (hs.trans he2_s)) hac_ne
                . exact absurd (hr2_s.symm.trans (hs.trans he2_s)) hbc_ne
                . rfl)
              hre2.1 z (hzc.trans he2_s.symm)
            exact (pS r1P).trans hstep_ac hz2
          . rw [dif_neg hzc] at hz
            exact harc e0 r1 d₀ hrot_r1 hrot_d0' (by simp [Del]) (by simp [Del])
              (fun w hs hm=>by
                simp only [FmI,FmS] at hm;rcases hm with rfl|rfl|rfl|rfl
                . exact absurd (hr0_s.symm.trans (hs.trans he0_s)) had_ne.symm
                . rfl
                . exact absurd (hr2_s.symm.trans (hs.trans he0_s)) hab_ne.symm
                . exact absurd (hr3_s.symm.trans (hs.trans he0_s)) hac_ne.symm)
              hre0.1 z (hz.trans he0_s.symm)
        exact (pS r1P).trans ((pS r1P).symm (hreach_e0 x hxa))
          (hreach_e0 y (hqv.symm.trans hxa))
      . have hxc:M.src x.1≠c:=fun h=>hxa (by simp [src1,qV,h])
        have hyc:M.src y.1≠c:=fun h=>hxa (by rw [hqv];simp [src1,qV,h])
        have hsrc_xy:M.src x.1=M.src y.1:=by dsimp only [src1,qV] at hqv;rw [dif_neg hxc,dif_neg hyc] at hqv;exact hqv
        have hx_ne_a:M.src x.1≠a:=by dsimp only [src1,qV] at hxa;rw [dif_neg hxc] at hxa;exact hxa
        by_cases hxb:M.src x.1=b
        . have hx1:=harc e1 r2 d₁ hrot_r2 hrot_d1' (by simp [Del]) (by simp [Del])
            (fun w hs hm=>by
              simp only [FmI,FmS] at hm;rcases hm with rfl|rfl|rfl|rfl
              . exact absurd (hr0_s.symm.trans (hs.trans he1_s)) hbd_ne.symm
              . exact absurd (hr1_s.symm.trans (hs.trans he1_s)) hab_ne
              . rfl
              . exact absurd (hr3_s.symm.trans (hs.trans he1_s)) hbc_ne.symm)
            hre1.1 x (hxb.trans he1_s.symm)
          have hy1:=harc e1 r2 d₁ hrot_r2 hrot_d1' (by simp [Del]) (by simp [Del])
            (fun w hs hm=>by
              simp only [FmI,FmS] at hm;rcases hm with rfl|rfl|rfl|rfl
              . exact absurd (hr0_s.symm.trans (hs.trans he1_s)) hbd_ne.symm
              . exact absurd (hr1_s.symm.trans (hs.trans he1_s)) hab_ne
              . rfl
              . exact absurd (hr3_s.symm.trans (hs.trans he1_s)) hbc_ne.symm)
            hre1.1 y ((hsrc_xy.symm.trans hxb).trans he1_s.symm)
          exact (pS r1P).trans ((pS r1P).symm hx1) hy1
        . by_cases hxd:M.src x.1=d
          . have hx3:=harc e3 r0 d₃ hrot_r0 hrot_d3' (by simp [Del]) (by simp [Del])
              (fun w hs hm=>by
                simp only [FmI,FmS] at hm;rcases hm with rfl|rfl|rfl|rfl
                . rfl
                . exact absurd (hr1_s.symm.trans (hs.trans he3_s)) had_ne
                . exact absurd (hr2_s.symm.trans (hs.trans he3_s)) hbd_ne
                . exact absurd (hr3_s.symm.trans (hs.trans he3_s)) hcd_ne)
              hre3.1 x (hxd.trans he3_s.symm)
            have hy3:=harc e3 r0 d₃ hrot_r0 hrot_d3' (by simp [Del]) (by simp [Del])
              (fun w hs hm=>by
                simp only [FmI,FmS] at hm;rcases hm with rfl|rfl|rfl|rfl
                . rfl
                . exact absurd (hr1_s.symm.trans (hs.trans he3_s)) had_ne
                . exact absurd (hr2_s.symm.trans (hs.trans he3_s)) hbd_ne
                . exact absurd (hr3_s.symm.trans (hs.trans he3_s)) hcd_ne)
              hre3.1 y ((hsrc_xy.symm.trans hxd).trans he3_s.symm)
            exact (pS r1P).trans ((pS r1P).symm hx3) hy3
          ·
            obtain ⟨k,hk⟩:=(pSn M.rot x.1 y.1).mp (M.vC x.1 y.1 hsrc_xy)
            have hpow:∀ m:ℕ,((r1P ^ m) x).1=(M.rot ^ m) x.1∧M.src ((r1P ^ m) x).1=M.src x.1:=by
              intro m;induction m with
              | zero=>exact ⟨rfl,rfl⟩
              | succ m ih =>
                rw [pow_succ',Pma,pow_succ',Pma]
                have hnr:∀ r_i,M.src r_i∈({a,b,c,d} : Finset M.V)→ ((r1P ^ m) x).1≠r_i:=by
                  intro r_i hr hEq;rw [hEq] at ih;simp only [FmI,FmS] at hr;rcases hr with h|h|h|h
                  . exact hx_ne_a (ih.2.symm.trans h)
                  . exact hxb (ih.2.symm.trans h)
                  . exact hxc (ih.2.symm.trans h)
                  . exact hxd (ih.2.symm.trans h)
                have h1:(r1P ((r1P ^ m) x)).1=M.rot ((r1P ^ m) x).1:=by
                  change (r1F ((r1P ^ m) x)).1=M.rot ((r1P ^ m) x).1;dsimp only [r1F]
                  rw [dif_neg (hnr r1 (by simp [hr1_s])),dif_neg (hnr r2 (by simp [hr2_s])),dif_neg (hnr r3 (by simp [hr3_s])),dif_neg (hnr r0 (by simp [hr0_s]))]
                exact ⟨h1.trans (congrArg M.rot ih.1),by rw [h1,M.sR,ih.2]⟩
            exact (pSn r1P x y).mpr ⟨k,Subtype.ext ((hpow k).1.trans hk)⟩
  let M1:CM:={
    V:=V1
    D:=D1
    fintypeV:=inferInstance
    decEqV:=inferInstance
    fintypeD:=inferInstance
    decEqD:=inferInstance
    src:=src1
    rev:=rev1Perm
    rot:=r1P
    rI:=hrev1_invol
    rev_ne:=hM1_rev_ne
    sR:=hM1_src_rot
    no_loop:=hM1_no_loop
    vC:=hM1_vcyc }
  have hfn_eq:∀ x:M1.D,(M1.fN x).1=M.fN x.1:=by
    intro xd;rcases xd with ⟨x,hx⟩
    show (r1F (v1F ⟨x,hx⟩)).1=M.rot (M.rev x)
    dsimp only [v1F,r1F]
    by_cases h1:x=r1
    . subst h1;simp only [hr_ne,hr_ne_s,↓reduceDIte,eq_self_iff_true,r1,M.rI]
    by_cases h2:x=r2
    . subst h2;simp only [hr_ne,hr_ne_s,↓reduceDIte,eq_self_iff_true,r2,M.rI]
    by_cases h3:x=r3
    . subst h3;simp only [hr_ne,hr_ne_s,↓reduceDIte,eq_self_iff_true,r3,M.rI]
    by_cases h0:x=r0
    . subst h0;simp only [hr_ne,hr_ne_s,↓reduceDIte,eq_self_iff_true,r0,M.rI]
    have hnr1:M.rev x≠r1:=fun h=>hx (by rw [← M.rI x,h];simp [r1,M.rI,Del])
    have hnr2:M.rev x≠r2:=fun h=>hx (by rw [← M.rI x,h];simp [r2,M.rI,Del])
    have hnr3:M.rev x≠r3:=fun h=>hx (by rw [← M.rI x,h];simp [r3,M.rI,Del])
    have hnr0:M.rev x≠r0:=fun h=>hx (by rw [← M.rI x,h];simp [r0,M.rI,Del])
    simp [h1,h2,h3,h0,hnr1,hnr2,hnr3,hnr0]
  have hcube1:∀ x:M1.D,M1.fN (M1.fN (M1.fN x))=x:=fun x =>
    Subtype.ext (by rw [hfn_eq,hfn_eq,hfn_eq,htri.2.2 x.1])
  have hconn1:M1.tG.Preconnected:=by
    let a1:M1.V:=⟨a,hva.symm,hac_ne⟩;let b1:M1.V:=⟨b,hvb.symm,hbc_ne⟩;let d1:M1.V:=⟨d,hvd.symm,hcd_ne.symm⟩
    have hab1:M1.tG.Adj a1 b1 :=
      ⟨⟨r1,hr_not_Del.2.1⟩,Subtype.ext (by simp [M1,src1,qV,hr1_s,hac_ne,a1]),Subtype.ext (by simp [CM.dst,M1,rev1Perm,v1F,src1,qV,hr2_s,hbc_ne,b1])⟩
    have had1:M1.tG.Adj a1 d1 :=
      ⟨⟨r3,hr_not_Del.2.2.2⟩,Subtype.ext (by simp [M1,src1,qV,hr3_s,a1]),Subtype.ext (by simp [CM.dst,M1,rev1Perm,v1F,src1,qV,hr0_s,hr_ne,hr_ne_s,hcd_ne.symm,d1])⟩
    have hproj_edge:∀ (x y:M.V) (hx:x≠v) (hy:y≠v),M.tG.Adj x y →
        M1.tG.Reachable (qV x hx) (qV y hy):=by
      intro x y hx hy hadj;rcases hadj with ⟨e,he_s,he_d⟩
      by_cases heD:e∈Del
      . rw [hDs] at heD
        rcases heD with h1|h1|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
        . exact absurd (he_s.symm.trans h1) hx
        . exact absurd (he_d.symm.trans h1) hy
        . have hx':qV x hx=a1:=Subtype.ext (by simp [qV,he_s.symm.trans h1,hac_ne,a1])
          have hy':qV y hy=d1:=Subtype.ext (by simp [qV,he_d.symm.trans h2,hcd_ne.symm,d1]);rw [hx',hy'];exact had1.reachable
        . have hx':qV x hx=b1:=Subtype.ext (by simp [qV,he_s.symm.trans h1,hbc_ne,b1])
          have hy':qV y hy=a1:=Subtype.ext (by simp [qV,he_d.symm.trans h2,hac_ne,a1]);rw [hx',hy'];exact hab1.symm.reachable
        . have hx':qV x hx=a1:=Subtype.ext (by simp [qV,he_s.symm.trans h1,a1])
          have hy':qV y hy=b1:=Subtype.ext (by simp [qV,he_d.symm.trans h2,hbc_ne,b1]);rw [hx',hy'];exact hab1.reachable
        . have hx':qV x hx=d1:=Subtype.ext (by simp [qV,he_s.symm.trans h1,hcd_ne.symm,d1])
          have hy':qV y hy=a1:=Subtype.ext (by simp [qV,he_d.symm.trans h2,a1]);rw [hx',hy'];exact had1.symm.reachable
      ·
        have hedj:M1.tG.Adj (qV x hx) (qV y hy):=by
          refine ⟨⟨e,heD⟩,Subtype.ext (by simp [M1,src1,he_s]),?_⟩
          apply Subtype.ext;change (src1 (v1F ⟨e,heD⟩)).1=(qV y hy).1;dsimp only [v1F]
          by_cases h1:e=r1
          . rw [dif_pos h1];subst h1;have hyb:y=b:=he_d.symm.trans hr1_d
            simp [src1,qV,hr2_s,hyb,hbc_ne]
          by_cases h2:e=r2
          . rw [dif_neg h1,dif_pos h2];subst h2;have hyc:y=c:=he_d.symm.trans hr2_d
            simp [src1,qV,hr1_s,hyc,hac_ne]
          by_cases h3:e=r3
          . rw [dif_neg h1,dif_neg h2,dif_pos h3];subst h3;have hyd:y=d:=he_d.symm.trans hr3_d
            simp [src1,qV,hr0_s,hyd,hcd_ne.symm]
          by_cases h0:e=r0
          . rw [dif_neg h1,dif_neg h2,dif_neg h3,dif_pos h0];subst h0;have hya:y=a:=he_d.symm.trans hr0_d
            simp [src1,qV,hr3_s,hya,hac_ne]
          rw [dif_neg h1,dif_neg h2,dif_neg h3,dif_neg h0];simp [src1,show M.src (M.rev e)=y from he_d]
        exact hedj.reachable
    have hnbr_v:∀ (x:M.V) (hx:x≠v),M.tG.Adj v x→ M1.tG.Reachable (qV x hx) a1:=by
      intro x hx hadj;rcases hadj with ⟨e,he_s,he_d⟩;obtain ⟨i,rfl⟩:=hds_surj e he_s;dsimp only at he_d;have hilt:=i.2
      interval_cases i.1
      . simp only [pow_zero,Equiv.Perm.one_apply] at he_d
        have:x=a:=he_d.symm;subst this;simp [qV,hac_ne,a1]
      . simp only [pow_one] at he_d
        have:x=b:=he_d.symm;subst this;simp [qV,hbc_ne,b1];exact hab1.symm.reachable
      . simp only [pow_succ',pow_zero,Pma,Equiv.Perm.one_apply] at he_d
        have:x=c:=he_d.symm;subst this;simp [qV,a1]
      . simp only [pow_succ',pow_zero,Pma,Equiv.Perm.one_apply] at he_d
        have:x=d:=he_d.symm;subst this;simp [qV,hcd_ne.symm,d1];exact had1.symm.reachable
    intro x y;obtain ⟨p⟩:=hconn x.1 y.1
    have hwalk:∀ (k:ℕ) {u w:M.V} (q:M.tG.Walk u w),q.length=k→ ∀ (hu:u≠v) (hw:w≠v),M1.tG.Reachable (qV u hu) (qV w hw):=by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro u w q hlen hu hw
        cases q with
        | nil=>exact SimpleGraph.Reachable.refl _
        | @cons _ z _ huz q' =>
          by_cases hzv:z=v
          . subst z
            cases q' with
            | nil=>exact absurd rfl hw
            | @cons _ z2 _ hvz2 q'' =>
              have hlt2:q''.length < k:=by rw [SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_cons] at hlen;omega
              have hz2v:z2≠v:=(M.tG.ne_of_adj hvz2).symm
              exact ((hnbr_v u hu huz.symm).trans (hnbr_v z2 hz2v hvz2).symm).trans
                (ih q''.length hlt2 q'' rfl hz2v hw)
          . have hlt1:q'.length < k:=by rw [SimpleGraph.Walk.length_cons] at hlen;omega
            exact (hproj_edge u z hu hzv huz).trans (ih q'.length hlt1 q' rfl hzv hw)
    have h1:=hwalk p.length p rfl x.2.1 y.2.1;have hqx:qV x.1 x.2.1=x:=Subtype.ext (by simp [qV,x.2.2]);have hqy:qV y.1 y.2.1=y:=Subtype.ext (by simp [qV,y.2.2]);rwa [hqx,hqy] at h1
  have hV1_card:Fintype.card M1.V=Fintype.card M.V - 2:=by
    change Fintype.card {x:M.V // x≠v∧x≠c}=Fintype.card M.V - 2;rw [Fintype.card_subtype]
    have heq:Finset.univ.filter (fun x:M.V=>x≠v∧x≠c)=(Finset.univ.erase v).erase c:=by ext x;simp [and_comm]
    rw [heq,FcE (FmE.mpr ⟨hvc.symm,FmU c⟩),FcE (FmU v),FcU];omega
  have hD1_card:Fintype.card M1.D=Fintype.card M.D - 12:=by change Fintype.card {x:M.D // x∉Del}=Fintype.card M.D - 12;rw [Fintype.card_subtype_compl,Fintype.card_coe,hDel_card]
  have hD_ge12:12≤ Fintype.card M.D:=by
    have:=Finset.card_le_univ Del;rwa [hDel_card] at this
  have hE1:M1.nE=M.nE - 6:=by have h1:=M1.e2;have h2:=M.e2;omega
  have hiso1:M1.nI=0:=nI0_pc M1 hconn1 (by omega);have htri1:M1.aFT:=aFT_c M1 hiso1 hcube1
  have hF1:M1.nF=M.nF - 4:=by have h1:=nF3_D M1 htri1 hiso1;have h2:=nF3_D M htri hiso;omega
  have hC1:M1.nC=1:=nC1_pc M1 hconn1 (by omega)
  have hsph1:M1.iSph:=by unfold CM.iSph at hsph ⊢;have hM_E:=nE_isT M ⟨hsimp,hsph,hconn,htri,hV4⟩;have hM_3F:=nF3_D M htri hiso;have hM_2E:=M.e2;omega
  have hD1_ne:Nonempty M1.D:=neD_pc M1 hconn1 (by omega)
  have hadj_lift:∀ x y:M1.V,M1.tG.Adj x y →
      M.tG.Adj x.1 y.1∨(x.1=a∧M.tG.Adj c y.1)∨(y.1=a∧M.tG.Adj x.1 c):=by
    intro x y hadj;rcases hadj with ⟨ed,hs,hd⟩;rcases ed with ⟨e,he⟩;have hs':(qV (M.src e) (hsrc_nev ⟨e,he⟩)).1=x.1:=congrArg Subtype.val hs;have hd':(src1 (v1F ⟨e,he⟩)).1=y.1:=congrArg Subtype.val hd;dsimp only [v1F] at hd'
    split_ifs at hd' with h1 h2 h3 h0
    . subst h1
      left;simp [qV,hr1_s,hac_ne] at hs';simp [src1,qV,hr2_s,hbc_ne] at hd';rw [← hs',← hd'];exact hr1_s▸hr1_d▸M.aOD r1
    . subst h2
      left;simp [qV,hr2_s,hbc_ne] at hs';simp [src1,qV,hr1_s,hac_ne] at hd';rw [← hs',← hd'];exact (hr1_s▸hr1_d▸M.aOD r1).symm
    . subst h3
      left;simp [qV,hr3_s] at hs';simp [src1,qV,hr0_s,hcd_ne.symm] at hd';rw [← hs',← hd'];exact (hr0_s▸hr0_d▸M.aOD r0).symm
    . subst h0
      left;simp [qV,hr0_s,hcd_ne.symm] at hs';simp [src1,qV,hr3_s] at hd';rw [← hs',← hd'];exact hr0_s▸hr0_d▸M.aOD r0
    . dsimp only [src1,qV] at hs' hd'
      split_ifs at hs' with hsc<;>split_ifs at hd' with hdc
      . exfalso;exact M.no_loop e (hdc.trans hsc.symm)
      . dsimp only at hs' hd';right;left;refine ⟨hs'.symm,?_⟩
        have h':M.tG.Adj (M.src e) (M.src (M.rev e)):=M.aOD e;rw [hsc,hd'] at h';exact h'
      . dsimp only at hs' hd';right;right;refine ⟨hd'.symm,?_⟩
        have h':M.tG.Adj (M.src e) (M.src (M.rev e)):=M.aOD e;rw [hs',hdc] at h';exact h'
      . left;rw [← hs',← hd'];exact M.aOD e
  have hnsimp:¬ M1.iSim→ ∃ w:M.V,w≠v∧w≠a∧w≠b∧w≠c∧w≠d ∧M.tG.Adj a w∧M.tG.Adj c w:=by
    intro hns;unfold CM.iSim at hns;push Not at hns;obtain ⟨x,y,hs_eq,hd_eq,hne⟩:=hns
    have hq_dst:∀ z:M1.D,(M1.dst z).1=(qV (M.dst z.1) (fun h=>z.2 ((hDs z.1).mpr (Or.inr (Or.inl h))))).1:=by
      intro zd;rcases zd with ⟨z,hz⟩;change (src1 (v1F ⟨z,hz⟩)).1=_;dsimp only [v1F]
      by_cases h1:z=r1
      . rw [dif_pos h1];subst h1;simp [src1,qV,hr2_s,hr1_d,hbc_ne]
      by_cases h2:z=r2
      . rw [dif_neg h1,dif_pos h2];subst h2;simp [src1,qV,hr1_s,hr2_d,hac_ne]
      by_cases h3:z=r3
      . rw [dif_neg h1,dif_neg h2,dif_pos h3];subst h3;simp [src1,qV,hr0_s,hr3_d,hcd_ne.symm]
      by_cases h0:z=r0
      . rw [dif_neg h1,dif_neg h2,dif_neg h3,dif_pos h0];subst h0;simp [src1,qV,hr3_s,hr0_d,hac_ne]
      rw [dif_neg h1,dif_neg h2,dif_neg h3,dif_neg h0];rfl
    have hxs_eq:(qV (M.src x.1) (hsrc_nev x)).1=(qV (M.src y.1) (hsrc_nev y)).1:=congrArg Subtype.val hs_eq
    have hxd_eq:(qV (M.dst x.1) (fun h=>x.2 ((hDs x.1).mpr (Or.inr (Or.inl h))))).1 =
        (qV (M.dst y.1) (fun h=>y.2 ((hDs y.1).mpr (Or.inr (Or.inl h))))).1 :=
      (hq_dst x).symm.trans ((congrArg Subtype.val hd_eq).trans (hq_dst y))
    have hpair_ac:∀ (p q:M.V) (hp:p≠v) (hq:q≠v),(qV p hp).1=(qV q hq).1→ p=q∨(p=a∧q=c)∨(p=c∧q=a):=by
      intro p q hp hq h;dsimp only [qV] at h
      split_ifs at h with h1 h2 h3
      . left;exact h1.trans h2.symm
      . right;right;exact ⟨h1,h.symm⟩
      . right;left;exact ⟨h,h3⟩
      . left;exact h
    have hnot_eq:¬ (M.src x.1=M.src y.1∧M.dst x.1=M.dst y.1):=fun h =>
      hne (Subtype.ext (hsimp x.1 y.1 h.1 h.2))
    have hex_w:∃ w:M.V,w≠v∧w≠a∧w≠c ∧((M.src x.1=a∧M.dst x.1=w∧M.src y.1=c∧M.dst y.1=w) ∨(M.src x.1=c∧M.dst x.1=w∧M.src y.1=a∧M.dst y.1=w) ∨(M.src x.1=w∧M.dst x.1=a∧M.src y.1=w∧M.dst y.1=c) ∨(M.src x.1=w∧M.dst x.1=c∧M.src y.1=w∧M.dst y.1=a)):=by
      have hxd_nev:M.dst x.1≠v:=fun h=>x.2 ((hDs x.1).mpr (Or.inr (Or.inl h)))
      have hyd_nev:M.dst y.1≠v:=fun h=>y.2 ((hDs y.1).mpr (Or.inr (Or.inl h)))
      rcases hpair_ac _ _ (hsrc_nev x) (hsrc_nev y) hxs_eq with hs|⟨h1,h2⟩|⟨h1,h2⟩
      . rcases hpair_ac _ _ hxd_nev hyd_nev hxd_eq with hd|⟨h1,h2⟩|⟨h1,h2⟩
        . exact absurd ⟨hs,hd⟩ hnot_eq
        . refine ⟨M.src x.1,hsrc_nev x,fun h=>M.no_loop x.1 (h1.trans h.symm),fun h=>M.no_loop y.1 (h2.trans (hs.symm.trans h).symm),Or.inr (Or.inr (Or.inl ⟨rfl,h1,hs.symm,h2⟩))⟩
        . refine ⟨M.src x.1,hsrc_nev x,fun h=>M.no_loop y.1 (h2.trans (hs.symm.trans h).symm),fun h=>M.no_loop x.1 (h1.trans h.symm),Or.inr (Or.inr (Or.inr ⟨rfl,h1,hs.symm,h2⟩))⟩
      . rcases hpair_ac _ _ hxd_nev hyd_nev hxd_eq with hd|⟨hd1,hd2⟩|⟨hd1,hd2⟩
        . refine ⟨M.dst x.1,hxd_nev,fun h=>M.no_loop x.1 (h.trans h1.symm),fun h=>M.no_loop y.1 ((hd.symm.trans h).trans h2.symm),Or.inl ⟨h1,rfl,h2,hd.symm⟩⟩
        . exact (M.no_loop x.1 (hd1.trans h1.symm)).elim
        . exact absurd (h1▸hd1▸M.aOD x.1) hno_ac
      . rcases hpair_ac _ _ hxd_nev hyd_nev hxd_eq with hd|⟨hd1,hd2⟩|⟨hd1,hd2⟩
        . refine ⟨M.dst x.1,hxd_nev,fun h=>M.no_loop y.1 ((hd.symm.trans h).trans h2.symm),fun h=>M.no_loop x.1 (h.trans h1.symm),Or.inr (Or.inl ⟨h1,rfl,h2,hd.symm⟩)⟩
        . exact absurd (h1▸hd1▸M.aOD x.1).symm hno_ac
        . exact (M.no_loop x.1 (hd1.trans h1.symm)).elim
    obtain ⟨w,hwv,hwa,hwc,hcases⟩:=hex_w
    have hwb:w≠b:=by
      intro hEq;subst hEq;rcases hcases with ⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩
      . exact y.2 ((hDs y.1).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3,h4⟩))))))
      . exact x.2 ((hDs x.1).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,h2⟩))))))
      . exact x.2 ((hDs x.1).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,h2⟩)))))
      . exact y.2 ((hDs y.1).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3,h4⟩)))))
    have hwd:w≠d:=by
      intro hEq;subst hEq;rcases hcases with ⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩
      . exact x.2 ((hDs x.1).mpr (Or.inr (Or.inr (Or.inl ⟨h1,h2⟩))))
      . exact y.2 ((hDs y.1).mpr (Or.inr (Or.inr (Or.inl ⟨h3,h4⟩))))
      . exact y.2 ((hDs y.1).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h3,h4⟩))))))
      . exact x.2 ((hDs x.1).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1,h2⟩))))))
    refine ⟨w,hwv,hwa,hwb,hwc,hwd,?_,?_⟩
    . rcases hcases with ⟨h1,h2,_,_⟩|⟨_,_,h3,h4⟩|⟨h1,h2,_,_⟩|⟨_,_,h3,h4⟩
      . exact h1▸h2▸M.aOD x.1
      . exact h3▸h4▸M.aOD y.1
      . exact (h1▸h2▸M.aOD x.1).symm
      . exact (h3▸h4▸M.aOD y.1).symm
    . rcases hcases with ⟨_,_,h3,h4⟩|⟨h1,h2,_,_⟩|⟨_,_,h3,h4⟩|⟨h1,h2,_,_⟩
      . exact h3▸h4▸M.aOD y.1
      . exact h1▸h2▸M.aOD x.1
      . exact (h3▸h4▸M.aOD y.1).symm
      . exact (h1▸h2▸M.aOD x.1).symm
  exact ⟨M1,Equiv.refl _,hsph1,hconn1,htri1,hD1_ne,hV1_card,hadj_lift,hnsimp⟩
set_option maxHeartbeats 800000 in
theorem d4cb (M:CM) (hT:isT M) (hV7:7≤ Fintype.card M.V)
    (hno:¬ hST M) {v:M.V} (hdeg4:M.tG.degree v=4) :
    ∃ M1 M2:CM,M1.iSph∧M1.tG.Preconnected∧M1.aFT∧Nonempty M1.D ∧Fintype.card M1.V=Fintype.card M.V - 2 ∧M2.iSph∧M2.tG.Preconnected∧M2.aFT∧Nonempty M2.D ∧Fintype.card M2.V=Fintype.card M.V - 2 ∧(M1.iSim∨M2.iSim) ∧Nat.card (Pr4 M.tG)≤ Nat.card (Pr4 M1.tG)+Nat.card (Pr4 M2.tG):=by
  obtain ⟨hsimp,hsph,hconn,htri,hV4⟩:=hT;have hiso:=nI0_pc M hconn (by omega);have hD:=neD_pc M hconn (by omega);have hnb:=M.aFT_nsfr htri
  have hv_ex:∃ d₀:M.D,M.src d₀=v:=by
    by_contra hnone;push Not at hnone
    have:0 < M.nI:=Fintype.card_pos_iff.mpr ⟨⟨v,hnone⟩⟩
    omega
  obtain ⟨d₀,hd₀⟩:=hv_ex;let d₁:=M.rot d₀;let d₂:=M.rot d₁;let d₃:=M.rot d₂;let a:=M.dst d₀;let b:=M.dst d₁;let c:=M.dst d₂;let d:=M.dst d₃
  have hd₁:M.src d₁=v:=by rw [M.sR,hd₀]
  obtain ⟨M1,eV1,hsph1,hconn1,htri1,hD1,hV1,hadj1,hns1⟩ :=
    d4c1 M ⟨hsimp,hsph,hconn,htri,hV4⟩ hV7 hno hdeg4 d₀ hd₀
  obtain ⟨M2,eV2,hsph2,hconn2,htri2,hD2,hV2,hadj2,hns2⟩ :=
    d4c1 M ⟨hsimp,hsph,hconn,htri,hV4⟩ hV7 hno hdeg4 d₁ hd₁
  obtain ⟨hds_inj,hds_src,hds_rot,hdst_inj,hds_spoke,hds_rim,hds_surj⟩ :=
    lc_deg M hsimp htri (by omega:3≤ 4) hdeg4 d₀ hd₀
  have hrot3:M.rot d₃=d₀:=by have h3:=hds_rot 3;change M.rot ((M.rot ^ 3) d₀)=(M.rot ^ 0) d₀ at h3;simpa only [d₁,d₂,d₃,pow_succ',pow_zero,Pma,Equiv.Perm.one_apply] using h3
  have hd₂_s:M.src d₂=v:=by rw [M.sR,hd₁]
  have hd₃_s:M.src d₃=v:=by rw [M.sR,hd₂_s]
  have hdst_rev:∀ x:M.D,M.dst (M.rev x)=M.src x:=fun x=>by simp [CM.dst,M.rI]
  have hva:v≠a:=M.tG.ne_of_adj (hds_spoke 0);have hvb:v≠b:=M.tG.ne_of_adj (hds_spoke 1);have hvc:v≠c:=M.tG.ne_of_adj (hds_spoke 2);have hvd:v≠d:=M.tG.ne_of_adj (hds_spoke 3);have hab_ne:a≠b:=hdst_inj.ne (by decide:(0:Fin 4)≠1);have hac_ne:a≠c:=hdst_inj.ne (by decide:(0:Fin 4)≠2);have had_ne:a≠d:=hdst_inj.ne (by decide:(0:Fin 4)≠3);have hbc_ne:b≠c:=hdst_inj.ne (by decide:(1:Fin 4)≠2)
  have hbd_ne:b≠d:=hdst_inj.ne (by decide:(1:Fin 4)≠3);have hcd_ne:c≠d:=hdst_inj.ne (by decide:(2:Fin 4)≠3)
  have hor_simp:M1.iSim∨M2.iSim:=by
    by_contra hboth
    push Not at hboth;obtain ⟨w1,hw1v,hw1a,hw1b,hw1c,hw1d,haw1,hcw1⟩:=hns1 hboth.1
    have hns2':∃ w2:M.V,w2≠v∧w2≠b∧w2≠c∧w2≠d∧w2≠a ∧M.tG.Adj b w2∧M.tG.Adj d w2:=by have h:=hns2 hboth.2;simpa only [d₁,d₂,d₃,hrot3,a,b,c,d] using h
    obtain ⟨w2,hw2v,hw2b,hw2c,hw2d,hw2a,hbw2,hdw2⟩:=hns2'
    by_cases hw12:w1=w2
    ·
      subst hw12;let w:=w1
      have hri0:M.rot⁻¹ d₀=d₃:=by
        apply M.rot.injective;rw [show M.rot (M.rot⁻¹ d₀)=d₀ by rw [← Pma,mul_inv_cancel];rfl];exact hrot3.symm
      have hri1:M.rot⁻¹ d₁=d₀:=by
        apply M.rot.injective;rw [show M.rot (M.rot⁻¹ d₁)=d₁ by rw [← Pma,mul_inv_cancel];rfl]
      have hri2:M.rot⁻¹ d₂=d₁:=by
        apply M.rot.injective;rw [show M.rot (M.rot⁻¹ d₂)=d₂ by rw [← Pma,mul_inv_cancel];rfl]
      have hri3:M.rot⁻¹ d₃=d₂:=by
        apply M.rot.injective;rw [show M.rot (M.rot⁻¹ d₃)=d₃ by rw [← Pma,mul_inv_cancel];rfl]
      let e0:=M.fN d₀;let e1:=M.fN d₁;let e2:=M.fN d₂;let e3:=M.fN d₃;let r0:=M.rev e0;let r1:=M.rev e1;let r2:=M.rev e2;let r3:=M.rev e3;have he0_s:M.src e0=a:=M.sFN d₀
      have he0_d:M.dst e0=d:=by rw [dFN_ri M htri d₀,hri0]
      have he1_s:M.src e1=b:=M.sFN d₁
      have he1_d:M.dst e1=a:=by rw [dFN_ri M htri d₁,hri1]
      have he2_s:M.src e2=c:=M.sFN d₂
      have he2_d:M.dst e2=b:=by rw [dFN_ri M htri d₂,hri2]
      have he3_s:M.src e3=d:=M.sFN d₃
      have he3_d:M.dst e3=c:=by rw [dFN_ri M htri d₃,hri3]
      have houter:∀ (p q:M.V) (ei:M.D),M.src ei=q→ M.dst ei=p→ M.dst (M.fN ei)=v →
          M.tG.Adj p w→ M.tG.Adj q w→ M.dst (M.fN (M.rev ei))=w:=by
        intro p q ei hs hd h3v hpw hqw;have hpq:M.tG.Adj p q:=(hs▸hd▸M.aOD ei).symm
        have hfac:iFT M p q w:=by
          by_contra hnf;exact hno ⟨p,q,w,hpq,hqw,hpw.symm,hnf⟩
        rcases hfac with ⟨df,⟨h1,h2,h3⟩|⟨h1,h2,h3⟩⟩
        . have hdf:df=M.rev ei:=hsimp _ _ (h1.trans hd.symm)
            (by change M.dst df=M.src (M.rev (M.rev ei));rw [M.rI,h2,hs])
          rwa [← hdf]
        . have hdf:df=ei:=hsimp _ _ (h1.trans hs.symm) (h2.trans hd.symm)
          rw [hdf,h3v] at h3;exact absurd h3.symm hw1v
      have hr0_w:M.dst (M.fN r0)=w:=houter d a e0 he0_s he0_d
        (by rw [show M.fN e0=M.fN (M.fN d₀) from rfl,fN2_rri M htri d₀,hri0,hdst_rev,hd₃_s]) hdw2 haw1
      have hr1_w:M.dst (M.fN r1)=w:=houter a b e1 he1_s he1_d
        (by rw [show M.fN e1=M.fN (M.fN d₁) from rfl,fN2_rri M htri d₁,hri1,hdst_rev,hd₀]) haw1 hbw2
      have hr2_w:M.dst (M.fN r2)=w:=houter b c e2 he2_s he2_d
        (by rw [show M.fN e2=M.fN (M.fN d₂) from rfl,fN2_rri M htri d₂,hri2,hdst_rev,hd₁]) hbw2 hcw1
      have hr3_w:M.dst (M.fN r3)=w:=houter c d e3 he3_s he3_d
        (by rw [show M.fN e3=M.fN (M.fN d₃) from rfl,fN2_rri M htri d₃,hri3,hdst_rev,hd₂_s]) hcw1 hdw2
      let S6:Finset M.V:={v,a,b,c,d,w}
      let A:Finset M.D:=(Finset.univ.filter (fun x:M.D =>
        x∈M.fO d₀∨x∈M.fO d₁∨x∈M.fO d₂∨x∈M.fO d₃ ∨x∈M.fO r0∨x∈M.fO r1∨x∈M.fO r2∨x∈M.fO r3))
      have hsrc_in_face:∀ z x:M.D,x∈M.fO z →
          M.src x=M.src z∨M.src x=M.dst z∨M.src x=M.dst (M.fN z):=by
        intro z x hx;obtain ⟨k,rfl⟩:=(pSn M.fN z x).mp ((M.mfO z x).mp hx)
        have h3:M.fN ^ 3=1:=by ext y;show M.fN (M.fN (M.fN y))=y;exact htri.2.2 y
        have hmod:(M.fN ^ k) z=(M.fN ^ (k % 3)) z:=by
          conv_lhs=>rw [← Nat.div_add_mod k 3,pow_add,pow_mul,h3,one_pow,one_mul]
        rw [hmod];have hlt:=Nat.mod_lt k (by omega:0 < 3)
        interval_cases (k % 3)
        . left;rfl
        . right;left;exact M.sFN z
        . right;right;exact M.sFN (M.fN z)
      have hface_mem:∀ z x:M.D,x∈M.fO z→ M.fN x∈M.fO z:=by intro z x hx;rw [M.mfO] at hx ⊢;exact (pS M.fN).trans hx ⟨1,rfl⟩
      have hrev_in_A:∀ x∈A,M.rev x∈A:=by
        have horb3:∀ z x:M.D,x∈M.fO z →
            x=z∨x=M.fN z∨x=M.fN (M.fN z):=by
          intro z x hx;obtain ⟨k,rfl⟩:=(pSn M.fN z x).mp ((M.mfO z x).mp hx)
          have h3:M.fN ^ 3=1:=by ext y;show M.fN (M.fN (M.fN y))=y;exact htri.2.2 y
          have hmod:(M.fN ^ k) z=(M.fN ^ (k % 3)) z:=by
            conv_lhs=>rw [← Nat.div_add_mod k 3,pow_add,pow_mul,h3,one_pow,one_mul]
          rw [hmod];have:=Nat.mod_lt k (by omega:0 < 3);interval_cases (k % 3)<;>tauto
        have hmem_z:∀ z,z∈M.fO z:=fun z=>(M.mfO z z).mpr ((pS _).refl z)
        have hmem1:∀ z,M.fN z∈M.fO z:=fun z=>hface_mem z z (hmem_z z)
        have hmem2:∀ z,M.fN (M.fN z)∈M.fO z:=fun z=>hface_mem z _ (hmem1 z)
        have hw_pair:∀ (p q s:M.V) (ra rb:M.D),M.dst ra=q→ M.dst (M.fN ra)=w →
            M.src rb=q→ M.dst (M.fN rb)=w →
            M.rev (M.fN ra)=M.fN (M.fN rb):=by
          intro p q s ra rb h1 h2 h3 h4;have hsrc_l:M.src (M.rev (M.fN ra))=w:=h2
          have hdst_l:M.dst (M.rev (M.fN ra))=q:=by change M.src (M.rev (M.rev (M.fN ra)))=q;rw [M.rI,M.sFN,h1]
          have hsrc_r:M.src (M.fN (M.fN rb))=w:=by rw [M.sFN,h4]
          have hdst_r:M.dst (M.fN (M.fN rb))=q:=by
            have:=M.sFN (M.fN (M.fN rb));rw [htri.2.2 rb] at this;exact this.symm.trans h3
          exact hsimp _ _ (hsrc_l.trans hsrc_r.symm) (hdst_l.trans hdst_r.symm)
        have hrev_r0_1:M.rev (M.fN r0)=M.fN (M.fN r1) :=
          hw_pair d a b r0 r1 (by simp [r0,CM.dst,M.rI,he0_s]) hr0_w he1_d hr1_w
        have hrev_r1_1:M.rev (M.fN r1)=M.fN (M.fN r2) :=
          hw_pair a b c r1 r2 (by simp [r1,CM.dst,M.rI,he1_s]) hr1_w he2_d hr2_w
        have hrev_r2_1:M.rev (M.fN r2)=M.fN (M.fN r3) :=
          hw_pair b c d r2 r3 (by simp [r2,CM.dst,M.rI,he2_s]) hr2_w he3_d hr3_w
        have hrev_r3_1:M.rev (M.fN r3)=M.fN (M.fN r0) :=
          hw_pair c d a r3 r0 (by simp [r3,CM.dst,M.rI,he3_s]) hr3_w he0_d hr0_w
        intro x hx;simp only [A,FmF,FmU,true_and] at hx ⊢;rcases hx with h|h|h|h|h|h|h|h
        . rcases horb3 d₀ x h with rfl|rfl|rfl
          . right;left;rw [← hri1,← fN2_rri M htri d₁];exact hmem2 d₁
          . right;right;right;right;left;exact hmem_z r0
          . rw [fN2_rri M htri d₀,hri0,M.rI];right;right;right;left;exact hmem_z d₃
        . rcases horb3 d₁ x h with rfl|rfl|rfl
          . right;right;left;rw [← hri2,← fN2_rri M htri d₂];exact hmem2 d₂
          . right;right;right;right;right;left;exact hmem_z r1
          . rw [fN2_rri M htri d₁,hri1,M.rI];left;exact hmem_z d₀
        . rcases horb3 d₂ x h with rfl|rfl|rfl
          . right;right;right;left;rw [← hri3,← fN2_rri M htri d₃];exact hmem2 d₃
          . right;right;right;right;right;right;left;exact hmem_z r2
          . rw [fN2_rri M htri d₂,hri2,M.rI];right;left;exact hmem_z d₁
        . rcases horb3 d₃ x h with rfl|rfl|rfl
          . left;rw [← hri0,← fN2_rri M htri d₀];exact hmem2 d₀
          . right;right;right;right;right;right;right;exact hmem_z r3
          . rw [fN2_rri M htri d₃,hri3,M.rI];right;right;left;exact hmem_z d₂
        . rcases horb3 r0 x h with rfl|rfl|rfl
          . left;rw [show M.rev r0=e0 from M.rI e0];exact hmem1 d₀
          . right;right;right;right;right;left;rw [hrev_r0_1];exact hmem2 r1
          . right;right;right;right;right;right;right;rw [← hrev_r3_1,M.rI];exact hmem1 r3
        . rcases horb3 r1 x h with rfl|rfl|rfl
          . right;left;rw [show M.rev r1=e1 from M.rI e1];exact hmem1 d₁
          . right;right;right;right;right;right;left;rw [hrev_r1_1];exact hmem2 r2
          . right;right;right;right;left;rw [← hrev_r0_1,M.rI];exact hmem1 r0
        . rcases horb3 r2 x h with rfl|rfl|rfl
          . right;right;left;rw [show M.rev r2=e2 from M.rI e2];exact hmem1 d₂
          . right;right;right;right;right;right;right;rw [hrev_r2_1];exact hmem2 r3
          . right;right;right;right;right;left;rw [← hrev_r1_1,M.rI];exact hmem1 r1
        . rcases horb3 r3 x h with rfl|rfl|rfl
          . right;right;right;left;rw [show M.rev r3=e3 from M.rI e3];exact hmem1 d₃
          . right;right;right;right;left;rw [hrev_r3_1];exact hmem2 r0
          . right;right;right;right;right;right;left;rw [← hrev_r2_1,M.rI];exact hmem1 r2
      have hfnA:∀ x∈A,M.fN x∈A:=by
        intro x hx;simp only [A,FmF,FmU,true_and] at hx ⊢
        rcases hx with h|h|h|h|h|h|h|h <;>
          first|exact Or.inl (hface_mem _ _ h)|exact Or.inr (Or.inl (hface_mem _ _ h))
                | exact Or.inr (Or.inr (Or.inl (hface_mem _ _ h)))
                | exact Or.inr (Or.inr (Or.inr (Or.inl (hface_mem _ _ h))))
                | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hface_mem _ _ h)))))
                | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hface_mem _ _ h))))))
                | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hface_mem _ _ h)))))))
                | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hface_mem _ _ h)))))))
      have hinvA:∀ x y:M.D,(pS M.fN).r x y→ (x∈A↔ y∈A):=by
        intro x y hr;obtain ⟨k,rfl⟩:=(pSn M.fN x y).mp hr
        have hpow:∀ m:ℕ,∀ z,z∈A→ (M.fN ^ m) z∈A:=by
          intro m;induction m with
          | zero=>intro z hz;exact hz
          | succ m ih=>intro z hz;rw [pow_succ',Pma];exact hfnA _ (ih z hz)
        have hinv:∀ m:ℕ,∀ z,(M.fN ^ m) z∈A→ z∈A:=by
          intro m z hz
          have h3:M.fN ^ 3=1:=by ext u;show M.fN (M.fN (M.fN u))=u;exact htri.2.2 u
          have h2m:=hpow (2*m) ((M.fN ^ m) z) hz
          rw [← Pma,← pow_add,show 2*m+m=3*m by omega,pow_mul,h3,one_pow] at h2m
          exact h2m
        exact ⟨hpow k x,hinv k x⟩
      let qA:Quotient (pS M.fN)→ Prop :=
        Quotient.lift (fun x=>x∈A) (fun x y hr=>propext (hinvA x y hr))
      have hd0A:qA (Quotient.mk (pS M.fN) d₀):=by simp [qA,A,M.mfO,(pS _).refl]
      have hall_A:∀ x:M.D,x∈A:=by
        intro x;have hreach:=M.dConn hconn (Quotient.mk (pS M.fN) d₀) (Quotient.mk (pS M.fN) x)
        have hgen:∀ f1 f2,Relation.ReflTransGen M.dAdj f1 f2→ qA f1→ qA f2:=by
          intro f1 f2 hr;induction hr with
          | refl=>intro h;exact h
          | @tail u z _ huz ih =>
            intro h1;have hu:=ih h1;rcases huz with ⟨e,he1,he2⟩;rw [← he2];rw [← he1] at hu;exact hrev_in_A e hu
        exact hgen _ _ hreach hd0A
      have hsub:(Finset.univ:Finset M.V)⊆S6:=by
        intro x _
        have hx_ex:∃ dx:M.D,M.src dx=x:=by
          by_contra hnone;push Not at hnone
          have:0 < M.nI:=Fintype.card_pos_iff.mpr ⟨⟨x,hnone⟩⟩;omega
        obtain ⟨dx,rfl⟩:=hx_ex;have hdx:=hall_A dx;simp only [A,FmF,FmU,true_and] at hdx;rcases hdx with h|h|h|h|h|h|h|h
        . rcases hsrc_in_face d₀ dx h with h'|h'|h'
          . rw [h',hd₀];simp [S6]
          . rw [h'];simp [S6,a]
          . rw [h',dFN_ri M htri d₀,hri0];simp [S6,d]
        . rcases hsrc_in_face d₁ dx h with h'|h'|h'
          . rw [h',hd₁];simp [S6]
          . rw [h'];simp [S6,b]
          . rw [h',dFN_ri M htri d₁,hri1];simp [S6,a]
        . rcases hsrc_in_face d₂ dx h with h'|h'|h'
          . rw [h',hd₂_s];simp [S6]
          . rw [h'];simp [S6,c]
          . rw [h',dFN_ri M htri d₂,hri2];simp [S6,b]
        . rcases hsrc_in_face d₃ dx h with h'|h'|h'
          . rw [h',hd₃_s];simp [S6]
          . rw [h'];simp [S6,d]
          . rw [h',dFN_ri M htri d₃,hri3];simp [S6,c]
        . rcases hsrc_in_face r0 dx h with h'|h'|h'
          . rw [h'];change M.dst e0∈S6;rw [he0_d];simp [S6]
          . rw [h',hdst_rev,he0_s];simp [S6]
          . rw [h',hr0_w];simp [S6]
        . rcases hsrc_in_face r1 dx h with h'|h'|h'
          . rw [h'];change M.dst e1∈S6;rw [he1_d];simp [S6]
          . rw [h',hdst_rev,he1_s];simp [S6]
          . rw [h',hr1_w];simp [S6]
        . rcases hsrc_in_face r2 dx h with h'|h'|h'
          . rw [h'];change M.dst e2∈S6;rw [he2_d];simp [S6]
          . rw [h',hdst_rev,he2_s];simp [S6]
          . rw [h',hr2_w];simp [S6]
        . rcases hsrc_in_face r3 dx h with h'|h'|h'
          . rw [h'];change M.dst e3∈S6;rw [he3_d];simp [S6]
          . rw [h',hdst_rev,he3_s];simp [S6]
          . rw [h',hr3_w];simp [S6]
      have hcard:=Finset.card_le_card hsub
      have hle6:S6.card≤ 6 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
          (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
            (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
              (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
                (le_trans (Finset.card_insert_le _ _) (by simp)))))))))
      rw [FcU] at hcard;omega
    ·
      rcases haw1 with ⟨daw1,hdaw1_s,hdaw1_d⟩;rcases hcw1 with ⟨dcw1,hdcw1_s,hdcw1_d⟩;let Cset:Finset M.V:={v,a,c,w1};let Cd:Finset M.D:={d₀,M.rev d₀,d₂,M.rev d₂,daw1,M.rev daw1,dcw1,M.rev dcw1}
      let inC:M.D→ ZMod 2:=fun x=>if x∈Cd then 1 else 0
      have hC_rev:∀ x,M.rev x∈Cd↔ x∈Cd:=by
        intro x;simp only [Cd,FmI,FmS];constructor
        . rintro (h|h|h|h|h|h|h|h) <;>
            rw [← M.rI x,h]<;>simp [M.rI]
        . rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)<;>simp [M.rI]
      have hsym:∀ x,inC (M.rev x)=inC x:=fun x=>by simp [inC,hC_rev]
      have hC_at:∀ x:M.V,Finset.univ.filter (fun z:M.D=>M.src z=x∧z∈Cd) =
          if x=v then {d₀,d₂} else if x=a then {M.rev d₀,daw1}
          else if x=c then {M.rev d₂,dcw1} else if x=w1 then {M.rev daw1,M.rev dcw1} else ∅:=by
        intro x;ext z;simp only [FmF,FmU,true_and]
        split_ifs with h1 h2 h3 h4
        . subst h1;simp only [Cd,FmI,FmS]
          constructor
          . rintro ⟨hs,rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl⟩
            . exact Or.inl rfl
            . exact absurd hs.symm hva
            . exact Or.inr rfl
            . exact absurd hs.symm hvc
            . exact absurd (hdaw1_s.symm.trans hs) hva.symm
            . exact absurd (hdaw1_d.symm.trans hs) hw1v
            . exact absurd (hdcw1_s.symm.trans hs) hvc.symm
            . exact absurd (hdcw1_d.symm.trans hs) hw1v
          . rintro (rfl|rfl)<;>simp [hd₀,hd₂_s]
        . subst h2;simp only [Cd,FmI,FmS]
          constructor
          . rintro ⟨hs,rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl⟩
            . exact absurd (hd₀.symm.trans hs) hva
            . exact Or.inl rfl
            . exact absurd (hd₂_s.symm.trans hs) hva
            . exact absurd hs.symm hac_ne
            . exact Or.inr rfl
            . exact absurd (hdaw1_d.symm.trans hs) hw1a
            . exact absurd (hdcw1_s.symm.trans hs) hac_ne.symm
            . exact absurd (hdcw1_d.symm.trans hs) hw1a
          . rintro (rfl|rfl)<;>simp [hdaw1_s,a,CM.dst]
        . subst h3;simp only [Cd,FmI,FmS]
          constructor
          . rintro ⟨hs,rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl⟩
            . exact absurd (hd₀.symm.trans hs) hvc
            . exact absurd hs.symm hac_ne.symm
            . exact absurd (hd₂_s.symm.trans hs) hvc
            . exact Or.inl rfl
            . exact absurd (hdaw1_s.symm.trans hs) hac_ne
            . exact absurd (hdaw1_d.symm.trans hs) hw1c
            . exact Or.inr rfl
            . exact absurd (hdcw1_d.symm.trans hs) hw1c
          . rintro (rfl|rfl)<;>simp [d₁,d₂,hdcw1_s,c,CM.dst]
        . subst h4;simp only [Cd,FmI,FmS]
          constructor
          . rintro ⟨hs,rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl⟩
            . exact absurd (hd₀.symm.trans hs) hw1v.symm
            . exact absurd hs.symm hw1a
            . exact absurd (hd₂_s.symm.trans hs) hw1v.symm
            . exact absurd hs.symm hw1c
            . exact absurd (hdaw1_s.symm.trans hs) hw1a.symm
            . exact Or.inl rfl
            . exact absurd (hdcw1_s.symm.trans hs) hw1c.symm
            . exact Or.inr rfl
          . rintro (rfl|rfl)
            . exact ⟨hdaw1_d,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
            . exact ⟨hdcw1_d,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))⟩
        . simp only [Cd,FmI,FmS,Finset.notMem_empty,iff_false]
          rintro ⟨hs,rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl⟩
          . exact h1 (hs.symm.trans hd₀)
          . exact h2 hs.symm
          . exact h1 (hs.symm.trans hd₂_s)
          . exact h3 hs.symm
          . exact h2 (hs.symm.trans hdaw1_s)
          . exact h4 (hs.symm.trans hdaw1_d)
          . exact h3 (hs.symm.trans hdcw1_s)
          . exact h4 (hs.symm.trans hdcw1_d)
      have heven:∀ x:M.V,∑ z∈Finset.univ.filter (fun z:M.D=>M.src z=x),inC z=0:=by
        intro x
        have hsum : ∑ z∈Finset.univ.filter (fun z:M.D=>M.src z=x),inC z =
            ∑ _z∈Finset.univ.filter (fun z:M.D=>M.src z=x∧z∈Cd),(1:ZMod 2):=by
          simp only [inC,Finset.sum_ite,Finset.sum_const_zero,add_zero];congr 1;ext z;simp [and_assoc]
        rw [hsum,hC_at x];have hds_eq0:(M.rot ^ (0:Fin 4).val) d₀=d₀:=rfl
        have hds_eq2:(M.rot ^ (2:Fin 4).val) d₀=d₂:=by change (M.rot ^ 2) d₀=M.rot (M.rot d₀);simp [pow_succ',pow_zero,Pma]
        have hd02:d₀≠d₂:=fun h=>hds_inj.ne (by decide:(0:Fin 4)≠2) (hds_eq0.trans (h.trans hds_eq2.symm))
        split_ifs
        . rw [Finset.sum_pair hd02];exact z2as 1
        . rw [Finset.sum_pair (fun h=>hw1v (hdaw1_d.symm.trans ((congrArg M.dst h.symm).trans (by rw [hdst_rev,hd₀]))))]
          exact z2as 1
        . rw [Finset.sum_pair (fun h=>hw1v (hdcw1_d.symm.trans ((congrArg M.dst h.symm).trans (by rw [hdst_rev,hd₂_s]))))]
          exact z2as 1
        . rw [Finset.sum_pair (fun h=>hac_ne ((by rw [hdst_rev,hdaw1_s]:M.dst (M.rev daw1)=a).symm.trans
            ((congrArg M.dst h).trans (by rw [hdst_rev,hdcw1_s]))))]
          exact z2as 1
        . simp
      obtain ⟨side,hside⟩:=M.csc hsph hiso hconn hD hnb inC hsym heven
      let sideD:M.D→ ZMod 2:=fun x=>side (Quotient.mk (pS M.fN) x)
      have hsF:∀ x,sideD (M.fN x)=sideD x:=fun x=>by
        dsimp [sideD];congr 1;exact Quotient.sound ⟨-1,by simp [Pma]⟩
      have hsV:∀ x,sideD (M.rev x)=sideD x+inC x:=fun x=>by
        have h:=hside x;have h2:sideD x+(sideD x+sideD (M.rev x))=sideD x+inC x:=by rw [h]
        rw [← add_assoc,z2as,zero_add] at h2;exact h2
      have hsR:∀ x,sideD (M.rot x)=sideD x+inC x:=fun x=>by
        rw [← fNr_rot,hsF,hsV]
      have hnotC:∀ z:M.D,M.src z∉Cset→ z∉Cd:=by
        intro z hz hmem
        have:z∈Finset.univ.filter (fun y:M.D=>M.src y=M.src z∧y∈Cd):=by simp [hmem]
        rw [hC_at (M.src z)] at this
        have h1:M.src z≠v:=fun h=>hz (by simp [Cset,h])
        have h2:M.src z≠a:=fun h=>hz (by simp [Cset,h])
        have h3:M.src z≠c:=fun h=>hz (by simp [Cset,h])
        have h4:M.src z≠w1:=fun h=>hz (by simp [Cset,h])
        simp [h1,h2,h3,h4] at this
      have hconst_out:∀ z₁ z₂:M.D,M.src z₁∉Cset→ M.src z₁=M.src z₂→ sideD z₁=sideD z₂:=by
        intro z₁ z₂ hout hs;obtain ⟨k,rfl⟩:=(pSn M.rot z₁ z₂).mp (M.vC z₁ z₂ hs)
        have hpow:∀ m:ℕ,sideD ((M.rot ^ m) z₁)=sideD z₁∧M.src ((M.rot ^ m) z₁)=M.src z₁:=by
          intro m;induction m with
          | zero=>exact ⟨rfl,rfl⟩
          | succ m ih =>
            rw [pow_succ',Pma];have hnc:=hnotC ((M.rot ^ m) z₁) (ih.2.symm▸hout)
            exact ⟨by rw [hsR,show inC _=0 by simp [inC,hnc],add_zero,ih.1],by rw [M.sR,ih.2]⟩
        exact (hpow k).1.symm
      have hds_eq0:(M.rot ^ (0:Fin 4).val) d₀=d₀:=rfl
      have hds_eq1:(M.rot ^ (1:Fin 4).val) d₀=d₁:=by change (M.rot ^ 1) d₀=M.rot d₀;simp [pow_one]
      have hds_eq2:(M.rot ^ (2:Fin 4).val) d₀=d₂:=by change (M.rot ^ 2) d₀=M.rot (M.rot d₀);simp [pow_succ',pow_zero,Pma]
      have hds_eq3:(M.rot ^ (3:Fin 4).val) d₀=d₃:=by change (M.rot ^ 3) d₀=M.rot (M.rot (M.rot d₀));simp [pow_succ',pow_zero,Pma]
      have hd1_notC:d₁∉Cd:=by
        intro hmem
        have:d₁∈Finset.univ.filter (fun z:M.D=>M.src z=v∧z∈Cd):=by simp [hd₁,hmem]
        rw [hC_at v] at this;simp at this;rcases this with h|h
        . exact hds_inj.ne (by decide:(1:Fin 4)≠0) (hds_eq1.trans (h.trans hds_eq0.symm))
        . exact hds_inj.ne (by decide:(1:Fin 4)≠2) (hds_eq1.trans (h.trans hds_eq2.symm))
      have hs_d1:sideD d₁=sideD d₀+1:=by
        change sideD (M.rot d₀)=_;rw [hsR,show inC d₀=1 by simp [inC,Cd]]
      have hs_d2:sideD d₂=sideD d₀+1:=by
        change sideD (M.rot d₁)=_;rw [hsR,show inC d₁=0 by simp [inC,hd1_notC],add_zero,hs_d1]
      have hs_d3:sideD d₃=sideD d₀:=by
        change sideD (M.rot d₂)=_;rw [hsR,show inC d₂=1 by simp [inC,Cd],hs_d2,z2a11]
      have hb_out:b∉Cset:=by simp only [Cset,FmI,FmS,not_or];exact ⟨hvb.symm,hab_ne.symm,hbc_ne,hw1b.symm⟩
      have hd_out:d∉Cset:=by simp only [Cset,FmI,FmS,not_or];exact ⟨hvd.symm,had_ne.symm,hcd_ne.symm,hw1d.symm⟩
      have hw2_out:w2∉Cset:=by simp only [Cset,FmI,FmS,not_or];exact ⟨hw2v,hw2a,hw2c,Ne.symm hw12⟩
      rcases hbw2 with ⟨dbw,hdbw_s,hdbw_d⟩;rcases hdw2 with ⟨ddw,hddw_s,hddw_d⟩
      have hstep_b:sideD (M.rev d₁)=sideD d₁:=by
        rw [hsV,show inC d₁=0 by simp [inC,hd1_notC],add_zero]
      have hstep_d:sideD (M.rev d₃)=sideD d₃:=by
        have hd3_notC:d₃∉Cd:=by
          intro hmem
          have:d₃∈Finset.univ.filter (fun z:M.D=>M.src z=v∧z∈Cd):=by simp [hd₃_s,hmem]
          rw [hC_at v] at this;simp at this;rcases this with h|h
          . exact hds_inj.ne (by decide:(3:Fin 4)≠0) (hds_eq3.trans (h.trans hds_eq0.symm))
          . exact hds_inj.ne (by decide:(3:Fin 4)≠2) (hds_eq3.trans (h.trans hds_eq2.symm))
        rw [hsV,show inC d₃=0 by simp [inC,hd3_notC],add_zero]
      have heq1:sideD (M.rev d₁)=sideD dbw:=hconst_out (M.rev d₁) dbw hb_out hdbw_s.symm
      have heq2:sideD (M.rev dbw)=sideD dbw:=by
        rw [hsV,show inC dbw=0 by simp [inC,hnotC dbw (hdbw_s.symm▸hb_out)],add_zero]
      have heq3:sideD (M.rev dbw)=sideD (M.rev ddw) :=
        hconst_out (M.rev dbw) (M.rev ddw) (by change M.dst dbw∉Cset;rw [hdbw_d];exact hw2_out) (hdbw_d.trans hddw_d.symm)
      have heq4:sideD (M.rev ddw)=sideD ddw:=by
        rw [hsV,show inC ddw=0 by simp [inC,hnotC ddw (hddw_s.symm▸hd_out)],add_zero]
      have heq5:sideD ddw=sideD (M.rev d₃):=hconst_out ddw (M.rev d₃) (hddw_s.symm▸hd_out) hddw_s
      have hcontra:sideD d₀+1=sideD d₀:=by
        calc sideD d₀+1=sideD d₁:=hs_d1.symm
          _=sideD (M.rev d₁):=hstep_b.symm
          _=sideD dbw:=heq1
          _=sideD (M.rev dbw):=heq2.symm
          _=sideD (M.rev ddw):=heq3
          _=sideD ddw:=heq4
          _=sideD (M.rev d₃):=heq5
          _=sideD d₃:=hstep_d
          _=sideD d₀:=hs_d3
      exact z2a1n (sideD d₀) hcontra
  have hp4_sum:Nat.card (Pr4 M.tG)≤ Nat.card (Pr4 M1.tG)+Nat.card (Pr4 M2.tG):=by
    rw [← Nat.card_sum]
    haveI:Finite (Pr4 M1.tG⊕Pr4 M2.tG):=by infer_instance
    have hk4Code_inj:Function.Injective k4Code:=k4Code_inj
    let mk1:∀ (φ : Pr4 M.tG),φ.1 a=φ.1 c→ Pr4 M1.tG:=fun φ hac =>
      ⟨fun x=>φ.1 (eV1 x).1,fun x y hxy=>by
        dsimp only;rcases hadj1 x y hxy with h|⟨h1,h2⟩|⟨h1,h2⟩
        . exact φ.2 _ _ h
        . rw [h1,hac];exact φ.2 _ _ h2
        . rw [h1,hac];exact φ.2 _ _ h2⟩
    let mk2:∀ (φ : Pr4 M.tG),φ.1 b=φ.1 d→ Pr4 M2.tG:=fun φ hbd =>
      ⟨fun x=>φ.1 (eV2 x).1,fun x y hxy=>by
        dsimp only;have hadj2':=hadj2 x y hxy;dsimp only [d₁,d₂,d₃,hrot3,a,b,c,d] at hadj2';rcases hadj2' with h|⟨h1,h2⟩|⟨h1,h2⟩
        . exact φ.2 _ _ h
        . rw [h1,hbd];exact φ.2 _ _ h2
        . rw [h1,hbd];exact φ.2 _ _ h2⟩
    have hrim3:M.tG.Adj d a:=by have h:=hds_rim 3;change M.tG.Adj (M.dst ((M.rot ^ 3) d₀)) (M.dst ((M.rot ^ 0) d₀)) at h;simpa only [d₁,d₂,d₃,a,d,pow_succ',pow_zero,Pma,Equiv.Perm.one_apply] using h
    have hdiag:∀ φ : Pr4 M.tG,φ.1 a=φ.1 c∨φ.1 b=φ.1 d:=by
      intro φ;have h1 : φ.1 v≠φ.1 a:=φ.2 v a (hds_spoke 0);have h2 : φ.1 v≠φ.1 b:=φ.2 v b (hds_spoke 1);have h3 : φ.1 v≠φ.1 c:=φ.2 v c (hds_spoke 2);have h4 : φ.1 v≠φ.1 d:=φ.2 v d (hds_spoke 3);have hr1 : φ.1 a≠φ.1 b:=φ.2 a b (hds_rim 0);have hr2 : φ.1 b≠φ.1 c:=φ.2 b c (hds_rim 1);have hr3 : φ.1 c≠φ.1 d:=φ.2 c d (hds_rim 2);have hr4 : φ.1 d≠φ.1 a:=φ.2 d a hrim3
      by_contra hno_d;push Not at hno_d
      exact hno_d.2 (k4u4 (φ.1 b) (φ.1 d) (φ.1 v) (φ.1 a) (φ.1 c)
        h1 hno_d.1 h3.symm h2.symm hr1.symm hr2 h4.symm hr4 hr3.symm)
    have hrest1:∀ {φ₁ φ₂:Pr4 M.tG} (h1 : φ₁.1 a=φ₁.1 c) (h2 : φ₂.1 a=φ₂.1 c),mk1 φ₁ h1=mk1 φ₂ h2→ ∀ x:M.V,x≠v→ φ₁.1 x=φ₂.1 x:=by
      intro φ₁ φ₂ h1 h2 hψ x hxv
      by_cases hxc:x=c
      . subst hxc;rw [← h1,← h2]
        have:=congrArg (fun p:Pr4 M1.tG=>p.1 (eV1.symm ⟨a,hva.symm,hac_ne⟩)) hψ
        simpa [mk1] using this
      . have:=congrArg (fun p:Pr4 M1.tG=>p.1 (eV1.symm ⟨x,hxv,hxc⟩)) hψ
        simpa [mk1] using this
    have hrest2:∀ {φ₁ φ₂:Pr4 M.tG} (h1 : φ₁.1 b=φ₁.1 d) (h2 : φ₂.1 b=φ₂.1 d),mk2 φ₁ h1=mk2 φ₂ h2→ ∀ x:M.V,x≠v→ φ₁.1 x=φ₂.1 x:=by
      intro φ₁ φ₂ h1 h2 hψ x hxv
      by_cases hxd:x=d
      . subst hxd;rw [← h1,← h2]
        have:=congrArg (fun p:Pr4 M2.tG=>p.1 (eV2.symm ⟨b,hvb.symm,hbd_ne⟩)) hψ
        simpa [mk2,d₁,d₂,d₃,hrot3,a,b,c,d] using this
      . have:=congrArg (fun p:Pr4 M2.tG=>p.1 (eV2.symm ⟨x,hxv,hxd⟩)) hψ
        simpa [mk2,d₁,d₂,d₃,hrot3,a,b,c,d] using this
    let fMap:Pr4 M.tG→ Pr4 M1.tG⊕Pr4 M2.tG:=fun φ =>
      if h1 : φ.1 a=φ.1 c then
        if h2 : φ.1 b=φ.1 d then
          if ∀ k:K4,k≠φ.1 a→ k≠φ.1 b→ k4Code (φ.1 v)≤ k4Code k then
            Sum.inl (mk1 φ h1)
          else
            Sum.inr (mk2 φ h2)
        else Sum.inl (mk1 φ h1)
      else Sum.inr (mk2 φ ((hdiag φ).resolve_left h1))
    refine Nat.card_le_card_of_injective fMap ?_
    intro φ₁ φ₂ hEq;dsimp only [fMap] at hEq
    by_cases h1a : φ₁.1 a=φ₁.1 c
    . rw [dif_pos h1a] at hEq
      by_cases h1b : φ₁.1 b=φ₁.1 d
      . rw [dif_pos h1b] at hEq
        by_cases h1c:∀ k:K4,k≠φ₁.1 a→ k≠φ₁.1 b→ k4Code (φ₁.1 v)≤ k4Code k
        . rw [if_pos h1c] at hEq
          by_cases h2a : φ₂.1 a=φ₂.1 c
          . rw [dif_pos h2a] at hEq
            by_cases h2b : φ₂.1 b=φ₂.1 d
            . rw [dif_pos h2b] at hEq
              by_cases h2c:∀ k:K4,k≠φ₂.1 a→ k≠φ₂.1 b→ k4Code (φ₂.1 v)≤ k4Code k
              . rw [if_pos h2c] at hEq
                have hrest:=hrest1 h1a h2a (Sum.inl.inj hEq)
                have hveq : φ₁.1 v=φ₂.1 v:=by
                  have hle1:k4Code (φ₁.1 v)≤ k4Code (φ₂.1 v) :=
                    h1c (φ₂.1 v) (by rw [hrest a hva.symm];exact φ₂.2 v a (hds_spoke 0))
                      (by rw [hrest b hvb.symm];exact φ₂.2 v b (hds_spoke 1))
                  have hle2:k4Code (φ₂.1 v)≤ k4Code (φ₁.1 v) :=
                    h2c (φ₁.1 v) (by rw [← hrest a hva.symm];exact φ₁.2 v a (hds_spoke 0))
                      (by rw [← hrest b hvb.symm];exact φ₁.2 v b (hds_spoke 1))
                  exact hk4Code_inj (le_antisymm hle1 hle2)
                apply Subtype.ext;funext x;by_cases hxv:x=v;· exact hxv▸hveq
                . exact hrest x hxv
              . rw [if_neg h2c] at hEq;exact nomatch hEq
            . rw [dif_neg h2b] at hEq
              have hrest:=hrest1 h1a h2a (Sum.inl.inj hEq);exact absurd ((hrest b hvb.symm).symm.trans (h1b.trans (hrest d hvd.symm))) h2b
          . rw [dif_neg h2a] at hEq;exact nomatch hEq
        . rw [if_neg h1c] at hEq
          by_cases h2a : φ₂.1 a=φ₂.1 c
          . rw [dif_pos h2a] at hEq
            by_cases h2b : φ₂.1 b=φ₂.1 d
            . rw [dif_pos h2b] at hEq
              by_cases h2c:∀ k:K4,k≠φ₂.1 a→ k≠φ₂.1 b→ k4Code (φ₂.1 v)≤ k4Code k
              . rw [if_pos h2c] at hEq;exact nomatch hEq
              . rw [if_neg h2c] at hEq
                have hrest:=hrest2 h1b h2b (Sum.inr.inj hEq)
                have hveq : φ₁.1 v=φ₂.1 v:=by
                  by_contra hne_v
                  have hnot1:=h1c;push Not at hnot1;obtain ⟨k1,hk1a,hk1b,hk1lt⟩:=hnot1;have hnot2:=h2c;push Not at hnot2;obtain ⟨k2,hk2a,hk2b,hk2lt⟩:=hnot2;have hka : φ₁.1 a=φ₂.1 a:=hrest a hva.symm;have hkb : φ₁.1 b=φ₂.1 b:=hrest b hvb.symm
                  have hk1_eq:k1=φ₂.1 v:=k4u4 k1 (φ₂.1 v) (φ₁.1 a) (φ₁.1 b) (φ₁.1 v)
                    (φ₁.2 a b (hds_rim 0)) (φ₁.2 v b (hds_spoke 1)).symm (φ₁.2 v a (hds_spoke 0))
                    hk1a hk1b (fun h=>by rw [h] at hk1lt;omega)
                    (hka▸φ₂.2 v a (hds_spoke 0)) (hkb▸φ₂.2 v b (hds_spoke 1)) (Ne.symm hne_v)
                  have hk2_eq:k2=φ₁.1 v:=k4u4 k2 (φ₁.1 v) (φ₂.1 a) (φ₂.1 b) (φ₂.1 v)
                    (φ₂.2 a b (hds_rim 0)) (φ₂.2 v b (hds_spoke 1)).symm (φ₂.2 v a (hds_spoke 0))
                    hk2a hk2b (fun h=>by rw [h] at hk2lt;omega)
                    (hka.symm▸φ₁.2 v a (hds_spoke 0)) (hkb.symm▸φ₁.2 v b (hds_spoke 1)) hne_v
                  rw [hk1_eq] at hk1lt;rw [hk2_eq] at hk2lt;omega
                apply Subtype.ext;funext x;by_cases hxv:x=v;· exact hxv▸hveq
                . exact hrest x hxv
            . rw [dif_neg h2b] at hEq;exact nomatch hEq
          . rw [dif_neg h2a] at hEq
            have hrest:=hrest2 h1b ((hdiag φ₂).resolve_left h2a) (Sum.inr.inj hEq);exact absurd ((hrest a hva.symm).symm.trans (h1a.trans (hrest c hvc.symm))) h2a
      . rw [dif_neg h1b] at hEq
        by_cases h2a : φ₂.1 a=φ₂.1 c
        . rw [dif_pos h2a] at hEq
          by_cases h2b : φ₂.1 b=φ₂.1 d
          . rw [dif_pos h2b] at hEq
            by_cases h2c:∀ k:K4,k≠φ₂.1 a→ k≠φ₂.1 b→ k4Code (φ₂.1 v)≤ k4Code k
            . rw [if_pos h2c] at hEq
              have hrest:=hrest1 h1a h2a (Sum.inl.inj hEq);exact absurd ((hrest b hvb.symm).trans (h2b.trans (hrest d hvd.symm).symm)) h1b
            . rw [if_neg h2c] at hEq;exact nomatch hEq
          . rw [dif_neg h2b] at hEq
            have hrest:=hrest1 h1a h2a (Sum.inl.inj hEq)
            have hveq : φ₁.1 v=φ₂.1 v:=k4u4 (φ₁.1 v) (φ₂.1 v) (φ₁.1 a) (φ₁.1 b) (φ₁.1 d)
              (φ₁.2 a b (hds_rim 0)) h1b (φ₁.2 d a hrim3)
              (φ₁.2 v a (hds_spoke 0)) (φ₁.2 v b (hds_spoke 1)) (φ₁.2 v d (hds_spoke 3))
              (hrest a hva.symm▸φ₂.2 v a (hds_spoke 0)) (hrest b hvb.symm▸φ₂.2 v b (hds_spoke 1))
              (hrest d hvd.symm▸φ₂.2 v d (hds_spoke 3))
            apply Subtype.ext;funext x;by_cases hxv:x=v;· exact hxv▸hveq
            . exact hrest x hxv
        . rw [dif_neg h2a] at hEq;exact nomatch hEq
    . rw [dif_neg h1a] at hEq
      have h1b:=(hdiag φ₁).resolve_left h1a
      by_cases h2a : φ₂.1 a=φ₂.1 c
      . rw [dif_pos h2a] at hEq
        by_cases h2b : φ₂.1 b=φ₂.1 d
        . rw [dif_pos h2b] at hEq
          by_cases h2c:∀ k:K4,k≠φ₂.1 a→ k≠φ₂.1 b→ k4Code (φ₂.1 v)≤ k4Code k
          . rw [if_pos h2c] at hEq;exact nomatch hEq
          . rw [if_neg h2c] at hEq
            have hrest:=hrest2 h1b h2b (Sum.inr.inj hEq);exact absurd ((hrest a hva.symm).trans (h2a.trans (hrest c hvc.symm).symm)) h1a
        . rw [dif_neg h2b] at hEq;exact nomatch hEq
      . rw [dif_neg h2a] at hEq
        have hrest:=hrest2 h1b ((hdiag φ₂).resolve_left h2a) (Sum.inr.inj hEq)
        have hveq : φ₁.1 v=φ₂.1 v:=k4u4 (φ₁.1 v) (φ₂.1 v) (φ₁.1 a) (φ₁.1 b) (φ₁.1 c)
          (φ₁.2 a b (hds_rim 0)) (φ₁.2 b c (hds_rim 1)) (Ne.symm h1a)
          (φ₁.2 v a (hds_spoke 0)) (φ₁.2 v b (hds_spoke 1)) (φ₁.2 v c (hds_spoke 2))
          (hrest a hva.symm▸φ₂.2 v a (hds_spoke 0)) (hrest b hvb.symm▸φ₂.2 v b (hds_spoke 1))
          (hrest c hvc.symm▸φ₂.2 v c (hds_spoke 2))
        apply Subtype.ext;funext x;by_cases hxv:x=v;· exact hxv▸hveq
        . exact hrest x hxv
  exact ⟨M1,M2,hsph1,hconn1,htri1,hD1,hV1,hsph2,hconn2,htri2,hD2,hV2,hor_simp,hp4_sum⟩
end M85
namespace M85
open Classical
local instance (M:CM):Fintype M.V:=M.fintypeV
local instance (M:CM):DecidableEq M.V:=M.decEqV
local instance (M:CM):Fintype M.D:=M.fintypeD
local instance (M:CM):DecidableEq M.D:=M.decEqD
theorem md5b (M:CM) (hT:isT M) (hV7:7≤ Fintype.card M.V)
    (hdeg5:∀ v:M.V,5≤ M.tG.degree v) :
    Nat.card (Pr4 M.tG)≤ 120*2 ^ (Fintype.card M.V - 7):=by
  obtain ⟨hsimp,hsph,hconn,htri,hV4⟩:=hT;have hiso:=nI0_pc M hconn (by omega);have hE:=nE_isT M ⟨hsimp,hsph,hconn,htri,hV4⟩
  let S5:Finset M.V:=Finset.univ.filter (fun v:M.V=>M.tG.degree v=5)
  have hS5_ge12:12≤ S5.card:=by
    have hsum:=SimpleGraph.sum_degrees_eq_twice_card_edges M.tG;rw [← M.nE_tGe hsimp,hE] at hsum
    have hge : ∑ v:M.V,M.tG.degree v ≥
        ∑ v∈S5,5+∑ v∈Finset.univ \ S5,6:=by
      have hpart:(Finset.univ:Finset M.V)=S5∪(Finset.univ \ S5):=(Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm;have hdisj:Disjoint S5 (Finset.univ \ S5):=disjoint_sdiff_self_right
      conv_lhs=>rw [hpart]
      rw [Finset.sum_union hdisj]
      refine add_le_add ?_ ?_
      . exact Finset.sum_le_sum fun v hv=>le_of_eq (FmF.mp hv).2.symm
      . exact Finset.sum_le_sum fun v hv=>by
          have hne5:M.tG.degree v≠5:=fun h=>(Finset.mem_sdiff.mp hv).2 (FmF.mpr ⟨FmU v,h⟩)
          have:=hdeg5 v;omega
    simp only [Finset.sum_const,smul_eq_mul] at hge
    have hsdiff:(Finset.univ \ S5).card=Fintype.card M.V - S5.card:=by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),FcU]
    have hleV:S5.card≤ Fintype.card M.V:=Finset.card_le_univ S5;rw [hsdiff] at hge;omega
  obtain ⟨a,haS5⟩:=Finset.card_pos.mp (by omega:0 < S5.card);have ha_deg:M.tG.degree a=5:=(FmF.mp haS5).2;let clA:Finset M.V:=insert a (M.tG.neighborFinset a)
  have hclosedA_card:clA.card≤ 6:=by have h1:=Finset.card_insert_le a (M.tG.neighborFinset a);rw [SimpleGraph.card_neighborFinset_eq_degree,ha_deg] at h1;exact h1
  have hb_nonempty:(S5 \ clA).Nonempty:=by rw [← Finset.card_pos];have hsub:(S5∩clA).card≤ clA.card:=Finset.card_le_card Finset.inter_subset_right;have hdiff:=Finset.card_sdiff_add_card_inter S5 clA;omega
  obtain ⟨b,hb_mem⟩:=hb_nonempty;have hbS5:b∈S5:=(Finset.mem_sdiff.mp hb_mem).1;have hb_not_cl:b∉clA:=(Finset.mem_sdiff.mp hb_mem).2;have hb_deg:M.tG.degree b=5:=(FmF.mp hbS5).2
  have hab_ne:b≠a:=fun h=>hb_not_cl (h▸Finset.mem_insert_self a _)
  have hab_nadj:¬ M.tG.Adj a b:=fun h =>
    hb_not_cl (Finset.mem_insert_of_mem ((SmN M.tG a b).mpr h))
  have ha_ex:∃ da0:M.D,M.src da0=a:=by
    by_contra hnone;push Not at hnone
    have:0 < M.nI:=Fintype.card_pos_iff.mpr ⟨⟨a,hnone⟩⟩;omega
  have hb_ex:∃ db0:M.D,M.src db0=b:=by
    by_contra hnone;push Not at hnone
    have:0 < M.nI:=Fintype.card_pos_iff.mpr ⟨⟨b,hnone⟩⟩;omega
  obtain ⟨da0,hda0⟩:=ha_ex;obtain ⟨db0,hdb0⟩:=hb_ex
  obtain ⟨hda_inj,hda_src,hda_rot,hva_inj,hva_spoke,hva_rim,hda_surj⟩ :=
    lc_deg M hsimp htri (by omega:3≤ 5) ha_deg da0 hda0
  obtain ⟨hdb_inj,hdb_src,hdb_rot,hvb_inj,hvb_spoke,hvb_rim,hdb_surj⟩ :=
    lc_deg M hsimp htri (by omega:3≤ 5) hb_deg db0 hdb0
  let va:Fin 5→ M.V:=fun i=>M.dst ((M.rot ^ i.1) da0)
  let vb:Fin 5→ M.V:=fun i=>M.dst ((M.rot ^ i.1) db0)
  have hdel_b:Nat.card (Pr4 M.tG)≤ Nat.card (P4O M.tG (Finset.univ.erase b)):=by
    have hins:insert b (Finset.univ.erase b)=(Finset.univ:Finset M.V) :=
      Finset.insert_erase (FmU b)
    rw [← cp4_u]
    conv_lhs=>rw [← hins]
    refine cp4_ins M.tG (Finset.univ.erase b) (Finset.notMem_erase b _) ?_
    intro ψ
    have hvb_mem:∀ i:Fin 5,vb i∈Finset.univ.erase b:=fun i =>
      FmE.mpr ⟨(M.tG.ne_of_adj (hvb_spoke i)).symm,FmU _⟩
    obtain ⟨i,j,k,hij,hjk,hki⟩:=oc5
      (fun r=>ψ.1 ⟨vb r,hvb_mem r⟩)
      (fun r=>ψ.2 ⟨vb r,hvb_mem r⟩ ⟨vb (r+1),hvb_mem (r+1)⟩ (hvb_rim r))
    exact ⟨⟨vb i,hvb_mem i⟩,⟨vb j,hvb_mem j⟩,⟨vb k,hvb_mem k⟩,(hvb_spoke i).symm,(hvb_spoke j).symm,(hvb_spoke k).symm,hij,hjk,hki⟩
  let S0:Finset M.V:={a,va 0,va 1,va 2,va 3,va 4}
  have hS0_sub:S0⊆Finset.univ.erase b:=by
    intro x hx
    refine FmE.mpr ⟨?_,FmU x⟩
    simp only [S0,FmI,FmS] at hx;rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    . exact hab_ne.symm
    . exact fun h=>hab_nadj (h▸hva_spoke 0)
    . exact fun h=>hab_nadj (h▸hva_spoke 1)
    . exact fun h=>hab_nadj (h▸hva_spoke 2)
    . exact fun h=>hab_nadj (h▸hva_spoke 3)
    . exact fun h=>hab_nadj (h▸hva_spoke 4)
  have hS0_card:S0.card=6:=by
    have ha_ne_va:∀ i:Fin 5,a≠va i:=fun i=>M.tG.ne_of_adj (hva_spoke i)
    have hva_ne:∀ i j:Fin 5,i≠j→ va i≠va j:=fun i j h=>hva_inj.ne h
    simp only [S0]
    rw [FcI (by simp only [FmI,FmS,not_or];exact ⟨ha_ne_va 0,ha_ne_va 1,ha_ne_va 2,ha_ne_va 3,ha_ne_va 4⟩),FcI (by simp only [FmI,FmS,not_or];exact ⟨hva_ne 0 1 (by decide),hva_ne 0 2 (by decide),hva_ne 0 3 (by decide),hva_ne 0 4 (by decide)⟩),FcI (by simp only [FmI,FmS,not_or];exact ⟨hva_ne 1 2 (by decide),hva_ne 1 3 (by decide),hva_ne 1 4 (by decide)⟩),
      FcI (by simp only [FmI,FmS,not_or];exact ⟨hva_ne 2 3 (by decide),hva_ne 2 4 (by decide)⟩),FcI (by simp only [FmS];exact hva_ne 3 4 (by decide)),FcS]
  have hS0_p4:Nat.card (P4O M.tG S0)≤ 120 :=
    cp4_w5 M.tG a va hva_spoke hva_rim
  let gD (d:M.D):Prop:=M.src d≠b∧M.dst d≠b∧M.dst (M.fN d)≠b
  have hgood_fn:∀ d,gD d→ gD (M.fN d):=by
    intro d ⟨h1,h2,h3⟩
    refine ⟨by rw [M.sFN];exact h2,h3,?_⟩
    have:=M.sFN (M.fN (M.fN d))
    rw [htri.2.2 d] at this;rw [← this];exact h1
  have hgood_inv:∀ d₁ d₂,(pS M.fN).r d₁ d₂→ (gD d₁↔ gD d₂):=by
    intro d₁ d₂ hr;obtain ⟨k,rfl⟩:=(pSn M.fN d₁ d₂).mp hr
    have hpow:∀ m:ℕ,∀ x,gD x→ gD ((M.fN ^ m) x):=by
      intro m;induction m with
      | zero=>intro x hx;exact hx
      | succ m ih=>intro x hx;rw [pow_succ',Pma];exact hgood_fn _ (ih x hx)
    have hinv:∀ m:ℕ,∀ x,gD ((M.fN ^ m) x)→ gD x:=by
      intro m x hx
      have h3:M.fN ^ 3=1:=by ext y;show M.fN (M.fN (M.fN y))=y;exact htri.2.2 y
      have h2m:=hpow (2*m) ((M.fN ^ m) x) hx
      rw [← Pma,← pow_add,show 2*m+m=3*m by omega,pow_mul,h3,one_pow] at h2m
      exact h2m
    exact ⟨hpow k d₁,hinv k d₁⟩
  let gF:Quotient (pS M.fN)→ Prop :=
    Quotient.lift gD (fun d₁ d₂ hr=>propext (hgood_inv d₁ d₂ hr))
  let gA (f₁ f₂:Quotient (pS M.fN)):Prop :=
    gF f₁∧gF f₂∧M.dAdj f₁ f₂
  have hgv:∀ d₁ d₂:M.D,M.src d₁=M.src d₂→ M.src d₁≠b →
      gD d₁→ gD d₂ →
      Relation.ReflTransGen gA (Quotient.mk (pS M.fN) d₁)
        (Quotient.mk (pS M.fN) d₂):=by
    intro d₁ d₂ hsrc hne_b hg1 hg2
    have hgood_iff:∀ d:M.D,M.src d=M.src d₁→ (gD d↔ M.dst d≠b∧M.dst (M.rot⁻¹ d)≠b):=by intro d hd;simp only [gD,hd,hne_b,ne_eq,not_false_eq_true,true_and,dFN_ri M htri d]
    have hsR0:∀ d:M.D,gD d→ gD (M.rot d) →
        gA (Quotient.mk (pS M.fN) d) (Quotient.mk (pS M.fN) (M.rot d)):=by
      intro d hgd hgrd
      refine ⟨hgd,hgrd,⟨d,rfl,?_⟩⟩
      exact Quotient.sound ⟨1,by show M.fN (M.rev d)=M.rot d;exact fNr_rot M d⟩
    by_cases hhit:∃ db:M.D,M.src db=M.src d₁∧M.dst db=b
    . obtain ⟨db,hdb_s,hdb_d⟩:=hhit
      have hdb_uniq:∀ d:M.D,M.src d=M.src d₁→ M.dst d=b→ d=db:=fun d hs hd =>
        hsimp d db (hs.trans hdb_s.symm) (hd.trans hdb_d.symm)
      have hbad_iff:∀ d:M.D,M.src d=M.src d₁→ (¬ gD d↔ d=db∨d=M.rot db):=by
        intro d hd;rw [hgood_iff d hd];push Not;constructor
        . intro h
          by_cases h1:M.dst d=b
          . exact Or.inl (hdb_uniq d hd h1)
          . have h2:M.dst (M.rot⁻¹ d)=b:=h h1
            have h3:M.rot⁻¹ d=db:=hdb_uniq (M.rot⁻¹ d) ((M.sRs d).trans hd) h2
            right;rw [← h3];exact (show M.rot (M.rot⁻¹ d)=d by rw [← Pma,mul_inv_cancel];rfl).symm
        . rintro (rfl|rfl) h1
          . exact absurd hdb_d h1
          . rw [show M.rot⁻¹ (M.rot db)=db by change (M.rot⁻¹*M.rot) db=db;rw [inv_mul_cancel];rfl]
            exact hdb_d
      let s0:=M.rot (M.rot db)
      have hs0_src:M.src s0=M.src d₁:=by rw [M.sR,M.sR,hdb_s]
      have hs0_good:gD s0:=by
        by_contra hbad
        rcases (hbad_iff s0 hs0_src).mp hbad with h|h
        ·
          have hsub:Finset.univ.filter (fun x:M.D=>M.src x=M.src d₁)⊆{db,M.rot db}:=by
            intro x hx;obtain ⟨k,rfl⟩:=(pSn M.rot db x).mp (M.vC db x (hdb_s.trans (FmF.mp hx).2.symm))
            have hpow:∀ m:ℕ,(M.rot ^ m) db∈({db,M.rot db} : Finset M.D):=by
              intro m;induction m with
              | zero=>simp
              | succ m ih =>
                rw [pow_succ',Pma];simp only [FmI,FmS] at ih ⊢;rcases ih with h'|h'
                . rw [h'];right;rfl
                . rw [h'];left;exact h
            exact hpow k
          have hc:=Finset.card_le_card hsub;rw [cDa_deg M hsimp] at hc;have h2:({db,M.rot db} : Finset M.D).card≤ 2:=le_trans (Finset.card_insert_le _ _) (by simp)
          have:=hdeg5 (M.src d₁);omega
        . exact htri.2.1 db (M.rot.injective h)
      have hreach_s0:∀ d:M.D,M.src d=M.src d₁→ gD d →
          Relation.ReflTransGen gA (Quotient.mk (pS M.fN) s0)
            (Quotient.mk (pS M.fN) d):=by
        intro d hd hgd
        by_cases hds0:d=s0
        . rw [hds0]
        . obtain ⟨k,hk⟩:=(pSn M.rot s0 d).mp (M.vC s0 d (hs0_src.trans hd.symm))
          have hex_m:∃ m:ℕ,0 < m∧(M.rot ^ m) s0=d:=by
            cases k with
            | zero=>exact absurd hk.symm hds0
            | succ k'=>exact ⟨k'+1,by omega,hk⟩
          let m:=Nat.find hex_m;have hm_eq:(M.rot ^ m) s0=d:=(Nat.find_spec hex_m).2
          have hm_min:∀ j,0 < j→ j < m→ (M.rot ^ j) s0≠d:=fun j h1 h2 h=>Nat.find_min hex_m h2 ⟨h1,h⟩
          have hall_good:∀ j,j≤ m→ gD ((M.rot ^ j) s0):=by
            intro j hjm
            have hsrc_j:M.src ((M.rot ^ j) s0)=M.src d₁:=by
              clear hjm hm_min hm_eq hds0
              induction j with
              | zero=>exact hs0_src
              | succ q ih=>rw [pow_succ',Pma,M.sR,ih]
            by_contra hbad
            rcases (hbad_iff _ hsrc_j).mp hbad with h|h
            ·
              have hj2:(M.rot ^ (j+2)) s0=s0:=by rw [pow_succ',Pma,pow_succ',Pma,h]
              by_cases hlt:j+2 < m
              . have hsh:(M.rot ^ (m - (j+2))) s0=d:=by
                  conv_rhs=>rw [← hm_eq,← show (m - (j+2))+(j+2)=m by omega]
                  rw [pow_add,Pma,hj2]
                exact hm_min (m - (j+2)) (by omega) (by omega) hsh
              . have hcases:j=m∨j+1=m∨j+2=m:=by omega
                rcases hcases with rfl|h1|h2
                . rw [hm_eq] at h;exact (hbad_iff d hd).mpr (Or.inl h) hgd
                . have:d=M.rot db:=by
                    rw [← hm_eq,← h1,pow_succ',Pma,h]
                  exact (hbad_iff d hd).mpr (Or.inr this) hgd
                . rw [← h2,hj2] at hm_eq;exact hds0 hm_eq.symm
            ·
              have hj1:(M.rot ^ (j+1)) s0=s0:=by rw [pow_succ',Pma,h]
              by_cases hlt:j+1 < m
              . have hsh:(M.rot ^ (m - (j+1))) s0=d:=by
                  conv_rhs=>rw [← hm_eq,← show (m - (j+1))+(j+1)=m by omega]
                  rw [pow_add,Pma,hj1]
                exact hm_min (m - (j+1)) (by omega) (by omega) hsh
              . have hcases:j=m∨j+1=m:=by omega
                rcases hcases with rfl|h1
                . rw [hm_eq] at h;exact (hbad_iff d hd).mpr (Or.inr h) hgd
                . rw [← h1,hj1] at hm_eq;exact hds0 hm_eq.symm
          have hwalk:∀ j,j≤ m→ Relation.ReflTransGen gA
              (Quotient.mk (pS M.fN) s0)
              (Quotient.mk (pS M.fN) ((M.rot ^ j) s0)):=by
            intro j;induction j with
            | zero=>intro _;exact Relation.ReflTransGen.refl
            | succ j ih =>
              intro hjle;rw [pow_succ',Pma]
              have hgj1:gD (M.rot ((M.rot ^ j) s0)):=by
                have:=hall_good (j+1) hjle
                rwa [pow_succ',Pma] at this
              exact (ih (by omega)).tail (hsR0 _ (hall_good j (by omega)) hgj1)
          have hw:=hwalk m le_rfl;rwa [hm_eq] at hw
      have hr1:=hreach_s0 d₁ rfl hg1;have hr2:=hreach_s0 d₂ hsrc.symm hg2
      have hsymm_good:∀ f₁ f₂,Relation.ReflTransGen gA f₁ f₂→ Relation.ReflTransGen gA f₂ f₁:=by
        intro f₁ f₂ hr;induction hr with
        | refl=>exact Relation.ReflTransGen.refl
        | @tail u z _ huz ih =>
          exact (Relation.ReflTransGen.single ⟨huz.2.1,huz.1,M.dAdj_s huz.2.2⟩).trans ih
      exact (hsymm_good _ _ hr1).trans hr2
    ·
      push Not at hhit
      have hall_good:∀ d:M.D,M.src d=M.src d₁→ gD d:=fun d hd =>
        (hgood_iff d hd).mpr ⟨hhit d hd,hhit (M.rot⁻¹ d) ((M.sRs d).trans hd)⟩
      obtain ⟨k,hk⟩:=(pSn M.rot d₁ d₂).mp (M.vC d₁ d₂ hsrc);rw [← hk]
      suffices ∀ m:ℕ,Relation.ReflTransGen gA
          (Quotient.mk (pS M.fN) d₁)
          (Quotient.mk (pS M.fN) ((M.rot ^ m) d₁))∧M.src ((M.rot ^ m) d₁)=M.src d₁ from (this k).1
      intro m;induction m with
      | zero=>exact ⟨Relation.ReflTransGen.refl,rfl⟩
      | succ m ih =>
        rw [pow_succ',Pma]
        have hsrc':M.src (M.rot ((M.rot ^ m) d₁))=M.src d₁:=by rw [M.sR,ih.2]
        exact ⟨ih.1.tail (hsR0 _ (hall_good _ ih.2) (hall_good _ hsrc')),hsrc'⟩
  have hedge_good:∀ d:M.D,M.src d≠b→ M.dst d≠b→ gD d∨gD (M.rev d):=by
    intro d hs hd
    by_contra hboth;push Not at hboth
    have h1:M.dst (M.fN d)=b:=by
      by_contra hne;exact hboth.1 ⟨hs,hd,hne⟩
    have h2:M.dst (M.fN (M.rev d))=b:=by
      by_contra hne
      have hrs:M.src (M.rev d)≠b:=hd
      have hrd:M.dst (M.rev d)≠b:=by simpa [CM.dst,M.rI] using hs
      exact hboth.2 ⟨hrs,hrd,hne⟩
    rw [dFN_ri M htri d] at h1;rw [fNr_rot] at h2;have hrot_eq:M.rot⁻¹ d=M.rot d:=hsimp _ _ ((M.sRs d).trans (M.sR d).symm) (h1.trans h2.symm)
    have hrot2:M.rot (M.rot d)=d:=by rw [← hrot_eq];change M.rot (M.rot⁻¹ d)=d;rw [← Pma,mul_inv_cancel];rfl
    have hsub:Finset.univ.filter (fun x:M.D=>M.src x=M.src d)⊆{d,M.rot d}:=by
      intro x hx;obtain ⟨k,rfl⟩:=(pSn M.rot d x).mp (M.vC d x (FmF.mp hx).2.symm)
      have hpow:∀ m:ℕ,(M.rot ^ m) d∈({d,M.rot d} : Finset M.D):=by
        intro m;induction m with
        | zero=>simp
        | succ m ih =>
          rw [pow_succ',Pma];simp only [FmI,FmS] at ih ⊢;rcases ih with h'|h'
          . rw [h'];right;rfl
          . rw [h'];left;exact hrot2
      exact hpow k
    have hc:=Finset.card_le_card hsub;rw [cDa_deg M hsimp] at hc;have hle2:({d,M.rot d} : Finset M.D).card≤ 2:=le_trans (Finset.card_insert_le _ _) (by simp)
    have:=hdeg5 (M.src d);omega
  have hcb:∀ (x y:M.V) (hx:x≠b) (hy:y≠b),(M.tG.induce {z:M.V|z≠b}).Reachable ⟨x,hx⟩ ⟨y,hy⟩:=by
    have hrim_reach:∀ i j:Fin 5,(M.tG.induce {z:M.V|z≠b}).Reachable
          ⟨vb i,(M.tG.ne_of_adj (hvb_spoke i)).symm⟩
          ⟨vb j,(M.tG.ne_of_adj (hvb_spoke j)).symm⟩:=by
      have hstep:∀ i:Fin 5,(M.tG.induce {z:M.V|z≠b}).Adj
          ⟨vb i,(M.tG.ne_of_adj (hvb_spoke i)).symm⟩
          ⟨vb (i+1),(M.tG.ne_of_adj (hvb_spoke (i+1))).symm⟩:=fun i=>hvb_rim i
      have h0:∀ i:Fin 5,(M.tG.induce {z:M.V|z≠b}).Reachable
          ⟨vb 0,(M.tG.ne_of_adj (hvb_spoke 0)).symm⟩
          ⟨vb i,(M.tG.ne_of_adj (hvb_spoke i)).symm⟩:=by
        intro i;fin_cases i
        . exact SimpleGraph.Reachable.refl _
        . exact (hstep 0).reachable
        . exact (hstep 0).reachable.trans (hstep 1).reachable
        . exact ((hstep 0).reachable.trans (hstep 1).reachable).trans (hstep 2).reachable
        . exact (((hstep 0).reachable.trans (hstep 1).reachable).trans (hstep 2).reachable).trans (hstep 3).reachable
      intro i j;exact (h0 i).symm.trans (h0 j)
    intro x y hx hy;obtain ⟨p⟩:=hconn x y
    have hwalk:∀ (k:ℕ) {u w:M.V} (q:M.tG.Walk u w),q.length=k→ ∀ (hu:u≠b) (hw:w≠b),(M.tG.induce {z:M.V|z≠b}).Reachable ⟨u,hu⟩ ⟨w,hw⟩:=by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro u w q hlen hu hw
        cases q with
        | nil=>exact SimpleGraph.Reachable.refl _
        | @cons _ z _ huz q' =>
          by_cases hzb:z=b
          . subst z
            cases q' with
            | nil=>exact absurd rfl hw
            | @cons _ z2 _ hbz2 q'' =>
              have hlt2:q''.length < k:=by rw [SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_cons] at hlen;omega
              have hz2b:z2≠b:=(M.tG.ne_of_adj hbz2).symm;rcases huz.symm with ⟨d1,hs1,hd1⟩;rcases hbz2 with ⟨d2,hs2,hd2⟩;obtain ⟨i1,hi1⟩:=hdb_surj d1 hs1;obtain ⟨i2,hi2⟩:=hdb_surj d2 hs2
              have hu_eq:(⟨u,hu⟩:{z:M.V|z≠b})=⟨vb i1,(M.tG.ne_of_adj (hvb_spoke i1)).symm⟩ :=
                Subtype.ext (hd1.symm.trans (congrArg M.dst hi1.symm))
              have hz2_eq:(⟨z2,hz2b⟩:{z:M.V|z≠b})=⟨vb i2,(M.tG.ne_of_adj (hvb_spoke i2)).symm⟩ :=
                Subtype.ext (hd2.symm.trans (congrArg M.dst hi2.symm))
              exact (hu_eq▸hz2_eq▸hrim_reach i1 i2).trans (ih q''.length hlt2 q'' rfl hz2b hw)
          . exact (SimpleGraph.Adj.reachable (show (M.tG.induce {z:M.V|z≠b}).Adj ⟨u,hu⟩ ⟨z,hzb⟩ from huz)).trans
              (ih q'.length (by rw [SimpleGraph.Walk.length_cons] at hlen;omega) q' rfl hzb hw)
    exact hwalk p.length p rfl hx hy
  have hgc:∀ d₁ d₂:M.D,gD d₁→ gD d₂ →
      Relation.ReflTransGen gA (Quotient.mk (pS M.fN) d₁)
        (Quotient.mk (pS M.fN) d₂):=by
    intro d₁ d₂ hg1 hg2;obtain ⟨p⟩:=hcb (M.src d₁) (M.src d₂) hg1.1 hg2.1
    have hwalk:∀ {u w:{z:M.V|z≠b}} (q:(M.tG.induce {z:M.V|z≠b}).Walk u w)
        (x y:M.D),M.src x=u.1→ M.src y=w.1→ gD x→ gD y →
        Relation.ReflTransGen gA (Quotient.mk (pS M.fN) x)
          (Quotient.mk (pS M.fN) y):=by
      intro u w q;induction q with
      | nil =>
        rename_i u0
        intro x y hx hy hgx hgy;exact hgv x y (hx.trans hy.symm) (hx▸u0.2) hgx hgy
      | @cons u z w huz q' ih =>
        intro x y hx hy hgx hgy;rcases huz with ⟨e,he_s,he_d⟩;rcases hedge_good e (he_s.symm▸u.2) (he_d.symm▸z.2) with hge|hgre
        . have h1:=hgv x e (hx.trans he_s.symm) (hx▸u.2) hgx hge
          have hfe_eq:Quotient.mk (pS M.fN) e=Quotient.mk (pS M.fN) (M.fN e) :=
            Quotient.sound ⟨1,rfl⟩
          have h2:=ih (M.fN e) y ((M.sFN e).trans he_d) hy (hgood_fn e hge) hgy;exact h1.trans (hfe_eq▸h2)
        . have hfn_re:=hgood_fn (M.rev e) hgre
          have hrot_e_good:gD (M.rot e):=by rw [← fNr_rot];exact hfn_re
          have h1:=hgv x (M.rot e) (hx.trans ((M.sR e).trans he_s).symm) (hx▸u.2) hgx hrot_e_good
          have heq:Quotient.mk (pS M.fN) (M.rot e)=Quotient.mk (pS M.fN) (M.rev e) :=
            Quotient.sound ⟨-1,by
              rw [zpow_neg_one];apply M.fN.injective
              rw [show M.fN (M.fN⁻¹ (M.rot e))=M.rot e by
                rw [← Pma,mul_inv_cancel];rfl]
              exact (fNr_rot M e).symm⟩
          have h2:=ih (M.rev e) y he_d hy hgre hgy;exact h1.trans (heq▸h2)
    exact hwalk p d₁ d₂ rfl rfl hg1 hg2
  have hda0_good:gD da0:=by
    refine ⟨by rw [hda0];exact hab_ne.symm,fun h=>hab_nadj (h▸hva_spoke 0),?_⟩
    rw [dFN_ri M htri da0]
    have hri:M.rot⁻¹ da0=(M.rot ^ 4) da0:=by
      have h5:=hda_rot 4
      have h41:((4:Fin 5)+1:Fin 5)=0:=by decide
      rw [h41] at h5;apply M.rot.injective
      rw [show M.rot (M.rot⁻¹ da0)=da0 by rw [← Pma,mul_inv_cancel];rfl]
      exact h5.symm
    rw [hri];exact fun h=>hab_nadj (h▸hva_spoke 4)
  have hsh:∀ T:Finset M.V,S0⊆T→ T ⊂ Finset.univ.erase b →
      ∃ v∈Finset.univ.erase b,v∉T ∧∃ x∈T,∃ y∈T,M.tG.Adj x y∧M.tG.Adj x v∧M.tG.Adj y v:=by
    intro T hST hss;obtain ⟨w,hw_eb,hwT⟩:=Finset.exists_of_ssubset hss;have hwb:w≠b:=(FmE.mp hw_eb).1
    have hwa:w≠a:=fun h=>hwT (hST (by simp [S0,h]))
    obtain ⟨q⟩:=hcb w a hwb hab_ne.symm
    have hdw_ex:∃ dw:M.D,M.src dw=w∧gD dw:=by
      cases q with
      | nil=>exact absurd rfl hwa
      | @cons _ z _ hwz _ =>
        rcases hwz with ⟨e,he_s,he_d⟩;rcases hedge_good e (he_s.symm▸hwb) (he_d.symm▸z.2) with hge|hgre
        . exact ⟨e,he_s,hge⟩
        . exact ⟨M.rot e,(M.sR e).trans he_s,by rw [← fNr_rot];exact hgood_fn _ hgre⟩
    obtain ⟨dw,hdw_s,hdw_g⟩:=hdw_ex;let faceInT (d:M.D):Prop:=M.src d∈T∧M.dst d∈T∧M.dst (M.fN d)∈T
    have hface_same:∀ d:M.D,faceInT d→ faceInT (M.fN d):=by
      intro d hd;refine ⟨by rw [M.sFN];exact hd.2.1,hd.2.2,?_⟩
      have:=M.sFN (M.fN (M.fN d));rw [htri.2.2 d] at this;rw [← this];exact hd.1
    have hface_inv:∀ d₁ d₂,(pS M.fN).r d₁ d₂→ (faceInT d₁↔ faceInT d₂):=by
      intro d₁ d₂ hr;obtain ⟨k,rfl⟩:=(pSn M.fN d₁ d₂).mp hr
      have hpow:∀ m:ℕ,∀ x,faceInT x→ faceInT ((M.fN ^ m) x):=by
        intro m;induction m with
        | zero=>intro x hx;exact hx
        | succ m ih=>intro x hx;rw [pow_succ',Pma];exact hface_same _ (ih x hx)
      have hinv:∀ m:ℕ,∀ x,faceInT ((M.fN ^ m) x)→ faceInT x:=by
        intro m x hx
        have h3:M.fN ^ 3=1:=by ext y;show M.fN (M.fN (M.fN y))=y;exact htri.2.2 y
        have h2m:=hpow (2*m) ((M.fN ^ m) x) hx
        rw [← Pma,← pow_add,show 2*m+m=3*m by omega,pow_mul,h3,one_pow] at h2m
        exact h2m
      exact ⟨hpow k d₁,hinv k d₁⟩
    let qInT:Quotient (pS M.fN)→ Prop :=
      Quotient.lift faceInT (fun d₁ d₂ hr=>propext (hface_inv d₁ d₂ hr))
    have h0_in:qInT (Quotient.mk (pS M.fN) da0):=by
      refine ⟨hST (by simp [S0,hda0]),hST (by simp [S0,va]),?_⟩
      rw [dFN_ri M htri da0]
      have hri:M.rot⁻¹ da0=(M.rot ^ 4) da0:=by
        have h5:=hda_rot 4;have h41:((4:Fin 5)+1:Fin 5)=0:=by decide
        rw [h41] at h5;apply M.rot.injective
        rw [show M.rot (M.rot⁻¹ da0)=da0 by rw [← Pma,mul_inv_cancel];rfl];exact h5.symm
      rw [hri];exact hST (by simp [S0,va])
    have hw_out:¬ qInT (Quotient.mk (pS M.fN) dw):=fun h=>hwT (hdw_s▸h.1)
    have hreach:=hgc da0 dw hda0_good hdw_g
    have hex_cross:∃ f1 f2,gA f1 f2∧qInT f1∧¬ qInT f2:=by
      have hgen:∀ f1 f2,Relation.ReflTransGen gA f1 f2→ qInT f1→ ¬ qInT f2 →
          ∃ g1 g2,gA g1 g2∧qInT g1∧¬ qInT g2:=by
        intro f1 f2 hr;induction hr with
        | refl=>intro h1 h2;exact absurd h1 h2
        | @tail u z _ huz ih =>
          intro h1 h2
          by_cases hu:qInT u
          . exact ⟨u,z,huz,hu,h2⟩
          . exact ih h1 hu
      exact hgen _ _ hreach h0_in hw_out
    obtain ⟨f1,f2,⟨_,hgf2,⟨x,rfl,rfl⟩⟩,hx_in,hy_out⟩:=hex_cross;have hy_src:M.src (M.rev x)∈T:=hx_in.2.1
    have hy_dst:M.dst (M.rev x)∈T:=by simp [CM.dst,M.rI,hx_in.1]
    have hy_c:M.dst (M.fN (M.rev x))∉T:=fun hc=>hy_out ⟨hy_src,hy_dst,hc⟩
    have hy_c_neb:M.dst (M.fN (M.rev x))≠b:=hgf2.2.2;let u1:=M.src (M.rev x);let u2:=M.dst (M.rev x);let v:=M.dst (M.fN (M.rev x));have hu12:M.tG.Adj u1 u2:=M.aOD (M.rev x)
    have hu2v:M.tG.Adj u2 v:=by have:=M.aOD (M.fN (M.rev x));rwa [M.sFN] at this
    have hvu1:M.tG.Adj v u1:=by
      have h1:=M.aOD (M.fN (M.fN (M.rev x)));have hs:M.src (M.fN (M.fN (M.rev x)))=v:=M.sFN _
      have hd:M.dst (M.fN (M.fN (M.rev x)))=u1:=by
        have:=M.sFN (M.fN (M.fN (M.rev x)));rw [htri.2.2] at this;exact this.symm
      rwa [hs,hd] at h1
    exact ⟨v,FmE.mpr ⟨hy_c_neb,FmU v⟩,hy_c,u1,hy_src,u2,hy_dst,hu12,hvu1.symm,hu2v⟩
  have hshell:=cp4_sh M.tG S0 (Finset.univ.erase b) hS0_sub hsh
  have hcard_eb:(Finset.univ.erase b:Finset M.V).card=Fintype.card M.V - 1:=by rw [FcE (FmU b),FcU]
  rw [hcard_eb,hS0_card] at hshell
  have hsub7:Fintype.card M.V - 1 - 6=Fintype.card M.V - 7:=by omega
  rw [hsub7] at hshell
  calc Nat.card (Pr4 M.tG)
      ≤ Nat.card (P4O M.tG (Finset.univ.erase b)):=hdel_b
    _≤ Nat.card (P4O M.tG S0)*2 ^ (Fintype.card M.V - 7):=hshell
    _≤ 120*2 ^ (Fintype.card M.V - 7):=Nat.mul_le_mul_right _ hS0_p4
theorem sp4b :
    ∀ n:ℕ,4≤ n→ ∀ M:CM,isT M→ Fintype.card M.V=n →
      Nat.card (Pr4 M.tG)≤ sB n:=by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn4 M hT hVn
    by_cases h4:n=4
    . subst h4
      have hE:=nE_isT M hT;rw [hVn] at hE;have hle:=p4b4 M hVn hT.1 hE;rw [sB];simpa using hle
    . by_cases h5:n=5
      . subst h5
        have hE:=nE_isT M hT;rw [hVn] at hE;have hle:=p4b5 M hVn hT.1 hE;rw [sB];simpa using hle
      . have hn6:6≤ n:=by omega
        by_cases hsep:hST M
        ·
          obtain ⟨M0,M1,hT0,hT1,hVsum,hV0lt,hV1lt,hp4⟩:=sts M hT (by omega) hsep;have hb0:=ih (Fintype.card M0.V) (by omega) hT0.2.2.2.2 M0 hT0 rfl;have hb1:=ih (Fintype.card M1.V) (by omega) hT1.2.2.2.2 M1 hT1 rfl
          have hmul:Nat.card (Pr4 M.tG)*24≤ sB (Fintype.card M0.V)*sB (Fintype.card M1.V) :=
            le_trans hp4 (Nat.mul_le_mul hb0 hb1)
          have htar:=sBt hn6 hT0.2.2.2.2 hT1.2.2.2.2 (by omega);omega
        ·
          have hdeg4_all:∀ v:M.V,4≤ M.tG.degree v :=
            dg4_nst M hT (by omega) hsep
          by_cases h6:n=6
          . subst h6
            have hall4:∀ v:M.V,M.tG.degree v=4:=by
              have hsum:=SimpleGraph.sum_degrees_eq_twice_card_edges M.tG;have hE:=nE_isT M hT;rw [← M.nE_tGe hT.1,hE,hVn] at hsum;intro v
              by_contra hne4
              have hv5:5≤ M.tG.degree v:=by have:=hdeg4_all v;omega
              have hge : ∑ x:M.V,M.tG.degree x≥ 25:=by
                rw [← Finset.add_sum_erase _ _ (FmU v)]
                have hrest : ∑ x∈Finset.univ.erase v,M.tG.degree x ≥
                    ∑ _x∈Finset.univ.erase v,4:=Finset.sum_le_sum fun x _=>hdeg4_all x
                simp only [Finset.sum_const,smul_eq_mul,FcE (FmU v),FcU,hVn] at hrest
                omega
              omega
            have hle:=p4o M hVn hall4
            have hb6:sB 6=96:=by rw [sB];simp;norm_num
            omega
          . have hn7:7≤ n:=by omega
            by_cases hex4:∃ v:M.V,M.tG.degree v=4
            ·
              obtain ⟨v,hv4⟩:=hex4
              obtain ⟨M1,M2,hsph1,hconn1,htri1,hD1,hV1,hsph2,hconn2,htri2,hD2,hV2,hor_simp,hp4⟩ :=
                d4cb M hT (by omega) hsep hv4
              have hstep:=sBs hn7;rcases hor_simp with hs1|hs2
              . have hb1:=ih (n - 2) (by omega) (by omega) M1 ⟨hs1,hsph1,hconn1,htri1,by omega⟩ (by omega)
                have hb2:=p4_tri M2 hconn2 hD2 htri2;rw [hV2,hVn] at hb2;omega
              . have hb1:=p4_tri M1 hconn1 hD1 htri1
                rw [hV1,hVn] at hb1;have hb2:=ih (n - 2) (by omega) (by omega) M2 ⟨hs2,hsph2,hconn2,htri2,by omega⟩ (by omega);omega
            ·
              push Not at hex4
              have hdeg5:∀ v:M.V,5≤ M.tG.degree v:=fun v=>by
                have h1:=hdeg4_all v;have h2:=hex4 v;omega
              have hle:=md5b M hT (by omega) hdeg5;rw [hVn] at hle;exact le_trans hle (sB2 hn7)
end M85
namespace M85
open Classical OMA.S_mo_85105
local instance (M:CM):Fintype M.V:=M.fintypeV
local instance (M:CM):DecidableEq M.V:=M.decEqV
local instance (M:CM):Fintype M.D:=M.fintypeD
local instance (M:CM):DecidableEq M.D:=M.decEqD
lemma tP4sB {n:ℕ} (hn:6≤ n) :
    24*(jacobsthal (n - 3)+if Even n then 1 else 0)=sB n:=by
  have h3:=jac3 (n - 3)
  have hpow:(2:ℤ) ^ n=8*(2:ℤ) ^ (n - 3):=by
    have:n=(n - 3)+3:=by omega
    conv_lhs=>rw [this,pow_add]
    ring
  have hge64:64≤ 2 ^ n:=calc 64=2 ^ 6:=by norm_num
    _≤ 2 ^ n:=Nat.pow_le_pow_right (by norm_num) hn
  unfold sB
  have hnot5:¬ (n≤ 5):=by omega
  simp only [hnot5,↓reduceIte]
  by_cases hev:Even n
  . simp only [hev,↓reduceIte]
    have hodd:Odd (n - 3):=by rcases hev with ⟨k,hk⟩;exact ⟨k - 2,by omega⟩
    have hneg:(-1:ℤ) ^ (n - 3)=-1:=hodd.neg_one_pow;rw [hneg] at h3
    zify
    linarith
  . simp only [hev,↓reduceIte,add_zero]
    have hev3:Even (n - 3):=by rcases Nat.not_even_iff_odd.mp hev with ⟨k,hk⟩;exact ⟨k - 1,by omega⟩
    have hpos:(-1:ℤ) ^ (n - 3)=1:=hev3.neg_one_pow;rw [hpos] at h3
    zify [show 8≤ 2 ^ n by omega]
    linarith
lemma cqCL {n:ℕ} (hn:6≤ n) (G:SimpleGraph (Fin n)) (hG:admissible G) :
    Nat.card (Quotient (colorRel G))≤ jacobsthal (n - 3)+if Even n then 1 else 0:=by
  obtain ⟨_,⟨f,hf⟩,hGconn,hGedges,_⟩:=hG;have hvf:vD G f:=hf;let M:=dM G f hvf;have htoG:M.tG=G:=dM_tG G f hvf;have hsimp:M.iSim:=dM_sim G f hvf;have hsph:M.iSph:=dM_sph G f hvf;have hV:Fintype.card M.V=n:=Fintype.card_fin n;have hMconn:M.tG.Preconnected:=htoG▸hGconn.preconnected
  have hC:M.nC=1:=nC1_pc M hMconn (by omega)
  have hE:M.nE=3*Fintype.card M.V - 6:=by
    have h1:=M.nE_tGe hsimp
    have h2:M.tG.edgeFinset.card=G.edgeFinset.card:=by
      have:(dM G f hvf).tG=G:=htoG
      exact congrArg (fun H:SimpleGraph (Fin n)=>H.edgeFinset.card) this
    rw [h1,h2,← ncE_cE,hGedges,hV]
  have htri:M.aFT:=M.aFT_e hsimp hsph hC (by omega) hE;have hT:isT M:=⟨hsimp,hsph,hMconn,htri,by omega⟩
  have hp4_le:Nat.card (Pr4 G)≤ sB n:=by have h:=sp4b n (by omega) M hT hV;rwa [htoG] at h
  have hex_lift:∀ (c:{c // rainbow G c}) (σ : Equiv.Perm (Fin 3)),∃ φ : Fin n→ K4,∀ d:M.D,φ (M.src d)+φ (M.dst d) =
          f3K (σ (c.1 ⟨s(M.src d,M.dst d),htoG▸M.aOD d⟩)):=by
    intro c σ
    let w:M.D→ K4:=fun d =>
      f3K (σ (c.1 ⟨s(M.src d,M.dst d),htoG▸M.aOD d⟩))
    have hw:∀ d:M.D,w (M.rev d)=w d:=fun d =>
      congrArg (fun e=>f3K (σ (c.1 e))) (Subtype.ext (by
        change s(M.dst d,M.src (M.rev (M.rev d)))=s(M.src d,M.dst d)
        rw [M.rI,Sym2.eq_swap]))
    have hface:∀ d₀:M.D,∑ d∈M.fO d₀,w d=0:=by
      intro d₀
      haveI:Fintype M.D:=M.fintypeD
      let d₁:=M.fN d₀;let d₂:=M.fN d₁
      have hne01:d₀≠d₁:=fun h=>M.no_loop d₀ (by
        have h1:=congrArg M.src h;exact (M.sFN d₀).symm.trans h1.symm)
      have hne12:d₁≠d₂:=fun h=>M.no_loop d₁ (by
        have h1:=congrArg M.src h;exact (M.sFN d₁).symm.trans h1.symm)
      have hne20:d₂≠d₀:=fun h=>M.no_loop d₂ (by
        have h1:=congrArg M.src h;have h2:=M.sFN d₂
        rw [htri.2.2 d₀] at h2;exact h2.symm.trans h1.symm)
      have horb:M.fO d₀={d₀,d₁,d₂}:=by
        ext x;rw [M.mfO,pSn];simp only [FmI,FmS];constructor
        . rintro ⟨k,rfl⟩
          have h3:M.fN ^ 3=1:=by ext y;show M.fN (M.fN (M.fN y))=y;exact htri.2.2 y
          have hmod:(M.fN ^ k) d₀=(M.fN ^ (k % 3)) d₀:=by
            conv_lhs=>rw [← Nat.div_add_mod k 3,pow_add,pow_mul,h3,one_pow,one_mul]
          rw [hmod];have hlt:=Nat.mod_lt k (by omega:0 < 3)
          interval_cases (k % 3)
          . left;rfl
          . right;left;rfl
          . right;right;rfl
        . rintro (rfl|rfl|rfl)
          . exact ⟨0,rfl⟩
          . exact ⟨1,rfl⟩
          . exact ⟨2,rfl⟩
      rw [horb,Finset.sum_insert (by simp [hne01,hne20.symm]),Finset.sum_insert (by simp [hne12]),Finset.sum_singleton,← add_assoc]
      let u:Fin n:=M.src d₀;let v:Fin n:=M.dst d₀;let t:Fin n:=M.dst d₁;have hs1:M.src d₁=v:=M.sFN d₀;have hs2:M.src d₂=t:=M.sFN d₁
      have hd2:M.dst d₂=u:=by have h:=M.sFN d₂;rw [htri.2.2 d₀] at h;exact h.symm
      have huv:G.Adj u v:=htoG▸M.aOD d₀;have hvt:G.Adj v t:=htoG▸(hs1▸M.aOD d₁);have htu:G.Adj t u:=htoG▸(hs2▸hd2▸M.aOD d₂);have hrb:=c.2 u v t huv hvt htu;have hw0:w d₀=f3K (σ (c.1 ⟨s(u,v),huv⟩)):=rfl
      have hw1:w d₁=f3K (σ (c.1 ⟨s(v,t),hvt⟩)) :=
        congrArg (fun e=>f3K (σ (c.1 e))) (Subtype.ext (by change s(M.src d₁,M.dst d₁)=s(v,t);rw [hs1];rfl))
      have hw2:w d₂=f3K (σ (c.1 ⟨s(t,u),htu⟩)) :=
        congrArg (fun e=>f3K (σ (c.1 e))) (Subtype.ext (by change s(M.src d₂,M.dst d₂)=s(t,u);rw [hs2,hd2];rfl))
      rw [hw0,hw1,hw2]
      exact (f3rb _ _ _).mp
        ⟨σ.injective.ne hrb.1,σ.injective.ne hrb.2.1,σ.injective.ne hrb.2.2⟩
    exact M.tInt hsph w hw hface
  let lift0 (c:{c // rainbow G c}) (σ : Equiv.Perm (Fin 3)):Fin n→ K4 :=
    Classical.choose (hex_lift c σ)
  have hlift0:∀ c σ (d:M.D),lift0 c σ (M.src d)+lift0 c σ (M.dst d) =
        f3K (σ (c.1 ⟨s(M.src d,M.dst d),htoG▸M.aOD d⟩)) :=
    fun c σ=>Classical.choose_spec (hex_lift c σ)
  let Φ : Quotient (colorRel G)×Equiv.Perm (Fin 3)×K4→ Pr4 G:=fun ⟨q,σ,k⟩ =>
    ⟨fun v=>lift0 (Quotient.out q) σ v+k,fun u v huv hEq=>by
      have hadjM:M.tG.Adj u v:=htoG.symm▸huv;rcases hadjM with ⟨d,hdu,hdv⟩
      have hsum:(lift0 (Quotient.out q) σ u+k)+(lift0 (Quotient.out q) σ v+k)=0 :=
        (k4ez _ _).mpr hEq
      have hcancel:(lift0 (Quotient.out q) σ u+k)+(lift0 (Quotient.out q) σ v+k) =
          lift0 (Quotient.out q) σ u+lift0 (Quotient.out q) σ v:=by
        calc (lift0 (Quotient.out q) σ u+k)+(lift0 (Quotient.out q) σ v+k)
            = (lift0 (Quotient.out q) σ u+lift0 (Quotient.out q) σ v)+(k+k):=by abel
          _=lift0 (Quotient.out q) σ u+lift0 (Quotient.out q) σ v:=by rw [k4as,add_zero]
      rw [hcancel,← hdu,← hdv,hlift0] at hsum
      exact f3nz _ hsum⟩
  have hΦ_inj:Function.Injective Φ:=by
    rintro ⟨q₁,σ₁,k₁⟩ ⟨q₂,σ₂,k₂⟩ hEq
    have hfun:∀ v:Fin n,lift0 (Quotient.out q₁) σ₁ v+k₁=lift0 (Quotient.out q₂) σ₂ v+k₂ :=
      fun v=>congrArg (fun φ : Pr4 G=>φ.1 v) hEq
    have hedge_eq:∀ e:G.edgeSet,σ₁ ((Quotient.out q₁).1 e)=σ₂ ((Quotient.out q₂).1 e):=by
      rintro ⟨e,he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hadjM:M.tG.Adj u v:=htoG.symm▸he;rcases hadjM with ⟨d,rfl,rfl⟩
        have h1:lift0 (Quotient.out q₁) σ₁ (M.src d)+lift0 (Quotient.out q₁) σ₁ (M.dst d) =
            lift0 (Quotient.out q₂) σ₂ (M.src d)+lift0 (Quotient.out q₂) σ₂ (M.dst d):=by
          calc lift0 (Quotient.out q₁) σ₁ (M.src d)+lift0 (Quotient.out q₁) σ₁ (M.dst d)
              = (lift0 (Quotient.out q₁) σ₁ (M.src d)+k₁)+(lift0 (Quotient.out q₁) σ₁ (M.dst d)+k₁):=by
                have:(lift0 (Quotient.out q₁) σ₁ (M.src d)+k₁)+(lift0 (Quotient.out q₁) σ₁ (M.dst d)+k₁) =
                    (lift0 (Quotient.out q₁) σ₁ (M.src d)+lift0 (Quotient.out q₁) σ₁ (M.dst d))+(k₁+k₁):=by abel
                rw [this,k4as,add_zero]
            _=(lift0 (Quotient.out q₂) σ₂ (M.src d)+k₂)+(lift0 (Quotient.out q₂) σ₂ (M.dst d)+k₂):=by
                rw [hfun (M.src d),hfun (M.dst d)]
            _=lift0 (Quotient.out q₂) σ₂ (M.src d)+lift0 (Quotient.out q₂) σ₂ (M.dst d):=by
                have:(lift0 (Quotient.out q₂) σ₂ (M.src d)+k₂)+(lift0 (Quotient.out q₂) σ₂ (M.dst d)+k₂) =
                    (lift0 (Quotient.out q₂) σ₂ (M.src d)+lift0 (Quotient.out q₂) σ₂ (M.dst d))+(k₂+k₂):=by abel
                rw [this,k4as,add_zero]
        rw [hlift0,hlift0] at h1;exact f3in h1
    have hq:q₁=q₂:=by
      have hrel:(colorRel G).r (Quotient.out q₁) (Quotient.out q₂) :=
        ⟨σ₁.trans σ₂.symm,fun e=>by
          change σ₂.symm (σ₁ ((Quotient.out q₁).1 e))=(Quotient.out q₂).1 e
          rw [hedge_eq e,Equiv.symm_apply_apply]⟩
      calc q₁=Quotient.mk (colorRel G) (Quotient.out q₁):=(Quotient.out_eq q₁).symm
        _=Quotient.mk (colorRel G) (Quotient.out q₂):=Quotient.sound hrel
        _=q₂:=Quotient.out_eq q₂
    subst hq;have hDne:Nonempty M.D:=neD_pc M hMconn (by omega);obtain ⟨d₀⟩:=hDne;let d₁:=M.fN d₀;let d₂:=M.fN d₁;let u:Fin n:=M.src d₀;let v:Fin n:=M.dst d₀;let t:Fin n:=M.dst d₁;have hs1:M.src d₁=v:=M.sFN d₀;have hs2:M.src d₂=t:=M.sFN d₁
    have hd2:M.dst d₂=u:=by have h:=M.sFN d₂;rw [htri.2.2 d₀] at h;exact h.symm
    have huv:G.Adj u v:=htoG▸M.aOD d₀;have hvt:G.Adj v t:=htoG▸(hs1▸M.aOD d₁);have htu:G.Adj t u:=htoG▸(hs2▸hd2▸M.aOD d₂);have hrb:=(Quotient.out q₁).2 u v t huv hvt htu;let a0:Fin 3:=(Quotient.out q₁).1 ⟨s(u,v),huv⟩;let a1:Fin 3:=(Quotient.out q₁).1 ⟨s(v,t),hvt⟩;let a2:Fin 3:=(Quotient.out q₁).1 ⟨s(t,u),htu⟩
    have huniv3:({a0,a1,a2} : Finset (Fin 3))=Finset.univ:=by
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      rw [FcI (by simp only [FmI,FmS,not_or];exact ⟨hrb.1,hrb.2.2.symm⟩),FcI (by simp only [FmS];exact hrb.2.1),FcS,FcU,Fintype.card_fin]
    have hσ : σ₁=σ₂:=by
      refine Equiv.ext fun x=>?_
      have hx:x∈({a0,a1,a2} : Finset (Fin 3)):=huniv3.symm▸FmU x;simp only [FmI,FmS] at hx;rcases hx with rfl|rfl|rfl
      . exact hedge_eq ⟨s(u,v),huv⟩
      . exact hedge_eq ⟨s(v,t),hvt⟩
      . exact hedge_eq ⟨s(t,u),htu⟩
    subst hσ
    have hk:k₁=k₂:=by
      have hv0:=hfun ⟨0,by omega⟩
      exact add_left_cancel hv0
    subst hk;rfl
  have hcard_le:Nat.card (Quotient (colorRel G)×Equiv.Perm (Fin 3)×K4)≤ Nat.card (Pr4 G) :=
    Nat.card_le_card_of_injective Φ hΦ_inj
  rw [Nat.card_prod,Nat.card_prod,Nat.card_eq_fintype_card (α:=Equiv.Perm (Fin 3)),Nat.card_eq_fintype_card (α:=K4),Fintype.card_perm,Fintype.card_fin,card_K4_eq] at hcard_le
  have h24:Nat.factorial 3*4=24:=by decide
  rw [h24] at hcard_le;have htarget:=tP4sB hn;omega
theorem main_proof :
    (∀ n:ℕ,n < 3→ counts n=∅)∧IsGreatest (counts 3) 1 ∧IsGreatest (counts 4) 1∧counts 5=∅ ∧∀ n:ℕ,6≤ n→ IsGreatest (counts n)
      (jacobsthal (n - 3)+if Even n then 1 else 0) :=
  ⟨fun _ hn=>counts_lt_three hn,isGreatest_counts_three,isGreatest_counts_four,counts_five_empty,fun n hn=>⟨bw_mc hn,fun _ ⟨G,hG,hEq⟩=>hEq▸cqCL hn G hG⟩⟩
end M85
theorem OMA.solution:type_of% @OMA.S_mo_85105.main:=M85.main_proof

import OMAStatements.S_mo_378037
namespace OMA.P_mo_378037
open Matrix Polynomial
open scoped MatrixGroups
open OMA.S_mo_378037
abbrev M3 (K:Type):=Matrix (Fin 3) (Fin 3) K
private lemma ma {R:Type*} [Semiring R] {l m n p:Type*} [Fintype m] [Fintype n] (A:Matrix l m R) (B:Matrix m n R) (C:Matrix n p R):A*B * C=A*(B*C):=Matrix.mul_assoc A B C
private lemma fs3 {M:Type*} [AddCommMonoid M] (f:Fin 3 → M) : ∑ i:Fin 3,f i=f 0+f 1+f 2:=Fin.sum_univ_three f
private lemma srsc {R:Type*} [Ring R] {s:Set R} {x:R} (hx:x∈s):x∈Subring.closure s:=Subring.subset_closure hx
private lemma sgsc {G:Type*} [Group G] {s:Set G} {x:G} (hx:x∈s):x∈Subgroup.closure s:=Subgroup.subset_closure hx
private lemma uvm {M:Type*} [Monoid M] (a b:Mˣ):(↑(a*b):M) = ↑a * ↑b:=Units.val_mul a b
private lemma uvo {M:Type*} [Monoid M]:((1:Mˣ):M)=1:=Units.val_one
section PGammaLHelpers
variable {K:Type} [Field K]
lemma L126 (σ : RingAut K) (g:GL (Fin 3) K) :
    ((galGL σ g:GL (Fin 3) K):M3 K) =
      ((g:M3 K)).map ⇑σ := rfl
lemma L124 (σ : RingAut K) (g₁ g₂:GL (Fin 3) K) :
    galGL σ (g₁*g₂)=galGL σ g₁*galGL σ g₂:=map_mul _ _ _
lemma L127 (σ : RingAut K):galGL σ 1=1:=map_one _
lemma L123 (σ : RingAut K) (g:GL (Fin 3) K) :
    galGL σ g⁻¹=(galGL σ g)⁻¹ := map_inv _ _
lemma L115 (σ τ : RingAut K) (g:GL (Fin 3) K) :
    galGL (σ * τ) g=galGL σ (galGL τ g):=by
  ext i j;rfl
lemma L90 (g:GL (Fin 3) K):galGL (1:RingAut K) g=g:=by
  ext i j;rfl
lemma L131 (g₁ g₂:GL (Fin 3) K) (σ₁ σ₂:RingAut K) :
    elt g₁ σ₁*elt g₂ σ₂=elt (g₁*galGL σ₁ g₂) (σ₁ * σ₂):=by
  change (⟨ProjGenLinGroup.mk g₁,σ₁⟩:PGammaL K)*⟨ProjGenLinGroup.mk g₂,σ₂⟩=_
  ext
  · change ProjGenLinGroup.mk g₁*galPGL σ₁ (ProjGenLinGroup.mk g₂) =
      ProjGenLinGroup.mk (g₁*galGL σ₁ g₂)
    rfl
  · rfl
lemma L132:(1:PGammaL K)=elt 1 1:=rfl
lemma L134 (g:GL (Fin 3) K) (σ : RingAut K) :
    (elt g σ)⁻¹=elt (galGL σ⁻¹ g⁻¹) σ⁻¹ := by
  apply inv_eq_of_mul_eq_one_right;rw [L131,← L115,mul_inv_cancel,L90,mul_inv_cancel];rfl
lemma L112 (σ : RingAut K) (A B:M3 K) :
    (A*B).map ⇑σ = A.map ⇑σ * B.map ⇑σ := by
  ext i j;simp [mul_apply,map_sum,map_mul]
lemma L108 (σ : RingAut K) (A B:M3 K) :
    (A+B).map ⇑σ = A.map ⇑σ + B.map ⇑σ := by
  ext i j;simp
lemma L101 (σ : RingAut K) (c:K) (A:M3 K) :
    (c•A).map ⇑σ = σ c•A.map ⇑σ := by
  ext i j;simp
lemma L81 (σ : RingAut K) (c:K) :
    (scalar (Fin 3) c).map ⇑σ = scalar (Fin 3) (σ c):=by
  ext i j;by_cases h:i=j <;> simp [scalar_apply,h]
lemma L114 (σ : RingAut K) :
    (1:M3 K).map ⇑σ = 1:=by
  ext i j;by_cases h:i=j <;> simp [Matrix.one_apply,h]
lemma L75 (A:M3 K) :
    A.map ⇑(1:RingAut K)=A:=by
  ext i j;rfl
lemma L105 (σ τ : RingAut K) (A:M3 K) :
    (A.map ⇑τ).map ⇑σ = A.map ⇑(σ * τ):=by
  ext i j;rfl
lemma L107 (σ : RingAut K) (A:M3 K) (k:ℕ) :
    (A ^ k).map ⇑σ = (A.map ⇑σ) ^ k:=by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,pow_succ,L112,ih]
lemma L40 (c:K) (A:M3 K) :
    scalar (Fin 3) c*A=c•A:=by
  ext i j;simp [scalar_apply,mul_apply,Matrix.diagonal]
lemma L45 (A:M3 K) (c:K) :
    A*scalar (Fin 3) c=c•A:=by
  ext i j;simp [scalar_apply,mul_apply,Matrix.diagonal,mul_comm]
lemma L73 (c:K):(scalar (Fin 3) c).det=c ^ 3:=by
  simp [scalar_apply,Matrix.det_diagonal,pow_three]
lemma L60 (g:GL (Fin 3) K) :
    g∈Subgroup.center (GL (Fin 3) K) ↔
      ∃ c:Kˣ,(g:M3 K)=scalar (Fin 3) (c:K):=by
  constructor
  · intro hg
    have hcomm:∀ B:GL (Fin 3) K,(B:M3 K)*(g:M3 K) =
        (g:M3 K)*(B:M3 K):=by
      intro B;exact congrArg Units.val (Subgroup.mem_center_iff.mp hg B)
    have htrans:∀ i j:Fin 3,i≠j →
        Matrix.single i j (1:K)*(g:M3 K) =
        (g:M3 K)*Matrix.single i j (1:K):=by
      intro i j hij;let E:M3 K:=1+Matrix.single i j (1:K);let Einv:M3 K:=1 - Matrix.single i j (1:K)
      have hsq:Matrix.single i j (1:K)*Matrix.single i j (1:K)=0:=by
        ext a b
        fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
          simp_all [mul_apply,Matrix.single,fs3]
      have hEE:E*Einv=1:=by
        dsimp [E,Einv];rw [add_mul,mul_sub,mul_sub,one_mul,one_mul,mul_one,hsq];abel
      have hEE':Einv*E=1:=by
        dsimp [E,Einv];rw [sub_mul,mul_add,mul_add,one_mul,one_mul,mul_one,hsq];abel
      let B:GL (Fin 3) K:=⟨E,Einv,hEE,hEE'⟩;have hB:=hcomm B
      change (1+Matrix.single i j (1:K))*(g:M3 K) =
        (g:M3 K)*(1+Matrix.single i j (1:K)) at hB
      rw [add_mul,mul_add,one_mul,mul_one] at hB;exact add_left_cancel hB
    have hoff:∀ i j:Fin 3,i≠j → (g:M3 K) i j=0:=by
      intro i j hij;have h:=congrFun (congrFun (htrans j i hij.symm) j) j;simp [mul_apply,Matrix.single,hij] at h;exact h
    have hdiag:∀ i j:Fin 3,(g:M3 K) i i=(g:M3 K) j j:=by
      intro i j
      by_cases hij:i=j
      · subst hij;rfl
      · have h:=congrFun (congrFun (htrans i j hij) i) j
        simp [mul_apply,Matrix.single] at h;exact h.symm
    let c0:K:=(g:M3 K) 0 0
    have hgeq:(g:M3 K)=scalar (Fin 3) c0:=by
      ext i j
      by_cases hij:i=j
      · subst hij;simp [scalar_apply,c0,hdiag i 0]
      · simp [scalar_apply,hij,hoff i j hij]
    have hc0:c0≠0:=by
      intro h0
      have hd:(g:M3 K).det≠0 :=
        (isUnit_iff_isUnit_det _ |>.mp g.isUnit).ne_zero
      rw [hgeq,L73,h0,zero_pow (by decide)] at hd
      exact hd rfl
    exact ⟨Units.mk0 c0 hc0,hgeq⟩
  · rintro ⟨c,hc⟩
    rw [Subgroup.mem_center_iff];intro B;apply Units.ext
    change (B:M3 K)*(g:M3 K) =
      (g:M3 K)*(B:M3 K)
    rw [hc,L40,L45]
lemma L91 (g₁ g₂:GL (Fin 3) K) :
    ProjGenLinGroup.mk g₁=ProjGenLinGroup.mk g₂ ↔
      ∃ c:Kˣ,(g₁:M3 K)=(c:K)•(g₂:M3 K):=by
  change QuotientGroup.mk g₁=QuotientGroup.mk g₂↔_;rw [QuotientGroup.eq]
  have h1:g₁⁻¹*g₂∈Subgroup.center (GL (Fin 3) K)↔g₁*g₂⁻¹∈Subgroup.center (GL (Fin 3) K):=by
    constructor <;> intro h
    · have h2:=Subgroup.inv_mem _ h
      rw [_root_.mul_inv_rev,inv_inv] at h2;rw [Subgroup.mem_center_iff] at h2 ⊢;intro B;have hB:=h2 (g₂⁻¹*B * g₂)
      have hEq:g₂*(g₂⁻¹*g₁)*g₂⁻¹=g₁*g₂⁻¹ := by group
      rw [← hEq]
      calc B*(g₂*(g₂⁻¹*g₁)*g₂⁻¹)
          = g₂*((g₂⁻¹*B * g₂)*(g₂⁻¹*g₁))*g₂⁻¹ := by group
        _=g₂*((g₂⁻¹*g₁)*(g₂⁻¹*B * g₂))*g₂⁻¹ := by rw [hB]
        _=(g₂*(g₂⁻¹*g₁)*g₂⁻¹)*B:=by group
    · have h2:=Subgroup.inv_mem _ h
      rw [_root_.mul_inv_rev,inv_inv] at h2;rw [Subgroup.mem_center_iff] at h2 ⊢;intro B;have hB:=h2 (g₁*B * g₁⁻¹)
      have hEq:g₁⁻¹*(g₂*g₁⁻¹)*g₁=g₁⁻¹*g₂:=by group
      rw [← hEq]
      calc B*(g₁⁻¹*(g₂*g₁⁻¹)*g₁)
          = g₁⁻¹*((g₁*B * g₁⁻¹)*(g₂*g₁⁻¹))*g₁:=by group
        _=g₁⁻¹*((g₂*g₁⁻¹)*(g₁*B * g₁⁻¹))*g₁:=by rw [hB]
        _=(g₁⁻¹*(g₂*g₁⁻¹)*g₁)*B:=by group
  rw [h1,L60]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,?_⟩
    have hmul:((g₁*g₂⁻¹ : GL (Fin 3) K):M3 K)*(g₂:M3 K) =
        (g₁:M3 K):=by
      rw [← uvm,inv_mul_cancel_right]
    rw [← hmul,hc,L40]
  · rintro ⟨c,hc⟩
    refine ⟨c,?_⟩
    have hmul:((g₁*g₂⁻¹ : GL (Fin 3) K):M3 K) =
        (g₁:M3 K)*((g₂⁻¹ : GL (Fin 3) K):M3 K) :=
      uvm g₁ g₂⁻¹
    rw [hmul,hc,smul_mul_assoc,← uvm,mul_inv_cancel,uvo]
    ext i j;by_cases h:i=j <;> simp [scalar_apply,h]
lemma L118 (g₁ g₂:GL (Fin 3) K) (σ₁ σ₂:RingAut K) :
    elt g₁ σ₁=elt g₂ σ₂ ↔
      σ₁ = σ₂∧∃ c:Kˣ,(g₁:M3 K)=(c:K)•(g₂:M3 K):=by
  constructor
  · intro h
    have h2 : σ₁ = σ₂:=congrArg SemidirectProduct.right h;have h1:ProjGenLinGroup.mk g₁=ProjGenLinGroup.mk g₂:=congrArg SemidirectProduct.left h;exact ⟨h2,(L91 g₁ g₂).mp h1⟩
  · rintro ⟨rfl,hc⟩
    ext
    · exact (L91 g₁ g₂).mpr hc
    · rfl
lemma L100 (g₁ g₂:GL (Fin 3) K) (σ₁ σ₂:RingAut K) :
    elt g₁ σ₁*elt g₂ σ₂=elt g₂ σ₂*elt g₁ σ₁ ↔
      σ₁ * σ₂ = σ₂ * σ₁∧∃ c:Kˣ,
        (g₁:M3 K)*(g₂:M3 K).map ⇑σ₁ =
          (c:K)•((g₂:M3 K)*(g₁:M3 K).map ⇑σ₂):=by
  rw [L131,L131,L118];rfl
lemma L83 (x:PGammaL K):∃ g:GL (Fin 3) K,x=elt g x.right:=by
  obtain ⟨g,hg⟩:=QuotientGroup.mk_surjective x.left
  refine ⟨g,?_⟩
  ext
  · exact hg.symm
  · rfl
lemma L130 (g:GL (Fin 3) K) (σ : RingAut K) (k:ℕ) :
    (elt g σ) ^ k=elt (((List.range k).map fun i => galGL (σ ^ i) g).prod) (σ ^ k):=by
  induction k with
  | zero => simp [L132]
  | succ k ih =>
    rw [pow_succ,ih,L131,List.range_succ,List.map_append,List.prod_append,
      List.map_singleton,List.prod_singleton,pow_succ]
lemma L111 (g:GL (Fin 3) K) (σ : RingAut K) (k:ℕ) :
    ((((List.range k).map fun i => galGL (σ ^ i) g).prod:GL (Fin 3) K):M3 K) =
      ((List.range k).map fun i => (g:M3 K).map ⇑(σ ^ i)).prod:=by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,
      List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,
      uvm,ih,L126]
lemma L95 (g:GL (Fin 3) K) (σ : RingAut K) :
    (elt g σ) ^ (orderOf σ) =
      elt (((List.range (orderOf σ)).map fun i => galGL (σ ^ i) g).prod) 1:=by
  rw [L130,pow_orderOf_eq_one]
def L129 (c:Kˣ):GL (Fin 3) K :=
  GeneralLinearGroup.mkOfDetNeZero (scalar (Fin 3) (c:K)) (by
    rw [L73]
    exact pow_ne_zero 3 c.ne_zero)
lemma L102 (c:Kˣ) :
    (L129 c:M3 K)=scalar (Fin 3) (c:K):=rfl
lemma L31 (A:M3 K) (h:A.det≠0) :
    ((GeneralLinearGroup.mkOfDetNeZero A h:GL (Fin 3) K):M3 K)=A:=rfl
end PGammaLHelpers
section FiniteFieldGalois
variable {K:Type} [Field K] [Finite K]
lemma L85 (F:Subfield K) (p:ℕ) [CharP K p]:CharP F p:=by
  refine ⟨fun n => ?_⟩
  have h:((n:F):K)=(n:K):=map_natCast F.subtype n;rw [← Subtype.coe_inj,ZeroMemClass.coe_zero,h];exact CharP.cast_eq_zero_iff K p n
lemma L20 (σ : RingAut K) (k:ℕ) (x:K) :
    (σ ^ (k+1)) x = σ ((σ ^ k) x):=by
  rw [pow_succ'];rfl
lemma L6 (σ : RingAut K) (k:ℕ) (x:K) :
    (σ ^ (k+1)) x=(σ ^ k) (σ x):=by
  rw [pow_succ];rfl
noncomputable def L103 (F:Subfield K):RingAut K:=by
  let _:Fintype K:=Fintype.ofFinite K;let _:Fintype F:=Fintype.ofFinite F;let p:=ringChar K;have _:Fact p.Prime:=⟨CharP.char_is_prime K p⟩;have _:CharP F p:=L85 F p
  have hcard:∃ d:ℕ,0 < d∧Fintype.card F=p ^ d:=by
    obtain ⟨d,hcd⟩:=FiniteField.card F p;exact ⟨d,PNat.pos d,hcd.2⟩
  let d:=Classical.choose hcard;let f:K →+* K:=(frobenius K p) ^ d;have hbij:Function.Bijective f:=⟨f.injective,Finite.injective_iff_surjective.mp f.injective⟩;exact RingEquiv.ofBijective f hbij
lemma L46 (p:ℕ) [Fact p.Prime] [CharP K p] (d:ℕ) (x:K) :
    ((frobenius K p) ^ d) x=x ^ (p ^ d):=by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'];change frobenius K p (((frobenius K p) ^ k) x)=x ^ (p ^ (k+1));rw [ih,frobenius_def,← pow_mul,← pow_succ]
lemma L48 (F:Subfield K) (x:K) :
    L103 F x=x ^ Nat.card F:=by
  let _:Fintype K:=Fintype.ofFinite K;let _:Fintype F:=Fintype.ofFinite F;dsimp only [L103]
  set p:=ringChar K
  have _:Fact p.Prime:=⟨CharP.char_is_prime K p⟩;have _:CharP F p:=L85 F p
  have hcard:∃ d:ℕ,0 < d∧Fintype.card F=p ^ d:=by
    obtain ⟨d,hcd⟩:=FiniteField.card F p;exact ⟨d,PNat.pos d,hcd.2⟩
  set d:=Classical.choose hcard
  have hd:Fintype.card F=p ^ d:=(Classical.choose_spec hcard).2;change ((frobenius K p) ^ d) x=x ^ Nat.card F;rw [Nat.card_eq_fintype_card,hd];exact L46 p d x
lemma L38 (F:Subfield K) (σ : RingAut K)
    (hσ : ∀ x:K,σ x=x ^ Nat.card F) : σ = L103 F:=by
  ext x;rw [hσ,L48]
lemma L9 (F:Subfield K) (x:K) :
    L103 F x=x↔x∈F:=by
  classical
  let _:Fintype K:=Fintype.ofFinite K;let _:Fintype F:=Fintype.ofFinite F;rw [L48,Nat.card_eq_fintype_card]
  constructor
  · intro hx
    let P:Polynomial K:=Polynomial.X ^ Fintype.card F - Polynomial.X;have hgt:1 < Fintype.card F:=Fintype.one_lt_card
    have hPne:P≠0:=by
      intro h0
      have hc:P.coeff (Fintype.card F)=0:=by rw [h0];simp
      simp only [P,Polynomial.coeff_sub,Polynomial.coeff_X_pow_self,Polynomial.coeff_X,
        if_neg hgt.ne,sub_zero] at hc
      exact one_ne_zero hc
    have hroot:∀ y:F,(y:K)∈P.roots:=by
      intro y
      rw [Polynomial.mem_roots hPne,Polynomial.IsRoot,Polynomial.eval_sub,
        Polynomial.eval_pow,Polynomial.eval_X,sub_eq_zero]
      have hy:=FiniteField.pow_card y
      have hy':=congrArg (fun a:F => (a:K)) hy
      simpa using hy'
    let S:Finset K:=Finset.univ.image (fun y:F => (y:K))
    have hScard:S.card=Fintype.card F:=by
      rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_univ]
    have hSsub:S.val⊆P.roots:=by
      intro a ha;rw [Finset.mem_val,Finset.mem_image] at ha
      rcases ha with ⟨y,_,rfl⟩
      exact hroot y
    have hPdeg:P.natDegree ≤ Fintype.card F:=by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · exact Polynomial.natDegree_X_pow_le _
      · exact le_trans Polynomial.natDegree_X_le hgt.le
    have hcard_le:P.roots.card ≤ Fintype.card F:=le_trans (Polynomial.card_roots' P) hPdeg;have hval_le:S.val ≤ P.roots:=(Multiset.le_iff_subset S.nodup).mpr hSsub
    have hEq:S.val=P.roots:=Multiset.eq_of_le_of_card_le hval_le (by rw [Finset.card_def] at hScard;omega)
    have hx_root:x∈P.roots:=by
      rw [Polynomial.mem_roots hPne,Polynomial.IsRoot,Polynomial.eval_sub,
        Polynomial.eval_pow,Polynomial.eval_X,sub_eq_zero]
      exact hx
    rw [← hEq,Finset.mem_val,Finset.mem_image] at hx_root
    rcases hx_root with ⟨y,_,rfl⟩
    exact y.2
  · intro hx
    have hy:=congrArg (fun a:F => (a:K)) (FiniteField.pow_card (⟨x,hx⟩:F))
    simpa using hy
lemma L23 (F:Subfield K) (k:ℕ) (x:K) :
    ((L103 F) ^ k) x=x ^ ((Nat.card F) ^ k):=by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [L20,ih,L48,← pow_mul,← pow_succ]
lemma L28 (F:Subfield K) :
    Nat.card K=(Nat.card F) ^ Module.finrank F K:=by
  let _:Fintype K:=Fintype.ofFinite K;let _:Fintype F:=Fintype.ofFinite F;rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card];exact Module.card_eq_pow_finrank (K:=F) (V:=K)
lemma L30 (F:Subfield K) :
    orderOf (L103 F)=Module.finrank F K:=by
  classical
  let _:Fintype K:=Fintype.ofFinite K;let _:Fintype F:=Fintype.ofFinite F
  set r:=Module.finrank F K
  have hrpos:0 < r:=Module.finrank_pos
  have hpow:(L103 F) ^ r=1:=by
    ext x
    rw [L23,← L28 F,Nat.card_eq_fintype_card];exact FiniteField.pow_card x
  apply orderOf_eq_of_pow_and_pow_div_prime hrpos hpow;intro q hq hqr heq;have hlt:r / q < r:=Nat.div_lt_self hrpos hq.one_lt
  have hF1:1 < Nat.card F:=by rw [Nat.card_eq_fintype_card];exact Fintype.one_lt_card
  have hcard_lt:(Nat.card F) ^ (r / q) < Nat.card K:=by
    rw [L28 F];exact Nat.pow_lt_pow_right hF1 hlt
  let m:=(Nat.card F) ^ (r / q);have hmgt:1 < m:=one_lt_pow₀ hF1 (Nat.div_pos (Nat.le_of_dvd hrpos hqr) hq.pos).ne';let P:Polynomial K:=Polynomial.X ^ m - Polynomial.X
  have hPne:P≠0:=by
    intro h0
    have hc:P.coeff m=0:=by rw [h0];simp
    simp only [P,Polynomial.coeff_sub,Polynomial.coeff_X_pow_self,Polynomial.coeff_X,
      if_neg hmgt.ne,sub_zero] at hc
    exact one_ne_zero hc
  have hall:(Finset.univ:Finset K).val⊆P.roots:=by
    intro x _
    rw [Polynomial.mem_roots hPne,Polynomial.IsRoot,Polynomial.eval_sub,
      Polynomial.eval_pow,Polynomial.eval_X,sub_eq_zero]
    have hx:=congrFun (congrArg DFunLike.coe heq) x
    simpa [m,L23] using hx
  have hle:Fintype.card K ≤ P.roots.card:=by
    simpa using Multiset.card_le_card ((Multiset.le_iff_subset Finset.univ.nodup).mpr hall)
  have hPdeg:P.natDegree ≤ m:=by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact Polynomial.natDegree_X_pow_le _
    · exact le_trans Polynomial.natDegree_X_le hmgt.le
  have hdeg:P.roots.card ≤ m:=le_trans (Polynomial.card_roots' P) hPdeg;have hKeq:Nat.card K=Fintype.card K:=Nat.card_eq_fintype_card;omega
lemma L5 (F:Subfield K) (τ : RingAut K)
    (hfix:∀ x∈F,τ x=x) :
    ∃ k < orderOf (L103 F),τ = (L103 F) ^ k:=by
  classical
  let _:Fintype K:=Fintype.ofFinite K;let _:Fintype F:=Fintype.ofFinite F
  set σ := L103 F
  set r:=Module.finrank F K
  have hord:orderOf σ = r:=L30 F;obtain ⟨αU,hαU⟩:=IsCyclic.exists_generator (α := Kˣ)
  let α : K:=(αU:K)
  have hmin_ne:minpoly F α≠0:=minpoly.ne_zero (Algebra.IsIntegral.isIntegral α);let P:Polynomial K:=(minpoly F α).map F.subtype
  have hPne:P≠0:=by
    intro h0
    exact hmin_ne ((Polynomial.map_injective F.subtype F.subtype_injective) (by simpa [P] using h0))
  have hPdeg:P.natDegree ≤ r:=by
    rw [Polynomial.natDegree_map_eq_of_injective F.subtype_injective];have h1:=IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R:=F) α)
    have h2:Module.finrank F (IntermediateField.adjoin F ({α} : Set K)) ≤ Module.finrank F K :=
      Submodule.finrank_le (IntermediateField.adjoin F ({α} : Set K)).toSubmodule
    omega
  have hmap_root:∀ (ρ : RingAut K),(∀ x∈F,ρ x=x) → ρ α∈P.roots:=by
    intro ρ hρ
    rw [Polynomial.mem_roots hPne,Polynomial.IsRoot]
    have hcomp : ρ.toRingHom.comp F.subtype=F.subtype:=by
      ext a;exact hρ a.1 a.2
    have h1:Polynomial.aeval α (minpoly F α)=0:=minpoly.aeval F α
    have h2:Polynomial.eval (ρ α) P = ρ (Polynomial.eval α P):=by
      dsimp [P];rw [Polynomial.eval_map,Polynomial.eval_map]
      conv_lhs => rw [← hcomp]
      exact (Polynomial.hom_eval₂ (minpoly F α) F.subtype ρ.toRingHom α).symm
    rw [h2]
    have h3:Polynomial.eval α P=0:=by
      dsimp [P];rw [Polynomial.eval_map];exact h1
    rw [h3,map_zero]
  have hσ_fix:∀ (i:ℕ) (x:K),x∈F → (σ ^ i) x=x:=by
    intro i;induction i with
    | zero => intro x _;simp
    | succ i ih =>
      intro x hx;rw [L20,ih x hx];exact (L9 F x).mpr hx
  have hdet_by_α : ∀ (ρ₁ ρ₂:RingAut K),ρ₁ α = ρ₂ α → ρ₁ = ρ₂:=by
    intro ρ₁ ρ₂ hαeq
    ext x
    by_cases hx:x=0
    · subst hx;simp
    · obtain ⟨k,hk⟩:=hαU (Units.mk0 x hx)
      have hxk:(α : K) ^ k=x:=by
        have h1:=congrArg Units.val hk
        simpa [α] using h1
      rw [← hxk,map_zpow₀,map_zpow₀,hαeq]
  let S:Finset K:=Finset.univ.image (fun i:Fin r => (σ ^ i.1) α)
  have hS_inj:Function.Injective (fun i:Fin r => (σ ^ i.1) α):=by
    intro i j hij;have heq : σ ^ i.1 = σ ^ j.1:=hdet_by_α _ _ hij;have hmod:=pow_eq_pow_iff_modEq.mp heq;rw [hord] at hmod
    exact Fin.ext (by rw [Nat.ModEq,Nat.mod_eq_of_lt i.2,Nat.mod_eq_of_lt j.2] at hmod;exact hmod)
  have hScard:S.card=r:=by
    rw [Finset.card_image_of_injective _ hS_inj,Finset.card_univ,Fintype.card_fin]
  have hSsub:S.val⊆P.roots:=by
    intro a ha;rw [Finset.mem_val,Finset.mem_image] at ha
    rcases ha with ⟨i,_,rfl⟩
    exact hmap_root (σ ^ i.1) (hσ_fix i.1)
  have hEq:S.val=P.roots:=Multiset.eq_of_le_of_card_le
    ((Multiset.le_iff_subset S.nodup).mpr hSsub)
    (by have:=le_trans (Polynomial.card_roots' P) hPdeg;rw [Finset.card_def] at hScard;omega)
  have hτα : τ α∈S:=by
    have:=hmap_root τ hfix
    rwa [← hEq,Finset.mem_val] at this
  rw [Finset.mem_image] at hτα
  rcases hτα with ⟨i,_,hi⟩
  exact ⟨i.1,by rw [hord];exact i.2,hdet_by_α _ _ hi.symm⟩
lemma L18 (τ : RingAut K) :
    ∃ k < orderOf (L103 (⊥ : Subfield K)),τ = (L103 (⊥ : Subfield K)) ^ k:=by
  refine L5 (⊥ : Subfield K) τ ?_
  intro x hx
  let fixSub:Subfield K :=
    { carrier := {y:K | τ y=y}
      mul_mem':=fun {a b} ha hb => by change τ (a*b)=a*b;rw [map_mul,ha,hb]
      one_mem':=map_one τ
      add_mem':=fun {a b} ha hb => by change τ (a+b)=a+b;rw [map_add,ha,hb]
      zero_mem':=map_zero τ
      neg_mem':=fun {a} ha => by change τ (-a) = -a;rw [map_neg,ha]
      inv_mem':=fun {a} ha => by change τ a⁻¹=a⁻¹;rw [map_inv₀,ha] }
  exact (bot_le:(⊥ : Subfield K) ≤ fixSub) hx
lemma L99 (σ τ : RingAut K) : σ * τ = τ * σ := by
  obtain ⟨a,_,rfl⟩:=L18 σ;obtain ⟨b,_,rfl⟩:=L18 τ;rw [← pow_add,← pow_add,add_comm]
lemma L79:Finite (RingAut K):=by
  refine Finite.of_surjective
    (fun i:Fin (orderOf (L103 (⊥ : Subfield K))) => (L103 (⊥ : Subfield K)) ^ i.1) ?_
  intro τ
  obtain ⟨k,hk,rfl⟩:=L18 τ;exact ⟨⟨k,hk⟩,rfl⟩
def L89 (H:Subgroup (RingAut K)):Subfield K where
  carrier := {x:K | ∀ τ∈H,τ x=x}
  mul_mem':=fun {a b} ha hb τ hτ => by rw [map_mul,ha τ hτ,hb τ hτ]
  one_mem':=fun τ _ => map_one τ
  add_mem':=fun {a b} ha hb τ hτ => by rw [map_add,ha τ hτ,hb τ hτ]
  zero_mem':=fun τ _ => map_zero τ
  neg_mem':=fun {a} ha τ hτ => by rw [map_neg,ha τ hτ]
  inv_mem':=fun {a} ha τ hτ => by rw [map_inv₀,ha τ hτ]
lemma L0 (H:Subgroup (RingAut K)) :
    H=Subgroup.zpowers (L103 (L89 H)):=by
  classical
  let _:Fintype K:=Fintype.ofFinite K;have _:Finite (RingAut K):=L79
  set F:=L89 H
  let _:Fintype F:=Fintype.ofFinite F
  set σ := L103 F
  set r:=Module.finrank F K
  have hord:orderOf σ = r:=L30 F
  have hle_zpow:H ≤ Subgroup.zpowers σ := by
    intro τ hτ
    obtain ⟨k,_,rfl⟩:=L5 F τ (fun x hx => hx τ hτ)
    exact ⟨(k:ℤ),zpow_natCast σ k⟩
  have hcyc:∃ d:ℕ,0 < d∧d ∣ r∧H=Subgroup.zpowers (σ ^ d):=by
    let _:Fintype H:=Fintype.ofFinite H;let _:Fintype (Subgroup.zpowers σ):=Fintype.ofFinite _
    have hord_zpow:Nat.card (Subgroup.zpowers σ)=r:=by
      rw [Nat.card_zpowers,hord]
    have hH_dvd:Nat.card H ∣ r:=by
      rw [← hord_zpow];exact Subgroup.card_dvd_of_le hle_zpow
    set m:=Nat.card H
    have hm_pos:0 < m:=by dsimp [m];rw [Nat.card_eq_fintype_card];exact Fintype.card_pos
    set d:=r / m
    have hd_pos:0 < d:=Nat.div_pos (Nat.le_of_dvd Module.finrank_pos hH_dvd) hm_pos;have hdm:d*m=r:=Nat.div_mul_cancel hH_dvd;have hd_dvd:d ∣ r:=⟨m,hdm.symm⟩
    have hH_le_d:H ≤ Subgroup.zpowers (σ ^ d):=by
      intro τ hτ
      obtain ⟨z,hz⟩:=hle_zpow hτ
      have hpow_m : τ ^ m=1:=by
        have h1:(⟨τ,hτ⟩:H) ^ Fintype.card H=1:=pow_card_eq_one;rw [← Nat.card_eq_fintype_card] at h1;exact congrArg Subtype.val h1
      change σ ^ z = τ at hz;rw [← hz,← zpow_natCast,← _root_.zpow_mul] at hpow_m
      have hdvd_z:(r:ℤ) ∣ z*m:=by
        rw [← hord];exact orderOf_dvd_iff_zpow_eq_one.mpr hpow_m
      have hdvd_d:(d:ℤ) ∣ z:=by
        have hdmZ:(r:ℤ)=(d:ℤ)*(m:ℤ):=by exact_mod_cast hdm.symm
        rw [hdmZ] at hdvd_z;exact (Int.mul_dvd_mul_iff_right (Int.natCast_ne_zero.mpr hm_pos.ne')).mp hdvd_z
      obtain ⟨q,rfl⟩:=hdvd_d
      refine ⟨q,?_⟩
      change (σ ^ d) ^ q = τ;rw [← zpow_natCast,← _root_.zpow_mul];exact hz
    have hord_d:orderOf (σ ^ d)=m:=by
      rw [orderOf_pow,hord,Nat.gcd_eq_right hd_dvd];exact Nat.div_eq_of_eq_mul_right hd_pos hdm.symm
    have hH_eq_d:H=Subgroup.zpowers (σ ^ d):=by
      let _:Fintype (Subgroup.zpowers (σ ^ d)):=Fintype.ofFinite _
      have hcard_d:Fintype.card (Subgroup.zpowers (σ ^ d))=Fintype.card H:=by
        rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_zpowers,hord_d]
      have hincl:Function.Bijective (Subgroup.inclusion hH_le_d) :=
        (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨Subgroup.inclusion_injective hH_le_d,hcard_d.symm⟩
      ext τ
      refine ⟨fun hτ => hH_le_d hτ,fun hτ => ?_⟩
      obtain ⟨⟨τ',hτ'⟩,heq⟩:=hincl.2 ⟨τ,hτ⟩;have hEq : τ' = τ := congrArg Subtype.val heq;rwa [← hEq]
    exact ⟨d,hd_pos,hd_dvd,hH_eq_d⟩
  obtain ⟨d,hd_pos,hd_dvd,hH_eq_d⟩:=hcyc
  have hfix:∀ x:K,(σ ^ d) x=x↔x∈F:=by
    intro x;constructor
    · intro hx τ hτ
      rw [hH_eq_d] at hτ;obtain ⟨z,rfl⟩:=hτ
      have hfix_nat:∀ n:ℕ,((σ ^ d) ^ n) x=x:=by
        intro n;induction n with
        | zero => simp
        | succ n ih => rw [L20,ih,hx]
      rcases Int.eq_nat_or_neg z with ⟨n,rfl | rfl⟩
      · simpa using hfix_nat n
      · change ((σ ^ d) ^ (- (n:ℤ))) x=x
        rw [_root_.zpow_neg,zpow_natCast];exact (((σ ^ d) ^ n).symm_apply_eq).mpr (hfix_nat n).symm
    · intro hx
      have hmem : σ ^ d∈H:=by rw [hH_eq_d];exact Subgroup.mem_zpowers _
      exact hx (σ ^ d) hmem
  have hd1:d=1:=by
    by_contra hne
    have hd_ge2:2 ≤ d:=by omega
    have hF1:1 < Nat.card F:=by rw [Nat.card_eq_fintype_card];exact Fintype.one_lt_card
    have hdvd_pow:Nat.card F ^ d - 1 ∣ Nat.card K - 1:=by
      have hKeq:=L28 F;obtain ⟨k,hk⟩:=hd_dvd
      rw [hKeq,show Module.finrank F K=r from rfl,hk,pow_mul]
      have hsub_dvd:∀ (a n:ℕ),1 ≤ a → a - 1 ∣ a ^ n - 1:=by
        intro a n ha
        induction n with
        | zero => simp
        | succ n ih =>
          have han:1 ≤ a ^ n:=Nat.one_le_pow n a ha
          have heq:a ^ (n+1) - 1=a*(a ^ n - 1)+(a - 1):=by
            have han1:1 ≤ a ^ (n+1):=Nat.one_le_pow (n+1) a ha
            zify [han,ha,han1];ring
          rw [heq];exact dvd_add (dvd_mul_of_dvd_right ih a) (dvd_refl _)
      exact hsub_dvd _ k (Nat.one_le_pow d _ (by omega))
    have hpos_m:0 < Nat.card F ^ d - 1:=by
      have:1 < Nat.card F ^ d:=one_lt_pow₀ hF1 hd_pos.ne'
      omega
    obtain ⟨g,hg⟩:=IsCyclic.exists_generator (α := Kˣ)
    have hord_g:orderOf g=Nat.card K - 1:=by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg,Nat.card_eq_fintype_card,
        Fintype.card_units,Nat.card_eq_fintype_card]
    obtain ⟨t,ht⟩:=hdvd_pow;let u:Kˣ := g ^ t
    have hu:orderOf u=Nat.card F ^ d - 1:=by
      rw [orderOf_pow,hord_g,ht]
      have htpos:0 < t:=by
        by_contra ht0;simp only [not_lt,Nat.le_zero] at ht0
        rw [ht0,mul_zero] at ht
        have:1 < Nat.card K:=by rw [Nat.card_eq_fintype_card];exact Fintype.one_lt_card
        omega
      rw [Nat.gcd_eq_right ⟨Nat.card F ^ d - 1,mul_comm _ _⟩];exact Nat.mul_div_cancel _ htpos
    have hfix_u:(σ ^ d) (u:K)=(u:K):=by
      rw [L23]
      have h1:u ^ (Nat.card F ^ d - 1)=1:=by rw [← hu];exact pow_orderOf_eq_one u
      have h2:(u:K) ^ (Nat.card F ^ d - 1)=1:=by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
      have hge1:1 ≤ Nat.card F ^ d:=by omega
      calc (u:K) ^ (Nat.card F ^ d)
          = (u:K) ^ (Nat.card F ^ d - 1+1):=by rw [Nat.sub_add_cancel hge1]
        _=(u:K) ^ (Nat.card F ^ d - 1)*(u:K):=pow_succ _ _
        _=(u:K):=by rw [h2,one_mul]
    have huF:(u:K)∈F:=(hfix (u:K)).mp hfix_u
    have hu_pow_F:u ^ (Nat.card F - 1)=1:=by
      apply Units.ext
      have hF_u:(⟨(u:K),huF⟩:F)≠0:=fun h0 => u.ne_zero (congrArg Subtype.val h0)
      have h1:=FiniteField.pow_card_sub_one_eq_one (⟨(u:K),huF⟩:F) hF_u
      have h2:=congrArg (fun a:F => (a:K)) h1
      rw [Nat.card_eq_fintype_card]
      simpa using h2
    have hord_le:orderOf u ≤ Nat.card F - 1 :=
      Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hu_pow_F)
    rw [hu] at hord_le
    have hgt:Nat.card F < Nat.card F ^ d:=by
      calc Nat.card F=Nat.card F ^ 1:=(pow_one _).symm
        _ < Nat.card F ^ d:=Nat.pow_lt_pow_right hF1 (by omega)
    omega
  rw [hH_eq_d,hd1,pow_one]
noncomputable def L121 (F:Subfield K) (x:K):K :=
  ∏ i∈Finset.range (orderOf (L103 F)),((L103 F) ^ i) x
lemma L67 (F:Subfield K) (x:K) :
    L121 F x=x ^ (∑ i∈Finset.range (orderOf (L103 F)),(Nat.card F) ^ i):=by
  unfold L121
  have h1:∀ i,((L103 F) ^ i) x=x ^ ((Nat.card F) ^ i):=fun i =>
    L23 F i x
  simp_rw [h1]
  rw [Finset.prod_pow_eq_pow_sum]
lemma L92 (F:Subfield K) (x y:K) :
    L121 F (x*y)=L121 F x*L121 F y:=by
  simp [L121,Finset.prod_mul_distrib]
lemma L94 (F:Subfield K):L121 F 1=1:=by
  simp [L121]
lemma L33 (F:Subfield K) (x:K) :
    L121 F (L103 F x)=L121 F x:=by
  set σ := L103 F
  set r:=orderOf σ
  unfold L121
  have h1:∀ i,(σ ^ i) (σ x)=(σ ^ (i+1)) x:=fun i => (L6 σ i x).symm
  change ∏ i∈Finset.range r,(σ ^ i) (σ x) = ∏ i∈Finset.range r,(σ ^ i) x
  simp_rw [h1]
  have hr_eq : ∏ i∈Finset.range (r+1),(σ ^ i) x =
      (∏ i∈Finset.range r,(σ ^ (i+1)) x)*(σ ^ 0) x:=Finset.prod_range_succ' _ r
  have hr_eq2 : ∏ i∈Finset.range (r+1),(σ ^ i) x =
      (∏ i∈Finset.range r,(σ ^ i) x)*(σ ^ r) x:=Finset.prod_range_succ _ r
  have h0:(σ ^ 0) x=x:=rfl
  have hr1:(σ ^ r) x=x:=by rw [pow_orderOf_eq_one];rfl
  by_cases hx:x=0
  · subst hx
    have hrpos:0 < r:=by rw [show r=orderOf (L103 F) from rfl,L30];exact Module.finrank_pos
    have hL : ∏ i∈Finset.range r,(σ ^ (i+1)) (0:K)=0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hrpos) (map_zero _)
    have hR : ∏ i∈Finset.range r,(σ ^ i) (0:K)=0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hrpos) (map_zero _)
    rw [hL,hR]
  · rw [h0] at hr_eq
    rw [hr1] at hr_eq2;exact mul_right_cancel₀ hx (hr_eq.symm.trans hr_eq2)
lemma L93 (F:Subfield K) (x:K):L121 F x∈F:=by
  rw [← L9]
  unfold L121
  rw [map_prod]
  have h1:∀ i,L103 F (((L103 F) ^ i) x)=((L103 F) ^ i) (L103 F x):=by
    intro i;rw [← L20,L6]
  simp_rw [h1]
  exact L33 F x
lemma L80 (F:Subfield K) (a:Kˣ) (ha:L121 F (a:K)=1) :
    ∃ b:Kˣ,(a:K)=(b:K)*(L103 F (b:K))⁻¹ := by
  classical
  let _:Fintype K:=Fintype.ofFinite K;let _:Fintype F:=Fintype.ofFinite F;obtain ⟨g,hg⟩:=IsCyclic.exists_generator (α := Kˣ);obtain ⟨k,hk⟩:=hg a;change g ^ k=a at hk
  set q:=Nat.card F
  set r:=orderOf (L103 F)
  have hr:r=Module.finrank F K:=L30 F
  set s := ∑ i∈Finset.range r,q ^ i
  have hq1:1 < q:=by dsimp [q];rw [Nat.card_eq_fintype_card];exact Fintype.one_lt_card
  have hgeom:(q - 1)*s=q ^ r - 1:=by
    have h:=geom_sum_mul (q:ℤ) r
    have h1:(s:ℤ)*((q:ℤ) - 1)=(q:ℤ) ^ r - 1:=by simpa [s] using h
    have hq_ge:1 ≤ q:=le_of_lt hq1
    have hqr_ge:1 ≤ q ^ r:=Nat.one_le_pow _ _ (by omega)
    zify [hq_ge,hqr_ge]
    linarith
  have hcardK:Nat.card K - 1=(q - 1)*s:=by
    rw [L28 F,← hr,hgeom]
  have hord_g:orderOf g=(q - 1)*s:=by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg,Nat.card_eq_fintype_card,Fintype.card_units,
      ← Nat.card_eq_fintype_card,hcardK]
  have hpow:g ^ (k*(s:ℤ))=1:=by
    apply Units.ext;rw [_root_.zpow_mul,zpow_natCast,hk,Units.val_pow_eq_pow_val,uvo];rw [← L67,ha]
  have hdvd:(((q - 1)*s:ℕ):ℤ) ∣ k*(s:ℤ):=by
    have h1:=orderOf_dvd_iff_zpow_eq_one.mpr hpow;rwa [hord_g] at h1
  have hs_pos:0 < s:=by
    have hrpos:0 < r:=by rw [hr];exact Module.finrank_pos
    exact Finset.sum_pos (fun i _ => Nat.pos_of_ne_zero (pow_ne_zero i (by omega)))
      ⟨0,Finset.mem_range.mpr hrpos⟩
  have hqm1:((q - 1:ℕ):ℤ) ∣ k:=by
    rw [Nat.cast_mul] at hdvd;exact (Int.mul_dvd_mul_iff_right (Int.natCast_ne_zero.mpr hs_pos.ne')).mp hdvd
  obtain ⟨m,hm⟩:=hqm1
  refine ⟨g ^ (-m),?_⟩
  rw [L48]
  have heq:(g ^ (-m))*((g ^ (-m)) ^ q)⁻¹=g ^ k:=by
    rw [← zpow_natCast,← _root_.zpow_mul,← _root_.zpow_neg,← _root_.zpow_add,hm]
    congr 1
    have:1 ≤ q:=le_of_lt hq1;zify [this];ring
  have hval:=congrArg Units.val heq
  simpa [hk,q,Units.val_pow_eq_pow_val] using hval.symm
lemma L82 (F:Subfield K) (c:K) (hcF:c∈F) (hc0:c≠0) :
    ∃ a:Kˣ,L121 F (a:K)=c:=by
  classical
  let _:Fintype K:=Fintype.ofFinite K;let _:Fintype F:=Fintype.ofFinite F;obtain ⟨g,hg⟩:=IsCyclic.exists_generator (α := Kˣ)
  set q:=Nat.card F
  set r:=orderOf (L103 F)
  have hr:r=Module.finrank F K:=L30 F
  set s := ∑ i∈Finset.range r,q ^ i
  have hq1:1 < q:=by dsimp [q];rw [Nat.card_eq_fintype_card];exact Fintype.one_lt_card
  have hgeom:(q - 1)*s=q ^ r - 1:=by
    have h:=geom_sum_mul (q:ℤ) r
    have h1:(s:ℤ)*((q:ℤ) - 1)=(q:ℤ) ^ r - 1:=by simpa [s] using h
    have hq_ge:1 ≤ q:=le_of_lt hq1
    have hqr_ge:1 ≤ q ^ r:=Nat.one_le_pow _ _ (by omega)
    zify [hq_ge,hqr_ge];linarith
  have hord_g:orderOf g=(q - 1)*s:=by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg,Nat.card_eq_fintype_card,Fintype.card_units,
      ← Nat.card_eq_fintype_card,L28 F,← hr,hgeom]
  let cU:Kˣ := Units.mk0 c hc0;obtain ⟨k,hk⟩:=hg cU;change g ^ k=cU at hk
  have hc_pow:cU ^ (q - 1)=1:=by
    apply Units.ext;have h1:=FiniteField.pow_card_sub_one_eq_one (⟨c,hcF⟩:F)
      (fun h => hc0 (congrArg Subtype.val h))
    have h2:=congrArg (fun a:F => (a:K)) h1
    have hqF:q=Fintype.card F:=Nat.card_eq_fintype_card;rw [hqF]
    simpa [cU] using h2
  rw [← hk,← zpow_natCast,← _root_.zpow_mul] at hc_pow
  have hdvd:(((q - 1)*s:ℕ):ℤ) ∣ k*((q - 1:ℕ):ℤ):=by
    have h1:=orderOf_dvd_iff_zpow_eq_one.mpr hc_pow;rwa [hord_g] at h1
  have hqm1_pos:0 < q - 1:=by omega
  have hs_dvd:(s:ℤ) ∣ k:=by
    rw [Nat.cast_mul,mul_comm ((q - 1:ℕ):ℤ)] at hdvd;exact (Int.mul_dvd_mul_iff_right (Int.natCast_ne_zero.mpr hqm1_pos.ne')).mp hdvd
  obtain ⟨m,rfl⟩:=hs_dvd
  refine ⟨g ^ m,?_⟩
  rw [L67]
  have h1:(g ^ m) ^ s=cU:=by
    rw [← hk,mul_comm,_root_.zpow_mul,zpow_natCast]
  have h2:=congrArg Units.val h1
  simpa [cU,s,q,r,Units.val_pow_eq_pow_val] using h2
lemma L77 (F:Subfield K) {V:Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Φ : V →+ V) (hΦ_smul:∀ (c:K) (v:V),Φ (c•v)=L103 F c•Φ v)
    (hΦ_pow:∀ v:V,Φ^[orderOf (L103 F)] v=v) :
    letI:Module F V:=Module.compHom V F.subtype
    let V0:Submodule F V :=
      { carrier := {v:V | Φ v=v}
        add_mem':=fun {a b} ha hb => by change Φ (a+b)=a+b;rw [map_add,ha,hb]
        zero_mem':=map_zero Φ
        smul_mem':=fun c v hv => by
          change Φ ((c:K)•v)=(c:K)•v
          rw [hΦ_smul,(L9 F c.1).mpr c.2,hv] }
    Submodule.span K (V0:Set V) = ⊤∧Module.finrank F V0=Module.finrank K V:=by
  classical
  let _:Fintype K:=Fintype.ofFinite K;let _:Fintype F:=Fintype.ofFinite F
  set σ := L103 F
  set r:=orderOf σ
  have hr:r=Module.finrank F K:=L30 F
  have hrpos:0 < r:=by rw [hr];exact Module.finrank_pos
  set V0:Submodule F V :=
    { carrier := {v:V | Φ v=v}
      add_mem':=fun {a b} ha hb => by change Φ (a+b)=a+b;rw [map_add,ha,hb]
      zero_mem':=map_zero Φ
      smul_mem':=fun c v hv => by
        change Φ ((c:K)•v)=(c:K)•v
        rw [hΦ_smul,(L9 F c.1).mpr c.2,hv] }
  have hΦ_iter_add:∀ (i:ℕ) (x y:V),Φ^[i] (x+y) = Φ^[i] x + Φ^[i] y:=by
    intro i;induction i with
    | zero => intro x y;rfl
    | succ i ih => intro x y;simp only [Function.iterate_succ_apply',ih,map_add]
  have hΦ_iter_smul:∀ (i:ℕ) (c:K) (v:V),Φ^[i] (c•v)=(σ ^ i) c•Φ^[i] v:=by
    intro i;induction i with
    | zero => intro c v;simp
    | succ i ih =>
      intro c v;rw [Function.iterate_succ_apply',ih,hΦ_smul,L20,Function.iterate_succ_apply']
  have hspan:Submodule.span K (V0:Set V) = ⊤ := by
    by_contra hne
    obtain ⟨W,hW⟩:=Submodule.exists_isCompl (Submodule.span K (V0:Set V))
    have hWne:W≠⊥ := by
      intro hW0
      exact hne (by rw [← sup_bot_eq (Submodule.span K (V0:Set V)),← hW0];exact hW.sup_eq_top)
    obtain ⟨w0,hw0W,hw0ne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hWne;let bW:=Module.finBasis K W
    have hbW_ne:∃ j0,bW.repr ⟨w0,hw0W⟩ j0≠0:=by
      by_contra h;push Not at h
      have h0:(⟨w0,hw0W⟩:W)=0:=by
        rw [← bW.sum_repr ⟨w0,hw0W⟩]
        exact Finset.sum_eq_zero fun j _ => by rw [h j,zero_smul]
      exact hw0ne (congrArg Subtype.val h0)
    obtain ⟨j0,hj0⟩:=hbW_ne;let fW:W →ₗ[K] K:=bW.coord j0;let projW:V →ₗ[K] W:=Submodule.linearProjOfIsCompl W (Submodule.span K (V0:Set V)) hW.symm;let f:V →ₗ[K] K:=fW.comp projW
    have hf_zero:Submodule.span K (V0:Set V) ≤ LinearMap.ker f:=by
      intro x hx;rw [LinearMap.mem_ker];have hpx:projW x=0:=Submodule.linearProjOfIsCompl_apply_right hW.symm ⟨x,hx⟩;simp [f,hpx]
    have hv:f w0≠0:=by
      have hpw:projW w0=⟨w0,hw0W⟩:=Submodule.linearProjOfIsCompl_apply_left hW.symm ⟨w0,hw0W⟩
      simpa [f,fW,hpw] using hj0
    set v:=w0
    have hsum_mem:∀ c:K,∑ i∈Finset.range r,Φ^[i] (c•v)∈V0:=by
      intro c;change Φ (∑ i∈Finset.range r,Φ^[i] (c•v)) = ∑ i∈Finset.range r,Φ^[i] (c•v);rw [map_sum]
      have h1:∀ i,Φ (Φ^[i] (c•v)) = Φ^[i+1] (c•v):=fun i =>
        (Function.iterate_succ_apply' Φ i (c•v)).symm
      simp_rw [h1]
      have hs1 : ∑ i∈Finset.range (r+1),Φ^[i] (c•v) =
          (∑ i∈Finset.range r,Φ^[i+1] (c•v)) + Φ^[0] (c•v):=Finset.sum_range_succ' _ r
      have hs2 : ∑ i∈Finset.range (r+1),Φ^[i] (c•v) =
          (∑ i∈Finset.range r,Φ^[i] (c•v)) + Φ^[r] (c•v):=Finset.sum_range_succ _ r
      rw [Function.iterate_zero_apply] at hs1;rw [hΦ_pow] at hs2;exact add_right_cancel (hs1.symm.trans hs2)
    have hpoly:∀ c:K,∑ i∈Finset.range r,(c ^ ((Nat.card F) ^ i))*f (Φ^[i] v)=0:=by
      intro c
      have h0:f (∑ i∈Finset.range r,Φ^[i] (c•v))=0 :=
        hf_zero (Submodule.subset_span (hsum_mem c))
      rw [map_sum] at h0
      refine (Finset.sum_congr rfl fun i _ => ?_).symm.trans h0
      rw [hΦ_iter_smul,map_smul,smul_eq_mul,L23]
    let P:Polynomial K := ∑ i∈Finset.range r,Polynomial.C (f (Φ^[i] v))*Polynomial.X ^ ((Nat.card F) ^ i)
    have hq1:1 < Nat.card F:=by rw [Nat.card_eq_fintype_card];exact Fintype.one_lt_card
    have hPne:P≠0:=by
      intro h0
      have hc:P.coeff 1=0:=by rw [h0];simp
      have hsplit:Finset.range r=insert 0 (Finset.Ico 1 r):=by
        ext i;simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Ico];omega
      rw [show P = ∑ i∈Finset.range r,Polynomial.C (f (Φ^[i] v))*Polynomial.X ^ ((Nat.card F) ^ i) from rfl,
        Polynomial.finsetSum_coeff,hsplit,Finset.sum_insert (by simp)] at hc
      have hsum0 : ∑ i∈Finset.Ico 1 r,
          (Polynomial.C (f (Φ^[i] v))*Polynomial.X ^ ((Nat.card F) ^ i)).coeff 1=0:=by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
        have hgt:1 < (Nat.card F) ^ i:=one_lt_pow₀ hq1 (by have:=(Finset.mem_Ico.mp hi).1;omega)
        rw [if_neg hgt.ne,mul_zero]
      rw [hsum0,add_zero,pow_zero,pow_one,Polynomial.coeff_C_mul,Polynomial.coeff_X_one,
        mul_one,Function.iterate_zero_apply] at hc
      exact hv hc
    have hall:(Finset.univ:Finset K).val⊆P.roots:=by
      intro c _;rw [Polynomial.mem_roots hPne,Polynomial.IsRoot,Polynomial.eval_finsetSum]
      have h1 : ∑ x∈Finset.range r,
          Polynomial.eval c (Polynomial.C (f (Φ^[x] v))*Polynomial.X ^ (Nat.card F ^ x)) =
          ∑ x∈Finset.range r,c ^ (Nat.card F ^ x)*f (Φ^[x] v):=by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,mul_comm]
      rw [h1];exact hpoly c
    have hle:Fintype.card K ≤ P.roots.card:=by
      simpa using Multiset.card_le_card ((Multiset.le_iff_subset Finset.univ.nodup).mpr hall)
    have hPdeg:P.natDegree ≤ (Nat.card F) ^ (r - 1):=by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans (Polynomial.natDegree_X_pow_le _) ?_
      exact Nat.pow_le_pow_right hq1.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))
    have hlt:(Nat.card F) ^ (r - 1) < Fintype.card K:=by
      rw [← Nat.card_eq_fintype_card,L28 F,show Module.finrank F K=r from hr.symm]
      exact Nat.pow_lt_pow_right hq1 (Nat.sub_lt hrpos one_pos)
    have:=le_trans hle (le_trans (Polynomial.card_roots' P) hPdeg)
    omega
  have hli:∀ (ι : Type) [Fintype ι] (b : ι → V0),
      LinearIndependent F b → LinearIndependent K (fun i => (b i:V)):=by
    intro ι _ b hb
    by_contra hdep
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    let S:Set ℕ := {k | ∃ c : ι → K,(∑ i,c i•(b i:V))=0∧(Finset.univ.filter fun i => c i≠0).card=k∧0 < k}
    have hSne:S.Nonempty:=by
      rcases hdep with ⟨c,hsum,i0,hi0⟩
      refine ⟨(Finset.univ.filter fun i => c i≠0).card,c,hsum,rfl,
        Finset.card_pos.mpr ⟨i0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi0⟩⟩⟩
    let k0:=Nat.find hSne;obtain ⟨c,hsum,hcard,hkpos⟩:=Nat.find_spec hSne;obtain ⟨i0,hi0⟩:=Finset.card_pos.mp (hcard ▸ hkpos);have hci0:c i0≠0:=(Finset.mem_filter.mp hi0).2
    let c' : ι → K:=fun i => (c i0)⁻¹*c i
    have hc'i0:c' i0=1:=inv_mul_cancel₀ hci0
    have hc'sum : ∑ i,c' i•(b i:V)=0:=by
      have h1:(c i0)⁻¹•∑ i,c i•(b i:V)=0:=by rw [hsum,smul_zero]
      rw [Finset.smul_sum] at h1
      simpa [c',smul_smul] using h1
    have hΦsum : ∑ i,σ (c' i)•(b i:V)=0:=by
      have h1:=congrArg Φ hc'sum;rw [map_sum,map_zero] at h1
      refine (Finset.sum_congr rfl fun i _ => ?_).symm.trans h1
      rw [hΦ_smul,(b i).2]
    let d : ι → K:=fun i => c' i - σ (c' i)
    have hdsum : ∑ i,d i•(b i:V)=0:=by
      simp only [d,sub_smul,Finset.sum_sub_distrib,hc'sum,hΦsum,sub_self]
    have hdi0:d i0=0:=by simp [d,hc'i0]
    have hd_sub:(Finset.univ.filter fun i => d i≠0) ⊂ (Finset.univ.filter fun i => c i≠0):=by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun i hi => ?_,fun heq => ?_⟩
      · have hdi:d i≠0:=(Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        intro hci
        have hc'i:c' i=0:=by simp [c',hci]
        exact hdi (by simp [d,hc'i])
      · have:i0∈Finset.univ.filter fun i => d i≠0:=by rw [heq];exact hi0
        exact (Finset.mem_filter.mp this).2 hdi0
    have hd_all0:∀ i,d i=0:=by
      by_contra hne
      push Not at hne
      rcases hne with ⟨j,hj⟩
      have hlt:(Finset.univ.filter fun i => d i≠0).card < k0:=by
        dsimp [k0];rw [← hcard];exact Finset.card_lt_card hd_sub
      exact Nat.find_min hSne hlt ⟨d,hdsum,rfl,Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩⟩
    let cF : ι → F:=fun i => ⟨c' i,(L9 F (c' i)).mp (sub_eq_zero.mp (hd_all0 i)).symm⟩
    have hFsum : ∑ i,cF i•b i=0:=by
      apply Subtype.ext;rw [AddSubmonoidClass.coe_finset_sum];exact hc'sum
    have h0:=Fintype.linearIndependent_iff.mp hb cF hFsum i0;have h0':c' i0=0:=congrArg Subtype.val h0;exact one_ne_zero (hc'i0 ▸ h0')
  refine ⟨hspan,?_⟩
  haveI:IsScalarTower F K V:=⟨fun a b v => by
    change ((a:K)*b)•v=(a:K)•(b•v);exact mul_smul _ _ _⟩
  haveI:FiniteDimensional F V:=FiniteDimensional.trans F K V
  let b:=Module.finBasis F V0
  have hliK:LinearIndependent K (fun i => (b i:V)):=hli _ b b.linearIndependent
  have hle1:Module.finrank F V0 ≤ Module.finrank K V:=by
    have:=hliK.fintype_card_le_finrank
    simpa [Fintype.card_fin] using this
  have hspanK:Submodule.span K (Set.range fun i => (b i:V)) = ⊤ := by
    rw [← hspan]
    refine le_antisymm (Submodule.span_mono (by rintro _ ⟨i,rfl⟩;exact (b i).2)) ?_
    rw [Submodule.span_le];intro v hv;have hcomb:=b.sum_repr ⟨v,hv⟩
    have hval : ∑ i,(b.repr ⟨v,hv⟩ i:K)•(b i:V)=v:=by
      have h1:=congrArg Subtype.val hcomb;rw [AddSubmonoidClass.coe_finsetSum] at h1;exact h1
    rw [← hval]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  have hge1:Module.finrank K V ≤ Module.finrank F V0:=by
    let ψ : (Fin (Module.finrank F V0) → K) →ₗ[K] V :=
      { toFun:=fun c => ∑ i,c i•(b i:V)
        map_add':=fun c₁ c₂ => by simp [add_smul,Finset.sum_add_distrib]
        map_smul':=fun r c => by simp [Finset.smul_sum,smul_smul] }
    have hψ_surj:Function.Surjective ψ := by
      intro v
      have hv:v∈Submodule.span K (Set.range fun i => (b i:V)):=by rw [hspanK];trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hv;exact hv
    have:=LinearMap.finrank_le_finrank_of_surjective hψ_surj
    simpa [Module.finrank_pi] using this
  exact le_antisymm hle1 hge1
end FiniteFieldGalois
section ShapeAlgebras
variable {K:Type} [Field K]
abbrev E13 (K:Type) [Field K]:M3 K := !![0,0,1;0,0,0;0,0,0]
abbrev E23 (K:Type) [Field K]:M3 K := !![0,0,0;0,0,1;0,0,0]
abbrev E12 (K:Type) [Field K]:M3 K := !![0,1,0;0,0,0;0,0,0]
lemma L120 (x y z:K) :
    !![x,0,y;0,x,z;0,0,x]=scalar (Fin 3) x+y•E13 K+z•E23 K:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [E13,E23,scalar_apply]
lemma L117 (x y z:K) :
    !![x,y,z;0,x,0;0,0,x]=scalar (Fin 3) x+y•E12 K+z•E13 K:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [E12,E13,scalar_apply]
lemma L113 (x₁ y₁ z₁ x₂ y₂ z₂:K) :
    !![x₁,0,y₁;0,x₁,z₁;0,0,x₁] * !![x₂,0,y₂;0,x₂,z₂;0,0,x₂] =
      !![x₁*x₂,0,x₁*y₂+y₁*x₂;0,x₁*x₂,x₁*z₂+z₁*x₂;0,0,x₁*x₂]:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [mul_apply,fs3] <;> ring
lemma L109 (x₁ y₁ z₁ x₂ y₂ z₂:K) :
    !![x₁,y₁,z₁;0,x₁,0;0,0,x₁] * !![x₂,y₂,z₂;0,x₂,0;0,0,x₂] =
      !![x₁*x₂,x₁*y₂+y₁*x₂,x₁*z₂+z₁*x₂;0,x₁*x₂,0;0,0,x₁*x₂]:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [mul_apply,fs3] <;> ring
lemma L106 (x y z:K):(!![x,0,y;0,x,z;0,0,x]:M3 K).det=x ^ 3:=by
  simp [det_fin_three];ring
lemma L110 (x y z:K):(!![x,y,z;0,x,0;0,0,x]:M3 K).det=x ^ 3:=by
  simp [det_fin_three];ring
lemma L62 (F:Subfield K) (M:M3 K) :
    M∈(Shape.col:Shape K).ring F ↔
      ∃ x y z:K,x∈F∧y∈F∧z∈F∧M = !![x,0,y;0,x,z;0,0,x]:=by
  constructor
  · intro hM
    let S:Subring (M3 K) :=
      { carrier := {A | ∃ x y z:K,x∈F∧y∈F∧z∈F∧A = !![x,0,y;0,x,z;0,0,x]}
        one_mem':=⟨1,0,0,F.one_mem,F.zero_mem,F.zero_mem,by ext i j;fin_cases i <;> fin_cases j <;> simp⟩
        zero_mem':=⟨0,0,0,F.zero_mem,F.zero_mem,F.zero_mem,by ext i j;fin_cases i <;> fin_cases j <;> simp⟩
        add_mem':=by
          rintro _ _ ⟨x₁,y₁,z₁,hx₁,hy₁,hz₁,rfl⟩ ⟨x₂,y₂,z₂,hx₂,hy₂,hz₂,rfl⟩
          exact ⟨x₁+x₂,y₁+y₂,z₁+z₂,F.add_mem hx₁ hx₂,F.add_mem hy₁ hy₂,F.add_mem hz₁ hz₂,
            by ext i j;fin_cases i <;> fin_cases j <;> simp⟩
        neg_mem':=by
          rintro _ ⟨x,y,z,hx,hy,hz,rfl⟩
          exact ⟨-x,-y,-z,F.neg_mem hx,F.neg_mem hy,F.neg_mem hz,
            by ext i j;fin_cases i <;> fin_cases j <;> simp⟩
        mul_mem':=by
          rintro _ _ ⟨x₁,y₁,z₁,hx₁,hy₁,hz₁,rfl⟩ ⟨x₂,y₂,z₂,hx₂,hy₂,hz₂,rfl⟩
          exact ⟨x₁*x₂,x₁*y₂+y₁*x₂,x₁*z₂+z₁*x₂,
            F.mul_mem hx₁ hx₂,F.add_mem (F.mul_mem hx₁ hy₂) (F.mul_mem hy₁ hx₂),
            F.add_mem (F.mul_mem hx₁ hz₂) (F.mul_mem hz₁ hx₂),L113 _ _ _ _ _ _⟩ }
    have hle:(Shape.col:Shape K).ring F ≤ S:=by
      rw [Shape.ring,Subring.closure_le];rintro A (⟨a,ha,rfl⟩ | hA)
      · exact ⟨a,0,0,ha,F.zero_mem,F.zero_mem,by ext i j;fin_cases i <;> fin_cases j <;> simp [scalar_apply]⟩
      · rcases hA with rfl | rfl
        · exact ⟨0,1,0,F.zero_mem,F.one_mem,F.zero_mem,rfl⟩
        · exact ⟨0,0,1,F.zero_mem,F.zero_mem,F.one_mem,rfl⟩
    exact hle hM
  · rintro ⟨x,y,z,hx,hy,hz,rfl⟩
    rw [L120,← L40,← L40]
    have hsc:∀ c∈F,scalar (Fin 3) c∈(Shape.col:Shape K).ring F:=fun c hc =>
      srsc (Or.inl ⟨c,hc,rfl⟩)
    have h13:E13 K∈(Shape.col:Shape K).ring F:=srsc (Or.inr (Or.inl rfl));have h23:E23 K∈(Shape.col:Shape K).ring F:=srsc (Or.inr (Or.inr rfl));exact add_mem (add_mem (hsc x hx) (mul_mem (hsc y hy) h13)) (mul_mem (hsc z hz) h23)
lemma L63 (F:Subfield K) (M:M3 K) :
    M∈(Shape.row:Shape K).ring F ↔
      ∃ x y z:K,x∈F∧y∈F∧z∈F∧M = !![x,y,z;0,x,0;0,0,x]:=by
  constructor
  · intro hM
    let S:Subring (M3 K) :=
      { carrier := {A | ∃ x y z:K,x∈F∧y∈F∧z∈F∧A = !![x,y,z;0,x,0;0,0,x]}
        one_mem':=⟨1,0,0,F.one_mem,F.zero_mem,F.zero_mem,by ext i j;fin_cases i <;> fin_cases j <;> simp⟩
        zero_mem':=⟨0,0,0,F.zero_mem,F.zero_mem,F.zero_mem,by ext i j;fin_cases i <;> fin_cases j <;> simp⟩
        add_mem':=by
          rintro _ _ ⟨x₁,y₁,z₁,hx₁,hy₁,hz₁,rfl⟩ ⟨x₂,y₂,z₂,hx₂,hy₂,hz₂,rfl⟩
          exact ⟨x₁+x₂,y₁+y₂,z₁+z₂,F.add_mem hx₁ hx₂,F.add_mem hy₁ hy₂,F.add_mem hz₁ hz₂,
            by ext i j;fin_cases i <;> fin_cases j <;> simp⟩
        neg_mem':=by
          rintro _ ⟨x,y,z,hx,hy,hz,rfl⟩
          exact ⟨-x,-y,-z,F.neg_mem hx,F.neg_mem hy,F.neg_mem hz,
            by ext i j;fin_cases i <;> fin_cases j <;> simp⟩
        mul_mem':=by
          rintro _ _ ⟨x₁,y₁,z₁,hx₁,hy₁,hz₁,rfl⟩ ⟨x₂,y₂,z₂,hx₂,hy₂,hz₂,rfl⟩
          exact ⟨x₁*x₂,x₁*y₂+y₁*x₂,x₁*z₂+z₁*x₂,
            F.mul_mem hx₁ hx₂,F.add_mem (F.mul_mem hx₁ hy₂) (F.mul_mem hy₁ hx₂),
            F.add_mem (F.mul_mem hx₁ hz₂) (F.mul_mem hz₁ hx₂),L109 _ _ _ _ _ _⟩ }
    have hle:(Shape.row:Shape K).ring F ≤ S:=by
      rw [Shape.ring,Subring.closure_le];rintro A (⟨a,ha,rfl⟩ | hA)
      · exact ⟨a,0,0,ha,F.zero_mem,F.zero_mem,by ext i j;fin_cases i <;> fin_cases j <;> simp [scalar_apply]⟩
      · rcases hA with rfl | rfl
        · exact ⟨0,1,0,F.zero_mem,F.one_mem,F.zero_mem,rfl⟩
        · exact ⟨0,0,1,F.zero_mem,F.zero_mem,F.one_mem,rfl⟩
    exact hle hM
  · rintro ⟨x,y,z,hx,hy,hz,rfl⟩
    rw [L117,← L40,← L40]
    have hsc:∀ c∈F,scalar (Fin 3) c∈(Shape.row:Shape K).ring F:=fun c hc =>
      srsc (Or.inl ⟨c,hc,rfl⟩)
    have h12:E12 K∈(Shape.row:Shape K).ring F:=srsc (Or.inr (Or.inl rfl));have h13:E13 K∈(Shape.row:Shape K).ring F:=srsc (Or.inr (Or.inr rfl));exact add_mem (add_mem (hsc x hx) (mul_mem (hsc y hy) h12)) (mul_mem (hsc z hz) h13)
lemma L133 (a b c:K) :
    comp a b c ^ 2 = !![0,a,a*c;0,b,a+b * c;1,c,b+c ^ 2]:=by
  rw [sq]
  ext i j;fin_cases i <;> fin_cases j <;> simp [S_mo_378037.comp,mul_apply,fs3] <;> ring
lemma L128 (a b c:K) :
    comp a b c ^ 3=a•(1:M3 K)+b•comp a b c+c•comp a b c ^ 2:=by
  rw [pow_succ,L133]
  ext i j;fin_cases i <;> fin_cases j <;> simp [S_mo_378037.comp,mul_apply,fs3] <;> ring
lemma L57 (a b c x y z:K) :
    let M:=x•(1:M3 K)+y•comp a b c+z•comp a b c ^ 2
    M 0 0=x∧M 1 0=y∧M 2 0=z:=by
  refine ⟨?_,?_,?_⟩ <;> rw [L133] <;> simp [S_mo_378037.comp]
lemma L37 (F:Subfield K) {a b c:K} (ha:a∈F) (hb:b∈F) (hc:c∈F)
    (M:M3 K) :
    M∈(Shape.cyclic a b c).ring F ↔
      ∃ x y z:K,x∈F∧y∈F∧z∈F ∧
        M=x•(1:M3 K)+y•comp a b c+z•comp a b c ^ 2:=by
  set C:=comp a b c
  have hC3:C ^ 3=a•1+b•C+c•C ^ 2:=L128 a b c
  have hC4:C ^ 4=(c*a)•1+(a+c * b)•C+(b+c ^ 2)•C ^ 2:=by
    calc C ^ 4=C*C ^ 3:=by rw [pow_succ']
      _=C*(a•1+b•C+c•C ^ 2):=by rw [hC3]
      _=a•C+b•C ^ 2+c•C ^ 3:=by
        simp only [mul_add,Matrix.mul_smul,mul_one,← sq,← pow_succ']
      _=a•C+b•C ^ 2+c•(a•1+b•C+c•C ^ 2):=by rw [hC3]
      _=(c*a)•1+(a+c * b)•C+(b+c ^ 2)•C ^ 2:=by
        simp only [smul_add,smul_smul,add_smul];abel_nf;ring_nf
  constructor
  · intro hM
    let S:Subring (M3 K) :=
      { carrier := {A | ∃ x y z:K,x∈F∧y∈F∧z∈F∧A=x•1+y•C+z•C ^ 2}
        one_mem':=⟨1,0,0,F.one_mem,F.zero_mem,F.zero_mem,by simp⟩
        zero_mem':=⟨0,0,0,F.zero_mem,F.zero_mem,F.zero_mem,by simp⟩
        add_mem':=by
          rintro _ _ ⟨x₁,y₁,z₁,hx₁,hy₁,hz₁,rfl⟩ ⟨x₂,y₂,z₂,hx₂,hy₂,hz₂,rfl⟩
          refine ⟨x₁+x₂,y₁+y₂,z₁+z₂,F.add_mem hx₁ hx₂,F.add_mem hy₁ hy₂,F.add_mem hz₁ hz₂,?_⟩
          simp only [add_smul];abel
        neg_mem':=by
          rintro _ ⟨x,y,z,hx,hy,hz,rfl⟩
          refine ⟨-x,-y,-z,F.neg_mem hx,F.neg_mem hy,F.neg_mem hz,?_⟩
          simp only [neg_smul];abel
        mul_mem':=by
          rintro _ _ ⟨x₁,y₁,z₁,hx₁,hy₁,hz₁,rfl⟩ ⟨x₂,y₂,z₂,hx₂,hy₂,hz₂,rfl⟩
          refine ⟨x₁*x₂+(y₁*z₂+z₁*y₂)*a + z₁*z₂*(c*a),
            x₁*y₂+y₁*x₂+(y₁*z₂+z₁*y₂)*b + z₁*z₂*(a+c * b),
            x₁*z₂+y₁*y₂+z₁*x₂+(y₁*z₂+z₁*y₂)*c + z₁*z₂*(b+c ^ 2),
            ?_,?_,?_,?_⟩
          · exact F.add_mem (F.add_mem (F.mul_mem hx₁ hx₂)
              (F.mul_mem (F.add_mem (F.mul_mem hy₁ hz₂) (F.mul_mem hz₁ hy₂)) ha))
              (F.mul_mem (F.mul_mem hz₁ hz₂) (F.mul_mem hc ha))
          · exact F.add_mem (F.add_mem (F.add_mem (F.mul_mem hx₁ hy₂) (F.mul_mem hy₁ hx₂))
              (F.mul_mem (F.add_mem (F.mul_mem hy₁ hz₂) (F.mul_mem hz₁ hy₂)) hb))
              (F.mul_mem (F.mul_mem hz₁ hz₂) (F.add_mem ha (F.mul_mem hc hb)))
          · exact F.add_mem (F.add_mem (F.add_mem (F.add_mem (F.mul_mem hx₁ hz₂) (F.mul_mem hy₁ hy₂))
              (F.mul_mem hz₁ hx₂)) (F.mul_mem (F.add_mem (F.mul_mem hy₁ hz₂) (F.mul_mem hz₁ hy₂)) hc))
              (F.mul_mem (F.mul_mem hz₁ hz₂) (F.add_mem hb (F.pow_mem hc 2)))
          · have hmul:(x₁•(1:M3 K)+y₁•C+z₁•C ^ 2) *
                (x₂•1+y₂•C+z₂•C ^ 2) =
                (x₁*x₂)•1+(x₁*y₂+y₁*x₂)•C+(x₁*z₂+y₁*y₂+z₁*x₂)•C ^ 2 +
                (y₁*z₂+z₁*y₂)•C ^ 3+(z₁*z₂)•C ^ 4:=by
              have hC12:C*C ^ 2=C ^ 3:=(pow_succ' C 2).symm;have hC21:C ^ 2*C=C ^ 3:=(pow_succ C 2).symm
              have hC22:C ^ 2*C ^ 2=C ^ 4:=by rw [← pow_add]
              simp only [add_mul,mul_add,smul_mul_assoc,Matrix.mul_smul,one_mul,mul_one,
                smul_smul,hC12,hC21,hC22,← sq,one_pow]
              ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
            rw [hmul,hC3,hC4];simp only [smul_add,smul_smul,add_smul]
            ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring }
    have hle:(Shape.cyclic a b c).ring F ≤ S:=by
      rw [Shape.ring,Subring.closure_le];rintro A (⟨s,hs,rfl⟩ | hA)
      · refine ⟨s,0,0,hs,F.zero_mem,F.zero_mem,?_⟩
        ext i j;fin_cases i <;> fin_cases j <;> simp [scalar_apply]
      · rcases hA with rfl
        exact ⟨0,1,0,F.zero_mem,F.one_mem,F.zero_mem,by simp [C]⟩
    exact hle hM
  · rintro ⟨x,y,z,hx,hy,hz,rfl⟩
    have hsc:∀ s∈F,scalar (Fin 3) s∈(Shape.cyclic a b c).ring F:=fun s hs =>
      srsc (Or.inl ⟨s,hs,rfl⟩)
    have hC:C∈(Shape.cyclic a b c).ring F:=srsc (Or.inr rfl)
    have h1:x•(1:M3 K)=scalar (Fin 3) x:=by
      ext i j;fin_cases i <;> fin_cases j <;> simp [scalar_apply]
    rw [h1,← L40,← L40];exact add_mem (add_mem (hsc x hx) (mul_mem (hsc y hy) hC)) (mul_mem (hsc z hz) (pow_mem hC 2))
lemma L125 (T:Shape K) (A B:M3 K)
    (hA:A∈T.ring ⊤) (hB:B∈T.ring ⊤):A*B=B*A:=by
  cases T with
  | col =>
    obtain ⟨x₁,y₁,z₁,_,_,_,rfl⟩:=(L62 ⊤ A).mp hA;obtain ⟨x₂,y₂,z₂,_,_,_,rfl⟩:=(L62 ⊤ B).mp hB;rw [L113,L113]
    ext i j;fin_cases i <;> fin_cases j <;> simp <;> ring
  | row =>
    obtain ⟨x₁,y₁,z₁,_,_,_,rfl⟩:=(L63 ⊤ A).mp hA;obtain ⟨x₂,y₂,z₂,_,_,_,rfl⟩:=(L63 ⊤ B).mp hB;rw [L109,L109]
    ext i j;fin_cases i <;> fin_cases j <;> simp <;> ring
  | cyclic a b c =>
    obtain ⟨x₁,y₁,z₁,_,_,_,rfl⟩:=(L37 ⊤ trivial trivial trivial A).mp hA;obtain ⟨x₂,y₂,z₂,_,_,_,rfl⟩:=(L37 ⊤ trivial trivial trivial B).mp hB
    set C:=comp a b c
    have h12:C*C ^ 2=C ^ 2*C:=by rw [← pow_succ',← pow_succ]
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_smul,h12]
    ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
lemma L122 (T:Shape K) {F₁ F₂:Subfield K} (hle:F₁ ≤ F₂) :
    T.ring F₁ ≤ T.ring F₂:=by
  apply Subring.closure_mono;rintro A (⟨a,ha,rfl⟩ | hA)
  · exact Or.inl ⟨a,hle ha,rfl⟩
  · exact Or.inr hA
lemma L86 (F:Subfield K) {T:Shape K} (hT:T.Over F) (M:M3 K) :
    M∈T.ring F↔M∈T.ring ⊤∧∀ i j,M i j∈F:=by
  cases T with
  | col =>
    rw [L62 F,L62 ⊤]
    constructor
    · rintro ⟨x,y,z,hx,hy,hz,rfl⟩
      refine ⟨⟨x,y,z,trivial,trivial,trivial,rfl⟩,fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [hx,hy,hz,F.zero_mem]
    · rintro ⟨⟨x,y,z,_,_,_,rfl⟩,hF⟩
      exact ⟨x,y,z,hF 0 0,hF 0 2,hF 1 2,rfl⟩
  | row =>
    rw [L63 F,L63 ⊤]
    constructor
    · rintro ⟨x,y,z,hx,hy,hz,rfl⟩
      refine ⟨⟨x,y,z,trivial,trivial,trivial,rfl⟩,fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [hx,hy,hz,F.zero_mem]
    · rintro ⟨⟨x,y,z,_,_,_,rfl⟩,hF⟩
      exact ⟨x,y,z,hF 0 0,hF 0 1,hF 0 2,rfl⟩
  | cyclic a b c =>
    rcases hT with ⟨ha,hb,hc,_⟩
    rw [L37 F ha hb hc,L37 ⊤ trivial trivial trivial]
    constructor
    · rintro ⟨x,y,z,hx,hy,hz,rfl⟩
      refine ⟨⟨x,y,z,trivial,trivial,trivial,rfl⟩,fun i j => ?_⟩
      have hC_F:∀ i j,comp a b c i j∈F:=fun i j => by
        fin_cases i <;> fin_cases j <;> simp [S_mo_378037.comp,ha,hb,hc,F.zero_mem,F.one_mem]
      have hC2_F:∀ i j,(comp a b c ^ 2) i j∈F:=fun i j => by
        rw [L133];fin_cases i <;> fin_cases j <;>
          simp [ha,hb,hc,F.zero_mem,F.one_mem,F.add_mem,F.mul_mem,F.pow_mem]
      simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      refine F.add_mem (F.add_mem (F.mul_mem hx ?_) (F.mul_mem hy (hC_F i j))) (F.mul_mem hz (hC2_F i j))
      by_cases h:i=j <;> simp [Matrix.one_apply,h,F.one_mem,F.zero_mem]
    · rintro ⟨⟨x,y,z,_,_,_,rfl⟩,hF⟩
      have hcol:=L57 a b c x y z;exact ⟨x,y,z,hcol.1 ▸ hF 0 0,hcol.2.1 ▸ hF 1 0,hcol.2.2 ▸ hF 2 0,rfl⟩
lemma L29 (F:Subfield K) {T:Shape K} (hT:T.Over F)
    (M:M3 K) :
    (∀ B∈T.ring F,M*B=B*M)↔M∈T.ring ⊤ := by
  constructor
  · intro hcomm
    cases T with
    | col =>
      have h1:M*E13 K=E13 K*M:=hcomm _ (srsc (Or.inr (Or.inl rfl)));have h2:M*E23 K=E23 K*M:=hcomm _ (srsc (Or.inr (Or.inr rfl)));rw [L62 ⊤]
      refine ⟨M 0 0,M 0 2,M 1 2,trivial,trivial,trivial,?_⟩
      ext i j
      have e100:=congrFun (congrFun h1 0) 0;have e101:=congrFun (congrFun h1 0) 1;have e102:=congrFun (congrFun h1 0) 2;have e112:=congrFun (congrFun h1 1) 2;have e122:=congrFun (congrFun h1 2) 2;have e202:=congrFun (congrFun h2 0) 2
      have e210:=congrFun (congrFun h2 1) 0;have e211:=congrFun (congrFun h2 1) 1;have e212:=congrFun (congrFun h2 1) 2;have e222:=congrFun (congrFun h2 2) 2;simp [E13,E23,mul_apply,fs3] at e100 e101 e102 e112 e122 e202 e210 e211 e212 e222
      have h01:M 0 1=0:=e202;have h10:M 1 0=0:=e112;have h20:M 2 0=0:=e122;have h21:M 2 1=0:=e222;have h11:M 1 1=M 0 0:=e212.trans e102.symm;have h22:M 2 2=M 0 0:=e102.symm
      fin_cases i <;> fin_cases j <;> simp [h01,h10,h20,h21,h11,h22]
    | row =>
      have h1:M*E12 K=E12 K*M:=hcomm _ (srsc (Or.inr (Or.inl rfl)));have h2:M*E13 K=E13 K*M:=hcomm _ (srsc (Or.inr (Or.inr rfl)));rw [L63 ⊤]
      refine ⟨M 0 0,M 0 1,M 0 2,trivial,trivial,trivial,?_⟩
      ext i j
      have e100:=congrFun (congrFun h1 0) 0;have e101:=congrFun (congrFun h1 0) 1;have e102:=congrFun (congrFun h1 0) 2;have e111:=congrFun (congrFun h1 1) 1;have e121:=congrFun (congrFun h1 2) 1;have e200:=congrFun (congrFun h2 0) 0
      have e201:=congrFun (congrFun h2 0) 1;have e202:=congrFun (congrFun h2 0) 2;have e212:=congrFun (congrFun h2 1) 2;have e222:=congrFun (congrFun h2 2) 2;simp [E12,E13,mul_apply,fs3] at e100 e101 e102 e111 e121 e200 e201 e202 e212 e222
      have h10:M 1 0=0:=e100.symm;have h20:M 2 0=0:=e200.symm;have h12:M 1 2=0:=e102.symm;have h21:M 2 1=0:=e201.symm;have h11:M 1 1=M 0 0:=e101.symm;have h22:M 2 2=M 0 0:=e202.symm
      fin_cases i <;> fin_cases j <;> simp [h10,h20,h12,h21,h11,h22]
    | cyclic a b c =>
      have hC:M*comp a b c=comp a b c*M:=hcomm _ (srsc (Or.inr rfl));rw [L37 ⊤ trivial trivial trivial];let x:=M 0 0;let y:=M 1 0;let z:=M 2 0
      refine ⟨x,y,z,trivial,trivial,trivial,?_⟩
      set C:=comp a b c
      let D:=M - (x•(1:M3 K)+y•C+z•C ^ 2)
      have hDC:D*C=C*D:=by
        have hlin:(x•(1:M3 K)+y•C+z•C ^ 2)*C =
            C*(x•1+y•C+z•C ^ 2):=by
          have h12:C ^ 2*C=C*C ^ 2:=by rw [← pow_succ,← pow_succ']
          simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,h12]
        simp only [D,sub_mul,mul_sub,hC,hlin]
      have hD0:∀ i:Fin 3,D i 0=0:=by
        have hcol:=L57 a b c x y z
        intro i;fin_cases i
        · change M 0 0 - (x•(1:M3 K)+y•C+z•C ^ 2) 0 0=0
          rw [hcol.1];exact sub_self x
        · change M 1 0 - (x•(1:M3 K)+y•C+z•C ^ 2) 1 0=0
          rw [hcol.2.1];exact sub_self y
        · change M 2 0 - (x•(1:M3 K)+y•C+z•C ^ 2) 2 0=0
          rw [hcol.2.2];exact sub_self z
      have hD1:∀ i:Fin 3,D i 1=0:=by
        intro i;have h:=congrFun (congrFun hDC i) 0;simp [C,S_mo_378037.comp,mul_apply,fs3,hD0] at h;exact h
      have hD2:∀ i:Fin 3,D i 2=0:=by
        intro i;have h:=congrFun (congrFun hDC i) 1;simp [C,S_mo_378037.comp,mul_apply,fs3,hD0,hD1] at h;exact h
      have hDzero:D=0:=by
        ext i j;fin_cases j
        · exact hD0 i
        · exact hD1 i
        · exact hD2 i
      exact sub_eq_zero.mp hDzero
  · intro hM B hB
    exact L125 T M B hM (L122 T le_top hB)
lemma L65 [Finite K] (F:Subfield K) {T:Shape K} (hT:T.Over F)
    (τ : RingAut K) (hτF:∀ x∈F,τ x=x) {M:M3 K} (hM:M∈T.ring ⊤) :
    M.map ⇑τ∈T.ring ⊤ := by
  cases T with
  | col =>
    obtain ⟨x,y,z,_,_,_,rfl⟩:=(L62 ⊤ M).mp hM;rw [L62 ⊤]
    refine ⟨τ x,τ y,τ z,trivial,trivial,trivial,?_⟩
    ext i j;fin_cases i <;> fin_cases j <;> simp
  | row =>
    obtain ⟨x,y,z,_,_,_,rfl⟩:=(L63 ⊤ M).mp hM;rw [L63 ⊤]
    refine ⟨τ x,τ y,τ z,trivial,trivial,trivial,?_⟩
    ext i j;fin_cases i <;> fin_cases j <;> simp
  | cyclic a b c =>
    rcases hT with ⟨ha,hb,hc,_⟩
    obtain ⟨x,y,z,_,_,_,rfl⟩:=(L37 ⊤ trivial trivial trivial M).mp hM;rw [L37 ⊤ trivial trivial trivial]
    have hCmap:(comp a b c).map ⇑τ = comp a b c:=by
      ext i j;fin_cases i <;> fin_cases j <;> simp [S_mo_378037.comp,hτF a ha,hτF b hb,hτF c hc]
    refine ⟨τ x,τ y,τ z,trivial,trivial,trivial,?_⟩
    rw [L108,L108,L101,L101,L101,
      L114,L107,hCmap]
lemma L25 [Finite K] (F:Subfield K) {T:Shape K} (hT:T.Over F)
    {M:M3 K} (hM:M∈T.ring F) :
    M.map ⇑(L103 F)=M:=by
  have hF:=((L86 F hT M).mp hM).2
  ext i j;exact (L9 F (M i j)).mpr (hF i j)
lemma L72 [Finite K] (F:Subfield K) {T:Shape K} (hT:T.Over F)
    (g:GL (Fin 3) K) (hg:(g:M3 K)∈T.ring ⊤) :
    norm (L103 F) g∈T.ring F:=by
  set σ := L103 F
  set r:=orderOf σ
  have hσ_fix:∀ (k:ℕ) (x:K),x∈F → (σ ^ k) x=x:=by
    intro k;induction k with
    | zero => intro x _;simp
    | succ k ih =>
      intro x hx;rw [L20,ih x hx];exact (L9 F x).mpr hx
  have hterm_top:∀ k:ℕ,((g:M3 K).map ⇑(σ ^ k))∈T.ring ⊤ :=
    fun k => L65 F hT (σ ^ k) (hσ_fix k) hg
  have hnorm_top:norm σ g∈T.ring ⊤ := by
    unfold S_mo_378037.norm
    have hprod:∀ l:List (M3 K),(∀ A∈l,A∈T.ring ⊤) → l.prod∈T.ring ⊤ := by
      intro l;induction l with
      | nil => intro _;exact one_mem _
      | cons A tl ih =>
        intro hl;rw [List.prod_cons]
        exact mul_mem (hl A (List.mem_cons_self ..)) (ih fun B hB => hl B (List.mem_cons_of_mem _ hB))
    refine hprod _ ?_
    intro A hA;rw [List.mem_map] at hA
    rcases hA with ⟨i,_,rfl⟩
    exact hterm_top i
  rw [L86 F hT]
  refine ⟨hnorm_top,fun i j => ?_⟩
  rw [← L9];change ((norm σ g).map ⇑σ) i j=(norm σ g) i j
  refine congrFun (congrFun ?_ i) j
  have hmap_prod:∀ l:List (M3 K),
      (l.prod).map ⇑σ = (l.map fun A => A.map ⇑σ).prod:=by
    intro l;induction l with
    | nil => simp [L114]
    | cons A tl ih => rw [List.prod_cons,L112,ih,List.map_cons,List.prod_cons]
  unfold S_mo_378037.norm
  rw [hmap_prod,List.map_map]
  have hcomp:∀ k:ℕ,((g:M3 K).map ⇑(σ ^ k)).map ⇑σ =
      (g:M3 K).map ⇑(σ ^ (k+1)):=fun k => by
    rw [L105,← pow_succ']
  have hlist_eq:(List.range r).map (fun k => ((g:M3 K).map ⇑(σ ^ k)).map ⇑σ) =
      (List.range r).map (fun k => (g:M3 K).map ⇑(σ ^ (k+1))):=by
    refine List.map_congr_left fun k _ => hcomp k
  change ((List.range r).map (fun k => ((g:M3 K).map ⇑(σ ^ k)).map ⇑σ)).prod=_
  rw [hlist_eq]
  have hA_top:((List.range r).map (fun k => (g:M3 K).map ⇑(σ ^ k))).prod∈T.ring ⊤ :=
    hnorm_top
  have hcomm_g:((List.range r).map (fun k => (g:M3 K).map ⇑(σ ^ k))).prod *
      (g:M3 K) =
      (g:M3 K) *
      ((List.range r).map (fun k => (g:M3 K).map ⇑(σ ^ k))).prod :=
    L125 T _ _ hA_top hg
  have h1:(g:M3 K) *
      ((List.range r).map (fun k => (g:M3 K).map ⇑(σ ^ (k+1)))).prod =
      ((List.range (r+1)).map (fun k => (g:M3 K).map ⇑(σ ^ k))).prod:=by
    rw [List.range_succ_eq_map,List.map_cons,List.prod_cons,List.map_map];rfl
  have h2:((List.range (r+1)).map (fun k => (g:M3 K).map ⇑(σ ^ k))).prod =
      ((List.range r).map (fun k => (g:M3 K).map ⇑(σ ^ k))).prod *
      (g:M3 K):=by
    rw [List.range_succ,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,
      pow_orderOf_eq_one]
    simp
  have h3:(g:M3 K) *
      ((List.range r).map (fun k => (g:M3 K).map ⇑(σ ^ (k+1)))).prod =
      (g:M3 K) *
      ((List.range r).map (fun k => (g:M3 K).map ⇑(σ ^ k))).prod:=by
    rw [h1,h2,hcomm_g]
  have h4:=congrArg (fun X => ((g⁻¹ : GL (Fin 3) K):M3 K)*X) h3
  simp only [← ma,← uvm,inv_mul_cancel,uvo,Matrix.one_mul] at h4;exact h4
lemma L66 (σ : RingAut K) (g:GL (Fin 3) K):(norm σ g).det≠0:=by
  unfold S_mo_378037.norm
  have h:∀ l:List (M3 K),(∀ A∈l,A.det≠0) → l.prod.det≠0:=by
    intro l;induction l with
    | nil => intro _;simp
    | cons A tl ih =>
      intro hl;rw [List.prod_cons,det_mul]
      exact mul_ne_zero (hl A (List.mem_cons_self ..)) (ih fun B hB => hl B (List.mem_cons_of_mem _ hB))
  refine h _ ?_
  intro A hA;rw [List.mem_map] at hA
  rcases hA with ⟨i,_,rfl⟩
  rw [show ((g:M3 K).map ⇑(σ ^ i)).det =
      (σ ^ i) (g:M3 K).det from
      (RingHom.map_det (σ ^ i).toRingHom (g:M3 K)).symm]
  have hgd:(g:M3 K).det≠0 :=
    (isUnit_iff_isUnit_det _ |>.mp g.isUnit).ne_zero
  exact map_ne_zero_of_mem_nonZeroDivisors _ (σ ^ i).injective (mem_nonZeroDivisors_of_ne_zero hgd)
lemma L76 (C:M3 K) (r s:K) :
    (C - r•(1:M3 K))*(C - s•1) =
      (r*s)•1+(-(r+s))•C+(1:K)•C ^ 2:=by
  rw [sub_mul,mul_sub,mul_sub,smul_mul_assoc,Matrix.mul_smul,Matrix.mul_smul,
    smul_mul_assoc,one_mul,mul_one,← sq,smul_smul]
  ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul];ring
def L55 (T:Shape K):Subalgebra K (M3 K) where
  carrier:=(T.ring ⊤ : Set (M3 K))
  mul_mem':=fun ha hb => mul_mem ha hb
  one_mem':=one_mem (T.ring ⊤)
  add_mem':=fun ha hb => add_mem ha hb
  zero_mem':=zero_mem (T.ring ⊤)
  algebraMap_mem':=fun c => by
    change scalar (Fin 3) c∈T.ring ⊤;exact srsc (Or.inl ⟨c,trivial,rfl⟩)
lemma L10 (T:Shape K) :
    Module.finrank K (L55 T)=3:=by
  let bFun:Fin 3 → L55 T:=match T with
    | .col => ![⟨1,one_mem _⟩,⟨E13 K,srsc (Or.inr (Or.inl rfl))⟩,
        ⟨E23 K,srsc (Or.inr (Or.inr rfl))⟩]
    | .row => ![⟨1,one_mem _⟩,⟨E12 K,srsc (Or.inr (Or.inl rfl))⟩,
        ⟨E13 K,srsc (Or.inr (Or.inr rfl))⟩]
    | .cyclic a b c => ![⟨1,one_mem _⟩,⟨comp a b c,srsc (Or.inr rfl)⟩,
        ⟨comp a b c ^ 2,pow_mem (srsc (Or.inr rfl):comp a b c∈(Shape.cyclic a b c).ring ⊤) 2⟩]
  have hli:LinearIndependent K bFun:=by
    rw [Fintype.linearIndependent_iff];intro v hv
    have hv' : ∑ i:Fin 3,v i•(bFun i:M3 K)=0:=by
      have h1:=congrArg Subtype.val hv;rw [AddSubmonoidClass.coe_finsetSum] at h1;exact h1
    cases T with
    | col =>
      simp only [fs3,bFun,cons_val_zero,cons_val_one,Matrix.cons_val_two,
        Matrix.tail_cons,head_cons] at hv'
      have h00:=congrFun (congrFun hv' 0) 0;have h02:=congrFun (congrFun hv' 0) 2;have h12:=congrFun (congrFun hv' 1) 2;simp [E13,E23] at h00 h02 h12
      intro i;fin_cases i <;> assumption
    | row =>
      simp only [fs3,bFun,cons_val_zero,cons_val_one,Matrix.cons_val_two,
        Matrix.tail_cons,head_cons] at hv'
      have h00:=congrFun (congrFun hv' 0) 0;have h01:=congrFun (congrFun hv' 0) 1;have h02:=congrFun (congrFun hv' 0) 2;simp [E12,E13] at h00 h01 h02
      intro i;fin_cases i <;> assumption
    | cyclic a b c =>
      simp only [fs3,bFun,cons_val_zero,cons_val_one,Matrix.cons_val_two,
        Matrix.tail_cons,head_cons] at hv'
      have hcol:=L57 a b c (v 0) (v 1) (v 2)
      have h0:v 0=0:=by
        have:=congrFun (congrFun hv' 0) 0;rwa [hcol.1] at this
      have h1:v 1=0:=by
        have:=congrFun (congrFun hv' 1) 0;rwa [hcol.2.1] at this
      have h2:v 2=0:=by
        have:=congrFun (congrFun hv' 2) 0;rwa [hcol.2.2] at this
      intro i;fin_cases i <;> assumption
  have hsp:Submodule.span K (Set.range bFun) = ⊤ := by
    rw [eq_top_iff];rintro ⟨M,hM⟩ _;rw [Submodule.mem_span_range_iff_exists_fun]
    cases T with
    | col =>
      obtain ⟨x,y,z,_,_,_,rfl⟩:=(L62 ⊤ M).mp hM
      refine ⟨![x,y,z],Subtype.ext ?_⟩
      rw [AddSubmonoidClass.coe_finsetSum,fs3];change x•(1:M3 K)+y•E13 K+z•E23 K = !![x,0,y;0,x,z;0,0,x];rw [L120]
      ext i j;fin_cases i <;> fin_cases j <;> simp [E13,E23,scalar_apply]
    | row =>
      obtain ⟨x,y,z,_,_,_,rfl⟩:=(L63 ⊤ M).mp hM
      refine ⟨![x,y,z],Subtype.ext ?_⟩
      rw [AddSubmonoidClass.coe_finsetSum,fs3];change x•(1:M3 K)+y•E12 K+z•E13 K = !![x,y,z;0,x,0;0,0,x];rw [L117]
      ext i j;fin_cases i <;> fin_cases j <;> simp [E12,E13,scalar_apply]
    | cyclic a b c =>
      obtain ⟨x,y,z,_,_,_,rfl⟩:=(L37 ⊤ trivial trivial trivial M).mp hM
      refine ⟨![x,y,z],Subtype.ext ?_⟩
      rw [AddSubmonoidClass.coe_finsetSum,fs3];rfl
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli (le_of_eq hsp.symm)),Fintype.card_fin]
set_option maxHeartbeats 800000 in
lemma L84 [Finite K] (F:Subfield K) {T:Shape K} (hT:T.Over F)
    (u:GL (Fin 3) K) (hu:(u:M3 K)∈T.ring ⊤)
    (hnorm:norm (L103 F) u=1) :
    ∃ v:GL (Fin 3) K,(v:M3 K)∈T.ring ⊤ ∧
      u=v*(galGL (L103 F) v)⁻¹ := by
  classical
  set σ := L103 F
  set r:=orderOf σ
  set R:=L55 T
  have hσF:∀ x∈F,σ x=x:=fun x hx => (L9 F x).mpr hx
  let Φ : R →+ R :=
    { toFun:=fun x => ⟨(u:M3 K)*x.1.map ⇑σ,
        mul_mem hu (L65 F hT σ hσF x.2)⟩
      map_zero':=by apply Subtype.ext;simp [Matrix.map_zero]
      map_add':=fun x y => by apply Subtype.ext;simp [L108,mul_add] }
  have hΦ_smul:∀ (c:K) (x:R),Φ (c•x) = σ c•Φ x:=fun c x => by
    apply Subtype.ext
    change (u:M3 K)*(c•x.1).map ⇑σ =
      σ c•((u:M3 K)*x.1.map ⇑σ)
    rw [L101,Matrix.mul_smul]
  have hΦ_iter:∀ (k:ℕ) (x:R),(Φ^[k] x).1 =
      ((List.range k).map fun i => (u:M3 K).map ⇑(σ ^ i)).prod*x.1.map ⇑(σ ^ k):=by
    intro k;induction k with
    | zero => intro x;simp
    | succ k ih =>
      intro x;rw [Function.iterate_succ_apply'];change (u:M3 K)*(Φ^[k] x).1.map ⇑σ = _;rw [ih x,L112,L105,← pow_succ']
      have hmap_prod:∀ l:List (M3 K),
          (l.prod).map ⇑σ = (l.map fun A => A.map ⇑σ).prod:=by
        intro l;induction l with
        | nil => simp [L114]
        | cons A tl ih' => rw [List.prod_cons,L112,ih',List.map_cons,List.prod_cons]
      rw [hmap_prod,List.map_map,← ma]
      congr 1
      rw [List.range_succ_eq_map,List.map_cons,List.prod_cons,List.map_map]
      congr 1
      refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
      change ((u:M3 K).map ⇑(σ ^ i)).map ⇑σ = (u:M3 K).map ⇑(σ ^ (i+1));rw [L105,← pow_succ']
  have hΦ_pow:∀ x:R,Φ^[r] x=x:=by
    intro x;apply Subtype.ext;rw [hΦ_iter r x];change norm σ u*x.1.map ⇑(σ ^ r)=x.1;rw [hnorm,one_mul,pow_orderOf_eq_one];simp
  have hdesc:=L77 F Φ hΦ_smul hΦ_pow
  letI:Module F R:=Module.compHom R F.subtype
  set V0:Submodule F R :=
    { carrier := {x:R | Φ x=x}
      add_mem':=fun {a b} ha hb => by change Φ (a+b)=a+b;rw [map_add,ha,hb]
      zero_mem':=map_zero Φ
      smul_mem':=fun c x hx => by
        change Φ ((c:K)•x)=(c:K)•x
        rw [hΦ_smul,hσF c.1 c.2,hx] }
  have hspan:Submodule.span K (V0:Set R) = ⊤ := hdesc.1
  have hdimV0:Module.finrank F V0=3:=by
    rw [hdesc.2,L10 T]
  have hfinish:∀ v:R,v∈V0 → v.1.det≠0 →
      ∃ vg:GL (Fin 3) K,(vg:M3 K)∈T.ring ⊤∧u=vg*(galGL σ vg)⁻¹ := by
    intro v hv hdet;let vg:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero v.1 hdet
    refine ⟨vg,v.2,?_⟩
    apply eq_mul_inv_of_mul_eq;apply Units.ext
    have hΦv:(u:M3 K)*v.1.map ⇑σ = v.1:=congrArg Subtype.val hv
    exact hΦv
  have hexists_mul_ne:∀ A:M3 K,A≠0 → ∃ v∈V0,A*v.1≠0:=by
    intro A hA
    by_contra h
    push Not at h
    have h1:(⟨1,one_mem _⟩:R)∈Submodule.span K (V0:Set R):=by rw [hspan];trivial
    have hmul0:∀ x∈Submodule.span K (V0:Set R),A*x.1=0:=by
      intro x hx
      refine Submodule.span_induction (p:=fun x _ => A*x.1=0) ?_ ?_ ?_ ?_ hx
      · exact fun y hy => h y hy
      · simp
      · intro x y _ _ hx' hy';change A*(x.1+y.1)=0;rw [mul_add,hx',hy',add_zero]
      · intro c x _ hx';change A*(c•x.1)=0;rw [Matrix.mul_smul,hx',smul_zero]
    have:=hmul0 ⟨1,one_mem _⟩ h1
    rw [mul_one] at this;exact hA this
  have hmul_V0:∀ (A:M3 K) (hA:A∈T.ring F),∀ v∈V0,
      (⟨A*v.1,mul_mem (L122 T le_top hA) v.2⟩:R)∈V0:=by
    intro A hA v hv;apply Subtype.ext;change (u:M3 K)*(A*v.1).map ⇑σ = A*v.1
    rw [L112,L25 F hT hA,← ma,
      L125 T (u:M3 K) A hu (L122 T le_top hA),ma]
    have hΦv:(u:M3 K)*v.1.map ⇑σ = v.1:=congrArg Subtype.val hv
    rw [hΦv]
  cases T with
  | col =>
    have h1:(⟨1,one_mem _⟩:R)∈Submodule.span K (V0:Set R):=by rw [hspan];trivial
    have hex:∃ v∈V0,v.1 0 0≠0:=by
      by_contra h;push Not at h
      have h0:∀ x∈Submodule.span K (V0:Set R),x.1 0 0=0:=by
        intro x hx
        refine Submodule.span_induction (p:=fun x _ => x.1 0 0=0) ?_ ?_ ?_ ?_ hx
        · exact fun y hy => h y hy
        · simp
        · intro x y _ _ hx' hy';change x.1 0 0+y.1 0 0=0;rw [hx',hy',add_zero]
        · intro c x _ hx';change c*x.1 0 0=0;rw [hx',mul_zero]
      have:=h0 ⟨1,one_mem _⟩ h1
      simp at this
    rcases hex with ⟨v,hv,hv00⟩
    obtain ⟨x,y,z,_,_,_,hveq⟩:=(L62 ⊤ v.1).mp v.2
    have hdet:v.1.det≠0:=by
      rw [hveq,L106]
      have hx:x≠0:=by simpa [hveq] using hv00
      exact pow_ne_zero 3 hx
    exact hfinish v hv hdet
  | row =>
    have h1:(⟨1,one_mem _⟩:R)∈Submodule.span K (V0:Set R):=by rw [hspan];trivial
    have hex:∃ v∈V0,v.1 0 0≠0:=by
      by_contra h;push Not at h
      have h0:∀ x∈Submodule.span K (V0:Set R),x.1 0 0=0:=by
        intro x hx
        refine Submodule.span_induction (p:=fun x _ => x.1 0 0=0) ?_ ?_ ?_ ?_ hx
        · exact fun y hy => h y hy
        · simp
        · intro x y _ _ hx' hy';change x.1 0 0+y.1 0 0=0;rw [hx',hy',add_zero]
        · intro c x _ hx';change c*x.1 0 0=0;rw [hx',mul_zero]
      have:=h0 ⟨1,one_mem _⟩ h1
      simp at this
    rcases hex with ⟨v,hv,hv00⟩
    obtain ⟨x,y,z,_,_,_,hveq⟩:=(L63 ⊤ v.1).mp v.2
    have hdet:v.1.det≠0:=by
      rw [hveq,L110]
      have hx:x≠0:=by simpa [hveq] using hv00
      exact pow_ne_zero 3 hx
    exact hfinish v hv hdet
  | cyclic a b c =>
    rcases hT with ⟨ha,hb,hc,_⟩
    set C:=comp a b c
    have hC_mem:C∈(Shape.cyclic a b c).ring F:=srsc (Or.inr rfl)
    have hsc_mem:∀ s∈F,s•(1:M3 K)∈(Shape.cyclic a b c).ring F:=by
      intro s hs
      have h1:s•(1:M3 K)=scalar (Fin 3) s:=by
        ext i j;fin_cases i <;> fin_cases j <;> simp [scalar_apply]
      rw [h1];exact srsc (Or.inl ⟨s,hs,rfl⟩)
    have hfrom_inj:∀ v∈V0,
        (∀ x y z:K,x∈F → y∈F → z∈F →
          (x•(1:M3 K)+y•C+z•C ^ 2)*v.1=0 →
            x=0∧y=0∧z=0) →
        v.1.det≠0:=by
      intro v hv hinj
      let ψ : (Fin 3 → F) →ₗ[F] V0 :=
        { toFun:=fun w =>
            let A:=(w 0:K)•(1:M3 K)+(w 1:K)•C+(w 2:K)•C ^ 2
            have hA:A∈(Shape.cyclic a b c).ring F :=
              (L37 F ha hb hc A).mpr ⟨w 0,w 1,w 2,(w 0).2,(w 1).2,(w 2).2,rfl⟩
            ⟨⟨A*v.1,mul_mem (L122 _ le_top hA) v.2⟩,hmul_V0 A hA v hv⟩
          map_add':=fun w₁ w₂ => by
            apply Subtype.ext;apply Subtype.ext
            change (((w₁ 0:K)+(w₂ 0:K))•(1:M3 K) +
              ((w₁ 1:K)+(w₂ 1:K))•C+((w₁ 2:K)+(w₂ 2:K))•C ^ 2)*v.1 =
              ((w₁ 0:K)•1+(w₁ 1:K)•C+(w₁ 2:K)•C ^ 2)*v.1 +
              ((w₂ 0:K)•1+(w₂ 1:K)•C+(w₂ 2:K)•C ^ 2)*v.1
            simp only [add_smul,add_mul];abel
          map_smul':=fun s w => by
            apply Subtype.ext;apply Subtype.ext
            change (((s:K)*(w 0:K))•(1:M3 K) +
              ((s:K)*(w 1:K))•C+((s:K)*(w 2:K))•C ^ 2)*v.1 =
              (s:K)•(((w 0:K)•1+(w 1:K)•C+(w 2:K)•C ^ 2)*v.1)
            simp only [mul_smul,← smul_add,smul_mul_assoc] }
      have hψ_inj:Function.Injective ψ := by
        rw [injective_iff_map_eq_zero];intro w hw
        have hw':((w 0:K)•(1:M3 K)+(w 1:K)•C+(w 2:K)•C ^ 2)*v.1=0 :=
          congrArg (fun x:V0 => x.1.1) hw
        obtain ⟨h0,h1,h2⟩:=hinj (w 0) (w 1) (w 2) (w 0).2 (w 1).2 (w 2).2 hw'
        ext i;fin_cases i
        · exact h0
        · exact h1
        · exact h2
      have hψ_surj:Function.Surjective ψ := by
        let _:Fintype F:=Fintype.ofFinite F;let _:Fintype V0:=Fintype.ofFinite V0
        letI:Module F V0:=V0.module
        haveI:Module.Free F V0:=Module.Free.of_divisionRing F V0
        let bV0:=Module.finBasisOfFinrankEq F V0 hdimV0
        have hcard:Fintype.card (Fin 3 → F)=Fintype.card V0 :=
          (Fintype.card_congr bV0.equivFun.toEquiv).symm
        exact ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj,hcard⟩).2
      have h1:(⟨1,one_mem _⟩:R)∈Submodule.span K (V0:Set R):=by rw [hspan];trivial
      have hmul_div:∀ x∈Submodule.span K (V0:Set R),∃ M:M3 K,M*v.1=x.1:=by
        intro x hx
        refine Submodule.span_induction (p:=fun x _ => ∃ M:M3 K,M*v.1=x.1) ?_ ?_ ?_ ?_ hx
        · intro y hy
          obtain ⟨w,hw⟩:=hψ_surj ⟨y,hy⟩
          exact ⟨(w 0:K)•1+(w 1:K)•C+(w 2:K)•C ^ 2,congrArg (fun z:V0 => z.1.1) hw⟩
        · exact ⟨0,zero_mul _⟩
        · rintro x y _ _ ⟨M₁,hM₁⟩ ⟨M₂,hM₂⟩
          exact ⟨M₁+M₂,by rw [add_mul,hM₁,hM₂];rfl⟩
        · rintro s x _ ⟨M,hM⟩
          exact ⟨s•M,by rw [smul_mul_assoc,hM];rfl⟩
      obtain ⟨M,hM⟩:=hmul_div ⟨1,one_mem _⟩ h1;intro hdet0
      have h10:(1:K)=0:=by
        calc (1:K)=(1:M3 K).det:=by simp
          _=(M*v.1).det:=by rw [hM]
          _=M.det*v.1.det:=det_mul _ _
          _=0:=by rw [hdet0,mul_zero]
      exact one_ne_zero h10
    have hC_indep:∀ x y z:K,
        x•(1:M3 K)+y•C+z•C ^ 2=0 → x=0∧y=0∧z=0:=by
      intro x y z h0;have hcol:=L57 a b c x y z
      refine ⟨?_,?_,?_⟩
      · have:=congrFun (congrFun h0 0) 0;rwa [hcol.1] at this
      · have:=congrFun (congrFun h0 1) 0;rwa [hcol.2.1] at this
      · have:=congrFun (congrFun h0 2) 0;rwa [hcol.2.2] at this
    let fval:K → K:=fun t => t ^ 3 - c*t ^ 2 - b*t - a
    have hC_cube:C ^ 3=a•(1:M3 K)+b•C+c•C ^ 2:=L128 a b c
    have hlin_fac:∀ t:K,
        (C - t•(1:M3 K)) *
          (C ^ 2+(t - c)•C+(t ^ 2 - c*t - b)•1) =
        (-fval t)•(1:M3 K):=by
      intro t;have hC12:C*C ^ 2=C ^ 3:=(pow_succ' C 2).symm;simp only [sub_mul,mul_add,Matrix.mul_smul,smul_mul_assoc,one_mul,mul_one,← sq,hC12,hC_cube]
      ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,fval];ring
    by_cases hroot:∃ r0∈F,fval r0=0
    · rcases hroot with ⟨r0,hr0F,hr0⟩
      let p:K:=r0 - c;let q:K:=r0 ^ 2 - c*r0 - b;have hpF:p∈F:=F.sub_mem hr0F hc;have hqF:q∈F:=F.sub_mem (F.sub_mem (F.pow_mem hr0F 2) (F.mul_mem hc hr0F)) hb
      let gval:K → K:=fun t => t ^ 2+p * t+q
      let G:M3 K:=C ^ 2+p•C+q•1
      have hG_mem:G∈(Shape.cyclic a b c).ring F:=by
        rw [L37 F ha hb hc]
        exact ⟨q,p,1,hqF,hpF,F.one_mem,by simp [G];abel⟩
      have hCG:(C - r0•(1:M3 K))*G=0:=by
        have h:=hlin_fac r0;rw [hr0,neg_zero,zero_smul] at h;exact h
      have hG_ne:G≠0:=by
        intro h0
        have:=hC_indep q p 1 (by simpa [G,add_comm,add_left_comm,add_assoc] using h0)
        exact one_ne_zero this.2.2
      have hcase_double:∀ r1 s1:K,r1∈F → s1∈F → r1≠s1 →
          (C - r1•(1:M3 K))*(C - s1•1) ^ 2=0 →
          ∃ v∈V0,v.1.det≠0:=by
        intro r1 s1 hr1F hs1F hne hfac;let d:=r1 - s1;have hd0:d≠0:=sub_ne_zero.mpr hne;have hdF:d∈F:=F.sub_mem hr1F hs1F;let e1:M3 K:=(d ^ 2)⁻¹•(C - s1•1) ^ 2;let e2:M3 K:=1 - e1;let N:M3 K:=e2*(C - s1•1)
        have he1F:e1∈(Shape.cyclic a b c).ring F:=by
          have h1:(C - s1•(1:M3 K)) ^ 2 =
              s1 ^ 2•1+(-2*s1)•C+(1:K)•C ^ 2:=by
            rw [sq,L76]
            ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
          have h2F:(2:K)∈F:=by rw [← one_add_one_eq_two];exact F.add_mem F.one_mem F.one_mem
          rw [L37 F ha hb hc]
          refine ⟨(d ^ 2)⁻¹*s1 ^ 2,(d ^ 2)⁻¹*(-2*s1),(d ^ 2)⁻¹,
            F.mul_mem (F.inv_mem (F.pow_mem hdF 2)) (F.pow_mem hs1F 2),
            F.mul_mem (F.inv_mem (F.pow_mem hdF 2)) (F.mul_mem (F.neg_mem h2F) hs1F),
            F.inv_mem (F.pow_mem hdF 2),?_⟩
          dsimp [e1];rw [h1,smul_add,smul_add,smul_smul,smul_smul,smul_smul,mul_one]
        have he2F:e2∈(Shape.cyclic a b c).ring F:=sub_mem (one_mem _) he1F;have hNF:N∈(Shape.cyclic a b c).ring F:=mul_mem he2F (sub_mem hC_mem (hsc_mem s1 hs1F))
        have he1_C:e1*C=r1•e1:=by
          have h0:e1*(C - r1•1)=0:=by
            dsimp [e1];rw [smul_mul_assoc]
            have hcomm:(C - s1•(1:M3 K)) ^ 2*(C - r1•1) =
                (C - r1•1)*(C - s1•1) ^ 2 :=
              L125 _ _ _ (L122 _ le_top (pow_mem (sub_mem hC_mem (hsc_mem s1 hs1F)) 2))
                (L122 _ le_top (sub_mem hC_mem (hsc_mem r1 hr1F)))
            rw [hcomm,hfac,smul_zero]
          rw [mul_sub,Matrix.mul_smul,mul_one,sub_eq_zero] at h0;exact h0
        have he1_idemp:e1*e1=e1:=by
          have h1:e1*(C - s1•1)=d•e1:=by
            rw [mul_sub,he1_C,Matrix.mul_smul,mul_one,← sub_smul]
          have h2:e1*(C - s1•1) ^ 2=(d ^ 2)•e1:=by
            rw [sq,← ma,h1,smul_mul_assoc,h1,smul_smul,sq]
          dsimp only [e1]
          conv_lhs => rhs;rw [show (d ^ 2)⁻¹•(C - s1•1) ^ 2=(d ^ 2)⁻¹•(C - s1•1) ^ 2 from rfl]
          rw [Matrix.mul_smul,h2,smul_smul,inv_mul_cancel₀ (pow_ne_zero 2 hd0),one_smul]
        have he1e2:e1*e2=0:=by dsimp [e2];rw [mul_sub,mul_one,he1_idemp,sub_self]
        have he2e1:e2*e1=0:=by dsimp [e2];rw [sub_mul,one_mul,he1_idemp,sub_self]
        have he2_idemp:e2*e2=e2:=by dsimp [e2];rw [mul_sub,mul_one,sub_mul,one_mul,he1_idemp];abel
        have hN2:N ^ 2=0:=by
          rw [sq];dsimp [N]
          have hcomm:(C - s1•(1:M3 K))*e2=e2*(C - s1•1) :=
            L125 _ _ _ (L122 _ le_top (sub_mem hC_mem (hsc_mem s1 hs1F))) (L122 _ le_top he2F)
          calc e2*(C - s1•1)*(e2*(C - s1•1))
              = e2*((C - s1•1)*e2)*(C - s1•1):=by simp only [ma]
            _=(e2*e2)*((C - s1•1)*(C - s1•1)):=by rw [hcomm];simp only [ma]
            _=e2*(d ^ 2•e1):=by
                rw [he2_idemp,← sq]
                congr 1;dsimp [e1];rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero 2 hd0),one_smul]
            _=0:=by rw [Matrix.mul_smul,he2e1,smul_zero]
        have he1_ne:e1≠0:=by
          intro h0
          have h1:(C - s1•(1:M3 K)) ^ 2=0:=by
            have:=congrArg (fun M => (d ^ 2)•M) h0
            dsimp [e1] at this;rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero 2 hd0),one_smul,smul_zero] at this;exact this
          have h2:s1 ^ 2•(1:M3 K)+(-2*s1)•C+(1:K)•C ^ 2=0:=by
            have heq:s1 ^ 2•(1:M3 K)+(-2*s1)•C+(1:K)•C ^ 2 =
                (C - s1•1) ^ 2:=by
              conv_rhs => rw [sq,L76]
              ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
            rw [heq,h1]
          exact one_ne_zero (hC_indep _ _ _ h2).2.2
        have hN_ne:N≠0:=by
          intro h0
          have h1:(C - r1•1)*(C - s1•1)=0:=by
            have h11:e1*(C - r1•1)=0:=by rw [mul_sub,he1_C,Matrix.mul_smul,mul_one,sub_self]
            have h21:e2*(C - r1•1)*(C - s1•1)=0:=by
              have hcomm:(C - r1•1)*(C - s1•1)=(C - s1•1)*(C - r1•1) :=
                L125 _ _ _ (L122 _ le_top (sub_mem hC_mem (hsc_mem r1 hr1F)))
                  (L122 _ le_top (sub_mem hC_mem (hsc_mem s1 hs1F)))
              rw [ma,hcomm,← ma];change N*(C - r1•1)=0;rw [h0,zero_mul]
            have hsplit:(1:M3 K)=e1+e2:=by dsimp [e2];abel
            calc (C - r1•1)*(C - s1•1)
                = (e1+e2)*(C - r1•1)*(C - s1•1):=by rw [← hsplit,one_mul]
              _=e1*(C - r1•1)*(C - s1•1)+e2*(C - r1•1)*(C - s1•1):=by simp [add_mul]
              _=0:=by rw [h11,zero_mul,h21,add_zero]
          have h2:(r1*s1)•(1:M3 K)+(-(r1+s1))•C+(1:K)•C ^ 2=0:=by
            rw [← L76 C r1 s1];exact h1
          exact one_ne_zero (hC_indep _ _ _ h2).2.2
        obtain ⟨w₁,hw₁V,hw₁ne⟩:=hexists_mul_ne e1 he1_ne;obtain ⟨w₂,hw₂V,hw₂ne⟩:=hexists_mul_ne N hN_ne;let v1:R:=⟨e1*w₁.1,mul_mem (L122 _ le_top he1F) w₁.2⟩;let v2:R:=⟨e2*w₂.1,mul_mem (L122 _ le_top he2F) w₂.2⟩
        have hv1V:v1∈V0:=hmul_V0 e1 he1F w₁ hw₁V;have hv2V:v2∈V0:=hmul_V0 e2 he2F w₂ hw₂V;let v:R:=v1+v2;have hvV:v∈V0:=V0.add_mem hv1V hv2V
        refine ⟨v,hvV,hfrom_inj v hvV fun x y z hxF hyF hzF hAv => ?_⟩
        let A:=x•(1:M3 K)+y•C+z•C ^ 2
        have hA_e1:e1*A=(x+y * r1+z * r1 ^ 2)•e1:=by
          have he1_C2:e1*C ^ 2=r1 ^ 2•e1:=by
            rw [sq,← ma,he1_C,smul_mul_assoc,he1_C,smul_smul,sq]
          dsimp [A];rw [mul_add,mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
            mul_one,he1_C,he1_C2]
          simp only [smul_smul,← add_smul]
        have he1_v:e1*v.1=v1.1:=by
          change e1*(e1*w₁.1+e2*w₂.1)=e1*w₁.1;rw [mul_add,← ma,← ma,he1_idemp,he1e2,zero_mul,add_zero]
        have he2_v:e2*v.1=v2.1:=by
          change e2*(e1*w₁.1+e2*w₂.1)=e2*w₂.1;rw [mul_add,← ma,← ma,he2e1,he2_idemp,zero_mul,zero_add]
        have h1_0:x+y * r1+z * r1 ^ 2=0:=by
          have h:=congrArg (fun M => e1*M) hAv
          rw [mul_zero,← ma,hA_e1,smul_mul_assoc,he1_v] at h
          by_contra hne0
          have h':=congrArg (fun M => (x+y * r1+z * r1 ^ 2)⁻¹•M) h
          rw [smul_smul,inv_mul_cancel₀ hne0,one_smul,smul_zero] at h';exact hw₁ne h'
        have hA_e2:e2*A=(x+y * s1+z * s1 ^ 2)•e2+(y+2 * z*s1)•N:=by
          have hCeq:e2*C=s1•e2+N:=by
            dsimp [N];rw [mul_sub,Matrix.mul_smul,mul_one];abel
          have hC2eq:e2*C ^ 2=s1 ^ 2•e2+(2*s1)•N:=by
            have hN_C:N*C=s1•N:=by
              have h0:N*(C - s1•1)=0:=by
                have h1:N*(C - s1•1)=N ^ 2:=by
                  rw [sq];change e2*(C - s1•1)*(C - s1•1)=e2*(C - s1•1)*(e2*(C - s1•1))
                  have hcomm:(C - s1•1)*e2=e2*(C - s1•1) :=
                    L125 _ _ _ (L122 _ le_top (sub_mem hC_mem (hsc_mem s1 hs1F))) (L122 _ le_top he2F)
                  calc e2*(C - s1•1)*(C - s1•1)
                      = (e2*e2)*(C - s1•1)*(C - s1•1):=by rw [he2_idemp]
                    _=e2*(e2*(C - s1•1))*(C - s1•1):=by simp only [ma]
                    _=e2*((C - s1•1)*e2)*(C - s1•1):=by rw [hcomm]
                    _=e2*(C - s1•1)*(e2*(C - s1•1)):=by simp only [ma]
                rw [h1,hN2]
              rw [mul_sub,Matrix.mul_smul,mul_one,sub_eq_zero] at h0;exact h0
            rw [sq,← ma,hCeq,add_mul,smul_mul_assoc,hCeq,hN_C,smul_add,smul_smul,← sq]
            ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
          dsimp [A];rw [mul_add,mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,mul_one,hCeq,hC2eq]
          ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
        have hNv2:N*v2.1=N*w₂.1:=by
          dsimp [v2]
          have hNe2:N*e2=N:=by
            dsimp [N]
            have hcomm:(C - s1•1)*e2=e2*(C - s1•1) :=
              L125 _ _ _ (L122 _ le_top (sub_mem hC_mem (hsc_mem s1 hs1F))) (L122 _ le_top he2F)
            rw [ma,hcomm,← ma,he2_idemp]
          rw [← ma,hNe2]
        have hN_v:N*v.1=N*w₂.1:=by
          have hNe2:N*e2=N:=by
            dsimp [N]
            have hcomm:(C - s1•1)*e2=e2*(C - s1•1) :=
              L125 _ _ _ (L122 _ le_top (sub_mem hC_mem (hsc_mem s1 hs1F))) (L122 _ le_top he2F)
            rw [ma,hcomm,← ma,he2_idemp]
          calc N*v.1=(N*e2)*v.1:=by rw [hNe2]
            _=N*(e2*v.1):=by rw [ma]
            _=N*v2.1:=by rw [he2_v]
            _=N*w₂.1:=hNv2
        have h2_0:x+y * s1+z * s1 ^ 2=0:=by
          have h:=congrArg (fun M => N*M) hAv
          rw [mul_zero,← ma] at h
          have hNA:N*A=(x+y * s1+z * s1 ^ 2)•N:=by
            have hNe2:N*e2=N:=by
              dsimp [N]
              have hcomm:(C - s1•1)*e2=e2*(C - s1•1) :=
                L125 _ _ _ (L122 _ le_top (sub_mem hC_mem (hsc_mem s1 hs1F))) (L122 _ le_top he2F)
              rw [ma,hcomm,← ma,he2_idemp]
            rw [← hNe2,ma,hA_e2,mul_add,Matrix.mul_smul,Matrix.mul_smul,hNe2,← sq,hN2,smul_zero,add_zero]
          rw [hNA,smul_mul_assoc,hN_v] at h
          by_contra hne0
          have h':=congrArg (fun M => (x+y * s1+z * s1 ^ 2)⁻¹•M) h
          rw [smul_smul,inv_mul_cancel₀ hne0,one_smul,smul_zero] at h';exact hw₂ne h'
        have h3_0:y+2 * z*s1=0:=by
          have h:=congrArg (fun M => e2*M) hAv
          rw [mul_zero,← ma,hA_e2,h2_0,zero_smul,zero_add,smul_mul_assoc,
            hN_v] at h
          by_contra hne0
          have h':=congrArg (fun M => (y+2 * z*s1)⁻¹•M) h
          rw [smul_smul,inv_mul_cancel₀ hne0,one_smul,smul_zero] at h';exact hw₂ne h'
        have hz0:z=0:=by
          have hsub:z*(r1 - s1) ^ 2=0:=by linear_combination h1_0 - h2_0 - (r1 - s1)*h3_0
          exact (mul_eq_zero.mp hsub).resolve_right (pow_ne_zero 2 hd0)
        have hy0:y=0:=by linear_combination h3_0 - 2*s1*hz0
        have hx0:x=0:=by linear_combination h2_0 - s1*hy0 - s1 ^ 2*hz0
        exact ⟨hx0,hy0,hz0⟩
      by_cases hgr0:gval r0=0
      ·
        let s0:K := -(p+r0);have hs0F:s0∈F:=F.neg_mem (F.add_mem hpF hr0F)
        have hGfac:G=(C - r0•1)*(C - s0•1):=by
          have hqeq:q=r0*s0:=by dsimp [s0];linear_combination hgr0
          dsimp [G];rw [L76]
          ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,hqeq,s0];ring
        by_cases hsr:s0=r0
        ·
          let N:=C - r0•(1:M3 K)
          have hN3:N ^ 3=0:=by
            rw [pow_succ',sq]
            calc N*((C - r0•1)*(C - r0•1))=(C - r0•1)*((C - r0•1)*(C - s0•1)):=by rw [hsr]
              _=(C - r0•1)*G:=by rw [← hGfac]
              _=0:=hCG
          have hN2_ne:N ^ 2≠0:=by
            intro h0
            have h1:r0 ^ 2•(1:M3 K)+(-2*r0)•C+(1:K)•C ^ 2=0:=by
              have heq:r0 ^ 2•(1:M3 K)+(-2*r0)•C+(1:K)•C ^ 2=N ^ 2:=by
                conv_rhs => rw [sq];dsimp [N];rw [L76]
                ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
              rw [heq,h0]
            exact one_ne_zero (hC_indep _ _ _ h1).2.2
          obtain ⟨v,hvV,hvne⟩:=hexists_mul_ne (N ^ 2) hN2_ne
          refine hfinish v hvV (hfrom_inj v hvV fun x y z hxF hyF hzF hAv => ?_)
          let x':=x+y * r0+z * r0 ^ 2;let y':=y+2 * z*r0;let z':=z
          have hAeq:x•(1:M3 K)+y•C+z•C ^ 2 =
              x'•1+y'•N+z'•N ^ 2:=by
            have hN2:N ^ 2=(r0*r0)•1+(-(r0+r0))•C+(1:K)•C ^ 2:=by
              rw [sq];exact L76 C r0 r0
            rw [hN2];dsimp [N,x',y',z']
            ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul];ring
          rw [hAeq] at hAv
          have hx':x'=0:=by
            have h:=congrArg (fun M => N ^ 2*M) hAv
            rw [mul_zero,← ma,mul_add,mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
              mul_one,show N ^ 2*N=N ^ 3 from (pow_succ N 2).symm,
              show N ^ 2*N ^ 2=N*N ^ 3 by rw [← pow_add,← pow_succ'],
              hN3,smul_zero,mul_zero,smul_zero,add_zero,add_zero,smul_mul_assoc] at h
            by_contra hne0
            have h':=congrArg (fun M => x'⁻¹•M) h
            rw [smul_smul,inv_mul_cancel₀ hne0,one_smul,smul_zero] at h';exact hvne h'
          rw [hx',zero_smul,zero_add] at hAv
          have hy':y'=0:=by
            have h:=congrArg (fun M => N*M) hAv
            rw [mul_zero,← ma,mul_add,Matrix.mul_smul,Matrix.mul_smul,
              ← sq,show N*N ^ 2=N ^ 3 from (pow_succ' N 2).symm,hN3,smul_zero,add_zero,smul_mul_assoc] at h
            by_contra hne0
            have h':=congrArg (fun M => y'⁻¹•M) h
            rw [smul_smul,inv_mul_cancel₀ hne0,one_smul,smul_zero] at h';exact hvne h'
          rw [hy',zero_smul,zero_add] at hAv
          have hz':z'=0:=by
            rw [smul_mul_assoc] at hAv
            by_contra hne0
            have h':=congrArg (fun M => z'⁻¹•M) hAv
            rw [smul_smul,inv_mul_cancel₀ hne0,one_smul,smul_zero] at h';exact hvne h'
          have hz0:z=0:=hz'
          have hy0:y=0:=by dsimp [y'] at hy';linear_combination hy' - 2*r0*hz0
          have hx0:x=0:=by dsimp [x'] at hx';linear_combination hx' - r0*hy0 - r0 ^ 2*hz0
          exact ⟨hx0,hy0,hz0⟩
        ·
          have hfac:(C - s0•(1:M3 K))*(C - r0•1) ^ 2=0:=by
            have hcomm:(C - s0•1)*(C - r0•1) ^ 2=(C - r0•1)*((C - r0•1)*(C - s0•1)):=by
              rw [sq,← ma];have hc1:=L125 _ (C - s0•1) (C - r0•1)
                (L122 _ le_top (sub_mem hC_mem (hsc_mem s0 hs0F)))
                (L122 _ le_top (sub_mem hC_mem (hsc_mem r0 hr0F)))
              rw [hc1,ma,hc1,← ma]
            rw [hcomm,← hGfac,hCG]
          obtain ⟨v,hvV,hvdet⟩:=hcase_double s0 r0 hs0F hr0F hsr hfac;exact hfinish v hvV hvdet
      ·
        let e1:M3 K:=(gval r0)⁻¹•G;let e2:M3 K:=1 - e1;have hgr0F:gval r0∈F:=F.add_mem (F.add_mem (F.pow_mem hr0F 2) (F.mul_mem hpF hr0F)) hqF
        have he1F:e1∈(Shape.cyclic a b c).ring F:=by
          dsimp [e1];rw [← L40];exact mul_mem (srsc (Or.inl ⟨(gval r0)⁻¹,F.inv_mem hgr0F,rfl⟩)) hG_mem
        have he2F:e2∈(Shape.cyclic a b c).ring F:=sub_mem (one_mem _) he1F
        have he1_C:e1*C=r0•e1:=by
          have h0:e1*(C - r0•1)=0:=by
            dsimp [e1];rw [smul_mul_assoc]
            have hcomm:G*(C - r0•1)=(C - r0•1)*G :=
              L125 _ _ _ (L122 _ le_top hG_mem) (L122 _ le_top (sub_mem hC_mem (hsc_mem r0 hr0F)))
            rw [hcomm,hCG,smul_zero]
          rw [mul_sub,Matrix.mul_smul,mul_one,sub_eq_zero] at h0;exact h0
        have he1_idemp:e1*e1=e1:=by
          have he1_C2:e1*C ^ 2=r0 ^ 2•e1:=by
            rw [sq,← ma,he1_C,smul_mul_assoc,he1_C,smul_smul,sq]
          have h1:e1*G=gval r0•e1:=by
            dsimp [G,gval];rw [mul_add,mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_one,he1_C2,he1_C];simp only [smul_smul,← add_smul]
          dsimp only [e1];rw [Matrix.mul_smul,h1,smul_smul,inv_mul_cancel₀ hgr0,one_smul]
        have he1e2:e1*e2=0:=by dsimp [e2];rw [mul_sub,mul_one,he1_idemp,sub_self]
        have he2e1:e2*e1=0:=by dsimp [e2];rw [sub_mul,one_mul,he1_idemp,sub_self]
        have he2_idemp:e2*e2=e2:=by dsimp [e2];rw [mul_sub,mul_one,sub_mul,one_mul,he1_idemp];abel
        have he1_ne:e1≠0:=by
          intro h0;exact hG_ne (by
            have:=congrArg (fun M => gval r0•M) h0
            dsimp [e1] at this;rwa [smul_smul,mul_inv_cancel₀ hgr0,one_smul,smul_zero] at this)
        have he2_G:e2*G=0:=by
          have h1:G=gval r0•e1:=by dsimp [e1];rw [smul_smul,mul_inv_cancel₀ hgr0,one_smul]
          rw [h1,Matrix.mul_smul,he2e1,smul_zero]
        have he2_ne:e2≠0:=by
          intro h0;have:e1=1:=(sub_eq_zero.mp h0).symm
          have h1:(1:M3 K)=(gval r0)⁻¹•G:=this.symm
          have h2:((gval r0)⁻¹*q - 1)•(1:M3 K)+((gval r0)⁻¹*p)•C +
              (gval r0)⁻¹•C ^ 2=0:=by
            have:=congrArg (fun M => M - 1) h1.symm
            rw [sub_self] at this;dsimp [G] at this;rw [smul_add,smul_add,smul_smul,smul_smul] at this;rw [← this]
            ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul];ring
          exact inv_ne_zero hgr0 (hC_indep _ _ _ h2).2.2
        by_cases hgroot:∃ s1∈F,gval s1=0
        · rcases hgroot with ⟨s1,hs1F,hs1⟩
          let t1:K := -(p+s1);have ht1F:t1∈F:=F.neg_mem (F.add_mem hpF hs1F)
          have hGfac:G=(C - s1•1)*(C - t1•1):=by
            have hqeq:q=s1*t1:=by dsimp [t1];linear_combination hs1
            dsimp [G];rw [L76]
            ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,hqeq,t1];ring
          by_cases hst:s1=t1
          ·
            have hr0s1:r0≠s1:=fun heq => hgr0 (heq ▸ hs1)
            have hfac:(C - r0•1)*(C - s1•1) ^ 2=0:=by
              rw [sq,show (C - s1•1)*(C - s1•1)=G by rw [hGfac,hst]];exact hCG
            obtain ⟨v,hvV,hvdet⟩:=hcase_double r0 s1 hr0F hs1F hr0s1 hfac;exact hfinish v hvV hvdet
          ·
            have hrs:r0≠s1:=fun heq => hgr0 (heq ▸ hs1)
            have hrt:r0≠t1:=fun heq => hgr0 (by
              have:gval t1=0:=by dsimp [gval,t1];linear_combination hs1
              rwa [heq])
            let e21:M3 K:=(s1 - t1)⁻¹•(e2*(C - t1•1));let e22:M3 K:=(t1 - s1)⁻¹•(e2*(C - s1•1))
            have he21F:e21∈(Shape.cyclic a b c).ring F:=by
              dsimp [e21];rw [← L40];exact mul_mem (srsc (Or.inl ⟨(s1 - t1)⁻¹,F.inv_mem (F.sub_mem hs1F ht1F),rfl⟩))
                (mul_mem he2F (sub_mem hC_mem (hsc_mem t1 ht1F)))
            have he22F:e22∈(Shape.cyclic a b c).ring F:=by
              dsimp [e22];rw [← L40];exact mul_mem (srsc (Or.inl ⟨(t1 - s1)⁻¹,F.inv_mem (F.sub_mem ht1F hs1F),rfl⟩))
                (mul_mem he2F (sub_mem hC_mem (hsc_mem s1 hs1F)))
            have hsum2:e21+e22=e2:=by
              have hne:s1 - t1≠0:=sub_ne_zero.mpr hst
              have hneg:(t1 - s1)⁻¹ = -(s1 - t1)⁻¹ := by
                rw [show t1 - s1 = -(s1 - t1) by ring,inv_neg]
              dsimp [e21,e22];rw [hneg,mul_sub,mul_sub,Matrix.mul_smul,Matrix.mul_smul,mul_one]
              ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
              field_simp [hne];ring
            have he21_C:e21*C=s1•e21:=by
              have h0:e21*(C - s1•1)=0:=by
                dsimp [e21];rw [smul_mul_assoc,ma]
                have hcomm:(C - t1•1)*(C - s1•1)=G:=by
                  rw [hGfac];exact L125 _ _ _ (L122 _ le_top (sub_mem hC_mem (hsc_mem t1 ht1F)))
                    (L122 _ le_top (sub_mem hC_mem (hsc_mem s1 hs1F)))
                rw [hcomm,he2_G,smul_zero]
              rw [mul_sub,Matrix.mul_smul,mul_one,sub_eq_zero] at h0;exact h0
            have he22_C:e22*C=t1•e22:=by
              have h0:e22*(C - t1•1)=0:=by
                dsimp [e22];rw [smul_mul_assoc,ma,← hGfac,he2_G,smul_zero]
              rw [mul_sub,Matrix.mul_smul,mul_one,sub_eq_zero] at h0;exact h0
            have he21e22:e21*e22=0:=by
              dsimp only [e22];rw [Matrix.mul_smul]
              have h11:e21*(C - s1•1)=0:=by rw [mul_sub,he21_C,Matrix.mul_smul,mul_one,sub_self]
              have h1:e21*(e2*(C - s1•1))=0:=by
                have hc:e2*(C - s1•1)=(C - s1•1)*e2 :=
                  L125 _ _ _ (L122 _ le_top he2F) (L122 _ le_top (sub_mem hC_mem (hsc_mem s1 hs1F)))
                rw [hc,← ma,h11,zero_mul]
              rw [h1,smul_zero]
            have he22e21:e22*e21=0:=by
              rw [L125 _ e22 e21 (L122 _ le_top he22F) (L122 _ le_top he21F),he21e22]
            have he1e21:e1*e21=0:=by
              dsimp [e21];rw [Matrix.mul_smul,← ma,he1e2,zero_mul,smul_zero]
            have he1e22:e1*e22=0:=by
              dsimp [e22];rw [Matrix.mul_smul,← ma,he1e2,zero_mul,smul_zero]
            have he21e1:e21*e1=0:=by
              rw [L125 _ e21 e1 (L122 _ le_top he21F) (L122 _ le_top he1F),he1e21]
            have he22e1:e22*e1=0:=by
              rw [L125 _ e22 e1 (L122 _ le_top he22F) (L122 _ le_top he1F),he1e22]
            have he21_idemp:e21*e21=e21:=by
              have h1:e21*(e21+e22)=e21:=by
                rw [hsum2];dsimp [e21];rw [smul_mul_assoc]
                have hc:(C - t1•1)*e2=e2*(C - t1•1) :=
                  L125 _ _ _ (L122 _ le_top (sub_mem hC_mem (hsc_mem t1 ht1F))) (L122 _ le_top he2F)
                rw [ma,hc,← ma,he2_idemp]
              rw [mul_add,he21e22,add_zero] at h1;exact h1
            have he22_idemp:e22*e22=e22:=by
              have h1:e22*(e21+e22)=e22:=by
                rw [hsum2];dsimp [e22];rw [smul_mul_assoc]
                have hc:(C - s1•1)*e2=e2*(C - s1•1) :=
                  L125 _ _ _ (L122 _ le_top (sub_mem hC_mem (hsc_mem s1 hs1F))) (L122 _ le_top he2F)
                rw [ma,hc,← ma,he2_idemp]
              rw [mul_add,he22e21,zero_add] at h1;exact h1
            have he21_ne:e21≠0:=by
              intro h0
              have h1:e2=e22:=by rw [← hsum2,h0,zero_add]
              have h2:(C - r0•1)*(C - t1•1)=0:=by
                have hsplit:(1:M3 K)=e1+e22:=by rw [← h1];dsimp [e2];abel
                have ha1:e1*(C - r0•1)=0:=by rw [mul_sub,he1_C,Matrix.mul_smul,mul_one,sub_self]
                have ha2:e22*(C - t1•1)=0:=by rw [mul_sub,he22_C,Matrix.mul_smul,mul_one,sub_self]
                have hc:(C - r0•1)*(C - t1•1)=(C - t1•1)*(C - r0•1) :=
                  L125 _ _ _ (L122 _ le_top (sub_mem hC_mem (hsc_mem r0 hr0F)))
                    (L122 _ le_top (sub_mem hC_mem (hsc_mem t1 ht1F)))
                calc (C - r0•1)*(C - t1•1)
                    = (e1+e22)*((C - r0•1)*(C - t1•1)):=by rw [← hsplit,one_mul]
                  _=e1*(C - r0•1)*(C - t1•1)+e22*(C - t1•1)*(C - r0•1):=by
                      rw [add_mul,← ma,hc,← ma]
                  _=0:=by rw [ha1,ha2,zero_mul,zero_mul,add_zero]
              have h3:(r0*t1)•(1:M3 K)+(-(r0+t1))•C+(1:K)•C ^ 2=0:=by
                rw [← L76 C r0 t1];exact h2
              exact one_ne_zero (hC_indep _ _ _ h3).2.2
            have he22_ne:e22≠0:=by
              intro h0
              have h1:e2=e21:=by rw [← hsum2,h0,add_zero]
              have h2:(C - r0•1)*(C - s1•1)=0:=by
                have hsplit:(1:M3 K)=e1+e21:=by rw [← h1];dsimp [e2];abel
                have ha1:e1*(C - r0•1)=0:=by rw [mul_sub,he1_C,Matrix.mul_smul,mul_one,sub_self]
                have ha2:e21*(C - s1•1)=0:=by rw [mul_sub,he21_C,Matrix.mul_smul,mul_one,sub_self]
                have hc:(C - r0•1)*(C - s1•1)=(C - s1•1)*(C - r0•1) :=
                  L125 _ _ _ (L122 _ le_top (sub_mem hC_mem (hsc_mem r0 hr0F)))
                    (L122 _ le_top (sub_mem hC_mem (hsc_mem s1 hs1F)))
                calc (C - r0•1)*(C - s1•1)
                    = (e1+e21)*((C - r0•1)*(C - s1•1)):=by rw [← hsplit,one_mul]
                  _=e1*(C - r0•1)*(C - s1•1)+e21*(C - s1•1)*(C - r0•1):=by
                      rw [add_mul,← ma,hc,← ma]
                  _=0:=by rw [ha1,ha2,zero_mul,zero_mul,add_zero]
              have h3:(r0*s1)•(1:M3 K)+(-(r0+s1))•C+(1:K)•C ^ 2=0:=by
                rw [← L76 C r0 s1];exact h2
              exact one_ne_zero (hC_indep _ _ _ h3).2.2
            obtain ⟨w₁,hw₁V,hw₁ne⟩:=hexists_mul_ne e1 he1_ne;obtain ⟨w₂,hw₂V,hw₂ne⟩:=hexists_mul_ne e21 he21_ne;obtain ⟨w₃,hw₃V,hw₃ne⟩:=hexists_mul_ne e22 he22_ne;let v1:R:=⟨e1*w₁.1,mul_mem (L122 _ le_top he1F) w₁.2⟩
            let v2:R:=⟨e21*w₂.1,mul_mem (L122 _ le_top he21F) w₂.2⟩;let v3:R:=⟨e22*w₃.1,mul_mem (L122 _ le_top he22F) w₃.2⟩;let v:R:=v1+v2+v3
            have hvV:v∈V0:=V0.add_mem (V0.add_mem (hmul_V0 e1 he1F w₁ hw₁V) (hmul_V0 e21 he21F w₂ hw₂V))
              (hmul_V0 e22 he22F w₃ hw₃V)
            refine hfinish v hvV (hfrom_inj v hvV fun x y z hxF hyF hzF hAv => ?_)
            let A:=x•(1:M3 K)+y•C+z•C ^ 2
            have heval:∀ (e:M3 K) (lam:K),
                e*C=lam•e → e*A=(x+y * lam+z * lam ^ 2)•e:=by
              intro e lam heC
              have heC2:e*C ^ 2=lam ^ 2•e:=by
                rw [sq,← ma,heC,smul_mul_assoc,heC,smul_smul,sq]
              dsimp [A];rw [mul_add,mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
                mul_one,heC,heC2]
              simp only [smul_smul,← add_smul]
            have h1_0:x+y * r0+z * r0 ^ 2=0:=by
              have h:=congrArg (fun M => e1*M) hAv
              rw [mul_zero,← ma,heval e1 r0 he1_C,smul_mul_assoc] at h
              have hev:e1*v.1=e1*w₁.1:=by
                change e1*(e1*w₁.1+e21*w₂.1+e22*w₃.1)=e1*w₁.1
                rw [mul_add,mul_add,← ma,← ma,← ma,
                  he1_idemp,he1e21,he1e22,zero_mul,zero_mul,add_zero,add_zero]
              rw [hev] at h
              by_contra hne0
              have h':=congrArg (fun M => (x+y * r0+z * r0 ^ 2)⁻¹•M) h
              rw [smul_smul,inv_mul_cancel₀ hne0,one_smul,smul_zero] at h';exact hw₁ne h'
            have h2_0:x+y * s1+z * s1 ^ 2=0:=by
              have h:=congrArg (fun M => e21*M) hAv
              rw [mul_zero,← ma,heval e21 s1 he21_C,smul_mul_assoc] at h
              have hev:e21*v.1=e21*w₂.1:=by
                change e21*(e1*w₁.1+e21*w₂.1+e22*w₃.1)=e21*w₂.1
                rw [mul_add,mul_add,← ma,← ma,← ma,
                  he21e1,he21_idemp,he21e22,zero_mul,zero_mul,zero_add,add_zero]
              rw [hev] at h
              by_contra hne0
              have h':=congrArg (fun M => (x+y * s1+z * s1 ^ 2)⁻¹•M) h
              rw [smul_smul,inv_mul_cancel₀ hne0,one_smul,smul_zero] at h';exact hw₂ne h'
            have h3_0:x+y * t1+z * t1 ^ 2=0:=by
              have h:=congrArg (fun M => e22*M) hAv
              rw [mul_zero,← ma,heval e22 t1 he22_C,smul_mul_assoc] at h
              have hev:e22*v.1=e22*w₃.1:=by
                change e22*(e1*w₁.1+e21*w₂.1+e22*w₃.1)=e22*w₃.1
                rw [mul_add,mul_add,← ma,← ma,← ma,
                  he22e1,he22e21,he22_idemp,zero_mul,zero_mul,zero_add,zero_add]
              rw [hev] at h
              by_contra hne0
              have h':=congrArg (fun M => (x+y * t1+z * t1 ^ 2)⁻¹•M) h
              rw [smul_smul,inv_mul_cancel₀ hne0,one_smul,smul_zero] at h';exact hw₃ne h'
            have hz0:z=0:=by
              have hsub:z*((r0 - s1)*(r0 - t1)*(s1 - t1))=0:=by
                linear_combination (s1 - t1)*h1_0 - (r0 - t1)*h2_0+(r0 - s1)*h3_0
              exact (mul_eq_zero.mp hsub).resolve_right
                (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hrs) (sub_ne_zero.mpr hrt)) (sub_ne_zero.mpr hst))
            have hy0:y=0:=by
              have hsub:y*(r0 - s1)=0:=by linear_combination h1_0 - h2_0 - (r0 ^ 2 - s1 ^ 2)*hz0
              exact (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hrs)
            have hx0:x=0:=by linear_combination h1_0 - r0*hy0 - r0 ^ 2*hz0
            exact ⟨hx0,hy0,hz0⟩
        ·
          push Not at hgroot
          obtain ⟨w₁,hw₁V,hw₁ne⟩:=hexists_mul_ne e1 he1_ne;obtain ⟨w₂,hw₂V,hw₂ne⟩:=hexists_mul_ne e2 he2_ne;let v1:R:=⟨e1*w₁.1,mul_mem (L122 _ le_top he1F) w₁.2⟩;let v2:R:=⟨e2*w₂.1,mul_mem (L122 _ le_top he2F) w₂.2⟩;let v:R:=v1+v2
          have hvV:v∈V0:=V0.add_mem (hmul_V0 e1 he1F w₁ hw₁V) (hmul_V0 e2 he2F w₂ hw₂V)
          refine hfinish v hvV (hfrom_inj v hvV fun x y z hxF hyF hzF hAv => ?_)
          let A:=x•(1:M3 K)+y•C+z•C ^ 2
          have hA_e1:e1*A=(x+y * r0+z * r0 ^ 2)•e1:=by
            have he1_C2:e1*C ^ 2=r0 ^ 2•e1:=by
              rw [sq,← ma,he1_C,smul_mul_assoc,he1_C,smul_smul,sq]
            dsimp [A];rw [mul_add,mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
              mul_one,he1_C,he1_C2]
            simp only [smul_smul,← add_smul]
          have he1_v:e1*v.1=e1*w₁.1:=by
            change e1*(e1*w₁.1+e2*w₂.1)=e1*w₁.1;rw [mul_add,← ma,← ma,he1_idemp,he1e2,zero_mul,add_zero]
          have he2_v:e2*v.1=e2*w₂.1:=by
            change e2*(e1*w₁.1+e2*w₂.1)=e2*w₂.1;rw [mul_add,← ma,← ma,he2e1,he2_idemp,zero_mul,zero_add]
          have h1_0:x+y * r0+z * r0 ^ 2=0:=by
            have h:=congrArg (fun M => e1*M) hAv
            rw [mul_zero,← ma,hA_e1,smul_mul_assoc,he1_v] at h
            by_contra hne0
            have h':=congrArg (fun M => (x+y * r0+z * r0 ^ 2)⁻¹•M) h
            rw [smul_smul,inv_mul_cancel₀ hne0,one_smul,smul_zero] at h';exact hw₁ne h'
          have he2_C2:e2*C ^ 2=(-p)•(e2*C)+(-q)•e2:=by
            have h:=he2_G;dsimp [G] at h;rw [mul_add,mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_one] at h;have h1:=eq_neg_of_add_eq_zero_left h
            have h2:e2*C ^ 2 = -(p•(e2*C)) + -(q•e2):=by
              rw [← neg_add];exact eq_neg_of_add_eq_zero_left (by rw [add_assoc] at h;exact h)
            simpa [neg_smul] using h2
          let u0:=x - z*q;let u1:=y - z*p
          have hA_e2:e2*A=e2*(u0•1+u1•C):=by
            dsimp [A,u0,u1]
            rw [mul_add,mul_add,mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
              Matrix.mul_smul,Matrix.mul_smul,mul_one,he2_C2]
            ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul];ring
          have he2Av:(e2*(u0•1+u1•C))*v2.1=0:=by
            have h:=congrArg (fun M => e2*M) hAv
            rw [mul_zero,← ma,hA_e2] at h
            have hlin_top:u0•(1:M3 K)+u1•C∈(Shape.cyclic a b c).ring ⊤ :=
              (L37 ⊤ trivial trivial trivial _).mpr ⟨u0,u1,0,trivial,trivial,trivial,by simp [C]⟩
            have hcomm:(u0•(1:M3 K)+u1•C)*e2=e2*(u0•1+u1•C) :=
              L125 _ _ _ hlin_top (L122 _ le_top he2F)
            have h2:(e2*(u0•1+u1•C))*(e2*v.1)=0:=by
              rw [← ma,ma e2,hcomm,← ma,he2_idemp,h]
            rwa [he2_v] at h2
          have hu1_0:u1=0:=by
            by_contra hu1ne
            let s := -(u0 / u1)
            have hsF:s∈F:=F.neg_mem (F.div_mem (F.sub_mem hxF (F.mul_mem hzF hqF))
              (F.sub_mem hyF (F.mul_mem hzF hpF)))
            have hgs:gval s≠0:=hgroot s hsF
            have hinv:(e2*(C+(s+p)•1))*(e2*(u0•1+u1•C))=(u1*(-gval s))•e2:=by
              have hprod:(C+(s+p)•1)*(u0•1+u1•C)=u1•G+(u1*(-gval s))•1:=by
                have hu0eq:u0 = -u1*s:=by dsimp [s];field_simp [hu1ne]
                dsimp [G,gval];simp only [add_mul,mul_add,smul_mul_assoc,Matrix.mul_smul,one_mul,mul_one,← sq,smul_smul]
                ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,hu0eq];ring
              have hfac_top:C+(s+p)•(1:M3 K)∈(Shape.cyclic a b c).ring ⊤ :=
                (L37 ⊤ trivial trivial trivial _).mpr
                  ⟨s+p,1,0,trivial,trivial,trivial,by simp [C,add_comm]⟩
              have hc:(C+(s+p)•1)*e2=e2*(C+(s+p)•1) :=
                L125 _ _ _ hfac_top (L122 _ le_top he2F)
              calc (e2*(C+(s+p)•1))*(e2*(u0•1+u1•C))
                  = e2*((C+(s+p)•1)*e2)*(u0•1+u1•C):=by simp only [ma]
                _=(e2*e2)*((C+(s+p)•1)*(u0•1+u1•C)):=by rw [hc];simp only [ma]
                _=e2*(u1•G+(u1*(-gval s))•1):=by rw [he2_idemp,hprod]
                _=(u1*(-gval s))•e2:=by
                    rw [mul_add,Matrix.mul_smul,Matrix.mul_smul,he2_G,smul_zero,zero_add,mul_one]
            have h:=congrArg (fun M => (e2*(C+(s+p)•1))*M) he2Av
            rw [mul_zero,← ma,hinv,smul_mul_assoc] at h;have hne0:u1*(-gval s)≠0:=mul_ne_zero hu1ne (neg_ne_zero.mpr hgs)
            have h':=congrArg (fun M => (u1*(-gval s))⁻¹•M) h
            rw [smul_smul,inv_mul_cancel₀ hne0,one_smul,smul_zero] at h'
            have hv2':e2*v2.1=e2*w₂.1:=by dsimp [v2];rw [← ma,he2_idemp]
            rw [hv2'] at h';exact hw₂ne h'
          have hu0_0:u0=0:=by
            rw [hu1_0,zero_smul,add_zero,Matrix.mul_smul,mul_one,smul_mul_assoc] at he2Av
            have hv2':e2*v2.1=e2*w₂.1:=by dsimp [v2];rw [← ma,he2_idemp]
            rw [hv2'] at he2Av
            by_contra hu0ne
            have h':=congrArg (fun M => u0⁻¹•M) he2Av
            rw [smul_smul,inv_mul_cancel₀ hu0ne,one_smul,smul_zero] at h';exact hw₂ne h'
          have hz0:z=0:=by
            have hsub:z*gval r0=0:=by
              dsimp [gval,u0,u1] at hu0_0 hu1_0 ⊢;linear_combination h1_0 - hu0_0 - r0*hu1_0
            exact (mul_eq_zero.mp hsub).resolve_right hgr0
          have hy0:y=0:=by dsimp [u1] at hu1_0;linear_combination hu1_0+p * hz0
          have hx0:x=0:=by dsimp [u0] at hu0_0;linear_combination hu0_0+q * hz0
          exact ⟨hx0,hy0,hz0⟩
    ·
      push Not at hroot
      obtain ⟨v,hvV,hvne⟩:=hexists_mul_ne (1:M3 K) one_ne_zero;rw [one_mul] at hvne
      refine hfinish v hvV (hfrom_inj v hvV fun x y z hxF hyF hzF hAv => ?_)
      let A:=x•(1:M3 K)+y•C+z•C ^ 2
      have hA_unit:A≠0 → ∃ B:M3 K,B*A=1:=by
        intro hAne
        by_cases hz:z=0
        · by_cases hy:y=0
          · have hx:x≠0:=fun hx0 => hAne (by simp [A,hx0,hy,hz])
            exact ⟨x⁻¹•1,by simp [A,hy,hz,smul_smul,mul_inv_cancel₀ hx]⟩
          · let t := -(x / y)
            have htF:t∈F:=F.neg_mem (F.div_mem hxF hyF);have hft:fval t≠0:=hroot t htF
            have hAeq:A=y•(C - t•1):=by
              have hxeq:x = -y*t:=by dsimp [t];field_simp [hy]
              dsimp [A];rw [hz,zero_smul,add_zero,hxeq]
              ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.zero_apply,smul_eq_mul];ring
            refine ⟨(y*(-fval t))⁻¹•(C ^ 2+(t - c)•C+(t ^ 2 - c*t - b)•1),?_⟩
            rw [hAeq,smul_mul_assoc,Matrix.mul_smul,smul_smul]
            have hcomm:(C ^ 2+(t - c)•C+(t ^ 2 - c*t - b)•1)*(C - t•1) =
                (C - t•1)*(C ^ 2+(t - c)•C+(t ^ 2 - c*t - b)•1) :=
              L125 _ _ _ (L122 _ le_top ((L37 F ha hb hc _).mpr
                ⟨t ^ 2 - c*t - b,t - c,1,
                  F.sub_mem (F.sub_mem (F.pow_mem htF 2) (F.mul_mem hc htF)) hb,
                  F.sub_mem htF hc,F.one_mem,by simp only [one_smul];abel⟩))
                (L122 _ le_top (sub_mem hC_mem (hsc_mem t htF)))
            rw [hcomm,hlin_fac t,smul_smul];have hne0:y*(-fval t)≠0:=mul_ne_zero hy (neg_ne_zero.mpr hft)
            rw [show (y*(-fval t))⁻¹*y * (-fval t)=1 by rw [mul_assoc];exact inv_mul_cancel₀ hne0,one_smul]
        ·
          let u_c:=y / z;let w_c:=x / z;have huF:u_c∈F:=F.div_mem hyF hzF;have hwF:w_c∈F:=F.div_mem hxF hzF;let Q:=C ^ 2+u_c•C+w_c•1
          have hAeq:A=z•Q:=by
            dsimp [A,Q,u_c,w_c]
            ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];field_simp [hz];ring
          let α := b+w_c - u_c*(c+u_c)
          let β := a - w_c*(c+u_c)
          have hαF : α∈F:=F.sub_mem (F.add_mem hb hwF) (F.mul_mem huF (F.add_mem hc huF))
          have hβF : β∈F:=F.sub_mem ha (F.mul_mem hwF (F.add_mem hc huF))
          have hdiv:(C - (c+u_c)•(1:M3 K))*Q = α•C + β•1:=by
            dsimp [Q,α,β];have hC12:C*C ^ 2=C ^ 3:=(pow_succ' C 2).symm;simp only [sub_mul,mul_add,Matrix.mul_smul,smul_mul_assoc,one_mul,mul_one,← sq,hC12,hC_cube]
            ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul];ring
          by_cases hα : α = 0
          · have hβ : β≠0:=by
              intro hβ0
              have hf0:fval (c+u_c)=0:=by
                dsimp [fval];dsimp [α] at hα;dsimp [β] at hβ0;linear_combination -(c+u_c)*hα - hβ0
              exact hroot (c+u_c) (F.add_mem hc huF) hf0
            refine ⟨(z * β)⁻¹•(C - (c+u_c)•1),?_⟩
            rw [hAeq,smul_mul_assoc,Matrix.mul_smul,hdiv,hα,zero_smul,zero_add,smul_smul,smul_smul]
            rw [show (z * β)⁻¹*z * β = 1 by field_simp [hz,hβ],one_smul]
          · let t := -(β / α)
            have htF:t∈F:=F.neg_mem (F.div_mem hβF hαF);have hft:fval t≠0:=hroot t htF
            have hrem : α•C + β•(1:M3 K) = α•(C - t•1):=by
              have hβeq : β = -α * t:=by dsimp [t];field_simp [hα]
              rw [hβeq]
              ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.zero_apply,smul_eq_mul];ring
            let Pinv:=C ^ 2+(t - c)•C+(t ^ 2 - c*t - b)•1
            refine ⟨(z * α * (-fval t))⁻¹•(Pinv*(C - (c+u_c)•1)),?_⟩
            rw [hAeq,smul_mul_assoc,Matrix.mul_smul,ma,hdiv,hrem,Matrix.mul_smul]
            have hcomm:Pinv*(C - t•1)=(C - t•1)*Pinv :=
              L125 _ _ _ (L122 _ le_top ((L37 F ha hb hc Pinv).mpr
                ⟨t ^ 2 - c*t - b,t - c,1,
                  F.sub_mem (F.sub_mem (F.pow_mem htF 2) (F.mul_mem hc htF)) hb,
                  F.sub_mem htF hc,F.one_mem,by dsimp [Pinv];simp only [one_smul];abel⟩))
                (L122 _ le_top (sub_mem hC_mem (hsc_mem t htF)))
            rw [hcomm,hlin_fac t,smul_smul,smul_smul,smul_smul];have hne0:z * α * (-fval t)≠0:=mul_ne_zero (mul_ne_zero hz hα) (neg_ne_zero.mpr hft)
            rw [show (z * α * (-fval t))⁻¹*z * α * (-fval t)=1 by
              calc (z * α * (-fval t))⁻¹*z * α * (-fval t)
                  = (z * α * (-fval t))⁻¹*(z * α * (-fval t)):=by ring
                _=1:=inv_mul_cancel₀ hne0,one_smul]
      have hA0:A=0:=by
        by_contra hAne
        obtain ⟨B,hBA⟩:=hA_unit hAne
        have h:=congrArg (fun M => B*M) hAv
        rw [mul_zero,← ma,hBA,one_mul] at h;exact hvne h
      exact hC_indep x y z hA0
end ShapeAlgebras
section Claim1
variable {K:Type} [Field K]
lemma L26 {G:Type} [Group G] (S:Set G)
    (hS:∀ x∈S,∀ y∈S,x*y=y*x) :
    ∀ x∈Subgroup.closure S,∀ y∈Subgroup.closure S,x*y=y*x:=by
  have hS_right:∀ x∈S,∀ y∈Subgroup.closure S,x*y=y*x:=by
    intro x hx y hy
    refine Subgroup.closure_induction (p:=fun y _ => x*y=y*x) ?_ ?_ ?_ ?_ hy
    · exact fun y hy => hS x hx y hy
    · simp
    · intro a b _ _ ha hb;rw [← mul_assoc,ha,mul_assoc,hb,← mul_assoc]
    · intro a _ ha
      calc x*a⁻¹=a⁻¹*(a*x)*a⁻¹ := by group
        _=a⁻¹*(x*a)*a⁻¹ := by rw [ha]
        _=a⁻¹*x:=by group
  intro x hx y hy
  refine Subgroup.closure_induction (p:=fun x _ => x*y=y*x) ?_ ?_ ?_ ?_ hx
  · exact fun x hx => hS_right x hx y hy
  · simp
  · intro a b _ _ ha hb;rw [mul_assoc,hb,← mul_assoc,ha,mul_assoc]
  · intro a _ ha
    calc a⁻¹*y=a⁻¹*(y*a)*a⁻¹ := by group
      _=a⁻¹*(a*y)*a⁻¹ := by rw [ha]
      _=y*a⁻¹ := by group
lemma L1 {G:Type} [Group G] (A:Subgroup G)
    (hcomm:∀ x∈A,∀ y∈A,x*y=y*x)
    (hcent:∀ x:G,(∀ y∈A,x*y=y*x) → x∈A) :
    IsMaxAbelian A:=by
  refine ⟨hcomm,fun B hB hAB x hx => hcent x fun y hy => hB x hx y (hAB hy)⟩
lemma L116 (s:Kˣ) :
    (diagGL s:M3 K)=Matrix.diagonal ![1,(s:K),(s:K) ^ 2]:=rfl
lemma L119 (d:Kˣ) :
    (compGL d:M3 K)=comp (d:K) 0 0:=rfl
lemma L74 {w:Kˣ} (hw3:w ^ 3=1) (hwne:w≠1) (u:K) (hu:u ^ 3=1) :
    u=1∨u=(w:K)∨u=(w:K) ^ 2:=by
  have hw3K:(w:K) ^ 3=1:=by rw [← Units.val_pow_eq_pow_val,hw3,uvo]
  have hwneK:(w:K)≠1:=fun h => hwne (Units.ext h)
  have hsum:1+(w:K)+(w:K) ^ 2=0:=by
    have hfac:((w:K) - 1)*(1+(w:K)+(w:K) ^ 2)=0:=by
      linear_combination hw3K
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hwneK)
  have hfac:(u - 1)*(u - (w:K))*(u - (w:K) ^ 2)=0:=by
    linear_combination hu - (u ^ 2 - u)*hsum+(u - 1)*hw3K
  rcases mul_eq_zero.mp hfac with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
lemma L19 {w d:Kˣ} (hw3:w ^ 3=1) :
    (diagGL w:M3 K)*(compGL d:M3 K) =
      (w:K)•((compGL d:M3 K)*(diagGL w:M3 K)):=by
  have hw3K:(w:K) ^ 3=1:=by rw [← Units.val_pow_eq_pow_val,hw3,uvo]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [L116,L119,S_mo_378037.comp,mul_apply,diagonal_apply,
      vecMul,dotProduct,fs3]
  · linear_combination -(d:K)*hw3K
  · ring
lemma L13 {σ : RingAut K} {s d:Kˣ} (hsd : σ (d:K)=(s:K) ^ 3*d) :
    (compGL d:M3 K)*(diagGL s:M3 K) =
      (s⁻¹ : Kˣ).1•((diagGL s:M3 K)*((compGL d:M3 K).map ⇑σ)):=by
  have hs0:(s:K)≠0:=s.ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [L116,L119,S_mo_378037.comp,mul_apply,diagonal_apply,fs3,hsd] <;>
    field_simp [hs0] <;> ring
lemma L51 {w d:Kˣ} (hw3:w ^ 3=1) (hwne:w≠1)
    (h:GL (Fin 3) K) (τ : RingAut K)
    (hD:elt h τ * elt (diagGL w) 1=elt (diagGL w) 1*elt h τ)
    (hC:elt h τ * elt (compGL d) 1=elt (compGL d) 1*elt h τ) :
    τ (w:K)=(w:K):=by
  have hw3K:(w:K) ^ 3=1:=by rw [← Units.val_pow_eq_pow_val,hw3,uvo]
  have hwneK:(w:K)≠1:=fun h0 => hwne (Units.ext h0)
  have hw2ne1:(w:K) ^ 2≠1:=by
    intro h0
    have:(w:K)=1:=by
      calc (w:K)=(w:K) ^ 3*(w:K)⁻¹ ^ 2:=by field_simp [w.ne_zero]
        _=1*((w:K) ^ 2)⁻¹ := by rw [hw3K,inv_pow]
        _=1:=by rw [h0,inv_one,mul_one]
    exact hwneK this
  have hw2new:(w:K) ^ 2≠(w:K):=by
    intro h0;exact hwneK (mul_right_cancel₀ w.ne_zero (by rw [← sq,h0,one_mul]))
  have hτw3:(τ (w:K)) ^ 3=1:=by rw [← map_pow,hw3K,map_one]
  have hτwne1 : τ (w:K)≠1:=fun h0 => hwneK (τ.injective (by simpa using h0))
  rcases L74 hw3 hwne (τ (w:K)) hτw3 with h1 | h2 | h3
  · exact absurd h1 hτwne1
  · exact h2
  ·
    exfalso;obtain ⟨_,c1,hc1⟩:=(L100 h (diagGL w) τ 1).mp hD;obtain ⟨_,c2,hc2⟩:=(L100 h (compGL d) τ 1).mp hC;simp only [L75] at hc1 hc2
    have hdet1:(c1:K) ^ 3=1:=by
      have hdet:=congrArg Matrix.det hc1;rw [det_mul,det_smul,Fintype.card_fin,det_mul] at hdet
      have hdw:(diagGL w:M3 K).det=1:=by
        simp [L116,Matrix.det_diagonal,Fin.prod_univ_three,← pow_succ',hw3K]
      have hdwτ : ((diagGL w:M3 K).map ⇑τ).det=1:=by
        rw [show ((diagGL w:M3 K).map ⇑τ).det =
            τ (diagGL w:M3 K).det from (RingHom.map_det τ.toRingHom _).symm,hdw,map_one]
      have hh0:(h:M3 K).det≠0 :=
        (isUnit_iff_isUnit_det _ |>.mp h.isUnit).ne_zero
      rw [hdw,hdwτ,mul_one,one_mul] at hdet
      exact mul_right_cancel₀ hh0 (by simpa using hdet.symm)
    have hτw2 : τ ((w:K) ^ 2)=(w:K):=by
      rw [map_pow,h3,← pow_mul,show 2*2=3+1 by rfl,pow_add,pow_one,hw3K,one_mul]
    have hDentry:∀ i j:Fin 3,
        (h:M3 K) i j*(![(1:K),(w:K) ^ 2,(w:K)] j) =
          (c1:K)*(![(1:K),(w:K),(w:K) ^ 2] i)*(h:M3 K) i j:=by
      intro i j;have hij:=congrFun (congrFun hc1 i) j
      fin_cases i <;> fin_cases j <;>
        simp [L116,mul_apply,fs3,h3,hτw2] at hij ⊢ <;>
        linear_combination hij
    have hCentry:∀ i j:Fin 3,
        ((h:M3 K)*(comp (τ (d:K)) 0 0)) i j =
          (c2:K)*((comp (d:K) 0 0)*(h:M3 K)) i j:=by
      intro i j;have hij:=congrFun (congrFun hc2 i) j
      have hmapC:(compGL d:M3 K).map ⇑τ = comp (τ (d:K)) 0 0:=by
        ext a b;fin_cases a <;> fin_cases b <;> simp [L119,S_mo_378037.comp]
      rw [hmapC] at hij
      simpa [L119] using hij
    have h0_of_ne:∀ (a x y:K),a*x=y*a → x≠y → a=0:=by
      intro a x y hxy hne
      have:a*(x - y)=0:=by linear_combination hxy
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne)
    have hdet0:(h:M3 K).det≠0 :=
      (isUnit_iff_isUnit_det _ |>.mp h.isUnit).ne_zero
    have hd0:(d:K)≠0:=d.ne_zero
    have hτd0 : τ (d:K)≠0:=fun h0 => hd0 (τ.injective (by simpa using h0))
    have hc20:(c2:K)≠0:=c2.ne_zero
    rcases L74 hw3 hwne (c1:K) hdet1 with hc1_val | hc1_val | hc1_val
    ·
      have z01:(h:M3 K) 0 1=0:=h0_of_ne _ _ _ (by simpa [hc1_val] using hDentry 0 1) hw2ne1
      have z02:(h:M3 K) 0 2=0:=h0_of_ne _ _ _ (by simpa [hc1_val] using hDentry 0 2) hwneK
      have z10:(h:M3 K) 1 0=0:=h0_of_ne _ _ _ (by simpa [hc1_val] using hDentry 1 0) hwneK.symm
      have z11:(h:M3 K) 1 1=0:=h0_of_ne _ _ _ (by simpa [hc1_val] using hDentry 1 1) hw2new
      have z20:(h:M3 K) 2 0=0:=h0_of_ne _ _ _ (by simpa [hc1_val] using hDentry 2 0) hw2ne1.symm
      have z22:(h:M3 K) 2 2=0:=h0_of_ne _ _ _ (by simpa [hc1_val] using hDentry 2 2) hw2new.symm
      have e10:=hCentry 1 0;simp [S_mo_378037.comp,mul_apply,fs3,z01,z02,z10,z11,z20,z22] at e10;have z00:(h:M3 K) 0 0=0:=e10;apply hdet0;rw [det_fin_three];simp [z00,z01,z02]
    ·
      have z00:(h:M3 K) 0 0=0:=h0_of_ne _ _ _ (by simpa [hc1_val] using hDentry 0 0) hwneK.symm
      have z01:(h:M3 K) 0 1=0:=h0_of_ne _ _ _ (by simpa [hc1_val] using hDentry 0 1) hw2new
      have z10:(h:M3 K) 1 0=0:=h0_of_ne _ _ _ (by simpa [hc1_val,sq] using hDentry 1 0) hw2ne1.symm
      have z12:(h:M3 K) 1 2=0:=h0_of_ne _ _ _ (by simpa [hc1_val,sq] using hDentry 1 2) hw2new.symm
      have z21:(h:M3 K) 2 1=0:=h0_of_ne _ _ _ (by
        have:=hDentry 2 1;simp [hc1_val] at this;rw [show (w:K)*(w:K) ^ 2=1 by rw [← pow_succ',hw3K]] at this;exact this) hw2ne1
      have z22:(h:M3 K) 2 2=0:=h0_of_ne _ _ _ (by
        have:=hDentry 2 2;simp [hc1_val] at this;rw [show (w:K)*(w:K) ^ 2=1 by rw [← pow_succ',hw3K]] at this;exact this) hwneK
      have e01:=hCentry 0 1;simp [S_mo_378037.comp,mul_apply,fs3,z00,z01,z10,z12,z21,z22] at e01;apply hdet0;rw [det_fin_three];simp [z00,z01,e01]
    ·
      have z00:(h:M3 K) 0 0=0:=h0_of_ne _ _ _ (by simpa [hc1_val] using hDentry 0 0) hw2ne1.symm
      have z02:(h:M3 K) 0 2=0:=h0_of_ne _ _ _ (by simpa [hc1_val] using hDentry 0 2) hw2new.symm
      have z11:(h:M3 K) 1 1=0:=h0_of_ne _ _ _ (by
        have:=hDentry 1 1;simp [hc1_val] at this;rw [show (w:K) ^ 2*(w:K)=1 by rw [← pow_succ,hw3K]] at this;exact this) hw2ne1
      have z12:(h:M3 K) 1 2=0:=h0_of_ne _ _ _ (by
        have:=hDentry 1 2;simp [hc1_val] at this;rw [show (w:K) ^ 2*(w:K)=1 by rw [← pow_succ,hw3K]] at this;exact this) hwneK
      have z20:(h:M3 K) 2 0=0:=h0_of_ne _ 1 (w:K) (by
        have:=hDentry 2 0;simp [hc1_val] at this;rw [show (w:K) ^ 2*(w:K) ^ 2=(w:K) by
          rw [← pow_add,show 2+2=3+1 by rfl,pow_add,pow_one,hw3K,one_mul]] at this;simpa using this) hwneK.symm
      have z21:(h:M3 K) 2 1=0:=h0_of_ne _ _ _ (by
        have:=hDentry 2 1;simp [hc1_val] at this;rw [show (w:K) ^ 2*(w:K) ^ 2=(w:K) by
          rw [← pow_add,show 2+2=3+1 by rfl,pow_add,pow_one,hw3K,one_mul]] at this;exact this) hw2new
      have e00:=hCentry 0 0;simp [S_mo_378037.comp,mul_apply,fs3,z00,z02,z11,z12,z20,z21] at e00;apply hdet0;rw [det_fin_three];simp [z00,z02,e00]
lemma L34 {w d:Kˣ} (hw3:w ^ 3=1) (hwne:w≠1) (h:GL (Fin 3) K)
    (hD:elt h 1*elt (diagGL w) 1=elt (diagGL w) 1*elt h 1)
    (hC:elt h 1*elt (compGL d) 1=elt (compGL d) 1*elt h 1) :
    elt h 1∈Subgroup.closure {elt (diagGL w) 1,elt (compGL d) 1} := by
  have hw3K:(w:K) ^ 3=1:=by rw [← Units.val_pow_eq_pow_val,hw3,uvo]
  have hwneK:(w:K)≠1:=fun h0 => hwne (Units.ext h0)
  have hw2ne1:(w:K) ^ 2≠1:=by
    intro h0
    have:(w:K)=1:=by
      calc (w:K)=(w:K) ^ 3*(w:K)⁻¹ ^ 2:=by field_simp [w.ne_zero]
        _=1*((w:K) ^ 2)⁻¹ := by rw [hw3K,inv_pow]
        _=1:=by rw [h0,inv_one,mul_one]
    exact hwneK this
  have hw2new:(w:K) ^ 2≠(w:K):=by
    intro h0;exact hwneK (mul_right_cancel₀ w.ne_zero (by rw [← sq,h0,one_mul]))
  set D:=elt (diagGL w) 1
  set C:=elt (compGL d) 1
  have hDmem:D∈Subgroup.closure {D,C} := sgsc (by simp)
  have hCmem:C∈Subgroup.closure {D,C} := sgsc (by simp)
  have hstrict:∀ h':GL (Fin 3) K,
      (h':M3 K)*(diagGL w:M3 K) =
        (diagGL w:M3 K)*(h':M3 K) →
      elt h' 1*C=C*elt h' 1 →
      elt h' 1∈Subgroup.closure {D,C} := by
    intro h' hcommD hcommC
    have hoff:∀ i j:Fin 3,i≠j → (h':M3 K) i j=0:=by
      intro i j hij;have h0:=congrFun (congrFun hcommD i) j
      have h0_of_ne:∀ (a x y:K),a*x=y*a → x≠y → a=0:=fun a x y hxy hne =>
        (mul_eq_zero.mp (by linear_combination hxy:a*(x - y)=0)).resolve_right (sub_ne_zero.mpr hne)
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        simp [L116,mul_apply,fs3] at h0
      · exact h0_of_ne _ _ _ (by simpa using h0) hwneK
      · exact h0_of_ne _ _ _ (by simpa using h0) hw2ne1
      · exact h0_of_ne _ _ _ (by simpa using h0) hwneK.symm
      · exact h0_of_ne _ _ _ h0 hw2new
      · exact h0_of_ne _ _ _ (by simpa using h0) hw2ne1.symm
      · exact h0_of_ne _ _ _ h0 hw2new.symm
    obtain ⟨_,c2,hc2⟩:=(L100 h' (compGL d) 1 1).mp hcommC;simp only [L75] at hc2;have e10:=congrFun (congrFun hc2 1) 0;have e21:=congrFun (congrFun hc2 2) 1;have e02:=congrFun (congrFun hc2 0) 2
    simp [L119,S_mo_378037.comp,mul_apply,vecMul,dotProduct,fs3,
      hoff 0 1 (by decide),hoff 0 2 (by decide),hoff 1 0 (by decide),
      hoff 1 2 (by decide),hoff 2 0 (by decide),hoff 2 1 (by decide)] at e10 e21 e02
    set a0:=(h':M3 K) 0 0
    set a1:=(h':M3 K) 1 1
    set a2:=(h':M3 K) 2 2
    have ha0:a0≠0:=by
      intro h0
      have hd:(h':M3 K).det≠0 :=
        (isUnit_iff_isUnit_det _ |>.mp h'.isUnit).ne_zero
      apply hd;rw [det_fin_three]
      simp [a0,h0,hoff 0 1 (by decide),hoff 0 2 (by decide)]
    have ha1:a1=(c2:K)*a0:=e10
    have ha2:a2=(c2:K) ^ 2*a0:=by rw [e21,ha1];ring
    have hc2_3:(c2:K) ^ 3=1:=by
      have h1:a0*(d:K)=(c2:K) ^ 3*a0*(d:K):=by
        calc a0*(d:K)=(c2:K)*((d:K)*a2):=e02
          _=(c2:K)*((d:K)*((c2:K) ^ 2*a0)):=by rw [ha2]
          _=(c2:K) ^ 3*a0*(d:K):=by ring
      have h2:a0*(d:K)*((c2:K) ^ 3 - 1)=0:=by linear_combination -h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero ha0 d.ne_zero))
    have hdiag_pow:∀ m:ℕ,(elt (diagGL w) 1) ^ m=elt ((diagGL w) ^ m) 1:=by
      intro m;induction m with
      | zero => simp [L132]
      | succ m ih => rw [pow_succ,pow_succ,ih,L131,L90,mul_one]
    have hmat_eq:∀ m:ℕ,((diagGL w ^ m:GL (Fin 3) K):M3 K) =
        Matrix.diagonal ![1,(w:K) ^ m,((w:K) ^ m) ^ 2]:=by
      intro m;induction m with
      | zero => ext i j;fin_cases i <;> fin_cases j <;> simp
      | succ m ih =>
        rw [Units.val_pow_eq_pow_val,pow_succ,← Units.val_pow_eq_pow_val,ih,L116]
        ext i j;fin_cases i <;> fin_cases j <;>
          simp [mul_apply,fs3] <;> ring
    have hfin:∀ m:ℕ,(c2:K)=(w:K) ^ m → elt h' 1=D ^ m:=by
      intro m hm
      rw [show D=elt (diagGL w) 1 from rfl,hdiag_pow m,L118]
      refine ⟨rfl,Units.mk0 a0 ha0,?_⟩
      rw [hmat_eq m]
      ext i j;fin_cases i <;> fin_cases j <;>
        simp [hoff 0 1 (by decide),hoff 0 2 (by decide),hoff 1 0 (by decide),
          hoff 1 2 (by decide),hoff 2 0 (by decide),hoff 2 1 (by decide),
          a0,a1,a2,ha1,ha2,hm] <;> ring
    rcases L74 hw3 hwne (c2:K) hc2_3 with hc2v | hc2v | hc2v
    · rw [hfin 0 (by simpa using hc2v)];exact one_mem _
    · rw [hfin 1 (by simpa using hc2v),pow_one];exact hDmem
    · rw [hfin 2 hc2v];exact pow_mem hDmem 2
  obtain ⟨_,c1,hc1⟩:=(L100 h (diagGL w) 1 1).mp hD;simp only [L75] at hc1
  have hc1_3:(c1:K) ^ 3=1:=by
    have hdet:=congrArg Matrix.det hc1;rw [det_mul,det_smul,Fintype.card_fin,det_mul] at hdet
    have hdw:(diagGL w:M3 K).det=1:=by
      simp [L116,Matrix.det_diagonal,Fin.prod_univ_three,← pow_succ',hw3K]
    have hh0:(h:M3 K).det≠0 :=
      (isUnit_iff_isUnit_det _ |>.mp h.isUnit).ne_zero
    rw [hdw,mul_one,one_mul] at hdet
    exact mul_right_cancel₀ hh0 (by simpa using hdet.symm)
  have hCD_comm:C*D=D*C:=by
    rw [L100];refine ⟨rfl,w⁻¹,?_⟩
    simp only [L75];rw [L19 hw3,smul_smul,Units.val_inv_eq_inv_val,inv_mul_cancel₀ w.ne_zero,one_smul]
  have hCD_mat:(compGL d:M3 K)*(diagGL w:M3 K) =
      (w:K)⁻¹•((diagGL w:M3 K)*(compGL d:M3 K)):=by
    rw [L19 hw3,smul_smul,inv_mul_cancel₀ w.ne_zero,one_smul]
  rcases L74 hw3 hwne (c1:K) hc1_3 with hc1v | hc1v | hc1v
  · rw [hc1v,one_smul] at hc1
    exact hstrict h hc1 hC
  ·
    have hcommD':((h*compGL d:GL (Fin 3) K):M3 K)*(diagGL w:M3 K) =
        (diagGL w:M3 K)*((h*compGL d:GL (Fin 3) K):M3 K):=by
      rw [uvm,ma,hCD_mat,Matrix.mul_smul,← ma,hc1,hc1v,
        smul_mul_assoc,smul_smul,inv_mul_cancel₀ w.ne_zero,one_smul,ma]
    have hcommC':elt (h*compGL d) 1*C=C*elt (h*compGL d) 1:=by
      have hEq:elt (h*compGL d) 1=elt h 1*C:=by rw [L131,L90,mul_one]
      rw [hEq,mul_assoc,← mul_assoc (elt h 1),hC,mul_assoc,hC]
    have hmem:=hstrict (h*compGL d) hcommD' hcommC'
    have hEq:elt h 1=elt (h*compGL d) 1*C⁻¹ := by
      rw [show elt (h*compGL d) 1=elt h 1*C by rw [L131,L90,mul_one],mul_inv_cancel_right]
    rw [hEq];exact mul_mem hmem (inv_mem hCmem)
  ·
    have hcommD':((h*compGL d*compGL d:GL (Fin 3) K):M3 K)*(diagGL w:M3 K) =
        (diagGL w:M3 K)*((h*compGL d*compGL d:GL (Fin 3) K):M3 K):=by
      rw [uvm,uvm,ma,hCD_mat,Matrix.mul_smul,← ma,
        ma (h:M3 K),hCD_mat,Matrix.mul_smul,← ma,hc1,hc1v]
      simp only [smul_mul_assoc,Matrix.mul_smul,smul_smul,ma]
      rw [show (w:K)⁻¹*((w:K)⁻¹*(w:K) ^ 2)=1 by field_simp [w.ne_zero],one_smul]
    have hcommC':elt (h*compGL d*compGL d) 1*C=C*elt (h*compGL d*compGL d) 1:=by
      have hEq:elt (h*compGL d*compGL d) 1=elt h 1*C * C:=by
        rw [L131,L90,mul_one,L131,L90,mul_one]
      rw [hEq,mul_assoc,mul_assoc,← mul_assoc (elt h 1),hC,mul_assoc,← mul_assoc (elt h 1),hC,mul_assoc]
    have hmem:=hstrict (h*compGL d*compGL d) hcommD' hcommC'
    have hEq:elt h 1=elt (h*compGL d*compGL d) 1*C⁻¹*C⁻¹ := by
      rw [show elt (h*compGL d*compGL d) 1=elt h 1*C * C by
        rw [L131,L90,mul_one,L131,L90,mul_one]]
      group
    rw [hEq];exact mul_mem (mul_mem hmem (inv_mem hCmem)) (inv_mem hCmem)
lemma L16 [Finite K] {σ : RingAut K} {w s d:Kˣ}
    (hV:(Entry.heis σ w s d).Valid) :
    IsMaxAbelian (Entry.heis σ w s d).toSubgroup:=by
  rcases hV with ⟨hw3,hwne,hσ,hsd⟩
  set Fw:=Subfield.closure ({(w:K)} : Set K)
  have hσeq : σ = L103 Fw:=L38 Fw σ hσ
  set D:=elt (diagGL w) 1
  set C:=elt (compGL d) 1
  set S:=elt (diagGL s) σ
  have hσw : σ (w:K)=(w:K):=by
    rw [hσeq];exact (L9 Fw (w:K)).mpr (Subfield.subset_closure rfl)
  have hDC:D*C=C*D:=by
    rw [L100];refine ⟨rfl,w,?_⟩
    simp only [L75];exact L19 hw3
  have hDS:D*S=S*D:=by
    rw [L100];refine ⟨by simp,1,?_⟩
    simp only [L75,uvo,one_smul]
    ext i j;fin_cases i <;> fin_cases j <;>
      simp [L116,mul_apply,fs3,hσw,map_pow] <;> ring
  have hCS:C*S=S*C:=by
    rw [L100];refine ⟨by simp,s⁻¹,?_⟩
    simp only [L75];exact L13 hsd
  apply L1
  · apply L26
    intro x hx y hy;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | rfl | exact hDC | exact hDC.symm | exact hDS | exact hDS.symm | exact hCS | exact hCS.symm
  · intro x hx
    obtain ⟨h,hx_eq⟩:=L83 x
    set τ := x.right
    rw [hx_eq] at hx ⊢
    have hDmem:D∈(Entry.heis σ w s d).toSubgroup:=sgsc (by simp [D])
    have hCmem:C∈(Entry.heis σ w s d).toSubgroup:=sgsc (by simp [C])
    have hSmem:S∈(Entry.heis σ w s d).toSubgroup:=sgsc (by simp [S])
    have hD:elt h τ * D=D*elt h τ := hx D hDmem;have hC:elt h τ * C=C*elt h τ := hx C hCmem
    have hτw : τ (w:K)=(w:K):=L51 hw3 hwne h τ hD hC
    have hτFw:∀ a∈Fw,τ a=a:=by
      intro a ha
      let Sfix:Subfield K :=
        { carrier := {a:K | τ a=a}
          mul_mem':=fun ha hb => by change τ (_*_)=_;rw [map_mul,ha,hb]
          one_mem':=map_one τ
          add_mem':=fun ha hb => by change τ (_+_)=_;rw [map_add,ha,hb]
          zero_mem':=map_zero τ
          neg_mem':=fun ha => by change τ (-_) = -_;rw [map_neg,ha]
          inv_mem':=fun {a} ha => by change τ a⁻¹=a⁻¹;rw [map_inv₀,ha] }
      have hle:Fw ≤ Sfix:=Subfield.closure_le.mpr (by rintro _ rfl;exact hτw)
      exact hle ha
    obtain ⟨m,hm⟩:=L5 Fw τ hτFw;rw [← hσeq] at hm
    set y:=elt h τ * (S ^ m)⁻¹
    have hy_right:y.right=1:=by
      dsimp [y]
      have hSpow:(S ^ m).right = σ ^ m:=by
        change SemidirectProduct.rightHom (S ^ m) = σ ^ m;rw [map_pow];rfl
      change (elt h τ).right*((S ^ m).right)⁻¹=1;rw [hSpow];change τ * (σ ^ m)⁻¹=1;rw [hm.2,mul_inv_cancel]
    obtain ⟨h',hh'⟩:=L83 y;rw [hy_right] at hh'
    have hSm_D:∀ k:ℕ,S ^ k*D=D*S ^ k:=by
      intro k;induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,mul_assoc,hDS.symm,← mul_assoc,ih,mul_assoc]
    have hSm_C:∀ k:ℕ,S ^ k*C=C*S ^ k:=by
      intro k;induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,mul_assoc,hCS.symm,← mul_assoc,ih,mul_assoc]
    have hinv_D:(S ^ m)⁻¹*D=D*(S ^ m)⁻¹ := by
      calc (S ^ m)⁻¹*D=(S ^ m)⁻¹*(D*S ^ m)*(S ^ m)⁻¹ := by group
        _=(S ^ m)⁻¹*(S ^ m*D)*(S ^ m)⁻¹ := by rw [← hSm_D m]
        _=D*(S ^ m)⁻¹ := by group
    have hinv_C:(S ^ m)⁻¹*C=C*(S ^ m)⁻¹ := by
      calc (S ^ m)⁻¹*C=(S ^ m)⁻¹*(C*S ^ m)*(S ^ m)⁻¹ := by group
        _=(S ^ m)⁻¹*(S ^ m*C)*(S ^ m)⁻¹ := by rw [← hSm_C m]
        _=C*(S ^ m)⁻¹ := by group
    have hyD:elt h' 1*D=D*elt h' 1:=by
      rw [← hh'];dsimp [y];rw [mul_assoc,hinv_D,← mul_assoc,hD,mul_assoc]
    have hyC:elt h' 1*C=C*elt h' 1:=by
      rw [← hh'];dsimp [y];rw [mul_assoc,hinv_C,← mul_assoc,hC,mul_assoc]
    have hy_mem:y∈(Entry.heis σ w s d).toSubgroup:=by
      rw [hh'];have h1:=L34 hw3 hwne h' hyD hyC
      exact Subgroup.closure_mono (by intro z hz;simp at hz ⊢;tauto) h1
    have hx_eq':elt h τ = y*S ^ m:=by dsimp [y];group
    rw [hx_eq'];exact mul_mem hy_mem (pow_mem hSmem m)
lemma L11 {a b c r:K} {e1:M3 K}
    (he1_kill:e1*(comp a b c - r•(1:M3 K))=0)
    (he1_idemp:e1*e1=e1) (h:GL (Fin 3) K) (τ : RingAut K)
    (hconj:(h:M3 K)*e1.map ⇑τ = (1 - e1)*(h:M3 K)) :
    False:=by
  let u1:Fin 3 → K := ![-r,1,0];let u2:Fin 3 → K := ![0,-r,1]
  have hu1_col:u1=fun i => (comp a b c - r•(1:M3 K)) i 0:=by
    ext i;fin_cases i <;> simp [u1,S_mo_378037.comp]
  have hu2_col:u2=fun i => (comp a b c - r•(1:M3 K)) i 1:=by
    ext i;fin_cases i <;> simp [u2,S_mo_378037.comp]
  have he1_u1:e1 *ᵥ u1=0:=by
    ext i
    have h0:=congrFun (congrFun he1_kill i) 0
    simpa [hu1_col,mulVec,dotProduct,mul_apply] using h0
  have he1_u2:e1 *ᵥ u2=0:=by
    ext i
    have h0:=congrFun (congrFun he1_kill i) 1
    simpa [hu2_col,mulVec,dotProduct,mul_apply] using h0
  let v1:Fin 3 → K:=fun i => τ (u1 i)
  let v2:Fin 3 → K:=fun i => τ (u2 i)
  have hmap_mulVec:∀ (M:M3 K) (v:Fin 3 → K),
      M.map ⇑τ *ᵥ (fun i => τ (v i))=fun i => τ ((M *ᵥ v) i):=by
    intro M v;ext i;simp [mulVec,dotProduct,map_sum,map_mul]
  let w1:Fin 3 → K:=(h:M3 K) *ᵥ v1;let w2:Fin 3 → K:=(h:M3 K) *ᵥ v2
  have he1_w1:e1 *ᵥ w1=w1:=by
    have h0:(1 - e1) *ᵥ w1=0:=by
      dsimp [w1];rw [mulVec_mulVec,← hconj,← mulVec_mulVec,hmap_mulVec,he1_u1]
      ext i;simp [mulVec,dotProduct]
    rw [Matrix.sub_mulVec,one_mulVec,sub_eq_zero] at h0;exact h0.symm
  have he1_w2:e1 *ᵥ w2=w2:=by
    have h0:(1 - e1) *ᵥ w2=0:=by
      dsimp [w2];rw [mulVec_mulVec,← hconj,← mulVec_mulVec,hmap_mulVec,he1_u2]
      ext i;simp [mulVec,dotProduct]
    rw [Matrix.sub_mulVec,one_mulVec,sub_eq_zero] at h0;exact h0.symm
  have hu_indep:∀ c1 c2:K,c1•u1+c2•u2=0 → c1=0∧c2=0:=by
    intro c1 c2 h0
    have h2:c2=0:=by simpa [u1,u2] using congrFun h0 2
    have h1:c1=0:=by simpa [u1,u2,h2] using congrFun h0 1
    exact ⟨h1,h2⟩
  have hw_indep:∀ c1 c2:K,c1•w1+c2•w2=0 → c1=0∧c2=0:=by
    intro c1 c2 h0
    have hlin:(h:M3 K) *ᵥ (c1•v1+c2•v2)=0:=by
      simpa [mulVec_add,mulVec_smul,w1,w2] using h0
    have hv0:c1•v1+c2•v2=0:=by
      have h1:=congrArg (fun v => ((h⁻¹ : GL (Fin 3) K):M3 K) *ᵥ v) hlin
      rw [mulVec_mulVec,← uvm,inv_mul_cancel,uvo,one_mulVec,mulVec_zero] at h1;exact h1
    have h2:c2=0:=by
      have:=congrFun hv0 2
      simpa [v1,v2,u1,u2] using this
    have h1:c1=0:=by
      have:=congrFun hv0 1
      simpa [v1,v2,u1,u2,h2] using this
    exact ⟨h1,h2⟩
  let vecs:Fin 4 → (Fin 3 → K) := ![u1,u2,w1,w2]
  have hli:LinearIndependent K vecs:=by
    rw [Fintype.linearIndependent_iff];intro cs hsum;rw [Fin.sum_univ_four] at hsum
    simp only [vecs,cons_val_zero,cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.tail_cons,head_cons] at hsum
    have he1_sum:cs 2•w1+cs 3•w2=0:=by
      have h1:=congrArg (fun v => e1 *ᵥ v) hsum
      simp only [mulVec_add,mulVec_smul,he1_u1,he1_u2,he1_w1,he1_w2,
        smul_zero,zero_add,mulVec_zero] at h1
      exact h1
    obtain ⟨hc2,hc3⟩:=hw_indep (cs 2) (cs 3) he1_sum;rw [hc2,hc3,zero_smul,zero_smul,add_zero,add_zero] at hsum;obtain ⟨hc0,hc1⟩:=hu_indep (cs 0) (cs 1) hsum
    intro i;fin_cases i <;> assumption
  have hle:=hli.fintype_card_le_finrank;simp [Module.finrank_pi,Fintype.card_fin] at hle
lemma L97 [Finite K] (F:Subfield K) {T:Shape K} (hT:T.Over F)
    (h:GL (Fin 3) K) (τ : RingAut K)
    (hcomm:∀ b:GL (Fin 3) K,(b:M3 K)∈T.ring F →
      elt h τ * elt b 1=elt b 1*elt h τ) :
    ∀ x∈F,τ x=x:=by
  classical
  let _:Fintype F:=Fintype.ofFinite F
  have hcomm_mat:∀ b:GL (Fin 3) K,(b:M3 K)∈T.ring F →
      ∃ c:Kˣ,(h:M3 K)*(b:M3 K).map ⇑τ =
        (c:K)•((b:M3 K)*(h:M3 K)):=by
    intro b hb;obtain ⟨_,c,hc⟩:=(L100 h b τ 1).mp (hcomm b hb);simp only [L75] at hc;exact ⟨c,hc⟩
  have hcard2:Nat.card F=2 → ∀ x∈F,τ x=x:=by
    intro h2 x hx
    have h2':Fintype.card F=2:=by rwa [← Nat.card_eq_fintype_card]
    have hsub:(⟨x,hx⟩:F)∈({(0:F),(1:F)} : Finset F):=by
      have heq:({(0:F),(1:F)} : Finset F)=Finset.univ:=by
        apply Finset.eq_univ_of_card;rw [Finset.card_pair zero_ne_one,h2']
      rw [heq];exact Finset.mem_univ _
    simp only [Finset.mem_insert,Finset.mem_singleton] at hsub
    rcases hsub with h0 | h1
    · have hx0:x=0:=congrArg Subtype.val h0;rw [hx0,map_zero]
    · have hx1:x=1:=congrArg Subtype.val h1;rw [hx1,map_one]
  cases T with
  | col =>
    have hfix_unip:∀ a∈F,(h:M3 K)*(τ a•E13 K)=(a•E13 K)*(h:M3 K):=by
      intro a ha;let M:M3 K := !![1,0,a;0,1,0;0,0,1]
      have hMdet:M.det≠0:=by dsimp [M];rw [L106];simp
      let bg:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero M hMdet
      have hbF:(bg:M3 K)∈(Shape.col:Shape K).ring F :=
        (L62 F _).mpr ⟨1,a,0,F.one_mem,ha,F.zero_mem,rfl⟩
      obtain ⟨c,hc⟩:=hcomm_mat bg hbF
      have hMeq:M=1+a•E13 K:=by dsimp [M];rw [L120];ext i j;fin_cases i <;> fin_cases j <;> simp [E13,E23,scalar_apply]
      have hMτ : M.map ⇑τ = 1 + τ a•E13 K:=by
        ext i j;fin_cases i <;> fin_cases j <;> simp [M,E13]
      have hsq0:((c:K)•M - 1) ^ 2=0:=by
        have h1:(h:M3 K)*(M.map ⇑τ - 1)=((c:K)•M - 1)*(h:M3 K):=by
          rw [mul_sub,sub_mul,mul_one,one_mul,smul_mul_assoc];exact congrArg (· - (h:M3 K)) hc
        have h2:(M.map ⇑τ - 1) ^ 2=0:=by
          rw [hMτ,add_sub_cancel_left,sq]
          ext i j;fin_cases i <;> fin_cases j <;> simp [E13,mul_apply,fs3]
        have h3:((c:K)•M - 1) ^ 2*(h:M3 K)=0:=by
          calc ((c:K)•M - 1) ^ 2*(h:M3 K)
              = ((c:K)•M - 1)*(((c:K)•M - 1)*(h:M3 K)):=by rw [sq,ma]
            _=((c:K)•M - 1)*((h:M3 K)*(M.map ⇑τ - 1)):=by rw [h1]
            _=(((c:K)•M - 1)*(h:M3 K))*(M.map ⇑τ - 1):=by rw [← ma]
            _=((h:M3 K)*(M.map ⇑τ - 1))*(M.map ⇑τ - 1):=by rw [h1]
            _=(h:M3 K)*(M.map ⇑τ - 1) ^ 2:=by rw [ma,← sq]
            _=0:=by rw [h2,mul_zero]
        have h4:=congrArg (· * ((h⁻¹ : GL (Fin 3) K):M3 K)) h3
        simpa [ma,← uvm] using h4
      have hc1:(c:K)=1:=by
        have h00:=congrFun (congrFun hsq0 0) 0;simp [M,sq,mul_apply,fs3] at h00;exact sub_eq_zero.mp h00
      change (h:M3 K)*M.map ⇑τ = (c:K)•(M*(h:M3 K)) at hc;rw [hc1,one_smul,hMτ,hMeq,mul_add,add_mul,mul_one,one_mul] at hc;exact add_left_cancel hc
    have hE13:(h:M3 K)*E13 K=E13 K*(h:M3 K):=by
      have:=hfix_unip 1 F.one_mem;simpa using this
    intro a ha;have h1:=hfix_unip a ha;rw [Matrix.mul_smul,smul_mul_assoc,hE13] at h1
    have hne:E13 K*(h:M3 K)≠0:=by
      intro h0
      have:=congrArg (· * ((h⁻¹ : GL (Fin 3) K):M3 K)) h0
      rw [ma,← uvm,mul_inv_cancel,uvo,mul_one,zero_mul] at this
      have:=congrFun (congrFun this 0) 2;simp [E13] at this
    by_contra hane
    have h2:(τ a - a)•(E13 K*(h:M3 K))=0:=by rw [sub_smul,h1,sub_self]
    exact hne ((smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hane))
  | row =>
    have hfix_unip:∀ a∈F,(h:M3 K)*(τ a•E12 K)=(a•E12 K)*(h:M3 K):=by
      intro a ha;let M:M3 K := !![1,a,0;0,1,0;0,0,1]
      have hMdet:M.det≠0:=by dsimp [M];rw [L110];simp
      let bg:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero M hMdet
      have hbF:(bg:M3 K)∈(Shape.row:Shape K).ring F :=
        (L63 F _).mpr ⟨1,a,0,F.one_mem,ha,F.zero_mem,rfl⟩
      obtain ⟨c,hc⟩:=hcomm_mat bg hbF
      have hMeq:M=1+a•E12 K:=by dsimp [M];rw [L117];ext i j;fin_cases i <;> fin_cases j <;> simp [E12,E13,scalar_apply]
      have hMτ : M.map ⇑τ = 1 + τ a•E12 K:=by
        ext i j;fin_cases i <;> fin_cases j <;> simp [M,E12]
      have hsq0:((c:K)•M - 1) ^ 2=0:=by
        have h1:(h:M3 K)*(M.map ⇑τ - 1)=((c:K)•M - 1)*(h:M3 K):=by
          rw [mul_sub,sub_mul,mul_one,one_mul,smul_mul_assoc];exact congrArg (· - (h:M3 K)) hc
        have h2:(M.map ⇑τ - 1) ^ 2=0:=by
          rw [hMτ,add_sub_cancel_left,sq]
          ext i j;fin_cases i <;> fin_cases j <;> simp [E12,mul_apply,fs3]
        have h3:((c:K)•M - 1) ^ 2*(h:M3 K)=0:=by
          calc ((c:K)•M - 1) ^ 2*(h:M3 K)
              = ((c:K)•M - 1)*(((c:K)•M - 1)*(h:M3 K)):=by rw [sq,ma]
            _=((c:K)•M - 1)*((h:M3 K)*(M.map ⇑τ - 1)):=by rw [h1]
            _=(((c:K)•M - 1)*(h:M3 K))*(M.map ⇑τ - 1):=by rw [← ma]
            _=((h:M3 K)*(M.map ⇑τ - 1))*(M.map ⇑τ - 1):=by rw [h1]
            _=(h:M3 K)*(M.map ⇑τ - 1) ^ 2:=by rw [ma,← sq]
            _=0:=by rw [h2,mul_zero]
        have h4:=congrArg (· * ((h⁻¹ : GL (Fin 3) K):M3 K)) h3
        simpa [ma,← uvm] using h4
      have hc1:(c:K)=1:=by
        have h00:=congrFun (congrFun hsq0 0) 0;simp [M,sq,mul_apply,fs3] at h00;exact sub_eq_zero.mp h00
      change (h:M3 K)*M.map ⇑τ = (c:K)•(M*(h:M3 K)) at hc;rw [hc1,one_smul,hMτ,hMeq,mul_add,add_mul,mul_one,one_mul] at hc;exact add_left_cancel hc
    have hE12:(h:M3 K)*E12 K=E12 K*(h:M3 K):=by
      have:=hfix_unip 1 F.one_mem;simpa using this
    intro a ha;have h1:=hfix_unip a ha;rw [Matrix.mul_smul,smul_mul_assoc,hE12] at h1
    have hne:E12 K*(h:M3 K)≠0:=by
      intro h0
      have:=congrArg (· * ((h⁻¹ : GL (Fin 3) K):M3 K)) h0
      rw [ma,← uvm,mul_inv_cancel,uvo,mul_one,zero_mul] at this
      have:=congrFun (congrFun this 0) 1;simp [E12] at this
    by_contra hane
    have h2:(τ a - a)•(E12 K*(h:M3 K))=0:=by rw [sub_smul,h1,sub_self]
    exact hne ((smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hane))
  | cyclic a b c =>
    rcases hT with ⟨ha,hb,hc,_⟩
    by_cases hF2:Nat.card F=2
    · exact hcard2 hF2
    have hF3:∃ s0∈F,s0≠0∧s0≠1:=by
      have hlt:2 < Fintype.card F:=by
        have h1:1 < Fintype.card F:=Fintype.one_lt_card;rw [Nat.card_eq_fintype_card] at hF2;omega
      have hne:(Finset.univ \ {(0:F),(1:F)}).Nonempty:=by
        rw [Finset.nonempty_iff_ne_empty];intro hemp;have hsub:(Finset.univ:Finset F)⊆{(0:F),(1:F)} := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have:=Finset.card_le_card hsub
        rw [Finset.card_univ,Finset.card_pair zero_ne_one] at this;omega
      rcases hne with ⟨s0,hs0⟩
      simp only [Finset.mem_sdiff,Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_and,not_or] at hs0
      exact ⟨s0.1,s0.2,fun h => hs0.1 (Subtype.ext h),fun h => hs0.2 (Subtype.ext h)⟩
    set C:=comp a b c
    let fval:K → K:=fun t => t ^ 3 - c*t ^ 2 - b*t - a
    have hC_cube:C ^ 3=a•(1:M3 K)+b•C+c•C ^ 2:=L128 a b c
    have hC_indep:∀ x y z:K,
        x•(1:M3 K)+y•C+z•C ^ 2=0 → x=0∧y=0∧z=0:=by
      intro x y z h0;have hcol:=L57 a b c x y z
      refine ⟨?_,?_,?_⟩
      · have:=congrFun (congrFun h0 0) 0;rwa [hcol.1] at this
      · have:=congrFun (congrFun h0 1) 0;rwa [hcol.2.1] at this
      · have:=congrFun (congrFun h0 2) 0;rwa [hcol.2.2] at this
    have hC_det_shift:∀ s:K,(s•(1:M3 K)+C).det = -fval (-s):=by
      intro s;dsimp [C,fval];simp [S_mo_378037.comp,det_fin_three];ring
    by_cases hroot:∃ r0∈F,fval r0=0
    · rcases hroot with ⟨r0,hr0F,hr0⟩
      let p:K:=r0 - c;let q:K:=r0 ^ 2 - c*r0 - b;have hpF:p∈F:=F.sub_mem hr0F hc;have hqF:q∈F:=F.sub_mem (F.sub_mem (F.pow_mem hr0F 2) (F.mul_mem hc hr0F)) hb
      let gval:K → K:=fun t => t ^ 2+p * t+q
      let G:M3 K:=C ^ 2+p•C+q•1
      have hCG:(C - r0•(1:M3 K))*G=0:=by
        have hC12:C*C ^ 2=C ^ 3:=(pow_succ' C 2).symm;dsimp [G,p,q];simp only [sub_mul,mul_add,Matrix.mul_smul,smul_mul_assoc,one_mul,mul_one,← sq,hC12,hC_cube]
        ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply]
        dsimp [fval] at hr0;linear_combination -(1:M3 K) i j*hr0
      have hfrom_idemp:∀ (r1:K) (e1:M3 K),
          e1∈(Shape.cyclic a b c).ring F → e1*e1=e1 → e1≠0 → e1≠1 →
          e1*(C - r1•1)=0 → ∀ x∈F,τ x=x:=by
        intro r1 e1 he1F he1_id he1_ne0 he1_ne1 he1_kill
        have he1_indep:∀ x y:K,x•(1:M3 K)+y•e1=0 → x=0∧y=0:=by
          intro x y h0
          by_cases hy:y=0
          · rw [hy,zero_smul,add_zero] at h0
            exact ⟨by simpa using congrFun (congrFun h0 0) 0,hy⟩
          · exfalso
            have h1:e1=(-x / y)•1:=by
              have h2:=congrArg (fun M => y⁻¹•M) h0
              rw [smul_add,smul_smul,smul_smul,inv_mul_cancel₀ hy,one_smul,smul_zero] at h2;have h3:=eq_neg_of_add_eq_zero_right h2
              rw [h3];ext i j;simp;ring
            have h2:=he1_id;rw [h1,smul_mul_assoc,Matrix.mul_smul,one_mul,smul_smul] at h2;have h3:=congrFun (congrFun h2 0) 0;simp at h3
            have h4:(-x / y)*(-x / y - 1)=0:=by linear_combination h3
            rcases mul_eq_zero.mp h4 with hz | ho
            · exact he1_ne0 (by rw [h1,hz,zero_smul])
            · exact he1_ne1 (by rw [h1,sub_eq_zero.mp ho,one_smul])
        have hu_unit:∀ s∈F,s≠0 →
            ∃ c:Kˣ,(h:M3 K)*(τ s•e1.map ⇑τ + (1 - e1.map ⇑τ)) =
              (c:K)•((s•e1+(1 - e1))*(h:M3 K)):=by
          intro s hsF hs0;let M:M3 K:=s•e1+(1 - e1);let Minv:M3 K:=s⁻¹•e1+(1 - e1)
          have hMM:M*Minv=1:=by
            dsimp [M,Minv]
            have h1e:e1*(1 - e1)=0:=by rw [mul_sub,mul_one,he1_id,sub_self]
            have he1':(1 - e1)*e1=0:=by rw [sub_mul,one_mul,he1_id,sub_self]
            have h2e:(1 - e1)*(1 - e1)=1 - e1:=by rw [mul_sub,mul_one,sub_mul,one_mul,he1_id];abel
            rw [add_mul,mul_add,mul_add,smul_mul_assoc,Matrix.mul_smul,smul_smul,
              mul_inv_cancel₀ hs0,one_smul,he1_id,smul_mul_assoc,h1e,smul_zero,
              Matrix.mul_smul,he1',smul_zero,h2e,add_zero,zero_add]
            abel
          have hMdet:M.det≠0:=by
            intro hd0
            have:=congrArg Matrix.det hMM
            rw [det_mul,hd0,zero_mul,det_one] at this;exact zero_ne_one this
          let bg:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero M hMdet
          have hbF:(bg:M3 K)∈(Shape.cyclic a b c).ring F:=by
            change s•e1+(1 - e1)∈(Shape.cyclic a b c).ring F;rw [← L40];exact add_mem (mul_mem (srsc (Or.inl ⟨s,hsF,rfl⟩)) he1F) (sub_mem (one_mem _) he1F)
          obtain ⟨c,hc⟩:=hcomm_mat bg hbF
          refine ⟨c,?_⟩
          have hMτ : M.map ⇑τ = τ s•e1.map ⇑τ + (1 - e1.map ⇑τ):=by
            ext i j;simp [M,Matrix.one_apply]
          rwa [← hMτ]
        obtain ⟨s0,hs0F,hs0_0,hs0_1⟩:=hF3;obtain ⟨c0,hc0⟩:=hu_unit s0 hs0F hs0_0
        have hτs0_ne1 : τ s0 - 1≠0:=sub_ne_zero.mpr (fun h0 => hs0_1 (τ.injective (by simpa using h0)))
        let lam:K:=(c0:K)*(s0 - 1) / (τ s0 - 1);let mu:K:=((c0:K) - 1) / (τ s0 - 1)
        have hhe1:(h:M3 K)*e1.map ⇑τ = (lam•e1+mu•1)*(h:M3 K):=by
          have h1:(τ s0 - 1)•((h:M3 K)*e1.map ⇑τ) =
              (((c0:K)*(s0 - 1))•e1+((c0:K) - 1)•1)*(h:M3 K):=by
            have hL:(h:M3 K)*(τ s0•e1.map ⇑τ + (1 - e1.map ⇑τ)) =
                (τ s0 - 1)•((h:M3 K)*e1.map ⇑τ)+(h:M3 K):=by
              rw [mul_add,mul_sub,mul_one,Matrix.mul_smul,sub_smul,one_smul];abel
            have hR:(c0:K)•((s0•e1+(1 - e1))*(h:M3 K)) =
                (((c0:K)*(s0 - 1))•e1+((c0:K) - 1)•1)*(h:M3 K)+(h:M3 K):=by
              simp only [add_mul,sub_mul,smul_mul_assoc,one_mul]
              ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul];ring
            rw [hL,hR] at hc0;exact add_right_cancel hc0
          have h2:=congrArg (fun M => (τ s0 - 1)⁻¹•M) h1
          rw [smul_smul,inv_mul_cancel₀ hτs0_ne1,one_smul,← smul_mul_assoc,smul_add,smul_smul,smul_smul] at h2
          simpa [lam,mu,div_eq_inv_mul] using h2
        have hid:(lam•e1+mu•(1:M3 K))*(lam•e1+mu•1)=lam•e1+mu•1:=by
          have h1:(h:M3 K)*(e1.map ⇑τ * e1.map ⇑τ)=(h:M3 K)*e1.map ⇑τ := by
            rw [← L112,he1_id]
          rw [← ma,hhe1,ma,hhe1,← ma] at h1;have h2:=congrArg (· * ((h⁻¹ : GL (Fin 3) K):M3 K)) h1
          simpa [ma,← uvm] using h2
        have hcoef:(mu ^ 2 - mu)•(1:M3 K)+(lam ^ 2+2 * lam*mu - lam)•e1=0:=by
          have h1:(lam•e1+mu•(1:M3 K))*(lam•e1+mu•1) - (lam•e1+mu•1)=0 :=
            sub_eq_zero.mpr hid
          rw [← h1];simp only [add_mul,mul_add,smul_mul_assoc,Matrix.mul_smul,he1_id,mul_one,one_mul,smul_smul]
          ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul];ring
        obtain ⟨hmu,hlam⟩:=he1_indep _ _ hcoef
        have hhe1_eq:(h:M3 K)*e1.map ⇑τ = e1*(h:M3 K):=by
          have hmu01:mu=0∨mu=1:=by
            have:mu*(mu - 1)=0:=by linear_combination hmu
            rcases mul_eq_zero.mp this with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (sub_eq_zero.mp h1)
          rcases hmu01 with hmu0 | hmu1
          · rw [hmu0] at hlam hhe1
            have hlam01:lam=0∨lam=1:=by
              have:lam*(lam - 1)=0:=by linear_combination hlam
              rcases mul_eq_zero.mp this with h0 | h1
              · exact Or.inl h0
              · exact Or.inr (sub_eq_zero.mp h1)
            rcases hlam01 with hlam0 | hlam1
            · exfalso
              rw [hlam0] at hhe1;simp only [zero_smul,add_zero,zero_mul] at hhe1
              have h1:=congrArg (fun M => ((h⁻¹ : GL (Fin 3) K):M3 K)*M) hhe1
              rw [← ma,← uvm,inv_mul_cancel,uvo,one_mul,mul_zero] at h1;apply he1_ne0;ext i j
              have:=congrFun (congrFun h1 i) j;exact τ.injective (by simpa using this)
            · rw [hlam1] at hhe1;simpa using hhe1
          · rw [hmu1] at hlam hhe1
            have hlam0m1:lam=0∨lam = -1:=by
              have:lam*(lam+1)=0:=by linear_combination hlam
              rcases mul_eq_zero.mp this with h0 | h1
              · exact Or.inl h0
              · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
            rcases hlam0m1 with hlam0 | hlam_m1
            · exfalso
              rw [hlam0] at hhe1;simp only [zero_smul,zero_add,one_smul,one_mul] at hhe1
              have h1:=congrArg (fun M => ((h⁻¹ : GL (Fin 3) K):M3 K)*M) hhe1
              rw [← ma,← uvm,inv_mul_cancel,uvo,one_mul] at h1;apply he1_ne1;ext i j
              have : τ (e1 i j) = τ ((1:M3 K) i j):=by
                have:=congrFun (congrFun h1 i) j
                simpa [Matrix.one_apply] using this
              exact τ.injective this
            · exfalso
              rw [hlam_m1] at hhe1
              have hconj:(h:M3 K)*e1.map ⇑τ = (1 - e1)*(h:M3 K):=by
                rw [hhe1];congr 1;simp [sub_eq_add_neg,add_comm]
              exact L11 he1_kill he1_id h τ hconj
        intro x hxF
        by_cases hx0:x=0
        · rw [hx0,map_zero]
        obtain ⟨cx,hcx⟩:=hu_unit x hxF hx0
        have hL:(h:M3 K)*(τ x•e1.map ⇑τ + (1 - e1.map ⇑τ)) =
            ((τ x - 1)•e1+1)*(h:M3 K):=by
          rw [mul_add,mul_sub,mul_one,Matrix.mul_smul,hhe1_eq,add_mul,smul_mul_assoc,one_mul]
          ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul];ring
        rw [hL,← smul_mul_assoc] at hcx;have hcancel:=congrArg (· * ((h⁻¹ : GL (Fin 3) K):M3 K)) hcx;simp only [ma,← uvm,mul_inv_cancel,uvo,mul_one] at hcancel
        have hdiff:(1 - (cx:K))•(1:M3 K)+(τ x - 1 - (cx:K)*(x - 1))•e1=0:=by
          have:=sub_eq_zero.mpr hcancel
          rw [← this]
          ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul];ring
        obtain ⟨hc1,htx⟩:=he1_indep _ _ hdiff;have hcx1:(cx:K)=1:=(sub_eq_zero.mp hc1).symm;rw [hcx1,one_mul] at htx;linear_combination htx
      by_cases hgr0:gval r0=0
      · let s0:K := -(p+r0)
        have hs0F:s0∈F:=F.neg_mem (F.add_mem hpF hr0F)
        have hGfac:G=(C - r0•1)*(C - s0•1):=by
          have hqeq:q=r0*s0:=by dsimp [s0];linear_combination hgr0
          dsimp [G];rw [L76]
          ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,hqeq,s0];ring
        by_cases hsr:s0=r0
        ·
          let N:=C - r0•(1:M3 K)
          have hN3:N ^ 3=0:=by
            rw [pow_succ',sq]
            calc N*((C - r0•1)*(C - r0•1))=(C - r0•1)*((C - r0•1)*(C - s0•1)):=by rw [hsr]
              _=(C - r0•1)*G:=by rw [← hGfac]
              _=0:=hCG
          have hN_ne:N≠0:=by
            intro h0
            have h1:(-r0)•(1:M3 K)+(1:K)•C+(0:K)•C ^ 2=0:=by
              rw [← h0];dsimp [N];ext i j;simp;ring
            exact one_ne_zero (hC_indep _ _ _ h1).2.1
          have hN_indep:∀ u v w:K,u•(1:M3 K)+v•N+w•N ^ 2=0 → u=0:=by
            intro u v w h0
            have h1:=congrArg (fun M => N ^ 2*M) h0
            rw [mul_zero,mul_add,mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,mul_one,
              show N ^ 2*N=N ^ 3 from (pow_succ N 2).symm,
              show N ^ 2*N ^ 2=N*N ^ 3 by rw [← pow_add,← pow_succ'],
              hN3,smul_zero,mul_zero,smul_zero,add_zero,add_zero] at h1
            have hN2ne:N ^ 2≠0:=by
              intro h2
              have h3:r0 ^ 2•(1:M3 K)+(-2*r0)•C+(1:K)•C ^ 2=N ^ 2:=by
                conv_rhs => rw [sq];dsimp [N];rw [L76]
                ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
              rw [h2] at h3;exact one_ne_zero (hC_indep _ _ _ h3).2.2
            exact (smul_eq_zero.mp h1).resolve_right hN2ne
          have hfix_N:∀ x∈F,(h:M3 K)*(τ x•N.map ⇑τ)=(x•N)*(h:M3 K):=by
            intro x hxF;let M:=(1:M3 K)+x•N;let Minv:=(1:M3 K) - x•N+x ^ 2•N ^ 2
            have hMM:M*Minv=1:=by
              dsimp [M,Minv]
              simp only [add_mul,mul_add,mul_sub,sub_mul,smul_mul_assoc,Matrix.mul_smul,one_mul,mul_one,
                smul_smul,show N*N=N ^ 2 from (sq N).symm,
                show N*N ^ 2=N ^ 3 from (pow_succ' N 2).symm,hN3,smul_zero]
              ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.zero_apply,smul_eq_mul];ring
            have hMdet:M.det≠0:=by
              intro hd0;have:=congrArg Matrix.det hMM;rw [det_mul,hd0,zero_mul,det_one] at this;exact zero_ne_one this
            let bg:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero M hMdet
            have hbF:(bg:M3 K)∈(Shape.cyclic a b c).ring F :=
              add_mem (one_mem _) (by
                rw [← L40];exact mul_mem (srsc (Or.inl ⟨x,hxF,rfl⟩))
                  (sub_mem (srsc (Or.inr rfl))
                    (by rw [← L40];exact mul_mem (srsc (Or.inl ⟨r0,hr0F,rfl⟩)) (one_mem _))))
            obtain ⟨cx,hcx⟩:=hcomm_mat bg hbF
            have hMτ : M.map ⇑τ = 1 + τ x•N.map ⇑τ := by
              dsimp [M];rw [L108,L114,L101]
            have hcb3:((cx:K)•M - 1) ^ 3=0:=by
              have h1:(h:M3 K)*(M.map ⇑τ - 1)=((cx:K)•M - 1)*(h:M3 K):=by
                rw [mul_sub,sub_mul,mul_one,one_mul,smul_mul_assoc];exact congrArg (· - (h:M3 K)) hcx
              have h2:(M.map ⇑τ - 1) ^ 3=0:=by
                rw [hMτ,add_sub_cancel_left,_root_.smul_pow,← L107,hN3]
                have hz:(0:M3 K).map ⇑τ = 0:=by ext i j;exact map_zero τ
                rw [hz,smul_zero]
              have h3:((cx:K)•M - 1) ^ 3*(h:M3 K)=0:=by
                calc ((cx:K)•M - 1) ^ 3*(h:M3 K)
                    = ((cx:K)•M - 1)*(((cx:K)•M - 1)*(((cx:K)•M - 1)*(h:M3 K))):=by
                        rw [pow_succ',sq,ma,ma]
                  _=((cx:K)•M - 1)*(((cx:K)•M - 1)*((h:M3 K)*(M.map ⇑τ - 1))):=by rw [← h1]
                  _=((cx:K)•M - 1)*((((cx:K)•M - 1)*(h:M3 K))*(M.map ⇑τ - 1)):=by
                        simp only [ma]
                  _=((cx:K)•M - 1)*(((h:M3 K)*(M.map ⇑τ - 1))*(M.map ⇑τ - 1)):=by rw [← h1]
                  _=(((cx:K)•M - 1)*(h:M3 K))*((M.map ⇑τ - 1)*(M.map ⇑τ - 1)):=by
                        simp only [ma]
                  _=(h:M3 K)*(M.map ⇑τ - 1) ^ 3:=by
                        rw [← h1,pow_succ',sq];simp only [ma]
                  _=0:=by rw [h2,mul_zero]
              have h4:=congrArg (· * ((h⁻¹ : GL (Fin 3) K):M3 K)) h3
              simpa [ma,← uvm] using h4
            have hcx1:(cx:K)=1:=by
              have hexp:((cx:K)•M - 1) ^ 3 =
                  ((cx:K) - 1) ^ 3•1+(3*((cx:K) - 1) ^ 2*((cx:K)*x))•N +
                  (3*((cx:K) - 1)*((cx:K)*x) ^ 2)•N ^ 2:=by
                have hM':(cx:K)•M - 1=((cx:K) - 1)•1+((cx:K)*x)•N:=by
                  dsimp [M];ext i j;simp;ring
                rw [hM',show ∀ X:M3 K,X ^ 3=X*(X*X) by intro X;rw [pow_succ',sq]]
                simp only [add_mul,mul_add,smul_mul_assoc,Matrix.mul_smul,one_mul,mul_one,
                  smul_smul,show N*N=N ^ 2 from (sq N).symm,
                  show N*N ^ 2=N ^ 3 from (pow_succ' N 2).symm,
                  show N ^ 2*N=N ^ 3 from (pow_succ N 2).symm,hN3,smul_zero,add_zero]
                ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
              rw [hexp] at hcb3;exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (hN_indep _ _ _ hcb3))
            change (h:M3 K)*M.map ⇑τ = (cx:K)•(M*(h:M3 K)) at hcx
            rw [hcx1,one_smul,hMτ,mul_add,mul_one,show M*(h:M3 K) =
              (h:M3 K)+(x•N)*(h:M3 K) by dsimp [M];rw [add_mul,one_mul]] at hcx
            exact add_left_cancel hcx
          have hN1:(h:M3 K)*N.map ⇑τ = N*(h:M3 K):=by
            have:=hfix_N 1 F.one_mem;simpa using this
          intro x hxF;have h1:=hfix_N x hxF;rw [Matrix.mul_smul,smul_mul_assoc,hN1] at h1
          have hne:N*(h:M3 K)≠0:=by
            intro h0;apply hN_ne
            have:=congrArg (· * ((h⁻¹ : GL (Fin 3) K):M3 K)) h0
            simpa [ma,← uvm] using this
          by_contra hxne
          have h2:(τ x - x)•(N*(h:M3 K))=0:=by rw [sub_smul,h1,sub_self]
          exact hne ((smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hxne))
        ·
          let d0:=s0 - r0;have hd0:d0≠0:=sub_ne_zero.mpr hsr;have hd0F:d0∈F:=F.sub_mem hs0F hr0F;let e1:M3 K:=(d0 ^ 2)⁻¹•(C - r0•1) ^ 2
          have he1F:e1∈(Shape.cyclic a b c).ring F:=by
            have h1:(C - r0•(1:M3 K)) ^ 2 =
                r0 ^ 2•1+(-2*r0)•C+(1:K)•C ^ 2:=by
              rw [sq,L76]
              ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
            have h2F:(2:K)∈F:=by rw [← one_add_one_eq_two];exact F.add_mem F.one_mem F.one_mem
            rw [L37 F ha hb hc]
            refine ⟨(d0 ^ 2)⁻¹*r0 ^ 2,(d0 ^ 2)⁻¹*(-2*r0),(d0 ^ 2)⁻¹,
              F.mul_mem (F.inv_mem (F.pow_mem hd0F 2)) (F.pow_mem hr0F 2),
              F.mul_mem (F.inv_mem (F.pow_mem hd0F 2)) (F.mul_mem (F.neg_mem h2F) hr0F),
              F.inv_mem (F.pow_mem hd0F 2),?_⟩
            dsimp [e1];rw [h1,smul_add,smul_add,smul_smul,smul_smul,smul_smul,mul_one]
          have he1_kill:e1*(C - s0•1)=0:=by
            dsimp [e1];rw [smul_mul_assoc,
              show (C - r0•(1:M3 K)) ^ 2*(C - s0•1) =
                (C - r0•1)*((C - r0•1)*(C - s0•1)) by rw [sq,ma],
              ← hGfac,hCG,smul_zero]
          have he1_C:e1*C=s0•e1:=by
            rw [mul_sub,Matrix.mul_smul,mul_one,sub_eq_zero] at he1_kill;exact he1_kill
          have he1_id:e1*e1=e1:=by
            have h1:e1*(C - r0•1)=d0•e1:=by rw [mul_sub,he1_C,Matrix.mul_smul,mul_one,← sub_smul]
            have h2:e1*(C - r0•1) ^ 2=d0 ^ 2•e1:=by
              rw [sq,← ma,h1,smul_mul_assoc,h1,smul_smul,sq]
            dsimp only [e1];rw [Matrix.mul_smul,h2,smul_smul,inv_mul_cancel₀ (pow_ne_zero 2 hd0),one_smul]
          have he1_ne0:e1≠0:=by
            intro h0
            have h1:r0 ^ 2•(1:M3 K)+(-2*r0)•C+(1:K)•C ^ 2=0:=by
              have h2:(C - r0•(1:M3 K)) ^ 2=0:=by
                have:=congrArg (fun M => d0 ^ 2•M) h0
                dsimp [e1] at this;rwa [smul_smul,mul_inv_cancel₀ (pow_ne_zero 2 hd0),one_smul,smul_zero] at this
              have h3:r0 ^ 2•(1:M3 K)+(-2*r0)•C+(1:K)•C ^ 2=(C - r0•1) ^ 2:=by
                conv_rhs => rw [sq,L76]
                ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
              rw [h3,h2]
            exact one_ne_zero (hC_indep _ _ _ h1).2.2
          have he1_ne1:e1≠1:=by
            intro h1
            have h2:C - s0•(1:M3 K)=0:=by
              calc C - s0•(1:M3 K)=1*(C - s0•1):=(one_mul _).symm
                _=e1*(C - s0•1):=by rw [h1]
                _=0:=he1_kill
            have h3:(-s0)•(1:M3 K)+(1:K)•C+(0:K)•C ^ 2=0:=by
              rw [← h2];ext i j;simp;ring
            exact one_ne_zero (hC_indep _ _ _ h3).2.1
          exact hfrom_idemp s0 e1 he1F he1_id he1_ne0 he1_ne1 he1_kill
      ·
        let e1:M3 K:=(gval r0)⁻¹•G;have hgr0F:gval r0∈F:=F.add_mem (F.add_mem (F.pow_mem hr0F 2) (F.mul_mem hpF hr0F)) hqF
        have hGF:G∈(Shape.cyclic a b c).ring F :=
          (L37 F ha hb hc G).mpr ⟨q,p,1,hqF,hpF,F.one_mem,by dsimp [G];simp only [one_smul];abel⟩
        have he1F:e1∈(Shape.cyclic a b c).ring F:=by
          dsimp [e1];rw [← L40];exact mul_mem (srsc (Or.inl ⟨(gval r0)⁻¹,F.inv_mem hgr0F,rfl⟩)) hGF
        have he1_kill:e1*(C - r0•1)=0:=by
          dsimp [e1];rw [smul_mul_assoc]
          have hcomm':G*(C - r0•1)=(C - r0•1)*G :=
            L125 _ _ _ (L122 _ le_top hGF)
              (L122 _ le_top (sub_mem (srsc (Or.inr rfl))
                (by rw [← L40];exact mul_mem (srsc (Or.inl ⟨r0,hr0F,rfl⟩)) (one_mem _))))
          rw [hcomm',hCG,smul_zero]
        have he1_C:e1*C=r0•e1:=by
          rw [mul_sub,Matrix.mul_smul,mul_one,sub_eq_zero] at he1_kill;exact he1_kill
        have he1_id:e1*e1=e1:=by
          have he1_C2:e1*C ^ 2=r0 ^ 2•e1:=by
            rw [sq,← ma,he1_C,smul_mul_assoc,he1_C,smul_smul,sq]
          have h1:e1*G=gval r0•e1:=by
            dsimp [G,gval];rw [mul_add,mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_one,he1_C2,he1_C];simp only [smul_smul,← add_smul]
          dsimp only [e1];rw [Matrix.mul_smul,h1,smul_smul,inv_mul_cancel₀ hgr0,one_smul]
        have he1_ne0:e1≠0:=by
          intro h0
          have hG0:G=0:=by
            have:=congrArg (fun M => gval r0•M) h0
            dsimp [e1] at this;rwa [smul_smul,mul_inv_cancel₀ hgr0,one_smul,smul_zero] at this
          have h1:q•(1:M3 K)+p•C+(1:K)•C ^ 2=0:=by
            rw [← hG0];dsimp [G];simp only [one_smul];abel
          exact one_ne_zero (hC_indep _ _ _ h1).2.2
        have he1_ne1:e1≠1:=by
          intro h1
          have h2:C - r0•(1:M3 K)=0:=by
            calc C - r0•(1:M3 K)=1*(C - r0•1):=(one_mul _).symm
              _=e1*(C - r0•1):=by rw [h1]
              _=0:=he1_kill
          have h3:(-r0)•(1:M3 K)+(1:K)•C+(0:K)•C ^ 2=0:=by
            rw [← h2];ext i j;simp;ring
          exact one_ne_zero (hC_indep _ _ _ h3).2.1
        exact hfrom_idemp r0 e1 he1F he1_id he1_ne0 he1_ne1 he1_kill
    ·
      push Not at hroot
      have hCdet:C.det≠0:=by
        have h:=hC_det_shift 0;simp only [zero_smul,zero_add,neg_zero] at h
        rw [h];exact neg_ne_zero.mpr (hroot 0 F.zero_mem)
      let bC:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero C hCdet;obtain ⟨cC,hcC⟩:=hcomm_mat bC (srsc (Or.inr rfl));change (h:M3 K)*C.map ⇑τ = (cC:K)•(C*(h:M3 K)) at hcC
      have hsc_c:∀ s∈F,s≠0 → (cC:K)*s = τ s:=by
        intro s hsF hs0
        have hdet:(s•(1:M3 K)+C).det≠0:=by
          rw [hC_det_shift s];exact neg_ne_zero.mpr (hroot (-s) (F.neg_mem hsF))
        let bs:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero (s•1+C) hdet
        have hbsF:(bs:M3 K)∈(Shape.cyclic a b c).ring F :=
          (L37 F ha hb hc _).mpr ⟨s,1,0,hsF,F.one_mem,F.zero_mem,by simp [bs,C]⟩
        obtain ⟨cs,hcs⟩:=hcomm_mat bs hbsF
        have hL:(h:M3 K)*(s•(1:M3 K)+C).map ⇑τ =
            (τ s•(1:M3 K)+(cC:K)•C)*(h:M3 K):=by
          rw [L108,L101,L114,mul_add,Matrix.mul_smul,mul_one,hcC,
            add_mul,smul_mul_assoc,smul_mul_assoc,one_mul]
        change (h:M3 K)*(s•(1:M3 K)+C).map ⇑τ =
          (cs:K)•((s•(1:M3 K)+C)*(h:M3 K)) at hcs
        rw [hL,← smul_mul_assoc] at hcs;have hcancel:=congrArg (· * ((h⁻¹ : GL (Fin 3) K):M3 K)) hcs;simp only [ma,← uvm,mul_inv_cancel,uvo,mul_one] at hcancel
        have hdiff:(τ s - (cs:K)*s)•(1:M3 K) +
            ((cC:K) - (cs:K))•C+(0:K)•C ^ 2=0:=by
          have:=sub_eq_zero.mpr hcancel
          rw [← this];ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul];ring
        obtain ⟨h1,h2,_⟩:=hC_indep _ _ _ hdiff;have hcs_eq:(cs:K)=(cC:K):=(sub_eq_zero.mp h2).symm;rw [hcs_eq] at h1;exact (sub_eq_zero.mp h1).symm
      have hcC1:(cC:K)=1:=by
        have:=hsc_c 1 F.one_mem one_ne_zero;simpa using this
      intro x hxF
      by_cases hx0:x=0
      · rw [hx0,map_zero]
      · have:=hsc_c x hxF hx0;rw [hcC1,one_mul] at this;exact this.symm
lemma L58 [Finite K] (F:Subfield K) {T:Shape K} (hT:T.Over F)
    (g:GL (Fin 3) K) (hg:(g:M3 K)∈T.ring ⊤)
    (h:GL (Fin 3) K) (hg_comm:elt h 1*elt g (L103 F)=elt g (L103 F)*elt h 1)
    (b:GL (Fin 3) K) (hbF:(b:M3 K)∈T.ring F)
    (c:Kˣ) (hbc:(h:M3 K)*(b:M3 K) =
      (c:K)•((b:M3 K)*(h:M3 K))) :
    (c:K)∈F:=by
  set σ := L103 F
  obtain ⟨_,lam,hlam⟩:=(L100 h g 1 σ).mp hg_comm;simp only [L75] at hlam
  have hgb:(g:M3 K)*(b:M3 K) =
      (b:M3 K)*(g:M3 K) :=
    L125 T _ _ hg (L122 T le_top hbF)
  have hbσ : (b:M3 K).map ⇑σ = (b:M3 K) :=
    L25 F hT hbF
  have hL:((h:M3 K)*(g:M3 K))*(b:M3 K) =
      (c:K)•((b:M3 K)*((h:M3 K)*(g:M3 K))):=by
    calc (h:M3 K)*(g:M3 K)*(b:M3 K)
        = (h:M3 K)*((g:M3 K)*(b:M3 K)):=by rw [ma]
      _=(h:M3 K)*((b:M3 K)*(g:M3 K)):=by rw [hgb]
      _=((h:M3 K)*(b:M3 K))*(g:M3 K):=by rw [← ma]
      _=(c:K)•((b:M3 K)*((h:M3 K)*(g:M3 K))):=by
          rw [hbc,smul_mul_assoc,ma]
  have hR:((h:M3 K)*(g:M3 K))*(b:M3 K) =
      σ (c:K)•((b:M3 K)*((h:M3 K)*(g:M3 K))):=by
    calc (h:M3 K)*(g:M3 K)*(b:M3 K)
        = (lam:K)•((g:M3 K)*((h:M3 K).map ⇑σ * (b:M3 K).map ⇑σ)):=by
            rw [hlam,smul_mul_assoc,ma,hbσ]
      _=(lam:K)•((g:M3 K)*((c:K)•((b:M3 K)*(h:M3 K))).map ⇑σ):=by
            rw [← L112,hbc]
      _ = σ (c:K)•((b:M3 K)*((lam:K)•((g:M3 K)*(h:M3 K).map ⇑σ))):=by
            rw [L101,L112,hbσ,Matrix.mul_smul,← ma,hgb,ma,
              Matrix.mul_smul,smul_smul,smul_smul,mul_comm (lam:K)]
      _ = σ (c:K)•((b:M3 K)*((h:M3 K)*(g:M3 K))):=by
            rw [← hlam]
  have heq:(c:K)•((b:M3 K)*((h:M3 K)*(g:M3 K))) =
      σ (c:K)•((b:M3 K)*((h:M3 K)*(g:M3 K))) :=
    hL.symm.trans hR
  have hne:(b:M3 K)*((h:M3 K)*(g:M3 K))≠0:=by
    intro h0;have hd:=congrArg Matrix.det h0;rw [det_mul,det_mul,Matrix.det_zero] at hd;have hbd:(b:M3 K).det≠0:=(isUnit_iff_isUnit_det _ |>.mp b.isUnit).ne_zero;have hhd:(h:M3 K).det≠0:=(isUnit_iff_isUnit_det _ |>.mp h.isUnit).ne_zero
    have hgd:(g:M3 K).det≠0:=(isUnit_iff_isUnit_det _ |>.mp g.isUnit).ne_zero;exact mul_ne_zero hbd (mul_ne_zero hhd hgd) hd
  have hfix : σ (c:K)=(c:K):=by
    have h0:(σ (c:K) - (c:K))•((b:M3 K)*((h:M3 K)*(g:M3 K)))=0:=by
      rw [sub_smul,heq,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hne)
  exact (L9 F (c:K)).mp hfix
set_option maxHeartbeats 800000 in
lemma L27 [Finite K] (F:Subfield K) {T:Shape K} (hT:T.Over F)
    (g:GL (Fin 3) K) (hg:(g:M3 K)∈T.ring ⊤)
    (h:GL (Fin 3) K)
    (hcomm:∀ b:GL (Fin 3) K,(b:M3 K)∈T.ring F →
      elt h 1*elt b 1=elt b 1*elt h 1)
    (hg_comm:elt h 1*elt g (L103 F)=elt g (L103 F)*elt h 1) :
    (h:M3 K)∈T.ring ⊤ := by
  classical
  let _:Fintype F:=Fintype.ofFinite F
  have hcomm_mat:∀ b:GL (Fin 3) K,(b:M3 K)∈T.ring F →
      ∃ c:Kˣ,(h:M3 K)*(b:M3 K) =
        (c:K)•((b:M3 K)*(h:M3 K)):=by
    intro b hb;obtain ⟨_,c,hc⟩:=(L100 h b 1 1).mp (hcomm b hb);simp only [L75] at hc;exact ⟨c,hc⟩
  have hunip2':∀ N:M3 K,N∈T.ring F → N ^ 2=0 →
      (h:M3 K)*N=N*(h:M3 K):=by
    intro N hNF hN2
    by_cases hN0:N=0
    · simp [hN0]
    let M:M3 K:=1+N
    have hMM:M*(1 - N)=1:=by
      dsimp [M];rw [add_mul,mul_sub,mul_sub,one_mul,mul_one,one_mul,← sq,hN2];abel
    have hMdet:M.det≠0:=by
      intro hd0;have:=congrArg Matrix.det hMM;rw [det_mul,hd0,zero_mul,det_one] at this;exact zero_ne_one this
    let bg:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero M hMdet;obtain ⟨c,hc⟩:=hcomm_mat bg (add_mem (one_mem _) hNF)
    have hsq0:((c:K)•M - 1) ^ 2=0:=by
      have h1:(h:M3 K)*N=((c:K)•M - 1)*(h:M3 K):=by
        have h':(h:M3 K)*(M - 1)=((c:K)•M - 1)*(h:M3 K):=by
          rw [mul_sub,sub_mul,mul_one,one_mul,smul_mul_assoc];exact congrArg (· - (h:M3 K)) hc
        simpa [M] using h'
      have h3:((c:K)•M - 1) ^ 2*(h:M3 K)=0:=by
        calc ((c:K)•M - 1) ^ 2*(h:M3 K)
            = ((c:K)•M - 1)*(((c:K)•M - 1)*(h:M3 K)):=by rw [sq,ma]
          _=((c:K)•M - 1)*((h:M3 K)*N):=by rw [← h1]
          _=(((c:K)•M - 1)*(h:M3 K))*N:=by rw [← ma]
          _=(h:M3 K)*N ^ 2:=by rw [← h1,ma,← sq]
          _=0:=by rw [hN2,mul_zero]
      have h4:=congrArg (· * ((h⁻¹ : GL (Fin 3) K):M3 K)) h3
      simpa [ma,← uvm] using h4
    have hc1:(c:K)=1:=by
      have hexp:((c:K)•M - 1) ^ 2=((c:K) - 1) ^ 2•1+(2*((c:K) - 1)*(c:K))•N:=by
        have hM':(c:K)•M - 1=((c:K) - 1)•1+(c:K)•N:=by dsimp [M];ext i j;simp;ring
        rw [hM',sq]
        simp only [add_mul,mul_add,smul_mul_assoc,Matrix.mul_smul,one_mul,mul_one,smul_smul,
          show N*N=N ^ 2 from (sq N).symm,hN2,smul_zero,add_zero]
        ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
      rw [hexp] at hsq0
      have h1:=congrArg (fun X => X*N) hsq0
      rw [add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,← sq,hN2,smul_zero,add_zero,zero_mul] at h1;exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h1).resolve_right hN0))
    change (h:M3 K)*(1+N)=(c:K)•((1+N)*(h:M3 K)) at hc;rw [hc1,one_smul,mul_add,add_mul,mul_one,one_mul] at hc;exact add_left_cancel hc
  rw [← L29 F hT]
  have hfrom_gens:(∀ G∈T.gens,(h:M3 K)*G=G*(h:M3 K)) →
      ∀ B∈T.ring F,(h:M3 K)*B=B*(h:M3 K):=by
    intro hG B hB
    let S:Subring (M3 K) :=
      { carrier := {X | (h:M3 K)*X=X*(h:M3 K)}
        one_mem':=by simp
        zero_mem':=by simp
        add_mem':=fun ha hb => by change _*(_+_)=_;rw [mul_add,add_mul,ha,hb]
        neg_mem':=fun ha => by change _*(-_)=_;rw [mul_neg,neg_mul,ha]
        mul_mem':=fun ha hb => by
          change (h:M3 K)*(_*_)=_
          rw [← ma,ha,ma,hb,← ma] }
    have hle:T.ring F ≤ S:=by
      rw [Shape.ring,Subring.closure_le];rintro A (⟨a,_,rfl⟩ | hA)
      · change (h:M3 K)*scalar (Fin 3) a=scalar (Fin 3) a*_
        rw [L40,L45]
      · exact hG A hA
    exact hle hB
  apply hfrom_gens
  cases T with
  | col =>
    rintro G (rfl | rfl)
    · exact hunip2' (E13 K) (srsc (Or.inr (Or.inl rfl)))
        (by rw [sq];ext i j;fin_cases i <;> fin_cases j <;> simp [E13,mul_apply,fs3])
    · exact hunip2' (E23 K) (srsc (Or.inr (Or.inr rfl)))
        (by rw [sq];ext i j;fin_cases i <;> fin_cases j <;> simp [E23,mul_apply,fs3])
  | row =>
    rintro G (rfl | rfl)
    · exact hunip2' (E12 K) (srsc (Or.inr (Or.inl rfl)))
        (by rw [sq];ext i j;fin_cases i <;> fin_cases j <;> simp [E12,mul_apply,fs3])
    · exact hunip2' (E13 K) (srsc (Or.inr (Or.inr rfl)))
        (by rw [sq];ext i j;fin_cases i <;> fin_cases j <;> simp [E13,mul_apply,fs3])
  | cyclic a b c =>
    rintro _ rfl
    rcases hT with ⟨ha,hb,hc,hnot2⟩
    set C:=comp a b c
    let fval:K → K:=fun t => t ^ 3 - c*t ^ 2 - b*t - a
    have hC_cube:C ^ 3=a•(1:M3 K)+b•C+c•C ^ 2:=L128 a b c
    have hC_indep:∀ x y z:K,
        x•(1:M3 K)+y•C+z•C ^ 2=0 → x=0∧y=0∧z=0:=by
      intro x y z h0;have hcol:=L57 a b c x y z
      refine ⟨?_,?_,?_⟩
      · have:=congrFun (congrFun h0 0) 0;rwa [hcol.1] at this
      · have:=congrFun (congrFun h0 1) 0;rwa [hcol.2.1] at this
      · have:=congrFun (congrFun h0 2) 0;rwa [hcol.2.2] at this
    have hC_det_shift:∀ s:K,(s•(1:M3 K)+C).det = -fval (-s):=by
      intro s;dsimp [C,fval];simp [S_mo_378037.comp,det_fin_three];ring
    have hstrict_card2:Nat.card F=2 → ∀ bg:GL (Fin 3) K,(bg:M3 K)∈(Shape.cyclic a b c).ring F →
        (h:M3 K)*(bg:M3 K) =
          (bg:M3 K)*(h:M3 K):=by
      intro h2 bg hbF;obtain ⟨c0,hc0⟩:=hcomm_mat bg hbF
      have hc0F:(c0:K)∈F :=
        L58 F (T:=Shape.cyclic a b c) ⟨ha,hb,hc,hnot2⟩ g hg h hg_comm bg hbF c0 hc0
      have h2':Fintype.card F=2:=by rwa [← Nat.card_eq_fintype_card]
      have hsub:(⟨(c0:K),hc0F⟩:F)∈({(0:F),(1:F)} : Finset F):=by
        have heq:({(0:F),(1:F)} : Finset F)=Finset.univ:=by
          apply Finset.eq_univ_of_card;rw [Finset.card_pair zero_ne_one,h2']
        rw [heq];exact Finset.mem_univ _
      simp only [Finset.mem_insert,Finset.mem_singleton] at hsub
      rcases hsub with h0 | h1
      · exact absurd (congrArg Subtype.val h0) c0.ne_zero
      · have hc01:(c0:K)=1:=congrArg Subtype.val h1
        rwa [hc01,one_smul] at hc0
    have hidemp_comm:(∃ s0∈F,s0≠0∧s0≠1) →
        ∀ (r1:K) (e1:M3 K),
          e1∈(Shape.cyclic a b c).ring F → e1*e1=e1 → e1≠0 → e1≠1 →
          e1*(C - r1•1)=0 →
          (h:M3 K)*e1=e1*(h:M3 K):=by
      rintro ⟨s0,hs0F,hs0_0,hs0_1⟩ r1 e1 he1F he1_id he1_ne0 he1_ne1 he1_kill
      have he1_indep:∀ x y:K,x•(1:M3 K)+y•e1=0 → x=0∧y=0:=by
        intro x y h0
        by_cases hy:y=0
        · rw [hy,zero_smul,add_zero] at h0;exact ⟨by simpa using congrFun (congrFun h0 0) 0,hy⟩
        · exfalso
          have h1:e1=(-x / y)•1:=by
            have h2:=congrArg (fun M => y⁻¹•M) h0
            rw [smul_add,smul_smul,smul_smul,inv_mul_cancel₀ hy,one_smul,smul_zero] at h2
            rw [eq_neg_of_add_eq_zero_right h2];ext i j;simp;ring
          have h2:=he1_id;rw [h1,smul_mul_assoc,Matrix.mul_smul,one_mul,smul_smul] at h2;have h3:=congrFun (congrFun h2 0) 0;simp at h3
          rcases mul_eq_zero.mp (show (-x / y)*(-x / y - 1)=0 by linear_combination h3) with hz | ho
          · exact he1_ne0 (by rw [h1,hz,zero_smul])
          · exact he1_ne1 (by rw [h1,sub_eq_zero.mp ho,one_smul])
      let M:M3 K:=s0•e1+(1 - e1);let Minv:M3 K:=s0⁻¹•e1+(1 - e1)
      have hMM:M*Minv=1:=by
        dsimp [M,Minv]
        have h1e:e1*(1 - e1)=0:=by rw [mul_sub,mul_one,he1_id,sub_self]
        have he1':(1 - e1)*e1=0:=by rw [sub_mul,one_mul,he1_id,sub_self]
        have h2e:(1 - e1)*(1 - e1)=1 - e1:=by rw [mul_sub,mul_one,sub_mul,one_mul,he1_id];abel
        rw [add_mul,mul_add,mul_add,smul_mul_assoc,Matrix.mul_smul,smul_smul,
          mul_inv_cancel₀ hs0_0,one_smul,he1_id,smul_mul_assoc,h1e,smul_zero,
          Matrix.mul_smul,he1',smul_zero,h2e,add_zero,zero_add];abel
      have hMdet:M.det≠0:=by
        intro hd0;have:=congrArg Matrix.det hMM;rw [det_mul,hd0,zero_mul,det_one] at this;exact zero_ne_one this
      let b0:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero M hMdet
      have hb0F:(b0:M3 K)∈(Shape.cyclic a b c).ring F:=by
        change s0•e1+(1 - e1)∈(Shape.cyclic a b c).ring F;rw [← L40];exact add_mem (mul_mem (srsc (Or.inl ⟨s0,hs0F,rfl⟩)) he1F) (sub_mem (one_mem _) he1F)
      obtain ⟨c0,hc0⟩:=hcomm_mat b0 hb0F;have hs0m1:s0 - 1≠0:=sub_ne_zero.mpr hs0_1;let lam:K:=(c0:K);let mu:K:=((c0:K) - 1) / (s0 - 1)
      have hhe1:(h:M3 K)*e1=(lam•e1+mu•1)*(h:M3 K):=by
        have h1:(s0 - 1)•((h:M3 K)*e1) =
            (((c0:K)*(s0 - 1))•e1+((c0:K) - 1)•1)*(h:M3 K):=by
          have hL:(h:M3 K)*M =
              (s0 - 1)•((h:M3 K)*e1)+(h:M3 K):=by
            dsimp [M];rw [mul_add,mul_sub,mul_one,Matrix.mul_smul,sub_smul,one_smul];abel
          have hR:(c0:K)•(M*(h:M3 K)) =
              (((c0:K)*(s0 - 1))•e1+((c0:K) - 1)•1)*(h:M3 K)+(h:M3 K):=by
            dsimp [M];simp only [add_mul,sub_mul,smul_mul_assoc,one_mul]
            ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul];ring
          change (h:M3 K)*M=(c0:K)•(M*(h:M3 K)) at hc0;rw [hL,hR] at hc0;exact add_right_cancel hc0
        have h2:=congrArg (fun X => (s0 - 1)⁻¹•X) h1
        rw [smul_smul,inv_mul_cancel₀ hs0m1,one_smul,← smul_mul_assoc,smul_add,smul_smul,smul_smul] at h2
        simpa [lam,mu,div_eq_inv_mul,mul_comm (s0 - 1)⁻¹,mul_assoc,mul_inv_cancel₀ hs0m1] using h2
      have hid:(lam•e1+mu•(1:M3 K))*(lam•e1+mu•1)=lam•e1+mu•1:=by
        have h1:(h:M3 K)*(e1*e1)=(h:M3 K)*e1:=by rw [he1_id]
        rw [← ma,hhe1,ma,hhe1,← ma] at h1;have h2:=congrArg (· * ((h⁻¹ : GL (Fin 3) K):M3 K)) h1
        simpa [ma,← uvm] using h2
      have hcoef:(mu ^ 2 - mu)•(1:M3 K)+(lam ^ 2+2 * lam*mu - lam)•e1=0:=by
        have h1:(lam•e1+mu•(1:M3 K))*(lam•e1+mu•1) - (lam•e1+mu•1)=0 :=
          sub_eq_zero.mpr hid
        rw [← h1];simp only [add_mul,mul_add,smul_mul_assoc,Matrix.mul_smul,he1_id,mul_one,one_mul,smul_smul]
        ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul];ring
      obtain ⟨hmu,hlam⟩:=he1_indep _ _ hcoef
      have hmu01:mu=0∨mu=1:=by
        rcases mul_eq_zero.mp (show mu*(mu - 1)=0 by linear_combination hmu) with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      rcases hmu01 with hmu0 | hmu1
      · have hc01:(c0:K)=1:=by
          dsimp [mu] at hmu0;exact sub_eq_zero.mp ((div_eq_zero_iff.mp hmu0).resolve_right hs0m1)
        have hlam1:lam=1:=hc01
        simpa [hlam1,hmu0] using hhe1
      · have hlam0m1:lam=0∨lam = -1:=by
          rw [hmu1] at hlam
          rcases mul_eq_zero.mp (show lam*(lam+1)=0 by linear_combination hlam) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
        rcases hlam0m1 with hlam0 | hlam_m1
        · exact absurd hlam0 c0.ne_zero
        · exfalso
          have hconj:(h:M3 K)*e1.map ⇑(1:RingAut K)=(1 - e1)*(h:M3 K):=by
            simp only [L75];rw [hhe1,hlam_m1,hmu1];congr 1;simp [sub_eq_add_neg,add_comm]
          exact L11 he1_kill he1_id h 1 hconj
    by_cases hroot:∃ r0∈F,fval r0=0
    · rcases hroot with ⟨r0,hr0F,hr0⟩
      let p:K:=r0 - c;let q:K:=r0 ^ 2 - c*r0 - b;have hpF:p∈F:=F.sub_mem hr0F hc;have hqF:q∈F:=F.sub_mem (F.sub_mem (F.pow_mem hr0F 2) (F.mul_mem hc hr0F)) hb
      let gval:K → K:=fun t => t ^ 2+p * t+q
      let G:M3 K:=C ^ 2+p•C+q•1
      have hGF:G∈(Shape.cyclic a b c).ring F :=
        (L37 F ha hb hc G).mpr ⟨q,p,1,hqF,hpF,F.one_mem,by dsimp [G];simp only [one_smul];abel⟩
      have hCG:(C - r0•(1:M3 K))*G=0:=by
        have hC12:C*C ^ 2=C ^ 3:=(pow_succ' C 2).symm;dsimp [G,p,q];simp only [sub_mul,mul_add,Matrix.mul_smul,smul_mul_assoc,one_mul,mul_one,← sq,hC12,hC_cube]
        ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply]
        dsimp [fval] at hr0;linear_combination -(1:M3 K) i j*hr0
      have hno_two_roots_if_card2:∀ r1 s1:K,r1∈F → s1∈F → r1≠s1 → fval r1=0 → fval s1=0 →
          ∃ s0∈F,s0≠0∧s0≠1:=by
        intro r1 s1 hr1F hs1F hne hfr1 hfs1
        by_contra hno
        have hF2:Nat.card F=2:=by
          have h1:1 < Fintype.card F:=Fintype.one_lt_card;rw [Nat.card_eq_fintype_card]
          by_contra hne2
          have hlt:2 < Fintype.card F:=by omega
          have hne':(Finset.univ \ {(0:F),(1:F)}).Nonempty:=by
            rw [Finset.nonempty_iff_ne_empty];intro hemp
            have:=Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
            rw [Finset.card_univ,Finset.card_pair zero_ne_one] at this;omega
          rcases hne' with ⟨s0,hs0⟩
          simp only [Finset.mem_sdiff,Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_and,not_or] at hs0
          exact hno ⟨s0.1,s0.2,fun h0 => hs0.1 (Subtype.ext h0),fun h1 => hs0.2 (Subtype.ext h1)⟩
        have h2':Fintype.card F=2:=by rwa [← Nat.card_eq_fintype_card]
        have h01:∀ x∈F,x=0∨x=1:=by
          intro x hx
          have heq:({(0:F),(1:F)} : Finset F)=Finset.univ:=by
            apply Finset.eq_univ_of_card;rw [Finset.card_pair zero_ne_one,h2']
          have hmem:(⟨x,hx⟩:F)∈({(0:F),(1:F)} : Finset F):=by rw [heq];exact Finset.mem_univ _
          simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
          rcases hmem with h0 | h1
          · exact Or.inl (congrArg Subtype.val h0)
          · exact Or.inr (congrArg Subtype.val h1)
        have hf0:fval 0=0:=by
          rcases h01 r1 hr1F with rfl | rfl
          · exact hfr1
          · rcases h01 s1 hs1F with rfl | rfl
            · exact hfs1
            · exact absurd rfl hne
        have hf1:fval 1=0:=by
          rcases h01 r1 hr1F with rfl | rfl
          · rcases h01 s1 hs1F with rfl | rfl
            · exact absurd rfl hne
            · exact hfs1
          · exact hfr1
        apply hnot2 hF2;dsimp [fval] at hf0 hf1
        exact ⟨by linear_combination -hf0,by linear_combination -hf1⟩
      have hdouble:∀ r1 s1:K,r1∈F → s1∈F → r1≠s1 → fval r1=0 → fval s1=0 →
          (C - r1•(1:M3 K))*(C - s1•1) ^ 2=0 →
          (h:M3 K)*C=C*(h:M3 K):=by
        intro r1 s1 hr1F hs1F hne hfr1 hfs1 hfac;have hF3:=hno_two_roots_if_card2 r1 s1 hr1F hs1F hne hfr1 hfs1;let d0:=r1 - s1;have hd0:d0≠0:=sub_ne_zero.mpr hne;have hd0F:d0∈F:=F.sub_mem hr1F hs1F
        let e1:M3 K:=(d0 ^ 2)⁻¹•(C - s1•1) ^ 2;let e2:M3 K:=1 - e1;let N:M3 K:=e2*(C - s1•1)
        have h2F:(2:K)∈F:=by rw [← one_add_one_eq_two];exact F.add_mem F.one_mem F.one_mem
        have he1F:e1∈(Shape.cyclic a b c).ring F:=by
          have h1:(C - s1•(1:M3 K)) ^ 2=s1 ^ 2•1+(-2*s1)•C+(1:K)•C ^ 2:=by
            rw [sq,L76];ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
          rw [L37 F ha hb hc]
          refine ⟨(d0 ^ 2)⁻¹*s1 ^ 2,(d0 ^ 2)⁻¹*(-2*s1),(d0 ^ 2)⁻¹,
            F.mul_mem (F.inv_mem (F.pow_mem hd0F 2)) (F.pow_mem hs1F 2),
            F.mul_mem (F.inv_mem (F.pow_mem hd0F 2)) (F.mul_mem (F.neg_mem h2F) hs1F),
            F.inv_mem (F.pow_mem hd0F 2),?_⟩
          dsimp [e1];rw [h1,smul_add,smul_add,smul_smul,smul_smul,smul_smul,mul_one]
        have he2F:e2∈(Shape.cyclic a b c).ring F:=sub_mem (one_mem _) he1F
        have hCs1F:C - s1•(1:M3 K)∈(Shape.cyclic a b c).ring F :=
          sub_mem (srsc (Or.inr rfl))
            (by rw [← L40];exact mul_mem (srsc (Or.inl ⟨s1,hs1F,rfl⟩)) (one_mem _))
        have hNF:N∈(Shape.cyclic a b c).ring F:=mul_mem he2F hCs1F
        have he1_kill:e1*(C - r1•1)=0:=by
          dsimp [e1];rw [smul_mul_assoc]
          have hcomm':(C - s1•(1:M3 K)) ^ 2*(C - r1•1) =
              (C - r1•1)*(C - s1•1) ^ 2 :=
            L125 _ _ _ (L122 _ le_top (pow_mem hCs1F 2))
              (L122 _ le_top (sub_mem (srsc (Or.inr rfl))
                (by rw [← L40];exact mul_mem (srsc (Or.inl ⟨r1,hr1F,rfl⟩)) (one_mem _))))
          rw [hcomm',hfac,smul_zero]
        have he1_C:e1*C=r1•e1:=by rw [mul_sub,Matrix.mul_smul,mul_one,sub_eq_zero] at he1_kill;exact he1_kill
        have he1_id:e1*e1=e1:=by
          have h1:e1*(C - s1•1)=d0•e1:=by rw [mul_sub,he1_C,Matrix.mul_smul,mul_one,← sub_smul]
          have h2:e1*(C - s1•1) ^ 2=d0 ^ 2•e1:=by rw [sq,← ma,h1,smul_mul_assoc,h1,smul_smul,sq]
          dsimp only [e1];rw [Matrix.mul_smul,h2,smul_smul,inv_mul_cancel₀ (pow_ne_zero 2 hd0),one_smul]
        have he1_ne0:e1≠0:=by
          intro h0
          have h2:(C - s1•(1:M3 K)) ^ 2=0:=by
            have:=congrArg (fun M => d0 ^ 2•M) h0
            dsimp [e1] at this;rwa [smul_smul,mul_inv_cancel₀ (pow_ne_zero 2 hd0),one_smul,smul_zero] at this
          have h3:s1 ^ 2•(1:M3 K)+(-2*s1)•C+(1:K)•C ^ 2=(C - s1•1) ^ 2:=by
            conv_rhs => rw [sq,L76]
            ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
          rw [h2] at h3;exact one_ne_zero (hC_indep _ _ _ h3).2.2
        have he1_ne1:e1≠1:=by
          intro h1
          have h2:C - r1•(1:M3 K)=0:=by
            calc C - r1•(1:M3 K)=1*(C - r1•1):=(one_mul _).symm
              _=e1*(C - r1•1):=by rw [h1]
              _=0:=he1_kill
          have h3:(-r1)•(1:M3 K)+(1:K)•C+(0:K)•C ^ 2=0:=by
            rw [← h2];ext i j;simp;ring
          exact one_ne_zero (hC_indep _ _ _ h3).2.1
        have hhe1:(h:M3 K)*e1=e1*(h:M3 K) :=
          hidemp_comm hF3 r1 e1 he1F he1_id he1_ne0 he1_ne1 he1_kill
        have hN2:N ^ 2=0:=by
          rw [sq];dsimp [N]
          have hc':(C - s1•1)*e2=e2*(C - s1•1) :=
            L125 _ _ _ (L122 _ le_top hCs1F) (L122 _ le_top he2F)
          have he2_id:e2*e2=e2:=by dsimp [e2];rw [mul_sub,mul_one,sub_mul,one_mul,he1_id];abel
          have he2e1:e2*e1=0:=by dsimp [e2];rw [sub_mul,one_mul,he1_id,sub_self]
          calc e2*(C - s1•1)*(e2*(C - s1•1))
              = (e2*e2)*((C - s1•1)*(C - s1•1)):=by
                  rw [ma,← ma (C - s1•1),hc',ma,← ma e2]
            _=e2*(d0 ^ 2•e1):=by
                  rw [he2_id,← sq];congr 1;dsimp [e1];rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero 2 hd0),one_smul]
            _=0:=by rw [Matrix.mul_smul,he2e1,smul_zero]
        have hhN:(h:M3 K)*N=N*(h:M3 K):=hunip2' N hNF hN2
        have hCeq:C=(r1 - s1)•e1+s1•1+N:=by
          dsimp [N,e2];rw [sub_mul,one_mul,mul_sub,he1_C,Matrix.mul_smul,mul_one,← sub_smul]
          ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul];ring
        rw [hCeq,mul_add,mul_add,add_mul,add_mul];simp only [Matrix.mul_smul,smul_mul_assoc,mul_one,one_mul,hhe1,hhN]
      by_cases hgr0:gval r0=0
      · let s0:K := -(p+r0)
        have hs0F:s0∈F:=F.neg_mem (F.add_mem hpF hr0F)
        have hGfac:G=(C - r0•1)*(C - s0•1):=by
          have hqeq:q=r0*s0:=by dsimp [s0];linear_combination hgr0
          dsimp [G];rw [L76]
          ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,hqeq,s0];ring
        by_cases hsr:s0=r0
        ·
          let N:=C - r0•(1:M3 K)
          have hN3:N ^ 3=0:=by
            rw [pow_succ',sq]
            calc N*((C - r0•1)*(C - r0•1))=(C - r0•1)*((C - r0•1)*(C - s0•1)):=by rw [hsr]
              _=(C - r0•1)*G:=by rw [← hGfac]
              _=0:=hCG
          have hN_indep:∀ u v w:K,u•(1:M3 K)+v•N+w•N ^ 2=0 → u=0:=by
            intro u v w h0
            have h1:=congrArg (fun M => N ^ 2*M) h0
            rw [mul_zero,mul_add,mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,mul_one,
              show N ^ 2*N=N ^ 3 from (pow_succ N 2).symm,
              show N ^ 2*N ^ 2=N*N ^ 3 by rw [← pow_add,← pow_succ'],
              hN3,smul_zero,mul_zero,smul_zero,add_zero,add_zero] at h1
            have hN2ne:N ^ 2≠0:=by
              intro h2
              have h3:r0 ^ 2•(1:M3 K)+(-2*r0)•C+(1:K)•C ^ 2=N ^ 2:=by
                conv_rhs => rw [sq];dsimp [N];rw [L76]
                ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
              rw [h2] at h3;exact one_ne_zero (hC_indep _ _ _ h3).2.2
            exact (smul_eq_zero.mp h1).resolve_right hN2ne
          let M:=(1:M3 K)+N;let Minv:=(1:M3 K) - N+N ^ 2
          have hMM:M*Minv=1:=by
            dsimp [M,Minv]
            simp only [add_mul,mul_add,mul_sub,sub_mul,one_mul,mul_one,
              ← sq,show N*N ^ 2=N ^ 3 from (pow_succ' N 2).symm,hN3]
            abel
          have hMdet:M.det≠0:=by
            intro hd0;have:=congrArg Matrix.det hMM;rw [det_mul,hd0,zero_mul,det_one] at this;exact zero_ne_one this
          let bN:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero M hMdet
          have hbNF:(bN:M3 K)∈(Shape.cyclic a b c).ring F :=
            add_mem (one_mem _) (sub_mem (srsc (Or.inr rfl))
              (by rw [← L40];exact mul_mem (srsc (Or.inl ⟨r0,hr0F,rfl⟩)) (one_mem _)))
          obtain ⟨cN,hcN⟩:=hcomm_mat bN hbNF
          have hcb3:((cN:K)•M - 1) ^ 3=0:=by
            have h1:(h:M3 K)*N=((cN:K)•M - 1)*(h:M3 K):=by
              have h':(h:M3 K)*(M - 1)=((cN:K)•M - 1)*(h:M3 K):=by
                rw [mul_sub,sub_mul,mul_one,one_mul,smul_mul_assoc];exact congrArg (· - (h:M3 K)) hcN
              simpa [M] using h'
            have hstep:∀ k:ℕ,((cN:K)•M - 1) ^ k*(h:M3 K) =
                (h:M3 K)*N ^ k:=by
              intro k;induction k with
              | zero => simp
              | succ k ih => rw [pow_succ,pow_succ,ma,← h1,← ma,ih,ma]
            have h3:((cN:K)•M - 1) ^ 3*(h:M3 K)=0:=by rw [hstep 3,hN3,mul_zero]
            have h4:=congrArg (· * ((h⁻¹ : GL (Fin 3) K):M3 K)) h3
            simpa [ma,← uvm] using h4
          have hcN1:(cN:K)=1:=by
            have hexp:((cN:K)•M - 1) ^ 3 =
                ((cN:K) - 1) ^ 3•1+(3*((cN:K) - 1) ^ 2*(cN:K))•N +
                (3*((cN:K) - 1)*(cN:K) ^ 2)•N ^ 2:=by
              have hM':(cN:K)•M - 1=((cN:K) - 1)•1+(cN:K)•N:=by dsimp [M];ext i j;simp;ring
              rw [hM',show ∀ X:M3 K,X ^ 3=X*(X*X) by intro X;rw [pow_succ',sq]]
              simp only [add_mul,mul_add,smul_mul_assoc,Matrix.mul_smul,one_mul,mul_one,
                smul_smul,show N*N=N ^ 2 from (sq N).symm,
                show N*N ^ 2=N ^ 3 from (pow_succ' N 2).symm,
                show N ^ 2*N=N ^ 3 from (pow_succ N 2).symm,hN3,smul_zero,add_zero]
              ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
            rw [hexp] at hcb3;exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (hN_indep _ _ _ hcb3))
          change (h:M3 K)*(1+N)=(cN:K)•((1+N)*(h:M3 K)) at hcN;rw [hcN1,one_smul,mul_add,add_mul,mul_one,one_mul] at hcN;have hhN:(h:M3 K)*N=N*(h:M3 K):=add_left_cancel hcN
          have hCeq:C=r0•1+N:=by dsimp [N];abel
          rw [hCeq,mul_add,add_mul,Matrix.mul_smul,smul_mul_assoc,mul_one,one_mul,hhN]
        ·
          have hfs0:fval s0=0:=by
            dsimp [fval,s0,p,q] at hr0 hgr0 ⊢;linear_combination hr0+(s0 - r0)*hgr0
          have hC_in_F:C∈(Shape.cyclic a b c).ring F:=srsc (Or.inr rfl)
          have hfac:(C - s0•(1:M3 K))*(C - r0•1) ^ 2=0:=by
            have hc1:(C - s0•1)*(C - r0•1)=(C - r0•1)*(C - s0•1) :=
              L125 _ _ _ (L122 _ le_top (sub_mem hC_in_F
                  (by rw [← L40];exact mul_mem (srsc (Or.inl ⟨s0,hs0F,rfl⟩)) (one_mem _))))
                (L122 _ le_top (sub_mem hC_in_F
                  (by rw [← L40];exact mul_mem (srsc (Or.inl ⟨r0,hr0F,rfl⟩)) (one_mem _))))
            rw [sq,← ma,hc1,ma,hc1,← hGfac,hCG]
          exact hdouble s0 r0 hs0F hr0F hsr hfs0 hr0 hfac
      ·
        let e1:M3 K:=(gval r0)⁻¹•G;let e2:M3 K:=1 - e1;have hgr0F:gval r0∈F:=F.add_mem (F.add_mem (F.pow_mem hr0F 2) (F.mul_mem hpF hr0F)) hqF
        have he1F:e1∈(Shape.cyclic a b c).ring F:=by
          dsimp [e1];rw [← L40];exact mul_mem (srsc (Or.inl ⟨(gval r0)⁻¹,F.inv_mem hgr0F,rfl⟩)) hGF
        have he2F:e2∈(Shape.cyclic a b c).ring F:=sub_mem (one_mem _) he1F
        have he1_kill:e1*(C - r0•1)=0:=by
          dsimp [e1];rw [smul_mul_assoc]
          have hc':G*(C - r0•1)=(C - r0•1)*G :=
            L125 _ _ _ (L122 _ le_top hGF)
              (L122 _ le_top (sub_mem (srsc (Or.inr rfl))
                (by rw [← L40];exact mul_mem (srsc (Or.inl ⟨r0,hr0F,rfl⟩)) (one_mem _))))
          rw [hc',hCG,smul_zero]
        have he1_C:e1*C=r0•e1:=by rw [mul_sub,Matrix.mul_smul,mul_one,sub_eq_zero] at he1_kill;exact he1_kill
        have he1_id:e1*e1=e1:=by
          have he1_C2:e1*C ^ 2=r0 ^ 2•e1:=by rw [sq,← ma,he1_C,smul_mul_assoc,he1_C,smul_smul,sq]
          have h1:e1*G=gval r0•e1:=by
            dsimp [G,gval];rw [mul_add,mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_one,he1_C2,he1_C];simp only [smul_smul,← add_smul]
          dsimp only [e1];rw [Matrix.mul_smul,h1,smul_smul,inv_mul_cancel₀ hgr0,one_smul]
        have he1_ne0:e1≠0:=by
          intro h0
          have hG0:G=0:=by
            have:=congrArg (fun M => gval r0•M) h0
            dsimp [e1] at this;rwa [smul_smul,mul_inv_cancel₀ hgr0,one_smul,smul_zero] at this
          have h1:q•(1:M3 K)+p•C+(1:K)•C ^ 2=0:=by
            rw [← hG0];dsimp [G];simp only [one_smul];abel
          exact one_ne_zero (hC_indep _ _ _ h1).2.2
        have he1_ne1:e1≠1:=by
          intro h1
          have h2:C - r0•(1:M3 K)=0:=by
            calc C - r0•(1:M3 K)=1*(C - r0•1):=(one_mul _).symm
              _=e1*(C - r0•1):=by rw [h1]
              _=0:=he1_kill
          have h3:(-r0)•(1:M3 K)+(1:K)•C+(0:K)•C ^ 2=0:=by
            rw [← h2];ext i j;simp;ring
          exact one_ne_zero (hC_indep _ _ _ h3).2.1
        have he1e2:e1*e2=0:=by dsimp [e2];rw [mul_sub,mul_one,he1_id,sub_self]
        have he2e1:e2*e1=0:=by dsimp [e2];rw [sub_mul,one_mul,he1_id,sub_self]
        have he2_id:e2*e2=e2:=by dsimp [e2];rw [mul_sub,mul_one,sub_mul,one_mul,he1_id];abel
        have he2_G:e2*G=0:=by
          have h1:G=gval r0•e1:=by dsimp [e1];rw [smul_smul,mul_inv_cancel₀ hgr0,one_smul]
          rw [h1,Matrix.mul_smul,he2e1,smul_zero]
        by_cases hgroot:∃ s1∈F,gval s1=0
        · rcases hgroot with ⟨s1,hs1F,hs1⟩
          let t1:K := -(p+s1);have ht1F:t1∈F:=F.neg_mem (F.add_mem hpF hs1F)
          have hGfac:G=(C - s1•1)*(C - t1•1):=by
            have hqeq:q=s1*t1:=by dsimp [t1];linear_combination hs1
            dsimp [G];rw [L76]
            ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,hqeq,t1];ring
          have hr0s1:r0≠s1:=fun heq => hgr0 (heq ▸ hs1)
          have hfs1:fval s1=0:=by
            dsimp [fval,p,q] at hr0 hs1 ⊢;linear_combination hr0+(s1 - r0)*hs1
          by_cases hst:s1=t1
          ·
            have hfac:(C - r0•1)*(C - s1•1) ^ 2=0:=by
              rw [sq,show (C - s1•1)*(C - s1•1)=G by rw [hGfac,hst]];exact hCG
            exact hdouble r0 s1 hr0F hs1F hr0s1 hr0 hfs1 hfac
          ·
            have hF3:=hno_two_roots_if_card2 r0 s1 hr0F hs1F hr0s1 hr0 hfs1;let e21:M3 K:=(s1 - t1)⁻¹•(e2*(C - t1•1));let e22:M3 K:=(t1 - s1)⁻¹•(e2*(C - s1•1))
            have hCs1F:C - s1•(1:M3 K)∈(Shape.cyclic a b c).ring F :=
              sub_mem (srsc (Or.inr rfl))
                (by rw [← L40];exact mul_mem (srsc (Or.inl ⟨s1,hs1F,rfl⟩)) (one_mem _))
            have hCt1F:C - t1•(1:M3 K)∈(Shape.cyclic a b c).ring F :=
              sub_mem (srsc (Or.inr rfl))
                (by rw [← L40];exact mul_mem (srsc (Or.inl ⟨t1,ht1F,rfl⟩)) (one_mem _))
            have he21F:e21∈(Shape.cyclic a b c).ring F:=by
              dsimp [e21];rw [← L40];exact mul_mem (srsc (Or.inl ⟨(s1 - t1)⁻¹,F.inv_mem (F.sub_mem hs1F ht1F),rfl⟩)) (mul_mem he2F hCt1F)
            have he22F:e22∈(Shape.cyclic a b c).ring F:=by
              dsimp [e22];rw [← L40];exact mul_mem (srsc (Or.inl ⟨(t1 - s1)⁻¹,F.inv_mem (F.sub_mem ht1F hs1F),rfl⟩)) (mul_mem he2F hCs1F)
            have hsum2:e21+e22=e2:=by
              have hne:s1 - t1≠0:=sub_ne_zero.mpr hst
              have hneg:(t1 - s1)⁻¹ = -(s1 - t1)⁻¹ := by rw [show t1 - s1 = -(s1 - t1) by ring,inv_neg]
              dsimp [e21,e22];rw [hneg,mul_sub,mul_sub,Matrix.mul_smul,Matrix.mul_smul,mul_one]
              ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
              field_simp [hne];ring
            have he21_kill:e21*(C - s1•1)=0:=by
              dsimp [e21];rw [smul_mul_assoc,ma]
              have hc':(C - t1•1)*(C - s1•1)=G:=by
                rw [hGfac];exact L125 _ _ _ (L122 _ le_top hCt1F) (L122 _ le_top hCs1F)
              rw [hc',he2_G,smul_zero]
            have he22_kill:e22*(C - t1•1)=0:=by
              dsimp [e22];rw [smul_mul_assoc,ma,← hGfac,he2_G,smul_zero]
            have he21_C:e21*C=s1•e21:=by rw [mul_sub,Matrix.mul_smul,mul_one,sub_eq_zero] at he21_kill;exact he21_kill
            have he22_C:e22*C=t1•e22:=by rw [mul_sub,Matrix.mul_smul,mul_one,sub_eq_zero] at he22_kill;exact he22_kill
            have he21e22:e21*e22=0:=by
              dsimp only [e22];rw [Matrix.mul_smul];have hc':e2*(C - s1•1)=(C - s1•1)*e2:=L125 _ _ _ (L122 _ le_top he2F) (L122 _ le_top hCs1F);rw [hc',← ma,he21_kill,zero_mul,smul_zero]
            have he21_id:e21*e21=e21:=by
              have h1:e21*(e21+e22)=e21:=by
                rw [hsum2];dsimp [e21];rw [smul_mul_assoc];have hc':(C - t1•1)*e2=e2*(C - t1•1):=L125 _ _ _ (L122 _ le_top hCt1F) (L122 _ le_top he2F);rw [ma,hc',← ma,he2_id]
              rw [mul_add,he21e22,add_zero] at h1;exact h1
            have he22_id:e22*e22=e22:=by
              have he22e21:e22*e21=0:=by
                rw [L125 _ e22 e21 (L122 _ le_top he22F) (L122 _ le_top he21F),he21e22]
              have h1:e22*(e21+e22)=e22:=by
                rw [hsum2];dsimp [e22];rw [smul_mul_assoc];have hc':(C - s1•1)*e2=e2*(C - s1•1):=L125 _ _ _ (L122 _ le_top hCs1F) (L122 _ le_top he2F);rw [ma,hc',← ma,he2_id]
              rw [mul_add,he22e21,zero_add] at h1;exact h1
            have he21_ne0:e21≠0:=by
              intro h0;have h1:e2=e22:=by rw [← hsum2,h0,zero_add]
              have hC_in_F:C∈(Shape.cyclic a b c).ring F:=srsc (Or.inr rfl)
              have h2:(C - r0•1)*(C - t1•1)=0:=by
                have hsp:(1:M3 K)=e1+e22:=by rw [← h1];dsimp [e2];abel
                have hc':(C - r0•1)*(C - t1•1)=(C - t1•1)*(C - r0•1) :=
                  L125 _ _ _ (L122 _ le_top (sub_mem hC_in_F
                    (by rw [← L40];exact mul_mem (srsc (Or.inl ⟨r0,hr0F,rfl⟩)) (one_mem _))))
                    (L122 _ le_top hCt1F)
                calc (C - r0•1)*(C - t1•1)=(e1+e22)*((C - r0•1)*(C - t1•1)):=by rw [← hsp,one_mul]
                  _=e1*(C - r0•1)*(C - t1•1)+e22*(C - t1•1)*(C - r0•1):=by
                      rw [add_mul,← ma,hc',← ma]
                  _=0:=by rw [he1_kill,he22_kill,zero_mul,zero_mul,add_zero]
              rw [L76] at h2;exact one_ne_zero (hC_indep _ _ _ h2).2.2
            have he21_ne1:e21≠1:=by
              intro h1
              have h2:C - s1•(1:M3 K)=0:=by
                calc C - s1•(1:M3 K)=1*(C - s1•1):=(one_mul _).symm
                  _=e21*(C - s1•1):=by rw [h1]
                  _=0:=he21_kill
              have h3:(-s1)•(1:M3 K)+(1:K)•C+(0:K)•C ^ 2=0:=by rw [← h2];ext i j;simp;ring
              exact one_ne_zero (hC_indep _ _ _ h3).2.1
            have hhe1:=hidemp_comm hF3 r0 e1 he1F he1_id he1_ne0 he1_ne1 he1_kill;have hhe21:=hidemp_comm hF3 s1 e21 he21F he21_id he21_ne0 he21_ne1 he21_kill
            have hhe22:(h:M3 K)*e22=e22*(h:M3 K):=by
              have hEq:e22=1 - e1 - e21:=by
                have hsp:e1+e21+e22=(1:M3 K):=by rw [add_assoc,hsum2];dsimp [e2];abel
                rw [← hsp];abel
              rw [hEq,mul_sub,mul_sub,sub_mul,sub_mul,mul_one,one_mul,hhe1,hhe21]
            have hCeq:C=r0•e1+s1•e21+t1•e22:=by
              have hsp:(1:M3 K)=e1+e21+e22:=by rw [add_assoc,hsum2];dsimp [e2];abel
              calc C=(e1+e21+e22)*C:=by rw [← hsp,one_mul]
                _=e1*C + e21*C + e22*C:=by rw [add_mul,add_mul]
                _=r0•e1+s1•e21+t1•e22:=by rw [he1_C,he21_C,he22_C]
            rw [hCeq,mul_add,mul_add,add_mul,add_mul];simp only [Matrix.mul_smul,smul_mul_assoc,hhe1,hhe21,hhe22]
        ·
          push Not at hgroot
          have hq0:q≠0:=by simpa [gval] using hgroot 0 F.zero_mem
          let B:M3 K:=e1+e2*C;let Binv:M3 K:=e1+(-q⁻¹)•(e2*(C+p•1));have hC_in_top:C∈(Shape.cyclic a b c).ring ⊤ := srsc (Or.inr rfl)
          have hBB:B*Binv=1:=by
            dsimp [B,Binv];have hCe2:C*e2=e2*C:=L125 _ _ _ hC_in_top (L122 _ le_top he2F)
            have hCe1:C*e1=r0•e1:=by
              rw [L125 _ _ _ hC_in_top (L122 _ le_top he1F),he1_C]
            have h12:e1*(e2*(C+p•1))=0:=by rw [← ma,he1e2,zero_mul]
            have h21:(e2*C)*e1=0:=by rw [ma,hCe1,Matrix.mul_smul,he2e1,smul_zero]
            have h22:(e2*C)*(e2*(C+p•1))=(-q)•e2:=by
              have h1:(e2*C)*(e2*(C+p•1))=e2*(C ^ 2+p•C):=by
                calc (e2*C)*(e2*(C+p•1))
                    = (e2*e2)*(C*(C+p•1)):=by rw [ma,← ma C,hCe2,ma,← ma e2]
                  _=e2*(C ^ 2+p•C):=by rw [he2_id,mul_add,← sq,Matrix.mul_smul,mul_one]
              rw [h1]
              have hG':e2*(C ^ 2+p•C)+q•e2=0:=by
                have:=he2_G;dsimp [G] at this;rwa [mul_add,Matrix.mul_smul,mul_one] at this
              exact eq_neg_of_add_eq_zero_left hG' |> fun h0 => by simpa [neg_smul] using h0
            rw [add_mul,mul_add e1,mul_add (e2*C),he1_id,Matrix.mul_smul,h12,smul_zero,add_zero,h21,zero_add,
              Matrix.mul_smul,h22,smul_smul,neg_mul,mul_neg,neg_neg,inv_mul_cancel₀ hq0,one_smul]
            dsimp [e2];abel
          have hBdet:B.det≠0:=by
            intro hd0;have:=congrArg Matrix.det hBB;rw [det_mul,hd0,zero_mul,det_one] at this;exact zero_ne_one this
          let bB:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero B hBdet
          have hbBF:(bB:M3 K)∈(Shape.cyclic a b c).ring F :=
            add_mem he1F (mul_mem he2F (srsc (Or.inr rfl)))
          by_cases hF2:Nat.card F=2
          ·
            have hhB:(h:M3 K)*B=B*(h:M3 K) :=
              hstrict_card2 hF2 bB hbBF
            have h2':Fintype.card F=2:=by rwa [← Nat.card_eq_fintype_card]
            have h01:∀ x∈F,x=0∨x=1:=by
              intro x hx
              have heq:({(0:F),(1:F)} : Finset F)=Finset.univ:=by
                apply Finset.eq_univ_of_card;rw [Finset.card_pair zero_ne_one,h2']
              have hmem:(⟨x,hx⟩:F)∈({(0:F),(1:F)} : Finset F):=by rw [heq];exact Finset.mem_univ _
              simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
              rcases hmem with h0 | h1
              · exact Or.inl (congrArg Subtype.val h0)
              · exact Or.inr (congrArg Subtype.val h1)
            have hchar2:(1:K)+1=0:=by
              rcases h01 (1+1) (F.add_mem F.one_mem F.one_mem) with h0 | h1
              · exact h0
              · exfalso;exact one_ne_zero (add_left_cancel (show (1:K)+1=1+0 by rw [h1,add_zero]))
            have hq1:q=1:=(h01 q hqF).resolve_left hq0
            have hp1:p=1:=by
              rcases h01 p hpF with hp0 | hp1
              · exfalso;apply hgroot 1 F.one_mem;dsimp [gval];rw [hp0,hq1];linear_combination hchar2
              · exact hp1
            have he1_poly:e1=1+B + B ^ 2:=by
              have hB2:B ^ 2=e1+e2*C ^ 2:=by
                rw [sq];dsimp [B];have hCe2:C*e2=e2*C:=L125 _ _ _ hC_in_top (L122 _ le_top he2F)
                have hCe1:C*e1=r0•e1:=by
                  rw [L125 _ _ _ hC_in_top (L122 _ le_top he1F),he1_C]
                rw [add_mul,mul_add e1,mul_add (e2*C),he1_id,← ma e1,he1e2,zero_mul,add_zero,
                  ma e2 C e1,hCe1,Matrix.mul_smul,he2e1,smul_zero,zero_add,
                  ma e2 C,← ma C,hCe2,ma,← ma e2,he2_id,← sq]
              have hG2:e2*C ^ 2+e2*C + e2=0:=by
                have:=he2_G;dsimp [G] at this;rw [hp1,hq1,one_smul,one_smul,mul_add,mul_add,mul_one] at this;exact this
              rw [hB2];dsimp [B]
              have h111:(1:M3 K)=e1+e2:=by dsimp [e2];abel
              calc e1=e1+((1:K)+1)•e1+(e2*C ^ 2+e2*C + e2):=by rw [hchar2,zero_smul,add_zero,hG2,add_zero]
                _=(e1+e2)+(e1+e2*C)+(e1+e2*C ^ 2):=by
                    ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];ring
                _=1+(e1+e2*C)+(e1+e2*C ^ 2):=by rw [← h111]
            have hhe1:(h:M3 K)*e1=e1*(h:M3 K):=by
              rw [he1_poly,mul_add,mul_add,add_mul,add_mul,mul_one,one_mul,hhB,sq,← ma,hhB,
                ma,hhB,← ma]
            have hhe2C:(h:M3 K)*(e2*C)=(e2*C)*(h:M3 K):=by
              have hEq:e2*C=B - e1:=by dsimp [B];abel
              rw [hEq,mul_sub,sub_mul,hhB,hhe1]
            have hCeq:C=r0•e1+e2*C:=by
              have hsp:(1:M3 K)=e1+e2:=by dsimp [e2];abel
              calc C=(e1+e2)*C:=by rw [← hsp,one_mul]
                _=r0•e1+e2*C:=by rw [add_mul,he1_C]
            rw [hCeq,mul_add,add_mul,Matrix.mul_smul,smul_mul_assoc,hhe1,hhe2C]
          ·
            have hF3:∃ s0∈F,s0≠0∧s0≠1:=by
              have h1:1 < Fintype.card F:=Fintype.one_lt_card;rw [Nat.card_eq_fintype_card] at hF2
              have hne':(Finset.univ \ {(0:F),(1:F)}).Nonempty:=by
                rw [Finset.nonempty_iff_ne_empty];intro hemp
                have:=Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
                rw [Finset.card_univ,Finset.card_pair zero_ne_one] at this;omega
              rcases hne' with ⟨s0,hs0⟩
              simp only [Finset.mem_sdiff,Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_and,not_or] at hs0
              exact ⟨s0.1,s0.2,fun h0 => hs0.1 (Subtype.ext h0),fun h1 => hs0.2 (Subtype.ext h1)⟩
            have hhe1:=hidemp_comm hF3 r0 e1 he1F he1_id he1_ne0 he1_ne1 he1_kill;obtain ⟨cB,hcB⟩:=hcomm_mat bB hbBF;change (h:M3 K)*B=(cB:K)•(B*(h:M3 K)) at hcB
            have hcB1:(cB:K)=1:=by
              have h1:=congrArg (fun M => e1*M) hcB
              have he1B:e1*B=e1:=by dsimp [B];rw [mul_add,he1_id,← ma,he1e2,zero_mul,add_zero]
              rw [← ma,← hhe1,ma,he1B,hhe1,Matrix.mul_smul,← ma,he1B] at h1;have h2:=congrArg (· * ((h⁻¹ : GL (Fin 3) K):M3 K)) h1;simp only [smul_mul_assoc,ma,← uvm,mul_inv_cancel,uvo,mul_one] at h2
              have h3:((cB:K) - 1)•e1=0:=by rw [sub_smul,one_smul,← h2,sub_self]
              exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right he1_ne0)
            rw [hcB1,one_smul] at hcB
            have hhe2C:(h:M3 K)*(e2*C)=(e2*C)*(h:M3 K):=by
              have hEq:e2*C=B - e1:=by dsimp [B];abel
              rw [hEq,mul_sub,sub_mul,hcB,hhe1]
            have hCeq:C=r0•e1+e2*C:=by
              have hsp:(1:M3 K)=e1+e2:=by dsimp [e2];abel
              calc C=(e1+e2)*C:=by rw [← hsp,one_mul]
                _=r0•e1+e2*C:=by rw [add_mul,he1_C]
            rw [hCeq,mul_add,add_mul,Matrix.mul_smul,smul_mul_assoc,hhe1,hhe2C]
    ·
      push Not at hroot
      have hCdet:C.det≠0:=by
        have h:=hC_det_shift 0;simp only [zero_smul,zero_add,neg_zero] at h
        rw [h];exact neg_ne_zero.mpr (hroot 0 F.zero_mem)
      have h1Cdet:((1:M3 K)+C).det≠0:=by
        have h:=hC_det_shift 1;simp only [one_smul] at h
        rw [h];exact neg_ne_zero.mpr (hroot (-1) (F.neg_mem F.one_mem))
      let bC:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero C hCdet;let b1C:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero (1+C) h1Cdet;obtain ⟨cC,hcC⟩:=hcomm_mat bC (srsc (Or.inr rfl))
      obtain ⟨c1C,hc1C⟩:=hcomm_mat b1C (add_mem (one_mem _) (srsc (Or.inr rfl)));change (h:M3 K)*C=(cC:K)•(C*(h:M3 K)) at hcC
      have hL:(h:M3 K)*(1+C)=(1+(cC:K)•C)*(h:M3 K):=by
        rw [mul_add,mul_one,hcC,add_mul,one_mul,smul_mul_assoc]
      change (h:M3 K)*(1+C)=(c1C:K)•((1+C)*(h:M3 K)) at hc1C;rw [hL,← smul_mul_assoc] at hc1C;have hcancel:=congrArg (· * ((h⁻¹ : GL (Fin 3) K):M3 K)) hc1C;simp only [ma,← uvm,mul_inv_cancel,uvo,mul_one] at hcancel
      have hdiff:(1 - (c1C:K))•(1:M3 K)+((cC:K) - (c1C:K))•C+(0:K)•C ^ 2=0:=by
        have:=sub_eq_zero.mpr hcancel
        rw [← this];ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul];ring
      obtain ⟨h1,h2,_⟩:=hC_indep _ _ _ hdiff
      have hcC1:(cC:K)=1:=by linear_combination h2 - h1
      change (h:M3 K)*C=(cC:K)•(C*(h:M3 K)) at hcC;rwa [hcC1,one_smul] at hcC
lemma L15 [Finite K] {F:Subfield K} {σ : RingAut K} {T:Shape K} {g:GL (Fin 3) K}
    (hV:(Entry.comm F σ T g).Valid) :
    IsMaxAbelian (Entry.comm F σ T g).toSubgroup:=by
  rcases hV with ⟨hσ,hT,hg⟩
  have hσeq : σ = L103 F:=L38 F σ hσ
  subst hσeq
  set σ := L103 F
  apply L1
  · apply L26
    intro x hx y hy
    rcases hx with ⟨b₁,hb₁,rfl⟩ | rfl <;> rcases hy with ⟨b₂,hb₂,rfl⟩ | rfl
    · rw [L100];refine ⟨rfl,1,?_⟩
      simp only [L75,uvo,one_smul];exact L125 T _ _ (L122 T le_top hb₁) (L122 T le_top hb₂)
    · rw [L100];refine ⟨by simp,1,?_⟩
      simp only [L75,uvo,one_smul];rw [L25 F hT hb₁];exact L125 T _ _ (L122 T le_top hb₁) hg
    · rw [L100];refine ⟨by simp,1,?_⟩
      simp only [L75,uvo,one_smul];rw [L25 F hT hb₂];exact L125 T _ _ hg (L122 T le_top hb₂)
    · rfl
  · intro x hx
    obtain ⟨h,hx_eq⟩:=L83 x
    set τ := x.right
    rw [hx_eq] at hx ⊢;have hg_mem:elt g σ∈(Entry.comm F σ T g).toSubgroup:=sgsc (Or.inr rfl)
    have hb_mem:∀ b:GL (Fin 3) K,(b:M3 K)∈T.ring F →
        elt b 1∈(Entry.comm F σ T g).toSubgroup:=fun b hb =>
      sgsc (Or.inl ⟨b,hb,rfl⟩)
    have hτF:∀ a∈F,τ a=a :=
      L97 F hT h τ fun b hb => hx (elt b 1) (hb_mem b hb)
    obtain ⟨m,hm⟩:=L5 F τ hτF
    set y:=elt h τ * ((elt g σ) ^ m)⁻¹
    have hy_right:y.right=1:=by
      dsimp [y]
      have hSpow:((elt g σ) ^ m).right = σ ^ m:=by
        change SemidirectProduct.rightHom ((elt g σ) ^ m) = σ ^ m;rw [map_pow];rfl
      change (elt h τ).right*(((elt g σ) ^ m).right)⁻¹=1;rw [hSpow];change τ * (σ ^ m)⁻¹=1;rw [hm.2,mul_inv_cancel]
    obtain ⟨h',hh'⟩:=L83 y;rw [hy_right] at hh'
    have hcomm_sub:∀ z∈(Entry.comm F σ T g).toSubgroup,y*z=z*y:=by
      intro z hz;have hgm:(elt g σ) ^ m∈(Entry.comm F σ T g).toSubgroup:=pow_mem hg_mem m
      have hz_gm:(elt g σ) ^ m*z=z*(elt g σ) ^ m:=by
        have hall:=L26
          ({x | ∃ b:GL (Fin 3) K,(b:M3 K)∈T.ring F∧x=elt b 1} ∪ {elt g σ})
          (by
            intro u hu v hv
            rcases hu with ⟨b₁,hb₁,rfl⟩ | rfl <;> rcases hv with ⟨b₂,hb₂,rfl⟩ | rfl
            · rw [L100];refine ⟨rfl,1,?_⟩
              simp only [L75,uvo,one_smul];exact L125 T _ _ (L122 T le_top hb₁) (L122 T le_top hb₂)
            · rw [L100];refine ⟨by simp,1,?_⟩
              simp only [L75,uvo,one_smul];rw [L25 F hT hb₁];exact L125 T _ _ (L122 T le_top hb₁) hg
            · rw [L100];refine ⟨by simp,1,?_⟩
              simp only [L75,uvo,one_smul];rw [L25 F hT hb₂];exact L125 T _ _ hg (L122 T le_top hb₂)
            · rfl)
        exact hall _ hgm _ hz
      have hinv_z:((elt g σ) ^ m)⁻¹*z=z*((elt g σ) ^ m)⁻¹ := by
        calc ((elt g σ) ^ m)⁻¹*z=((elt g σ) ^ m)⁻¹*(z*(elt g σ) ^ m)*((elt g σ) ^ m)⁻¹ := by group
          _=((elt g σ) ^ m)⁻¹*((elt g σ) ^ m*z)*((elt g σ) ^ m)⁻¹ := by rw [← hz_gm]
          _=z*((elt g σ) ^ m)⁻¹ := by group
      dsimp [y];rw [mul_assoc,hinv_z,← mul_assoc,hx z hz,mul_assoc]
    have hh'_top:(h':M3 K)∈T.ring ⊤ :=
      L27 F hT g hg h'
        (fun b hb => hh' ▸ hcomm_sub (elt b 1) (hb_mem b hb))
        (hh' ▸ hcomm_sub (elt g σ) hg_mem)
    obtain ⟨_,c,hc⟩:=(L100 h' g 1 σ).mp (hh' ▸ hcomm_sub (elt g σ) hg_mem);simp only [L75] at hc;rw [L125 T (h':M3 K) (g:M3 K) hh'_top hg] at hc
    have hh'σ : (h':M3 K)=(c:K)•(h':M3 K).map ⇑σ := by
      have h1:=congrArg (fun M => ((g⁻¹ : GL (Fin 3) K):M3 K)*M) hc
      rw [Matrix.mul_smul,← ma,← ma,← uvm,inv_mul_cancel,
        uvo,one_mul,one_mul] at h1
      exact h1
    have hiter:∀ k:ℕ,(h':M3 K) =
        (∏ i∈Finset.range k,(σ ^ i) (c:K))•(h':M3 K).map ⇑(σ ^ k):=by
      intro k;induction k with
      | zero => simp [L75]
      | succ k ih =>
        rw [Finset.prod_range_succ,mul_comm,mul_smul]
        calc (h':M3 K)
            = (∏ i∈Finset.range k,(σ ^ i) (c:K))•((h':M3 K).map ⇑(σ ^ k)):=ih
          _=(∏ i∈Finset.range k,(σ ^ i) (c:K))•(((c:K)•(h':M3 K).map ⇑σ).map ⇑(σ ^ k)):=by
              conv_lhs => rw [hh'σ]
          _=(∏ i∈Finset.range k,(σ ^ i) (c:K))•((σ ^ k) (c:K)•(h':M3 K).map ⇑(σ ^ (k+1))):=by
              rw [L101,L105,← pow_succ]
          _=(σ ^ k) (c:K)•((∏ i∈Finset.range k,(σ ^ i) (c:K))•(h':M3 K).map ⇑(σ ^ (k+1))):=by
              rw [smul_smul,smul_smul,mul_comm]
    have hnorm1:L121 F (c:K)=1:=by
      have hr:=hiter (orderOf σ);rw [pow_orderOf_eq_one,L75] at hr
      have hne:(h':M3 K)≠0:=by
        intro h0
        have:=(isUnit_iff_isUnit_det _ |>.mp h'.isUnit).ne_zero
        rw [h0,Matrix.det_zero] at this;exact this rfl
      have h0:(L121 F (c:K) - 1)•(h':M3 K)=0:=by
        rw [sub_smul,one_smul];change (∏ i∈Finset.range (orderOf σ),(σ ^ i) (c:K))•_ - _=0
        rw [← hr,sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hne)
    obtain ⟨d,hd⟩:=L80 F c hnorm1;let b':GL (Fin 3) K:=L129 d⁻¹*h'
    have hb'_val:(b':M3 K)=(d:K)⁻¹•(h':M3 K):=by
      change scalar (Fin 3) (d⁻¹ : Kˣ).1*(h':M3 K)=_;rw [L40,Units.val_inv_eq_inv_val]
    have hb'_F:(b':M3 K)∈T.ring F:=by
      rw [L86 F hT]
      refine ⟨by rw [hb'_val,← L40];exact mul_mem (srsc (Or.inl ⟨(d:K)⁻¹,trivial,rfl⟩)) hh'_top,fun i j => ?_⟩
      rw [← L9]
      have hfix:(b':M3 K).map ⇑σ = (b':M3 K):=by
        rw [hb'_val,L101,map_inv₀]
        conv_rhs => rw [hh'σ]
        rw [smul_smul,show (d:K)⁻¹*(c:K)=(σ (d:K))⁻¹ by
          rw [hd,← mul_assoc,inv_mul_cancel₀ d.ne_zero,one_mul]]
      exact congrFun (congrFun hfix i) j
    have hy_eq:y=elt b' 1:=by
      rw [hh',L118];refine ⟨rfl,d,?_⟩
      rw [hb'_val,smul_smul,mul_inv_cancel₀ d.ne_zero,one_smul]
    have hx_eq':elt h τ = y*(elt g σ) ^ m:=by dsimp [y];group
    rw [hx_eq',hy_eq];exact mul_mem (hb_mem b' hb'_F) (pow_mem hg_mem m)
lemma entry_valid_isMaxAbelian [Finite K] (e:Entry K) (hV:e.Valid) :
    IsMaxAbelian e.toSubgroup:=by
  cases e with
  | comm F σ T g => exact L15 hV
  | heis σ w s d => exact L16 hV
end Claim1
section Claim2
variable {K:Type} [Field K]
def L88 (M:M3 K):K :=
  (M 0 0*M 1 1 - M 0 1*M 1 0)+(M 0 0*M 2 2 - M 0 2*M 2 0)+(M 1 1*M 2 2 - M 1 2*M 2 1)
lemma L47 (c:K) (M:M3 K) :
    L88 (c•M)=c ^ 2*L88 M:=by
  change ((c*M 0 0)*(c*M 1 1) - (c*M 0 1)*(c*M 1 0)) +
    ((c*M 0 0)*(c*M 2 2) - (c*M 0 2)*(c*M 2 0)) +
    ((c*M 1 1)*(c*M 2 2) - (c*M 1 2)*(c*M 2 1)) =
    c ^ 2*((M 0 0*M 1 1 - M 0 1*M 1 0)+(M 0 0*M 2 2 - M 0 2*M 2 0)+(M 1 1*M 2 2 - M 1 2*M 2 1))
  ring
lemma L78 (c:K) (M:M3 K) :
    (c•M).trace=c*M.trace:=by
  simp [Matrix.trace,fs3];ring
lemma L52 (M:M3 K) :
    (scalar (Fin 3) (Polynomial.X:Polynomial K) - M.map Polynomial.C).det =
      Polynomial.X ^ 3 - Polynomial.C M.trace*Polynomial.X ^ 2 +
        Polynomial.C (L88 M)*Polynomial.X - Polynomial.C M.det:=by
  simp [det_fin_three,scalar_apply,Matrix.trace,L88,fs3];ring
lemma L49 (P:GL (Fin 3) K) (M:M3 K) :
    ((P:M3 K)*M * ((P⁻¹ : GL (Fin 3) K):M3 K)).trace=M.trace ∧
    L88 ((P:M3 K)*M * ((P⁻¹ : GL (Fin 3) K):M3 K)) =
      L88 M:=by
  let PM:Matrix (Fin 3) (Fin 3) (Polynomial K):=(P:M3 K).map Polynomial.C;let PMinv:Matrix (Fin 3) (Fin 3) (Polynomial K):=((P⁻¹ : GL (Fin 3) K):M3 K).map Polynomial.C
  have hPmul:PM*PMinv=1:=by
    ext i j
    have h1:=congrFun (congrFun (show (P:M3 K)*((P⁻¹ : GL (Fin 3) K):M3 K)=1 by
      rw [← uvm,mul_inv_cancel,uvo]) i) j
    have h2:=congrArg Polynomial.C h1;simp only [mul_apply,map_sum,map_mul,Matrix.one_apply] at h2;simp only [PM,PMinv,mul_apply,Matrix.map_apply,Matrix.one_apply]
    rw [h2];split_ifs <;> simp
  have hconj:scalar (Fin 3) (Polynomial.X:Polynomial K) -
      ((P:M3 K)*M * ((P⁻¹ : GL (Fin 3) K):M3 K)).map Polynomial.C =
      PM*(scalar (Fin 3) (Polynomial.X:Polynomial K) - M.map Polynomial.C)*PMinv:=by
    have hmap:((P:M3 K)*M * ((P⁻¹ : GL (Fin 3) K):M3 K)).map Polynomial.C =
        PM*M.map Polynomial.C*PMinv:=by
      ext i j;simp [PM,PMinv,mul_apply,fs3,map_sum,map_mul]
    have hX:PM*scalar (Fin 3) (Polynomial.X:Polynomial K)*PMinv =
        scalar (Fin 3) (Polynomial.X:Polynomial K):=by
      have hsc:scalar (Fin 3) (Polynomial.X:Polynomial K)=(Polynomial.X:Polynomial K)•(1:Matrix (Fin 3) (Fin 3) (Polynomial K)):=by
        ext i j;simp [scalar_apply,Matrix.one_apply,diagonal_apply]
      rw [hsc,Matrix.mul_smul,smul_mul_assoc,mul_one,hPmul]
    rw [hmap,mul_sub,sub_mul,hX]
  have hdeteq:(scalar (Fin 3) (Polynomial.X:Polynomial K) -
      ((P:M3 K)*M * ((P⁻¹ : GL (Fin 3) K):M3 K)).map Polynomial.C).det =
      (scalar (Fin 3) (Polynomial.X:Polynomial K) - M.map Polynomial.C).det:=by
    rw [hconj,det_mul,det_mul]
    have hPMdet:PM.det*PMinv.det=1:=by rw [← det_mul,hPmul,det_one]
    linear_combination (scalar (Fin 3) Polynomial.X - M.map Polynomial.C).det*hPMdet
  rw [L52,L52] at hdeteq
  have h2:=congrArg (fun p:Polynomial K => p.coeff 2) hdeteq
  have h1:=congrArg (fun p:Polynomial K => p.coeff 1) hdeteq
  simp only [Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
    Polynomial.coeff_X,Polynomial.coeff_C,OfNat.ofNat_ne_zero,↓reduceIte,
    show (2:ℕ)≠3 by decide,show (2:ℕ)≠1 by decide,show (1:ℕ)≠3 by decide,
    show (1:ℕ)≠2 by decide,one_ne_zero,mul_zero,mul_one,sub_zero,add_zero,zero_add,zero_sub] at h2 h1
  exact ⟨neg_inj.mp h2,h1⟩
lemma L32 (M:M3 K) :
    M ^ 3 - M.trace•M ^ 2+L88 M•M - M.det•(1:M3 K)=0:=by
  rw [pow_succ',sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply,Matrix.trace,L88,det_fin_three,fs3] <;> ring
lemma L39 (t:K) (M:M3 K) :
    (t•(1:M3 K)+M).det =
      t ^ 3+M.trace*t ^ 2+L88 M*t + M.det:=by
  simp [det_fin_three,Matrix.trace,L88,fs3];ring
lemma L53 {G:Type} [Group G] {A:Subgroup G} (hA:IsMaxAbelian A) (x:G) :
    IsMaxAbelian (A.map (MulAut.conj x).toMonoidHom):=by
  refine ⟨?_,?_⟩
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    rw [← map_mul,hA.1 a ha b hb,map_mul]
  · intro B hB hAB y hy
    have hle:B.map (MulAut.conj x⁻¹).toMonoidHom ≤ A:=by
      refine hA.2 ?_ ?_
      · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
        rw [← map_mul,hB a ha b hb,map_mul]
      · intro a ha
        exact ⟨(MulAut.conj x) a,hAB ⟨a,ha,rfl⟩,by simp only [MulAut.conj_apply,MulEquiv.coe_toMonoidHom];group⟩
    have hy':(MulAut.conj x⁻¹) y∈A:=hle ⟨y,hy,rfl⟩
    exact ⟨(MulAut.conj x⁻¹) y,hy',by simp only [MulAut.conj_apply,MulEquiv.coe_toMonoidHom];group⟩
lemma L104 (P:GL (Fin 3) K) (b:GL (Fin 3) K) :
    (MulAut.conj (elt P 1)) (elt b 1)=elt (P*b * P⁻¹) 1:=by
  rw [MulAut.conj_apply,L134,inv_one,L90,L131,L131,mul_one,
    L90,L90,mul_one]
lemma L98 (P:GL (Fin 3) K) (g:GL (Fin 3) K) (σ : RingAut K) :
    (MulAut.conj (elt P 1)) (elt g σ)=elt (P*g * (galGL σ P)⁻¹) σ := by
  rw [MulAut.conj_apply,L134,inv_one,L90,L131,L131,L90,
    one_mul,mul_one,L123,mul_assoc]
lemma L3 {L:Type*} [Field L] (v:Fin 3 → Fin 3 → L)
    (hli:LinearIndependent L v) :
    (Matrix.of fun i j => v j i).det≠0:=by
  intro h0;obtain ⟨c,hcne,hc0⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hsum : ∑ j:Fin 3,c j•v j=0:=by
    ext i
    have hi:=congrFun hc0 i
    simpa [mulVec,dotProduct,Finset.sum_apply,mul_comm] using hi
  have hall:=Fintype.linearIndependent_iff.mp hli c hsum;exact hcne (funext hall)
lemma L70 [Finite K] {A:Subgroup (PGammaL K)} (hA:IsMaxAbelian A)
    {b₁ b₂:GL (Fin 3) K} (hb₁:elt b₁ 1∈A) (hb₂:elt b₂ 1∈A)
    (hnc:b₁*b₂≠b₂*b₁) :
    ∃ e:Entry K,e.Valid∧IsConjSubgroup A e.toSubgroup:=by
  classical
  let _:Fintype K:=Fintype.ofFinite K
  have hpair_cube:∀ (u v:GL (Fin 3) K) (w:Kˣ),w≠1 →
      (u:M3 K)*(v:M3 K) =
        (w:K)•((v:M3 K)*(u:M3 K)) →
      w ^ 3=1∧(u:M3 K) ^ 3=(u:M3 K).det•1 ∧
        (v:M3 K) ^ 3=(v:M3 K).det•1:=by
    intro u v w hwne huv;have hdetu:(u:M3 K).det≠0:=(isUnit_iff_isUnit_det _ |>.mp u.isUnit).ne_zero;have hdetv:(v:M3 K).det≠0:=(isUnit_iff_isUnit_det _ |>.mp v.isUnit).ne_zero
    have hw3:w ^ 3=1:=by
      have hd:=congrArg Matrix.det huv;rw [det_mul,det_smul,Fintype.card_fin,det_mul,mul_comm (v:M3 K).det] at hd;apply Units.ext;rw [Units.val_pow_eq_pow_val,uvo]
      have h1:((w:K) ^ 3 - 1)*((u:M3 K).det*(v:M3 K).det)=0:=by
        linear_combination -hd
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (mul_ne_zero hdetu hdetv))
    have hwneK:(w:K)≠1:=fun h0 => hwne (Units.ext h0)
    have hw3K:(w:K) ^ 3=1:=by rw [← Units.val_pow_eq_pow_val,hw3,uvo]
    have hw2ne1:(w:K) ^ 2≠1:=by
      intro h0;exact hwneK (by
        calc (w:K)=(w:K) ^ 3*((w:K) ^ 2)⁻¹ := by field_simp [w.ne_zero]
          _=1:=by rw [hw3K,h0,inv_one,mul_one])
    have hconj_u:((v⁻¹ : GL (Fin 3) K):M3 K)*(u:M3 K) *
        (v:M3 K)=(w:K)•(u:M3 K):=by
      have hv:((v⁻¹ : GL (Fin 3) K):M3 K)*(v:M3 K)=1 :=
        congrArg Units.val (inv_mul_cancel v)
      have h1:=congrArg (fun M => ((v⁻¹ : GL (Fin 3) K):M3 K)*M) huv
      rw [Matrix.mul_smul,← ma,← ma,hv,one_mul] at h1;exact h1
    have htr_u:=L49 v⁻¹ (u:M3 K);rw [inv_inv,hconj_u,L78,L47] at htr_u
    have hu_tr:(u:M3 K).trace=0 :=
      (mul_eq_zero.mp (show ((w:K) - 1)*(u:M3 K).trace=0 by linear_combination htr_u.1)).resolve_left
        (sub_ne_zero.mpr hwneK)
    have hu_cof:L88 (u:M3 K)=0 :=
      (mul_eq_zero.mp (show ((w:K) ^ 2 - 1)*L88 (u:M3 K)=0 by linear_combination htr_u.2)).resolve_left
        (sub_ne_zero.mpr hw2ne1)
    have hu3:(u:M3 K) ^ 3=(u:M3 K).det•1:=by
      have hch:=L32 (u:M3 K);rw [hu_tr,hu_cof,zero_smul,zero_smul,sub_zero,add_zero,sub_eq_zero] at hch;exact hch
    have hconj_v:(u:M3 K)*(v:M3 K) *
        ((u⁻¹ : GL (Fin 3) K):M3 K)=(w:K)•(v:M3 K):=by
      have hu:(u:M3 K)*((u⁻¹ : GL (Fin 3) K):M3 K)=1 :=
        congrArg Units.val (mul_inv_cancel u)
      have h1:=congrArg (· * ((u⁻¹ : GL (Fin 3) K):M3 K)) huv;rw [smul_mul_assoc,ma (v:M3 K),hu,mul_one] at h1;exact h1
    have htr_v:=L49 u (v:M3 K);rw [hconj_v,L78,L47] at htr_v
    have hv_tr:(v:M3 K).trace=0 :=
      (mul_eq_zero.mp (show ((w:K) - 1)*(v:M3 K).trace=0 by linear_combination htr_v.1)).resolve_left
        (sub_ne_zero.mpr hwneK)
    have hv_cof:L88 (v:M3 K)=0 :=
      (mul_eq_zero.mp (show ((w:K) ^ 2 - 1)*L88 (v:M3 K)=0 by linear_combination htr_v.2)).resolve_left
        (sub_ne_zero.mpr hw2ne1)
    have hv3:(v:M3 K) ^ 3=(v:M3 K).det•1:=by
      have hch:=L32 (v:M3 K);rw [hv_tr,hv_cof,zero_smul,zero_smul,sub_zero,add_zero,sub_eq_zero] at hch;exact hch
    exact ⟨hw3,hu3,hv3⟩
  obtain ⟨_,w0,hw0⟩:=(L100 b₁ b₂ 1 1).mp (hA.1 _ hb₁ _ hb₂);simp only [L75] at hw0
  have hw0_ne:w0≠1:=by
    intro h1;rw [h1,uvo,one_smul] at hw0;exact hnc (Units.ext hw0)
  obtain ⟨hw0_3,_,_⟩:=hpair_cube b₁ b₂ w0 hw0_ne hw0
  have hex_cube_pair:∃ (u v:GL (Fin 3) K) (w c:Kˣ),elt u 1∈A∧elt v 1∈A ∧
      w ^ 3=1∧w≠1∧(u:M3 K).det=(c:K) ^ 3 ∧
      (u:M3 K)*(v:M3 K) =
        (w:K)•((v:M3 K)*(u:M3 K)):=by
    obtain ⟨γ,hγ⟩:=IsCyclic.exists_generator (α := Kˣ);let d1:Kˣ := Units.mk0 (b₁:M3 K).det ((isUnit_iff_isUnit_det _ |>.mp b₁.isUnit).ne_zero);let d2:Kˣ := Units.mk0 (b₂:M3 K).det ((isUnit_iff_isUnit_det _ |>.mp b₂.isUnit).ne_zero)
    obtain ⟨k1,hk1⟩:=hγ d1;obtain ⟨k2,hk2⟩:=hγ d2
    have hcube_of_dvd:∀ (u:GL (Fin 3) K) (k:ℤ),(3:ℤ) ∣ k →
        (u:M3 K).det=((γ ^ k:Kˣ):K) →
        ∃ c:Kˣ,(u:M3 K).det=(c:K) ^ 3:=by
      rintro u k ⟨m,rfl⟩ hdet
      refine ⟨γ ^ m,?_⟩
      rw [hdet,mul_comm,_root_.zpow_mul,show (3:ℤ)=((3:ℕ):ℤ) from rfl,zpow_natCast,Units.val_pow_eq_pow_val]
    have hm1:k1 % 3=0∨k1 % 3=1∨k1 % 3=2:=by omega
    have hm2:k2 % 3=0∨k2 % 3=1∨k2 % 3=2:=by omega
    rcases hm1 with h10 | h11 | h12
    · obtain ⟨c,hc⟩:=hcube_of_dvd b₁ k1 (Int.dvd_of_emod_eq_zero h10) (by simpa [d1] using (congrArg Units.val hk1).symm)
      exact ⟨b₁,b₂,w0,c,hb₁,hb₂,hw0_3,hw0_ne,hc,hw0⟩
    · rcases hm2 with h20 | h21 | h22
      · obtain ⟨c,hc⟩:=hcube_of_dvd b₂ k2 (Int.dvd_of_emod_eq_zero h20) (by simpa [d2] using (congrArg Units.val hk2).symm)
        refine ⟨b₂,b₁,w0⁻¹,c,hb₂,hb₁,by simp [hw0_3],by intro h;exact hw0_ne (inv_eq_one.mp h),hc,?_⟩
        rw [hw0,smul_smul,Units.val_inv_eq_inv_val,inv_mul_cancel₀ w0.ne_zero,one_smul]
      ·
        have hdvd:(3:ℤ) ∣ k1+(k2+k2):=by omega
        have hdet_u:((b₁*(b₂*b₂):GL (Fin 3) K):M3 K).det=((γ ^ (k1+(k2+k2)):Kˣ):K):=by
          rw [uvm,uvm,det_mul,det_mul,_root_.zpow_add,_root_.zpow_add,
            uvm,uvm]
          have h1':(b₁:M3 K).det=((γ ^ k1:Kˣ):K):=by simpa [d1] using (congrArg Units.val hk1).symm
          have h2':(b₂:M3 K).det=((γ ^ k2:Kˣ):K):=by simpa [d2] using (congrArg Units.val hk2).symm
          rw [h1',h2']
        obtain ⟨c,hc⟩:=hcube_of_dvd (b₁*(b₂*b₂)) _ hdvd hdet_u
        have huA:elt (b₁*(b₂*b₂)) 1∈A:=by
          have:elt (b₁*(b₂*b₂)) 1=elt b₁ 1*(elt b₂ 1*elt b₂ 1):=by
            simp [L131,L90]
          rw [this];exact mul_mem hb₁ (mul_mem hb₂ hb₂)
        refine ⟨b₁*(b₂*b₂),b₂,w0,c,huA,hb₂,hw0_3,hw0_ne,hc,?_⟩
        rw [uvm,uvm,ma,ma,
          ← ma (b₁:M3 K),hw0,smul_mul_assoc,ma]
      ·
        have hdvd:(3:ℤ) ∣ k1+k2:=by omega
        have hdet_u:((b₁*b₂:GL (Fin 3) K):M3 K).det=((γ ^ (k1+k2):Kˣ):K):=by
          rw [uvm,det_mul,_root_.zpow_add,uvm]
          have h1':(b₁:M3 K).det=((γ ^ k1:Kˣ):K):=by simpa [d1] using (congrArg Units.val hk1).symm
          have h2':(b₂:M3 K).det=((γ ^ k2:Kˣ):K):=by simpa [d2] using (congrArg Units.val hk2).symm
          rw [h1',h2']
        obtain ⟨c,hc⟩:=hcube_of_dvd (b₁*b₂) _ hdvd hdet_u
        have huA:elt (b₁*b₂) 1∈A:=by
          have:elt (b₁*b₂) 1=elt b₁ 1*elt b₂ 1:=by simp [L131,L90]
          rw [this];exact mul_mem hb₁ hb₂
        refine ⟨b₁*b₂,b₂,w0,c,huA,hb₂,hw0_3,hw0_ne,hc,?_⟩
        rw [uvm]
        conv_lhs => rw [hw0]
        rw [smul_mul_assoc,ma]
    · rcases hm2 with h20 | h21 | h22
      · obtain ⟨c,hc⟩:=hcube_of_dvd b₂ k2 (Int.dvd_of_emod_eq_zero h20) (by simpa [d2] using (congrArg Units.val hk2).symm)
        refine ⟨b₂,b₁,w0⁻¹,c,hb₂,hb₁,by simp [hw0_3],by intro h;exact hw0_ne (inv_eq_one.mp h),hc,?_⟩
        rw [hw0,smul_smul,Units.val_inv_eq_inv_val,inv_mul_cancel₀ w0.ne_zero,one_smul]
      ·
        have hdvd:(3:ℤ) ∣ k1+k2:=by omega
        have hdet_u:((b₁*b₂:GL (Fin 3) K):M3 K).det=((γ ^ (k1+k2):Kˣ):K):=by
          rw [uvm,det_mul,_root_.zpow_add,uvm]
          have h1':(b₁:M3 K).det=((γ ^ k1:Kˣ):K):=by simpa [d1] using (congrArg Units.val hk1).symm
          have h2':(b₂:M3 K).det=((γ ^ k2:Kˣ):K):=by simpa [d2] using (congrArg Units.val hk2).symm
          rw [h1',h2']
        obtain ⟨c,hc⟩:=hcube_of_dvd (b₁*b₂) _ hdvd hdet_u
        have huA:elt (b₁*b₂) 1∈A:=by
          have:elt (b₁*b₂) 1=elt b₁ 1*elt b₂ 1:=by simp [L131,L90]
          rw [this];exact mul_mem hb₁ hb₂
        refine ⟨b₁*b₂,b₂,w0,c,huA,hb₂,hw0_3,hw0_ne,hc,?_⟩
        rw [uvm]
        conv_lhs => rw [hw0]
        rw [smul_mul_assoc,ma]
      ·
        have hdvd:(3:ℤ) ∣ k1+(k2+k2):=by omega
        have hdet_u:((b₁*(b₂*b₂):GL (Fin 3) K):M3 K).det=((γ ^ (k1+(k2+k2)):Kˣ):K):=by
          rw [uvm,uvm,det_mul,det_mul,_root_.zpow_add,_root_.zpow_add,
            uvm,uvm]
          have h1':(b₁:M3 K).det=((γ ^ k1:Kˣ):K):=by simpa [d1] using (congrArg Units.val hk1).symm
          have h2':(b₂:M3 K).det=((γ ^ k2:Kˣ):K):=by simpa [d2] using (congrArg Units.val hk2).symm
          rw [h1',h2']
        obtain ⟨c,hc⟩:=hcube_of_dvd (b₁*(b₂*b₂)) _ hdvd hdet_u
        have huA:elt (b₁*(b₂*b₂)) 1∈A:=by
          have:elt (b₁*(b₂*b₂)) 1=elt b₁ 1*(elt b₂ 1*elt b₂ 1):=by
            simp [L131,L90]
          rw [this];exact mul_mem hb₁ (mul_mem hb₂ hb₂)
        refine ⟨b₁*(b₂*b₂),b₂,w0,c,huA,hb₂,hw0_3,hw0_ne,hc,?_⟩
        rw [uvm,uvm,ma,ma,
          ← ma (b₁:M3 K),hw0,smul_mul_assoc,ma]
  rcases hex_cube_pair with ⟨u0,v,w,c,hu0A,hvA,hw3,hwne,hdetu0,hu0v⟩
  let u:GL (Fin 3) K:=L129 c⁻¹*u0
  have hu_val:(u:M3 K)=(c:K)⁻¹•(u0:M3 K):=by
    change scalar (Fin 3) (c⁻¹ : Kˣ).1*(u0:M3 K)=_;rw [L40,Units.val_inv_eq_inv_val]
  have huA:elt u 1∈A:=by
    have:elt u 1=elt u0 1:=by
      rw [L118];exact ⟨rfl,c⁻¹,by rw [hu_val,Units.val_inv_eq_inv_val]⟩
    rwa [this]
  have huv:(u:M3 K)*(v:M3 K) =
      (w:K)•((v:M3 K)*(u:M3 K)):=by
    rw [hu_val,smul_mul_assoc,hu0v,Matrix.mul_smul,smul_smul,smul_smul,mul_comm (w:K)]
  obtain ⟨_,hu3_raw,hv3_raw⟩:=hpair_cube u v w hwne huv
  have hu3:(u:M3 K) ^ 3=1:=by
    rw [hu3_raw,hu_val,det_smul,Fintype.card_fin,hdetu0,inv_pow,inv_mul_cancel₀ (pow_ne_zero 3 c.ne_zero),one_smul]
  let d:Kˣ := Units.mk0 (v:M3 K).det ((isUnit_iff_isUnit_det _ |>.mp v.isUnit).ne_zero);have hv3:(v:M3 K) ^ 3=(d:K)•1:=hv3_raw
  have hw3K:(w:K) ^ 3=1:=by rw [← Units.val_pow_eq_pow_val,hw3,uvo]
  have hwneK:(w:K)≠1:=fun h0 => hwne (Units.ext h0)
  have hw2ne1:(w:K) ^ 2≠1:=by
    intro h0;exact hwneK (by
      calc (w:K)=(w:K) ^ 3*((w:K) ^ 2)⁻¹ := by field_simp [w.ne_zero]
        _=1:=by rw [hw3K,h0,inv_one,mul_one])
  have hw2new:(w:K) ^ 2≠(w:K):=fun h0 => hwneK (mul_right_cancel₀ w.ne_zero (by rw [← sq,h0,one_mul]))
  have h3ne0:(3:K)≠0:=by
    intro h30
    have h0:((w:K) - 1) ^ 3=0:=by
      have:((w:K) - 1) ^ 3=(w:K) ^ 3 - 1 - 3*(w:K)*((w:K) - 1):=by ring
      rw [this,hw3K,h30];ring
    exact hwneK (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0))
  have hP0_ne:(1:M3 K)+(u:M3 K)+(u:M3 K) ^ 2≠0:=by
    intro h0
    have hv_conj:∀ k:ℕ,(v:M3 K)*(u:M3 K) ^ k =
        ((w:K)⁻¹) ^ k•((u:M3 K) ^ k*(v:M3 K)):=by
      intro k;induction k with
      | zero => simp
      | succ k ih =>
        have hvu:(v:M3 K)*(u:M3 K) =
            (w:K)⁻¹•((u:M3 K)*(v:M3 K)):=by
          rw [huv,smul_smul,inv_mul_cancel₀ w.ne_zero,one_smul]
        rw [pow_succ',← ma,hvu,smul_mul_assoc,ma,ih,
          Matrix.mul_smul,smul_smul,← pow_succ',ma]
    have hv1:(v:M3 K)*(u:M3 K) =
        (w:K)⁻¹•((u:M3 K)*(v:M3 K)):=by
      simpa using hv_conj 1
    have hvv:(v:M3 K)*((v⁻¹ : GL (Fin 3) K):M3 K)=1 :=
      congrArg Units.val (mul_inv_cancel v)
    have h1:(1:M3 K)+(w:K)⁻¹•(u:M3 K) +
        ((w:K)⁻¹) ^ 2•(u:M3 K) ^ 2=0:=by
      have hm:=congrArg (fun M => (v:M3 K)*M * ((v⁻¹ : GL (Fin 3) K):M3 K)) h0
      rw [mul_zero,zero_mul,mul_add,mul_add,mul_one,hv1,hv_conj 2,add_mul,add_mul,
        smul_mul_assoc,smul_mul_assoc,ma,ma,hvv,mul_one,mul_one] at hm
      exact hm
    have h2:(1:M3 K)+((w:K)⁻¹) ^ 2•(u:M3 K) +
        (w:K)⁻¹•(u:M3 K) ^ 2=0:=by
      have hm:=congrArg (fun M => (v:M3 K)*M * ((v⁻¹ : GL (Fin 3) K):M3 K)) h1
      rw [mul_zero,zero_mul,mul_add,mul_add,mul_one,Matrix.mul_smul,Matrix.mul_smul,hv1,hv_conj 2,
        add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
        ma,ma,hvv,mul_one,mul_one,
        smul_smul,smul_smul,← sq,show (w:K)⁻¹ ^ 2*(w:K)⁻¹ ^ 2=(w:K)⁻¹ by
          have hw3i:((w:K)⁻¹) ^ 3=1:=by rw [inv_pow,hw3K,inv_one]
          calc (w:K)⁻¹ ^ 2*(w:K)⁻¹ ^ 2=((w:K)⁻¹) ^ 3*(w:K)⁻¹ := by ring
            _=(w:K)⁻¹ := by rw [hw3i,one_mul]] at hm
      exact hm
    have hsumw:1+(w:K)⁻¹+((w:K)⁻¹) ^ 2=0:=by
      have hw3i:((w:K)⁻¹) ^ 3=1:=by rw [inv_pow,hw3K,inv_one]
      have hne:(w:K)⁻¹≠1:=fun h => hwneK (inv_eq_one.mp h)
      exact (mul_eq_zero.mp (show ((w:K)⁻¹ - 1)*(1+(w:K)⁻¹+((w:K)⁻¹) ^ 2)=0 by linear_combination hw3i)).resolve_left
        (sub_ne_zero.mpr hne)
    have hsum3:(3:K)•(1:M3 K)=0:=by
      have htot:=congrArg₂ (· + ·) (congrArg₂ (· + ·) h0 h1) h2;rw [add_zero,add_zero] at htot;rw [← htot];ext i j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul];linear_combination -(u:M3 K) i j*hsumw - ((u:M3 K) ^ 2) i j*hsumw
    have:=congrFun (congrFun hsum3 0) 0;simp at this;exact h3ne0 this
  have hex_x0:∃ x0:Fin 3 → K,x0≠0∧(u:M3 K) *ᵥ x0=x0:=by
    have hex_e:∃ j0:Fin 3,((1:M3 K)+(u:M3 K) +
        (u:M3 K) ^ 2) *ᵥ (Pi.single j0 1)≠0:=by
      by_contra h;push Not at h
      apply hP0_ne;ext i j
      have:=congrFun (h j) i
      simpa [mulVec,dotProduct,Pi.single_apply] using this
    obtain ⟨j0,hj0⟩:=hex_e
    refine ⟨((1:M3 K)+(u:M3 K) +
        (u:M3 K) ^ 2) *ᵥ (Pi.single j0 1),hj0,?_⟩
    rw [mulVec_mulVec]
    congr 1
    rw [mul_add,mul_add,mul_one,← sq,← pow_succ',hu3];abel
  obtain ⟨x0,hx0ne,hux0⟩:=hex_x0;let x1:Fin 3 → K:=(v:M3 K) *ᵥ x0;let x2:Fin 3 → K:=(v:M3 K) *ᵥ x1
  have hux1:(u:M3 K) *ᵥ x1=(w:K)•x1:=by
    dsimp [x1];rw [mulVec_mulVec,huv,smul_mulVec,← mulVec_mulVec,hux0]
  have hux2:(u:M3 K) *ᵥ x2=(w:K) ^ 2•x2:=by
    dsimp [x2];rw [mulVec_mulVec,huv,smul_mulVec,← mulVec_mulVec,hux1,
      mulVec_smul,smul_smul,sq]
  have hvx2:(v:M3 K) *ᵥ x2=(d:K)•x0:=by
    dsimp [x2,x1];rw [mulVec_mulVec,mulVec_mulVec,← sq,← pow_succ,hv3,
      smul_mulVec,one_mulVec]
  have hx1ne:x1≠0:=by
    intro h0;apply hx0ne
    have h1:=congrArg (((v⁻¹ : GL (Fin 3) K):M3 K) *ᵥ ·) h0
    dsimp [x1] at h1;rwa [mulVec_mulVec,← uvm,inv_mul_cancel,uvo,
      one_mulVec,mulVec_zero] at h1
  have hx2ne:x2≠0:=by
    intro h0;apply hx1ne
    have h1:=congrArg (((v⁻¹ : GL (Fin 3) K):M3 K) *ᵥ ·) h0
    dsimp [x2] at h1;rwa [mulVec_mulVec,← uvm,inv_mul_cancel,uvo,
      one_mulVec,mulVec_zero] at h1
  have hli:LinearIndependent K ![x0,x1,x2]:=by
    rw [Fintype.linearIndependent_iff];intro cs hsum;rw [fs3] at hsum;simp only [cons_val_zero,cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,head_cons] at hsum;have h1:=congrArg ((u:M3 K) *ᵥ ·) hsum;have h2:=congrArg ((u:M3 K) *ᵥ ·) h1
    simp only [mulVec_add,mulVec_smul,mulVec_zero,hux0,hux1,hux2,smul_smul] at h1 h2
    have hsumw:1+(w:K)+(w:K) ^ 2=0 :=
      (mul_eq_zero.mp (show ((w:K) - 1)*(1+(w:K)+(w:K) ^ 2)=0 by linear_combination hw3K)).resolve_left
        (sub_ne_zero.mpr hwneK)
    have hc0:cs 0=0:=by
      have htot:(3*cs 0)•x0=0:=by
        have ht:=congrArg₂ (· + ·) (congrArg₂ (· + ·) hsum h1) h2;rw [add_zero,add_zero] at ht;rw [← ht];ext i;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        linear_combination -cs 1*x1 i*hsumw - cs 2*x2 i*(by linear_combination (w:K)*hw3K+hsumw:1+(w:K) ^ 2+(w:K) ^ 2*(w:K) ^ 2=0)
      exact (mul_eq_zero.mp ((smul_eq_zero.mp htot).resolve_right hx0ne)).resolve_left h3ne0
    rw [hc0,zero_smul,zero_add] at hsum h1
    have hc1:cs 1=0:=by
      have hsub:(cs 1*((w:K) ^ 2 - (w:K)))•x1=0:=by
        have ht:=congrArg₂ (· - ·) (congrArg ((w:K) ^ 2•·) hsum) h1;rw [smul_zero,sub_zero] at ht
        rw [← ht];ext i;simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring
      exact (mul_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx1ne)).resolve_right (sub_ne_zero.mpr hw2new)
    rw [hc1,zero_smul,zero_add] at hsum;have hc2:cs 2=0:=(smul_eq_zero.mp hsum).resolve_right hx2ne
    intro i;fin_cases i <;> assumption
  let Pmat:M3 K:=Matrix.of fun i j => (![x0,x1,x2] j) i
  have hPdet:Pmat.det≠0:=L3 ![x0,x1,x2] hli;let P:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero Pmat hPdet
  have hPu:(u:M3 K)*Pmat=Pmat*(diagGL w:M3 K):=by
    ext i j
    fin_cases j
    · have hi:=congrFun hux0 i;simpa [Pmat,L116,mul_apply,mulVec,dotProduct,fs3] using hi
    · have hi:=congrFun hux1 i;simpa [Pmat,L116,mul_apply,mulVec,dotProduct,fs3,mul_comm] using hi
    · have hi:=congrFun hux2 i;simpa [Pmat,L116,mul_apply,mulVec,dotProduct,fs3,mul_comm] using hi
  have hPv:(v:M3 K)*Pmat=Pmat*(compGL d:M3 K):=by
    ext i j
    fin_cases j
    · have hi:((v:M3 K) *ᵥ x0) i=x1 i:=rfl
      simpa [Pmat,L119,S_mo_378037.comp,mul_apply,mulVec,dotProduct,fs3] using hi
    · have hi:((v:M3 K) *ᵥ x1) i=x2 i:=rfl
      simpa [Pmat,L119,S_mo_378037.comp,mul_apply,mulVec,dotProduct,fs3] using hi
    · have hi:=congrFun hvx2 i
      simpa [Pmat,L119,S_mo_378037.comp,mul_apply,mulVec,dotProduct,fs3,mul_comm] using hi
  set Fw:=Subfield.closure ({(w:K)} : Set K)
  set σw:=L103 Fw
  let _:Fintype Fw:=Fintype.ofFinite Fw
  have h3dvd:3 ∣ Nat.card Fw - 1:=by
    let wF:Fwˣ := Units.mk0 ⟨(w:K),Subfield.subset_closure rfl⟩ (fun h => w.ne_zero (congrArg Subtype.val h))
    have hord3:orderOf wF=3:=by
      have hdvd:orderOf wF ∣ 3:=orderOf_dvd_iff_pow_eq_one.mpr (by
        apply Units.ext;apply Subtype.ext;change (w:K) ^ 3=1;exact hw3K)
      have hne1:orderOf wF≠1:=fun h1 => hwneK (by
        have:=pow_orderOf_eq_one wF;rw [h1,pow_one] at this;exact congrArg (fun x:Fwˣ => (x:Fw).1) this)
      have hpos:0 < orderOf wF:=orderOf_pos_iff.mpr (isOfFinOrder_of_finite wF)
      have hle:orderOf wF ≤ 3:=Nat.le_of_dvd (by decide) hdvd
      interval_cases h:orderOf wF
      · exact absurd rfl hne1
      · exact absurd hdvd (by decide)
      · rfl
    have hdvd_card:orderOf wF ∣ Fintype.card Fwˣ := orderOf_dvd_card;rw [hord3,Fintype.card_units,← Nat.card_eq_fintype_card] at hdvd_card;exact hdvd_card
  obtain ⟨m,hm⟩:=h3dvd;let s:Kˣ := d ^ m
  have hsd : σw (d:K)=(s:K) ^ 3*(d:K):=by
    rw [L48]
    have hqpos:1 ≤ Nat.card Fw:=by rw [Nat.card_eq_fintype_card];exact Fintype.card_pos
    have hexp:Nat.card Fw=3*m + 1:=by omega
    rw [hexp,pow_succ,mul_comm 3 m,pow_mul];simp [s,Units.val_pow_eq_pow_val]
  let e:Entry K:=Entry.heis σw w s d
  have heV:e.Valid:=⟨hw3,hwne,fun x => L48 Fw x,hsd⟩
  refine ⟨e,heV,elt P⁻¹ 1,?_⟩
  set A':=A.map (MulAut.conj (elt P⁻¹ 1)).toMonoidHom
  have hA'max:IsMaxAbelian A':=L53 hA (elt P⁻¹ 1)
  have hPPinv:((P⁻¹ : GL (Fin 3) K):M3 K)*Pmat=1 :=
    congrArg Units.val (inv_mul_cancel P)
  have hD_in:elt (diagGL w) 1∈A':=by
    have hEq:P⁻¹*u * P=diagGL w:=by
      apply Units.ext;change ((P⁻¹ : GL (Fin 3) K):M3 K)*(u:M3 K)*Pmat=_;rw [ma,hPu,← ma,hPPinv,one_mul]
    exact ⟨elt u 1,huA,by change (MulAut.conj (elt P⁻¹ 1)) (elt u 1)=_;rw [L104,inv_inv,hEq]⟩
  have hC_in:elt (compGL d) 1∈A':=by
    have hEq:P⁻¹*v * P=compGL d:=by
      apply Units.ext;change ((P⁻¹ : GL (Fin 3) K):M3 K)*(v:M3 K)*Pmat=_;rw [ma,hPv,← ma,hPPinv,one_mul]
    exact ⟨elt v 1,hvA,by change (MulAut.conj (elt P⁻¹ 1)) (elt v 1)=_;rw [L104,inv_inv,hEq]⟩
  have hle:A' ≤ e.toSubgroup:=by
    intro x hx;obtain ⟨h,hx_eq⟩:=L83 x
    set τ := x.right
    rw [hx_eq] at hx ⊢;have hD:elt h τ * elt (diagGL w) 1=elt (diagGL w) 1*elt h τ := hA'max.1 _ hx _ hD_in;have hC:elt h τ * elt (compGL d) 1=elt (compGL d) 1*elt h τ := hA'max.1 _ hx _ hC_in
    have hτw : τ (w:K)=(w:K):=L51 hw3 hwne h τ hD hC
    have hτFw:∀ a∈Fw,τ a=a:=by
      intro a ha
      let Sfix:Subfield K :=
        { carrier := {a:K | τ a=a}
          mul_mem':=fun ha hb => by change τ (_*_)=_;rw [map_mul,ha,hb]
          one_mem':=map_one τ
          add_mem':=fun ha hb => by change τ (_+_)=_;rw [map_add,ha,hb]
          zero_mem':=map_zero τ
          neg_mem':=fun ha => by change τ (-_) = -_;rw [map_neg,ha]
          inv_mem':=fun {a} ha => by change τ a⁻¹=a⁻¹;rw [map_inv₀,ha] }
      exact (Subfield.closure_le.mpr (by rintro _ rfl;exact hτw):Fw ≤ Sfix) ha
    obtain ⟨k,hk⟩:=L5 Fw τ hτFw
    set S:=elt (diagGL s) σw
    have hS_in:S∈e.toSubgroup:=sgsc (by simp [e,S])
    have he_comm:=(L16 heV).1
    have hSD:S*elt (diagGL w) 1=elt (diagGL w) 1*S :=
      he_comm _ hS_in _ (sgsc (by simp [e]))
    have hSC:S*elt (compGL d) 1=elt (compGL d) 1*S :=
      he_comm _ hS_in _ (sgsc (by simp [e]))
    set y:=elt h τ * (S ^ k)⁻¹
    have hy_right:y.right=1:=by
      dsimp [y]
      have hSpow:(S ^ k).right = σw ^ k:=by change SemidirectProduct.rightHom (S ^ k) = σw ^ k;rw [map_pow];rfl
      change (elt h τ).right*((S ^ k).right)⁻¹=1;rw [hSpow];change τ * (σw ^ k)⁻¹=1;rw [hk.2,mul_inv_cancel]
    obtain ⟨h',hh'⟩:=L83 y;rw [hy_right] at hh'
    have hSk_D:∀ n:ℕ,S ^ n*elt (diagGL w) 1=elt (diagGL w) 1*S ^ n:=by
      intro n;induction n with
      | zero => simp
      | succ n ih => rw [pow_succ,mul_assoc,hSD,← mul_assoc,ih,mul_assoc]
    have hSk_C:∀ n:ℕ,S ^ n*elt (compGL d) 1=elt (compGL d) 1*S ^ n:=by
      intro n;induction n with
      | zero => simp
      | succ n ih => rw [pow_succ,mul_assoc,hSC,← mul_assoc,ih,mul_assoc]
    have hinvD:(S ^ k)⁻¹*elt (diagGL w) 1=elt (diagGL w) 1*(S ^ k)⁻¹ := by
      calc (S ^ k)⁻¹*elt (diagGL w) 1=(S ^ k)⁻¹*(elt (diagGL w) 1*S ^ k)*(S ^ k)⁻¹ := by group
        _=(S ^ k)⁻¹*(S ^ k*elt (diagGL w) 1)*(S ^ k)⁻¹ := by rw [← hSk_D k]
        _=elt (diagGL w) 1*(S ^ k)⁻¹ := by group
    have hinvC:(S ^ k)⁻¹*elt (compGL d) 1=elt (compGL d) 1*(S ^ k)⁻¹ := by
      calc (S ^ k)⁻¹*elt (compGL d) 1=(S ^ k)⁻¹*(elt (compGL d) 1*S ^ k)*(S ^ k)⁻¹ := by group
        _=(S ^ k)⁻¹*(S ^ k*elt (compGL d) 1)*(S ^ k)⁻¹ := by rw [← hSk_C k]
        _=elt (compGL d) 1*(S ^ k)⁻¹ := by group
    have hyD:elt h' 1*elt (diagGL w) 1=elt (diagGL w) 1*elt h' 1:=by
      rw [← hh'];dsimp [y];rw [mul_assoc,hinvD,← mul_assoc,hD,mul_assoc]
    have hyC:elt h' 1*elt (compGL d) 1=elt (compGL d) 1*elt h' 1:=by
      rw [← hh'];dsimp [y];rw [mul_assoc,hinvC,← mul_assoc,hC,mul_assoc]
    have hy_in:y∈e.toSubgroup:=by
      rw [hh']
      exact Subgroup.closure_mono (by intro z hz;simp at hz ⊢;tauto) (L34 hw3 hwne h' hyD hyC)
    rw [show elt h τ = y*S ^ k by dsimp [y];group]
    exact mul_mem hy_in (pow_mem hS_in k)
  exact le_antisymm (hA'max.2 (L16 heV).1 hle) hle
lemma L54 {L:Type*} [Field L] (A:Matrix (Fin 3) (Fin 3) L)
    (hind:∀ x y z:L,x•(1:Matrix (Fin 3) (Fin 3) L)+y•A+z•A ^ 2=0 → x=0∧y=0∧z=0) :
    ∃ v:Fin 3 → L,LinearIndependent L ![v,A *ᵥ v,A ^ 2 *ᵥ v]:=by
  by_contra hno
  push Not at hno
  have hdep:∀ v:Fin 3 → L,∃ x y z:L,(x≠0∨y≠0∨z≠0) ∧
      x•v+y•(A *ᵥ v)+z•(A ^ 2 *ᵥ v)=0:=by
    intro v;have h:=hno v;rw [Fintype.linearIndependent_iff] at h
    push Not at h
    rcases h with ⟨cs,hsum,i0,hi0⟩
    rw [fs3] at hsum;simp only [cons_val_zero,cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,head_cons] at hsum
    refine ⟨cs 0,cs 1,cs 2,?_,hsum⟩
    fin_cases i0
    · exact Or.inl hi0
    · exact Or.inr (Or.inl hi0)
    · exact Or.inr (Or.inr hi0)
  have hex_v1:∃ v1:Fin 3 → L,∀ x y:L,x•v1+y•(A *ᵥ v1)=0 → x=0∧y=0:=by
    by_contra hall
    push Not at hall
    have heig:∀ v:Fin 3 → L,∃ t:L,A *ᵥ v=t•v:=by
      intro v
      by_cases hv0:v=0
      · exact ⟨0,by simp [hv0]⟩
      obtain ⟨x,y,hxy,hne⟩:=hall v
      by_cases hy0:y=0
      · rw [hy0,zero_smul,add_zero] at hxy
        exact absurd hy0 (hne ((smul_eq_zero.mp hxy).resolve_right hv0))
      · refine ⟨-(x / y),?_⟩
        have h1:=congrArg (y⁻¹•·) hxy;rw [smul_add,smul_smul,smul_smul,inv_mul_cancel₀ hy0,one_smul,smul_zero] at h1;have h2:=eq_neg_of_add_eq_zero_right h1
        rw [h2];ext i;simp only [Pi.neg_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv];ring
    let e0:Fin 3 → L := ![1,0,0];let e1:Fin 3 → L := ![0,1,0];let e2:Fin 3 → L := ![0,0,1];obtain ⟨t0,ht0⟩:=heig e0;obtain ⟨t1,ht1⟩:=heig e1;obtain ⟨t2,ht2⟩:=heig e2;obtain ⟨t01,ht01⟩:=heig (e0+e1);obtain ⟨t02,ht02⟩:=heig (e0+e2)
    have h01:t0=t1:=by
      rw [mulVec_add,ht0,ht1] at ht01;have h0:=congrFun ht01 0;have h1:=congrFun ht01 1;simp [e0,e1] at h0 h1;exact h0.trans h1.symm
    have h02:t0=t2:=by
      rw [mulVec_add,ht0,ht2] at ht02;have h0:=congrFun ht02 0;have h2:=congrFun ht02 2;simp [e0,e2] at h0 h2;exact h0.trans h2.symm
    have hAsc:A=t0•1:=by
      ext i j;fin_cases i <;> fin_cases j
      · simpa [e0,mulVec,dotProduct,fs3] using congrFun ht0 0
      · simpa [e1,← h01,mulVec,dotProduct,fs3] using congrFun ht1 0
      · simpa [e2,← h02,mulVec,dotProduct,fs3] using congrFun ht2 0
      · simpa [e0,mulVec,dotProduct,fs3] using congrFun ht0 1
      · simpa [e1,← h01,mulVec,dotProduct,fs3] using congrFun ht1 1
      · simpa [e2,← h02,mulVec,dotProduct,fs3] using congrFun ht2 1
      · simpa [e0,mulVec,dotProduct,fs3] using congrFun ht0 2
      · simpa [e1,← h01,mulVec,dotProduct,fs3] using congrFun ht1 2
      · simpa [e2,← h02,mulVec,dotProduct,fs3] using congrFun ht2 2
    have h0:(-t0)•(1:Matrix (Fin 3) (Fin 3) L)+(1:L)•A+(0:L)•A ^ 2=0:=by
      rw [hAsc];ext i j;simp
    exact one_ne_zero (hind _ _ _ h0).2.1
  obtain ⟨v1,hv1_ind⟩:=hex_v1;obtain ⟨x0,y0,z0,hne0,hrel0⟩:=hdep v1
  have hz0:z0≠0:=by
    intro h0;rw [h0,zero_smul,add_zero] at hrel0
    obtain ⟨hx,hy⟩:=hv1_ind x0 y0 hrel0
    rcases hne0 with h | h | h <;> exact h (by assumption)
  let r:L := -(y0 / z0);let s:L := -(x0 / z0);let P2:Matrix (Fin 3) (Fin 3) L:=A ^ 2 - r•A - s•1
  have hP2v1:P2 *ᵥ v1=0:=by
    dsimp [P2,r,s];rw [Matrix.sub_mulVec,Matrix.sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec]
    ext i
    have hi:=congrFun hrel0 i;simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi ⊢
    field_simp [hz0];linear_combination hi
  have hP2ne:P2≠0:=by
    intro h0
    have h1:(-s)•(1:Matrix (Fin 3) (Fin 3) L)+(-r)•A+(1:L)•A ^ 2=P2:=by
      dsimp [P2];ext i j;simp;ring
    rw [h0] at h1;exact one_ne_zero (hind _ _ _ h1).2.2
  have hex_v2:∃ v2:Fin 3 → L,P2 *ᵥ v2≠0:=by
    by_contra h;push Not at h
    apply hP2ne;ext i j
    have:=congrFun (h (Pi.single j 1)) i
    simpa [mulVec,dotProduct,Pi.single_apply] using this
  obtain ⟨v2,hv2ne⟩:=hex_v2
  have hbas:LinearIndependent L ![v1,A *ᵥ v1,v2]:=by
    rw [Fintype.linearIndependent_iff];intro cs hsum;rw [fs3] at hsum;simp only [cons_val_zero,cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,head_cons] at hsum
    have hP2A:P2*A=A*P2:=by
      dsimp [P2];simp only [sub_mul,mul_sub,smul_mul_assoc,Matrix.mul_smul,one_mul,mul_one,← pow_succ,← pow_succ']
    have hP2Av1:P2 *ᵥ (A *ᵥ v1)=0:=by
      rw [mulVec_mulVec,hP2A,← mulVec_mulVec,hP2v1,mulVec_zero]
    have h2:=congrArg (P2 *ᵥ ·) hsum;simp only [mulVec_add,mulVec_smul,hP2v1,hP2Av1,smul_zero,zero_add,mulVec_zero] at h2;have hc2:cs 2=0:=(smul_eq_zero.mp h2).resolve_right hv2ne;rw [hc2,zero_smul,add_zero] at hsum
    obtain ⟨hc0,hc1⟩:=hv1_ind (cs 0) (cs 1) hsum
    intro i;fin_cases i <;> assumption
  let B:=Module.Basis.mk hbas (by
    rw [top_le_iff]
    exact Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hbas,Fintype.card_fin,Module.finrank_pi,Fintype.card_fin]))
  let c0:=B.repr (A *ᵥ v2) 0;let c1:=B.repr (A *ᵥ v2) 1;let t:=B.repr (A *ᵥ v2) 2
  have hAv2:A *ᵥ v2=c0•v1+c1•(A *ᵥ v1)+t•v2:=by
    have h:=B.sum_repr (A *ᵥ v2);rw [fs3] at h
    simpa [B,c0,c1,t] using h.symm
  have hP2A:P2*A=A*P2:=by
    dsimp [P2];simp only [sub_mul,mul_sub,smul_mul_assoc,Matrix.mul_smul,one_mul,mul_one,← pow_succ,← pow_succ']
  have hP2Av1:P2 *ᵥ (A *ᵥ v1)=0:=by rw [mulVec_mulVec,hP2A,← mulVec_mulVec,hP2v1,mulVec_zero]
  have hkill_w2:(A - t•1) *ᵥ (P2 *ᵥ v2)=0:=by
    have h1:P2 *ᵥ (A *ᵥ v2 - t•v2)=0:=by
      have:A *ᵥ v2 - t•v2=c0•v1+c1•(A *ᵥ v1):=by rw [hAv2];abel
      rw [this,mulVec_add,mulVec_smul,mulVec_smul,hP2v1,hP2Av1,smul_zero,smul_zero,add_zero]
    rw [mulVec_mulVec]
    have hc:(A - t•1)*P2=P2*(A - t•1):=by
      rw [sub_mul,← hP2A,smul_mul_assoc,one_mul,mul_sub,Matrix.mul_smul,mul_one]
    rw [hc,← mulVec_mulVec]
    simpa [Matrix.sub_mulVec,smul_mulVec,one_mulVec] using h1
  have hpt:L:=t ^ 2 - r*t - s
  by_cases hpt0:t ^ 2 - r*t - s≠0
  ·
    let w2:=P2 *ᵥ v2
    have hAw2:A *ᵥ w2=t•w2:=by
      have:=hkill_w2;rw [Matrix.sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at this;exact this
    have hA2w2:A ^ 2 *ᵥ w2=t ^ 2•w2:=by
      rw [sq,← mulVec_mulVec,hAw2,mulVec_smul,hAw2,smul_smul,sq]
    have hP2w2:P2 *ᵥ w2=(t ^ 2 - r*t - s)•w2:=by
      dsimp [P2];rw [Matrix.sub_mulVec,Matrix.sub_mulVec,smul_mulVec,smul_mulVec,
        one_mulVec,hA2w2,hAw2,smul_smul]
      ext i;simp;ring
    obtain ⟨x,y,z,hne,hsum⟩:=hdep (v1+w2)
    have hAw2':(x•(1:Matrix (Fin 3) (Fin 3) L)+y•A+z•A ^ 2) *ᵥ (v1+w2)=0:=by
      simpa [Matrix.add_mulVec,smul_mulVec,one_mulVec] using hsum
    have hP2_apply:=congrArg (P2 *ᵥ ·) hAw2'
    have hP2_comm:P2*(x•(1:Matrix (Fin 3) (Fin 3) L)+y•A+z•A ^ 2) =
        (x•1+y•A+z•A ^ 2)*P2:=by
      have hP2A2:P2*A ^ 2=A ^ 2*P2:=by rw [sq,← ma,hP2A,ma,hP2A,← ma]
      simp only [mul_add,add_mul,Matrix.mul_smul,smul_mul_assoc,mul_one,one_mul,hP2A,hP2A2]
    rw [mulVec_mulVec,hP2_comm,← mulVec_mulVec,mulVec_add,hP2v1,zero_add,hP2w2,
      mulVec_smul,Matrix.add_mulVec,Matrix.add_mulVec,smul_mulVec,smul_mulVec,
      smul_mulVec,one_mulVec,hAw2,hA2w2,mulVec_zero] at hP2_apply
    have hqt:x+y * t+z * t ^ 2=0:=by
      have h1:((t ^ 2 - r*t - s)*(x+y * t+z * t ^ 2))•w2=0:=by
        rw [← hP2_apply];ext i;simp;ring
      exact (mul_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hv2ne)).resolve_left hpt0
    have hAt:=congrArg ((A - t•1) *ᵥ ·) hAw2';rw [mulVec_mulVec] at hAt
    have hQ_w2:(x•(1:Matrix (Fin 3) (Fin 3) L)+y•A+z•A ^ 2) *ᵥ w2=0:=by
      rw [Matrix.add_mulVec,Matrix.add_mulVec,smul_mulVec,smul_mulVec,smul_mulVec,
        one_mulVec,hAw2,hA2w2]
      ext i;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      linear_combination w2 i*hqt
    rw [mulVec_add,hQ_w2,add_zero] at hAw2'
    have hA2v1:A ^ 2 *ᵥ v1=r•(A *ᵥ v1)+s•v1:=by
      have:=hP2v1;dsimp [P2] at this
      rw [Matrix.sub_mulVec,Matrix.sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec] at this
      ext i;have hi:=congrFun this i;simp at hi ⊢;linear_combination hi
    rw [Matrix.add_mulVec,Matrix.add_mulVec,smul_mulVec,smul_mulVec,smul_mulVec,
      one_mulVec,hA2v1] at hAw2'
    have hlin:(x+z * s)•v1+(y+z * r)•(A *ᵥ v1)=0:=by
      rw [← hAw2'];ext i;simp;ring
    obtain ⟨hx_rel,hy_rel⟩:=hv1_ind _ _ hlin
    have hz0':z=0:=by
      have:z*(t ^ 2 - r*t - s)=0:=by linear_combination hqt - hx_rel - t*hy_rel
      exact (mul_eq_zero.mp this).resolve_right hpt0
    have hy0':y=0:=by linear_combination hy_rel - r*hz0'
    have hx0':x=0:=by linear_combination hx_rel - s*hz0'
    rcases hne with h | h | h <;> exact h (by assumption)
  ·
    push Not at hpt0
    let t':L:=r - t
    have hseq:s = -(t*t'):=by dsimp [t'];linear_combination -hpt0
    have hquad:∀ a1 a2:L,(A - a1•(1:Matrix (Fin 3) (Fin 3) L))*(A - a2•1) =
        (a1*a2)•1+(-(a1+a2))•A+(1:L)•A ^ 2:=fun a1 a2 => by
      rw [sub_mul,mul_sub,mul_sub,← sq,smul_mul_assoc,Matrix.mul_smul,smul_mul_assoc,
        Matrix.mul_smul,one_mul,mul_one,smul_smul];ext i j;simp;ring
    have hP2fac:P2=(A - t•1)*(A - t'•1):=by
      dsimp [P2];rw [hquad]
      ext i j;simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,hseq,t'];ring
    by_cases htt':t=t'
    ·
      let N:=A - t•(1:Matrix (Fin 3) (Fin 3) L)
      have hN2v2:N ^ 2 *ᵥ v2≠0:=by rwa [sq,show N*N=P2 by rw [hP2fac,← htt']]
      have hN3v2:N ^ 3 *ᵥ v2=0:=by
        rw [pow_succ',sq,show N*N=P2 by rw [hP2fac,← htt'],← mulVec_mulVec];exact hkill_w2
      obtain ⟨x,y,z,hne,hsum⟩:=hdep v2;let x':=x+y * t+z * t ^ 2;let y':=y+2 * z*t;let z':=z
      have hsum':x'•v2+y'•(N *ᵥ v2)+z'•(N ^ 2 *ᵥ v2)=0:=by
        have hN2:N ^ 2=(t*t)•1+(-(t+t))•A+(1:L)•A ^ 2:=by rw [sq];exact hquad t t
        rw [← hsum,hN2];dsimp [N,x',y',z'];simp only [Matrix.add_mulVec,Matrix.sub_mulVec,smul_mulVec,one_mulVec]
        ext i;simp;ring
      have hN4v2:N ^ 2 *ᵥ (N ^ 2 *ᵥ v2)=0:=by
        rw [mulVec_mulVec,show N ^ 2*N ^ 2=N*N ^ 3 by rw [← pow_add,← pow_succ'],← mulVec_mulVec,
          hN3v2,mulVec_zero]
      have hx':x'=0:=by
        have h1:=congrArg (N ^ 2 *ᵥ ·) hsum';simp only [mulVec_add,mulVec_smul,mulVec_zero,hN4v2,smul_zero,add_zero] at h1
        rw [mulVec_mulVec,show N ^ 2*N=N ^ 3 from (pow_succ N 2).symm,hN3v2,smul_zero,add_zero] at h1
        exact (smul_eq_zero.mp h1).resolve_right hN2v2
      rw [hx',zero_smul,zero_add] at hsum'
      have hy':y'=0:=by
        have h1:=congrArg (N *ᵥ ·) hsum'
        simp only [mulVec_add,mulVec_smul,mulVec_zero,mulVec_mulVec,← sq,
          show N*N ^ 2=N ^ 3 from (pow_succ' N 2).symm,hN3v2,smul_zero,add_zero] at h1
        exact (smul_eq_zero.mp h1).resolve_right hN2v2
      rw [hy',zero_smul,zero_add] at hsum';have hz':z'=0:=(smul_eq_zero.mp hsum').resolve_right hN2v2;have hz0':z=0:=hz'
      have hy0':y=0:=by dsimp [y'] at hy';linear_combination hy' - 2*t * hz0'
      have hx0':x=0:=by dsimp [x'] at hx';linear_combination hx' - t*hy0' - t ^ 2*hz0'
      rcases hne with h | h | h <;> exact h (by assumption)
    ·
      let w1:=(A - t•1) *ᵥ v1;let w2:=(A - t'•1) *ᵥ v2
      have hw1ne:w1≠0:=by
        intro h0;dsimp [w1] at h0
        rw [Matrix.sub_mulVec,smul_mulVec,one_mulVec] at h0
        have:=hv1_ind (-t) 1 (by rw [← h0];ext i;simp;ring)
        exact one_ne_zero this.2
      have hAw1:A *ᵥ w1=t'•w1:=by
        have h0:(A - t'•1) *ᵥ w1=0:=by
          dsimp [w1];rw [mulVec_mulVec]
          have hc:(A - t'•1)*(A - t•1)=P2:=by
            rw [hP2fac,hquad,hquad];ext i j;simp;ring
          rw [hc];exact hP2v1
        rw [Matrix.sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at h0;exact h0
      have hN_w2:(A - t•1) *ᵥ w2=P2 *ᵥ v2:=by dsimp [w2];rw [mulVec_mulVec,← hP2fac]
      have hN2_w2:(A - t•1) ^ 2 *ᵥ w2=0:=by
        rw [sq,← mulVec_mulVec,hN_w2];exact hkill_w2
      obtain ⟨x,y,z,hne,hsum⟩:=hdep (w1+w2);let x':=x+y * t+z * t ^ 2;let y':=y+2 * z*t;let z':=z;let N:=A - t•(1:Matrix (Fin 3) (Fin 3) L)
      have hsum':(x'•(1:Matrix (Fin 3) (Fin 3) L)+y'•N+z'•N ^ 2) *ᵥ (w1+w2)=0:=by
        have hN2:N ^ 2=(t*t)•1+(-(t+t))•A+(1:L)•A ^ 2:=by rw [sq];exact hquad t t
        have hmat:x'•(1:Matrix (Fin 3) (Fin 3) L)+y'•N+z'•N ^ 2=x•1+y•A+z•A ^ 2:=by
          rw [hN2];dsimp [N,x',y',z'];ext i j;simp;ring
        rw [hmat];simpa [Matrix.add_mulVec,smul_mulVec,one_mulVec] using hsum
      have hNw1:N *ᵥ w1=(t' - t)•w1:=by
        dsimp [N];rw [Matrix.sub_mulVec,smul_mulVec,one_mulVec,hAw1,← sub_smul]
      have hN2w1:N ^ 2 *ᵥ w1=(t' - t) ^ 2•w1:=by
        rw [sq,← mulVec_mulVec,hNw1,mulVec_smul,hNw1,smul_smul,sq]
      have h1:=congrArg (N ^ 2 *ᵥ ·) hsum';rw [mulVec_mulVec] at h1
      have hN2_comm:N ^ 2*(x'•(1:Matrix (Fin 3) (Fin 3) L)+y'•N+z'•N ^ 2) =
          (x'•1+y'•N+z'•N ^ 2)*N ^ 2:=by
        simp only [mul_add,add_mul,Matrix.mul_smul,smul_mul_assoc,mul_one,one_mul,← pow_succ,← pow_succ']
      rw [hN2_comm,← mulVec_mulVec,mulVec_add,hN2_w2,add_zero,hN2w1,mulVec_smul,
        Matrix.add_mulVec,Matrix.add_mulVec,smul_mulVec,smul_mulVec,smul_mulVec,
        one_mulVec,hNw1,hN2w1,mulVec_zero] at h1
      have hpoly_t':x'+y'*(t' - t)+z'*(t' - t) ^ 2=0:=by
        have h1':((t' - t) ^ 2*(x'+y'*(t' - t)+z'*(t' - t) ^ 2))•w1=0:=by
          rw [← h1];ext i;simp;ring
        exact (mul_eq_zero.mp ((smul_eq_zero.mp h1').resolve_right hw1ne)).resolve_left
          (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm htt')))
      have hQw1:(x'•(1:Matrix (Fin 3) (Fin 3) L)+y'•N+z'•N ^ 2) *ᵥ w1=0:=by
        rw [Matrix.add_mulVec,Matrix.add_mulVec,smul_mulVec,smul_mulVec,smul_mulVec,
          one_mulVec,hNw1,hN2w1]
        ext i;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply];linear_combination w1 i*hpoly_t'
      rw [mulVec_add,hQw1,zero_add] at hsum'
      rw [Matrix.add_mulVec,Matrix.add_mulVec,smul_mulVec,smul_mulVec,smul_mulVec,
        one_mulVec,hN2_w2,smul_zero,add_zero] at hsum'
      have hx':x'=0:=by
        have h2:=congrArg (N *ᵥ ·) hsum'
        have hN2':N *ᵥ (N *ᵥ w2)=0:=by rw [mulVec_mulVec,← sq];exact hN2_w2
        rw [mulVec_add,mulVec_smul,mulVec_smul,hN2',
          smul_zero,add_zero,hN_w2,mulVec_zero] at h2
        exact (smul_eq_zero.mp h2).resolve_right hv2ne
      rw [hx',zero_smul,zero_add,hN_w2] at hsum';have hy':y'=0:=(smul_eq_zero.mp hsum').resolve_right hv2ne
      have hz':z'=0:=by
        rw [hx',hy',zero_mul,add_zero,zero_add] at hpoly_t';exact (mul_eq_zero.mp hpoly_t').resolve_right (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm htt')))
      have hz0':z=0:=hz'
      have hy0':y=0:=by dsimp [y'] at hy';linear_combination hy' - 2*t * hz0'
      have hx0':x=0:=by dsimp [x'] at hx';linear_combination hx' - t*hy0' - t ^ 2*hz0'
      rcases hne with h | h | h <;> exact h (by assumption)
set_option maxHeartbeats 800000 in
lemma L2 (S:Subalgebra K (M3 K))
    (hdim:Module.finrank K S ≤ 2) :
    ∃ X Y:M3 K,
      (∀ B∈S,X*B=B*X)∧(∀ B∈S,Y*B=B*Y)∧X*Y≠Y*X:=by
  by_cases hsc:∀ B∈S,∃ c:K,B=c•1
  · refine ⟨E12 K,E23 K,?_,?_,?_⟩
    · intro B hB;obtain ⟨c,rfl⟩:=hsc B hB;simp [Matrix.mul_smul,smul_mul_assoc]
    · intro B hB;obtain ⟨c,rfl⟩:=hsc B hB;simp [Matrix.mul_smul,smul_mul_assoc]
    · intro h0;have:=congrFun (congrFun h0 0) 2;simp [E12,E23,mul_apply,fs3] at this
  · push Not at hsc
    obtain ⟨A,hAS,hAnsc⟩:=hsc
    have h1A_ind:LinearIndependent K ![((⟨1,S.one_mem⟩:S)),(⟨A,hAS⟩:S)]:=by
      rw [Fintype.linearIndependent_iff];intro cs hsum;rw [Fin.sum_univ_two] at hsum
      have hval:cs 0•(1:M3 K)+cs 1•A=0:=by
        have:=congrArg Subtype.val hsum;simpa using this
      by_cases hc1:cs 1=0
      · rw [hc1,zero_smul,add_zero] at hval
        have hc0:cs 0=0:=by simpa using congrFun (congrFun hval 0) 0
        intro i;fin_cases i <;> assumption
      · exfalso;apply hAnsc (-(cs 0 / cs 1))
        have h1:=congrArg ((cs 1)⁻¹•·) hval;rw [smul_add,smul_smul,smul_smul,inv_mul_cancel₀ hc1,one_smul,smul_zero] at h1
        rw [eq_neg_of_add_eq_zero_right h1];ext i j
        simp only [Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv];ring
    have hspan:Submodule.span K (Set.range ![((⟨1,S.one_mem⟩:S)),(⟨A,hAS⟩:S)]) = ⊤ := by
      have hdim2:Module.finrank K S=2:=by
        have hge:=h1A_ind.fintype_card_le_finrank;rw [Fintype.card_fin] at hge;omega
      exact Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card h1A_ind,Fintype.card_fin,hdim2])
    have hmem_span:∀ B∈S,∃ x y:K,B=x•1+y•A:=by
      intro B hB
      have h1:(⟨B,hB⟩:S)∈Submodule.span K (Set.range ![((⟨1,S.one_mem⟩:S)),(⟨A,hAS⟩:S)]):=by rw [hspan];trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at h1;obtain ⟨cs,hcs⟩:=h1
      refine ⟨cs 0,cs 1,?_⟩
      have hv:=congrArg Subtype.val hcs;rw [AddSubmonoidClass.coe_finsetSum,Fin.sum_univ_two] at hv
      simpa using hv.symm
    obtain ⟨s,r,hA2⟩:=hmem_span (A ^ 2) (pow_mem hAS 2)
    have hex_root:∃ lam:K,lam ^ 2 - r*lam - s=0:=by
      by_contra hno;push Not at hno
      let e0:Fin 3 → K := ![1,0,0]
      have hlin_inv:∀ (u w:K),(u≠0∨w≠0) → ∃ M:M3 K,M*(u•1+w•A)=1:=by
        intro u w hne
        by_cases hw:w=0
        · have hu:u≠0:=hne.resolve_right (not_not.mpr hw)
          exact ⟨u⁻¹•1,by rw [hw,zero_smul,add_zero,smul_mul_assoc,Matrix.mul_smul,mul_one,smul_smul,inv_mul_cancel₀ hu,one_smul]⟩
        · let t := -(u / w)
          have ht:t ^ 2 - r*t - s≠0:=hno t
          have hprod:(A+(t - r)•1)*(u•1+w•A)=(w*(-(t ^ 2 - r*t - s)))•1:=by
            have hueq:u = -w*t:=by dsimp [t];field_simp [hw]
            rw [add_mul,mul_add,mul_add,smul_mul_assoc,Matrix.mul_smul,Matrix.mul_smul,smul_mul_assoc,
              one_mul,mul_one,← sq,hA2,smul_smul]
            ext i j;simp [hueq];ring
          refine ⟨(w*(-(t ^ 2 - r*t - s)))⁻¹•(A+(t - r)•1),?_⟩
          rw [smul_mul_assoc,hprod,smul_smul,inv_mul_cancel₀ (mul_ne_zero hw (neg_ne_zero.mpr ht)),one_smul]
      have h2d:∀ v:Fin 3 → K,v≠0 → ∀ u w:K,u•v+w•(A *ᵥ v)=0 → u=0∧w=0:=by
        intro v hv0 u w h0
        by_contra hne;push Not at hne
        have hor:u≠0∨w≠0:=by by_cases hu:u=0;exact Or.inr (hne hu);exact Or.inl hu
        obtain ⟨M,hM⟩:=hlin_inv u w hor
        have h1:(u•(1:M3 K)+w•A) *ᵥ v=0:=by
          simpa [Matrix.add_mulVec,smul_mulVec,one_mulVec] using h0
        have h2:=congrArg (M *ᵥ ·) h1;rw [mulVec_mulVec,hM,one_mulVec,mulVec_zero] at h2;exact hv0 h2
      let W0:Submodule K (Fin 3 → K):=Submodule.span K {e0,A *ᵥ e0}
      have hW0_dim:Module.finrank K W0=2:=by
        have hli:LinearIndependent K ![e0,A *ᵥ e0]:=by
          rw [Fintype.linearIndependent_iff];intro cs hs;rw [Fin.sum_univ_two] at hs
          obtain ⟨h0,h1⟩:=h2d e0 (by intro h;exact one_ne_zero (congrFun h 0)) (cs 0) (cs 1) (by simpa using hs)
          intro i;fin_cases i
          · exact h0
          · exact h1
        have hsp:W0=Submodule.span K (Set.range ![e0,A *ᵥ e0]):=by
          dsimp [W0];congr 1;ext x;simp [Fin.exists_fin_two,eq_comm];tauto
        rw [hsp,finrank_span_eq_card hli,Fintype.card_fin]
      have hW0_ne_top:W0≠⊤ := by
        intro htop;have:=congrArg (fun M:Submodule K (Fin 3 → K) => Module.finrank K M) htop
        rw [hW0_dim,finrank_top,Module.finrank_pi,Fintype.card_fin] at this;omega
      obtain ⟨v1,hv1_not⟩:∃ v1:Fin 3 → K,v1∉W0:=by
        by_contra h;push Not at h;exact hW0_ne_top (Submodule.eq_top_iff'.mpr h)
      have hv1ne:v1≠0:=fun h0 => hv1_not (h0 ▸ W0.zero_mem)
      let W1:Submodule K (Fin 3 → K):=Submodule.span K {v1,A *ᵥ v1}
      have hW1_dim:Module.finrank K W1=2:=by
        have hli:LinearIndependent K ![v1,A *ᵥ v1]:=by
          rw [Fintype.linearIndependent_iff];intro cs hs;rw [Fin.sum_univ_two] at hs
          obtain ⟨h0,h1⟩:=h2d v1 hv1ne (cs 0) (cs 1) (by simpa using hs)
          intro i;fin_cases i
          · exact h0
          · exact h1
        have hsp:W1=Submodule.span K (Set.range ![v1,A *ᵥ v1]):=by
          dsimp [W1];congr 1;ext x;simp [Fin.exists_fin_two,eq_comm];tauto
        rw [hsp,finrank_span_eq_card hli,Fintype.card_fin]
      have hinf_pos:0 < Module.finrank K (W0 ⊓ W1:Submodule K (Fin 3 → K)):=by
        have h1:=Submodule.finrank_sup_add_finrank_inf_eq W0 W1
        have h2:Module.finrank K (W0 ⊔ W1:Submodule K (Fin 3 → K)) ≤ 3:=by
          have:=Submodule.finrank_le (W0 ⊔ W1);simpa [Module.finrank_pi,Fintype.card_fin] using this
        omega
      obtain ⟨v2,hv2_mem,hv2_ne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot (p:=W0 ⊓ W1) (by
        intro hbot;rw [hbot,finrank_bot] at hinf_pos;omega)
      have hv2_W0:v2∈W0:=hv2_mem.1;have hv2_W1:v2∈W1:=hv2_mem.2
      rw [show W1=Submodule.span K (Set.range ![v1,A *ᵥ v1]) by dsimp [W1];congr 1;ext x;simp [Fin.exists_fin_two,eq_comm];tauto,
        Submodule.mem_span_range_iff_exists_fun] at hv2_W1
      obtain ⟨cs,hcs⟩:=hv2_W1;rw [Fin.sum_univ_two] at hcs
      have hv2_eq:(cs 0•(1:M3 K)+cs 1•A) *ᵥ v1=v2:=by
        simpa [Matrix.add_mulVec,smul_mulVec,one_mulVec] using hcs
      have hcs_ne:cs 0≠0∨cs 1≠0:=by
        by_contra h;push Not at h;apply hv2_ne;rw [← hv2_eq,h.1,h.2];simp
      obtain ⟨M,hM⟩:=hlin_inv (cs 0) (cs 1) hcs_ne
      have hW0_A:∀ w∈W0,A *ᵥ w∈W0:=by
        intro w hw
        rw [show W0=Submodule.span K (Set.range ![e0,A *ᵥ e0]) by dsimp [W0];congr 1;ext x;simp [Fin.exists_fin_two,eq_comm];tauto,
          Submodule.mem_span_range_iff_exists_fun] at hw
        obtain ⟨ds,hds⟩:=hw;rw [Fin.sum_univ_two] at hds;rw [← hds];simp only [cons_val_zero,cons_val_one,head_cons,mulVec_add,mulVec_smul];rw [mulVec_mulVec,← sq,hA2,Matrix.add_mulVec,smul_mulVec,smul_mulVec,one_mulVec]
        exact W0.add_mem (W0.smul_mem _ (Submodule.subset_span (Or.inr rfl)))
          (W0.smul_mem _ (W0.add_mem (W0.smul_mem _ (Submodule.subset_span (Or.inl rfl)))
            (W0.smul_mem _ (Submodule.subset_span (Or.inr rfl)))))
      have hv1_in:v1∈W0:=by
        by_cases hcs1:cs 1=0
        · have hcs0:cs 0≠0:=hcs_ne.resolve_right (not_not.mpr hcs1)
          rw [hcs1,zero_smul,add_zero,smul_mulVec,one_mulVec] at hv2_eq
          have:v1=(cs 0)⁻¹•v2:=by rw [← hv2_eq,smul_smul,inv_mul_cancel₀ hcs0,one_smul]
          rw [this];exact W0.smul_mem _ hv2_W0
        · let t := -(cs 0 / cs 1)
          have ht:t ^ 2 - r*t - s≠0:=hno t
          have hprod:(A+(t - r)•1) *ᵥ v2=(cs 1*(-(t ^ 2 - r*t - s)))•v1:=by
            rw [← hv2_eq,mulVec_mulVec]
            have hmat:(A+(t - r)•1)*(cs 0•1+cs 1•A)=(cs 1*(-(t ^ 2 - r*t - s)))•1:=by
              have h0eq:cs 0 = -cs 1*t:=by dsimp [t];field_simp [hcs1]
              rw [add_mul,mul_add,mul_add,smul_mul_assoc,Matrix.mul_smul,Matrix.mul_smul,smul_mul_assoc,
                one_mul,mul_one,← sq,hA2,smul_smul]
              ext i j;simp [h0eq];ring
            rw [hmat,smul_mulVec,one_mulVec]
          have hne0:cs 1*(-(t ^ 2 - r*t - s))≠0:=mul_ne_zero hcs1 (neg_ne_zero.mpr ht)
          have hv1eq:v1=(cs 1*(-(t ^ 2 - r*t - s)))⁻¹•(A *ᵥ v2+(t - r)•v2):=by
            have hlin:A *ᵥ v2+(t - r)•v2=(A+(t - r)•1) *ᵥ v2:=by
              rw [Matrix.add_mulVec,smul_mulVec,one_mulVec]
            rw [hlin,hprod,smul_smul,inv_mul_cancel₀ hne0,one_smul]
          rw [hv1eq];exact W0.smul_mem _ (W0.add_mem (hW0_A v2 hv2_W0) (W0.smul_mem _ hv2_W0))
      exact hv1_not hv1_in
    obtain ⟨lam1,hlam1⟩:=hex_root;let lam2:K:=r - lam1
    have hAfac:(A - lam1•(1:M3 K))*(A - lam2•1)=0:=by
      have hseq:s = -(lam1*lam2):=by dsimp [lam2];linear_combination -hlam1
      rw [L76,hA2];ext i j;simp [hseq,lam2];ring
    have hfrom_A:∀ X Y:M3 K,X*A=A*X → Y*A=A*Y → X*Y≠Y*X →
        ∃ X Y:M3 K,(∀ B∈S,X*B=B*X)∧(∀ B∈S,Y*B=B*Y)∧X*Y≠Y*X:=by
      intro X Y hXA hYA hXY
      refine ⟨X,Y,fun B hB => ?_,fun B hB => ?_,hXY⟩
      · obtain ⟨x,y,rfl⟩:=hmem_span B hB
        rw [mul_add,add_mul,Matrix.mul_smul,Matrix.mul_smul,smul_mul_assoc,smul_mul_assoc,mul_one,one_mul,hXA]
      · obtain ⟨x,y,rfl⟩:=hmem_span B hB
        rw [mul_add,add_mul,Matrix.mul_smul,Matrix.mul_smul,smul_mul_assoc,smul_mul_assoc,mul_one,one_mul,hYA]
    by_cases h12:lam1=lam2
    ·
      let N:=A - lam1•(1:M3 K)
      have hNne:N≠0:=fun h0 => hAnsc lam1 (sub_eq_zero.mp h0)
      have hN2:N ^ 2=0:=by rw [sq];simpa [N,← h12] using hAfac
      have hex_v2:∃ v2:Fin 3 → K,N *ᵥ v2≠0:=by
        by_contra h;push Not at h;apply hNne;ext i j
        simpa [mulVec,dotProduct,Pi.single_apply] using congrFun (h (Pi.single j 1)) i
      obtain ⟨v2,hv2ne⟩:=hex_v2;let v0:=N *ᵥ v2
      have hNv0:N *ᵥ v0=0:=by dsimp [v0];rw [mulVec_mulVec,← sq,hN2,zero_mulVec]
      let fN:(Fin 3 → K) →ₗ[K] (Fin 3 → K):=Matrix.toLin' N
      have hker_dim:2 ≤ Module.finrank K (LinearMap.ker fN):=by
        have hrg_le:LinearMap.range fN ≤ LinearMap.ker fN:=by
          rintro _ ⟨w,rfl⟩;rw [LinearMap.mem_ker];change N *ᵥ (N *ᵥ w)=0;rw [mulVec_mulVec,← sq,hN2,zero_mulVec]
        have h1:=LinearMap.finrank_range_add_finrank_ker fN;have h2:=Submodule.finrank_mono hrg_le;rw [Module.finrank_pi,Fintype.card_fin] at h1;omega
      have hex_v1:∃ v1:Fin 3 → K,N *ᵥ v1=0∧∀ c:K,v1≠c•v0:=by
        by_contra h;push Not at h
        have hle1:LinearMap.ker fN ≤ Submodule.span K {v0} := by
          intro w hw;obtain ⟨c,rfl⟩:=h w hw;exact Submodule.mem_span_singleton.mpr ⟨c,rfl⟩
        have hsp1:Module.finrank K (Submodule.span K ({v0} : Set (Fin 3 → K))) ≤ 1 :=
          le_trans (finrank_span_le_card _) (by simp)
        have:=le_trans hker_dim (le_trans (Submodule.finrank_mono hle1) hsp1)
        omega
      obtain ⟨v1,hNv1,hv1_ind⟩:=hex_v1
      have hli:LinearIndependent K ![v0,v1,v2]:=by
        rw [Fintype.linearIndependent_iff];intro cs hs;rw [fs3] at hs;simp only [cons_val_zero,cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,head_cons] at hs;have hN:=congrArg (N *ᵥ ·) hs
        simp only [mulVec_add,mulVec_smul,hNv0,hNv1,smul_zero,zero_add,mulVec_zero] at hN;have hc2:cs 2=0:=(smul_eq_zero.mp hN).resolve_right hv2ne;rw [hc2,zero_smul,add_zero] at hs
        have hc1:cs 1=0:=by
          by_contra hc1ne;apply hv1_ind (-(cs 0 / cs 1))
          have h1:=congrArg ((cs 1)⁻¹•·) hs;rw [smul_add,smul_smul,smul_smul,inv_mul_cancel₀ hc1ne,one_smul,smul_zero] at h1
          rw [eq_neg_of_add_eq_zero_right h1];ext i
          simp only [Pi.neg_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv];ring
        rw [hc1,zero_smul,add_zero] at hs;have hc0:cs 0=0:=(smul_eq_zero.mp hs).resolve_right hv2ne
        intro i;fin_cases i <;> assumption
      let Pmat:M3 K:=Matrix.of fun i j => (![v0,v1,v2] j) i
      let P:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero Pmat (L3 _ hli)
      have hPN:N*Pmat=Pmat*E13 K:=by
        ext i j;fin_cases j
        · simpa [Pmat,E13,mul_apply,mulVec,dotProduct,fs3] using congrFun hNv0 i
        · simpa [Pmat,E13,mul_apply,mulVec,dotProduct,fs3] using congrFun hNv1 i
        · have:(N *ᵥ v2) i=v0 i:=rfl
          simpa [Pmat,E13,mul_apply,mulVec,dotProduct,fs3] using this
      have hA_eq:A=Pmat*(lam1•1+E13 K)*((P⁻¹ : GL (Fin 3) K):M3 K):=by
        have h1:A*Pmat=Pmat*(lam1•1+E13 K):=by
          have:A=lam1•1+N:=by dsimp [N];abel
          rw [this,add_mul,mul_add,smul_mul_assoc,Matrix.mul_smul,one_mul,mul_one,hPN]
        rw [← h1,ma,show Pmat*((P⁻¹ : GL (Fin 3) K):M3 K)=1 from
          congrArg Units.val (mul_inv_cancel P),mul_one]
      let U:=Pmat*E12 K*((P⁻¹ : GL (Fin 3) K):M3 K);let V:=Pmat*E23 K*((P⁻¹ : GL (Fin 3) K):M3 K);have hPPinv:((P⁻¹ : GL (Fin 3) K):M3 K)*Pmat=1:=congrArg Units.val (inv_mul_cancel P)
      refine hfrom_A U V ?_ ?_ ?_
      · dsimp [U];rw [hA_eq]
        have h12_13:E12 K*(lam1•1+E13 K)=(lam1•1+E13 K)*E12 K:=by
          ext i j;fin_cases i <;> fin_cases j <;> simp [E12,E13,mul_apply,fs3]
        calc Pmat*E12 K * ↑P⁻¹*(Pmat*(lam1•1+E13 K) * ↑P⁻¹)
            = Pmat*E12 K*(↑P⁻¹*Pmat)*(lam1•1+E13 K) * ↑P⁻¹ := by simp only [ma]
          _=Pmat*(E12 K*(lam1•1+E13 K)) * ↑P⁻¹ := by rw [hPPinv,mul_one];simp only [ma]
          _=Pmat*((lam1•1+E13 K)*E12 K) * ↑P⁻¹ := by rw [h12_13]
          _=Pmat*(lam1•1+E13 K)*(↑P⁻¹*Pmat)*E12 K * ↑P⁻¹ := by rw [hPPinv,mul_one];simp only [ma]
          _=Pmat*(lam1•1+E13 K) * ↑P⁻¹*(Pmat*E12 K * ↑P⁻¹):=by simp only [ma]
      · dsimp [V];rw [hA_eq]
        have h23_13:E23 K*(lam1•1+E13 K)=(lam1•1+E13 K)*E23 K:=by
          ext i j;fin_cases i <;> fin_cases j <;> simp [E23,E13,mul_apply,fs3]
        calc Pmat*E23 K * ↑P⁻¹*(Pmat*(lam1•1+E13 K) * ↑P⁻¹)
            = Pmat*E23 K*(↑P⁻¹*Pmat)*(lam1•1+E13 K) * ↑P⁻¹ := by simp only [ma]
          _=Pmat*(E23 K*(lam1•1+E13 K)) * ↑P⁻¹ := by rw [hPPinv,mul_one];simp only [ma]
          _=Pmat*((lam1•1+E13 K)*E23 K) * ↑P⁻¹ := by rw [h23_13]
          _=Pmat*(lam1•1+E13 K)*(↑P⁻¹*Pmat)*E23 K * ↑P⁻¹ := by rw [hPPinv,mul_one];simp only [ma]
          _=Pmat*(lam1•1+E13 K) * ↑P⁻¹*(Pmat*E23 K * ↑P⁻¹):=by simp only [ma]
      · intro h0
        have h1:Pmat*(E12 K*E23 K)*((P⁻¹ : GL (Fin 3) K):M3 K) =
            Pmat*(E23 K*E12 K)*((P⁻¹ : GL (Fin 3) K):M3 K):=by
          have hconj_mul:∀ M₁ M₂:M3 K,
              (Pmat*M₁*((P⁻¹ : GL (Fin 3) K):M3 K)) *
              (Pmat*M₂*((P⁻¹ : GL (Fin 3) K):M3 K)) =
              Pmat*(M₁*M₂)*((P⁻¹ : GL (Fin 3) K):M3 K):=by
            intro M₁ M₂
            calc Pmat*M₁ * ↑P⁻¹*(Pmat*M₂ * ↑P⁻¹)
                = Pmat*M₁*(↑P⁻¹*Pmat)*M₂ * ↑P⁻¹ := by simp only [ma]
              _=Pmat*(M₁*M₂) * ↑P⁻¹ := by rw [hPPinv,mul_one];simp only [ma]
          calc Pmat*(E12 K*E23 K) * ↑P⁻¹=U*V:=(hconj_mul (E12 K) (E23 K)).symm
            _=V*U:=h0
            _=Pmat*(E23 K*E12 K) * ↑P⁻¹ := hconj_mul (E23 K) (E12 K)
        have h2:E12 K*E23 K=E23 K*E12 K:=by
          calc E12 K*E23 K=(((P⁻¹ : GL (Fin 3) K):M3 K)*Pmat)*(E12 K*E23 K) *
                  (((P⁻¹ : GL (Fin 3) K):M3 K)*Pmat):=by rw [hPPinv,one_mul,mul_one]
            _=((P⁻¹ : GL (Fin 3) K):M3 K)*(Pmat*(E12 K*E23 K) *
                  ((P⁻¹ : GL (Fin 3) K):M3 K))*Pmat:=by simp only [ma]
            _=((P⁻¹ : GL (Fin 3) K):M3 K)*(Pmat*(E23 K*E12 K) *
                  ((P⁻¹ : GL (Fin 3) K):M3 K))*Pmat:=by rw [h1]
            _=(((P⁻¹ : GL (Fin 3) K):M3 K)*Pmat)*(E23 K*E12 K) *
                  (((P⁻¹ : GL (Fin 3) K):M3 K)*Pmat):=by simp only [ma]
            _=E23 K*E12 K:=by rw [hPPinv,one_mul,mul_one]
        have:=congrFun (congrFun h2 0) 2;simp [E12,E23,mul_apply,fs3] at this
    ·
      let e1:M3 K:=(lam1 - lam2)⁻¹•(A - lam2•1)
      have he1_id:e1*e1=e1:=by
        have h1:(A - lam2•1)*(A - lam2•1)=(lam1 - lam2)•(A - lam2•1):=by
          have:(A - lam1•1)*(A - lam2•1)=0:=hAfac
          have hsub:A - lam2•1=(A - lam1•1)+(lam1 - lam2)•1:=by ext i j;simp;ring
          conv_lhs => lhs;rw [hsub]
          rw [add_mul,this,zero_add,smul_mul_assoc,one_mul]
        dsimp [e1];rw [smul_mul_assoc,Matrix.mul_smul,h1,smul_smul,smul_smul,mul_assoc,
          inv_mul_cancel₀ (sub_ne_zero.mpr h12),mul_one]
      have he1_ne0:e1≠0:=by
        intro h0;apply hAnsc lam2
        have:=congrArg ((lam1 - lam2)•·) h0
        dsimp [e1] at this;rw [smul_smul,mul_inv_cancel₀ (sub_ne_zero.mpr h12),one_smul,smul_zero] at this;exact sub_eq_zero.mp this
      have he1_ne1:e1≠1:=by
        intro h1;apply hAnsc lam1
        have:=congrArg ((lam1 - lam2)•·) h1
        dsimp [e1] at this;rw [smul_smul,mul_inv_cancel₀ (sub_ne_zero.mpr h12),one_smul] at this
        ext i j;have hij:=congrFun (congrFun this i) j;simp at hij ⊢;linear_combination hij
      let fe1:(Fin 3 → K) →ₗ[K] (Fin 3 → K):=Matrix.toLin' e1;have hsum_dim:=LinearMap.finrank_range_add_finrank_ker fe1;rw [Module.finrank_pi,Fintype.card_fin] at hsum_dim
      have hrg_pos:0 < Module.finrank K (LinearMap.range fe1):=by
        by_contra h0;push Not at h0
        have hbot:LinearMap.range fe1 = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        apply he1_ne0;ext i j;have hmem:fe1 (Pi.single j 1)∈(⊥ : Submodule K (Fin 3 → K)):=hbot ▸ ⟨Pi.single j 1,rfl⟩
        have h0':fe1 (Pi.single j 1)=0:=by simpa using hmem
        simpa [fe1,mulVec,dotProduct,Pi.single_apply] using congrFun h0' i
      have hker_pos:0 < Module.finrank K (LinearMap.ker fe1):=by
        by_contra h0;push Not at h0
        have hbot:LinearMap.ker fe1 = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        apply he1_ne1;ext i j
        have hker:fe1 (e1 *ᵥ Pi.single j 1 - Pi.single j 1)=0:=by
          change e1 *ᵥ (e1 *ᵥ Pi.single j 1 - Pi.single j 1)=0;rw [mulVec_sub,mulVec_mulVec,he1_id,sub_self]
        have hmem:e1 *ᵥ Pi.single j 1 - Pi.single j 1∈(⊥ : Submodule K (Fin 3 → K)):=hbot ▸ hker
        have h0':e1 *ᵥ Pi.single j 1 - Pi.single j 1=0:=by simpa using hmem
        have:=congrFun (sub_eq_zero.mp h0') i
        simpa [mulVec,dotProduct,Matrix.one_apply,Pi.single_apply] using this
      have hdiag2:∀ (μ ν : K) (v0 v1 v2:Fin 3 → K),LinearIndependent K ![v0,v1,v2] →
          A *ᵥ v0 = μ•v0 → A *ᵥ v1 = μ•v1 → A *ᵥ v2 = ν•v2 →
          ∃ X Y:M3 K,(∀ B∈S,X*B=B*X)∧(∀ B∈S,Y*B=B*Y)∧X*Y≠Y*X:=by
        intro μ ν v0 v1 v2 hli h0 h1 h2
        let Pmat:M3 K:=Matrix.of fun i j => (![v0,v1,v2] j) i
        let P:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero Pmat (L3 _ hli);let D:M3 K:=Matrix.diagonal ![μ,μ,ν]
        have hPA:A*Pmat=Pmat*D:=by
          ext i j;fin_cases j
          · simpa [Pmat,D,mul_apply,mulVec,dotProduct,fs3,mul_comm] using congrFun h0 i
          · simpa [Pmat,D,mul_apply,mulVec,dotProduct,fs3,mul_comm] using congrFun h1 i
          · simpa [Pmat,D,mul_apply,mulVec,dotProduct,fs3,mul_comm] using congrFun h2 i
        have hPP:Pmat*((P⁻¹ : GL (Fin 3) K):M3 K)=1:=congrArg Units.val (mul_inv_cancel P);have hPPinv:((P⁻¹ : GL (Fin 3) K):M3 K)*Pmat=1:=congrArg Units.val (inv_mul_cancel P)
        have hAeq:A=Pmat*D * ((P⁻¹ : GL (Fin 3) K):M3 K):=by
          rw [← hPA,ma,hPP,mul_one]
        let E21:M3 K := !![0,0,0;1,0,0;0,0,0];let U:=Pmat*E12 K*((P⁻¹ : GL (Fin 3) K):M3 K);let V:=Pmat*E21*((P⁻¹ : GL (Fin 3) K):M3 K)
        have hconj_mul:∀ M₁ M₂:M3 K,
            (Pmat*M₁*((P⁻¹ : GL (Fin 3) K):M3 K)) *
            (Pmat*M₂*((P⁻¹ : GL (Fin 3) K):M3 K)) =
            Pmat*(M₁*M₂)*((P⁻¹ : GL (Fin 3) K):M3 K):=by
          intro M₁ M₂
          calc Pmat*M₁ * ↑P⁻¹*(Pmat*M₂ * ↑P⁻¹)
              = Pmat*M₁*(↑P⁻¹*Pmat)*M₂ * ↑P⁻¹ := by simp only [ma]
            _=Pmat*(M₁*M₂) * ↑P⁻¹ := by rw [hPPinv,mul_one];simp only [ma]
        refine hfrom_A U V ?_ ?_ ?_
        · dsimp [U];rw [hAeq,hconj_mul,hconj_mul]
          have hc:E12 K*D=D*E12 K:=by
            ext i j;fin_cases i <;> fin_cases j <;> simp [E12,D,mul_apply,fs3]
          rw [hc]
        · dsimp [V];rw [hAeq,hconj_mul,hconj_mul]
          have hc:E21*D=D*E21:=by
            ext i j;fin_cases i <;> fin_cases j <;> simp [E21,D,mul_apply,fs3]
          rw [hc]
        · intro h0'
          have h1':Pmat*(E12 K*E21)*((P⁻¹ : GL (Fin 3) K):M3 K) =
              Pmat*(E21*E12 K)*((P⁻¹ : GL (Fin 3) K):M3 K):=by
            calc Pmat*(E12 K*E21) * ↑P⁻¹=U*V:=(hconj_mul (E12 K) E21).symm
              _=V*U:=h0'
              _=Pmat*(E21*E12 K) * ↑P⁻¹ := hconj_mul E21 (E12 K)
          have h2':E12 K*E21=E21*E12 K:=by
            calc E12 K*E21=(((P⁻¹ : GL (Fin 3) K):M3 K)*Pmat)*(E12 K*E21) *
                    (((P⁻¹ : GL (Fin 3) K):M3 K)*Pmat):=by rw [hPPinv,one_mul,mul_one]
              _=((P⁻¹ : GL (Fin 3) K):M3 K)*(Pmat*(E12 K*E21) *
                    ((P⁻¹ : GL (Fin 3) K):M3 K))*Pmat:=by simp only [ma]
              _=((P⁻¹ : GL (Fin 3) K):M3 K)*(Pmat*(E21*E12 K) *
                    ((P⁻¹ : GL (Fin 3) K):M3 K))*Pmat:=by rw [h1']
              _=(((P⁻¹ : GL (Fin 3) K):M3 K)*Pmat)*(E21*E12 K) *
                    (((P⁻¹ : GL (Fin 3) K):M3 K)*Pmat):=by simp only [ma]
              _=E21*E12 K:=by rw [hPPinv,one_mul,mul_one]
          have:=congrFun (congrFun h2' 0) 0;simp [E12,E21,mul_apply,fs3] at this
      have hA_on_rg:∀ w∈LinearMap.range fe1,A *ᵥ w=lam1•w:=by
        rintro _ ⟨u,rfl⟩
        have h0:(A - lam1•1)*e1=0:=by dsimp [e1];rw [Matrix.mul_smul,hAfac,smul_zero]
        set w0:=e1 *ᵥ u
        have h1:(A - lam1•1) *ᵥ w0=0:=by dsimp [w0];rw [mulVec_mulVec,h0,zero_mulVec]
        rw [Matrix.sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at h1;exact h1
      have hA_on_ker:∀ w∈LinearMap.ker fe1,A *ᵥ w=lam2•w:=by
        intro w hw;have h0:e1 *ᵥ w=0:=hw;have h1:=congrArg ((lam1 - lam2)•·) h0;dsimp [e1] at h1;rw [smul_mulVec,smul_smul,mul_inv_cancel₀ (sub_ne_zero.mpr h12),one_smul,smul_zero] at h1
        rw [Matrix.sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at h1;exact h1
      by_cases hrg2:Module.finrank K (LinearMap.range fe1)=2
      · have hker1:Module.finrank K (LinearMap.ker fe1)=1:=by omega
        let bR:=Module.finBasisOfFinrankEq K (LinearMap.range fe1) hrg2;let bK:=Module.finBasisOfFinrankEq K (LinearMap.ker fe1) hker1
        refine hdiag2 lam1 lam2 (bR 0).1 (bR 1).1 (bK 0).1 ?_ (hA_on_rg _ (bR 0).2) (hA_on_rg _ (bR 1).2) (hA_on_ker _ (bK 0).2)
        rw [Fintype.linearIndependent_iff];intro cs hs;rw [fs3] at hs;simp only [cons_val_zero,cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,head_cons] at hs;have happly:=congrArg (e1 *ᵥ ·) hs
        have heR:∀ w∈LinearMap.range fe1,e1 *ᵥ w=w:=by rintro _ ⟨u,rfl⟩;change e1 *ᵥ (e1 *ᵥ u)=e1 *ᵥ u;rw [mulVec_mulVec,he1_id]
        simp only [mulVec_add,mulVec_smul,heR _ (bR 0).2,heR _ (bR 1).2,
          show e1 *ᵥ (bK 0).1=0 from (bK 0).2,smul_zero,add_zero,mulVec_zero] at happly
        have hR0:cs 0•bR 0+cs 1•bR 1=0:=Subtype.ext (by simpa using happly)
        have hRli:=Fintype.linearIndependent_iff.mp bR.linearIndependent ![cs 0,cs 1] (by simpa [Fin.sum_univ_two] using hR0)
        have hc0:cs 0=0:=hRli 0;have hc1:cs 1=0:=hRli 1;rw [hc0,hc1,zero_smul,zero_smul,zero_add,zero_add] at hs
        have hc2:cs 2=0:=(smul_eq_zero.mp hs).resolve_right (fun h => bK.ne_zero 0 (Subtype.ext h))
        intro i;fin_cases i <;> assumption
      · have hrg1:Module.finrank K (LinearMap.range fe1)=1:=by omega
        have hker2:Module.finrank K (LinearMap.ker fe1)=2:=by omega
        let bR:=Module.finBasisOfFinrankEq K (LinearMap.range fe1) hrg1;let bK:=Module.finBasisOfFinrankEq K (LinearMap.ker fe1) hker2
        refine hdiag2 lam2 lam1 (bK 0).1 (bK 1).1 (bR 0).1 ?_ (hA_on_ker _ (bK 0).2) (hA_on_ker _ (bK 1).2) (hA_on_rg _ (bR 0).2)
        rw [Fintype.linearIndependent_iff];intro cs hs;rw [fs3] at hs;simp only [cons_val_zero,cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,head_cons] at hs;have happly:=congrArg (e1 *ᵥ ·) hs
        have heR:∀ w∈LinearMap.range fe1,e1 *ᵥ w=w:=by rintro _ ⟨u,rfl⟩;change e1 *ᵥ (e1 *ᵥ u)=e1 *ᵥ u;rw [mulVec_mulVec,he1_id]
        simp only [mulVec_add,mulVec_smul,heR _ (bR 0).2,
          show e1 *ᵥ (bK 0).1=0 from (bK 0).2,show e1 *ᵥ (bK 1).1=0 from (bK 1).2,
          smul_zero,zero_add,mulVec_zero] at happly
        have hc2:cs 2=0:=(smul_eq_zero.mp happly).resolve_right (fun h => bR.ne_zero 0 (Subtype.ext h))
        rw [hc2,zero_smul,add_zero] at hs
        have hK0:cs 0•bK 0+cs 1•bK 1=0:=Subtype.ext (by change cs 0•(bK 0).1+cs 1•(bK 1).1=0;exact hs)
        have hKli:=Fintype.linearIndependent_iff.mp bK.linearIndependent ![cs 0,cs 1] (by rw [Fin.sum_univ_two];exact hK0)
        have hc0:cs 0=0:=hKli 0;have hc1:cs 1=0:=hKli 1
        intro i;fin_cases i <;> assumption
lemma L42 (M N:Matrix (Fin 2) (Fin 2) K) (hNnsc:∀ c:K,N≠c•1)
    (hc:M*N=N*M):∃ a b:K,M=a•1+b•N:=by
  have e00:=congrFun (congrFun hc 0) 0;have e01:=congrFun (congrFun hc 0) 1;have e10:=congrFun (congrFun hc 1) 0;simp only [mul_apply,Fin.sum_univ_two] at e00 e01 e10
  by_cases h01:N 0 1≠0
  · refine ⟨M 0 0 - (M 0 1 / N 0 1)*N 0 0,M 0 1 / N 0 1,?_⟩
    ext i j;fin_cases i <;> fin_cases j
    · change M 0 0=(M 0 0 - M 0 1 / N 0 1*N 0 0)*1 + M 0 1 / N 0 1*N 0 0;ring
    · change M 0 1=(M 0 0 - M 0 1 / N 0 1*N 0 0)*0 + M 0 1 / N 0 1*N 0 1;field_simp [h01];ring
    · change M 1 0=(M 0 0 - M 0 1 / N 0 1*N 0 0)*0 + M 0 1 / N 0 1*N 1 0
      field_simp [h01];linear_combination -e00
    · change M 1 1=(M 0 0 - M 0 1 / N 0 1*N 0 0)*1 + M 0 1 / N 0 1*N 1 1
      field_simp [h01];linear_combination -e01
  · push Not at h01
    by_cases h10:N 1 0≠0
    · refine ⟨M 0 0 - (M 1 0 / N 1 0)*N 0 0,M 1 0 / N 1 0,?_⟩
      ext i j;fin_cases i <;> fin_cases j
      · change M 0 0=(M 0 0 - M 1 0 / N 1 0*N 0 0)*1 + M 1 0 / N 1 0*N 0 0;ring
      · change M 0 1=(M 0 0 - M 1 0 / N 1 0*N 0 0)*0 + M 1 0 / N 1 0*N 0 1
        field_simp [h10];linear_combination e00
      · change M 1 0=(M 0 0 - M 1 0 / N 1 0*N 0 0)*0 + M 1 0 / N 1 0*N 1 0;field_simp [h10];ring
      · change M 1 1=(M 0 0 - M 1 0 / N 1 0*N 0 0)*1 + M 1 0 / N 1 0*N 1 1
        field_simp [h10];linear_combination e10
    · push Not at h10
      have hdiag_ne:N 0 0≠N 1 1:=by
        intro heq;apply hNnsc (N 0 0)
        ext i j;fin_cases i <;> fin_cases j
        · change N 0 0=N 0 0*1;ring
        · change N 0 1=N 0 0*0;simp [h01]
        · change N 1 0=N 0 0*0;simp [h10]
        · change N 1 1=N 0 0*1;simp [heq]
      have hM01:M 0 1=0:=(mul_eq_zero.mp (show M 0 1*(N 1 1 - N 0 0)=0 by
        rw [h01] at e01;linear_combination e01)).resolve_right (sub_ne_zero.mpr hdiag_ne.symm)
      have hM10:M 1 0=0:=(mul_eq_zero.mp (show M 1 0*(N 0 0 - N 1 1)=0 by
        rw [h10] at e10;linear_combination e10)).resolve_right (sub_ne_zero.mpr hdiag_ne)
      refine ⟨(M 0 0*N 1 1 - M 1 1*N 0 0) / (N 1 1 - N 0 0),(M 1 1 - M 0 0) / (N 1 1 - N 0 0),?_⟩
      have hd:N 1 1 - N 0 0≠0:=sub_ne_zero.mpr hdiag_ne.symm
      ext i j;fin_cases i <;> fin_cases j
      · change M 0 0=_*1 + _*N 0 0;field_simp [hd];ring
      · change M 0 1=_*0 + _*N 0 1;simp [h01,hM01]
      · change M 1 0=_*0 + _*N 1 0;simp [h10,hM10]
      · change M 1 1=_*1 + _*N 1 1;field_simp [hd];ring
lemma L12 (a b c:K) (M:M3 K)
    (hM:M*comp a b c=comp a b c*M):M∈(Shape.cyclic a b c).ring ⊤ := by
  rw [L37 ⊤ trivial trivial trivial]
  refine ⟨M 0 0,M 1 0,M 2 0,trivial,trivial,trivial,?_⟩
  have h00:=congrFun (congrFun hM 0) 0;have h10:=congrFun (congrFun hM 1) 0;have h20:=congrFun (congrFun hM 2) 0;have h01:=congrFun (congrFun hM 0) 1;have h11:=congrFun (congrFun hM 1) 1;have h21:=congrFun (congrFun hM 2) 1
  simp [S_mo_378037.comp,mul_apply,fs3] at h00 h10 h20 h01 h11 h21
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [S_mo_378037.comp,sq,mul_apply,fs3,h01,h11,h21,h00,h10,h20] <;> ring
lemma L36 {V:Type*} [AddCommGroup V] [Module K V] (x y:V) :
    Module.finrank K (Submodule.span K ({x,y} : Set V)) ≤ 2:=by
  classical
  have h:({x,y} : Set V)=(↑({x,y} : Finset V):Set V):=by simp
  rw [h]
  exact le_trans (finrank_span_le_card (R:=K) _) (by simpa using Finset.card_insert_le x {y})
lemma L21 {V:Type*} [AddCommGroup V] [Module K V] (x:V) :
    Module.finrank K (Submodule.span K ({x} : Set V)) ≤ 1:=by
  simpa [Fintype.card_unique] using finrank_span_le_card (R:=K) ({x} : Set V)
lemma L96 (N:M3 K) (v0 v1 v2:Fin 3 → K)
    (h0:N *ᵥ v0=0) (h1:N *ᵥ v1=0) (h2:N *ᵥ v2=v0)
    (hv0:v0≠0) (hv1:∀ c:K,v1≠c•v0) :
    LinearIndependent K ![v0,v1,v2]:=by
  rw [Fintype.linearIndependent_iff];intro cs hs;rw [fs3] at hs;simp only [cons_val_zero,cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,head_cons] at hs;have hN:=congrArg (N *ᵥ ·) hs
  simp only [mulVec_add,mulVec_smul,h0,h1,h2,smul_zero,zero_add,mulVec_zero] at hN;have hc2:cs 2=0:=(smul_eq_zero.mp hN).resolve_right hv0;rw [hc2,zero_smul,add_zero] at hs
  have hc1:cs 1=0:=by
    by_contra hc1ne;apply hv1 (-(cs 0 / cs 1))
    have h1':=congrArg ((cs 1)⁻¹•·) hs;rw [smul_add,smul_smul,smul_smul,inv_mul_cancel₀ hc1ne,one_smul,smul_zero] at h1'
    rw [eq_neg_of_add_eq_zero_right h1'];ext i
    simp only [Pi.neg_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv];ring
  rw [hc1,zero_smul,add_zero] at hs;have hc0:cs 0=0:=(smul_eq_zero.mp hs).resolve_right hv0
  intro i;fin_cases i <;> assumption
lemma L44 (M:M3 K)
    (h12:E13 K*M=0) (h21:M*E13 K=0) (hsq:M ^ 2=0) :
    ∃ u v w:K,M = !![0,u,v;0,0,w;0,0,0]∧u*w=0:=by
  have h20:M 2 0=0:=by simpa [E13,mul_apply,fs3] using congrFun (congrFun h12 0) 0
  have h21':M 2 1=0:=by simpa [E13,mul_apply,fs3] using congrFun (congrFun h12 0) 1
  have h22:M 2 2=0:=by simpa [E13,mul_apply,fs3] using congrFun (congrFun h12 0) 2
  have h00:M 0 0=0:=by simpa [E13,mul_apply,fs3] using congrFun (congrFun h21 0) 2
  have h10:M 1 0=0:=by simpa [E13,mul_apply,fs3] using congrFun (congrFun h21 1) 2
  have s11:=congrFun (congrFun hsq 1) 1;have s02:=congrFun (congrFun hsq 0) 2;simp [sq,mul_apply,fs3,h00,h10,h20,h21',h22] at s11 s02;have h11:M 1 1=0:=s11
  refine ⟨M 0 1,M 0 2,M 1 2,?_,mul_eq_zero.mpr s02⟩
  ext i j;fin_cases i <;> fin_cases j <;> simp [h00,h10,h11,h20,h21',h22]
lemma L35 (N:M3 K) (w0 w1 w2:Fin 3 → K)
    (h0:N *ᵥ w0=0) (h1:N *ᵥ w1=0) (h2:N *ᵥ w2=w0) :
    N*(Matrix.of fun i j => (![w0,w1,w2] j) i) =
      (Matrix.of fun i j => (![w0,w1,w2] j) i)*E13 K:=by
  ext i j;fin_cases j
  · simpa [E13,mul_apply,mulVec,dotProduct,fs3] using congrFun h0 i
  · simpa [E13,mul_apply,mulVec,dotProduct,fs3] using congrFun h1 i
  · simpa [E13,mul_apply,mulVec,dotProduct,fs3] using congrFun h2 i
set_option maxHeartbeats 800000 in
lemma L4 (S:Subalgebra K (M3 K))
    (hcomm:∀ X∈S,∀ Y∈S,X*Y=Y*X) :
    Module.finrank K S ≤ 3:=by
  classical
  by_cases hcyc:∃ A∈S,∀ x y z:K,x•(1:M3 K)+y•A+z•A ^ 2=0 → x=0∧y=0∧z=0
  · obtain ⟨A,hAS,hAind⟩:=hcyc
    obtain ⟨v,hli⟩:=L54 A hAind
    let Pmat:M3 K:=Matrix.of fun i j => (![v,A *ᵥ v,A ^ 2 *ᵥ v] j) i
    let P:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero Pmat (L3 _ hli);have hPPinv:((P⁻¹ : GL (Fin 3) K):M3 K)*Pmat=1:=congrArg Units.val (inv_mul_cancel P);let a:K:=A.det;let b:K := -L88 A;let c:K:=A.trace
    have hA3:A ^ 3=a•1+b•A+c•A ^ 2:=by
      have h:=L32 A;dsimp [a,b,c]
      ext i j;have hij:=congrFun (congrFun h i) j;simp at hij ⊢;linear_combination hij
    have hPA:A*Pmat=Pmat*comp a b c:=by
      ext i j;fin_cases j
      · have:(A *ᵥ v) i=(A *ᵥ v) i:=rfl
        simpa [Pmat,S_mo_378037.comp,mul_apply,mulVec,dotProduct,fs3] using this
      · have:(A *ᵥ (A *ᵥ v)) i=(A ^ 2 *ᵥ v) i:=by rw [mulVec_mulVec,← sq]
        simpa [Pmat,S_mo_378037.comp,mul_apply,mulVec,dotProduct,fs3] using this
      · have h3:(A *ᵥ (A ^ 2 *ᵥ v)) i=((a•v+b•(A *ᵥ v)+c•(A ^ 2 *ᵥ v)):Fin 3 → K) i:=by
          rw [mulVec_mulVec,← pow_succ',hA3,Matrix.add_mulVec,Matrix.add_mulVec,
            smul_mulVec,smul_mulVec,smul_mulVec,one_mulVec]
        simpa [Pmat,S_mo_378037.comp,mul_apply,mulVec,dotProduct,fs3,mul_comm] using h3
    let φ : S →ₗ[K] L55 (Shape.cyclic a b c) :=
      { toFun:=fun X => ⟨((P⁻¹ : GL (Fin 3) K):M3 K)*X.1*Pmat,by
          apply L12
          have hPinvA:((P⁻¹ : GL (Fin 3) K):M3 K)*A * Pmat=comp a b c:=by
            rw [ma,hPA,← ma,hPPinv,one_mul]
          have hPP:Pmat*((P⁻¹ : GL (Fin 3) K):M3 K)=1:=congrArg Units.val (mul_inv_cancel P);rw [← hPinvA];simp only [ma]
          rw [← ma Pmat,hPP,one_mul,← ma X.1,hcomm X.1 X.2 A hAS,
            ma,← ma Pmat,hPP,one_mul]⟩
        map_add':=fun X Y => by apply Subtype.ext;simp [mul_add,add_mul]
        map_smul':=fun r X => by apply Subtype.ext;simp [Matrix.mul_smul,smul_mul_assoc] }
    have hφ_inj:Function.Injective φ := by
      rw [injective_iff_map_eq_zero];intro X hX
      have h1:((P⁻¹ : GL (Fin 3) K):M3 K)*X.1*Pmat=0:=congrArg Subtype.val hX;have hPP:Pmat*((P⁻¹ : GL (Fin 3) K):M3 K)=1:=congrArg Units.val (mul_inv_cancel P);apply Subtype.ext
      calc X.1=(Pmat*((P⁻¹ : GL (Fin 3) K):M3 K))*X.1 *
              (Pmat*((P⁻¹ : GL (Fin 3) K):M3 K)):=by rw [hPP,one_mul,mul_one]
        _=Pmat*(((P⁻¹ : GL (Fin 3) K):M3 K)*X.1*Pmat) *
              ((P⁻¹ : GL (Fin 3) K):M3 K):=by simp only [ma]
        _=0:=by rw [h1,mul_zero,zero_mul]
    have hle:=LinearMap.finrank_le_finrank_of_injective hφ_inj;rwa [L10] at hle
  ·
    push Not at hcyc
    by_cases hid:∃ e1∈S,e1*e1=e1∧e1≠0∧e1≠1
    · rcases hid with ⟨e1,he1S,he1_id,he1_ne0,he1_ne1⟩
      let fe1:(Fin 3 → K) →ₗ[K] (Fin 3 → K):=Matrix.toLin' e1;have hsum_dim:=LinearMap.finrank_range_add_finrank_ker fe1;rw [Module.finrank_pi,Fintype.card_fin] at hsum_dim
      have hrg_pos:0 < Module.finrank K (LinearMap.range fe1):=by
        by_contra h0;push Not at h0
        have hbot:LinearMap.range fe1 = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        apply he1_ne0;ext i j;have hmem:fe1 (Pi.single j 1)∈(⊥ : Submodule K (Fin 3 → K)):=hbot ▸ ⟨Pi.single j 1,rfl⟩
        have h0':fe1 (Pi.single j 1)=0:=by simpa using hmem
        simpa [fe1,mulVec,dotProduct,Pi.single_apply] using congrFun h0' i
      have hker_pos:0 < Module.finrank K (LinearMap.ker fe1):=by
        by_contra h0;push Not at h0
        have hbot:LinearMap.ker fe1 = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        apply he1_ne1;ext i j
        have hker:fe1 (e1 *ᵥ Pi.single j 1 - Pi.single j 1)=0:=by
          change e1 *ᵥ (e1 *ᵥ Pi.single j 1 - Pi.single j 1)=0;rw [mulVec_sub,mulVec_mulVec,he1_id,sub_self]
        have hmem:e1 *ᵥ Pi.single j 1 - Pi.single j 1∈(⊥ : Submodule K (Fin 3 → K)):=hbot ▸ hker
        have h0':e1 *ᵥ Pi.single j 1 - Pi.single j 1=0:=by simpa using hmem
        simpa [mulVec,dotProduct,Matrix.one_apply,Pi.single_apply] using congrFun (sub_eq_zero.mp h0') i
      have hex_diag:∃ P:GL (Fin 3) K,
          ((P⁻¹ : GL (Fin 3) K):M3 K)*e1*(P:M3 K)=Matrix.diagonal ![1,0,0] ∨
          ((P⁻¹ : GL (Fin 3) K):M3 K)*e1*(P:M3 K)=Matrix.diagonal ![0,1,1]:=by
        have heR:∀ w∈LinearMap.range fe1,e1 *ᵥ w=w:=by rintro _ ⟨u,rfl⟩;change e1 *ᵥ (e1 *ᵥ u)=e1 *ᵥ u;rw [mulVec_mulVec,he1_id]
        by_cases hrg1:Module.finrank K (LinearMap.range fe1)=1
        · have hker2:Module.finrank K (LinearMap.ker fe1)=2:=by omega
          let bR:=Module.finBasisOfFinrankEq K (LinearMap.range fe1) hrg1;let bK:=Module.finBasisOfFinrankEq K (LinearMap.ker fe1) hker2
          set u0:=(bR 0).1;set u1:=(bK 0).1;set u2:=(bK 1).1
          have hu0:e1 *ᵥ u0=u0:=heR _ (bR 0).2;have hu1:e1 *ᵥ u1=0:=(bK 0).2;have hu2:e1 *ᵥ u2=0:=(bK 1).2
          have hli:LinearIndependent K ![u0,u1,u2]:=by
            rw [Fintype.linearIndependent_iff];intro cs hs;rw [fs3] at hs;simp only [cons_val_zero,cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,head_cons] at hs;have hap:=congrArg (e1 *ᵥ ·) hs
            simp only [mulVec_add,mulVec_smul,hu0,hu1,hu2,smul_zero,add_zero,mulVec_zero] at hap
            have hc0:cs 0=0:=(smul_eq_zero.mp hap).resolve_right (fun h => bR.ne_zero 0 (Subtype.ext h))
            rw [hc0,zero_smul,zero_add] at hs
            have hK0:cs 1•bK 0+cs 2•bK 1=0:=Subtype.ext (by simpa [u1,u2] using hs)
            have hKli:=Fintype.linearIndependent_iff.mp bK.linearIndependent ![cs 1,cs 2] (by simpa [Fin.sum_univ_two] using hK0)
            have hc1:cs 1=0:=hKli 0;have hc2:cs 2=0:=hKli 1;intro i;fin_cases i <;> assumption
          let Pmat:M3 K:=Matrix.of fun i j => (![u0,u1,u2] j) i
          let P:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero Pmat (L3 _ hli)
          refine ⟨P,Or.inl ?_⟩
          have hPe:e1*Pmat=Pmat*Matrix.diagonal ![(1:K),0,0]:=by
            ext i j;fin_cases j
            · change (e1*Pmat) i 0=(Pmat*Matrix.diagonal ![(1:K),0,0]) i 0
              have:=congrFun hu0 i;simp only [mulVec,dotProduct,fs3] at this
              simpa only [Pmat,mul_apply,fs3,of_apply,diagonal_apply,
                cons_val_zero,cons_val_one,Matrix.cons_val_two,head_cons,Matrix.tail_cons,
                ↓reduceIte,Fin.reduceEq,mul_one,mul_zero,add_zero,zero_add] using this
            · change (e1*Pmat) i 1=(Pmat*Matrix.diagonal ![(1:K),0,0]) i 1
              have:=congrFun hu1 i;simp only [mulVec,dotProduct,fs3,Pi.zero_apply] at this
              simpa only [Pmat,mul_apply,fs3,of_apply,diagonal_apply,
                cons_val_zero,cons_val_one,Matrix.cons_val_two,head_cons,Matrix.tail_cons,
                ↓reduceIte,Fin.reduceEq,mul_one,mul_zero,add_zero,zero_add] using this
            · change (e1*Pmat) i 2=(Pmat*Matrix.diagonal ![(1:K),0,0]) i 2
              have:=congrFun hu2 i;simp only [mulVec,dotProduct,fs3,Pi.zero_apply] at this
              simpa only [Pmat,mul_apply,fs3,of_apply,diagonal_apply,
                cons_val_zero,cons_val_one,Matrix.cons_val_two,head_cons,Matrix.tail_cons,
                ↓reduceIte,Fin.reduceEq,mul_one,mul_zero,add_zero,zero_add] using this
          have hPinv:((P⁻¹ : GL (Fin 3) K):M3 K)*Pmat=1:=congrArg Units.val (inv_mul_cancel P);change ((P⁻¹ : GL (Fin 3) K):M3 K)*e1*Pmat=_;rw [ma,hPe,← ma,hPinv,one_mul]
        · have hrg2:Module.finrank K (LinearMap.range fe1)=2:=by omega
          have hker1:Module.finrank K (LinearMap.ker fe1)=1:=by omega
          let bR:=Module.finBasisOfFinrankEq K (LinearMap.range fe1) hrg2;let bK:=Module.finBasisOfFinrankEq K (LinearMap.ker fe1) hker1
          set u0:=(bK 0).1;set u1:=(bR 0).1;set u2:=(bR 1).1
          have hu0:e1 *ᵥ u0=0:=(bK 0).2;have hu1:e1 *ᵥ u1=u1:=heR _ (bR 0).2;have hu2:e1 *ᵥ u2=u2:=heR _ (bR 1).2
          have hli:LinearIndependent K ![u0,u1,u2]:=by
            rw [Fintype.linearIndependent_iff];intro cs hs;rw [fs3] at hs;simp only [cons_val_zero,cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,head_cons] at hs;have hap:=congrArg (e1 *ᵥ ·) hs
            simp only [mulVec_add,mulVec_smul,hu0,hu1,hu2,smul_zero,zero_add,mulVec_zero] at hap
            have hR0:cs 1•bR 0+cs 2•bR 1=0:=Subtype.ext (by simpa [u1,u2] using hap)
            have hRli:=Fintype.linearIndependent_iff.mp bR.linearIndependent ![cs 1,cs 2] (by simpa [Fin.sum_univ_two] using hR0)
            have hc1:cs 1=0:=hRli 0;have hc2:cs 2=0:=hRli 1;rw [hc1,hc2,zero_smul,zero_smul,add_zero,add_zero] at hs
            have hc0:cs 0=0:=(smul_eq_zero.mp hs).resolve_right (fun h => bK.ne_zero 0 (Subtype.ext h))
            intro i;fin_cases i <;> assumption
          let Pmat:M3 K:=Matrix.of fun i j => (![u0,u1,u2] j) i
          let P:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero Pmat (L3 _ hli)
          refine ⟨P,Or.inr ?_⟩
          have hPe:e1*Pmat=Pmat*Matrix.diagonal ![(0:K),1,1]:=by
            ext i j;fin_cases j
            · change (e1*Pmat) i 0=(Pmat*Matrix.diagonal ![(0:K),1,1]) i 0
              have:=congrFun hu0 i;simp only [mulVec,dotProduct,fs3,Pi.zero_apply] at this
              simpa only [Pmat,mul_apply,fs3,of_apply,diagonal_apply,
                cons_val_zero,cons_val_one,Matrix.cons_val_two,head_cons,Matrix.tail_cons,
                ↓reduceIte,Fin.reduceEq,mul_one,mul_zero,add_zero,zero_add] using this
            · change (e1*Pmat) i 1=(Pmat*Matrix.diagonal ![(0:K),1,1]) i 1
              have:=congrFun hu1 i;simp only [mulVec,dotProduct,fs3] at this
              simpa only [Pmat,mul_apply,fs3,of_apply,diagonal_apply,
                cons_val_zero,cons_val_one,Matrix.cons_val_two,head_cons,Matrix.tail_cons,
                ↓reduceIte,Fin.reduceEq,mul_one,mul_zero,add_zero,zero_add] using this
            · change (e1*Pmat) i 2=(Pmat*Matrix.diagonal ![(0:K),1,1]) i 2
              have:=congrFun hu2 i;simp only [mulVec,dotProduct,fs3] at this
              simpa only [Pmat,mul_apply,fs3,of_apply,diagonal_apply,
                cons_val_zero,cons_val_one,Matrix.cons_val_two,head_cons,Matrix.tail_cons,
                ↓reduceIte,Fin.reduceEq,mul_one,mul_zero,add_zero,zero_add] using this
          have hPinv:((P⁻¹ : GL (Fin 3) K):M3 K)*Pmat=1:=congrArg Units.val (inv_mul_cancel P);change ((P⁻¹ : GL (Fin 3) K):M3 K)*e1*Pmat=_;rw [ma,hPe,← ma,hPinv,one_mul]
      obtain ⟨P,hPe⟩:=hex_diag
      let conjS:M3 K → M3 K :=
        fun X => ((P⁻¹ : GL (Fin 3) K):M3 K)*X * (P:M3 K)
      have hPP:(P:M3 K)*((P⁻¹ : GL (Fin 3) K):M3 K)=1 :=
        congrArg Units.val (mul_inv_cancel P)
      have hblock:∀ X∈S,conjS X 0 1=0∧conjS X 0 2=0∧conjS X 1 0=0∧conjS X 2 0=0:=by
        intro X hXS
        have hc:conjS X*conjS e1=conjS e1*conjS X:=by
          dsimp [conjS];simp only [ma]
          rw [← ma (P:M3 K),hPP,one_mul,
            ← ma X,hcomm X hXS e1 he1S,ma,
            ← ma (P:M3 K),hPP,one_mul]
        have hPe':conjS e1=Matrix.diagonal ![(1:K),0,0]∨conjS e1=Matrix.diagonal ![(0:K),1,1]:=hPe
        rcases hPe' with hD | hD <;> rw [hD] at hc
        · refine ⟨?_,?_,?_,?_⟩
          · simpa [mul_apply,fs3] using (congrFun (congrFun hc 0) 1).symm
          · simpa [mul_apply,fs3] using (congrFun (congrFun hc 0) 2).symm
          · simpa [mul_apply,fs3] using congrFun (congrFun hc 1) 0
          · simpa [mul_apply,fs3] using congrFun (congrFun hc 2) 0
        · refine ⟨?_,?_,?_,?_⟩
          · simpa [mul_apply,fs3] using congrFun (congrFun hc 0) 1
          · simpa [mul_apply,fs3] using congrFun (congrFun hc 0) 2
          · simpa [mul_apply,fs3] using (congrFun (congrFun hc 1) 0).symm
          · simpa [mul_apply,fs3] using (congrFun (congrFun hc 2) 0).symm
      let proj:S →ₗ[K] (K × Matrix (Fin 2) (Fin 2) K) :=
        { toFun:=fun X => (conjS X.1 0 0,Matrix.of fun i j => conjS X.1 i.succ j.succ)
          map_add':=fun X Y => by
            apply Prod.ext
            · change conjS (X.1+Y.1) 0 0=conjS X.1 0 0+conjS Y.1 0 0
              simp only [conjS,mul_add,add_mul,Matrix.add_apply]
            · ext i j
              change conjS (X.1+Y.1) i.succ j.succ=conjS X.1 i.succ j.succ+conjS Y.1 i.succ j.succ;simp only [conjS,mul_add,add_mul,Matrix.add_apply]
          map_smul':=fun r X => by
            apply Prod.ext
            · change conjS (r•X.1) 0 0=r*conjS X.1 0 0
              simp only [conjS,Matrix.mul_smul,smul_mul_assoc,Matrix.smul_apply,smul_eq_mul]
            · ext i j
              change conjS (r•X.1) i.succ j.succ=r*conjS X.1 i.succ j.succ
              simp only [conjS,Matrix.mul_smul,smul_mul_assoc,Matrix.smul_apply,smul_eq_mul] }
      have hproj_inj:Function.Injective proj:=by
        rw [injective_iff_map_eq_zero];intro X hX
        have h00:conjS X.1 0 0=0:=congrArg Prod.fst hX
        have h22:∀ i j:Fin 2,conjS X.1 i.succ j.succ=0:=fun i j => congrFun (congrFun (congrArg Prod.snd hX) i) j
        obtain ⟨h01,h02,h10,h20⟩:=hblock X.1 X.2
        have hcz:conjS X.1=0:=by
          ext i j;fin_cases i <;> fin_cases j
          · exact h00
          · exact h01
          · exact h02
          · exact h10
          · exact h22 0 0
          · exact h22 0 1
          · exact h20
          · exact h22 1 0
          · exact h22 1 1
        apply Subtype.ext
        calc X.1=((P:M3 K)*((P⁻¹ : GL (Fin 3) K):M3 K))*X.1 *
                ((P:M3 K)*((P⁻¹ : GL (Fin 3) K):M3 K)):=by rw [hPP,one_mul,mul_one]
          _=(P:M3 K)*conjS X.1*((P⁻¹ : GL (Fin 3) K):M3 K):=by
                dsimp [conjS];simp only [ma]
          _=0:=by rw [hcz,mul_zero,zero_mul]
      let proj2:S →ₗ[K] Matrix (Fin 2) (Fin 2) K:=(LinearMap.snd K K (Matrix (Fin 2) (Fin 2) K)).comp proj
      have hker_le1:Module.finrank K (LinearMap.ker proj2) ≤ 1:=by
        let f1:LinearMap.ker proj2 →ₗ[K] K :=
          { toFun:=fun X => conjS X.1.1 0 0
            map_add':=fun X Y => by
              change conjS (X.1.1+Y.1.1) 0 0=conjS X.1.1 0 0+conjS Y.1.1 0 0;simp only [conjS,mul_add,add_mul,Matrix.add_apply]
            map_smul':=fun r X => by
              change conjS (r•X.1.1) 0 0=r*conjS X.1.1 0 0
              simp only [conjS,Matrix.mul_smul,smul_mul_assoc,Matrix.smul_apply,smul_eq_mul] }
        have hf1_inj:Function.Injective f1:=by
          rw [injective_iff_map_eq_zero];intro X hX
          apply Subtype.ext;apply hproj_inj;apply Prod.ext
          · change conjS X.1.1 0 0=conjS 0 0 0
            rw [show conjS X.1.1 0 0=0 from hX];simp [conjS]
          · change proj2 X.1=proj2 0
            rw [show proj2 X.1=0 from X.2,map_zero]
        have:=LinearMap.finrank_le_finrank_of_injective hf1_inj
        simpa using this
      have hrg_le2:Module.finrank K (LinearMap.range proj2) ≤ 2:=by
        by_cases hall_sc:∀ M∈LinearMap.range proj2,∃ c:K,M=c•1
        · have hle:LinearMap.range proj2 ≤ Submodule.span K {(1:Matrix (Fin 2) (Fin 2) K)} := by
            intro M hM;obtain ⟨c,rfl⟩:=hall_sc M hM;exact Submodule.mem_span_singleton.mpr ⟨c,rfl⟩
          exact le_trans (Submodule.finrank_mono hle) (le_trans (finrank_span_le_card _) (by simp))
        · push Not at hall_sc
          obtain ⟨B,⟨XB,rfl⟩,hBnsc⟩:=hall_sc
          have hcomm2:∀ Y:S,proj2 Y*proj2 XB=proj2 XB*proj2 Y:=by
            intro Y
            have hXY:conjS Y.1*conjS XB.1=conjS XB.1*conjS Y.1:=by
              dsimp [conjS];simp only [ma]
              rw [← ma (P:M3 K),hPP,one_mul,
                ← ma Y.1,hcomm Y.1 Y.2 XB.1 XB.2,ma,
                ← ma (P:M3 K),hPP,one_mul]
            obtain ⟨y01,y02,y10,y20⟩:=hblock Y.1 Y.2;obtain ⟨x01,x02,x10,x20⟩:=hblock XB.1 XB.2
            ext i j
            have hij:=congrFun (congrFun hXY i.succ) j.succ
            fin_cases i <;> fin_cases j <;>
              simp [proj2,proj,mul_apply,Fin.sum_univ_two,fs3,
                y01,y02,y10,y20,x01,x02,x10,x20] at hij ⊢ <;> exact hij
          have hle:LinearMap.range proj2 ≤ Submodule.span K {(1:Matrix (Fin 2) (Fin 2) K),proj2 XB} := by
            rintro _ ⟨Y,rfl⟩;obtain ⟨a,b,hMab⟩:=L42 (proj2 Y) (proj2 XB) hBnsc (hcomm2 Y);rw [hMab];exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span (Or.inl rfl)))
              (Submodule.smul_mem _ b (Submodule.subset_span (Or.inr rfl)))
          have hsp2:Module.finrank K (Submodule.span K ({(1:Matrix (Fin 2) (Fin 2) K),proj2 XB} : Set _)) ≤ 2 :=
            L36 _ _
          exact le_trans (Submodule.finrank_mono hle) hsp2
      have htot:=LinearMap.finrank_range_add_finrank_ker proj2;omega
    ·
      push Not at hid
      have hnilp:∀ A∈S,∃ t:K,(A - t•(1:M3 K)) ^ 2=0:=by
        intro A hAS
        by_cases hsc:∃ c:K,A=c•1
        · obtain ⟨c,rfl⟩:=hsc;exact ⟨c,by simp⟩
        · push Not at hsc
          obtain ⟨x,y,z,hrel,hne⟩:=hcyc A hAS
          have hz:z≠0:=by
            intro hz0;rw [hz0,zero_smul,add_zero] at hrel
            by_cases hy0:y=0
            · rw [hy0,zero_smul,add_zero] at hrel
              have hx0:x=0:=by simpa using congrFun (congrFun hrel 0) 0
              exact hne hx0 hy0 hz0
            · apply hsc (-(x / y))
              have h1:=congrArg (y⁻¹•·) hrel;rw [smul_add,smul_smul,smul_smul,inv_mul_cancel₀ hy0,one_smul,smul_zero] at h1
              rw [eq_neg_of_add_eq_zero_right h1];ext i j
              simp only [Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv];ring
          let r := -(y / z);let s := -(x / z)
          have hA2:A ^ 2=r•A+s•1:=by
            dsimp [r,s];ext i j
            have hij:=congrFun (congrFun hrel i) j;simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at hij ⊢
            field_simp [hz];linear_combination hij
          have hex_root:∃ lam:K,lam ^ 2 - r*lam - s=0:=by
            let t0:=A.trace - r
            refine ⟨t0,?_⟩
            by_contra ht0
            have hinv:(A+(t0 - r)•1)*(A - t0•1)=(-(t0 ^ 2 - r*t0 - s))•1:=by
              rw [add_mul,mul_sub,mul_sub,smul_mul_assoc,Matrix.mul_smul,Matrix.mul_smul,smul_mul_assoc,
                one_mul,mul_one,← sq,hA2,smul_smul]
              ext i j;simp;ring
            have hdet_ne:(A - t0•(1:M3 K)).det≠0:=by
              intro hd0;have:=congrArg Matrix.det hinv
              rw [det_mul,hd0,mul_zero,det_smul,Fintype.card_fin,det_one,mul_one] at this;exact neg_ne_zero.mpr ht0 (eq_zero_of_pow_eq_zero this.symm)
            have hA3:A ^ 3=(r ^ 2+s)•A+(r*s)•1:=by
              rw [pow_succ',hA2,mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_one,← sq,hA2]
              ext i j;simp;ring
            have hch:=L32 A;rw [hA3,hA2] at hch
            have hlin:(r*s - A.trace*s - A.det)•(1:M3 K) +
                (r ^ 2+s - A.trace*r + L88 A)•A=0:=by
              rw [← hch];ext i j;simp;ring
            have hc1:r ^ 2+s - A.trace*r + L88 A=0:=by
              set d1:=r ^ 2+s - A.trace*r + L88 A
              set d0:=r*s - A.trace*s - A.det
              by_contra hne1;apply hsc (-(d0 / d1))
              have h1:=congrArg (d1⁻¹•·) hlin;rw [smul_add,smul_smul,smul_smul,inv_mul_cancel₀ hne1,one_smul,smul_zero] at h1
              rw [eq_neg_of_add_eq_zero_right h1];ext i j
              simp only [Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv];ring
            have hc0:r*s - A.trace*s - A.det=0:=by
              rw [hc1,zero_smul,add_zero] at hlin
              simpa using congrFun (congrFun hlin 0) 0
            have hdet0:(A - t0•(1:M3 K)).det=0:=by
              have h1:=L39 (-t0) A
              rw [show (-t0)•(1:M3 K)+A=A - t0•1 by ext i j;simp;ring] at h1
              rw [h1];dsimp [t0];linear_combination -(A.trace - r)*hc1 - hc0
            exact hdet_ne hdet0
          obtain ⟨lam1,hlam1⟩:=hex_root;let lam2:=r - lam1
          have hfac:(A - lam1•(1:M3 K))*(A - lam2•1)=0:=by
            have hseq:s = -(lam1*lam2):=by dsimp [lam2];linear_combination -hlam1
            rw [L76,hA2];ext i j;simp [hseq,lam2]
          by_cases h12:lam1=lam2
          · exact ⟨lam1,by rw [sq];simpa [← h12] using hfac⟩
          · exfalso
            let e1:M3 K:=(lam1 - lam2)⁻¹•(A - lam2•1);have he1S:e1∈S:=S.smul_mem (S.sub_mem hAS (S.smul_mem S.one_mem lam2)) _;have hne12:lam1 - lam2≠0:=sub_ne_zero.mpr h12
            have he1_id:e1*e1=e1:=by
              have h1:(A - lam2•1)*(A - lam2•1)=(lam1 - lam2)•(A - lam2•1):=by
                have hsub:A - lam2•1=(A - lam1•1)+(lam1 - lam2)•1:=by ext i j;simp;ring
                conv_lhs => lhs;rw [hsub]
                rw [add_mul,hfac,zero_add,smul_mul_assoc,one_mul]
              dsimp [e1];rw [smul_mul_assoc,Matrix.mul_smul,h1,smul_smul,smul_smul,mul_assoc,
                inv_mul_cancel₀ hne12,mul_one]
            have hsc_e1:(lam1 - lam2)•e1=A - lam2•1:=by
              dsimp [e1];rw [smul_smul,mul_inv_cancel₀ hne12,one_smul]
            have he1_ne0:e1≠0:=by
              intro h0;apply hsc lam2
              have h1:A - lam2•1=0:=by rw [← hsc_e1,h0,smul_zero]
              exact sub_eq_zero.mp h1
            have he1_ne1:e1≠1:=by
              intro h1;apply hsc lam1
              have h2:A - lam2•1=(lam1 - lam2)•1:=by rw [← hsc_e1,h1]
              ext i j;have hij:=congrFun (congrFun h2 i) j;simp at hij ⊢;linear_combination hij
            exact he1_ne1 (hid e1 he1S he1_id he1_ne0)
      by_cases hall_sc:∀ A∈S,∃ c:K,A=c•1
      · have hle:S.toSubmodule ≤ Submodule.span K {(1:M3 K)} := by
          intro A hA;obtain ⟨c,rfl⟩:=hall_sc A hA;exact Submodule.mem_span_singleton.mpr ⟨c,rfl⟩
        exact le_trans (Submodule.finrank_mono hle) (le_trans (finrank_span_le_card _) (by simp))
      · push Not at hall_sc
        obtain ⟨A0,hA0S,hA0nsc⟩:=hall_sc;obtain ⟨t0,ht0⟩:=hnilp A0 hA0S;let N0:=A0 - t0•(1:M3 K);have hN0S:N0∈S:=S.sub_mem hA0S (S.smul_mem S.one_mem t0);have hN02:N0 ^ 2=0:=ht0
        have hN0ne:N0≠0:=fun h0 => hA0nsc t0 (sub_eq_zero.mp h0)
        have hex_v2:∃ v2:Fin 3 → K,N0 *ᵥ v2≠0:=by
          by_contra h;push Not at h;apply hN0ne;ext i j
          simpa [mulVec,dotProduct,Pi.single_apply] using congrFun (h (Pi.single j 1)) i
        obtain ⟨v2,hv2ne⟩:=hex_v2;let v0:=N0 *ᵥ v2
        have hNv0:N0 *ᵥ v0=0:=by dsimp [v0];rw [mulVec_mulVec,← sq,hN02,zero_mulVec]
        let fN:(Fin 3 → K) →ₗ[K] (Fin 3 → K):=Matrix.toLin' N0
        have hker_dim:2 ≤ Module.finrank K (LinearMap.ker fN):=by
          have hrg_le:LinearMap.range fN ≤ LinearMap.ker fN:=by
            rintro _ ⟨w,rfl⟩;rw [LinearMap.mem_ker];change N0 *ᵥ (N0 *ᵥ w)=0;rw [mulVec_mulVec,← sq,hN02,zero_mulVec]
          have h1:=LinearMap.finrank_range_add_finrank_ker fN;have h2:=Submodule.finrank_mono hrg_le;rw [Module.finrank_pi,Fintype.card_fin] at h1;omega
        have hex_v1:∃ v1:Fin 3 → K,N0 *ᵥ v1=0∧∀ c:K,v1≠c•v0:=by
          by_contra h;push Not at h
          have hle1:LinearMap.ker fN ≤ Submodule.span K {v0} := by
            intro w hw;obtain ⟨c,rfl⟩:=h w hw;exact Submodule.mem_span_singleton.mpr ⟨c,rfl⟩
          have hsp1:Module.finrank K (Submodule.span K ({v0} : Set (Fin 3 → K))) ≤ 1 :=
            L21 v0
          have:=le_trans hker_dim (le_trans (Submodule.finrank_mono hle1) hsp1)
          omega
        obtain ⟨v1,hNv1,hv1_ind⟩:=hex_v1
        have hli:LinearIndependent K ![v0,v1,v2] :=
          L96 N0 v0 v1 v2 hNv0 hNv1 rfl hv2ne hv1_ind
        let Pmat:M3 K:=Matrix.of fun i j => (![v0,v1,v2] j) i
        let P:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero Pmat (L3 _ hli)
        let conjS:M3 K → M3 K :=
          fun X => ((P⁻¹ : GL (Fin 3) K):M3 K)*X * Pmat
        have hPP:Pmat*((P⁻¹ : GL (Fin 3) K):M3 K)=1:=congrArg Units.val (mul_inv_cancel P);have hPinv:((P⁻¹ : GL (Fin 3) K):M3 K)*Pmat=1:=congrArg Units.val (inv_mul_cancel P)
        have hPN0:conjS N0=E13 K:=by
          have h1:N0*Pmat=Pmat*E13 K:=L35 N0 v0 v1 v2 hNv0 hNv1 rfl;dsimp [conjS];rw [ma,h1,← ma,hPinv,one_mul]
        have hform:∀ X∈S,∃ t u v w:K,conjS X = !![t,u,v;0,t,w;0,0,t]∧u*w=0:=by
          intro X hXS;obtain ⟨t,ht⟩:=hnilp X hXS
          have hcomm13:conjS X*E13 K=E13 K*conjS X:=by
            rw [← hPN0];dsimp [conjS];simp only [ma]
            rw [← ma Pmat,hPP,one_mul,
              ← ma X,hcomm X hXS N0 hN0S,ma,
              ← ma Pmat,hPP,one_mul]
          have hsq0:(conjS X - t•1) ^ 2=0:=by
            have h1:conjS X - t•1=conjS (X - t•1):=by
              dsimp [conjS];rw [mul_sub,sub_mul,Matrix.mul_smul,smul_mul_assoc,mul_one,hPinv]
            rw [h1,sq];dsimp [conjS];simp only [ma]
            rw [← ma Pmat,hPP,one_mul,
              ← ma (X - t•1),← sq,ht,zero_mul,mul_zero]
          set M:=conjS X
          have e10:=congrFun (congrFun hcomm13 1) 2;have e20:=congrFun (congrFun hcomm13 2) 2;have e00:=congrFun (congrFun hcomm13 0) 2;have e01:=congrFun (congrFun hcomm13 0) 1;simp [E13,mul_apply,fs3] at e10 e20 e00 e01
          have h21:M 2 1=0:=e01.symm;have h10:M 1 0=0:=e10;have h20:M 2 0=0:=e20;have h22:M 2 2=M 0 0:=e00.symm;have s00:=congrFun (congrFun hsq0 0) 0;have s11:=congrFun (congrFun hsq0 1) 1;have s02:=congrFun (congrFun hsq0 0) 2
          simp [sq,mul_apply,fs3,h10,h20,h21,h22] at s00 s11 s02;have h00t:M 0 0=t:=sub_eq_zero.mp s00;have h11t:M 1 1=t:=sub_eq_zero.mp s11;rw [h00t] at s02;simp only [sub_self,zero_mul,mul_zero,zero_add,add_zero] at s02
          refine ⟨t,M 0 1,M 0 2,M 1 2,?_,s02⟩
          ext i j;fin_cases i <;> fin_cases j <;> simp [h10,h20,h21,h22,h00t,h11t]
        by_cases hall_u0:∀ X∈S,conjS X 0 1=0
        · let φ : S →ₗ[K] L55 Shape.col :=
            { toFun:=fun X => ⟨conjS X.1,by
                obtain ⟨t,u,v,w,hM,_⟩:=hform X.1 X.2
                have hu0:u=0:=by have:=hall_u0 X.1 X.2;simpa [hM] using this
                change conjS X.1∈Shape.col.ring ⊤
                rw [L62 ⊤];exact ⟨t,v,w,trivial,trivial,trivial,by rwa [hu0] at hM⟩⟩
              map_add':=fun X Y => by apply Subtype.ext;simp [conjS,mul_add,add_mul]
              map_smul':=fun r X => by apply Subtype.ext;simp [conjS,Matrix.mul_smul,smul_mul_assoc] }
          have hφ_inj:Function.Injective φ := by
            rw [injective_iff_map_eq_zero];intro X hX
            have h1:conjS X.1=0:=congrArg Subtype.val hX;apply Subtype.ext
            calc X.1=(Pmat*((P⁻¹ : GL (Fin 3) K):M3 K))*X.1 *
                    (Pmat*((P⁻¹ : GL (Fin 3) K):M3 K)):=by rw [hPP,one_mul,mul_one]
              _=Pmat*conjS X.1*((P⁻¹ : GL (Fin 3) K):M3 K):=by dsimp [conjS];simp only [ma]
              _=0:=by rw [h1,mul_zero,zero_mul]
          have:=LinearMap.finrank_le_finrank_of_injective hφ_inj
          rwa [L10] at this
        · push Not at hall_u0
          obtain ⟨X0,hX0S,hX0u⟩:=hall_u0;obtain ⟨t0',u0',v0',w0',hM0,huw0⟩:=hform X0 hX0S
          have hu0ne:u0'≠0:=by simpa [hM0] using hX0u
          have hw0eq:w0'=0:=(mul_eq_zero.mp huw0).resolve_left hu0ne
          let φ : S →ₗ[K] L55 Shape.row :=
            { toFun:=fun X => ⟨conjS X.1,by
                obtain ⟨t,u,v,w,hM,_⟩:=hform X.1 X.2
                have hc:conjS X.1*conjS X0=conjS X0*conjS X.1:=by
                  dsimp [conjS];simp only [ma]
                  rw [← ma Pmat,hPP,one_mul,
                    ← ma X.1,hcomm X.1 X.2 X0 hX0S,ma,
                    ← ma Pmat,hPP,one_mul]
                have e02:=congrFun (congrFun hc 0) 2;rw [hM,hM0,hw0eq] at e02;simp [mul_apply,fs3] at e02
                have hw0:w=0:=(mul_eq_zero.mp (show u0'*w=0 by linear_combination -e02)).resolve_left hu0ne
                change conjS X.1∈Shape.row.ring ⊤
                rw [L63 ⊤];exact ⟨t,u,v,trivial,trivial,trivial,by rwa [hw0] at hM⟩⟩
              map_add':=fun X Y => by apply Subtype.ext;simp [conjS,mul_add,add_mul]
              map_smul':=fun r X => by apply Subtype.ext;simp [conjS,Matrix.mul_smul,smul_mul_assoc] }
          have hφ_inj:Function.Injective φ := by
            rw [injective_iff_map_eq_zero];intro X hX
            have h1:conjS X.1=0:=congrArg Subtype.val hX;apply Subtype.ext
            calc X.1=(Pmat*((P⁻¹ : GL (Fin 3) K):M3 K))*X.1 *
                    (Pmat*((P⁻¹ : GL (Fin 3) K):M3 K)):=by rw [hPP,one_mul,mul_one]
              _=Pmat*conjS X.1*((P⁻¹ : GL (Fin 3) K):M3 K):=by dsimp [conjS];simp only [ma]
              _=0:=by rw [h1,mul_zero,zero_mul]
          have:=LinearMap.finrank_le_finrank_of_injective hφ_inj
          rwa [L10] at this
set_option maxHeartbeats 800000 in
lemma L7 [Finite K] (F:Subfield K) (g0:GL (Fin 3) K)
    (S:Subalgebra K (M3 K))
    (hScomm:∀ X∈S,∀ Y∈S,X*Y=Y*X)
    (hSdim:Module.finrank K S=3)
    (hC0_units_span:Submodule.span K {X:M3 K |
      X∈S∧(g0:M3 K)*X.map (L103 F) *
        ((g0⁻¹ : GL (Fin 3) K):M3 K)=X∧X.det≠0} = S.toSubmodule) :
    ∃ (T:Shape K) (P:GL (Fin 3) K),T.Over F ∧
      ∀ X:M3 K,
        (X∈S∧(g0:M3 K)*X.map (L103 F) *
          ((g0⁻¹ : GL (Fin 3) K):M3 K)=X) ↔
        ((P⁻¹ : GL (Fin 3) K):M3 K)*X * (P:M3 K)∈T.ring F:=by
  classical
  set σ := L103 F
  let φ : M3 K → M3 K :=
    fun X => (g0:M3 K)*X.map σ * ((g0⁻¹ : GL (Fin 3) K):M3 K)
  have hg0inv:(g0:M3 K)*((g0⁻¹ : GL (Fin 3) K):M3 K)=1 :=
    congrArg Units.val (mul_inv_cancel g0)
  have hφ_one : φ 1=1:=by dsimp [φ];rw [L114,mul_one,hg0inv]
  have hφ_add:∀ X Y,φ (X+Y) = φ X + φ Y:=fun X Y => by
    dsimp [φ];rw [L108,mul_add,add_mul]
  have hφ_sub:∀ X Y,φ (X - Y) = φ X - φ Y:=fun X Y => by
    dsimp [φ];rw [show (X - Y).map σ = X.map σ - Y.map σ by ext i j;simp,mul_sub,sub_mul]
  have hφ_smul:∀ (c:K) X,φ (c•X) = σ c•φ X:=fun c X => by
    dsimp [φ];rw [L101,Matrix.mul_smul,smul_mul_assoc]
  have hφ_mul:∀ X Y,φ (X*Y) = φ X * φ Y:=fun X Y => by
    dsimp [φ];rw [L112];simp only [ma]
    have hgi:((g0⁻¹ : GL (Fin 3) K):M3 K)*(g0:M3 K)=1 :=
      congrArg Units.val (inv_mul_cancel g0)
    rw [← ma ((g0⁻¹ : GL (Fin 3) K):M3 K),hgi,one_mul]
  let C0:Set (M3 K) := {X | X∈S∧φ X=X};have hC0_one:(1:M3 K)∈C0:=⟨S.one_mem,hφ_one⟩
  have hC0_add:∀ {X Y},X∈C0 → Y∈C0 → X+Y∈C0:=fun hX hY =>
    ⟨S.add_mem hX.1 hY.1,by rw [hφ_add,hX.2,hY.2]⟩
  have hC0_sub:∀ {X Y},X∈C0 → Y∈C0 → X - Y∈C0:=fun hX hY =>
    ⟨S.sub_mem hX.1 hY.1,by rw [hφ_sub,hX.2,hY.2]⟩
  have hC0_mul:∀ {X Y},X∈C0 → Y∈C0 → X*Y∈C0:=fun hX hY =>
    ⟨S.mul_mem hX.1 hY.1,by rw [hφ_mul,hX.2,hY.2]⟩
  have hC0_smul:∀ {c:K} {X},c∈F → X∈C0 → c•X∈C0:=fun {c} {_} hc hX =>
    ⟨S.smul_mem hX.1 _,by rw [hφ_smul,(L9 F c).mpr hc,hX.2]⟩
  have hC0_span:Submodule.span K C0=S.toSubmodule:=by
    apply le_antisymm
    · exact Submodule.span_le.mpr fun X hX => hX.1
    · rw [← hC0_units_span];exact Submodule.span_mono fun X hX => ⟨hX.1,hX.2.1⟩
  have hC0_charpoly:∀ X∈C0,X.trace∈F∧L88 X∈F∧X.det∈F:=by
    intro X hX;have h1:=L49 g0 (X.map σ)
    have htr:(X.map σ).trace = σ X.trace:=by
      simp [Matrix.trace,fs3,map_add]
    have hcof:L88 (X.map σ) = σ (L88 X):=by
      simp [L88,map_add,map_sub,map_mul]
    have hdet:(X.map σ).det = σ X.det:=by
      simpa using (RingHom.map_det (σ : K →+* K) X).symm
    have hdetφ : (φ X).det=(X.map σ).det:=by
      have hgdet:(g0:M3 K).det *
          ((g0⁻¹ : GL (Fin 3) K):M3 K).det=1:=by
        rw [← det_mul,hg0inv,det_one]
      dsimp [φ];rw [det_mul,det_mul];linear_combination (X.map σ).det*hgdet
    refine ⟨(L9 F _).mp ?_,(L9 F _).mp ?_,
      (L9 F _).mp ?_⟩
    · rw [← htr,← h1.1];exact congrArg Matrix.trace hX.2
    · rw [← hcof,← h1.2];exact congrArg L88 hX.2
    · rw [← hdet,← hdetφ];exact congrArg Matrix.det hX.2
  have hC0_basis3:∀ (B:Fin 3 → M3 K),(∀ i,B i∈C0) → LinearIndependent K B →
      ∀ X∈C0,∃ c0 c1 c2:K,c0∈F∧c1∈F∧c2∈F∧X=c0•B 0+c1•B 1+c2•B 2:=by
    intro B hBC0 hBli X hXC0
    have hBliS:LinearIndependent K (fun i:Fin 3 => (⟨B i,(hBC0 i).1⟩:S)):=by
      rw [Fintype.linearIndependent_iff];intro cs hs
      have hval : ∑ i:Fin 3,cs i•B i=0:=by
        have:=congrArg Subtype.val hs;simpa [AddSubmonoidClass.coe_finsetSum] using this
      exact Fintype.linearIndependent_iff.mp hBli cs hval
    have htop:Submodule.span K (Set.range fun i:Fin 3 => (⟨B i,(hBC0 i).1⟩:S)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hBliS,Fintype.card_fin,hSdim])
    have hmem:(⟨X,hXC0.1⟩:S)∈Submodule.span K (Set.range fun i:Fin 3 => (⟨B i,(hBC0 i).1⟩:S)):=by
      rw [htop];trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem;obtain ⟨cs,hcs⟩:=hmem
    have hXeq:X=cs 0•B 0+cs 1•B 1+cs 2•B 2:=by
      have hv:=congrArg Subtype.val hcs;rw [AddSubmonoidClass.coe_finsetSum,fs3] at hv;exact hv.symm
    have hφeq : σ (cs 0)•B 0 + σ (cs 1)•B 1 + σ (cs 2)•B 2=cs 0•B 0+cs 1•B 1+cs 2•B 2:=by
      calc σ (cs 0)•B 0 + σ (cs 1)•B 1 + σ (cs 2)•B 2
          = φ (cs 0•B 0+cs 1•B 1+cs 2•B 2):=by
            rw [hφ_add,hφ_add,hφ_smul,hφ_smul,hφ_smul,(hBC0 0).2,(hBC0 1).2,(hBC0 2).2]
        _ = φ X:=by rw [← hXeq]
        _=X:=hXC0.2
        _=cs 0•B 0+cs 1•B 1+cs 2•B 2:=hXeq
    have hdiff : ∑ i:Fin 3,(σ (cs i) - cs i)•B i=0:=by
      rw [fs3];simp only [sub_smul]
      rw [show (σ (cs 0)•B 0 - cs 0•B 0)+(σ (cs 1)•B 1 - cs 1•B 1)+(σ (cs 2)•B 2 - cs 2•B 2) =
        (σ (cs 0)•B 0 + σ (cs 1)•B 1 + σ (cs 2)•B 2) - (cs 0•B 0+cs 1•B 1+cs 2•B 2) by abel,
        hφeq,sub_self]
    have hfix:=Fintype.linearIndependent_iff.mp hBli _ hdiff
    refine ⟨cs 0,cs 1,cs 2,
      (L9 F _).mp (sub_eq_zero.mp (hfix 0)),
      (L9 F _).mp (sub_eq_zero.mp (hfix 1)),
      (L9 F _).mp (sub_eq_zero.mp (hfix 2)),hXeq⟩
  have hC0_quad_F:∀ (A:M3 K),A∈C0 → (∀ c:K,A≠c•1) →
      ∀ r s:K,A ^ 2=r•A+s•1 → r∈F∧s∈F:=by
    intro A hAC0 hAnsc r s hA2
    have hφA2 : φ (A ^ 2)=A ^ 2:=by rw [sq,hφ_mul,hAC0.2]
    have hdiff:(σ r - r)•A+(σ s - s)•(1:M3 K)=0:=by
      have h1 : σ r•A + σ s•1=r•A+s•1:=by
        calc σ r•A + σ s•1 = φ (r•A+s•1):=by rw [hφ_add,hφ_smul,hφ_smul,hAC0.2,hφ_one]
          _ = φ (A ^ 2):=by rw [← hA2]
          _=A ^ 2:=hφA2
          _=r•A+s•1:=hA2
      rw [sub_smul,sub_smul,show (σ r•A - r•A)+(σ s•1 - s•1)=(σ r•A + σ s•1) - (r•A+s•1) by abel,
        h1,sub_self]
    have hr0 : σ r - r=0:=by
      by_contra hne;apply hAnsc (-((σ s - s) / (σ r - r)))
      have h1:=congrArg ((σ r - r)⁻¹•·) hdiff;rw [smul_add,smul_smul,smul_smul,inv_mul_cancel₀ hne,one_smul,smul_zero] at h1
      rw [eq_neg_of_add_eq_zero_left h1];ext i j
      simp only [Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv];ring
    have hs0 : σ s - s=0:=by
      rw [hr0,zero_smul,zero_add] at hdiff;simpa using congrFun (congrFun hdiff 0) 0
    exact ⟨(L9 F _).mp (sub_eq_zero.mp hr0),
      (L9 F _).mp (sub_eq_zero.mp hs0)⟩
  by_cases hcyc:∃ A∈C0,∀ x y z:K,x•(1:M3 K)+y•A+z•A ^ 2=0 → x=0∧y=0∧z=0
  · obtain ⟨A,hAC0,hAind⟩:=hcyc
    obtain ⟨v,hli⟩:=L54 A hAind
    let Pmat:M3 K:=Matrix.of fun i j => (![v,A *ᵥ v,A ^ 2 *ᵥ v] j) i
    let P:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero Pmat (L3 _ hli);have hPinv:((P⁻¹ : GL (Fin 3) K):M3 K)*Pmat=1:=congrArg Units.val (inv_mul_cancel P)
    have hPP:Pmat*((P⁻¹ : GL (Fin 3) K):M3 K)=1:=congrArg Units.val (mul_inv_cancel P);let a:K:=A.det;let b:K := -L88 A;let c:K:=A.trace;obtain ⟨hcF,hcofF,haF⟩:=hC0_charpoly A hAC0;have hbF:b∈F:=F.neg_mem hcofF
    have hA3:A ^ 3=a•1+b•A+c•A ^ 2:=by
      have h:=L32 A;dsimp [a,b,c]
      ext i j;have hij:=congrFun (congrFun h i) j;simp at hij ⊢;linear_combination hij
    have hPA:A*Pmat=Pmat*comp a b c:=by
      ext i j;fin_cases j
      · simpa [Pmat,S_mo_378037.comp,mul_apply,mulVec,dotProduct,fs3] using (rfl:(A *ᵥ v) i=(A *ᵥ v) i)
      · have:(A *ᵥ (A *ᵥ v)) i=(A ^ 2 *ᵥ v) i:=by rw [mulVec_mulVec,← sq]
        simpa [Pmat,S_mo_378037.comp,mul_apply,mulVec,dotProduct,fs3] using this
      · have h3:(A *ᵥ (A ^ 2 *ᵥ v)) i=((a•v+b•(A *ᵥ v)+c•(A ^ 2 *ᵥ v)):Fin 3 → K) i:=by
          rw [mulVec_mulVec,← pow_succ',hA3,Matrix.add_mulVec,Matrix.add_mulVec,
            smul_mulVec,smul_mulVec,smul_mulVec,one_mulVec]
        simpa [Pmat,S_mo_378037.comp,mul_apply,mulVec,dotProduct,fs3,mul_comm] using h3
    have hPconjA:((P⁻¹ : GL (Fin 3) K):M3 K)*A * Pmat=comp a b c:=by
      rw [ma,hPA,← ma,hPinv,one_mul]
    have hPconjA2:((P⁻¹ : GL (Fin 3) K):M3 K)*A ^ 2*Pmat=(comp a b c) ^ 2:=by
      rw [sq,sq,← hPconjA];simp only [ma];rw [← ma Pmat,hPP,one_mul]
    have hBli:LinearIndependent K ![((1:M3 K)),A,A ^ 2]:=by
      rw [Fintype.linearIndependent_iff];intro cs hs;rw [fs3] at hs
      obtain ⟨h0,h1,h2⟩:=hAind (cs 0) (cs 1) (cs 2) (by simpa using hs)
      intro i;fin_cases i <;> assumption
    have hiff:∀ X:M3 K,
        X∈C0↔((P⁻¹ : GL (Fin 3) K):M3 K)*X * Pmat∈(Shape.cyclic a b c).ring F:=by
      intro X;constructor
      · intro hX
        obtain ⟨x,y,z,hxF,hyF,hzF,hXeq⟩:=hC0_basis3 ![1,A,A ^ 2]
          (fun i => by fin_cases i;exact hC0_one;exact hAC0;rw [sq];exact hC0_mul hAC0 hAC0) hBli X hX
        simp only [cons_val_zero,cons_val_one,Matrix.cons_val_two,head_cons,Matrix.tail_cons] at hXeq;rw [L37 F haF hbF hcF]
        refine ⟨x,y,z,hxF,hyF,hzF,?_⟩
        rw [hXeq,mul_add,mul_add,add_mul,add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
          smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,mul_one,hPinv,hPconjA,hPconjA2]
      · intro hM
        rw [L37 F haF hbF hcF] at hM;obtain ⟨x,y,z,hxF,hyF,hzF,hMeq⟩:=hM
        have hXeq:X=x•1+y•A+z•A ^ 2:=by
          have h1:=congrArg (fun M => Pmat*M * ((P⁻¹ : GL (Fin 3) K):M3 K)) hMeq
          have hL:Pmat*(((P⁻¹ : GL (Fin 3) K):M3 K)*X * Pmat) *
              ((P⁻¹ : GL (Fin 3) K):M3 K)=X:=by
            calc _=(Pmat*((P⁻¹ : GL (Fin 3) K):M3 K))*X *
                    (Pmat*((P⁻¹ : GL (Fin 3) K):M3 K)):=by simp only [ma]
              _=X:=by rw [hPP,one_mul,mul_one]
          have hR1:Pmat*comp a b c*((P⁻¹ : GL (Fin 3) K):M3 K)=A:=by
            rw [← hPA,ma,hPP,mul_one]
          have hR2:Pmat*(comp a b c) ^ 2*((P⁻¹ : GL (Fin 3) K):M3 K)=A ^ 2:=by
            rw [sq,sq,← hR1]
            calc Pmat*(comp a b c*comp a b c)*((P⁻¹ : GL (Fin 3) K):M3 K)
                = Pmat*comp a b c*(((P⁻¹ : GL (Fin 3) K):M3 K)*Pmat) *
                    comp a b c*((P⁻¹ : GL (Fin 3) K):M3 K):=by rw [hPinv,mul_one];simp only [ma]
              _=_:=by simp only [ma]
          rw [hL,mul_add,mul_add,add_mul,add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
            smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,mul_one,hPP,hR1,hR2] at h1
          exact h1
        rw [hXeq]
        exact hC0_add (hC0_add (hC0_smul hxF hC0_one) (hC0_smul hyF hAC0)) (hC0_smul hzF (by rw [sq];exact hC0_mul hAC0 hAC0))
    have hOver:(Shape.cyclic a b c).Over F:=by
      refine ⟨haF,hbF,hcF,fun hF2 ⟨ha0,habc1⟩ => ?_⟩
      let _:Fintype F:=Fintype.ofFinite F
      have hcardF:Fintype.card F=2:=by rw [← Nat.card_eq_fintype_card];exact hF2
      have hF_cases:∀ t:K,t∈F → t=0∨t=1:=by
        intro t ht
        have hsub:({(0:F),(1:F)} : Finset F)=Finset.univ:=by
          apply Finset.eq_univ_of_card
          rw [Finset.card_pair (by intro h;exact zero_ne_one (congrArg Subtype.val h)),hcardF]
        have hmem:(⟨t,ht⟩:F)∈({(0:F),(1:F)} : Finset F):=by rw [hsub];exact Finset.mem_univ _
        simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
        rcases hmem with h0 | h1
        · exact Or.inl (congrArg Subtype.val h0)
        · exact Or.inr (congrArg Subtype.val h1)
      have h2zero:(2:K)=0:=by
        rcases hF_cases (1+1) (F.add_mem F.one_mem F.one_mem) with h0 | h1
        · linear_combination h0
        · exfalso;exact one_ne_zero (by linear_combination h1)
      have hle2:Submodule.span K {X:M3 K | X∈C0∧X.det≠0} ≤
          Submodule.span K ({(1:M3 K),A+A ^ 2} : Set _):=by
        rw [Submodule.span_le];rintro X ⟨hXC0,hXdet⟩
        have hM:=(hiff X).mp hXC0;rw [L37 F haF hbF hcF] at hM;obtain ⟨x,y,z,hxF,hyF,hzF,hMeq⟩:=hM
        have hMdet:(x•(1:M3 K)+y•comp a b c+z•(comp a b c) ^ 2).det≠0:=by
          rw [← hMeq,det_mul,det_mul];exact mul_ne_zero (mul_ne_zero (isUnit_iff_isUnit_det _ |>.mp P⁻¹.isUnit).ne_zero hXdet)
            (isUnit_iff_isUnit_det _ |>.mp P.isUnit).ne_zero
        have hyz:y=z:=by
          rcases hF_cases x hxF with rfl | rfl <;> rcases hF_cases y hyF with rfl | rfl <;>
          rcases hF_cases z hzF with rfl | rfl <;> rcases hF_cases b hbF with hb0 | hb1 <;>
          rcases hF_cases c hcF with hc0 | hc1
          all_goals
            first
            | rfl
            | (exfalso;rw [ha0,hb0,hc0] at habc1;simp at habc1)
            | (exfalso;rw [ha0,hb1,hc1] at habc1;exact one_ne_zero (by linear_combination -habc1+h2zero))
            | (exfalso;apply hMdet;rw [ha0,hb0,hc1];simp [S_mo_378037.comp,sq,det_fin_three,mul_apply,fs3];try linear_combination h2zero;try linear_combination -h2zero)
            | (exfalso;apply hMdet;rw [ha0,hb1,hc0];simp [S_mo_378037.comp,sq,det_fin_three,mul_apply,fs3];try linear_combination h2zero;try linear_combination -h2zero)
        have hXeq:X=x•1+y•(A+A ^ 2):=by
          have h1:=congrArg (fun M => Pmat*M * ((P⁻¹ : GL (Fin 3) K):M3 K)) hMeq
          have hL:Pmat*(((P⁻¹ : GL (Fin 3) K):M3 K)*X * Pmat) *
              ((P⁻¹ : GL (Fin 3) K):M3 K)=X:=by
            calc _=(Pmat*((P⁻¹ : GL (Fin 3) K):M3 K))*X *
                    (Pmat*((P⁻¹ : GL (Fin 3) K):M3 K)):=by simp only [ma]
              _=X:=by rw [hPP,one_mul,mul_one]
          have hR1:Pmat*comp a b c*((P⁻¹ : GL (Fin 3) K):M3 K)=A:=by
            rw [← hPA,ma,hPP,mul_one]
          have hR2:Pmat*(comp a b c) ^ 2*((P⁻¹ : GL (Fin 3) K):M3 K)=A ^ 2:=by
            rw [sq,sq,← hR1]
            calc Pmat*(comp a b c*comp a b c)*((P⁻¹ : GL (Fin 3) K):M3 K)
                = Pmat*comp a b c*(((P⁻¹ : GL (Fin 3) K):M3 K)*Pmat) *
                    comp a b c*((P⁻¹ : GL (Fin 3) K):M3 K):=by rw [hPinv,mul_one];simp only [ma]
              _=_:=by simp only [ma]
          rw [hL,mul_add,mul_add,add_mul,add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
            smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,mul_one,hPP,hR1,hR2,← hyz,add_assoc,← smul_add] at h1
          exact h1
        rw [hXeq];exact Submodule.add_mem _ (Submodule.smul_mem _ x (Submodule.subset_span (Or.inl rfl)))
          (Submodule.smul_mem _ y (Submodule.subset_span (Or.inr rfl)))
      have hsp2:Module.finrank K (Submodule.span K ({(1:M3 K),A+A ^ 2} : Set _)) ≤ 2 :=
        L36 _ _
      have hdim3:Module.finrank K (Submodule.span K {X:M3 K | X∈C0∧X.det≠0})=3:=by
        have : {X:M3 K | X∈C0∧X.det≠0} =
            {X:M3 K | X∈S∧φ X=X∧X.det≠0} := by ext X;simp [C0,and_assoc]
        rw [this,hC0_units_span];exact hSdim
      have:=le_trans (le_of_eq hdim3.symm) (le_trans (Submodule.finrank_mono hle2) hsp2)
      omega
    exact ⟨Shape.cyclic a b c,P,hOver,hiff⟩
  ·
    push Not at hcyc
    have hno_idemp:∀ e1∈C0,e1*e1=e1 → e1≠0 → e1=1:=by
      intro e1 he1C0 he1_id he1_ne0
      by_contra he1_ne1
      let e2:=(1:M3 K) - e1;have he2C0:e2∈C0:=hC0_sub hC0_one he1C0
      have he2_id:e2*e2=e2:=by dsimp [e2];simp only [sub_mul,mul_sub,mul_one,one_mul,he1_id,sub_self,sub_zero]
      have he12:e1*e2=0:=by dsimp [e2];rw [mul_sub,mul_one,he1_id,sub_self]
      have he21:e2*e1=0:=by dsimp [e2];rw [sub_mul,one_mul,he1_id,sub_self]
      have he2_ne0:e2≠0:=fun h0 => he1_ne1 (sub_eq_zero.mp h0).symm
      have hex_out:∃ X∈C0,X∉Submodule.span K ({e1,e2} : Set _):=by
        by_contra h;push Not at h
        have hle:S.toSubmodule ≤ Submodule.span K ({e1,e2} : Set _):=by
          rw [← hC0_span,Submodule.span_le];exact h
        have hsp2:Module.finrank K (Submodule.span K ({e1,e2} : Set _)) ≤ 2:=L36 _ _
        have:=le_trans (Submodule.finrank_mono hle) hsp2
        change Module.finrank K S ≤ 2 at this;omega
      obtain ⟨X0,hX0C0,hX0out⟩:=hex_out
      have hex_pair:∃ u1 u2 B:M3 K,u1∈C0∧u2∈C0∧B∈C0 ∧
          u1+u2=1∧u1*u1=u1∧u2*u2=u2∧u1*u2=0∧u2*u1=0 ∧
          u1≠0∧u2≠0∧u1*B=0∧u2*B=B∧∀ c:K,B≠c•u2:=by
        by_cases hB2:∃ c:K,e2*X0=c•e2
        · obtain ⟨c2,hc2⟩:=hB2
          refine ⟨e2,e1,e1*X0,he2C0,he1C0,hC0_mul he1C0 hX0C0,
            by dsimp [e2];abel,he2_id,he1_id,he21,he12,he2_ne0,he1_ne0,
            by rw [← ma,he21,zero_mul],by rw [← ma,he1_id],?_⟩
          intro c1 hc1;apply hX0out
          have hXeq:X0=c1•e1+c2•e2:=by
            calc X0=(e1+e2)*X0:=by rw [show e1+e2=1 by dsimp [e2];abel,one_mul]
              _=e1*X0+e2*X0:=add_mul _ _ _
              _=c1•e1+c2•e2:=by rw [hc1,hc2]
          rw [hXeq];exact Submodule.add_mem _ (Submodule.smul_mem _ c1 (Submodule.subset_span (Or.inl rfl)))
            (Submodule.smul_mem _ c2 (Submodule.subset_span (Or.inr rfl)))
        · push Not at hB2
          exact ⟨e1,e2,e2*X0,he1C0,he2C0,hC0_mul he2C0 hX0C0,
            by dsimp [e2];abel,he1_id,he2_id,he12,he21,he1_ne0,he2_ne0,
            by rw [← ma,he12,zero_mul],by rw [← ma,he2_id],hB2⟩
      rcases hex_pair with ⟨u1,u2,B,hu1C0,hu2C0,hBC0,hu12_sum,hu1_id,hu2_id,hu12,hu21,hu1_ne,hu2_ne,hu1B,hu2B,hBnsc⟩
      have hBli:LinearIndependent K ![u1,u2,B]:=by
        rw [Fintype.linearIndependent_iff];intro cs hs;rw [fs3] at hs;simp only [cons_val_zero,cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,head_cons] at hs;have h1:=congrArg (u1 * ·) hs
        rw [mul_add,mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,hu1_id,hu12,hu1B,
          smul_zero,smul_zero,add_zero,add_zero,mul_zero] at h1
        have hc0:cs 0=0:=(smul_eq_zero.mp h1).resolve_right hu1_ne;rw [hc0,zero_smul,zero_add] at hs
        have hc2:cs 2=0:=by
          by_contra hc2ne;apply hBnsc (-(cs 1 / cs 2))
          have h2:=congrArg ((cs 2)⁻¹•·) hs;rw [smul_add,smul_smul,smul_smul,inv_mul_cancel₀ hc2ne,one_smul,smul_zero] at h2
          rw [eq_neg_of_add_eq_zero_right h2];ext i j
          simp only [Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv];ring
        rw [hc2,zero_smul,add_zero] at hs;have hc1:cs 1=0:=(smul_eq_zero.mp hs).resolve_right hu2_ne
        intro i;fin_cases i <;> assumption
      obtain ⟨c0,s,r,hc0F,hsF,hrF,hB2eq⟩:=hC0_basis3 ![u1,u2,B]
        (fun i => by fin_cases i;exact hu1C0;exact hu2C0;exact hBC0) hBli (B ^ 2) (by rw [sq];exact hC0_mul hBC0 hBC0)
      simp only [cons_val_zero,cons_val_one,Matrix.cons_val_two,head_cons,Matrix.tail_cons] at hB2eq
      have hc0_zero:c0=0:=by
        have h1:=congrArg (u1 * ·) hB2eq
        rw [sq,← ma,hu1B,zero_mul,mul_add,mul_add,Matrix.mul_smul,Matrix.mul_smul,
          Matrix.mul_smul,hu1_id,hu12,hu1B,smul_zero,smul_zero,add_zero,add_zero] at h1
        exact (smul_eq_zero.mp h1.symm).resolve_right hu1_ne
      rw [hc0_zero,zero_smul,zero_add] at hB2eq
      have hrootF:∀ t:K,t∈F → t ^ 2 - r*t - s=0:=by
        intro t htF;let At:=t•u1+B;have hAtC0:At∈C0:=hC0_add (hC0_smul htF hu1C0) hBC0
        have hAt2:At ^ 2=(t ^ 2)•u1+s•u2+r•B:=by
          dsimp [At]
          have hBu1:B*u1=0:=by rw [hScomm B hBC0.1 u1 hu1C0.1,hu1B]
          rw [sq,add_mul,mul_add,mul_add,smul_mul_assoc,Matrix.mul_smul,Matrix.mul_smul,
            smul_mul_assoc,hu1_id,hu1B,hBu1,smul_zero,add_zero,zero_add,← sq,hB2eq,smul_smul,← sq,add_assoc]
        obtain ⟨x,y,z,hrel,hne⟩:=hcyc At hAtC0
        have hcomb:(x+y * t+z * t ^ 2)•u1+(x+z * s)•u2+(y+z * r)•B=0:=by
          rw [← hrel,hAt2];dsimp [At]
          rw [show (1:M3 K)=u1+u2 from hu12_sum.symm]
          ext i j;simp;ring
        have hcs:=Fintype.linearIndependent_iff.mp hBli ![x+y * t+z * t ^ 2,x+z * s,y+z * r] (by
          rw [fs3];simpa using hcomb)
        have h0:x+y * t+z * t ^ 2=0:=hcs 0;have h1:x+z * s=0:=hcs 1;have h2:y+z * r=0:=hcs 2
        have hz:z≠0:=by
          intro hz0;rw [hz0,zero_mul,add_zero] at h1 h2
          exact hne h1 h2 hz0
        exact (mul_eq_zero.mp (show z*(t ^ 2 - r*t - s)=0 by linear_combination h0 - h1 - t*h2)).resolve_left hz
      have hs0:s=0:=by have:=hrootF 0 F.zero_mem;simpa using this
      have hr1:r=1:=by have:=hrootF 1 F.one_mem;rw [hs0] at this;linear_combination -this
      have hF2:∀ t:K,t∈F → t=0∨t=1:=by
        intro t htF;have h1:=hrootF t htF;rw [hs0,hr1] at h1
        have h2:t*(t - 1)=0:=by linear_combination h1
        rcases mul_eq_zero.mp h2 with h0 | h1';exact Or.inl h0;exact Or.inr (sub_eq_zero.mp h1')
      have hB_id:B*B=B:=by rw [← sq,hB2eq,hs0,hr1,zero_smul,one_smul,zero_add]
      have hle1:Submodule.span K {X:M3 K | X∈C0∧X.det≠0} ≤
          Submodule.span K ({(1:M3 K)} : Set _):=by
        rw [Submodule.span_le];rintro X ⟨hXC0,hXdet⟩
        obtain ⟨a1,a2,a3,ha1F,ha2F,ha3F,hXeq⟩:=hC0_basis3 ![u1,u2,B]
          (fun i => by fin_cases i;exact hu1C0;exact hu2C0;exact hBC0) hBli X hXC0
        simp only [cons_val_zero,cons_val_one,Matrix.cons_val_two,head_cons,Matrix.tail_cons] at hXeq;let Xu:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero X hXdet
        have hXuinv:((Xu⁻¹ : GL (Fin 3) K):M3 K)*X=1:=congrArg Units.val (inv_mul_cancel Xu)
        have ha1:a1=1:=(hF2 a1 ha1F).resolve_left fun h0 => by
          have hXu1:X*u1=0:=by
            rw [hXeq,h0,zero_smul,zero_add,add_mul,smul_mul_assoc,smul_mul_assoc,hu21,
              show B*u1=0 by rw [hScomm B hBC0.1 u1 hu1C0.1,hu1B]]
            simp only [smul_zero,add_zero]
          have:=congrArg (((Xu⁻¹ : GL (Fin 3) K):M3 K) * ·) hXu1
          rw [← ma,hXuinv,one_mul,mul_zero] at this;exact hu1_ne this
        have ha2:a2=1:=(hF2 a2 ha2F).resolve_left fun h0 => by
          have hXu2:X*(u2 - B)=0:=by
            rw [hXeq,h0,zero_smul,add_zero,add_mul,mul_sub,mul_sub,smul_mul_assoc,smul_mul_assoc,
              smul_mul_assoc,smul_mul_assoc,hu12,hu1B,show B*u2=B by rw [hScomm B hBC0.1 u2 hu2C0.1,hu2B],
              hB_id]
            simp only [smul_zero,sub_self,zero_add]
          have hu2B_ne:u2 - B≠0:=fun h => hBnsc 1 (by rw [one_smul];exact (sub_eq_zero.mp h).symm)
          have:=congrArg (((Xu⁻¹ : GL (Fin 3) K):M3 K) * ·) hXu2
          rw [← ma,hXuinv,one_mul,mul_zero] at this;exact hu2B_ne this
        have ha3:a3=0:=(hF2 a3 ha3F).resolve_right fun h1 => by
          have h2zero:(1:K)+1=0:=(hF2 (1+1) (F.add_mem F.one_mem F.one_mem)).resolve_right fun h =>
            one_ne_zero (add_left_cancel (show (1:K)+1=1+0 by simpa using h))
          have hXB:X*B=0:=by
            rw [hXeq,ha1,ha2,h1,one_smul,one_smul,one_smul,add_mul,add_mul,hu1B,hu2B,hB_id,zero_add,
              show B+B=((1:K)+1)•B by rw [add_smul,one_smul],h2zero,zero_smul]
          have hBne0:B≠0:=fun h => hBnsc 0 (by simpa using h)
          have:=congrArg (((Xu⁻¹ : GL (Fin 3) K):M3 K) * ·) hXB
          rw [← ma,hXuinv,one_mul,mul_zero] at this;exact hBne0 this
        have hX1:X=1:=by rw [hXeq,ha1,ha2,ha3,one_smul,one_smul,zero_smul,add_zero,hu12_sum]
        rw [hX1];exact Submodule.subset_span rfl
      have hdim3:Module.finrank K (Submodule.span K {X:M3 K | X∈C0∧X.det≠0})=3:=by
        have : {X:M3 K | X∈C0∧X.det≠0} =
            {X:M3 K | X∈S∧φ X=X∧X.det≠0} := by ext X;simp [C0,and_assoc]
        rw [this,hC0_units_span];exact hSdim
      have hsp1:Module.finrank K (Submodule.span K ({(1:M3 K)} : Set _)) ≤ 1:=by
        simpa [Fintype.card_unique] using finrank_span_le_card (R:=K) ({(1:M3 K)} : Set _)
      have:=le_trans (le_of_eq hdim3.symm) (le_trans (Submodule.finrank_mono hle1) hsp1)
      omega
    have hnilp:∀ A∈C0,∃ t:K,t∈F∧(A - t•(1:M3 K)) ^ 2=0:=by
      intro A hAC0
      by_cases hsc:∃ c:K,A=c•1
      · obtain ⟨c,rfl⟩:=hsc
        have hcF:c∈F:=by
          have h1 : σ c•(1:M3 K)=c•1:=by
            conv_lhs => rw [← hφ_one]
            rw [← hφ_smul];exact hAC0.2
          exact (L9 F c).mp (by simpa using congrFun (congrFun h1 0) 0)
        exact ⟨c,hcF,by simp⟩
      · push Not at hsc
        obtain ⟨x,y,z,hrel,hne⟩:=hcyc A hAC0
        have hz:z≠0:=by
          intro hz0;rw [hz0,zero_smul,add_zero] at hrel
          by_cases hy0:y=0
          · rw [hy0,zero_smul,add_zero] at hrel
            exact hne (by simpa using congrFun (congrFun hrel 0) 0) hy0 hz0
          · apply hsc (-(x / y))
            have h1:=congrArg (y⁻¹•·) hrel;rw [smul_add,smul_smul,smul_smul,inv_mul_cancel₀ hy0,one_smul,smul_zero] at h1
            rw [eq_neg_of_add_eq_zero_right h1];ext i j
            simp only [Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv];ring
        let r := -(y / z);let s := -(x / z)
        have hA2:A ^ 2=r•A+s•1:=by
          dsimp [r,s];ext i j;have hij:=congrFun (congrFun hrel i) j
          simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at hij ⊢
          field_simp [hz];linear_combination hij
        obtain ⟨hrF,hsF⟩:=hC0_quad_F A hAC0 hsc r s hA2;let t0:=A.trace - r;have ht0F:t0∈F:=F.sub_mem (hC0_charpoly A hAC0).1 hrF
        have ht0_root:t0 ^ 2 - r*t0 - s=0:=by
          by_contra ht0
          have hinv:(A+(t0 - r)•1)*(A - t0•1)=(-(t0 ^ 2 - r*t0 - s))•1:=by
            rw [add_mul,mul_sub,mul_sub,smul_mul_assoc,Matrix.mul_smul,Matrix.mul_smul,smul_mul_assoc,
              one_mul,mul_one,← sq,hA2,smul_smul];ext i j;simp;ring
          have hdet_ne:(A - t0•(1:M3 K)).det≠0:=by
            intro hd0;have:=congrArg Matrix.det hinv
            rw [det_mul,hd0,mul_zero,det_smul,Fintype.card_fin,det_one,mul_one] at this;exact neg_ne_zero.mpr ht0 (eq_zero_of_pow_eq_zero this.symm)
          have hA3:A ^ 3=(r ^ 2+s)•A+(r*s)•1:=by
            rw [pow_succ',hA2,mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_one,← sq,hA2];ext i j;simp;ring
          have hch:=L32 A;rw [hA3,hA2] at hch
          have hlin:(r*s - A.trace*s - A.det)•(1:M3 K) +
              (r ^ 2+s - A.trace*r + L88 A)•A=0:=by rw [← hch];ext i j;simp;ring
          have hc1:r ^ 2+s - A.trace*r + L88 A=0:=by
            set d1:=r ^ 2+s - A.trace*r + L88 A
            set d0:=r*s - A.trace*s - A.det
            by_contra hne1;apply hsc (-(d0 / d1))
            have h1:=congrArg (d1⁻¹•·) hlin;rw [smul_add,smul_smul,smul_smul,inv_mul_cancel₀ hne1,one_smul,smul_zero] at h1
            rw [eq_neg_of_add_eq_zero_right h1];ext i j
            simp only [Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv];ring
          have hc0:r*s - A.trace*s - A.det=0:=by
            rw [hc1,zero_smul,add_zero] at hlin;simpa using congrFun (congrFun hlin 0) 0
          have hdet0:(A - t0•(1:M3 K)).det=0:=by
            have h1:=L39 (-t0) A
            rw [show (-t0)•(1:M3 K)+A=A - t0•1 by ext i j;simp;ring] at h1
            rw [h1];dsimp [t0];linear_combination -(A.trace - r)*hc1 - hc0
          exact hdet_ne hdet0
        let t1:=r - t0;have ht1F:t1∈F:=F.sub_mem hrF ht0F
        have hfac:(A - t0•(1:M3 K))*(A - t1•1)=0:=by
          have hseq:s = -(t0*t1):=by dsimp [t1];linear_combination -ht0_root
          rw [L76,hA2];ext i j;simp [hseq,t1]
        by_cases h01:t0=t1
        · exact ⟨t0,ht0F,by rw [sq];simpa [← h01] using hfac⟩
        · exfalso
          let e1:M3 K:=(t0 - t1)⁻¹•(A - t1•1);have hne01:t0 - t1≠0:=sub_ne_zero.mpr h01;have he1C0:e1∈C0:=hC0_smul (F.inv_mem (F.sub_mem ht0F ht1F)) (hC0_sub hAC0 (hC0_smul ht1F hC0_one))
          have he1_id:e1*e1=e1:=by
            have h1:(A - t1•1)*(A - t1•1)=(t0 - t1)•(A - t1•1):=by
              have hsub:A - t1•1=(A - t0•1)+(t0 - t1)•1:=by ext i j;simp;ring
              conv_lhs => lhs;rw [hsub]
              rw [add_mul,hfac,zero_add,smul_mul_assoc,one_mul]
            dsimp [e1];rw [smul_mul_assoc,Matrix.mul_smul,h1,smul_smul,smul_smul,mul_assoc,inv_mul_cancel₀ hne01,mul_one]
          have hsc_e1:(t0 - t1)•e1=A - t1•1:=by dsimp [e1];rw [smul_smul,mul_inv_cancel₀ hne01,one_smul]
          have he1_ne0:e1≠0:=fun h0 => hsc t1 (sub_eq_zero.mp (by rw [← hsc_e1,h0,smul_zero]))
          have he1_ne1:e1≠1:=fun h1 => hsc t0 (by
            have h2:A - t1•1=(t0 - t1)•1:=by rw [← hsc_e1,h1]
            ext i j;have hij:=congrFun (congrFun h2 i) j
            simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at hij ⊢;linear_combination hij)
          exact he1_ne1 (hno_idemp e1 he1C0 he1_id he1_ne0)
    have hex_N1:∃ N1∈C0,N1≠0∧N1 ^ 2=0:=by
      have hexA1:∃ A1∈C0,∀ c:K,A1≠c•1:=by
        by_contra h;push Not at h
        have hle:S.toSubmodule ≤ Submodule.span K ({(1:M3 K)} : Set _):=by
          rw [← hC0_span,Submodule.span_le];intro A hA;obtain ⟨c,rfl⟩:=h A hA;exact Submodule.mem_span_singleton.mpr ⟨c,rfl⟩
        have hsp1:Module.finrank K (Submodule.span K ({(1:M3 K)} : Set _)) ≤ 1 :=
          L21 _
        have:=le_trans (Submodule.finrank_mono hle) hsp1;change Module.finrank K S ≤ 1 at this;omega
      obtain ⟨A1,hA1C0,hA1nsc⟩:=hexA1;obtain ⟨t1,ht1F,ht1⟩:=hnilp A1 hA1C0
      exact ⟨A1 - t1•1,hC0_sub hA1C0 (hC0_smul ht1F hC0_one),fun h => hA1nsc t1 (sub_eq_zero.mp h),ht1⟩
    obtain ⟨N1,hN1C0,hN1ne,hN1sq⟩:=hex_N1
    have hex_N2:∃ N2∈C0,N2 ^ 2=0∧N2∉Submodule.span K ({(1:M3 K),N1} : Set _):=by
      have hexA2:∃ A2∈C0,A2∉Submodule.span K ({(1:M3 K),N1} : Set _):=by
        by_contra h;push Not at h
        have hle:S.toSubmodule ≤ Submodule.span K ({(1:M3 K),N1} : Set _):=by
          rw [← hC0_span,Submodule.span_le];exact h
        have hsp2:Module.finrank K (Submodule.span K ({(1:M3 K),N1} : Set _)) ≤ 2 :=
          L36 _ _
        have:=le_trans (Submodule.finrank_mono hle) hsp2;change Module.finrank K S ≤ 2 at this;omega
      obtain ⟨A2,hA2C0,hA2out⟩:=hexA2;obtain ⟨t2,ht2F,ht2⟩:=hnilp A2 hA2C0
      refine ⟨A2 - t2•1,hC0_sub hA2C0 (hC0_smul ht2F hC0_one),ht2,fun hmem => hA2out ?_⟩
      rw [show A2=(A2 - t2•1)+t2•1 by abel]
      exact Submodule.add_mem _ hmem (Submodule.smul_mem _ t2 (Submodule.subset_span (Or.inl rfl)))
    obtain ⟨N2,hN2C0,hN2sq,hN2out⟩:=hex_N2
    have hBli:LinearIndependent K ![((1:M3 K)),N1,N2]:=by
      rw [Fintype.linearIndependent_iff];intro cs hs;rw [fs3] at hs;simp only [cons_val_zero,cons_val_one,Matrix.cons_val_two,Matrix.tail_cons,head_cons] at hs
      have hc2:cs 2=0:=by
        by_contra hc2ne;apply hN2out
        have h1:=congrArg ((cs 2)⁻¹•·) hs;rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,inv_mul_cancel₀ hc2ne,one_smul,smul_zero] at h1
        have hN2eq:N2=(-(cs 2)⁻¹*cs 0)•1+(-(cs 2)⁻¹*cs 1)•N1:=by
          rw [eq_neg_of_add_eq_zero_right h1];ext i j;simp;ring
        rw [hN2eq];exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
      rw [hc2,zero_smul,add_zero] at hs
      have hc0:cs 0=0:=by
        have hmul:=congrArg (N1 * ·) hs;rw [mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_one,← sq,hN1sq,smul_zero,add_zero,mul_zero] at hmul;exact (smul_eq_zero.mp hmul).resolve_right hN1ne
      rw [hc0,zero_smul,zero_add] at hs;have hc1:cs 1=0:=(smul_eq_zero.mp hs).resolve_right hN1ne
      intro i;fin_cases i <;> assumption
    have hN12_zero:N1*N2=0:=by
      by_contra hne
      obtain ⟨a0,b0,c0,_,_,_,hprod⟩:=hC0_basis3 ![1,N1,N2]
        (fun i => by fin_cases i;exact hC0_one;exact hN1C0;exact hN2C0) hBli (N1*N2) (hC0_mul hN1C0 hN2C0)
      simp only [cons_val_zero,cons_val_one,Matrix.cons_val_two,head_cons,Matrix.tail_cons] at hprod;have hcomm12:N1*N2=N2*N1:=hScomm N1 hN1C0.1 N2 hN2C0.1
      have hsq12:(N1*N2)*(N1*N2)=0:=by
        calc (N1*N2)*(N1*N2)=(N1*N1)*(N2*N2):=by
              simp only [ma];rw [← ma N2 N1,← hcomm12,ma]
          _=0:=by rw [← sq,hN1sq,zero_mul]
      have ha0:a0=0:=by
        have h1:=congrArg ((N1*N2) * ·) hprod
        rw [hsq12,mul_add,mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,mul_one,
          show (N1*N2)*N1=0 by rw [hcomm12,ma,← sq,hN1sq,mul_zero],
          show (N1*N2)*N2=0 by rw [ma,← sq,hN2sq,mul_zero],
          smul_zero,smul_zero,add_zero,add_zero] at h1
        exact (smul_eq_zero.mp h1.symm).resolve_right hne
      rw [ha0,zero_smul,zero_add] at hprod
      have hc0:c0=0:=by
        have h1:=congrArg (N1 * ·) hprod
        rw [← ma,← sq,hN1sq,zero_mul,mul_add,Matrix.mul_smul,Matrix.mul_smul,
          ← sq,hN1sq,smul_zero,zero_add] at h1
        exact (smul_eq_zero.mp h1.symm).resolve_right hne
      have hb0:b0=0:=by
        have h1:=congrArg (· * N2) hprod
        rw [ma,← sq,hN2sq,mul_zero,add_mul,smul_mul_assoc,smul_mul_assoc,
          ← sq,hN2sq,smul_zero,add_zero] at h1
        exact (smul_eq_zero.mp h1.symm).resolve_right hne
      rw [hb0,hc0,zero_smul,zero_smul,add_zero] at hprod;exact hne hprod
    have hex_v2:∃ v2:Fin 3 → K,N1 *ᵥ v2≠0:=by
      by_contra h;push Not at h;apply hN1ne;ext i j
      simpa [mulVec,dotProduct,Pi.single_apply] using congrFun (h (Pi.single j 1)) i
    obtain ⟨v2,hv2ne⟩:=hex_v2;let v0:=N1 *ᵥ v2
    have hNv0:N1 *ᵥ v0=0:=by dsimp [v0];rw [mulVec_mulVec,← sq,hN1sq,zero_mulVec]
    let fN:(Fin 3 → K) →ₗ[K] (Fin 3 → K):=Matrix.toLin' N1
    have hker_dim:2 ≤ Module.finrank K (LinearMap.ker fN):=by
      have hrg_le:LinearMap.range fN ≤ LinearMap.ker fN:=by
        rintro _ ⟨w,rfl⟩;rw [LinearMap.mem_ker];change N1 *ᵥ (N1 *ᵥ w)=0;rw [mulVec_mulVec,← sq,hN1sq,zero_mulVec]
      have h1:=LinearMap.finrank_range_add_finrank_ker fN;have h2:=Submodule.finrank_mono hrg_le;rw [Module.finrank_pi,Fintype.card_fin] at h1;omega
    have hex_v1:∃ v1:Fin 3 → K,N1 *ᵥ v1=0∧∀ c:K,v1≠c•v0:=by
      by_contra h;push Not at h
      have hle1:LinearMap.ker fN ≤ Submodule.span K {v0} := by
        intro w hw;obtain ⟨c,rfl⟩:=h w hw;exact Submodule.mem_span_singleton.mpr ⟨c,rfl⟩
      have hsp1:Module.finrank K (Submodule.span K ({v0} : Set (Fin 3 → K))) ≤ 1 :=
        L21 v0
      have:=le_trans hker_dim (le_trans (Submodule.finrank_mono hle1) hsp1);omega
    obtain ⟨v1,hNv1,hv1_ind⟩:=hex_v1
    have hli_v:LinearIndependent K ![v0,v1,v2] :=
      L96 N1 v0 v1 v2 hNv0 hNv1 rfl hv2ne hv1_ind
    let Pmat:M3 K:=Matrix.of fun i j => (![v0,v1,v2] j) i
    let P1:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero Pmat (L3 _ hli_v);have hP1inv:((P1⁻¹ : GL (Fin 3) K):M3 K)*Pmat=1:=congrArg Units.val (inv_mul_cancel P1)
    have hP1P:Pmat*((P1⁻¹ : GL (Fin 3) K):M3 K)=1:=congrArg Units.val (mul_inv_cancel P1);let M1:=((P1⁻¹ : GL (Fin 3) K):M3 K)*N1*Pmat;let M2:=((P1⁻¹ : GL (Fin 3) K):M3 K)*N2*Pmat
    have hM1:M1=E13 K:=by
      have h1:N1*Pmat=Pmat*E13 K:=L35 N1 v0 v1 v2 hNv0 hNv1 rfl;dsimp [M1];rw [ma,h1,← ma,hP1inv,one_mul]
    have hM2_form:∃ u v w:K,M2 = !![0,u,v;0,0,w;0,0,0]∧u*w=0:=by
      have h12:E13 K*M2=0:=by
        rw [← hM1];dsimp [M1,M2];simp only [ma];rw [← ma Pmat,hP1P,one_mul,← ma N1,hN12_zero,zero_mul,mul_zero]
      have h21:M2*E13 K=0:=by
        rw [← hM1];dsimp [M1,M2];simp only [ma];rw [← ma Pmat,hP1P,one_mul,← ma N2,hScomm N2 hN2C0.1 N1 hN1C0.1,hN12_zero,zero_mul,mul_zero]
      have hsq:M2 ^ 2=0:=by
        rw [sq];dsimp [M2];simp only [ma];rw [← ma Pmat,hP1P,one_mul,← ma N2,← sq,hN2sq,zero_mul,mul_zero]
      exact L44 M2 h12 h21 hsq
    obtain ⟨u,v,w,hM2eq,huw0⟩:=hM2_form
    have hfinish:∀ (T:Shape K) (Q:GL (Fin 3) K) (B1 B2:M3 K),
        (∀ x y z:K,x∈F → y∈F → z∈F → x•1+y•B1+z•B2∈T.ring F) →
        (∀ M∈T.ring F,∃ x y z:K,x∈F∧y∈F∧z∈F∧M=x•1+y•B1+z•B2) →
        ((Q⁻¹ : GL (Fin 3) K):M3 K)*E13 K*(Q:M3 K)=B1 →
        ((Q⁻¹ : GL (Fin 3) K):M3 K)*M2*(Q:M3 K)=B2 →
        T.Over F →
        ∃ (T':Shape K) (P:GL (Fin 3) K),T'.Over F ∧
          ∀ X:M3 K,X∈C0 ↔
            ((P⁻¹ : GL (Fin 3) K):M3 K)*X * (P:M3 K)∈T'.ring F:=by
      intro T Q B1 B2 hto hfrom hQB1 hQB2 hTOver;let P:GL (Fin 3) K:=P1*Q
      have hPinv':((P⁻¹ : GL (Fin 3) K):M3 K)*(P:M3 K)=1 :=
        congrArg Units.val (inv_mul_cancel P)
      have hPP':(P:M3 K)*((P⁻¹ : GL (Fin 3) K):M3 K)=1 :=
        congrArg Units.val (mul_inv_cancel P)
      have hPN1:((P⁻¹ : GL (Fin 3) K):M3 K)*N1*(P:M3 K)=B1:=by
        dsimp [P];rw [_root_.mul_inv_rev,uvm]
        calc _=((Q⁻¹ : GL (Fin 3) K):M3 K)*M1*(Q:M3 K):=by
              dsimp [M1,P1];simp only [ma];rfl
          _=B1:=by rw [hM1,hQB1]
      have hPN2:((P⁻¹ : GL (Fin 3) K):M3 K)*N2*(P:M3 K)=B2:=by
        dsimp [P];rw [_root_.mul_inv_rev,uvm]
        calc _=((Q⁻¹ : GL (Fin 3) K):M3 K)*M2*(Q:M3 K):=by
              dsimp [M2,P1];simp only [ma];rfl
          _=B2:=hQB2
      refine ⟨T,P,hTOver,fun X => ⟨fun hX => ?_,fun hM => ?_⟩⟩
      · obtain ⟨x,y,z,hxF,hyF,hzF,hXeq⟩:=hC0_basis3 ![1,N1,N2]
          (fun i => by fin_cases i;exact hC0_one;exact hN1C0;exact hN2C0) hBli X hX
        simp only [cons_val_zero,cons_val_one,Matrix.cons_val_two,head_cons,Matrix.tail_cons] at hXeq
        rw [hXeq,mul_add,mul_add,add_mul,add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
          smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,mul_one,hPinv',hPN1,hPN2]
        exact hto x y z hxF hyF hzF
      · obtain ⟨x,y,z,hxF,hyF,hzF,hMeq⟩:=hfrom _ hM
        have hXeq:X=x•1+y•N1+z•N2:=by
          have h1:=congrArg (fun M => (P:M3 K)*M * ((P⁻¹ : GL (Fin 3) K):M3 K)) hMeq
          have hL:(P:M3 K)*(((P⁻¹ : GL (Fin 3) K):M3 K)*X *
              (P:M3 K))*((P⁻¹ : GL (Fin 3) K):M3 K)=X:=by
            calc _=((P:M3 K)*((P⁻¹ : GL (Fin 3) K):M3 K))*X *
                    ((P:M3 K)*((P⁻¹ : GL (Fin 3) K):M3 K)):=by simp only [ma]
              _=X:=by rw [hPP',one_mul,mul_one]
          have hR1:(P:M3 K)*B1*((P⁻¹ : GL (Fin 3) K):M3 K)=N1:=by
            rw [← hPN1]
            calc _=((P:M3 K)*((P⁻¹ : GL (Fin 3) K):M3 K))*N1 *
                    ((P:M3 K)*((P⁻¹ : GL (Fin 3) K):M3 K)):=by simp only [ma]
              _=N1:=by rw [hPP',one_mul,mul_one]
          have hR2:(P:M3 K)*B2*((P⁻¹ : GL (Fin 3) K):M3 K)=N2:=by
            rw [← hPN2]
            calc _=((P:M3 K)*((P⁻¹ : GL (Fin 3) K):M3 K))*N2 *
                    ((P:M3 K)*((P⁻¹ : GL (Fin 3) K):M3 K)):=by simp only [ma]
              _=N2:=by rw [hPP',one_mul,mul_one]
          rw [hL,mul_add,mul_add,add_mul,add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
            smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,mul_one,hPP',hR1,hR2] at h1
          exact h1
        rw [hXeq];exact hC0_add (hC0_add (hC0_smul hxF hC0_one) (hC0_smul hyF hN1C0)) (hC0_smul hzF hN2C0)
    by_cases hu0:u=0
    · have hwne:w≠0:=by
        intro hw0;apply hN2out
        have hM2v:M2=v•E13 K:=by rw [hM2eq,hu0,hw0];ext i j;fin_cases i <;> fin_cases j <;> simp [E13]
        have hN2eq:N2=v•N1:=by
          have h1:=congrArg (fun M => Pmat*M * ((P1⁻¹ : GL (Fin 3) K):M3 K)) hM2v
          rw [← hM1] at h1;dsimp [M1,M2] at h1
          have hL:∀ Z:M3 K,
              Pmat*(((P1⁻¹ : GL (Fin 3) K):M3 K)*Z * Pmat) *
              ((P1⁻¹ : GL (Fin 3) K):M3 K)=Z:=fun Z => by
            calc _=(Pmat*((P1⁻¹ : GL (Fin 3) K):M3 K))*Z *
                    (Pmat*((P1⁻¹ : GL (Fin 3) K):M3 K)):=by simp only [ma]
              _=Z:=by rw [hP1P,one_mul,mul_one]
          rw [Matrix.mul_smul,smul_mul_assoc,hL N2,hL N1] at h1;exact h1
        rw [hN2eq];exact Submodule.smul_mem _ v (Submodule.subset_span (Or.inr rfl))
      let Qmat:M3 K := !![1,v,0;0,w,0;0,0,1]
      have hQdet:Qmat.det≠0:=by simpa [Qmat,det_fin_three] using hwne
      let Q:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero Qmat hQdet;have hQinv:((Q⁻¹ : GL (Fin 3) K):M3 K)*Qmat=1:=congrArg Units.val (inv_mul_cancel Q)
      refine hfinish Shape.col Q (E13 K) (E23 K)
        (fun x y z hx hy hz => by
          rw [L62 F];refine ⟨x,y,z,hx,hy,hz,?_⟩
          ext i j;fin_cases i <;> fin_cases j <;> simp [E13,E23])
        (fun M hM => by
          rw [L62 F] at hM;obtain ⟨x,y,z,hx,hy,hz,hMeq⟩:=hM
          refine ⟨x,y,z,hx,hy,hz,?_⟩;rw [hMeq];ext i j;fin_cases i <;> fin_cases j <;> simp [E13,E23])
        ?_ ?_ trivial
      · have h1:E13 K*Qmat=Qmat*E13 K:=by
          ext i j;fin_cases i <;> fin_cases j <;> simp [E13,Qmat,mul_apply,fs3]
        change ((Q⁻¹ : GL (Fin 3) K):M3 K)*E13 K*Qmat=E13 K;rw [ma,h1,← ma,hQinv,one_mul]
      · have h1:M2*Qmat=Qmat*E23 K:=by
          rw [hM2eq,hu0];ext i j;fin_cases i <;> fin_cases j <;> simp [E23,Qmat,mul_apply,fs3]
        change ((Q⁻¹ : GL (Fin 3) K):M3 K)*M2*Qmat=E23 K;rw [ma,h1,← ma,hQinv,one_mul]
    · have hw0:w=0:=(mul_eq_zero.mp huw0).resolve_left hu0
      let Qmat:M3 K := !![1,0,0;0,u⁻¹,-(v / u);0,0,1]
      have hQdet:Qmat.det≠0:=by simpa [Qmat,det_fin_three] using inv_ne_zero hu0
      let Q:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero Qmat hQdet;have hQinv:((Q⁻¹ : GL (Fin 3) K):M3 K)*Qmat=1:=congrArg Units.val (inv_mul_cancel Q)
      refine hfinish Shape.row Q (E13 K) (E12 K)
        (fun x y z hx hy hz => by
          rw [L63 F];refine ⟨x,z,y,hx,hz,hy,?_⟩
          ext i j;fin_cases i <;> fin_cases j <;> simp [E12,E13])
        (fun M hM => by
          rw [L63 F] at hM;obtain ⟨x,y,z,hx,hy,hz,hMeq⟩:=hM
          refine ⟨x,z,y,hx,hz,hy,?_⟩;rw [hMeq];ext i j;fin_cases i <;> fin_cases j <;> simp [E12,E13])
        ?_ ?_ trivial
      · have h1:E13 K*Qmat=Qmat*E13 K:=by
          ext i j;fin_cases i <;> fin_cases j <;> simp [E13,Qmat,mul_apply,fs3]
        change ((Q⁻¹ : GL (Fin 3) K):M3 K)*E13 K*Qmat=E13 K;rw [ma,h1,← ma,hQinv,one_mul]
      · have h1:M2*Qmat=Qmat*E12 K:=by
          rw [hM2eq,hw0];ext i j;fin_cases i <;> fin_cases j <;>
            simp [E12,Qmat,mul_apply,fs3] <;> field_simp [hu0] <;> ring
        change ((Q⁻¹ : GL (Fin 3) K):M3 K)*M2*Qmat=E12 K;rw [ma,h1,← ma,hQinv,one_mul]
lemma L64 [Finite K] {A:Subgroup (PGammaL K)} (hA:IsMaxAbelian A)
    (hcommA0:∀ b₁ b₂:GL (Fin 3) K,elt b₁ 1∈A → elt b₂ 1∈A → b₁*b₂=b₂*b₁) :
    ∃ e:Entry K,e.Valid∧IsConjSubgroup A e.toSubgroup:=by
  classical
  let _:Fintype K:=Fintype.ofFinite K;let H:Subgroup (RingAut K):=A.map SemidirectProduct.rightHom;let F:Subfield K:=L89 H
  set σ := L103 F
  set r:=orderOf σ
  have hH:H=Subgroup.zpowers σ := L0 H
  have hσH : σ∈H:=by rw [hH];exact Subgroup.mem_zpowers σ
  obtain ⟨x0,hx0A,hx0r⟩:=hσH;obtain ⟨g0,hg0_eq⟩:=L83 x0
  have hg0A:elt g0 σ∈A:=by
    have hr:x0.right = σ := hx0r;rwa [hg0_eq,hr] at hx0A
  let A0:Set (M3 K) := {M | ∃ b:GL (Fin 3) K,elt b 1∈A∧M=b};have hA0_one:(1:M3 K)∈A0:=⟨1,A.one_mem,rfl⟩
  have hA0_mul:∀ {M₁ M₂},M₁∈A0 → M₂∈A0 → M₁*M₂∈A0:=by
    rintro _ _ ⟨b₁,hb₁,rfl⟩ ⟨b₂,hb₂,rfl⟩
    refine ⟨b₁*b₂,?_,rfl⟩
    have:elt (b₁*b₂) 1=elt b₁ 1*elt b₂ 1:=by simp [L131,L90]
    rw [this];exact A.mul_mem hb₁ hb₂
  have hA0_comm:∀ {M₁ M₂},M₁∈A0 → M₂∈A0 → M₁*M₂=M₂*M₁:=by
    rintro _ _ ⟨b₁,hb₁,rfl⟩ ⟨b₂,hb₂,rfl⟩;exact congrArg Units.val (hcommA0 b₁ b₂ hb₁ hb₂)
  let S:Subalgebra K (M3 K) :=
    { carrier:=(Submodule.span K A0:Set (M3 K))
      zero_mem':=Submodule.zero_mem _
      add_mem':=fun ha hb => Submodule.add_mem _ ha hb
      one_mem':=Submodule.subset_span hA0_one
      mul_mem':=fun {X Y} hX hY => by
        refine Submodule.span_induction (p:=fun X _ => X*Y∈Submodule.span K A0) ?_ ?_ ?_ ?_ hX
        · intro M₁ hM₁
          refine Submodule.span_induction (p:=fun Y _ => M₁*Y∈Submodule.span K A0) ?_ ?_ ?_ ?_ hY
          · intro M₂ hM₂;exact Submodule.subset_span (hA0_mul hM₁ hM₂)
          · rw [mul_zero];exact Submodule.zero_mem _
          · intro Y₁ Y₂ _ _ h1 h2;rw [mul_add];exact Submodule.add_mem _ h1 h2
          · intro c Y₁ _ h1;rw [Matrix.mul_smul];exact Submodule.smul_mem _ c h1
        · rw [zero_mul];exact Submodule.zero_mem _
        · intro X₁ X₂ _ _ h1 h2;rw [add_mul];exact Submodule.add_mem _ h1 h2
        · intro c X₁ _ h1;rw [smul_mul_assoc];exact Submodule.smul_mem _ c h1
      algebraMap_mem':=fun c => by
        change scalar (Fin 3) c∈Submodule.span K A0
        rw [show scalar (Fin 3) c=c•(1:M3 K) by ext i j;simp [scalar_apply,Matrix.one_apply,diagonal_apply]]
        exact Submodule.smul_mem _ c (Submodule.subset_span hA0_one) }
  have hScomm:∀ X∈S,∀ Y∈S,X*Y=Y*X:=by
    intro X hX Y hY
    refine Submodule.span_induction (p:=fun X _ => X*Y=Y*X) ?_ ?_ ?_ ?_ hX
    · intro M₁ hM₁
      refine Submodule.span_induction (p:=fun Y _ => M₁*Y=Y*M₁) ?_ ?_ ?_ ?_ hY
      · intro M₂ hM₂;exact hA0_comm hM₁ hM₂
      · simp
      · intro Y₁ Y₂ _ _ h1 h2;rw [mul_add,add_mul,h1,h2]
      · intro c Y₁ _ h1;rw [Matrix.mul_smul,smul_mul_assoc,h1]
    · simp
    · intro X₁ X₂ _ _ h1 h2;rw [add_mul,mul_add,h1,h2]
    · intro c X₁ _ h1;rw [smul_mul_assoc,Matrix.mul_smul,h1]
  let CK:Subalgebra K (M3 K) :=
    { carrier := {X | ∀ B∈S,X*B=B*X}
      one_mem':=fun B _ => by simp
      mul_mem':=fun {X Y} hX hY B hB => by rw [ma,hY B hB,← ma,hX B hB,ma]
      zero_mem':=fun B _ => by simp
      add_mem':=fun {X Y} hX hY B hB => by rw [add_mul,mul_add,hX B hB,hY B hB]
      algebraMap_mem':=fun c B _ => by
        change scalar (Fin 3) c*B=B*scalar (Fin 3) c
        rw [L40,L45] }
  have hS_le_CK:S ≤ CK:=fun X hX B hB => hScomm X hX B hB
  let φ : M3 K → M3 K :=
    fun X => (g0:M3 K)*X.map σ * ((g0⁻¹ : GL (Fin 3) K):M3 K)
  have hg0inv:(g0:M3 K)*((g0⁻¹ : GL (Fin 3) K):M3 K)=1 :=
    congrArg Units.val (mul_inv_cancel g0)
  have hinvg0:((g0⁻¹ : GL (Fin 3) K):M3 K)*(g0:M3 K)=1 :=
    congrArg Units.val (inv_mul_cancel g0)
  have hφ_add:∀ X Y,φ (X+Y) = φ X + φ Y:=fun X Y => by dsimp [φ];rw [L108,mul_add,add_mul]
  have hφ_sub:∀ X Y,φ (X - Y) = φ X - φ Y:=fun X Y => by
    dsimp [φ];rw [show (X - Y).map σ = X.map σ - Y.map σ by ext i j;simp,mul_sub,sub_mul]
  have hφ_smul:∀ (c:K) X,φ (c•X) = σ c•φ X:=fun c X => by dsimp [φ];rw [L101,Matrix.mul_smul,smul_mul_assoc]
  have hφ_mul:∀ X Y,φ (X*Y) = φ X * φ Y:=fun X Y => by
    dsimp [φ];rw [L112];simp only [ma];rw [← ma ((g0⁻¹ : GL (Fin 3) K):M3 K),hinvg0,one_mul]
  have hφ_one : φ 1=1:=by dsimp [φ];rw [L114,mul_one,hg0inv]
  have hφ_A0:∀ b:GL (Fin 3) K,elt b 1∈A → ∃ c:Kˣ,φ (b:M3 K)=(c:K)•(b:M3 K):=by
    intro b hb;obtain ⟨_,c,hc⟩:=(L100 g0 b σ 1).mp (hA.1 _ hg0A _ hb);rw [L75] at hc
    refine ⟨c,?_⟩
    dsimp [φ];rw [hc,smul_mul_assoc,ma,hg0inv,mul_one]
  have hφ_CK:∀ X∈CK,φ X∈CK:=by
    intro X hX B hBS
    refine Submodule.span_induction (p:=fun B _ => φ X*B=B * φ X) ?_ ?_ ?_ ?_ hBS
    · rintro _ ⟨b,hb,rfl⟩
      obtain ⟨c,hc⟩:=hφ_A0 b hb
      have hXb:X*(b:M3 K)=(b:M3 K)*X :=
        hX _ (Submodule.subset_span ⟨b,hb,rfl⟩)
      have h1 : φ X * φ (b:M3 K) = φ (b:M3 K) * φ X:=by
        rw [← hφ_mul,← hφ_mul,hXb]
      rw [hc,Matrix.mul_smul,smul_mul_assoc] at h1;have h2:=congrArg ((c:K)⁻¹•·) h1;rwa [smul_smul,smul_smul,inv_mul_cancel₀ c.ne_zero,one_smul,one_smul] at h2
    · simp
    · intro B₁ B₂ _ _ h1 h2;rw [mul_add,add_mul,h1,h2]
    · intro c B₁ _ h1;rw [Matrix.mul_smul,smul_mul_assoc,h1]
  let Φ : CK →+ CK :=
    { toFun:=fun X => ⟨φ X.1,hφ_CK X.1 X.2⟩
      map_zero':=Subtype.ext (by dsimp [φ];simp)
      map_add':=fun X Y => Subtype.ext (hφ_add X.1 Y.1) }
  have hΦ_smul:∀ (c:K) (X:CK),Φ (c•X) = σ c•Φ X:=fun c X => Subtype.ext (hφ_smul c X.1)
  have hΦ_pow:∀ X:CK,Φ^[r] X=X:=by
    have hpow_mat:∀ k:ℕ,∃ gk:GL (Fin 3) K,elt gk (σ ^ k)=(elt g0 σ) ^ k ∧
        ∀ X:M3 K,φ^[k] X=(gk:M3 K)*X.map (σ ^ k) *
          ((gk⁻¹ : GL (Fin 3) K):M3 K):=by
      intro k;induction k with
      | zero =>
        refine ⟨1,by simp [L132],fun X => by simp [L75]⟩
      | succ k ih =>
        obtain ⟨gk,hgk_elt,hgk_φ⟩:=ih
        refine ⟨g0*galGL σ gk,?_,fun X => ?_⟩
        · conv_rhs => rw [pow_succ',← hgk_elt]
          rw [L131,← pow_succ']
        · rw [Function.iterate_succ_apply',hgk_φ]
          dsimp [φ];rw [L112,L112,L105,← pow_succ']
          have h1:((g0*galGL σ gk:GL (Fin 3) K):M3 K) =
              (g0:M3 K)*(gk:M3 K).map σ := by
            rw [uvm,L126]
          have h2:(((g0*galGL σ gk)⁻¹ : GL (Fin 3) K):M3 K) =
              ((gk⁻¹ : GL (Fin 3) K):M3 K).map σ *
                ((g0⁻¹ : GL (Fin 3) K):M3 K):=by
            rw [_root_.mul_inv_rev,uvm,← L123,L126]
          rw [h2,L126];simp only [ma]
    obtain ⟨gr,hgr_elt,hgr_φ⟩:=hpow_mat r
    have hgr_in:elt gr 1∈A:=by
      rw [show (1:RingAut K) = σ ^ r from (pow_orderOf_eq_one σ).symm,hgr_elt]
      exact A.pow_mem hg0A r
    intro X;apply Subtype.ext
    have hval:(Φ^[r] X).1 = φ^[r] X.1:=by
      clear hgr_in hgr_elt hgr_φ hpow_mat
      induction r with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply'];exact congrArg φ ih
    rw [hval,hgr_φ,pow_orderOf_eq_one,L75]
    have hcomm_gr:(gr:M3 K)*X.1=X.1*(gr:M3 K) :=
      (X.2 _ (Submodule.subset_span ⟨gr,hgr_in,rfl⟩)).symm
    have hgr_mul:(gr:M3 K)*((gr⁻¹ : GL (Fin 3) K):M3 K)=1 :=
      congrArg Units.val (mul_inv_cancel gr)
    rw [hcomm_gr,ma,hgr_mul,mul_one]
  have hspeis:=L77 F Φ hΦ_smul hΦ_pow;let C0:Set (M3 K) := {X | X∈CK∧φ X=X}
  have hC0_span_CK:Submodule.span K C0=CK.toSubmodule:=by
    apply le_antisymm
    · exact Submodule.span_le.mpr fun X hX => hX.1
    · intro X hX
      have h1:(⟨X,hX⟩:CK)∈Submodule.span K ({Y:CK | Φ Y=Y} : Set CK) :=
        hspeis.1 ▸ Submodule.mem_top
      refine Submodule.span_induction (p:=fun (Y:CK) _ => Y.1∈Submodule.span K C0) ?_ ?_ ?_ ?_ h1
      · intro Y hY;exact Submodule.subset_span ⟨Y.2,congrArg Subtype.val hY⟩
      · exact Submodule.zero_mem _
      · intro Y₁ Y₂ _ _ h1 h2;exact Submodule.add_mem _ h1 h2
      · intro c Y₁ _ h1;exact Submodule.smul_mem _ c h1
  have hC0_unit_in_A0:∀ X∈C0,X.det≠0 → X∈A0:=by
    intro X hXC0 hXdet;let u:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero X hXdet
    have hu_A:elt u 1∈A:=by
      have hcomm_all:∀ y∈A,elt u 1*y=y*elt u 1:=by
        intro y hy
        have hyr:y.right∈Subgroup.zpowers σ := by rw [← hH];exact ⟨y,hy,rfl⟩
        obtain ⟨k_int,hk_int⟩:=Subgroup.mem_zpowers_iff.mp hyr
        have hex_nat:∃ k:ℕ,σ ^ k=y.right:=by
          haveI:Finite (RingAut K):=L79
          have hrpos:0 < r:=orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ)
          refine ⟨(k_int % (r:ℤ)).toNat,?_⟩
          have hnn:0 ≤ k_int % (r:ℤ):=Int.emod_nonneg k_int (by omega)
          rw [← zpow_natCast,Int.toNat_of_nonneg hnn,zpow_mod_orderOf,hk_int]
        obtain ⟨k,hk⟩:=hex_nat
        set z:=y*(elt g0 σ ^ k)⁻¹
        have hzA:z∈A:=A.mul_mem hy (A.inv_mem (A.pow_mem hg0A k))
        have hzr:z.right=1:=by
          dsimp [z]
          have hp:(elt g0 σ ^ k).right = σ ^ k:=by change SemidirectProduct.rightHom (elt g0 σ ^ k) = σ ^ k;rw [map_pow];rfl
          change y.right*((elt g0 σ ^ k).right)⁻¹=1;rw [hp,hk,mul_inv_cancel]
        obtain ⟨b,hb_eq⟩:=L83 z;rw [hzr] at hb_eq
        have hbA:elt b 1∈A:=by rwa [← hb_eq]
        have hu_b:elt u 1*elt b 1=elt b 1*elt u 1:=by
          rw [L100];refine ⟨rfl,1,?_⟩
          rw [L75,L75,uvo,one_smul];exact hXC0.1 _ (Submodule.subset_span ⟨b,hbA,rfl⟩)
        have hu_g0:elt u 1*elt g0 σ = elt g0 σ * elt u 1:=by
          rw [L100];refine ⟨by simp,1,?_⟩
          rw [L75,uvo,one_smul]
          have h1:(g0:M3 K)*(u:M3 K).map σ =
              (u:M3 K)*(g0:M3 K):=by
            have:=congrArg (· * (g0:M3 K)) hXC0.2
            dsimp [φ] at this;rwa [ma,hinvg0,mul_one] at this
          exact h1.symm
        have hu_g0_pow:∀ n:ℕ,elt u 1*elt g0 σ ^ n=elt g0 σ ^ n*elt u 1:=by
          intro n;induction n with
          | zero => simp
          | succ n ih => rw [pow_succ,← mul_assoc,ih,mul_assoc,hu_g0,← mul_assoc]
        have hy_eq:y=elt b 1*elt g0 σ ^ k:=by rw [← hb_eq];dsimp [z];group
        rw [hy_eq,← mul_assoc,hu_b,mul_assoc,hu_g0_pow k,← mul_assoc]
      let B:=Subgroup.closure (insert (elt u 1) (A:Set (PGammaL K)))
      have hBcomm:∀ x∈B,∀ y∈B,x*y=y*x:=by
        apply L26;intro x hx y hy;simp only [Set.mem_insert_iff,SetLike.mem_coe] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · rfl
        · exact hcomm_all y hy
        · exact (hcomm_all x hx).symm
        · exact hA.1 x hx y hy
      have hAB:A ≤ B:=fun a ha => sgsc (Set.mem_insert_of_mem _ ha)
      exact hA.2 hBcomm hAB (sgsc (Set.mem_insert _ _))
    exact ⟨u,hu_A,rfl⟩
  have hC0_comm:∀ X∈C0,∀ Y∈C0,X*Y=Y*X:=by
    intro X hXC0
    by_cases hXS:X∈S
    · intro Y hYC0;exact (hYC0.1 X hXS).symm
    ·
      have hdet_zero:∀ t∈F,(t•(1:M3 K)+X).det=0:=by
        intro t htF;by_contra hne
        have htXC0:t•(1:M3 K)+X∈C0 :=
          ⟨CK.add_mem (CK.smul_mem CK.one_mem t) hXC0.1,by
            rw [hφ_add,hφ_smul,hφ_one,(L9 F t).mpr htF,hXC0.2]⟩
        have htXS:t•(1:M3 K)+X∈S :=
          Submodule.subset_span (hC0_unit_in_A0 _ htXC0 hne)
        exact hXS (by rw [show X=(t•1+X) - t•1 by abel];exact S.sub_mem htXS (S.smul_mem S.one_mem t))
      let _:Fintype F:=Fintype.ofFinite F
      have hcard_le3:Fintype.card F ≤ 3:=by
        let Q:Polynomial K:=Polynomial.C X.trace*Polynomial.X ^ 2 +
          (Polynomial.C (L88 X)*Polynomial.X+Polynomial.C X.det)
        let P:Polynomial K:=Polynomial.X ^ 3+Q
        have hQdeg:Q.degree < (Polynomial.X ^ 3:Polynomial K).degree:=by
          have hdeg_cm:∀ (a:K) (n:ℕ),(Polynomial.C a*(Polynomial.X:Polynomial K) ^ n).degree ≤ (n:WithBot ℕ):=by
            intro a n
            refine le_trans (Polynomial.degree_mul_le _ _) ?_
            calc (Polynomial.C a).degree+(Polynomial.X ^ n:Polynomial K).degree
                ≤ 0+(n:WithBot ℕ):=add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow])
              _=(n:WithBot ℕ):=zero_add _
          rw [Polynomial.degree_X_pow]
          refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
          · exact lt_of_le_of_lt (hdeg_cm X.trace 2) (by decide)
          · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (lt_of_le_of_lt Polynomial.degree_C_le (by decide)))
            simpa only [pow_one] using lt_of_le_of_lt (hdeg_cm (L88 X) 1) (by decide)
        have hPmonic:P.Monic:=(Polynomial.monic_X_pow 3).add_of_left hQdeg
        have hPdeg:P.natDegree=3:=by
          have hd:P.degree = ↑(3:ℕ):=by
            rw [show P=Polynomial.X ^ 3+Q from rfl,Polynomial.degree_add_eq_left_of_degree_lt hQdeg,Polynomial.degree_X_pow]
          exact Polynomial.natDegree_eq_of_degree_eq_some hd
        have hsub:(Finset.univ.image (fun x:F => (x:K))).val⊆P.roots:=by
          intro t ht;simp only [Finset.mem_val,Finset.mem_image,Finset.mem_univ,true_and] at ht;obtain ⟨⟨t,htF⟩,rfl⟩:=ht;rw [Polynomial.mem_roots hPmonic.ne_zero,Polynomial.IsRoot]
          have hval:P.eval t=(t•(1:M3 K)+X).det:=by
            rw [L39];simp [P,Q];ring
          rw [hval];exact hdet_zero t htF
        have hle:=Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub);rw [Finset.card_val,Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_univ] at hle
        exact le_trans hle (le_trans (Polynomial.card_roots' P) (by rw [hPdeg]))
      have hcard_ge2:2 ≤ Fintype.card F:=Fintype.one_lt_card
      interval_cases hFcard:Fintype.card F
      ·
        have hF_cases:∀ t:K,t∈F → t=0∨t=1:=by
          intro t ht
          have hsub:({(0:F),(1:F)} : Finset F)=Finset.univ:=by
            apply Finset.eq_univ_of_card
            rw [Finset.card_pair (fun h => zero_ne_one (congrArg Subtype.val h)),hFcard]
          have hmem:(⟨t,ht⟩:F)∈({(0:F),(1:F)} : Finset F):=by rw [hsub];exact Finset.mem_univ _
          simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
          rcases hmem with h0 | h1;exact Or.inl (congrArg Subtype.val h0);exact Or.inr (congrArg Subtype.val h1)
        have h2zero:(1:K)+1=0:=(hF_cases (1+1) (F.add_mem F.one_mem F.one_mem)).resolve_right fun h =>
          one_ne_zero (add_left_cancel (show (1:K)+1=1+0 by simpa using h))
        have htrF:X.trace∈F:=by
          have h1:=L49 g0 (X.map σ)
          have htr:(X.map σ).trace = σ X.trace:=by simp [Matrix.trace,fs3,map_add]
          exact (L9 F _).mp (by rw [← htr,← h1.1];exact congrArg Matrix.trace hXC0.2)
        have hd0:X.det=0:=by simpa using hdet_zero 0 F.zero_mem
        have hd1:1+X.trace+L88 X+X.det=0:=by
          have:=hdet_zero 1 F.one_mem;rw [L39] at this;simpa using this
        have hX4:X ^ 4=X ^ 2:=by
          have hch:=L32 X;rw [hd0,zero_smul,sub_zero] at hch
          rcases hF_cases X.trace htrF with htr0 | htr1
          · have hcof1:L88 X=1:=by
              rw [htr0,hd0] at hd1;linear_combination hd1 - h2zero
            have hX3:X ^ 3=X:=by
              rw [htr0,hcof1,zero_smul,sub_zero,one_smul] at hch
              have:X ^ 3+X=0:=hch
              calc X ^ 3=X ^ 3+((1:K)+1)•X:=by rw [h2zero,zero_smul,add_zero]
                _=(X ^ 3+X)+X:=by rw [add_smul,one_smul,add_assoc]
                _=X:=by rw [this,zero_add]
            rw [pow_succ,hX3,sq]
          · have hcof0:L88 X=0:=by
              rw [htr1,hd0] at hd1;linear_combination hd1 - h2zero
            have hX3:X ^ 3=X ^ 2:=by
              rw [htr1,hcof0,one_smul,zero_smul,add_zero,sub_eq_zero] at hch;exact hch
            rw [pow_succ,hX3,← pow_succ,hX3]
        have hsq0_in_S:∀ Z∈C0,Z*Z=0 → Z∈S:=by
          intro Z hZC0 hZ2
          have h1Z_C0:(1:M3 K)+Z∈C0 :=
            ⟨CK.add_mem CK.one_mem hZC0.1,by rw [hφ_add,hφ_one,hZC0.2]⟩
          have h1Z_inv:((1:M3 K)+Z)*(1+Z)=1:=by
            rw [add_mul,mul_add,mul_add,one_mul,one_mul,mul_one,hZ2,add_zero,add_assoc,
              show Z+Z=((1:K)+1)•Z by rw [add_smul,one_smul],h2zero,zero_smul,add_zero]
          have h1Z_det:((1:M3 K)+Z).det≠0:=by
            intro h0;have:=congrArg Matrix.det h1Z_inv;rw [det_mul,h0,zero_mul,det_one] at this;exact zero_ne_one this
          have h1Z_S:(1:M3 K)+Z∈S:=Submodule.subset_span (hC0_unit_in_A0 _ h1Z_C0 h1Z_det)
          rw [show Z=(1+Z) - 1 by abel];exact S.sub_mem h1Z_S S.one_mem
        have hN_C0:X+X ^ 2∈C0 :=
          ⟨CK.add_mem hXC0.1 (pow_mem hXC0.1 2),by rw [hφ_add,sq,hφ_mul,hXC0.2]⟩
        have hN_sq:(X+X ^ 2)*(X+X ^ 2)=0:=by
          rw [add_mul,mul_add,mul_add,← sq,← pow_succ',← pow_succ,← pow_add,hX4,
            show X ^ 2+X ^ 3+(X ^ 3+X ^ 2)=((1:K)+1)•(X ^ 2+X ^ 3) by rw [add_smul,one_smul];abel,
            h2zero,zero_smul]
        have hN_S:X+X ^ 2∈S:=hsq0_in_S _ hN_C0 hN_sq;let Y0:=X ^ 2
        have hY0_C0:Y0∈C0:=⟨pow_mem hXC0.1 2,by dsimp [Y0];rw [sq,hφ_mul,hXC0.2]⟩
        have hY0_id:Y0*Y0=Y0:=by dsimp [Y0];rw [← pow_add,hX4]
        intro B hBC0
        have hY0_B:Y0*B=B*Y0:=by
          let Z1:=Y0*B * (1 - Y0)
          have hZ1_C0:Z1∈C0 :=
            ⟨CK.mul_mem (CK.mul_mem hY0_C0.1 hBC0.1) (CK.sub_mem CK.one_mem hY0_C0.1),by
              dsimp [Z1];rw [hφ_mul,hφ_mul,hφ_sub,hφ_one,hY0_C0.2,hBC0.2]⟩
          have hZ1_sq:Z1*Z1=0:=by
            dsimp [Z1];simp only [ma];rw [← ma (1 - Y0) Y0,sub_mul,one_mul,hY0_id,sub_self,zero_mul,mul_zero,mul_zero]
          have hZ1_S:Z1∈S:=hsq0_in_S Z1 hZ1_C0 hZ1_sq
          have hZ1_0:Z1=0:=by
            have hc:Z1*Y0=Y0*Z1:=hY0_C0.1 Z1 hZ1_S |>.symm
            have hL:Z1*Y0=0:=by dsimp [Z1];rw [ma,sub_mul,one_mul,hY0_id,sub_self,mul_zero]
            have hR:Y0*Z1=Z1:=by dsimp [Z1];rw [← ma,← ma,hY0_id]
            rw [← hR,← hc,hL]
          let Z2:=(1 - Y0)*B * Y0
          have hZ2_C0:Z2∈C0 :=
            ⟨CK.mul_mem (CK.mul_mem (CK.sub_mem CK.one_mem hY0_C0.1) hBC0.1) hY0_C0.1,by
              dsimp [Z2];rw [hφ_mul,hφ_mul,hφ_sub,hφ_one,hY0_C0.2,hBC0.2]⟩
          have hZ2_sq:Z2*Z2=0:=by
            dsimp [Z2];simp only [ma];rw [← ma Y0 (1 - Y0),mul_sub,mul_one,hY0_id,sub_self,zero_mul,mul_zero,mul_zero]
          have hZ2_S:Z2∈S:=hsq0_in_S Z2 hZ2_C0 hZ2_sq
          have hZ2_0:Z2=0:=by
            have hc:Y0*Z2=Z2*Y0:=hY0_C0.1 Z2 hZ2_S
            have hL:Y0*Z2=0:=by dsimp [Z2];rw [← ma,← ma,mul_sub,mul_one,hY0_id,sub_self,zero_mul,zero_mul]
            have hR:Z2*Y0=Z2:=by dsimp [Z2];rw [ma,hY0_id]
            rw [← hR,← hc,hL]
          have h1:Y0*B=Y0*B * Y0:=by
            have:Y0*B - Y0*B * Y0=Z1:=by dsimp [Z1];rw [mul_sub,mul_one]
            exact sub_eq_zero.mp (this.trans hZ1_0)
          have h2:B*Y0=Y0*B * Y0:=by
            have:B*Y0 - Y0*B * Y0=Z2:=by dsimp [Z2];rw [sub_mul,one_mul,sub_mul]
            exact sub_eq_zero.mp (this.trans hZ2_0)
          exact h1.trans h2.symm
        have hX_split:X=(X+X ^ 2) - Y0:=by dsimp [Y0];abel
        rw [hX_split,sub_mul,mul_sub,(hBC0.1 _ hN_S).symm,hY0_B]
      ·
        exfalso
        have h2ne0:(2:K)≠0:=by
          intro h20
          haveI:CharP F 2:=(CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
            (Subtype.ext (by change (2:K)=0;exact h20))
          obtain ⟨n,hn⟩:=FiniteField.card F 2;rw [hFcard] at hn
          have h2dvd:2 ∣ 3:=by rw [hn.2];exact dvd_pow_self 2 (PNat.ne_zero n)
          exact absurd h2dvd (by decide)
        have hF_cases:∀ t:K,t∈F → t=0∨t=1∨t = -1:=by
          intro t ht
          have hne_m1:(-1:F)≠1:=fun h => h2ne0 (by
            have:=congrArg Subtype.val h;change (-1:K)=1 at this;linear_combination -this)
          have hsub:({(0:F),(1:F),(-1:F)} : Finset F)=Finset.univ:=by
            apply Finset.eq_univ_of_card
            rw [Finset.card_insert_of_notMem (by simp [zero_ne_one,zero_ne_one.symm]),
              Finset.card_pair hne_m1.symm,hFcard]
          have hmem:(⟨t,ht⟩:F)∈({(0:F),(1:F),(-1:F)} : Finset F):=by rw [hsub];exact Finset.mem_univ _
          simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
          rcases hmem with h0 | h1 | hm1
          · exact Or.inl (congrArg Subtype.val h0)
          · exact Or.inr (Or.inl (congrArg Subtype.val h1))
          · exact Or.inr (Or.inr (congrArg Subtype.val hm1))
        have h3zero:(3:K)=0:=by
          rcases hF_cases (1+1 + 1) (F.add_mem (F.add_mem F.one_mem F.one_mem) F.one_mem) with h0 | h1 | hm1
          · linear_combination h0
          · exact absurd (show (2:K)=0 by linear_combination h1) h2ne0
          · exact absurd (mul_self_eq_zero.mp (show (2:K)*2=0 by linear_combination hm1)) h2ne0
        have hd0:X.det=0:=by simpa using hdet_zero 0 F.zero_mem
        have hd1:1+X.trace+L88 X+X.det=0:=by
          have:=hdet_zero 1 F.one_mem;rw [L39] at this;simpa using this
        have hdm1 : -1+X.trace - L88 X+X.det=0:=by
          have:=hdet_zero (-1) (F.neg_mem F.one_mem);rw [L39] at this;ring_nf at this ⊢;exact this
        have htr0:X.trace=0:=(mul_eq_zero.mp (show (2:K)*X.trace=0 by linear_combination hd1+hdm1 - 2*hd0)).resolve_left h2ne0
        have hcofm1:L88 X = -1:=by linear_combination hd1 - htr0 - hd0
        have hX3:X ^ 3=X:=by
          have hch:=L32 X;rw [htr0,hcofm1,hd0,zero_smul,zero_smul,sub_zero,sub_zero,neg_one_smul,← sub_eq_add_neg,sub_eq_zero] at hch;exact hch
        have hX4:X ^ 4=X ^ 2:=by rw [pow_succ,hX3,sq]
        have hU1_inv:((1:M3 K)+X ^ 2)*(1+X ^ 2)=1:=by
          rw [add_mul,mul_add,mul_add,one_mul,mul_one,← pow_add,hX4]
          ext i j;simp;linear_combination ((X ^ 2) i j)*h3zero
        have hU2_inv:((1:M3 K)+X - X ^ 2)*(1+X - X ^ 2)=1:=by
          have h1:((1:M3 K)+X - X ^ 2)*(1+X - X ^ 2) =
              1+(2:K)•X+(-1:K)•X ^ 2+(-2:K)•X ^ 3+X ^ 4:=by
            simp only [sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one]
            rw [show X*X=X ^ 2 from (sq X).symm,show X*X ^ 2=X ^ 3 from (pow_succ' X 2).symm,
              show X ^ 2*X=X ^ 3 from (pow_succ X 2).symm,show X ^ 2*X ^ 2=X ^ 4 from by rw [← pow_add]]
            ext i j;simp;ring
          rw [h1,hX3,hX4];ext i j;simp;ring
        have hU1_det:((1:M3 K)+X ^ 2).det≠0:=by
          intro h0;have:=congrArg Matrix.det hU1_inv;rw [det_mul,h0,zero_mul,det_one] at this;exact zero_ne_one this
        have hU2_det:((1:M3 K)+X - X ^ 2).det≠0:=by
          intro h0;have:=congrArg Matrix.det hU2_inv;rw [det_mul,h0,zero_mul,det_one] at this;exact zero_ne_one this
        have hU1_C0:(1:M3 K)+X ^ 2∈C0 :=
          ⟨CK.add_mem CK.one_mem (pow_mem hXC0.1 2),by rw [hφ_add,hφ_one,sq,hφ_mul,hXC0.2]⟩
        have hU2_C0:(1:M3 K)+X - X ^ 2∈C0 :=
          ⟨CK.sub_mem (CK.add_mem CK.one_mem hXC0.1) (pow_mem hXC0.1 2),by
            rw [hφ_sub,hφ_add,hφ_one,hXC0.2,sq,hφ_mul,hXC0.2]⟩
        have hU1_S:(1:M3 K)+X ^ 2∈S:=Submodule.subset_span (hC0_unit_in_A0 _ hU1_C0 hU1_det);have hU2_S:(1:M3 K)+X - X ^ 2∈S:=Submodule.subset_span (hC0_unit_in_A0 _ hU2_C0 hU2_det)
        exact hXS (by
          rw [show X=((1+X ^ 2)+(1+X - X ^ 2)) - (2:K)•1 by ext i j;simp;ring]
          exact S.sub_mem (S.add_mem hU1_S hU2_S) (S.smul_mem S.one_mem 2))
  have hCK_comm:∀ X∈CK,∀ Y∈CK,X*Y=Y*X:=by
    intro X hX Y hY;have hX':X∈Submodule.span K C0:=hC0_span_CK.symm ▸ hX;have hY':Y∈Submodule.span K C0:=hC0_span_CK.symm ▸ hY
    refine Submodule.span_induction (p:=fun X _ => X*Y=Y*X) ?_ ?_ ?_ ?_ hX'
    · intro M₁ hM₁
      refine Submodule.span_induction (p:=fun Y _ => M₁*Y=Y*M₁) ?_ ?_ ?_ ?_ hY'
      · intro M₂ hM₂;exact hC0_comm M₁ hM₁ M₂ hM₂
      · simp
      · intro Y₁ Y₂ _ _ h1 h2;rw [mul_add,add_mul,h1,h2]
      · intro c Y₁ _ h1;rw [Matrix.mul_smul,smul_mul_assoc,h1]
    · simp
    · intro X₁ X₂ _ _ h1 h2;rw [add_mul,mul_add,h1,h2]
    · intro c X₁ _ h1;rw [smul_mul_assoc,Matrix.mul_smul,h1]
  have hSdim_ge3:3 ≤ Module.finrank K S:=by
    by_contra hlt;push Not at hlt
    obtain ⟨U,V,hUS,hVS,hUV⟩:=L2 S (by omega)
    exact hUV (hCK_comm U hUS V hVS)
  have hCKdim_le3:Module.finrank K CK ≤ 3:=L4 CK hCK_comm
  have hS_le_dim:Module.finrank K S ≤ Module.finrank K CK :=
    Submodule.finrank_mono (show S.toSubmodule ≤ CK.toSubmodule from hS_le_CK)
  have hSdim:Module.finrank K S=3:=by omega
  have hS_eq_CK:S=CK:=by
    have hsub:S.toSubmodule=CK.toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq (show S.toSubmodule ≤ CK.toSubmodule from hS_le_CK)
        (by change Module.finrank K S=Module.finrank K CK;omega)
    ext X;exact SetLike.ext_iff.mp hsub X
  have hC0_units_span:Submodule.span K {X:M3 K | X∈S∧φ X=X∧X.det≠0} = S.toSubmodule:=by
    apply le_antisymm
    · exact Submodule.span_le.mpr fun X hX => hX.1
    · rw [show S.toSubmodule=Submodule.span K A0 from rfl,Submodule.span_le]
      rintro _ ⟨b,hbA,rfl⟩;obtain ⟨c,hc⟩:=hφ_A0 b hbA
      have hφ_pow_b:∀ k:ℕ,φ^[k] (b:M3 K) =
          (∏ i∈Finset.range k,(σ ^ i) (c:K))•(b:M3 K):=by
        intro k;induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply',ih,hφ_smul,hc,smul_smul,Finset.prod_range_succ',
            map_prod,show (σ ^ 0) (c:K)=(c:K) from rfl]
          congr 2;refine Finset.prod_congr rfl fun i _ => ?_
          rw [← L20]
      have hbr : φ^[r] (b:M3 K)=(b:M3 K):=by
        have h1:=congrArg Subtype.val (hΦ_pow ⟨(b:M3 K),hS_le_CK (Submodule.subset_span ⟨b,hbA,rfl⟩)⟩)
        have hval:∀ k:ℕ,(Φ^[k] ⟨(b:M3 K),hS_le_CK (Submodule.subset_span ⟨b,hbA,rfl⟩)⟩).1 =
            φ^[k] (b:M3 K):=by
          intro k;induction k with
          | zero => rfl
          | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply'];exact congrArg φ ih
        rwa [hval r] at h1
      have hnorm1:L121 F (c:K)=1:=by
        have h1:(L121 F (c:K))•(b:M3 K)=(b:M3 K):=by
          conv_rhs => rw [← hbr]
          exact (hφ_pow_b r).symm
        have hbb:(b:M3 K)*((b⁻¹ : GL (Fin 3) K):M3 K)=1 :=
          congrArg Units.val (mul_inv_cancel b)
        have h2:=congrArg (· * ((b⁻¹ : GL (Fin 3) K):M3 K)) h1;rw [smul_mul_assoc,hbb] at h2
        simpa using congrFun (congrFun h2 0) 0
      obtain ⟨d,hd⟩:=L80 F c hnorm1
      have hdb_mem:(d:K)•(b:M3 K) ∈
          {X:M3 K | X∈S∧φ X=X∧X.det≠0} := by
        refine ⟨S.smul_mem (Submodule.subset_span ⟨b,hbA,rfl⟩) _,?_,?_⟩
        · rw [hφ_smul,hc,smul_smul,hd]
          have hσd : σ (d:K)≠0:=(map_ne_zero σ).mpr d.ne_zero
          rw [mul_comm (σ (d:K)),mul_assoc,inv_mul_cancel₀ hσd,mul_one]
        · rw [det_smul,Fintype.card_fin]
          exact mul_ne_zero (pow_ne_zero 3 d.ne_zero) (isUnit_iff_isUnit_det _ |>.mp b.isUnit).ne_zero
      rw [show (b:M3 K)=(d:K)⁻¹•((d:K)•(b:M3 K)) by
        rw [smul_smul,inv_mul_cancel₀ d.ne_zero,one_smul]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hdb_mem)
  obtain ⟨T,P,hTOver,hTiff⟩:=L7 F g0 S hScomm hSdim hC0_units_span;let g':GL (Fin 3) K:=P⁻¹*g0*galGL σ P
  have hg'_ring:(g':M3 K)∈T.ring ⊤ := by
    rw [← L29 F hTOver];intro Y hY
    have hPP:(P:M3 K)*((P⁻¹ : GL (Fin 3) K):M3 K)=1 :=
      congrArg Units.val (mul_inv_cancel P)
    have hPinv:((P⁻¹ : GL (Fin 3) K):M3 K)*(P:M3 K)=1 :=
      congrArg Units.val (inv_mul_cancel P)
    let U:=(P:M3 K)*Y * ((P⁻¹ : GL (Fin 3) K):M3 K)
    have hconjY:((P⁻¹ : GL (Fin 3) K):M3 K)*U * (P:M3 K)=Y:=by
      dsimp [U]
      calc ((P⁻¹ : GL (Fin 3) K):M3 K) *
            ((P:M3 K)*Y * ((P⁻¹ : GL (Fin 3) K):M3 K)) *
            (P:M3 K)
          = (((P⁻¹ : GL (Fin 3) K):M3 K)*(P:M3 K))*Y *
            (((P⁻¹ : GL (Fin 3) K):M3 K)*(P:M3 K)):=by simp only [ma]
        _=Y:=by rw [hPinv,one_mul,mul_one]
    have hU_C0:U∈S∧φ U=U:=(hTiff U).mpr (by rw [hconjY];exact hY)
    have hYfix:Y.map σ = Y:=L25 F hTOver hY
    have hUmap:U.map σ = (galGL σ P:M3 K)*Y *
        ((galGL σ P⁻¹ : GL (Fin 3) K):M3 K):=by
      dsimp [U];rw [L112,L112,hYfix,L126,L126]
    have h1:(g0:M3 K)*U.map σ = U*(g0:M3 K):=by
      have:=congrArg (· * (g0:M3 K)) hU_C0.2
      dsimp [φ] at this;rwa [ma,hinvg0,mul_one] at this
    have h2:=congrArg (fun M => ((P⁻¹ : GL (Fin 3) K):M3 K)*M *
        (galGL σ P:M3 K)) h1
    rw [hUmap] at h2
    have hσPP:((galGL σ P⁻¹ : GL (Fin 3) K):M3 K) *
        (galGL σ P:M3 K)=1:=by
      rw [← uvm,← map_mul,inv_mul_cancel,map_one,uvo]
    have hL:((P⁻¹ : GL (Fin 3) K):M3 K) *
        ((g0:M3 K)*((galGL σ P:M3 K)*Y *
        ((galGL σ P⁻¹ : GL (Fin 3) K):M3 K))) *
        (galGL σ P:M3 K)=(g':M3 K)*Y:=by
      dsimp [g'];simp only [ma];rw [hσPP,mul_one]
    have hR:((P⁻¹ : GL (Fin 3) K):M3 K) *
        (U*(g0:M3 K))*(galGL σ P:M3 K) =
        Y*(g':M3 K):=by
      dsimp [U,g'];simp only [ma]
      rw [← ma ((P⁻¹ : GL (Fin 3) K):M3 K) (P:M3 K),
        hPinv,one_mul]
    rw [hL,hR] at h2;exact h2
  let e:Entry K:=Entry.comm F σ T g'
  have heV:e.Valid:=⟨fun x => L48 F x,hTOver,hg'_ring⟩
  refine ⟨e,heV,elt P⁻¹ 1,?_⟩
  set A':=A.map (MulAut.conj (elt P⁻¹ 1)).toMonoidHom
  have hA'max:IsMaxAbelian A':=L53 hA (elt P⁻¹ 1)
  have he_le:e.toSubgroup ≤ A':=by
    rw [Entry.toSubgroup,Subgroup.closure_le];rintro x (⟨b',hb'ring,rfl⟩ | rfl)
    · let b:=P*b'*P⁻¹
      have hb_C0:(b:M3 K)∈C0:=by
        have hconjB:((P⁻¹ : GL (Fin 3) K):M3 K)*(b:M3 K) *
            (P:M3 K)=(b':M3 K):=by
          dsimp [b]
          have hPinv:((P⁻¹ : GL (Fin 3) K):M3 K)*(P:M3 K)=1 :=
            congrArg Units.val (inv_mul_cancel P)
          calc _=(((P⁻¹ : GL (Fin 3) K):M3 K)*(P:M3 K)) *
                  (b':M3 K) *
                  (((P⁻¹ : GL (Fin 3) K):M3 K)*(P:M3 K)):=by simp only [ma]
            _=(b':M3 K):=by rw [hPinv,one_mul,mul_one]
        have h1:(b:M3 K)∈S∧φ (b:M3 K)=(b:M3 K) :=
          (hTiff _).mpr (by rw [hconjB];exact hb'ring)
        exact ⟨hS_le_CK h1.1,h1.2⟩
      have hb_det:(b:M3 K).det≠0:=(isUnit_iff_isUnit_det _ |>.mp b.isUnit).ne_zero;obtain ⟨b0,hb0A,hb0eq⟩:=hC0_unit_in_A0 _ hb_C0 hb_det
      have hbA:elt b 1∈A:=by rwa [show b=b0 from Units.ext hb0eq]
      refine ⟨elt b 1,hbA,?_⟩
      change (MulAut.conj (elt P⁻¹ 1)) (elt b 1)=elt b' 1
      rw [L104,inv_inv];dsimp [b];group
    · refine ⟨elt g0 σ,hg0A,?_⟩
      change (MulAut.conj (elt P⁻¹ 1)) (elt g0 σ)=elt g' σ;rw [L98,L123,inv_inv]
  exact le_antisymm he_le ((L15 heV).2 hA'max.1 he_le)
lemma isMaxAbelian_exists_entry [Finite K] (A:Subgroup (PGammaL K)) (hA:IsMaxAbelian A) :
    ∃ e:Entry K,e.Valid∧IsConjSubgroup A e.toSubgroup:=by
  by_cases hcommA0:∀ b₁ b₂:GL (Fin 3) K,elt b₁ 1∈A → elt b₂ 1∈A → b₁*b₂=b₂*b₁
  · exact L64 hA hcommA0
  · push Not at hcommA0
    obtain ⟨b₁,b₂,hb₁,hb₂,hnc⟩:=hcommA0;exact L70 hA hb₁ hb₂ hnc
end Claim2
section Claim3
variable {K:Type} [Field K]
lemma L69 (h:GL (Fin 3) K) (τ : RingAut K) (b:GL (Fin 3) K) :
    (MulAut.conj (elt h τ)) (elt b 1)=elt (h*galGL τ b*h⁻¹) 1:=by
  rw [MulAut.conj_apply,L134,L131,L131,mul_one,mul_inv_cancel,
    ← L115,mul_inv_cancel,L90,mul_assoc]
lemma L68 [Finite K] (h:GL (Fin 3) K) (τ : RingAut K) (g:GL (Fin 3) K) (σ : RingAut K) :
    (MulAut.conj (elt h τ)) (elt g σ)=elt (h*galGL τ g*(galGL σ h)⁻¹) σ := by
  rw [MulAut.conj_apply,L134,L131,L131]
  have hcomm : τ * σ * τ⁻¹ = σ := by rw [L99 τ σ,mul_assoc,mul_inv_cancel,mul_one]
  rw [hcomm,← L115,hcomm,L123,mul_assoc]
lemma L43 [Finite K] {F:Subfield K} {σ σ':RingAut K} {T:Shape K} {g:GL (Fin 3) K}
    {w s d:Kˣ} (hV:(Entry.comm F σ T g).Valid) (hV':(Entry.heis σ' w s d).Valid) :
    ¬ IsConjSubgroup (Entry.comm F σ T g).toSubgroup (Entry.heis σ' w s d).toSubgroup:=by
  rintro ⟨x,hx⟩;obtain ⟨h,hx_eq⟩:=L83 x
  set τ := x.right
  rw [hx_eq] at hx
  have hD_in:elt (diagGL w) 1∈(Entry.comm F σ T g).toSubgroup.map (MulAut.conj (elt h τ)).toMonoidHom:=by
    rw [← hx];exact sgsc (by simp [Entry.toSubgroup])
  have hC_in:elt (compGL d) 1∈(Entry.comm F σ T g).toSubgroup.map (MulAut.conj (elt h τ)).toMonoidHom:=by
    rw [← hx];exact sgsc (by simp [Entry.toSubgroup])
  rcases hD_in with ⟨y1,hy1A,hy1eq⟩
  rcases hC_in with ⟨y2,hy2A,hy2eq⟩
  have hy1r:y1.right=1:=by
    have:=congrArg SemidirectProduct.rightHom hy1eq
    simp only [MulEquiv.coe_toMonoidHom,MulAut.conj_apply,map_mul,map_inv] at this;change τ * y1.right * τ⁻¹=1 at this;rw [L99 τ y1.right,mul_assoc,mul_inv_cancel,mul_one] at this;exact this
  have hy2r:y2.right=1:=by
    have:=congrArg SemidirectProduct.rightHom hy2eq
    simp only [MulEquiv.coe_toMonoidHom,MulAut.conj_apply,map_mul,map_inv] at this;change τ * y2.right * τ⁻¹=1 at this;rw [L99 τ y2.right,mul_assoc,mul_inv_cancel,mul_one] at this;exact this
  obtain ⟨b1,hb1⟩:=L83 y1;rw [hy1r] at hb1;obtain ⟨b2,hb2⟩:=L83 y2;rw [hy2r] at hb2
  have hb1A:elt b1 1∈(Entry.comm F σ T g).toSubgroup:=by rwa [← hb1]
  have hb2A:elt b2 1∈(Entry.comm F σ T g).toSubgroup:=by rwa [← hb2]
  have hσ_eq : σ = L103 F:=L38 F σ hV.1
  have hb1_ring:(b1:M3 K)∈T.ring ⊤ :=
    L27 F hV.2.1 g hV.2.2 b1 (fun b hb =>
      (L15 hV).1 _ hb1A _ (sgsc (Or.inl ⟨b,hb,rfl⟩)))
      (by rw [← hσ_eq];exact (L15 hV).1 _ hb1A _ (sgsc (Or.inr rfl)))
  have hb2_ring:(b2:M3 K)∈T.ring ⊤ :=
    L27 F hV.2.1 g hV.2.2 b2 (fun b hb =>
      (L15 hV).1 _ hb2A _ (sgsc (Or.inl ⟨b,hb,rfl⟩)))
      (by rw [← hσ_eq];exact (L15 hV).1 _ hb2A _ (sgsc (Or.inr rfl)))
  have hb12:b1*b2=b2*b1:=Units.ext (L125 T _ _ hb1_ring hb2_ring);rw [hb1] at hy1eq;rw [hb2] at hy2eq;change (MulAut.conj (elt h τ)) (elt b1 1)=elt (diagGL w) 1 at hy1eq;change (MulAut.conj (elt h τ)) (elt b2 1)=elt (compGL d) 1 at hy2eq
  rw [L69,L118] at hy1eq hy2eq;obtain ⟨_,c1,hc1⟩:=hy1eq;obtain ⟨_,c2,hc2⟩:=hy2eq
  have hcomm_DC:(diagGL w:M3 K)*(compGL d:M3 K) =
      (compGL d:M3 K)*(diagGL w:M3 K):=by
    have h1:(h*galGL τ b1*h⁻¹)*(h*galGL τ b2*h⁻¹) =
        (h*galGL τ b2*h⁻¹)*(h*galGL τ b1*h⁻¹):=by
      calc _=h*galGL τ (b1*b2)*h⁻¹ := by rw [map_mul];group
        _=h*galGL τ (b2*b1)*h⁻¹ := by rw [hb12]
        _=_:=by rw [map_mul];group
    have h2:(c1:K)•(diagGL w:M3 K)*((c2:K)•(compGL d:M3 K)) =
        (c2:K)•(compGL d:M3 K)*((c1:K)•(diagGL w:M3 K)):=by
      rw [← hc1,← hc2];exact congrArg Units.val h1
    rw [smul_mul_assoc,Matrix.mul_smul,smul_mul_assoc,Matrix.mul_smul,smul_smul,smul_smul,mul_comm (c2:K)] at h2;have h3:=congrArg (((c1:K)*(c2:K))⁻¹•·) h2
    rwa [smul_smul,smul_smul,inv_mul_cancel₀ (mul_ne_zero c1.ne_zero c2.ne_zero),one_smul,one_smul] at h3
  have hrel:=L19 (d:=d) hV'.1;rw [hcomm_DC] at hrel;have h10:=congrFun (congrFun hrel 1) 0;simp [L116,L119,S_mo_378037.comp,mul_apply,vecMul,dotProduct,diagonal_apply,fs3] at h10;exact hV'.2.1 (Units.ext (h10.symm))
lemma L59 [Finite K] {σ σ':RingAut K} {w s d w' s' d':Kˣ}
    (hV:(Entry.heis σ w s d).Valid) (hV':(Entry.heis σ' w' s' d').Valid) :
    IsConjSubgroup (Entry.heis σ w s d).toSubgroup (Entry.heis σ' w' s' d').toSubgroup ↔
      ((∃ e:Kˣ,e ^ 3=d)↔(∃ e:Kˣ,e ^ 3=d')):=by
  let _:Fintype K:=Fintype.ofFinite K
  have hall_cube:∀ (σ0:RingAut K) (w0 s0 d0:Kˣ),(Entry.heis σ0 w0 s0 d0).Valid →
      ((∀ b:GL (Fin 3) K,elt b 1∈(Entry.heis σ0 w0 s0 d0).toSubgroup → ∃ e:Kˣ,(b:M3 K).det=(e:K) ^ 3) ↔
      (∃ e:Kˣ,e ^ 3=d0)):=by
    intro σ0 w0 s0 d0 hV0;constructor
    · intro hall
      obtain ⟨e,he⟩:=hall (compGL d0) (sgsc (by simp [Entry.toSubgroup]))
      have hd:(compGL d0:M3 K).det=(d0:K):=by
        simp [L119,S_mo_378037.comp,det_fin_three]
      rw [hd] at he;exact ⟨e,Units.ext (by rw [Units.val_pow_eq_pow_val];exact he.symm)⟩
    · rintro ⟨e0,he0⟩ b hb
      have hcomm:=(L16 hV0).1
      have hD:elt b 1*elt (diagGL w0) 1=elt (diagGL w0) 1*elt b 1 :=
        hcomm _ hb _ (sgsc (by simp [Entry.toSubgroup]))
      have hC:elt b 1*elt (compGL d0) 1=elt (compGL d0) 1*elt b 1 :=
        hcomm _ hb _ (sgsc (by simp [Entry.toSubgroup]))
      have hmem:=L34 hV0.1 hV0.2.1 b hD hC
      let Psub:Subgroup (PGammaL K) :=
        { carrier := {x | x.right=1∧∀ u:GL (Fin 3) K,x=elt u 1 → ∃ e:Kˣ,(u:M3 K).det=(e:K) ^ 3}
          one_mem':=⟨rfl,fun u hu => by
            rw [L132,L118] at hu;obtain ⟨_,c,hc⟩:=hu
            refine ⟨c⁻¹,?_⟩
            have h1:=congrArg Matrix.det hc;rw [uvo,det_one,det_smul,Fintype.card_fin] at h1
            have:(u:M3 K).det=((c⁻¹ : Kˣ):K) ^ 3:=by
              rw [Units.val_inv_eq_inv_val,inv_pow];exact eq_inv_of_mul_eq_one_right h1.symm
            exact this⟩
          mul_mem':=fun {x y} hx hy => by
            refine ⟨by change x.right*y.right=1;rw [hx.1,hy.1,mul_one],fun u hu => ?_⟩
            obtain ⟨u1,hu1⟩:=L83 x;rw [hx.1] at hu1;obtain ⟨u2,hu2⟩:=L83 y;rw [hy.1] at hu2;obtain ⟨e1,he1⟩:=hx.2 u1 hu1;obtain ⟨e2,he2⟩:=hy.2 u2 hu2;rw [hu1,hu2,L131,L90,mul_one,L118] at hu;obtain ⟨_,c,hc⟩:=hu
            refine ⟨c⁻¹*e1*e2,?_⟩
            have hd:=congrArg Matrix.det hc;rw [uvm,det_mul,he1,he2,det_smul,Fintype.card_fin] at hd
            have hinv:(u:M3 K).det=((c:K)⁻¹*e1*e2) ^ 3:=by
              rw [mul_pow,mul_pow,inv_pow];field_simp [c.ne_zero];linear_combination -hd
            simpa [uvm,Units.val_inv_eq_inv_val] using hinv
          inv_mem':=fun {x} hx => by
            refine ⟨by change (x.right)⁻¹=1;rw [hx.1,inv_one],fun u hu => ?_⟩
            obtain ⟨u1,hu1⟩:=L83 x;rw [hx.1] at hu1;obtain ⟨e1,he1⟩:=hx.2 u1 hu1;rw [hu1,L134,inv_one,L90,L118] at hu;obtain ⟨_,c,hc⟩:=hu
            refine ⟨c⁻¹*e1⁻¹,?_⟩
            have hd:=congrArg Matrix.det hc
            have hdet1:((u1⁻¹ : GL (Fin 3) K):M3 K).det=((e1:K) ^ 3)⁻¹ := by
              have hmul:(u1:M3 K).det*((u1⁻¹ : GL (Fin 3) K):M3 K).det=1:=by
                rw [← det_mul,← uvm,mul_inv_cancel,uvo,det_one]
              rw [he1] at hmul;exact eq_inv_of_mul_eq_one_right hmul
            rw [hdet1,det_smul,Fintype.card_fin] at hd
            have hmul1:(c:K) ^ 3*(e1:K) ^ 3*(u:M3 K).det=1:=by
              have:=congrArg ((e1:K) ^ 3 * ·) hd
              rw [mul_inv_cancel₀ (pow_ne_zero 3 e1.ne_zero)] at this;linear_combination -this
            have hinv:(u:M3 K).det=((c:K)⁻¹*(e1:K)⁻¹) ^ 3:=by
              rw [mul_pow,inv_pow,inv_pow];field_simp [c.ne_zero,e1.ne_zero];linear_combination hmul1
            simpa [uvm,Units.val_inv_eq_inv_val] using hinv }
      have hle:Subgroup.closure {elt (diagGL w0) 1,elt (compGL d0) 1} ≤ Psub:=by
        rw [Subgroup.closure_le];rintro x (rfl | rfl)
        · refine ⟨rfl,fun u hu => ?_⟩
          rw [L118] at hu;obtain ⟨_,c,hc⟩:=hu
          refine ⟨c⁻¹,?_⟩
          have hd:=congrArg Matrix.det hc
          have hDw:(diagGL w0:M3 K).det=1:=by
            rw [L116,Matrix.det_diagonal,Fin.prod_univ_three];simp only [cons_val_zero,cons_val_one,Matrix.cons_val_two,head_cons,Matrix.tail_cons,one_mul,← pow_succ'];rw [← Units.val_pow_eq_pow_val,hV0.1,uvo]
          rw [hDw,det_smul,Fintype.card_fin] at hd;rw [Units.val_inv_eq_inv_val,inv_pow];exact eq_inv_of_mul_eq_one_right hd.symm
        · refine ⟨rfl,fun u hu => ?_⟩
          rw [L118] at hu;obtain ⟨_,c,hc⟩:=hu
          refine ⟨c⁻¹*e0,?_⟩
          have hd:=congrArg Matrix.det hc
          have hCd:(compGL d0:M3 K).det=(e0:K) ^ 3:=by
            rw [L119,S_mo_378037.comp,det_fin_three];simp [← he0,Units.val_pow_eq_pow_val]
          rw [hCd,det_smul,Fintype.card_fin] at hd
          have hinv:(u:M3 K).det=((c:K)⁻¹*e0) ^ 3:=by
            rw [mul_pow,inv_pow];field_simp [c.ne_zero];linear_combination -hd
          simpa [uvm,Units.val_inv_eq_inv_val] using hinv
      exact (hle hmem).2 b rfl
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨h,hx_eq⟩:=L83 x;set τ := x.right;rw [hx_eq] at hx;rw [← hall_cube σ w s d hV,← hall_cube σ' w' s' d' hV']
    have hconj_pres:∀ (A B:Subgroup (PGammaL K)) (h0:GL (Fin 3) K) (τ0:RingAut K),
        B=A.map (MulAut.conj (elt h0 τ0)).toMonoidHom →
        (∀ b:GL (Fin 3) K,elt b 1∈A → ∃ e:Kˣ,(b:M3 K).det=(e:K) ^ 3) →
        (∀ b':GL (Fin 3) K,elt b' 1∈B → ∃ e:Kˣ,(b':M3 K).det=(e:K) ^ 3):=by
      intro A B h0 τ0 hBA hall b' hb'
      rw [hBA] at hb';rcases hb' with ⟨y,hyA,hyeq⟩
      have hyr:y.right=1:=by
        have:=congrArg SemidirectProduct.rightHom hyeq
        simp only [MulEquiv.coe_toMonoidHom,MulAut.conj_apply,map_mul,map_inv] at this;change τ0*y.right * τ0⁻¹=1 at this;rw [L99 τ0 y.right,mul_assoc,mul_inv_cancel,mul_one] at this;exact this
      obtain ⟨b,hb⟩:=L83 y;rw [hyr] at hb
      have hbA:elt b 1∈A:=by rwa [← hb]
      obtain ⟨e,he⟩:=hall b hbA;rw [hb] at hyeq;change (MulAut.conj (elt h0 τ0)) (elt b 1)=elt b' 1 at hyeq;rw [L69,L118] at hyeq;obtain ⟨_,c,hc⟩:=hyeq
      let τe:Kˣ := Units.mk0 (τ0 (e:K)) ((map_ne_zero τ0).mpr e.ne_zero)
      refine ⟨c⁻¹ * τe,?_⟩
      have hd:=congrArg Matrix.det hc
      have hdetL:((h0*galGL τ0 b*h0⁻¹ : GL (Fin 3) K):M3 K).det = τ0 ((e:K) ^ 3):=by
        simp only [uvm,det_mul,L126]
        have hh0:(h0:M3 K).det*((h0⁻¹ : GL (Fin 3) K):M3 K).det=1:=by
          rw [← det_mul,← uvm,mul_inv_cancel,uvo,det_one]
        have hmap:((b:M3 K).map τ0).det = τ0 (b:M3 K).det:=by
          simpa using (RingHom.map_det (τ0:K →+* K) (b:M3 K)).symm
        rw [hmap,he];linear_combination τ0 ((e:K) ^ 3)*hh0
      rw [hdetL,map_pow,det_smul,Fintype.card_fin] at hd
      have hinv:(b':M3 K).det=((c:K)⁻¹ * τ0 (e:K)) ^ 3:=by
        rw [mul_pow,inv_pow];field_simp [c.ne_zero];linear_combination -hd
      simpa [τe,uvm,Units.val_inv_eq_inv_val] using hinv
    refine ⟨hconj_pres _ _ h τ hx,hconj_pres _ _ (galGL τ⁻¹ h⁻¹) τ⁻¹ ?_⟩
    ext z;simp only [Subgroup.mem_map,MulEquiv.coe_toMonoidHom,MulAut.conj_apply]
    have hinv:elt (galGL τ⁻¹ h⁻¹) τ⁻¹=(elt h τ)⁻¹ := (L134 h τ).symm
    rw [hinv,hx];constructor
    · intro hz;refine ⟨(MulAut.conj (elt h τ)) z,⟨z,hz,rfl⟩,by simp only [MulEquiv.coe_toMonoidHom,MulAut.conj_apply];group⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,hza⟩
      have:a=z:=by simp only [MulEquiv.coe_toMonoidHom,MulAut.conj_apply] at hza;rw [← hza];group
      rwa [← this]
  ·
    intro hcube
    have hfinish_P:∀ P:GL (Fin 3) K,
        elt (diagGL w') 1∈(Entry.heis σ w s d).toSubgroup.map (MulAut.conj (elt P 1)).toMonoidHom →
        elt (compGL d') 1∈(Entry.heis σ w s d).toSubgroup.map (MulAut.conj (elt P 1)).toMonoidHom →
        IsConjSubgroup (Entry.heis σ w s d).toSubgroup (Entry.heis σ' w' s' d').toSubgroup:=by
      intro P hD' hC'
      refine ⟨elt P 1,?_⟩
      set A':=(Entry.heis σ w s d).toSubgroup.map (MulAut.conj (elt P 1)).toMonoidHom
      have hA'max:IsMaxAbelian A':=L53 (L16 hV) (elt P 1)
      have hle:A' ≤ (Entry.heis σ' w' s' d').toSubgroup:=by
        intro x hx;obtain ⟨h,hx_eq⟩:=L83 x;set τ := x.right;rw [hx_eq] at hx ⊢;have hD:elt h τ * elt (diagGL w') 1=elt (diagGL w') 1*elt h τ := hA'max.1 _ hx _ hD'
        have hC:elt h τ * elt (compGL d') 1=elt (compGL d') 1*elt h τ := hA'max.1 _ hx _ hC'
        have hτw : τ (w':K)=(w':K):=L51 hV'.1 hV'.2.1 h τ hD hC
        set Fw':=Subfield.closure ({(w':K)} : Set K)
        have hτFw':∀ a∈Fw',τ a=a:=by
          intro a ha
          let Sfix:Subfield K :=
            { carrier := {a:K | τ a=a}
              mul_mem':=fun ha hb => by change τ (_*_)=_;rw [map_mul,ha,hb]
              one_mem':=map_one τ
              add_mem':=fun ha hb => by change τ (_+_)=_;rw [map_add,ha,hb]
              zero_mem':=map_zero τ
              neg_mem':=fun ha => by change τ (-_) = -_;rw [map_neg,ha]
              inv_mem':=fun {a} ha => by change τ a⁻¹=a⁻¹;rw [map_inv₀,ha] }
          exact (Subfield.closure_le.mpr (by rintro _ rfl;exact hτw):Fw' ≤ Sfix) ha
        have hσ'eq : σ'=L103 Fw':=L38 Fw' σ' hV'.2.2.1
        obtain ⟨k,hk⟩:=L5 Fw' τ hτFw'
        set S:=elt (diagGL s') σ'
        have hS_in:S∈(Entry.heis σ' w' s' d').toSubgroup:=sgsc (by simp [Entry.toSubgroup,S])
        have he'_comm:=(L16 hV').1
        have hSD:S*elt (diagGL w') 1=elt (diagGL w') 1*S :=
          he'_comm _ hS_in _ (sgsc (by simp [Entry.toSubgroup]))
        have hSC:S*elt (compGL d') 1=elt (compGL d') 1*S :=
          he'_comm _ hS_in _ (sgsc (by simp [Entry.toSubgroup]))
        set y:=elt h τ * (S ^ k)⁻¹
        have hy_right:y.right=1:=by
          dsimp [y]
          have hSpow:(S ^ k).right = σ' ^ k:=by change SemidirectProduct.rightHom (S ^ k) = σ' ^ k;rw [map_pow];rfl
          change τ * ((S ^ k).right)⁻¹=1;rw [hSpow,hσ'eq,hk.2,mul_inv_cancel]
        obtain ⟨h',hh'⟩:=L83 y;rw [hy_right] at hh'
        have hSk_D:∀ n:ℕ,S ^ n*elt (diagGL w') 1=elt (diagGL w') 1*S ^ n:=fun n => by
          induction n with | zero => simp | succ n ih => rw [pow_succ,mul_assoc,hSD,← mul_assoc,ih,mul_assoc]
        have hSk_C:∀ n:ℕ,S ^ n*elt (compGL d') 1=elt (compGL d') 1*S ^ n:=fun n => by
          induction n with | zero => simp | succ n ih => rw [pow_succ,mul_assoc,hSC,← mul_assoc,ih,mul_assoc]
        have hyD:elt h' 1*elt (diagGL w') 1=elt (diagGL w') 1*elt h' 1:=by
          rw [← hh'];dsimp [y]
          have hinvD:(S ^ k)⁻¹*elt (diagGL w') 1=elt (diagGL w') 1*(S ^ k)⁻¹ := by
            calc _=(S ^ k)⁻¹*(elt (diagGL w') 1*S ^ k)*(S ^ k)⁻¹ := by group
              _=(S ^ k)⁻¹*(S ^ k*elt (diagGL w') 1)*(S ^ k)⁻¹ := by rw [← hSk_D k]
              _=_:=by group
          rw [mul_assoc,hinvD,← mul_assoc,hD,mul_assoc]
        have hyC:elt h' 1*elt (compGL d') 1=elt (compGL d') 1*elt h' 1:=by
          rw [← hh'];dsimp [y]
          have hinvC:(S ^ k)⁻¹*elt (compGL d') 1=elt (compGL d') 1*(S ^ k)⁻¹ := by
            calc _=(S ^ k)⁻¹*(elt (compGL d') 1*S ^ k)*(S ^ k)⁻¹ := by group
              _=(S ^ k)⁻¹*(S ^ k*elt (compGL d') 1)*(S ^ k)⁻¹ := by rw [← hSk_C k]
              _=_:=by group
          rw [mul_assoc,hinvC,← mul_assoc,hC,mul_assoc]
        have hy_in:y∈(Entry.heis σ' w' s' d').toSubgroup:=by
          rw [hh']
          exact Subgroup.closure_mono (by intro z hz;simp at hz ⊢;tauto)
            (L34 hV'.1 hV'.2.1 h' hyD hyC)
        rw [show elt h τ = y*S ^ k by dsimp [y];group]
        exact mul_mem hy_in (pow_mem hS_in k)
      exact le_antisymm (hA'max.2 (L16 hV').1 hle) hle
    have hw'_cases:w'=w∨w'=w ^ 2:=by
      have hw'3:(w':K) ^ 3=1:=by rw [← Units.val_pow_eq_pow_val,hV'.1,uvo]
      rcases L74 hV.1 hV.2.1 (w':K) hw'3 with h1 | hw1 | hw2
      · exact absurd (Units.ext h1) hV'.2.1
      · exact Or.inl (Units.ext hw1)
      · exact Or.inr (Units.ext (by rw [Units.val_pow_eq_pow_val];exact hw2))
    have hdiag_pow:∀ (w0:Kˣ) (k:ℕ),diagGL (w0 ^ k)=(diagGL w0) ^ k:=fun w0 k => by
      induction k with
      | zero => apply Units.ext;ext i j;fin_cases i <;> fin_cases j <;> simp [L116]
      | succ k ih =>
        apply Units.ext;rw [pow_succ (diagGL w0),uvm,← ih]
        ext i j;fin_cases i <;> fin_cases j <;>
          simp [L116,mul_apply,vecMul,dotProduct,diagonal_apply,fs3,Units.val_pow_eq_pow_val,pow_succ] <;> ring
    have hD_in_of_same:∀ P:GL (Fin 3) K,
        (elt (diagGL w) 1∈(Entry.heis σ w s d).toSubgroup.map (MulAut.conj (elt P 1)).toMonoidHom ∨
         elt (diagGL (w ^ 2)) 1∈(Entry.heis σ w s d).toSubgroup.map (MulAut.conj (elt P 1)).toMonoidHom) →
        elt (diagGL w') 1∈(Entry.heis σ w s d).toSubgroup.map (MulAut.conj (elt P 1)).toMonoidHom:=by
      intro P hDw
      have hpow:∀ u:Kˣ,elt (diagGL (u ^ 2)) 1=elt (diagGL u) 1*elt (diagGL u) 1:=fun u => by
        rw [L131,L90,mul_one,← sq,← hdiag_pow]
      rcases hDw with h1 | h2
      · rcases hw'_cases with hw' | hw'
        · rw [hw'];exact h1
        · rw [hw',hpow];exact mul_mem h1 h1
      · rcases hw'_cases with hw' | hw'
        · have hweq:elt (diagGL w') 1=elt (diagGL (w ^ 2)) 1*elt (diagGL (w ^ 2)) 1:=by
            rw [← hpow (w ^ 2),hw',← pow_mul,show (2:ℕ)*2=3+1 from rfl,pow_succ,hV.1,one_mul]
          rw [hweq];exact mul_mem h2 h2
        · rw [hw'];exact h2
    have hconj_Du:∀ (u d0:Kˣ),
        diagGL u*diagGL w*(diagGL u)⁻¹=diagGL w ∧
        elt (diagGL u*compGL d0*(diagGL u)⁻¹) 1=elt (compGL (u⁻¹ ^ 3*d0)) 1:=by
      intro u d0;constructor
      · rw [mul_inv_eq_iff_eq_mul];apply Units.ext;rw [uvm,uvm]
        ext i j;fin_cases i <;> fin_cases j <;>
          simp [L116,mul_apply,vecMul,dotProduct,diagonal_apply,fs3] <;> ring
      · rw [L118];refine ⟨rfl,u,?_⟩
        have h1:(diagGL u:M3 K)*(compGL d0:M3 K) =
            (u:K)•((compGL (u⁻¹ ^ 3*d0):M3 K)*(diagGL u:M3 K)):=by
          ext i j;fin_cases i <;> fin_cases j <;>
            simp [L116,L119,S_mo_378037.comp,mul_apply,vecMul,dotProduct,diagonal_apply,fs3,
              uvm,Units.val_pow_eq_pow_val,Units.val_inv_eq_inv_val] <;>
            field_simp [u.ne_zero]
        rw [uvm,uvm,h1,smul_mul_assoc,ma,
          ← uvm,mul_inv_cancel,uvo,mul_one]
    have hex_rel:(∃ u:Kˣ,d'=u⁻¹ ^ 3*d)∨(∃ u:Kˣ,d'=u⁻¹ ^ 3*d⁻¹):=by
      let _:Fintype Kˣ := Fintype.ofFinite Kˣ;obtain ⟨γ,hγ⟩:=IsCyclic.exists_generator (α := Kˣ);obtain ⟨a,ha⟩:=hγ d;obtain ⟨b,hb⟩:=hγ d'
      have hcube_iff:∀ (x:Kˣ) (k:ℤ),γ ^ k=x → ((∃ e:Kˣ,e ^ 3=x)↔(3:ℤ) ∣ k):=by
        intro x k hk;constructor
        · rintro ⟨e,rfl⟩;obtain ⟨m,hm⟩:=hγ e
          have hord_dvd:(orderOf γ : ℤ) ∣ (3*m - k):=by
            dsimp only at hm
            rw [orderOf_dvd_iff_zpow_eq_one,_root_.zpow_sub,mul_comm (3:ℤ) m,_root_.zpow_mul,
              show (3:ℤ)=((3:ℕ):ℤ) from rfl,zpow_natCast,hm,hk,mul_inv_cancel]
          have h3ord:3 ∣ orderOf γ := by
            have h3w:orderOf w=3:=by
              have hdvd:orderOf w ∣ 3:=orderOf_dvd_iff_pow_eq_one.mpr hV.1
              have hne1:orderOf w≠1:=fun h1 => hV.2.1 (by simpa [h1] using pow_orderOf_eq_one w)
              have hpos:0 < orderOf w:=orderOf_pos_iff.mpr (isOfFinOrder_of_finite w)
              have hle:orderOf w ≤ 3:=Nat.le_of_dvd (by decide) hdvd
              interval_cases h:orderOf w
              · exact absurd rfl hne1
              · exact absurd hdvd (by decide)
              · rfl
            have hcard:orderOf γ = Fintype.card Kˣ := by
              rw [← Nat.card_eq_fintype_card,← Nat.card_zpowers]
              exact Nat.card_congr (Equiv.subtypeUnivEquiv fun y => Subgroup.mem_zpowers_iff.mpr (hγ y))
            rw [hcard,← h3w];exact orderOf_dvd_card
          obtain ⟨q,hq⟩:=h3ord;obtain ⟨t,ht⟩:=hord_dvd
          have hq':(orderOf γ : ℤ)=3*q:=by exact_mod_cast hq
          exact ⟨m - q*t,by linear_combination -ht - t*hq'⟩
        · rintro ⟨m,rfl⟩;refine ⟨γ ^ m,?_⟩
          rw [← hk,mul_comm,_root_.zpow_mul,show (3:ℤ)=((3:ℕ):ℤ) from rfl,zpow_natCast]
      rw [hcube_iff d a ha,hcube_iff d' b hb] at hcube
      have hm1:a % 3=0∨a % 3=1∨a % 3=2:=by omega
      have hm2:b % 3=0∨b % 3=1∨b % 3=2:=by omega
      have hfrom_diff:(3:ℤ) ∣ (a - b) → ∃ u:Kˣ,d'=u⁻¹ ^ 3*d:=by
        rintro ⟨m,hm⟩;refine ⟨γ ^ m,?_⟩
        dsimp only at ha hb
        rw [← ha,← hb,← _root_.zpow_neg,← zpow_natCast,← _root_.zpow_mul,← _root_.zpow_add]
        congr 1;omega
      have hfrom_sum:(3:ℤ) ∣ (a+b) → ∃ u:Kˣ,d'=u⁻¹ ^ 3*d⁻¹ := by
        rintro ⟨m,hm⟩;refine ⟨γ ^ (-m),?_⟩
        dsimp only at ha hb
        rw [← ha,← hb,← _root_.zpow_neg,← _root_.zpow_neg,← zpow_natCast,← _root_.zpow_mul,← _root_.zpow_add]
        congr 1;omega
      rcases hm1 with ha0 | ha1 | ha2 <;> rcases hm2 with hb0 | hb1 | hb2
      · exact Or.inl (hfrom_diff (by omega))
      · exfalso;exact absurd (hcube.mp (Int.dvd_of_emod_eq_zero ha0)) (by omega)
      · exfalso;exact absurd (hcube.mp (Int.dvd_of_emod_eq_zero ha0)) (by omega)
      · exfalso;exact absurd (hcube.mpr (Int.dvd_of_emod_eq_zero hb0)) (by omega)
      · exact Or.inl (hfrom_diff (by omega))
      · exact Or.inr (hfrom_sum (by omega))
      · exfalso;exact absurd (hcube.mpr (Int.dvd_of_emod_eq_zero hb0)) (by omega)
      · exact Or.inr (hfrom_sum (by omega))
      · exact Or.inl (hfrom_diff (by omega))
    rcases hex_rel with ⟨u,rfl⟩ | ⟨u,rfl⟩
    · refine hfinish_P (diagGL u) ?_ ?_
      · refine hD_in_of_same (diagGL u) (Or.inl ⟨elt (diagGL w) 1,sgsc (by simp [Entry.toSubgroup]),?_⟩)
        change (MulAut.conj (elt (diagGL u) 1)) (elt (diagGL w) 1)=_;rw [L104,(hconj_Du u d).1]
      · refine ⟨elt (compGL d) 1,sgsc (by simp [Entry.toSubgroup]),?_⟩
        change (MulAut.conj (elt (diagGL u) 1)) (elt (compGL d) 1)=_;rw [L104,(hconj_Du u d).2]
    ·
      let Qmat:M3 K := !![(d:K)⁻¹,0,0;0,0,1;0,1,0]
      have hQdet:Qmat.det≠0:=by
        simp [Qmat,det_fin_three]
      let Q:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero Qmat hQdet
      have hQinv_val:((Q⁻¹ : GL (Fin 3) K):M3 K) = !![(d:K),0,0;0,0,1;0,1,0]:=by
        have h1:Qmat * !![(d:K),0,0;0,0,1;0,1,0]=1:=by
          ext i j;fin_cases i <;> fin_cases j <;> simp [Qmat,mul_apply,fs3]
        have h2:=congrArg (((Q⁻¹ : GL (Fin 3) K):M3 K) * ·) h1
        rw [← ma,show ((Q⁻¹ : GL (Fin 3) K):M3 K)*Qmat=1 by
          exact congrArg Units.val (inv_mul_cancel Q),one_mul,mul_one] at h2;exact h2.symm
      have hQD:Q*diagGL w*Q⁻¹=diagGL (w ^ 2):=by
        apply Units.ext;rw [uvm,uvm,hQinv_val]
        ext i j;fin_cases i <;> fin_cases j <;>
          simp [Q,Qmat,L116,mul_apply,vecMul,dotProduct,diagonal_apply,fs3,Units.val_pow_eq_pow_val]
        rw [← pow_mul,show (2:ℕ)*2=3+1 from rfl,pow_succ,← Units.val_pow_eq_pow_val,hV.1,uvo,one_mul]
      have hQC:Q*(compGL d)⁻¹*Q⁻¹=compGL d⁻¹ := by
        have hCinv:((compGL d)⁻¹ : GL (Fin 3) K)=GeneralLinearGroup.mkOfDetNeZero !![0,1,0;0,0,1;(d:K)⁻¹,0,0]
            (by simp [det_fin_three,inv_ne_zero d.ne_zero]):=by
          apply Units.ext
          have h1:(compGL d:M3 K) * !![0,1,0;0,0,1;(d:K)⁻¹,0,0]=1:=by
            ext i j;fin_cases i <;> fin_cases j <;> simp [L119,S_mo_378037.comp,mul_apply,fs3]
          have h2:=congrArg ((((compGL d)⁻¹ : GL (Fin 3) K):M3 K) * ·) h1;rw [← ma,← uvm,inv_mul_cancel,uvo,one_mul,mul_one] at h2;exact h2.symm
        apply Units.ext;rw [uvm,uvm,hQinv_val,hCinv]
        ext i j;fin_cases i <;> fin_cases j <;>
          simp [Q,Qmat,L119,S_mo_378037.comp,mul_apply,fs3,Units.val_inv_eq_inv_val]
      refine hfinish_P (diagGL u*Q) ?_ ?_
      · refine hD_in_of_same (diagGL u*Q) (Or.inr ⟨elt (diagGL w) 1,sgsc (by simp),?_⟩)
        change (MulAut.conj (elt (diagGL u*Q) 1)) (elt (diagGL w) 1)=_
        rw [L104,_root_.mul_inv_rev,show diagGL u*Q * diagGL w*(Q⁻¹*(diagGL u)⁻¹) =
          diagGL u*(Q*diagGL w*Q⁻¹)*(diagGL u)⁻¹ by group,hQD]
        congr 1;rw [mul_inv_eq_iff_eq_mul];apply Units.ext;rw [uvm,uvm]
        ext i j;fin_cases i <;> fin_cases j <;>
          simp [L116,mul_apply,vecMul,dotProduct,diagonal_apply,fs3] <;> ring
      · have hCinv_in:elt (compGL d)⁻¹ 1∈(Entry.heis σ w s d).toSubgroup:=by
          have:elt (compGL d)⁻¹ 1=(elt (compGL d) 1)⁻¹ := by rw [L134,inv_one,L90]
          rw [this];exact inv_mem (sgsc (by simp [Entry.toSubgroup]))
        refine ⟨elt (compGL d)⁻¹ 1,hCinv_in,?_⟩
        change (MulAut.conj (elt (diagGL u*Q) 1)) (elt (compGL d)⁻¹ 1)=_
        rw [L104,_root_.mul_inv_rev,show diagGL u*Q * (compGL d)⁻¹*(Q⁻¹*(diagGL u)⁻¹) =
          diagGL u*(Q*(compGL d)⁻¹*Q⁻¹)*(diagGL u)⁻¹ by group,hQC,(hconj_Du u d⁻¹).2]
lemma L41 (F:Subfield K) {T:Shape K} (hT:T.Over F)
    {M:M3 K} (hM:M∈T.ring F) (i j:Fin 3):M i j∈F:=by
  cases T with
  | col =>
    rw [L62 F] at hM;obtain ⟨x,y,z,hx,hy,hz,rfl⟩:=hM
    fin_cases i <;> fin_cases j <;> simp [hx,hy,hz,F.zero_mem]
  | row =>
    rw [L63 F] at hM;obtain ⟨x,y,z,hx,hy,hz,rfl⟩:=hM
    fin_cases i <;> fin_cases j <;> simp [hx,hy,hz,F.zero_mem]
  | cyclic a b c =>
    rcases hT with ⟨ha,hb,hc,_⟩
    rw [L37 F ha hb hc] at hM;obtain ⟨x,y,z,hx,hy,hz,rfl⟩:=hM
    fin_cases i <;> fin_cases j <;>
      simp [S_mo_378037.comp,sq] <;>
      repeat (first | apply F.add_mem | apply F.mul_mem | exact F.zero_mem | exact hx | exact hy | exact hz | exact ha | exact hb | exact hc)
lemma L87 (F:Subfield K) {T:Shape K} (hT:T.Over F)
    (b:GL (Fin 3) K) (hb:(b:M3 K)∈T.ring F) :
    ((b⁻¹ : GL (Fin 3) K):M3 K)∈T.ring F:=by
  have hbm:∀ i j,(b:M3 K) i j∈F:=fun i j => L41 F hT hb i j
  have htrF:(b:M3 K).trace∈F:=by
    simp only [Matrix.trace,Matrix.diag,fs3];exact F.add_mem (F.add_mem (hbm 0 0) (hbm 1 1)) (hbm 2 2)
  have hcofF:L88 (b:M3 K)∈F:=by
    dsimp [L88]
    exact F.add_mem (F.add_mem (F.sub_mem (F.mul_mem (hbm 0 0) (hbm 1 1)) (F.mul_mem (hbm 0 1) (hbm 1 0)))
      (F.sub_mem (F.mul_mem (hbm 0 0) (hbm 2 2)) (F.mul_mem (hbm 0 2) (hbm 2 0))))
      (F.sub_mem (F.mul_mem (hbm 1 1) (hbm 2 2)) (F.mul_mem (hbm 1 2) (hbm 2 1)))
  have hdetF:(b:M3 K).det∈F:=by
    rw [det_fin_three]
    repeat (first | apply F.add_mem | apply F.sub_mem | apply F.mul_mem | exact hbm _ _)
  have hdet_ne:(b:M3 K).det≠0:=(isUnit_iff_isUnit_det _ |>.mp b.isUnit).ne_zero;have hch:=L32 (b:M3 K)
  have hinv_eq:((b⁻¹ : GL (Fin 3) K):M3 K) =
      ((b:M3 K).det)⁻¹ •
        ((b:M3 K) ^ 2 - (b:M3 K).trace•(b:M3 K) +
          L88 (b:M3 K)•1):=by
    have hmul:(b:M3 K) *
        ((b:M3 K) ^ 2 - (b:M3 K).trace•(b:M3 K) +
          L88 (b:M3 K)•1) =
        (b:M3 K).det•1:=by
      rw [mul_add,mul_sub,← pow_succ',Matrix.mul_smul,Matrix.mul_smul,← sq,mul_one];exact sub_eq_zero.mp hch
    have h1:=congrArg (fun M => ((b:M3 K).det)⁻¹•(((b⁻¹ : GL (Fin 3) K):M3 K)*M)) hmul
    rw [← ma,← uvm,inv_mul_cancel,uvo,one_mul,Matrix.mul_smul,mul_one,
      smul_smul,inv_mul_cancel₀ hdet_ne,one_smul] at h1
    exact h1.symm
  rw [hinv_eq]
  have hsm:∀ c∈F,∀ X∈T.ring F,c•X∈T.ring F:=fun c hc X hX => by
    rw [← L40];exact mul_mem (srsc (Or.inl ⟨c,hc,rfl⟩)) hX
  exact hsm _ (F.inv_mem hdetF) _ (add_mem (sub_mem (pow_mem hb 2) (hsm _ htrF _ hb)) (hsm _ hcofF _ (one_mem _)))
lemma L17 [Finite K] {F:Subfield K} {σ : RingAut K} {T:Shape K} {g:GL (Fin 3) K}
    (hV:(Entry.comm F σ T g).Valid) (x:PGammaL K) :
    x∈(Entry.comm F σ T g).toSubgroup ↔
      ∃ (b:GL (Fin 3) K) (k:ℕ),(b:M3 K)∈T.ring F∧x=elt b 1*(elt g σ) ^ k:=by
  have hσ_eq : σ = L103 F:=L38 F σ hV.1
  set r:=orderOf σ
  have hnormF:norm σ g∈T.ring F:=by
    rw [hσ_eq];exact L72 F hV.2.1 g hV.2.2
  let ng:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero (norm σ g) (L66 σ g)
  have hgr:(elt g σ) ^ r=elt ng 1:=by
    rw [show r=orderOf σ from rfl,L95]
    congr 1;apply Units.ext;exact L111 g σ (orderOf σ)
  have hcomm_bg:∀ (b:GL (Fin 3) K),(b:M3 K)∈T.ring F →
      elt b 1*elt g σ = elt g σ * elt b 1:=fun b hb =>
    (L15 hV).1 _ (sgsc (Or.inl ⟨b,hb,rfl⟩)) _
      (sgsc (Or.inr rfl))
  have hcomm_bgk:∀ (b:GL (Fin 3) K) (k:ℕ),(b:M3 K)∈T.ring F →
      elt b 1*(elt g σ) ^ k=(elt g σ) ^ k*elt b 1:=fun b k hb => by
    induction k with | zero => simp | succ k ih => rw [pow_succ,← mul_assoc,ih,mul_assoc,hcomm_bg b hb,← mul_assoc]
  constructor
  · intro hx
    let Qsub:Subgroup (PGammaL K) :=
      { carrier := {y | ∃ (b:GL (Fin 3) K) (k:ℕ),(b:M3 K)∈T.ring F∧y=elt b 1*(elt g σ) ^ k}
        one_mem':=⟨1,0,one_mem _,by simp [L132]⟩
        mul_mem':=by
          rintro _ _ ⟨b1,k1,hb1,rfl⟩ ⟨b2,k2,hb2,rfl⟩
          refine ⟨b1*b2,k1+k2,mul_mem hb1 hb2,?_⟩
          rw [pow_add,mul_assoc (elt b1 1),← mul_assoc ((elt g σ) ^ k1),← hcomm_bgk b2 k1 hb2,
            mul_assoc (elt b2 1),← mul_assoc (elt b1 1),L131,L90,mul_one]
        inv_mem':=by
          rintro _ ⟨b,k,hb,rfl⟩
          have:Finite (RingAut K):=L79
          have hrpos:0 < r:=orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ);let m:=k / r+1
          have hle:k ≤ m*r:=by dsimp [m];nlinarith [Nat.lt_div_mul_add hrpos (a:=k)]
          refine ⟨b⁻¹*(ng⁻¹) ^ m,m*r - k,mul_mem (L87 F hV.2.1 b hb) (pow_mem (L87 F hV.2.1 ng hnormF) m),?_⟩
          have hng_pow:elt (ng⁻¹ ^ m) 1=((elt g σ) ^ (m*r))⁻¹ := by
            rw [mul_comm m r,pow_mul,hgr]
            have hpow_inv:∀ n:ℕ,elt (ng⁻¹ ^ n) 1=((elt ng 1) ^ n)⁻¹ := fun n => by
              induction n with
              | zero => rw [pow_zero,pow_zero,inv_one,L132]
              | succ n ih =>
                rw [pow_succ',pow_succ,_root_.mul_inv_rev,← ih,
                  show (elt ng 1)⁻¹=elt ng⁻¹ 1 by rw [L134,inv_one,L90],
                  L131,L90,mul_one]
            exact hpow_inv m
          have hbinv:elt b⁻¹ 1=(elt b 1)⁻¹ := by rw [L134,inv_one,L90]
          have hmul_b:elt (b⁻¹*ng⁻¹ ^ m) 1=(elt b 1)⁻¹*((elt g σ) ^ (m*r))⁻¹ := by
            rw [← hbinv,← hng_pow,L131,L90,mul_one]
          have hpow_split:(elt g σ) ^ (m*r)=(elt g σ) ^ k*(elt g σ) ^ (m*r - k):=by
            rw [← pow_add,Nat.add_sub_of_le hle]
          have hcomm_inv:((elt g σ) ^ k)⁻¹*(elt b 1)⁻¹=(elt b 1)⁻¹*((elt g σ) ^ k)⁻¹ := by
            rw [← _root_.mul_inv_rev,← _root_.mul_inv_rev,hcomm_bgk b k hb]
          rw [hmul_b,_root_.mul_inv_rev,hcomm_inv,hpow_split,_root_.mul_inv_rev];group
      }
    have hle:(Entry.comm F σ T g).toSubgroup ≤ Qsub:=by
      rw [Entry.toSubgroup,Subgroup.closure_le];rintro y (⟨b,hb,rfl⟩ | rfl)
      · exact ⟨b,0,hb,by simp⟩
      · exact ⟨1,1,one_mem _,by simp [L132]⟩
    exact hle hx
  · rintro ⟨b,k,hb,rfl⟩
    have hg_in:elt g σ∈(Entry.comm F σ T g).toSubgroup:=sgsc (Or.inr rfl);exact mul_mem (sgsc (Or.inl ⟨b,hb,rfl⟩)) (pow_mem hg_in k)
lemma L14 [Finite K] (F:Subfield K) {T:Shape K} (hT:T.Over F)
    (R:Subring (M3 K))
    (hunits:∀ b:GL (Fin 3) K,(b:M3 K)∈T.ring F → (b:M3 K)∈R) :
    T.ring F ≤ R:=by
  classical
  have hsc:∀ c∈F,scalar (Fin 3) c∈R:=by
    intro c hc
    by_cases hc0:c=0
    · rw [hc0,map_zero];exact R.zero_mem
    · let u:GL (Fin 3) K:=L129 (Units.mk0 c hc0)
      exact hunits u (srsc (Or.inl ⟨c,hc,rfl⟩))
  rw [Shape.ring,Subring.closure_le];rintro M (⟨c,hc,rfl⟩ | hgen)
  · exact hsc c hc
  · cases T with
    | col =>
      rcases hgen with rfl | rfl
      · have h1:(1:M3 K)+E13 K∈R :=
          hunits (GeneralLinearGroup.mkOfDetNeZero (1+E13 K) (by simp [E13,det_fin_three]))
            (add_mem (one_mem _) (srsc (Or.inr (Or.inl rfl))))
        rw [show !![(0:K),0,1;0,0,0;0,0,0]=(1+E13 K) - 1 by ext i j;fin_cases i <;> fin_cases j <;> simp [E13]]
        exact R.sub_mem h1 R.one_mem
      · have h1:(1:M3 K)+E23 K∈R :=
          hunits (GeneralLinearGroup.mkOfDetNeZero (1+E23 K) (by simp [E23,det_fin_three]))
            (add_mem (one_mem _) (srsc (Or.inr (Or.inr rfl))))
        rw [show !![(0:K),0,0;0,0,1;0,0,0]=(1+E23 K) - 1 by ext i j;fin_cases i <;> fin_cases j <;> simp [E23]]
        exact R.sub_mem h1 R.one_mem
    | row =>
      rcases hgen with rfl | rfl
      · have h1:(1:M3 K)+E12 K∈R :=
          hunits (GeneralLinearGroup.mkOfDetNeZero (1+E12 K) (by simp [E12,det_fin_three]))
            (add_mem (one_mem _) (srsc (Or.inr (Or.inl rfl))))
        rw [show !![(0:K),1,0;0,0,0;0,0,0]=(1+E12 K) - 1 by ext i j;fin_cases i <;> fin_cases j <;> simp [E12]]
        exact R.sub_mem h1 R.one_mem
      · have h1:(1:M3 K)+E13 K∈R :=
          hunits (GeneralLinearGroup.mkOfDetNeZero (1+E13 K) (by simp [E13,det_fin_three]))
            (add_mem (one_mem _) (srsc (Or.inr (Or.inr rfl))))
        rw [show !![(0:K),0,1;0,0,0;0,0,0]=(1+E13 K) - 1 by ext i j;fin_cases i <;> fin_cases j <;> simp [E13]]
        exact R.sub_mem h1 R.one_mem
    | cyclic a b c =>
      rcases hgen with rfl
      rcases hT with ⟨haF,hbF,hcF,hF2_cond⟩
      set C:=comp a b c
      have hCin:C∈(Shape.cyclic a b c).ring F:=srsc (Or.inr rfl)
      by_cases hex_t:∃ t∈F,(scalar (Fin 3) t+C).det≠0
      · obtain ⟨t,htF,hdet⟩:=hex_t
        have h1:scalar (Fin 3) t+C∈R :=
          hunits (GeneralLinearGroup.mkOfDetNeZero _ hdet) (add_mem (srsc (Or.inl ⟨t,htF,rfl⟩)) hCin)
        rw [show C=(scalar (Fin 3) t+C) - scalar (Fin 3) t by abel]
        exact R.sub_mem h1 (hsc t htF)
      ·
        push Not at hex_t
        let _:Fintype F:=Fintype.ofFinite F
        have hdet_eq:∀ t:K,(scalar (Fin 3) t+C).det=t ^ 3+c * t ^ 2 - b*t + a:=fun t => by
          simp [C,S_mo_378037.comp,det_fin_three,scalar_apply];ring
        have ha0:a=0:=by have:=hex_t 0 F.zero_mem;rw [hdet_eq] at this;simpa using this
        have hcard_le3:Fintype.card F ≤ 3:=by
          let Q:Polynomial K:=Polynomial.C c*Polynomial.X ^ 2+(Polynomial.C (-b)*Polynomial.X+Polynomial.C a);let P:Polynomial K:=Polynomial.X ^ 3+Q
          have hQdeg:Q.degree < (Polynomial.X ^ 3:Polynomial K).degree:=by
            have hdeg_cm:∀ (u:K) (n:ℕ),(Polynomial.C u*(Polynomial.X:Polynomial K) ^ n).degree ≤ (n:WithBot ℕ):=fun u n =>
              le_trans (Polynomial.degree_mul_le _ _) (by
                calc (Polynomial.C u).degree+(Polynomial.X ^ n:Polynomial K).degree
                    ≤ 0+(n:WithBot ℕ):=add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow])
                  _=_:=zero_add _)
            rw [Polynomial.degree_X_pow]
            refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt (lt_of_le_of_lt (hdeg_cm c 2) (by decide)) ?_)
            refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (lt_of_le_of_lt Polynomial.degree_C_le (by decide)))
            simpa only [pow_one] using lt_of_le_of_lt (hdeg_cm (-b) 1) (by decide)
          have hPmonic:P.Monic:=(Polynomial.monic_X_pow 3).add_of_left hQdeg
          have hPdeg:P.natDegree=3:=Polynomial.natDegree_eq_of_degree_eq_some (by
            change P.degree = ↑(3:ℕ)
            rw [show P=Polynomial.X ^ 3+Q from rfl,Polynomial.degree_add_eq_left_of_degree_lt hQdeg,Polynomial.degree_X_pow])
          have hsub:(Finset.univ.image (fun x:F => (x:K))).val⊆P.roots:=by
            intro t ht;simp only [Finset.mem_val,Finset.mem_image,Finset.mem_univ,true_and] at ht
            obtain ⟨⟨t,htF⟩,rfl⟩:=ht;rw [Polynomial.mem_roots hPmonic.ne_zero,Polynomial.IsRoot]
            have:P.eval t=(scalar (Fin 3) t+C).det:=by rw [hdet_eq];simp [P,Q];ring
            rw [this];exact hex_t t htF
          have hle:=Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub);rw [Finset.card_val,Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_univ] at hle
          exact le_trans hle (le_trans (Polynomial.card_roots' P) (by rw [hPdeg]))
        have hcard_ge2:2 ≤ Fintype.card F:=Fintype.one_lt_card
        interval_cases hFcard:Fintype.card F
        · exfalso
          have hF2:Nat.card F=2:=by rw [Nat.card_eq_fintype_card];exact hFcard
          have h1:1+c - b+a=0:=by have:=hex_t 1 F.one_mem;rw [hdet_eq] at this;simpa using this
          have h2zero:(1:K)+1=0:=by
            have hsub:({(0:F),(1:F)} : Finset F)=Finset.univ:=by
              apply Finset.eq_univ_of_card
              rw [Finset.card_pair (fun h => zero_ne_one (congrArg Subtype.val h)),hFcard]
            have hmem:(⟨(1:K)+1,F.add_mem F.one_mem F.one_mem⟩:F)∈({(0:F),(1:F)} : Finset F):=by
              rw [hsub];exact Finset.mem_univ _
            simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
            rcases hmem with h0 | h1';exact congrArg Subtype.val h0
            exfalso;exact one_ne_zero (by have:=congrArg Subtype.val h1';change (1:K)+1=1 at this;linear_combination this)
          exact hF2_cond hF2 ⟨ha0,by linear_combination h1+b * h2zero - h2zero⟩
        · have h2ne0:(2:K)≠0:=by
            intro h20
            haveI:CharP F 2:=(CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (Subtype.ext (by change (2:K)=0;exact h20))
            obtain ⟨n,hn⟩:=FiniteField.card F 2;rw [hFcard] at hn
            exact absurd (show 2 ∣ 3 by rw [hn.2];exact dvd_pow_self 2 (PNat.ne_zero n)) (by decide)
          have h1:1+c - b=0:=by have:=hex_t 1 F.one_mem;rw [hdet_eq,ha0] at this;simpa using this
          have hm1 : -1+c + b=0:=by have:=hex_t (-1) (F.neg_mem F.one_mem);rw [hdet_eq,ha0] at this;ring_nf at this ⊢;exact this
          have hc0:c=0:=(mul_eq_zero.mp (show (2:K)*c=0 by linear_combination h1+hm1)).resolve_left h2ne0
          have hb1:b=1:=by linear_combination -h1+hc0
          have h3zero:(3:K)=0:=by
            have hne_m1:(-1:F)≠1:=fun h => h2ne0 (by have:=congrArg Subtype.val h;change (-1:K)=1 at this;linear_combination -this)
            have hsub:({(0:F),(1:F),(-1:F)} : Finset F)=Finset.univ:=by
              apply Finset.eq_univ_of_card
              rw [Finset.card_insert_of_notMem (by simp [zero_ne_one,zero_ne_one.symm]),Finset.card_pair hne_m1.symm,hFcard]
            have hmem:(⟨(1:K)+1 + 1,F.add_mem (F.add_mem F.one_mem F.one_mem) F.one_mem⟩:F)∈({(0:F),(1:F),(-1:F)} : Finset F):=by
              rw [hsub];exact Finset.mem_univ _
            simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
            rcases hmem with h0 | h1' | hm1'
            · have:=congrArg Subtype.val h0;change (1:K)+1 + 1=0 at this;linear_combination this
            · exfalso;exact h2ne0 (by have:=congrArg Subtype.val h1';change (1:K)+1 + 1=1 at this;linear_combination this)
            · exfalso;exact h2ne0 (mul_self_eq_zero.mp (by have:=congrArg Subtype.val hm1';change (1:K)+1 + 1 = -1 at this;linear_combination this))
          have hC3:C ^ 3=C:=by
            dsimp [C];rw [ha0,hb1,hc0];simpa using L128 (0:K) 1 0
          have hU1_det:((1:M3 K)+C ^ 2).det≠0:=by
            intro h0
            have hinv:((1:M3 K)+C ^ 2)*(1+C ^ 2)=1:=by
              rw [add_mul,mul_add,mul_add,one_mul,mul_one,← pow_add,show (2:ℕ)+2=4 from rfl,
                show C ^ 4=C ^ 2 by rw [pow_succ,hC3,sq]]
              ext i j;simp;linear_combination ((C ^ 2) i j)*h3zero
            have:=congrArg Matrix.det hinv;rw [det_mul,h0,zero_mul,det_one] at this;exact zero_ne_one this
          have hU2_det:((1:M3 K)+C - C ^ 2).det≠0:=by
            intro h0
            have hinv:((1:M3 K)+C - C ^ 2)*(1+C - C ^ 2)=1:=by
              have h1':((1:M3 K)+C - C ^ 2)*(1+C - C ^ 2) =
                  1+(2:K)•C+(-1:K)•C ^ 2+(-2:K)•C ^ 3+C ^ 4:=by
                simp only [sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one]
                rw [show C*C=C ^ 2 from (sq C).symm,show C*C ^ 2=C ^ 3 from (pow_succ' C 2).symm,
                  show C ^ 2*C=C ^ 3 from (pow_succ C 2).symm,show C ^ 2*C ^ 2=C ^ 4 from by rw [← pow_add]]
                ext i j;simp;ring
              rw [h1',hC3,show C ^ 4=C ^ 2 by rw [pow_succ,hC3,sq]];ext i j;simp;ring
            have:=congrArg Matrix.det hinv;rw [det_mul,h0,zero_mul,det_one] at this;exact zero_ne_one this
          have hU1_R:(1:M3 K)+C ^ 2∈R :=
            hunits (GeneralLinearGroup.mkOfDetNeZero _ hU1_det) (add_mem (one_mem _) (pow_mem hCin 2))
          have hU2_R:(1:M3 K)+C - C ^ 2∈R :=
            hunits (GeneralLinearGroup.mkOfDetNeZero _ hU2_det) (sub_mem (add_mem (one_mem _) hCin) (pow_mem hCin 2))
          rw [show C=((1+C ^ 2)+(1+C - C ^ 2)) - scalar (Fin 3) (2:K) by
            ext i j;fin_cases i <;> fin_cases j <;> simp [scalar_apply] <;> ring]
          exact R.sub_mem (R.add_mem hU1_R hU2_R) (hsc 2 (by rw [show (2:K)=1+1 by norm_num];exact F.add_mem F.one_mem F.one_mem))
lemma L8 (a b c:K) {N1 N2:M3 K}
    (h1:N1∈(Shape.cyclic a b c).ring ⊤) (h2:N2∈(Shape.cyclic a b c).ring ⊤)
    (h1sq:N1 ^ 2=0) (h2sq:N2 ^ 2=0) (h1ne:N1≠0) :
    ∃ r:K,N2=r•N1:=by
  by_contra hno;push Not at hno
  set C:=comp a b c
  have h12_li:LinearIndependent K ![((1:M3 K)),N1,N2]:=by
    rw [Fintype.linearIndependent_iff];intro cs hs;rw [fs3] at hs;simp only [cons_val_zero,cons_val_one,Matrix.cons_val_two,head_cons,Matrix.tail_cons] at hs;have hcomm12:N1*N2=N2*N1:=L125 _ N1 N2 h1 h2
    have hmul:(cs 0•(1:M3 K))*(cs 0•1+cs 1•N1+cs 2•N2)=0:=by rw [hs,mul_zero]
    have hc0:cs 0=0:=by
      by_contra hc0ne
      have hcube:(cs 1•N1+cs 2•N2) ^ 3=0:=by
        have hsq':(cs 1•N1+cs 2•N2) ^ 2=(2*cs 1*cs 2)•(N1*N2):=by
          rw [sq,add_mul,mul_add,mul_add,smul_mul_assoc,Matrix.mul_smul,smul_mul_assoc,Matrix.mul_smul,
            smul_mul_assoc,Matrix.mul_smul,smul_mul_assoc,Matrix.mul_smul,← sq,h1sq,← sq,h2sq,hcomm12]
          ext i j;simp;ring
        rw [pow_succ',hsq',add_mul,Matrix.mul_smul,Matrix.mul_smul,smul_mul_assoc,smul_mul_assoc,
          ← ma N1 N1,← sq,h1sq,zero_mul,
          show N2*(N1*N2)=N1*(N2*N2) by rw [← ma,← hcomm12,ma],
          ← sq,h2sq,mul_zero]
        simp
      have hsc_eq:cs 0•(1:M3 K) = -(cs 1•N1+cs 2•N2):=by
        rw [← eq_neg_of_add_eq_zero_left (show cs 0•(1:M3 K)+(cs 1•N1+cs 2•N2)=0 by
          rw [← add_assoc];exact hs)]
      have h3:(cs 0 ^ 3)•(1:M3 K)=0:=by
        calc (cs 0 ^ 3)•(1:M3 K)=(cs 0•(1:M3 K)) ^ 3:=by
              rw [_root_.smul_pow,one_pow]
          _=(-(cs 1•N1+cs 2•N2)) ^ 3:=by rw [hsc_eq]
          _ = -((cs 1•N1+cs 2•N2) ^ 3):=by rw [Odd.neg_pow (by decide:Odd 3)]
          _=0:=by rw [hcube,neg_zero]
      exact pow_ne_zero 3 hc0ne (by simpa using congrFun (congrFun h3 0) 0)
    rw [hc0,zero_smul,zero_add] at hs
    have hc2:cs 2=0:=by
      by_contra hc2ne;apply hno (-(cs 1 / cs 2))
      have h':=congrArg ((cs 2)⁻¹•·) hs;rw [smul_add,smul_smul,smul_smul,inv_mul_cancel₀ hc2ne,one_smul,smul_zero] at h'
      rw [eq_neg_of_add_eq_zero_right h'];ext i j
      simp only [Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv];ring
    rw [hc2,zero_smul,add_zero] at hs;have hc1:cs 1=0:=(smul_eq_zero.mp hs).resolve_right h1ne
    intro i;fin_cases i <;> assumption
  let S:=L55 (Shape.cyclic a b c)
  have hliS:LinearIndependent K ![((⟨1,one_mem _⟩:S)),(⟨N1,h1⟩:S),(⟨N2,h2⟩:S)]:=by
    rw [Fintype.linearIndependent_iff];intro cs hs
    have hv : ∑ i:Fin 3,cs i•![((1:M3 K)),N1,N2] i=0:=by
      have:=congrArg Subtype.val hs;rw [AddSubmonoidClass.coe_finsetSum,fs3] at this
      rw [fs3];simpa using this
    exact Fintype.linearIndependent_iff.mp h12_li cs hv
  have htop:Submodule.span K (Set.range ![((⟨1,one_mem _⟩:S)),(⟨N1,h1⟩:S),(⟨N2,h2⟩:S)]) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hliS,Fintype.card_fin,L10])
  have hspan:∀ X∈(Shape.cyclic a b c).ring ⊤,∃ x y z:K,X=x•1+y•N1+z•N2:=by
    intro X hX
    have hmem:(⟨X,hX⟩:S)∈Submodule.span K (Set.range ![((⟨1,one_mem _⟩:S)),(⟨N1,h1⟩:S),(⟨N2,h2⟩:S)]):=by
      rw [htop];trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem;obtain ⟨cs,hcs⟩:=hmem
    refine ⟨cs 0,cs 1,cs 2,?_⟩
    have hv:=congrArg Subtype.val hcs;rw [AddSubmonoidClass.coe_finsetSum,fs3] at hv
    simpa using hv.symm
  have hN12:N1*N2=0:=by
    by_contra hne
    obtain ⟨a0,b0,c0,hprod⟩:=hspan (N1*N2) (mul_mem h1 h2);have hcomm12:N1*N2=N2*N1:=L125 _ N1 N2 h1 h2
    have hsq12:(N1*N2)*(N1*N2)=0:=by
      calc _=(N1*N1)*(N2*N2):=by simp only [ma];rw [← ma N2 N1,← hcomm12,ma]
        _=0:=by rw [← sq,h1sq,zero_mul]
    have ha0:a0=0:=by
      have h':=congrArg ((N1*N2) * ·) hprod
      rw [hsq12,mul_add,mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,mul_one,
        show (N1*N2)*N1=0 by rw [hcomm12,ma,← sq,h1sq,mul_zero],
        show (N1*N2)*N2=0 by rw [ma,← sq,h2sq,mul_zero],
        smul_zero,smul_zero,add_zero,add_zero] at h'
      exact (smul_eq_zero.mp h'.symm).resolve_right hne
    rw [ha0,zero_smul,zero_add] at hprod
    have hc0:c0=0:=by
      have h':=congrArg (N1 * ·) hprod;rw [← ma,← sq,h1sq,zero_mul,mul_add,Matrix.mul_smul,Matrix.mul_smul,← sq,h1sq,smul_zero,zero_add] at h';exact (smul_eq_zero.mp h'.symm).resolve_right hne
    have hb0:b0=0:=by
      have h':=congrArg (· * N2) hprod;rw [ma,← sq,h2sq,mul_zero,add_mul,smul_mul_assoc,smul_mul_assoc,← sq,h2sq,smul_zero,add_zero] at h';exact (smul_eq_zero.mp h'.symm).resolve_right hne
    rw [hb0,hc0,zero_smul,zero_smul,add_zero] at hprod;exact hne hprod
  obtain ⟨x,y,z,hCeq⟩:=hspan C (srsc (Or.inr rfl))
  have hCsq:(C - x•(1:M3 K)) ^ 2=0:=by
    have hsub:C - x•(1:M3 K)=y•N1+z•N2:=by rw [hCeq];abel
    rw [hsub,sq,add_mul,mul_add,mul_add,smul_mul_assoc,Matrix.mul_smul,smul_mul_assoc,Matrix.mul_smul,
      smul_mul_assoc,Matrix.mul_smul,smul_mul_assoc,Matrix.mul_smul,← sq,h1sq,← sq,h2sq,
      hN12,show N2*N1=0 by rw [L125 _ N2 N1 h2 h1,hN12]]
    simp
  have hexp:(x ^ 2)•(1:M3 K)+(-(2*x))•C+(1:K)•C ^ 2=0:=by
    rw [← hCsq,sq (C - x•(1:M3 K)),sub_mul,mul_sub,mul_sub,
      Matrix.mul_smul,smul_mul_assoc,Matrix.mul_smul,smul_mul_assoc,smul_smul,one_mul,mul_one,← sq]
    ext i j;simp;ring
  have hcol:=L57 a b c (x ^ 2) (-(2*x)) 1;rw [hexp] at hcol;dsimp at hcol;have h01:=hcol.2.2;simp at h01
lemma L71 [Finite K] (σ : RingAut K) (g₁ g₂:GL (Fin 3) K)
    (hcomm:∀ i j:ℕ,(g₁:M3 K).map (σ ^ i)*(g₂:M3 K).map (σ ^ j) =
      (g₂:M3 K).map (σ ^ j)*(g₁:M3 K).map (σ ^ i)) :
    norm σ (g₁*g₂)=norm σ g₁*norm σ g₂:=by
  unfold S_mo_378037.norm
  suffices ∀ n:ℕ,((List.range n).map fun i => ((g₁*g₂:GL (Fin 3) K):M3 K).map ⇑(σ ^ i)).prod =
      ((List.range n).map fun i => (g₁:M3 K).map ⇑(σ ^ i)).prod *
      ((List.range n).map fun i => (g₂:M3 K).map ⇑(σ ^ i)).prod from this (orderOf σ)
  intro n;induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.prod_append,List.map_append,List.prod_append,
      List.map_append,List.prod_append,ih]
    simp only [List.map_singleton,List.prod_singleton,uvm,L112]
    have hcomm_prod:∀ m:ℕ,
        ((List.range m).map fun i => (g₂:M3 K).map ⇑(σ ^ i)).prod *
          (g₁:M3 K).map ⇑(σ ^ n) =
        (g₁:M3 K).map ⇑(σ ^ n) *
          ((List.range m).map fun i => (g₂:M3 K).map ⇑(σ ^ i)).prod:=by
      intro m;induction m with
      | zero => simp
      | succ m ihm =>
        rw [List.range_succ,List.map_append,List.prod_append];simp only [List.map_singleton,List.prod_singleton,ma];rw [← hcomm n m,← ma,ihm,ma]
    simp only [ma]
    rw [← ma ((List.range n).map _).prod ((g₁:M3 K).map ⇑(σ ^ n)),
      hcomm_prod n,ma]
lemma L24 [Finite K] {F:Subfield K} {σ : RingAut K} {T':Shape K}
    {g g' h b':GL (Fin 3) K} {τ : RingAut K} {μ : Kˣ}
    (hσ_eq : σ = L103 F) (hT'Over:T'.Over F) (hg':(g':M3 K)∈T'.ring ⊤)
    (hb'_ring:(b':M3 K)∈T'.ring F)
    (hg_rel:(h:M3 K)*(g:M3 K).map τ *
      ((h:M3 K).map σ)⁻¹ =
      (μ : K)•((b':M3 K)*(g':M3 K))) :
    (h:M3 K)*(norm σ g).map τ * ((h⁻¹ : GL (Fin 3) K):M3 K) =
      (L121 F (μ : K))•((b':M3 K) ^ orderOf σ * norm σ g'):=by
  have hσ_pow_fix:∀ (k:ℕ) (a:K),a∈F → (σ ^ k) a=a:=fun k a ha => by
    induction k with | zero => rfl | succ j ih => rw [L20,ih,hσ_eq,(L9 F a).mpr ha]
  have hb'_fix_all:∀ m:ℕ,(b':M3 K).map ⇑(σ ^ m)=(b':M3 K):=fun m => by
    induction m with
    | zero => exact L75 _
    | succ m ihm => rw [pow_succ',← L105,ihm,hσ_eq,L25 F hT'Over hb'_ring]
  have hdet_hpow:∀ m:ℕ,((h:M3 K).map ⇑(σ ^ m)).det≠0:=fun m => by
    rw [show ((h:M3 K).map ⇑(σ ^ m)).det=(σ ^ m) (h:M3 K).det from
      (RingHom.map_det ((σ ^ m:RingAut K):K →+* K) _).symm]
    exact (_root_.map_ne_zero (σ ^ m)).mpr (isUnit_iff_isUnit_det _ |>.mp h.isUnit).ne_zero
  have hstep:∀ k:ℕ,
      (h:M3 K)*(((List.range k).map fun i => (g:M3 K).map ⇑(σ ^ i)).prod).map τ *
        ((h:M3 K).map ⇑(σ ^ k))⁻¹ =
      (∏ i∈Finset.range k,(σ ^ i) (μ : K)) •
        ((b':M3 K) ^ k*((List.range k).map fun i => (g':M3 K).map ⇑(σ ^ i)).prod):=by
    intro k;induction k with
    | zero =>
      simp only [List.range_zero,List.map_nil,List.prod_nil,L114,mul_one,pow_zero,
        L75,Finset.range_zero,Finset.prod_empty,one_smul]
      have hdet:(h:M3 K).det≠0:=(isUnit_iff_isUnit_det _ |>.mp h.isUnit).ne_zero;exact mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
    | succ k ih =>
      rw [List.range_succ,List.map_append,List.prod_append,List.map_append,List.prod_append,
        Finset.prod_range_succ,pow_succ]
      simp only [List.map_singleton,List.prod_singleton,L112]
      have hg_k:(h:M3 K).map ⇑(σ ^ k)*((g:M3 K).map ⇑(σ ^ k)).map τ *
          ((h:M3 K).map ⇑(σ ^ (k+1)))⁻¹ =
          (σ ^ k) (μ : K)•((b':M3 K)*(g':M3 K).map ⇑(σ ^ k)):=by
        have h1:=congrArg (fun M => M.map ⇑(σ ^ k)) hg_rel
        have hdet_hσ : ((h:M3 K).map σ).det≠0:=by simpa using hdet_hpow 1
        have hinv_k:(((h:M3 K).map σ)⁻¹).map ⇑(σ ^ k) =
            ((h:M3 K).map ⇑(σ ^ (k+1)))⁻¹ := by
          have hm:(h:M3 K).map ⇑(σ ^ (k+1))*(((h:M3 K).map σ)⁻¹).map ⇑(σ ^ k)=1:=by
            rw [pow_succ,← L105,← L112,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_hσ),L114]
          have h2:=congrArg (((h:M3 K).map ⇑(σ ^ (k+1)))⁻¹ * ·) hm;rwa [← ma,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet_hpow (k+1))),one_mul,mul_one] at h2
        rw [L112,L112,L101,L112,hb'_fix_all k,hinv_k,
          L105,L99 (σ ^ k) τ,← L105] at h1
        exact h1
      have hhk_inv:((h:M3 K).map ⇑(σ ^ k))⁻¹*(h:M3 K).map ⇑(σ ^ k)=1 :=
        nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet_hpow k))
      have hb'_comm_prod:((List.range k).map fun i => (g':M3 K).map ⇑(σ ^ i)).prod *
          (b':M3 K) =
          (b':M3 K)*((List.range k).map fun i => (g':M3 K).map ⇑(σ ^ i)).prod:=by
        refine L125 T' _ _ ?_ (L122 T' le_top hb'_ring)
        have:∀ l:List (M3 K),(∀ M∈l,M∈T'.ring ⊤) → l.prod∈T'.ring ⊤ := fun l hl => by
          induction l with | nil => exact one_mem _ | cons a l ihl => exact mul_mem (hl a (by simp)) (ihl fun M hM => hl M (by simp [hM]))
        refine this _ fun M hM => ?_
        simp only [List.mem_map,List.mem_range] at hM;obtain ⟨i,_,rfl⟩:=hM;exact L65 F hT'Over (σ ^ i) (hσ_pow_fix i) hg'
      let P1:M3 K:=((List.range k).map fun i => (g:M3 K).map ⇑(σ ^ i)).prod
      let P2:M3 K:=((List.range k).map fun i => (g':M3 K).map ⇑(σ ^ i)).prod
      have hstep_calc:(h:M3 K)*(P1.map τ * ((g:M3 K).map ⇑(σ ^ k)).map τ) *
            ((h:M3 K).map ⇑(σ ^ (k+1)))⁻¹ =
          ((∏ i∈Finset.range k,(σ ^ i) (μ : K))*(σ ^ k) (μ : K)) •
            (((b':M3 K) ^ k*(b':M3 K)) *
              (P2*(g':M3 K).map ⇑(σ ^ k))):=by
        calc (h:M3 K)*(P1.map τ * ((g:M3 K).map ⇑(σ ^ k)).map τ) *
              ((h:M3 K).map ⇑(σ ^ (k+1)))⁻¹
            = ((h:M3 K)*P1.map τ * ((h:M3 K).map ⇑(σ ^ k))⁻¹) *
              ((h:M3 K).map ⇑(σ ^ k)*((g:M3 K).map ⇑(σ ^ k)).map τ *
                ((h:M3 K).map ⇑(σ ^ (k+1)))⁻¹):=by
              simp only [ma];rw [← ma ((h:M3 K).map ⇑(σ ^ k))⁻¹,hhk_inv,one_mul]
          _=((∏ i∈Finset.range k,(σ ^ i) (μ : K))*(σ ^ k) (μ : K)) •
              (((b':M3 K) ^ k*P2) *
                ((b':M3 K)*(g':M3 K).map ⇑(σ ^ k))):=by
              rw [ih,hg_k,smul_mul_assoc,Matrix.mul_smul,smul_smul]
          _=((∏ i∈Finset.range k,(σ ^ i) (μ : K))*(σ ^ k) (μ : K)) •
              (((b':M3 K) ^ k*(b':M3 K)) *
                (P2*(g':M3 K).map ⇑(σ ^ k))):=by
              congr 1;simp only [ma]
              rw [← ma P2 (b':M3 K),hb'_comm_prod,ma]
      exact hstep_calc
  have hr:=hstep (orderOf σ);rw [pow_orderOf_eq_one,L75] at hr
  have hhinv:(h:M3 K)⁻¹=((h⁻¹ : GL (Fin 3) K):M3 K):=by
    have hdet:(h:M3 K).det≠0:=(isUnit_iff_isUnit_det _ |>.mp h.isUnit).ne_zero
    have hhmul:(h:M3 K)*((h⁻¹ : GL (Fin 3) K):M3 K)=1 :=
      congrArg Units.val (mul_inv_cancel h)
    have hm:=congrArg (((h:M3 K)⁻¹) * ·) hhmul;rw [← ma,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),one_mul,mul_one] at hm;exact hm.symm
  rw [hhinv] at hr
  simpa only [S_mo_378037.norm,L121,hσ_eq] using hr
set_option maxHeartbeats 800000 in
lemma L61 [Finite K] {F F':Subfield K} {σ σ':RingAut K} {T T':Shape K} {g g':GL (Fin 3) K}
    (hV:(Entry.comm F σ T g).Valid) (hV':(Entry.comm F' σ' T' g').Valid)
    (hconj:IsConjSubgroup (Entry.comm F σ T g).toSubgroup (Entry.comm F' σ' T' g').toSubgroup) :
    (Entry.comm F σ T g).Rel (Entry.comm F' σ' T' g'):=by
  classical
  let _:Fintype K:=Fintype.ofFinite K
  have hσ_eq : σ = L103 F:=L38 F σ hV.1
  have hσ'_eq : σ'=L103 F':=L38 F' σ' hV'.1
  rcases hconj with ⟨x,hx⟩
  obtain ⟨h,hx_eq⟩:=L83 x;set τ := x.right;rw [hx_eq] at hx
  have hmap_right:∀ (F0:Subfield K) (σ0:RingAut K) (T0:Shape K) (g0:GL (Fin 3) K),
      (Entry.comm F0 σ0 T0 g0).toSubgroup.map SemidirectProduct.rightHom=Subgroup.zpowers σ0:=by
    intro F0 σ0 T0 g0;apply le_antisymm
    · rw [Subgroup.map_le_iff_le_comap,Entry.toSubgroup,Subgroup.closure_le]
      rintro y (⟨b,_,rfl⟩ | rfl)
      · exact (Subgroup.zpowers σ0).one_mem
      · exact Subgroup.mem_zpowers σ0
    · rw [Subgroup.zpowers_le];exact ⟨elt g0 σ0,sgsc (Or.inr rfl),rfl⟩
  have hzpow_eq:Subgroup.zpowers σ = Subgroup.zpowers σ':=by
    have hmap_comp:((Entry.comm F σ T g).toSubgroup.map (MulAut.conj (elt h τ)).toMonoidHom).map SemidirectProduct.rightHom =
        (Entry.comm F σ T g).toSubgroup.map (SemidirectProduct.rightHom.comp (MulAut.conj (elt h τ)).toMonoidHom) :=
      Subgroup.map_map _ _ _
    have hcomp:SemidirectProduct.rightHom.comp (MulAut.conj (elt h τ)).toMonoidHom=SemidirectProduct.rightHom:=by
      apply MonoidHom.ext;intro y;simp only [MonoidHom.coe_comp,Function.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,map_mul,map_inv];change τ * y.right * τ⁻¹=y.right;rw [L99 τ y.right,mul_assoc,mul_inv_cancel,mul_one]
    rw [← hmap_right F σ T g,← hmap_right F' σ' T' g',hx,hmap_comp,hcomp]
  have hFF':F=F':=by
    have hfix:∀ F0:Subfield K,L89 (Subgroup.zpowers (L103 F0))=F0:=fun F0 => by
      ext a;constructor
      · intro ha;exact (L9 F0 a).mp (ha (L103 F0) (Subgroup.mem_zpowers _))
      · intro ha ρ hρ;obtain ⟨k,rfl⟩:=Subgroup.mem_zpowers_iff.mp hρ
        have h1:∀ n:ℕ,((L103 F0) ^ n) a=a:=fun n => by
          induction n with | zero => rfl | succ n ih => rw [L20,ih,(L9 F0 a).mpr ha]
        have:Finite (RingAut K):=L79
        have hrpos:0 < orderOf (L103 F0):=orderOf_pos_iff.mpr (isOfFinOrder_of_finite _)
        have hnn:0 ≤ k % (orderOf (L103 F0):ℤ):=Int.emod_nonneg k (by omega)
        rw [← zpow_mod_orderOf,← Int.toNat_of_nonneg hnn,zpow_natCast];exact h1 _
    rw [← hfix F,← hfix F',← hσ_eq,← hσ'_eq,hzpow_eq]
  subst hFF'
  have hσσ' : σ = σ':=hσ_eq.trans hσ'_eq.symm
  subst hσσ'
  have hσ_pow_fix:∀ (k:ℕ) (a:K),a∈F → (σ ^ k) a=a:=fun k a ha => by
    induction k with | zero => rfl | succ j ih => rw [L20,ih,hσ_eq,(L9 F a).mpr ha]
  have hg_conj_in:elt (h*galGL τ g*(galGL σ h)⁻¹) σ∈(Entry.comm F σ T' g').toSubgroup:=by
    rw [hx];exact ⟨elt g σ,sgsc (Or.inr rfl),by change (MulAut.conj (elt h τ)) (elt g σ)=_;exact L68 h τ g σ⟩
  have hratio_in:elt (h*galGL τ g*(galGL σ h)⁻¹*g'⁻¹) 1∈(Entry.comm F σ T' g').toSubgroup:=by
    have h1:elt (h*galGL τ g*(galGL σ h)⁻¹) σ * (elt g' σ)⁻¹=elt (h*galGL τ g*(galGL σ h)⁻¹*g'⁻¹) 1:=by
      rw [L134,L131,← L115,mul_inv_cancel,L90]
    rw [← h1];exact mul_mem hg_conj_in (inv_mem (sgsc (Or.inr rfl)))
  obtain ⟨b0',k0,hb0'ring,hratio_eq⟩:=(L17 hV' _).mp hratio_in
  have hσk0 : σ ^ k0=1:=by
    have:=congrArg SemidirectProduct.rightHom hratio_eq
    simp only [map_mul,map_pow] at this;change (1:RingAut K)=1 * σ ^ k0 at this;rw [one_mul] at this;exact this.symm
  obtain ⟨q0,hq0⟩:=orderOf_dvd_iff_pow_eq_one.mpr hσk0;let ng':GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero (norm σ g') (L66 σ g')
  have hng'_ring:(ng':M3 K)∈T'.ring F:=by
    change norm σ g'∈T'.ring F;rw [hσ_eq];exact L72 F hV'.2.1 g' hV'.2.2
  have hpow_g':(elt g' σ) ^ k0=elt (ng' ^ q0) 1:=by
    rw [hq0,pow_mul]
    have h1:(elt g' σ) ^ orderOf σ = elt ng' 1:=by
      rw [L95];congr 1;apply Units.ext;exact L111 g' σ (orderOf σ)
    rw [h1]
    have hpow_elt:∀ n:ℕ,(elt ng' 1) ^ n=elt (ng' ^ n) 1:=fun n => by
      induction n with | zero => simp [L132] | succ n ih => rw [pow_succ,pow_succ,ih,L131,L90,mul_one]
    exact hpow_elt q0
  let b':GL (Fin 3) K:=b0'*ng' ^ q0;have hb'_ring:(b':M3 K)∈T'.ring F:=mul_mem hb0'ring (pow_mem hng'_ring q0);rw [hpow_g',L131,L90,mul_one,L118] at hratio_eq;obtain ⟨_,μ,hμ_raw⟩:=hratio_eq
  have hg_rel:(h:M3 K)*(g:M3 K).map τ *
      ((h:M3 K).map σ)⁻¹ =
      (μ : K)•((b':M3 K)*(g':M3 K)):=by
    have h1:=congrArg (· * (g':M3 K)) hμ_raw;simp only [uvm,ma,smul_mul_assoc] at h1;rw [← uvm g'⁻¹ g',inv_mul_cancel,uvo,mul_one,← L123,L126,L126] at h1
    have hinv_map:((h⁻¹ : GL (Fin 3) K):M3 K).map σ = ((h:M3 K).map σ)⁻¹ := by
      have hdet:((h:M3 K).map σ).det≠0:=by
        rw [show ((h:M3 K).map σ).det = σ (h:M3 K).det from
          (RingHom.map_det (σ : K →+* K) _).symm]
        exact (map_ne_zero σ).mpr (isUnit_iff_isUnit_det _ |>.mp h.isUnit).ne_zero
      have hm:(h:M3 K).map σ * ((h⁻¹ : GL (Fin 3) K):M3 K).map σ = 1:=by
        rw [← L112,← uvm,mul_inv_cancel,uvo,L114]
      have h2:=congrArg (((h:M3 K).map σ)⁻¹ * ·) hm;rw [← ma,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),one_mul,mul_one] at h2;exact h2
    rw [hinv_map] at h1;dsimp [b'];simpa [uvm,ma] using h1
  let θ_mat:M3 K →+* M3 K :=
    { toFun:=fun X => (h:M3 K)*X.map τ * ((h⁻¹ : GL (Fin 3) K):M3 K)
      map_one':=by simp [L114]
      map_mul':=fun X Y => by
        rw [L112];simp only [ma]
        have hhi:((h⁻¹ : GL (Fin 3) K):M3 K)*(h:M3 K)=1 :=
          congrArg Units.val (inv_mul_cancel h)
        rw [← ma ((h⁻¹ : GL (Fin 3) K):M3 K),hhi,one_mul]
      map_zero':=by simp
      map_add':=fun X Y => by rw [L108,mul_add,add_mul] }
  have hθ_ring:T.ring F ≤ Subring.comap θ_mat (T'.ring F):=by
    apply L14 F hV.2.1;intro b hb;change θ_mat (b:M3 K)∈T'.ring F
    have hconj_in:elt (h*galGL τ b*h⁻¹) 1∈(Entry.comm F σ T' g').toSubgroup:=by
      rw [hx];exact ⟨elt b 1,sgsc (Or.inl ⟨b,hb,rfl⟩),
        by change (MulAut.conj (elt h τ)) (elt b 1)=_;exact L69 h τ b⟩
    have hmem_top : θ_mat (b:M3 K)∈T'.ring ⊤ := by
      have h1:=L27 F hV'.2.1 g' hV'.2.2 (h*galGL τ b*h⁻¹) (fun u hu =>
        (L15 hV').1 _ hconj_in _ (sgsc (Or.inl ⟨u,hu,rfl⟩)))
        (by rw [← hσ_eq];exact (L15 hV').1 _ hconj_in _ (sgsc (Or.inr rfl)))
      simpa [θ_mat,uvm,L126] using h1
    rw [L86 F hV'.2.1 _]
    refine ⟨hmem_top,?_⟩
    have hfix_θb:(θ_mat (b:M3 K)).map σ = θ_mat (b:M3 K):=by
      have hbg_comm:(g:M3 K).map τ * (b:M3 K).map τ =
          (b:M3 K).map τ * (g:M3 K).map τ := by
        rw [← L112,← L112,L125 T _ _ hV.2.2 (L122 T le_top hb)]
      have hb_fix:((b:M3 K).map τ).map σ = (b:M3 K).map τ := by
        rw [L105,L99 σ τ,← L105,hσ_eq,L25 F hV.2.1 hb]
      have hdet_hσ : ((h:M3 K).map σ).det≠0:=by
        rw [show ((h:M3 K).map σ).det = σ (h:M3 K).det from
          (RingHom.map_det (σ : K →+* K) _).symm]
        exact (map_ne_zero σ).mpr (isUnit_iff_isUnit_det _ |>.mp h.isUnit).ne_zero
      have hinv_hσ : ((h⁻¹ : GL (Fin 3) K):M3 K).map σ = ((h:M3 K).map σ)⁻¹ := by
        have hm:(h:M3 K).map σ * ((h⁻¹ : GL (Fin 3) K):M3 K).map σ = 1:=by
          rw [← L112,← uvm,mul_inv_cancel,uvo,L114]
        have h2:=congrArg (((h:M3 K).map σ)⁻¹ * ·) hm;rwa [← ma,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_hσ),one_mul,mul_one] at h2
      have hbg'_comm:((b':M3 K)*(g':M3 K)) * θ_mat (b:M3 K) =
          θ_mat (b:M3 K)*((b':M3 K)*(g':M3 K)) :=
        L125 T' _ _ (mul_mem (L122 T' le_top hb'_ring) hV'.2.2) hmem_top
      have hstep:((μ : K)•((b':M3 K)*(g':M3 K)))*(θ_mat (b:M3 K)).map σ =
          θ_mat (b:M3 K)*((μ : K)•((b':M3 K)*(g':M3 K))):=by
        rw [← hg_rel];dsimp [θ_mat];rw [L112,L112,hb_fix,hinv_hσ]
        have h1:((h:M3 K).map σ)⁻¹*(h:M3 K).map σ = 1 :=
          nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_hσ)
        have hhi:((h⁻¹ : GL (Fin 3) K):M3 K)*(h:M3 K)=1 :=
          congrArg Units.val (inv_mul_cancel h)
        calc (h:M3 K)*(g:M3 K).map τ * ((h:M3 K).map σ)⁻¹ *
              ((h:M3 K).map σ * (b:M3 K).map τ * ((h:M3 K).map σ)⁻¹)
            = (h:M3 K)*((g:M3 K).map τ * (b:M3 K).map τ) *
                ((h:M3 K).map σ)⁻¹ := by
              simp only [ma];rw [← ma ((h:M3 K).map σ)⁻¹,h1,one_mul]
          _=(h:M3 K)*((b:M3 K).map τ * (g:M3 K).map τ) *
                ((h:M3 K).map σ)⁻¹ := by rw [hbg_comm]
          _=(h:M3 K)*(b:M3 K).map τ * ((h⁻¹ : GL (Fin 3) K):M3 K) *
                ((h:M3 K)*(g:M3 K).map τ * ((h:M3 K).map σ)⁻¹):=by
              simp only [ma];rw [← ma ((h⁻¹ : GL (Fin 3) K):M3 K),hhi,one_mul]
      rw [smul_mul_assoc,Matrix.mul_smul,← hbg'_comm] at hstep
      have h2:=congrArg (fun M => ((b'*g')⁻¹ : GL (Fin 3) K).1*((μ : K)⁻¹•M)) hstep
      rw [smul_smul,smul_smul,inv_mul_cancel₀ μ.ne_zero,one_smul,one_smul,
        ← ma,
        show (((b'*g')⁻¹ : GL (Fin 3) K):M3 K)*((b':M3 K)*(g':M3 K))=1 by
          rw [← uvm,← uvm,inv_mul_cancel,uvo],
        one_mul] at h2
      rw [← ma,
        show (((b'*g')⁻¹ : GL (Fin 3) K):M3 K)*((b':M3 K)*(g':M3 K))=1 by
          rw [← uvm,← uvm,inv_mul_cancel,uvo],
        one_mul] at h2
      exact h2
    intro i j
    exact (L9 F _).mp (by rw [← hσ_eq];exact congrFun (congrFun hfix_θb i) j)
  let θ_inv_mat:M3 K →+* M3 K :=
    { toFun:=fun X => (((h⁻¹ : GL (Fin 3) K):M3 K)*X * (h:M3 K)).map ⇑(τ⁻¹)
      map_one':=by simp [L114]
      map_mul':=fun X Y => by
        rw [← L112];congr 1;simp only [ma]
        have hhh:(h:M3 K)*((h⁻¹ : GL (Fin 3) K):M3 K)=1 :=
          congrArg Units.val (mul_inv_cancel h)
        rw [← ma (h:M3 K),hhh,one_mul]
      map_zero':=by simp
      map_add':=fun X Y => by rw [mul_add,add_mul,L108] }
  have hθ_left_inv:∀ X,θ_inv_mat (θ_mat X)=X:=fun X => by
    dsimp [θ_mat,θ_inv_mat]
    have hhi:((h⁻¹ : GL (Fin 3) K):M3 K)*(h:M3 K)=1 :=
      congrArg Units.val (inv_mul_cancel h)
    have h1:((h⁻¹ : GL (Fin 3) K):M3 K) *
        ((h:M3 K)*X.map τ * ((h⁻¹ : GL (Fin 3) K):M3 K)) *
        (h:M3 K)=X.map τ := by
      calc _=(((h⁻¹ : GL (Fin 3) K):M3 K)*(h:M3 K))*X.map τ *
              (((h⁻¹ : GL (Fin 3) K):M3 K)*(h:M3 K)):=by simp only [ma]
        _=X.map τ := by rw [hhi,one_mul,mul_one]
    rw [h1,L105,inv_mul_cancel,L75]
  have hθ_right_inv:∀ X,θ_mat (θ_inv_mat X)=X:=fun X => by
    dsimp [θ_mat,θ_inv_mat];rw [L105,mul_inv_cancel,L75]
    have hhh:(h:M3 K)*((h⁻¹ : GL (Fin 3) K):M3 K)=1 :=
      congrArg Units.val (mul_inv_cancel h)
    calc _=((h:M3 K)*((h⁻¹ : GL (Fin 3) K):M3 K))*X *
            ((h:M3 K)*((h⁻¹ : GL (Fin 3) K):M3 K)):=by simp only [ma]
      _=X:=by rw [hhh,one_mul,mul_one]
  have hcard_ring:∀ (S0:Shape K),S0.Over F → Nat.card (S0.ring F)=(Nat.card F) ^ 3:=by
    intro S0 hS0;let _:Fintype F:=Fintype.ofFinite F;let _:Fintype (S0.ring F):=Fintype.ofFinite _;rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    cases S0 with
    | col =>
      let e:F × F × F ≃ Shape.col.ring F :=
        { toFun:=fun p => ⟨!![p.1.1,0,p.2.1.1;0,p.1.1,p.2.2.1;0,0,p.1.1],
            (L62 F _).mpr ⟨p.1.1,p.2.1.1,p.2.2.1,p.1.2,p.2.1.2,p.2.2.2,rfl⟩⟩
          invFun:=fun M => (⟨M.1 0 0,L41 F (T := .col) trivial M.2 0 0⟩,
            ⟨M.1 0 2,L41 F (T := .col) trivial M.2 0 2⟩,
            ⟨M.1 1 2,L41 F (T := .col) trivial M.2 1 2⟩)
          left_inv:=fun ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩ => by simp
          right_inv:=fun ⟨M,hM⟩ => by
            apply Subtype.ext;rw [L62 F] at hM;obtain ⟨x,y,z,_,_,_,rfl⟩:=hM;simp }
      rw [← Fintype.card_congr e,Fintype.card_prod,Fintype.card_prod];ring
    | row =>
      let e:F × F × F ≃ Shape.row.ring F :=
        { toFun:=fun p => ⟨!![p.1.1,p.2.1.1,p.2.2.1;0,p.1.1,0;0,0,p.1.1],
            (L63 F _).mpr ⟨p.1.1,p.2.1.1,p.2.2.1,p.1.2,p.2.1.2,p.2.2.2,rfl⟩⟩
          invFun:=fun M => (⟨M.1 0 0,L41 F (T := .row) trivial M.2 0 0⟩,
            ⟨M.1 0 1,L41 F (T := .row) trivial M.2 0 1⟩,
            ⟨M.1 0 2,L41 F (T := .row) trivial M.2 0 2⟩)
          left_inv:=fun ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩ => by simp
          right_inv:=fun ⟨M,hM⟩ => by
            apply Subtype.ext;rw [L63 F] at hM;obtain ⟨x,y,z,_,_,_,rfl⟩:=hM;simp }
      rw [← Fintype.card_congr e,Fintype.card_prod,Fintype.card_prod];ring
    | cyclic a b c =>
      rcases hS0 with ⟨ha,hb,hc,hcond⟩
      let e:F × F × F ≃ (Shape.cyclic a b c).ring F :=
        { toFun:=fun p => ⟨p.1.1•1+p.2.1.1•comp a b c+p.2.2.1•(comp a b c) ^ 2,
            (L37 F ha hb hc _).mpr ⟨p.1.1,p.2.1.1,p.2.2.1,p.1.2,p.2.1.2,p.2.2.2,rfl⟩⟩
          invFun:=fun M => (⟨M.1 0 0,L41 F (T := .cyclic a b c) ⟨ha,hb,hc,hcond⟩ M.2 0 0⟩,
            ⟨M.1 1 0,L41 F (T := .cyclic a b c) ⟨ha,hb,hc,hcond⟩ M.2 1 0⟩,
            ⟨M.1 2 0,L41 F (T := .cyclic a b c) ⟨ha,hb,hc,hcond⟩ M.2 2 0⟩)
          left_inv:=fun ⟨⟨x,_⟩,⟨y,_⟩,⟨z,_⟩⟩ => by
            have hcol:=L57 a b c x y z;simp [hcol.1,hcol.2.1,hcol.2.2]
          right_inv:=fun ⟨M,hM⟩ => by
            apply Subtype.ext;rw [L37 F ha hb hc] at hM;obtain ⟨x,y,z,_,_,_,rfl⟩:=hM;have hcol:=L57 a b c x y z
            simp [hcol.1,hcol.2.1,hcol.2.2] }
      rw [← Fintype.card_congr e,Fintype.card_prod,Fintype.card_prod];ring
  let θ_hom:T.ring F →+* T'.ring F :=
    { toFun:=fun X => ⟨θ_mat X.1,hθ_ring X.2⟩
      map_one':=Subtype.ext (map_one θ_mat)
      map_mul':=fun X Y => Subtype.ext (map_mul θ_mat X.1 Y.1)
      map_zero':=Subtype.ext (map_zero θ_mat)
      map_add':=fun X Y => Subtype.ext (map_add θ_mat X.1 Y.1) }
  have hθ_inj:Function.Injective θ_hom:=fun X Y hXY =>
    Subtype.ext (by have:=congrArg (fun Z:T'.ring F => θ_inv_mat Z.1) hXY;simpa [θ_hom,hθ_left_inv] using this)
  have hθ_bij:Function.Bijective θ_hom:=by
    let _:Fintype (T.ring F):=Fintype.ofFinite _;let _:Fintype (T'.ring F):=Fintype.ofFinite _
    refine (Fintype.bijective_iff_injective_and_card θ_hom).mpr ⟨hθ_inj,?_⟩
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,hcard_ring T hV.2.1,hcard_ring T' hV'.2.1]
  let θ : T.ring F ≃+* T'.ring F:=RingEquiv.ofBijective θ_hom hθ_bij
  have hPcol_iff:∀ (S0:Shape K),S0.Over F →
      (S0 = .col↔∃ N1 N2:M3 K,N1∈S0.ring F∧N2∈S0.ring F ∧
        N1 ^ 2=0∧N2 ^ 2=0∧∃ v:Fin 3 → K,N1 *ᵥ v≠0∧∀ c:K,N2 *ᵥ v≠c•(N1 *ᵥ v)):=by
    intro S0 hS0;cases S0 with
    | col =>
      refine ⟨fun _ => ⟨E13 K,E23 K,srsc (Or.inr (Or.inl rfl)),
        srsc (Or.inr (Or.inr rfl)),
        by ext i j;fin_cases i <;> fin_cases j <;> simp [sq,E13,mul_apply,fs3],
        by ext i j;fin_cases i <;> fin_cases j <;> simp [sq,E23,mul_apply,fs3],
        (![0,0,1]:Fin 3 → K),fun h => (one_ne_zero:(1:K)≠0) (by simpa [E13,mulVec,dotProduct,fs3] using congrFun h 0),
        fun c h => (one_ne_zero:(1:K)≠0) (by simpa [E13,E23,mulVec,dotProduct,fs3] using congrFun h 1)⟩,
        fun _ => rfl⟩
    | row =>
      refine ⟨(fun h => nomatch h),fun ⟨N1,N2,hN1,hN2,hN1sq,hN2sq,v,h1ne,h2ind⟩ => ?_⟩
      exfalso;rw [L63 F] at hN1 hN2;obtain ⟨x1,y1,z1,_,_,_,rfl⟩:=hN1;obtain ⟨x2,y2,z2,_,_,_,rfl⟩:=hN2
      have hx1:x1=0:=mul_self_eq_zero.mp (by simpa [sq,mul_apply,fs3] using congrFun (congrFun hN1sq 0) 0)
      have hx2:x2=0:=mul_self_eq_zero.mp (by simpa [sq,mul_apply,fs3] using congrFun (congrFun hN2sq 0) 0)
      have h10:y1*v 1+z1*v 2≠0:=by
        intro h0;apply h1ne;ext i;fin_cases i <;> simp [hx1,mulVec,dotProduct,fs3,h0]
      have h10':v 1*y1+v 2*z1≠0:=by rwa [mul_comm (v 1),mul_comm (v 2)]
      apply h2ind ((y2*v 1+z2*v 2) / (y1*v 1+z1*v 2))
      ext i;fin_cases i
      · simp [hx1,hx2,mulVec,dotProduct,fs3];field_simp [h10,h10']
      · simp [hx1,hx2,mulVec,dotProduct,fs3]
      · simp [hx1,hx2,mulVec,dotProduct,fs3]
    | cyclic a b c =>
      refine ⟨(fun h => nomatch h),fun ⟨N1,N2,hN1,hN2,hN1sq,hN2sq,v,h1ne,h2ind⟩ => ?_⟩
      exfalso
      have hN1ne:N1≠0:=fun h0 => h1ne (by rw [h0,zero_mulVec])
      obtain ⟨r,rfl⟩:=L8 a b c (L122 _ le_top hN1) (L122 _ le_top hN2) hN1sq hN2sq hN1ne;exact h2ind r (smul_mulVec r N1 v)
  have hPcol_transport:∀ (R1 R2:Subring (M3 K)) (h0:GL (Fin 3) K) (τ0:RingAut K),
      (∀ X∈R1,(h0:M3 K)*X.map τ0*((h0⁻¹ : GL (Fin 3) K):M3 K)∈R2) →
      (∃ N1 N2:M3 K,N1∈R1∧N2∈R1∧N1 ^ 2=0∧N2 ^ 2=0 ∧
        ∃ v:Fin 3 → K,N1 *ᵥ v≠0∧∀ c:K,N2 *ᵥ v≠c•(N1 *ᵥ v)) →
      (∃ N1 N2:M3 K,N1∈R2∧N2∈R2∧N1 ^ 2=0∧N2 ^ 2=0 ∧
        ∃ v:Fin 3 → K,N1 *ᵥ v≠0∧∀ c:K,N2 *ᵥ v≠c•(N1 *ᵥ v)):=by
    rintro R1 R2 h0 τ0 hmap ⟨N1,N2,hN1,hN2,h1sq,h2sq,v,h1ne,h2ind⟩;let M1:=(h0:M3 K)*N1.map τ0*((h0⁻¹ : GL (Fin 3) K):M3 K);let M2:=(h0:M3 K)*N2.map τ0*((h0⁻¹ : GL (Fin 3) K):M3 K)
    have hh0:((h0⁻¹ : GL (Fin 3) K):M3 K)*(h0:M3 K)=1 :=
      congrArg Units.val (inv_mul_cancel h0)
    have hsq:∀ N:M3 K,N ^ 2=0 →
        ((h0:M3 K)*N.map τ0*((h0⁻¹ : GL (Fin 3) K):M3 K)) ^ 2=0:=fun N hN => by
      rw [sq];simp only [ma]
      rw [← ma ((h0⁻¹ : GL (Fin 3) K):M3 K),hh0,one_mul,
        ← ma (N.map τ0),← L112,← sq,hN,show (0:M3 K).map τ0=0 by ext i j;simp,
        zero_mul,mul_zero]
    let w:Fin 3 → K:=(h0:M3 K) *ᵥ (fun i => τ0 (v i))
    have hact:∀ N:M3 K,
        ((h0:M3 K)*N.map τ0*((h0⁻¹ : GL (Fin 3) K):M3 K)) *ᵥ w =
          (h0:M3 K) *ᵥ (fun i => τ0 ((N *ᵥ v) i)):=fun N => by
      dsimp [w];rw [mulVec_mulVec,ma,hh0,mul_one,← mulVec_mulVec];congr 1;ext i
      simp [mulVec,dotProduct,fs3,map_add,map_mul]
    refine ⟨M1,M2,hmap N1 hN1,hmap N2 hN2,hsq N1 h1sq,hsq N2 h2sq,w,?_,?_⟩
    · intro h0';apply h1ne;rw [hact] at h0'
      have h2:=congrArg (((h0⁻¹ : GL (Fin 3) K):M3 K) *ᵥ ·) h0';rw [mulVec_mulVec,hh0,one_mulVec,mulVec_zero] at h2
      ext i;exact τ0.injective (by simpa using congrFun h2 i)
    · intro c hc;apply h2ind (τ0⁻¹ c);rw [hact,hact,← mulVec_smul] at hc
      have h2:=congrArg (((h0⁻¹ : GL (Fin 3) K):M3 K) *ᵥ ·) hc;rw [mulVec_mulVec,mulVec_mulVec,hh0,one_mulVec,one_mulVec] at h2
      ext i;apply τ0.injective;simpa [map_mul] using congrFun h2 i
  have hcol_iff:T = .col↔T' = .col:=by
    rw [hPcol_iff T hV.2.1,hPcol_iff T' hV'.2.1]
    refine ⟨hPcol_transport (T.ring F) (T'.ring F) h τ (fun X hX => hθ_ring hX),?_⟩
    apply hPcol_transport (T'.ring F) (T.ring F) (galGL τ⁻¹ h⁻¹) τ⁻¹;intro Y hY;obtain ⟨X,hXY⟩:=hθ_bij.2 ⟨Y,hY⟩
    have hXeq:((galGL τ⁻¹ h⁻¹ : GL (Fin 3) K):M3 K)*Y.map ⇑(τ⁻¹) *
        (((galGL τ⁻¹ h⁻¹)⁻¹ : GL (Fin 3) K):M3 K)=X.1:=by
      have h1 : θ_inv_mat Y=X.1:=by
        have hYeq : θ_mat X.1=Y:=congrArg Subtype.val hXY;rw [← hYeq,hθ_left_inv]
      rw [← h1];dsimp [θ_inv_mat];rw [L112,L112,← L123,inv_inv,L126,L126]
    rw [hXeq];exact X.2
  have hnorm_rel : θ_mat (norm σ g)=(L121 F (μ : K))•((b':M3 K) ^ orderOf σ * norm σ g') :=
    L24 hσ_eq hV'.2.1 hV'.2.2 hb'_ring hg_rel
  have hnorm_in:norm σ g∈T.ring F:=by rw [hσ_eq];exact L72 F hV.2.1 g hV.2.2
  let b'u:(T'.ring F)ˣ :=
    { val:=⟨(b':M3 K),hb'_ring⟩
      inv:=⟨((b'⁻¹ : GL (Fin 3) K):M3 K),L87 F hV'.2.1 b' hb'_ring⟩
      val_inv:=Subtype.ext (congrArg Units.val (mul_inv_cancel b'))
      inv_val:=Subtype.ext (congrArg Units.val (inv_mul_cancel b')) }
  refine ⟨rfl,hcol_iff,θ,fun X ⟨a,ha⟩ => ⟨τ a,?_⟩,
    ⟨norm σ g,hnorm_in⟩,b'u,L121 F (μ : K),L93 F (μ : K),?_,rfl,?_⟩
  · change (h:M3 K)*X.1.map τ * ((h⁻¹ : GL (Fin 3) K):M3 K)=scalar (Fin 3) (τ a)
    rw [ha,L81,L45,smul_mul_assoc,← uvm,mul_inv_cancel,uvo]
    ext i j;simp [scalar_apply,Matrix.one_apply,diagonal_apply]
  · unfold L121;exact Finset.prod_ne_zero_iff.mpr fun i _ => (_root_.map_ne_zero _).mpr μ.ne_zero
  · change θ_mat (norm σ g)=L121 F (μ : K)•(((b':M3 K) ^ orderOf σ)*norm σ g')
    exact hnorm_rel
set_option maxHeartbeats 800000 in
lemma L22 [Finite K] {F:Subfield K} {σ : RingAut K} {T T':Shape K}
    (hσ_eq : σ = L103 F) (hTOver:T.Over F) (hT'Over:T'.Over F)
    (hcol_iff:T = .col↔T' = .col) (θ : T.ring F ≃+* T'.ring F)
    (hθ_sc:∀ x:T.ring F,(∃ a:K,(x:M3 K)=scalar (Fin 3) a) →
      ∃ a:K,(θ x:M3 K)=scalar (Fin 3) a) :
    ∃ (τ : RingAut K) (h0:GL (Fin 3) K),
      (h0:M3 K).map σ = (h0:M3 K) ∧
      ∀ X:T.ring F,(h0:M3 K)*(X:M3 K).map τ *
        ((h0⁻¹ : GL (Fin 3) K):M3 K)=(θ X:M3 K):=by
  classical
  let _:Fintype K:=Fintype.ofFinite K
  have hex_τ : ∃ τ : RingAut K,∀ (a:K) (ha:a∈F),(θ ⟨scalar (Fin 3) a,srsc (Or.inl ⟨a,ha,rfl⟩)⟩:M3 K) =
      scalar (Fin 3) (τ a):=by
    let _:Fintype F:=Fintype.ofFinite F
    have hsc_in:∀ a:F,scalar (Fin 3) (a:K)∈T.ring F:=fun a =>
      srsc (Or.inl ⟨a.1,a.2,rfl⟩)
    let τF_fun:F → F:=fun a =>
      ⟨(θ ⟨scalar (Fin 3) (a:K),hsc_in a⟩:M3 K) 0 0,
        L41 F hT'Over (θ ⟨scalar (Fin 3) (a:K),hsc_in a⟩).2 0 0⟩
    have hτF_spec:∀ a:F,(θ ⟨scalar (Fin 3) (a:K),hsc_in a⟩:M3 K) =
        scalar (Fin 3) (τF_fun a:K):=fun a => by
      obtain ⟨u,hu⟩:=hθ_sc ⟨scalar (Fin 3) (a:K),hsc_in a⟩ ⟨a.1,rfl⟩
      have hu0:u=(τF_fun a:K):=by
        have:=congrFun (congrFun hu 0) 0;simpa [τF_fun,scalar_apply] using this.symm
      rwa [hu0] at hu
    let τF_hom:F →+* F :=
      { toFun := τF_fun
        map_one':=Subtype.ext (by
          have h:=hτF_spec 1
          have h1:(⟨scalar (Fin 3) ((1:F):K),hsc_in 1⟩:T.ring F)=1 :=
            Subtype.ext (by simp [scalar_apply,Matrix.one_apply,diagonal_apply])
          rw [h1,map_one] at h;simpa [scalar_apply] using (congrFun (congrFun h 0) 0).symm)
        map_mul':=fun a b => Subtype.ext (by
          have h:=hτF_spec (a*b)
          have hm:(⟨scalar (Fin 3) ((a*b:F):K),hsc_in (a*b)⟩:T.ring F) =
              ⟨scalar (Fin 3) a.1,hsc_in a⟩*⟨scalar (Fin 3) b.1,hsc_in b⟩:=Subtype.ext (map_mul _ _ _)
          rw [hm,map_mul] at h;change (θ _:M3 K)*(θ _:M3 K)=_ at h;rw [hτF_spec a,hτF_spec b,← map_mul] at h
          simpa [scalar_apply] using (congrFun (congrFun h 0) 0).symm)
        map_zero':=Subtype.ext (by
          have h:=hτF_spec 0
          have h0:(⟨scalar (Fin 3) ((0:F):K),hsc_in 0⟩:T.ring F)=0 :=
            Subtype.ext (by simp [scalar_apply])
          rw [h0,map_zero] at h;simpa [scalar_apply] using (congrFun (congrFun h 0) 0).symm)
        map_add':=fun a b => Subtype.ext (by
          have h:=hτF_spec (a+b)
          have ha:(⟨scalar (Fin 3) ((a+b:F):K),hsc_in (a+b)⟩:T.ring F) =
              ⟨scalar (Fin 3) a.1,hsc_in a⟩+⟨scalar (Fin 3) b.1,hsc_in b⟩:=Subtype.ext (map_add _ _ _)
          rw [ha,map_add] at h;change (θ _:M3 K)+(θ _:M3 K)=_ at h;rw [hτF_spec a,hτF_spec b,← map_add] at h
          simpa [scalar_apply] using (congrFun (congrFun h 0) 0).symm) }
    let τF:RingAut F:=RingEquiv.ofBijective τF_hom
      ((Fintype.bijective_iff_injective_and_card τF_hom).mpr ⟨τF_hom.injective,rfl⟩)
    obtain ⟨k,hk⟩:=L18 (K:=F) τF
    let τ : RingAut K:=(L103 (⊥ : Subfield K)) ^ k
    have hcard_bot:Nat.card (⊥ : Subfield F)=Nat.card (⊥ : Subfield K):=by
      let p:=ringChar K
      haveI:CharP K p:=ringChar.charP K
      haveI:CharP F p:=L85 F p
      haveI:Fact p.Prime:=⟨CharP.char_is_prime K p⟩
      haveI:NeZero p:=⟨(Fact.out:p.Prime).ne_zero⟩
      have hbot_card:∀ (L:Type) [Field L] [Finite L] [CharP L p],Nat.card (⊥ : Subfield L)=p:=fun L _ _ _ => by
        let _:Fintype (⊥ : Subfield L):=Fintype.ofFinite _;rw [Nat.card_eq_fintype_card]
        let e:ZMod p ≃ (⊥ : Subfield L) :=
          Equiv.ofBijective (fun x => ⟨(ZMod.castHom (dvd_refl p) L) x,by
            have h1:∀ n:ℕ,(n:L)∈(⊥ : Subfield L):=fun n => by
              induction n with
              | zero => simp
              | succ n ih => rw [Nat.cast_succ];exact (⊥ : Subfield L).add_mem ih (⊥ : Subfield L).one_mem
            simpa [ZMod.castHom_apply] using h1 x.val⟩) (by
            constructor
            · intro x y hxy;exact (ZMod.castHom (dvd_refl p) L).injective (congrArg Subtype.val hxy)
            · rintro ⟨a,ha⟩
              let S0:Subfield L :=
                { carrier:=Set.range (ZMod.castHom (dvd_refl p) L)
                  mul_mem':=by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩;exact ⟨x*y,map_mul _ _ _⟩
                  one_mem':=⟨1,map_one _⟩
                  add_mem':=by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩;exact ⟨x+y,map_add _ _ _⟩
                  zero_mem':=⟨0,map_zero _⟩
                  neg_mem':=by rintro _ ⟨x,rfl⟩;exact ⟨-x,map_neg _ _⟩
                  inv_mem':=by rintro _ ⟨x,rfl⟩;exact ⟨x⁻¹,map_inv₀ _ _⟩ }
              obtain ⟨x,hx⟩:=(bot_le:(⊥ : Subfield L) ≤ S0) ha
              exact ⟨x,Subtype.ext hx⟩)
        rw [← Fintype.card_congr e,ZMod.card]
      rw [hbot_card F,hbot_card K]
    refine ⟨τ,fun a ha => ?_⟩
    have h1:=hτF_spec ⟨a,ha⟩
    have hτa:(τF_fun ⟨a,ha⟩:K) = τ a:=by
      have h2 : τF ⟨a,ha⟩=((L103 (⊥ : Subfield F)) ^ k) ⟨a,ha⟩:=by rw [hk.2]
      have h3:=congrArg Subtype.val h2;rw [L23] at h3;change (τF_fun ⟨a,ha⟩:K)=a ^ ((Nat.card (⊥ : Subfield F)) ^ k) at h3
      rw [h3,hcard_bot];exact (L23 (⊥ : Subfield K) k a).symm
    rwa [hτa] at h1
  obtain ⟨τ,hτ_sc⟩:=hex_τ
  refine ⟨τ,?_⟩
  have hτ_inv:∀ z:K,τ (τ⁻¹ z)=z:=fun z => RingEquiv.apply_symm_apply τ z
  have hτF_surj:∀ u∈F,τ⁻¹ u∈F:=by
    intro u hu
    have hτF_mem:∀ v∈F,τ v∈F:=fun v hv => by
      have h00:=L41 F hT'Over (θ ⟨scalar (Fin 3) v,srsc (Or.inl ⟨v,hv,rfl⟩)⟩).2 0 0;rw [hτ_sc v hv] at h00;simpa [scalar_apply] using h00
    let _:Fintype F:=Fintype.ofFinite F
    let f:F → F:=fun x => ⟨τ x.1,hτF_mem x.1 x.2⟩
    have hf_bij:Function.Bijective f:=(Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun a b h => Subtype.ext (τ.injective (congrArg Subtype.val h)),rfl⟩
    obtain ⟨v,hv⟩:=hf_bij.2 ⟨u,hu⟩;have hvu : τ v.1=u:=congrArg Subtype.val hv
    rw [← hvu,show τ⁻¹ (τ v.1)=v.1 from RingEquiv.symm_apply_apply τ v.1];exact v.2
  have hfix_of_F:∀ M:M3 K,(∀ i j,M i j∈F) → M.map σ = M:=fun M hMF => by
    ext i j;simp only [Matrix.map_apply,hσ_eq];exact (L9 F _).mpr (hMF i j)
  have hθ_lin:∀ (h0:GL (Fin 3) K),
      (∀ (G:M3 K) (hG:G∈T.gens),(h0:M3 K)*G.map τ =
        (θ ⟨G,srsc (Or.inr hG)⟩:M3 K)*(h0:M3 K)) →
      ∀ X:T.ring F,(h0:M3 K)*(X:M3 K).map τ *
        ((h0⁻¹ : GL (Fin 3) K):M3 K)=(θ X:M3 K):=by
    intro h0 hgens X
    have hhh:(h0:M3 K)*((h0⁻¹ : GL (Fin 3) K):M3 K)=1 :=
      congrArg Units.val (mul_inv_cancel h0)
    have hhi:((h0⁻¹ : GL (Fin 3) K):M3 K)*(h0:M3 K)=1 :=
      congrArg Units.val (inv_mul_cancel h0)
    have hcancel:∀ M:M3 K,
        ((h0⁻¹ : GL (Fin 3) K):M3 K)*((h0:M3 K)*M)=M:=fun M => by
      rw [← ma,hhi,one_mul]
    let Sub:Subring (T.ring F) :=
      { carrier := {Y | (h0:M3 K)*(Y:M3 K).map τ *
          ((h0⁻¹ : GL (Fin 3) K):M3 K)=(θ Y:M3 K)}
        one_mem':=by change (h0:Matrix _ _ K)*(1:Matrix _ _ K).map τ * _=(θ 1).1;rw [L114,mul_one,hhh,map_one];rfl
        zero_mem':=by change (h0:Matrix _ _ K)*(0:Matrix _ _ K).map τ * _=(θ 0).1;simp [map_zero]
        add_mem':=fun {Y1 Y2} h1 h2 => by
          change (h0:Matrix _ _ K)*(Y1.1+Y2.1).map τ * _=(θ (Y1+Y2)).1
          rw [L108,mul_add,add_mul,h1,h2,map_add];rfl
        neg_mem':=fun {Y1} h1 => by
          change (h0:Matrix _ _ K)*(-Y1.1).map τ * _=(θ (-Y1)).1
          rw [show (-Y1.1).map τ = -(Y1.1.map τ) by ext i j;simp,mul_neg,neg_mul,h1,map_neg];rfl
        mul_mem':=fun {Y1 Y2} h1 h2 => by
          change (h0:Matrix _ _ K)*(Y1.1*Y2.1).map τ * _=(θ (Y1*Y2)).1;rw [L112,map_mul];change _=(θ Y1).1*(θ Y2).1
          rw [← h1,← h2];simp only [ma,hcancel] }
    have hle:T.ring F ≤ Subring.map (T.ring F).subtype Sub:=by
      unfold Shape.ring;rw [Subring.closure_le]
      rintro M (⟨a,ha,rfl⟩ | hG)
      · refine ⟨⟨scalar (Fin 3) a,srsc (Or.inl ⟨a,ha,rfl⟩)⟩,?_,rfl⟩
        change (h0:Matrix _ _ K)*(scalar (Fin 3) a).map τ * ((h0⁻¹ : GL _ K):Matrix _ _ K) =
          (θ ⟨scalar (Fin 3) a,srsc (Or.inl ⟨a,ha,rfl⟩)⟩:Matrix _ _ K)
        rw [L81,L45,smul_mul_assoc,hhh,hτ_sc a ha]
        ext i j;simp [scalar_apply,Matrix.one_apply,diagonal_apply]
      · refine ⟨⟨M,srsc (Or.inr hG)⟩,?_,rfl⟩
        change (h0:Matrix _ _ K)*M.map τ * ((h0⁻¹ : GL (Fin 3) K):M3 K) =
          (θ ⟨M,srsc (Or.inr hG)⟩:M3 K)
        rw [hgens M hG,ma,hhh,mul_one]
    obtain ⟨Y,hYsub,hYX⟩:=hle X.2
    have:Y=X:=Subtype.ext hYX
    rwa [← this]
  cases T with
  | col =>
    have hT'col:T' = .col:=hcol_iff.mp rfl;subst hT'col;let E1:Shape.col.ring F:=⟨E13 K,srsc (Or.inr (Or.inl rfl))⟩;let E2:Shape.col.ring F:=⟨E23 K,srsc (Or.inr (Or.inr rfl))⟩
    have hE1_sq:(θ E1:M3 K) ^ 2=0:=by
      have:E1 ^ 2=0:=Subtype.ext (by ext i j;fin_cases i <;> fin_cases j <;> simp [E1,sq,E13,mul_apply,fs3])
      exact congrArg (fun Z:Shape.col.ring F => Z.1) (by rw [← map_pow,this,map_zero]:(θ E1) ^ 2=0)
    have hE2_sq:(θ E2:M3 K) ^ 2=0:=by
      have:E2 ^ 2=0:=Subtype.ext (by ext i j;fin_cases i <;> fin_cases j <;> simp [E2,sq,E23,mul_apply,fs3])
      exact congrArg (fun Z:Shape.col.ring F => Z.1) (by rw [← map_pow,this,map_zero]:(θ E2) ^ 2=0)
    obtain ⟨x1,y1,z1,hx1F,hy1F,hz1F,h1eq⟩:=(L62 F _).mp (θ E1).2;obtain ⟨x2,y2,z2,hx2F,hy2F,hz2F,h2eq⟩:=(L62 F _).mp (θ E2).2
    have hx1:x1=0:=mul_self_eq_zero.mp (by rw [h1eq] at hE1_sq;simpa [sq,mul_apply,fs3] using congrFun (congrFun hE1_sq 0) 0)
    have hx2:x2=0:=mul_self_eq_zero.mp (by rw [h2eq] at hE2_sq;simpa [sq,mul_apply,fs3] using congrFun (congrFun hE2_sq 0) 0)
    have hdet:y1*z2 - y2*z1≠0:=by
      intro hd0
      have hdep:∃ α β : K,α∈F∧β∈F∧(α≠0∨β≠0)∧α•(θ E1:M3 K) + β•(θ E2:M3 K)=0:=by
        by_cases hy1:y1=0
        · by_cases hz1:z1=0
          · exact ⟨1,0,F.one_mem,F.zero_mem,Or.inl one_ne_zero,by rw [h1eq,hx1,hy1,hz1];ext i j;fin_cases i <;> fin_cases j <;> simp⟩
          · exact ⟨z2,-z1,hz2F,F.neg_mem hz1F,Or.inr (neg_ne_zero.mpr hz1),by
              have hy2:y2=0:=(mul_eq_zero.mp (by rw [hy1] at hd0;linear_combination -hd0)).resolve_right hz1
              rw [h1eq,h2eq,hx1,hx2,hy1,hy2];ext i j;fin_cases i <;> fin_cases j <;> simp <;> ring⟩
        · exact ⟨y2,-y1,hy2F,F.neg_mem hy1F,Or.inr (neg_ne_zero.mpr hy1),by
            rw [h1eq,h2eq,hx1,hx2];ext i j;fin_cases i <;> fin_cases j <;> simp
            · ring
            · linear_combination -hd0⟩
      obtain ⟨α,β,hαF,hβF,hne,hsum⟩:=hdep
      let Aα : Shape.col.ring F:=⟨scalar (Fin 3) (τ⁻¹ α),srsc (Or.inl ⟨_,hτF_surj α hαF,rfl⟩)⟩
      let Aβ : Shape.col.ring F:=⟨scalar (Fin 3) (τ⁻¹ β),srsc (Or.inl ⟨_,hτF_surj β hβF,rfl⟩)⟩
      have h0 : θ (Aα * E1+Aβ * E2)=0:=by
        apply Subtype.ext;rw [map_add,map_mul,map_mul];change (θ Aα).1*(θ E1).1+(θ Aβ).1*(θ E2).1=0
        rw [hτ_sc _ (hτF_surj α hαF),hτ_sc _ (hτF_surj β hβF),hτ_inv,hτ_inv,
          L40,L40];exact hsum
      have h0':(Aα * E1+Aβ * E2:Shape.col.ring F).1=0:=congrArg Subtype.val (θ.injective (h0.trans (map_zero θ).symm));have e02:=congrFun (congrFun h0' 0) 2;have e12:=congrFun (congrFun h0' 1) 2;simp [Aα,Aβ,E1,E2,E13,E23,L40] at e02 e12
      rcases hne with hα | hβ
      · exact hα e02
      · exact hβ e12
    let h0mat:M3 K := !![y1,y2,0;z1,z2,0;0,0,1]
    let h0:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero h0mat (by simpa [h0mat,det_fin_three] using hdet)
    refine ⟨h0,hfix_of_F h0mat (fun i j => by fin_cases i <;> fin_cases j <;> simp [h0mat,hy1F,hy2F,hz1F,hz2F,F.zero_mem,F.one_mem]),hθ_lin h0 ?_⟩
    rintro G (rfl | rfl)
    · change h0mat*(E13 K).map τ = (θ E1:M3 K)*h0mat
      rw [h1eq,hx1];ext i j;fin_cases i <;> fin_cases j <;> simp [h0mat,E13,mul_apply,fs3]
    · change h0mat*(E23 K).map τ = (θ E2:M3 K)*h0mat
      rw [h2eq,hx2];ext i j;fin_cases i <;> fin_cases j <;> simp [h0mat,E23,mul_apply,fs3]
  | row =>
    have hT'row:T' = .row:=by
      cases T' with
      | col => exact absurd (hcol_iff.mpr rfl) (fun h => nomatch h)
      | row => rfl
      | cyclic a' b' c' =>
        exfalso;let E1:Shape.row.ring F:=⟨E12 K,srsc (Or.inr (Or.inl rfl))⟩;let E2:Shape.row.ring F:=⟨E13 K,srsc (Or.inr (Or.inr rfl))⟩
        have hE1_sq:(θ E1:M3 K) ^ 2=0:=by
          have:E1 ^ 2=0:=Subtype.ext (by ext i j;fin_cases i <;> fin_cases j <;> simp [E1,sq,E12,mul_apply,fs3])
          exact congrArg Subtype.val (by rw [← map_pow,this,map_zero]:(θ E1) ^ 2=0)
        have hE2_sq:(θ E2:M3 K) ^ 2=0:=by
          have:E2 ^ 2=0:=Subtype.ext (by ext i j;fin_cases i <;> fin_cases j <;> simp [E2,sq,E13,mul_apply,fs3])
          exact congrArg Subtype.val (by rw [← map_pow,this,map_zero]:(θ E2) ^ 2=0)
        have hE1_ne:(θ E1:M3 K)≠0:=fun h0 => by
          have:=congrArg (fun M:M3 K => M 0 1) (congrArg Subtype.val (θ.injective (Subtype.ext h0 |>.trans (map_zero θ).symm)))
          simp [E1,E12] at this
        obtain ⟨r,hr⟩:=L8 a' b' c' (L122 _ le_top (θ E1).2) (L122 _ le_top (θ E2).2) hE1_sq hE2_sq hE1_ne
        have hrF:r∈F:=by
          obtain ⟨i0,j0,hij0⟩:∃ i j,(θ E1:M3 K) i j≠0:=by
            by_contra h;push Not at h;exact hE1_ne (Matrix.ext h)
          have h1:=L41 F hT'Over (θ E1).2 i0 j0;have h2:=L41 F hT'Over (θ E2).2 i0 j0
          have heq:r=(θ E2:M3 K) i0 j0 / (θ E1:M3 K) i0 j0:=by
            have:=congrFun (congrFun hr i0) j0;simp at this;field_simp [hij0];linear_combination -this
          rw [heq];exact F.div_mem h2 h1
        let Ar:Shape.row.ring F:=⟨scalar (Fin 3) (τ⁻¹ r),srsc (Or.inl ⟨_,hτF_surj r hrF,rfl⟩)⟩
        have h0 : θ E2 = θ (Ar*E1):=by
          apply Subtype.ext;rw [map_mul];change (θ E2).1=(θ Ar).1*(θ E1).1
          rw [hτ_sc _ (hτF_surj r hrF),hτ_inv,L40];exact hr
        have h0':=congrFun (congrFun (congrArg Subtype.val (θ.injective h0)) 0) 2;simp [Ar,E1,E2,E12,E13,L40] at h0'
    subst hT'row;let E1:Shape.row.ring F:=⟨E12 K,srsc (Or.inr (Or.inl rfl))⟩;let E2:Shape.row.ring F:=⟨E13 K,srsc (Or.inr (Or.inr rfl))⟩
    have hE1_sq:(θ E1:M3 K) ^ 2=0:=by
      have:E1 ^ 2=0:=Subtype.ext (by ext i j;fin_cases i <;> fin_cases j <;> simp [E1,sq,E12,mul_apply,fs3])
      exact congrArg Subtype.val (by rw [← map_pow,this,map_zero]:(θ E1) ^ 2=0)
    have hE2_sq:(θ E2:M3 K) ^ 2=0:=by
      have:E2 ^ 2=0:=Subtype.ext (by ext i j;fin_cases i <;> fin_cases j <;> simp [E2,sq,E13,mul_apply,fs3])
      exact congrArg Subtype.val (by rw [← map_pow,this,map_zero]:(θ E2) ^ 2=0)
    obtain ⟨x1,y1,z1,hx1F,hy1F,hz1F,h1eq⟩:=(L63 F _).mp (θ E1).2;obtain ⟨x2,y2,z2,hx2F,hy2F,hz2F,h2eq⟩:=(L63 F _).mp (θ E2).2
    have hx1:x1=0:=mul_self_eq_zero.mp (by rw [h1eq] at hE1_sq;simpa [sq,mul_apply,fs3] using congrFun (congrFun hE1_sq 0) 0)
    have hx2:x2=0:=mul_self_eq_zero.mp (by rw [h2eq] at hE2_sq;simpa [sq,mul_apply,fs3] using congrFun (congrFun hE2_sq 0) 0)
    have hdet:y1*z2 - y2*z1≠0:=by
      intro hd0
      have hdep:∃ α β : K,α∈F∧β∈F∧(α≠0∨β≠0)∧α•(θ E1:M3 K) + β•(θ E2:M3 K)=0:=by
        by_cases hy1:y1=0
        · by_cases hz1:z1=0
          · exact ⟨1,0,F.one_mem,F.zero_mem,Or.inl one_ne_zero,by rw [h1eq,hx1,hy1,hz1];ext i j;fin_cases i <;> fin_cases j <;> simp⟩
          · exact ⟨z2,-z1,hz2F,F.neg_mem hz1F,Or.inr (neg_ne_zero.mpr hz1),by
              have hy2:y2=0:=(mul_eq_zero.mp (by rw [hy1] at hd0;linear_combination -hd0)).resolve_right hz1
              rw [h1eq,h2eq,hx1,hx2,hy1,hy2];ext i j;fin_cases i <;> fin_cases j <;> simp <;> ring⟩
        · exact ⟨y2,-y1,hy2F,F.neg_mem hy1F,Or.inr (neg_ne_zero.mpr hy1),by
            rw [h1eq,h2eq,hx1,hx2];ext i j;fin_cases i <;> fin_cases j <;> simp
            · ring
            · linear_combination -hd0⟩
      obtain ⟨α,β,hαF,hβF,hne,hsum⟩:=hdep
      let Aα : Shape.row.ring F:=⟨scalar (Fin 3) (τ⁻¹ α),srsc (Or.inl ⟨_,hτF_surj α hαF,rfl⟩)⟩
      let Aβ : Shape.row.ring F:=⟨scalar (Fin 3) (τ⁻¹ β),srsc (Or.inl ⟨_,hτF_surj β hβF,rfl⟩)⟩
      have h0 : θ (Aα * E1+Aβ * E2)=0:=by
        apply Subtype.ext;rw [map_add,map_mul,map_mul];change (θ Aα).1*(θ E1).1+(θ Aβ).1*(θ E2).1=0
        rw [hτ_sc _ (hτF_surj α hαF),hτ_sc _ (hτF_surj β hβF),hτ_inv,hτ_inv,
          L40,L40];exact hsum
      have h0':(Aα * E1+Aβ * E2:Shape.row.ring F).1=0:=congrArg Subtype.val (θ.injective (h0.trans (map_zero θ).symm));have e01:=congrFun (congrFun h0' 0) 1;have e02:=congrFun (congrFun h0' 0) 2;simp [Aα,Aβ,E1,E2,E12,E13,L40] at e01 e02
      rcases hne with hα | hβ
      · exact hα e01
      · exact hβ e02
    let h0inv_mat:M3 K := !![1,0,0;0,y1,z1;0,y2,z2]
    let h0inv:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero h0inv_mat (by simpa [h0inv_mat,det_fin_three,mul_comm z1 y2] using hdet)
    let h0:GL (Fin 3) K:=h0inv⁻¹
    have hh0_fix:(h0:M3 K).map σ = (h0:M3 K):=by
      have hinv_fix:h0inv_mat.map σ = h0inv_mat:=hfix_of_F h0inv_mat (fun i j => by
        fin_cases i <;> fin_cases j <;> simp [h0inv_mat,hy1F,hy2F,hz1F,hz2F,F.zero_mem,F.one_mem])
      have hm:(h0:M3 K).map σ * h0inv_mat=1:=by
        rw [← hinv_fix,← L112,show (h0:M3 K)*h0inv_mat=1 from congrArg Units.val (inv_mul_cancel h0inv),L114]
      have h2:=congrArg (· * (h0:M3 K)) hm
      rwa [ma,show h0inv_mat*(h0:M3 K)=1 from congrArg Units.val (mul_inv_cancel h0inv),
        mul_one,one_mul] at h2
    refine ⟨h0,hh0_fix,hθ_lin h0 ?_⟩
    have hhh:(h0:M3 K)*h0inv_mat=1:=congrArg Units.val (inv_mul_cancel h0inv);rintro G (rfl | rfl)
    · have h1:(E12 K).map τ * h0inv_mat=h0inv_mat*(θ E1:M3 K):=by
        rw [h1eq,hx1];ext i j;fin_cases i <;> fin_cases j <;> simp [h0inv_mat,E12,mul_apply,fs3]
      calc (h0:M3 K)*(E12 K).map τ
          = (h0:M3 K)*((E12 K).map τ * h0inv_mat)*(h0:M3 K):=by
            simp only [ma];rw [show h0inv_mat*(h0:M3 K)=1 from congrArg Units.val (mul_inv_cancel h0inv),mul_one]
        _=(h0:M3 K)*(h0inv_mat*(θ E1:M3 K))*(h0:M3 K):=by rw [h1]
        _=(θ E1:M3 K)*(h0:M3 K):=by rw [← ma,hhh,one_mul]
    · have h1:(E13 K).map τ * h0inv_mat=h0inv_mat*(θ E2:M3 K):=by
        rw [h2eq,hx2];ext i j;fin_cases i <;> fin_cases j <;> simp [h0inv_mat,E13,mul_apply,fs3]
      calc (h0:M3 K)*(E13 K).map τ
          = (h0:M3 K)*((E13 K).map τ * h0inv_mat)*(h0:M3 K):=by
            simp only [ma];rw [show h0inv_mat*(h0:M3 K)=1 from congrArg Units.val (mul_inv_cancel h0inv),mul_one]
        _=(h0:M3 K)*(h0inv_mat*(θ E2:M3 K))*(h0:M3 K):=by rw [h1]
        _=(θ E2:M3 K)*(h0:M3 K):=by rw [← ma,hhh,one_mul]
  | cyclic a b c =>
    rcases hTOver with ⟨haF,hbF,hcF,_⟩
    let C_el:(Shape.cyclic a b c).ring F:=⟨comp a b c,srsc (Or.inr rfl)⟩;let A':M3 K:=(θ C_el).1
    let A_F:M3 F:=Matrix.of fun i j => ⟨A' i j,L41 F hT'Over (θ C_el).2 i j⟩
    have hAF_ind:∀ x y z:F,x•(1:M3 F)+y•A_F+z•A_F ^ 2=0 → x=0∧y=0∧z=0:=by
      intro x y z hrel
      have hrelK:(x:K)•(1:M3 K)+(y:K)•A'+(z:K)•A' ^ 2=0:=by
        ext i j
        have h0:=congrArg Subtype.val (congrFun (congrFun hrel i) j)
        by_cases hij:i=j <;> simp [hij,A_F,sq,mul_apply,Matrix.one_apply,fs3] at h0 ⊢ <;> exact h0
      let Ax:(Shape.cyclic a b c).ring F:=⟨scalar (Fin 3) (τ⁻¹ x.1),srsc (Or.inl ⟨_,hτF_surj x.1 x.2,rfl⟩)⟩;let Ay:(Shape.cyclic a b c).ring F:=⟨scalar (Fin 3) (τ⁻¹ y.1),srsc (Or.inl ⟨_,hτF_surj y.1 y.2,rfl⟩)⟩
      let Az:(Shape.cyclic a b c).ring F:=⟨scalar (Fin 3) (τ⁻¹ z.1),srsc (Or.inl ⟨_,hτF_surj z.1 z.2,rfl⟩)⟩
      have hθ0 : θ (Ax+Ay*C_el+Az*C_el ^ 2)=0:=by
        apply Subtype.ext;rw [map_add,map_add,map_mul,map_mul,map_pow];change (θ Ax).1+(θ Ay).1*A'+(θ Az).1*A' ^ 2=0
        rw [hτ_sc _ (hτF_surj x.1 x.2),hτ_sc _ (hτF_surj y.1 y.2),hτ_sc _ (hτF_surj z.1 z.2),
          hτ_inv,hτ_inv,hτ_inv,
          L40,L40,
          show scalar (Fin 3) (x:K)=(x:K)•(1:M3 K) by
            ext i j;simp [scalar_apply,Matrix.one_apply,diagonal_apply]]
        exact hrelK
      have h0':(Ax+Ay*C_el+Az*C_el ^ 2:(Shape.cyclic a b c).ring F).1=0 :=
        congrArg Subtype.val (θ.injective (hθ0.trans (map_zero θ).symm))
      have h0'':(τ⁻¹ x.1)•(1:M3 K)+(τ⁻¹ y.1)•comp a b c+(τ⁻¹ z.1)•(comp a b c) ^ 2=0:=by
        rw [← h0'];change _=scalar (Fin 3) (τ⁻¹ x.1)+scalar (Fin 3) (τ⁻¹ y.1)*comp a b c+scalar (Fin 3) (τ⁻¹ z.1)*(comp a b c) ^ 2
        rw [L40,L40,show scalar (Fin 3) (τ⁻¹ x.1)=(τ⁻¹ x.1)•(1:M3 K) by
          ext i j;simp [scalar_apply,Matrix.one_apply,diagonal_apply]]
      have hcol:=L57 a b c (τ⁻¹ x.1) (τ⁻¹ y.1) (τ⁻¹ z.1);rw [h0''] at hcol;simp at hcol;have hx0 : τ⁻¹ x.1=0:=hcol.1.symm;have hy0 : τ⁻¹ y.1=0:=hcol.2.1.symm;have hz0 : τ⁻¹ z.1=0:=hcol.2.2.symm
      exact ⟨Subtype.ext (by rw [← hτ_inv x.1,hx0];exact map_zero τ),
        Subtype.ext (by rw [← hτ_inv y.1,hy0];exact map_zero τ),
        Subtype.ext (by rw [← hτ_inv z.1,hz0];exact map_zero τ)⟩
    obtain ⟨vF,hliF⟩:=L54 A_F hAF_ind
    let h0F:M3 F:=Matrix.of fun i j => (![vF,A_F *ᵥ vF,A_F ^ 2 *ᵥ vF] j) i
    have hh0F_det:h0F.det≠0:=L3 _ hliF;let h0mat:M3 K:=h0F.map F.subtype
    have hh0_det:h0mat.det≠0:=by
      rw [show h0mat.det=F.subtype h0F.det from (RingHom.map_det F.subtype h0F).symm]
      exact fun h => hh0F_det (Subtype.ext h)
    let h0:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero h0mat hh0_det
    refine ⟨h0,hfix_of_F h0mat (fun i j => (h0F i j).2),hθ_lin h0 ?_⟩
    rintro G rfl
    have hA'3:A' ^ 3 = τ a•(1:M3 K) + τ b•A' + τ c•A' ^ 2:=by
      let Aa:(Shape.cyclic a b c).ring F:=⟨scalar (Fin 3) a,srsc (Or.inl ⟨a,haF,rfl⟩)⟩;let Ab:(Shape.cyclic a b c).ring F:=⟨scalar (Fin 3) b,srsc (Or.inl ⟨b,hbF,rfl⟩)⟩
      let Ac:(Shape.cyclic a b c).ring F:=⟨scalar (Fin 3) c,srsc (Or.inl ⟨c,hcF,rfl⟩)⟩
      have hC3:C_el ^ 3=Aa+Ab*C_el+Ac*C_el ^ 2:=Subtype.ext (by
        change (comp a b c) ^ 3=scalar (Fin 3) a+scalar (Fin 3) b*comp a b c+scalar (Fin 3) c*(comp a b c) ^ 2
        rw [L128,L40,L40,show scalar (Fin 3) a=a•(1:M3 K) by
          ext i j;simp [scalar_apply,Matrix.one_apply,diagonal_apply]])
      have hθ3:=congrArg (fun Z:T'.ring F => Z.1) (congrArg θ hC3)
      rw [map_pow,map_add,map_add,map_mul,map_mul,map_pow] at hθ3;change A' ^ 3=(θ Aa).1+(θ Ab).1*A'+(θ Ac).1*A' ^ 2 at hθ3
      rw [hτ_sc a haF,hτ_sc b hbF,hτ_sc c hcF,L40,L40,
        show scalar (Fin 3) (τ a) = τ a•(1:M3 K) by
          ext i j;simp [scalar_apply,Matrix.one_apply,diagonal_apply]] at hθ3
      exact hθ3
    let vK:Fin 3 → K:=fun i => (vF i:K)
    have hAvK:A' *ᵥ vK=fun i => ((A_F *ᵥ vF) i:K):=by
      ext i;simp [vK,A_F,mulVec,dotProduct,fs3]
    have hA2vK:A' ^ 2 *ᵥ vK=fun i => ((A_F ^ 2 *ᵥ vF) i:K):=by
      ext i;rw [sq,← mulVec_mulVec,hAvK];simp [A_F,sq,mulVec,dotProduct,mul_apply,fs3];ring
    have hcomp_map:(comp a b c).map τ = comp (τ a) (τ b) (τ c):=by
      ext i j;fin_cases i <;> fin_cases j <;> simp [S_mo_378037.comp]
    change h0mat*(comp a b c).map τ = A'*h0mat;rw [hcomp_map]
    symm;ext i j;fin_cases j
    · have:(A' *ᵥ vK) i=((A_F *ᵥ vF) i:K):=congrFun hAvK i
      simpa [h0mat,h0F,vK,S_mo_378037.comp,mul_apply,mulVec,dotProduct,fs3] using this
    · have:(A' *ᵥ (A' *ᵥ vK)) i=((A_F ^ 2 *ᵥ vF) i:K):=by rw [mulVec_mulVec,← sq];exact congrFun hA2vK i
      rw [hAvK] at this
      simpa [h0mat,h0F,S_mo_378037.comp,mul_apply,mulVec,dotProduct,fs3] using this
    · have h3:(A' *ᵥ (A' ^ 2 *ᵥ vK)) i=((τ a•vK + τ b•(A' *ᵥ vK) + τ c•(A' ^ 2 *ᵥ vK)):Fin 3 → K) i:=by
        rw [mulVec_mulVec,← pow_succ',hA'3,Matrix.add_mulVec,Matrix.add_mulVec,
          smul_mulVec,smul_mulVec,smul_mulVec,one_mulVec]
      rw [hAvK,hA2vK] at h3
      simpa [h0mat,h0F,vK,S_mo_378037.comp,mul_apply,mulVec,dotProduct,fs3,mul_comm] using h3
set_option maxHeartbeats 800000 in
lemma L56 [Finite K] {F F':Subfield K} {σ σ':RingAut K} {T T':Shape K} {g g':GL (Fin 3) K}
    (hV:(Entry.comm F σ T g).Valid) (hV':(Entry.comm F' σ' T' g').Valid)
    (hrel:(Entry.comm F σ T g).Rel (Entry.comm F' σ' T' g')) :
    IsConjSubgroup (Entry.comm F σ T g).toSubgroup (Entry.comm F' σ' T' g').toSubgroup:=by
  classical
  let _:Fintype K:=Fintype.ofFinite K
  have hσ_eq : σ = L103 F:=L38 F σ hV.1
  have hσ'_eq : σ'=L103 F':=L38 F' σ' hV'.1
  rcases hrel with ⟨rfl,hcol_iff,θ,hθ_sc,n,b'u,c,hcF,hc0,hn_eq,hθn_eq⟩
  have hσσ' : σ = σ':=hσ_eq.trans hσ'_eq.symm
  subst hσσ'
  have hσ_pow_fix:∀ (k:ℕ) (a:K),a∈F → (σ ^ k) a=a:=fun k a ha => by
    induction k with | zero => rfl | succ j ih => rw [L20,ih,hσ_eq,(L9 F a).mpr ha]
  obtain ⟨τ,h0,hh0_fix,hh0_θ⟩:=L22 hσ_eq hV.2.1 hV'.2.1 hcol_iff θ hθ_sc
  have hh0_top:∀ X∈T.ring ⊤,(h0:M3 K)*X.map τ * ((h0⁻¹ : GL (Fin 3) K):M3 K)∈T'.ring ⊤ := by
    intro X hX;rw [← L29 F hV'.2.1];intro Y hY;obtain ⟨Z,hZY⟩ := θ.surjective ⟨Y,hY⟩
    have hYeq:Y=(h0:M3 K)*Z.1.map τ * ((h0⁻¹ : GL (Fin 3) K):M3 K):=by
      rw [hh0_θ Z,hZY]
    have hhi:((h0⁻¹ : GL (Fin 3) K):M3 K)*(h0:M3 K)=1 :=
      congrArg Units.val (inv_mul_cancel h0)
    have hcancel:∀ M:M3 K,
        ((h0⁻¹ : GL (Fin 3) K):M3 K)*((h0:M3 K)*M)=M:=fun M => by
      rw [← ma,hhi,one_mul]
    have hXZ:X.map τ * Z.1.map τ = Z.1.map τ * X.map τ := by
      rw [← L112,← L112,L125 T _ _ hX (L122 T le_top Z.2)]
    rw [hYeq]
    calc (h0:M3 K)*X.map τ * ((h0⁻¹ : GL (Fin 3) K):M3 K) *
          ((h0:M3 K)*Z.1.map τ * ((h0⁻¹ : GL (Fin 3) K):M3 K))
        = (h0:M3 K)*(X.map τ * Z.1.map τ)*((h0⁻¹ : GL (Fin 3) K):M3 K):=by
          simp only [ma,hcancel]
      _=(h0:M3 K)*(Z.1.map τ * X.map τ)*((h0⁻¹ : GL (Fin 3) K):M3 K):=by rw [hXZ]
      _=(h0:M3 K)*Z.1.map τ * ((h0⁻¹ : GL (Fin 3) K):M3 K) *
          ((h0:M3 K)*X.map τ * ((h0⁻¹ : GL (Fin 3) K):M3 K)):=by
          simp only [ma,hcancel]
  let g1:GL (Fin 3) K:=h0*galGL τ g*h0⁻¹
  have hg1_top:(g1:M3 K)∈T'.ring ⊤ := by
    have:=hh0_top (g:M3 K) hV.2.2
    simpa [g1,uvm,L126] using this
  have hnorm_g1:norm σ g1=(θ n:M3 K):=by
    have hh0_fix_pow:∀ i:ℕ,(h0:M3 K).map ⇑(σ ^ i)=(h0:M3 K):=fun i => by
      induction i with | zero => exact L75 _ | succ i ih => rw [pow_succ',← L105,ih,hh0_fix]
    have hh0inv_fix_pow:∀ i:ℕ,((h0⁻¹ : GL (Fin 3) K):M3 K).map ⇑(σ ^ i)=((h0⁻¹ : GL (Fin 3) K):M3 K):=fun i => by
      have hm:(h0:M3 K)*((h0⁻¹ : GL (Fin 3) K):M3 K).map ⇑(σ ^ i)=1:=by
        rw [← hh0_fix_pow i,← L112,← uvm,mul_inv_cancel,uvo,L114]
      have h2:=congrArg (((h0⁻¹ : GL (Fin 3) K):M3 K) * ·) hm;rwa [← ma,← uvm,inv_mul_cancel,uvo,one_mul,mul_one] at h2
    have hconj_list:∀ k:ℕ,
        ((List.range k).map fun i => (g1:M3 K).map ⇑(σ ^ i)).prod =
        (h0:M3 K)*(((List.range k).map fun i => (g:M3 K).map ⇑(σ ^ i)).prod).map τ *
          ((h0⁻¹ : GL (Fin 3) K):M3 K):=by
      intro k;induction k with
      | zero => simp [L114]
      | succ k ih =>
        rw [List.range_succ,List.map_append,List.prod_append,List.map_append,List.prod_append,ih];simp only [List.map_singleton,List.prod_singleton,L112]
        have hgk:(g1:M3 K).map ⇑(σ ^ k) =
            (h0:M3 K)*((g:M3 K).map ⇑(σ ^ k)).map τ *
              ((h0⁻¹ : GL (Fin 3) K):M3 K):=by
          dsimp [g1];simp only [uvm,L126,L112,hh0_fix_pow k,hh0inv_fix_pow k];rw [L105,L99 (σ ^ k) τ,← L105]
        rw [hgk]
        have hhi:((h0⁻¹ : GL (Fin 3) K):M3 K)*(h0:M3 K)=1 :=
          congrArg Units.val (inv_mul_cancel h0)
        have hcancel:∀ M:M3 K,
            ((h0⁻¹ : GL (Fin 3) K):M3 K)*((h0:M3 K)*M)=M:=fun M => by
          rw [← ma,hhi,one_mul]
        simp only [ma,hcancel]
    rw [← hh0_θ n,hn_eq];exact hconj_list (orderOf σ)
  obtain ⟨μ,hμ_norm⟩:=L82 F c hcF hc0
  have hb'u_det:(((b'u:T'.ring F):M3 K)).det≠0:=by
    intro h0
    have h1:(((b'u:T'.ring F):M3 K)*(((b'u⁻¹ : (T'.ring F)ˣ):T'.ring F):M3 K))=1 :=
      congrArg (fun Z:T'.ring F => Z.1) (Units.mul_inv b'u)
    have:=congrArg Matrix.det h1;rw [det_mul,h0,zero_mul,det_one] at this;exact zero_ne_one this
  let b'gl:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero ((b'u:T'.ring F):M3 K) hb'u_det;have hb'gl_ring:(b'gl:M3 K)∈T'.ring F:=(b'u:T'.ring F).2;let u:GL (Fin 3) K:=g1*(L129 μ * b'gl*g')⁻¹
  have htop_inv:∀ w:GL (Fin 3) K,(w:M3 K)∈T'.ring ⊤ →
      ((w⁻¹ : GL (Fin 3) K):M3 K)∈T'.ring ⊤ := fun w hw => by
    have hdet_ne:(w:M3 K).det≠0:=(isUnit_iff_isUnit_det _ |>.mp w.isUnit).ne_zero;have hch:=L32 (w:M3 K)
    have hinv_eq:((w⁻¹ : GL (Fin 3) K):M3 K) =
        ((w:M3 K).det)⁻¹ •
          ((w:M3 K) ^ 2 - (w:M3 K).trace•(w:M3 K) +
            L88 (w:M3 K)•1):=by
      have hmul:(w:M3 K) *
          ((w:M3 K) ^ 2 - (w:M3 K).trace•(w:M3 K) +
            L88 (w:M3 K)•1)=(w:M3 K).det•1:=by
        rw [mul_add,mul_sub,← pow_succ',Matrix.mul_smul,Matrix.mul_smul,← sq,mul_one];exact sub_eq_zero.mp hch
      have h1:=congrArg (fun M => ((w:M3 K).det)⁻¹•(((w⁻¹ : GL (Fin 3) K):M3 K)*M)) hmul
      rw [← ma,← uvm,inv_mul_cancel,uvo,one_mul,Matrix.mul_smul,mul_one,
        smul_smul,inv_mul_cancel₀ hdet_ne,one_smul] at h1
      exact h1.symm
    rw [hinv_eq]
    have hsm:∀ a:K,∀ X∈T'.ring ⊤,a•X∈T'.ring ⊤ := fun a X hX => by
      rw [← L40];exact mul_mem (srsc (Or.inl ⟨a,trivial,rfl⟩)) hX
    exact hsm _ _ (add_mem (sub_mem (pow_mem hw 2) (hsm _ _ hw)) (hsm _ _ (one_mem _)))
  have hdenom_top:((L129 μ * b'gl*g':GL (Fin 3) K):M3 K)∈T'.ring ⊤ :=
    mul_mem (mul_mem (srsc (Or.inl ⟨(μ : K),trivial,rfl⟩)) (L122 T' le_top hb'gl_ring)) hV'.2.2
  have hu_top:(u:M3 K)∈T'.ring ⊤ := mul_mem hg1_top (htop_inv _ hdenom_top)
  have hnorm_u:norm (L103 F) u=1:=by
    rw [← hσ_eq]
    have hcomm_top:∀ (w1 w2:GL (Fin 3) K),(w1:M3 K)∈T'.ring ⊤ →
        (w2:M3 K)∈T'.ring ⊤ →
        norm σ (w1*w2)=norm σ w1*norm σ w2:=fun w1 w2 hw1 hw2 =>
      L71 σ w1 w2 fun i j => L125 T' _ _
        (L65 F hV'.2.1 (σ ^ i) (hσ_pow_fix i) hw1) (L65 F hV'.2.1 (σ ^ j) (hσ_pow_fix j) hw2)
    have hnorm_sc:norm σ (L129 μ)=c•(1:M3 K):=by
      have hstep:∀ k:ℕ,((List.range k).map fun i => (L129 μ : M3 K).map ⇑(σ ^ i)).prod =
          (∏ i∈Finset.range k,(σ ^ i) (μ : K))•(1:M3 K):=fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ,List.map_append,List.prod_append,Finset.prod_range_succ,ih]
          simp only [List.map_singleton,List.prod_singleton,L102,L81,
            L45,smul_smul,mul_comm ((σ ^ k) (μ : K))]
      have:=hstep (orderOf σ)
      rw [← hμ_norm];simpa only [S_mo_378037.norm,L121,hσ_eq] using this
    have hnorm_b':norm σ b'gl=(b'gl:M3 K) ^ orderOf σ := by
      have hfix_pow:∀ i:ℕ,(b'gl:M3 K).map ⇑(σ ^ i)=(b'gl:M3 K):=fun i => by
        induction i with | zero => exact L75 _ | succ i ih => rw [pow_succ',← L105,ih,hσ_eq,L25 F hV'.2.1 hb'gl_ring]
      have hstep:∀ k:ℕ,((List.range k).map fun i => (b'gl:M3 K).map ⇑(σ ^ i)).prod =
          (b'gl:M3 K) ^ k:=fun k => by
        induction k with | zero => simp | succ k ih => rw [List.range_succ,List.map_append,List.prod_append,ih,List.map_singleton,List.prod_singleton,hfix_pow k,pow_succ]
      exact hstep (orderOf σ)
    have hnorm_denom:norm σ (L129 μ * b'gl*g')=norm σ g1:=by
      have hsc_μ : (L129 μ : M3 K)∈T'.ring ⊤ := srsc (Or.inl ⟨(μ : K),trivial,rfl⟩)
      have hb'_top:(b'gl:M3 K)∈T'.ring ⊤ := L122 T' le_top hb'gl_ring
      rw [hcomm_top _ _ (mul_mem hsc_μ hb'_top) hV'.2.2,hcomm_top _ _ hsc_μ hb'_top,
        hnorm_sc,hnorm_b',smul_mul_assoc,one_mul,smul_mul_assoc,hnorm_g1,hθn_eq]
      rfl
    have hprod:norm σ u*norm σ (L129 μ * b'gl*g')=norm σ (L129 μ * b'gl*g'):=by
      rw [← hcomm_top _ _ hu_top hdenom_top,show u*(L129 μ * b'gl*g')=g1 by dsimp [u];group,hnorm_denom]
    let nd:GL (Fin 3) K:=GeneralLinearGroup.mkOfDetNeZero (norm σ (L129 μ * b'gl*g')) (L66 σ _);have h2:=congrArg (· * ((nd⁻¹ : GL (Fin 3) K):M3 K)) hprod
    have hnd:(norm σ (L129 μ * b'gl*g'))*((nd⁻¹ : GL (Fin 3) K):M3 K)=1 :=
      congrArg Units.val (mul_inv_cancel nd)
    rwa [ma,hnd,mul_one] at h2
  obtain ⟨v,hv_top,hv_eq⟩:=L84 F hV'.2.1 u hu_top hnorm_u;let h:GL (Fin 3) K:=v⁻¹*h0
  refine ⟨elt h τ,?_⟩
  set A':=(Entry.comm F σ T g).toSubgroup.map (MulAut.conj (elt h τ)).toMonoidHom
  have hA'max:IsMaxAbelian A':=L53 (L15 hV) (elt h τ)
  have hle:A' ≤ (Entry.comm F σ T' g').toSubgroup:=by
    rw [Subgroup.map_le_iff_le_comap,Entry.toSubgroup,Subgroup.closure_le];rintro y (⟨b,hb,rfl⟩ | rfl)
    · change (MulAut.conj (elt h τ)) (elt b 1)∈(Entry.comm F σ T' g').toSubgroup
      rw [L69]
      have hval:((h*galGL τ b*h⁻¹ : GL (Fin 3) K):M3 K)=(θ ⟨(b:M3 K),hb⟩:M3 K):=by
        dsimp [h];rw [_root_.mul_inv_rev,inv_inv];simp only [uvm,L126]
        have hmid:(h0:M3 K)*(b:M3 K).map τ *
            ((h0⁻¹ : GL (Fin 3) K):M3 K)=(θ ⟨(b:M3 K),hb⟩:M3 K) :=
          hh0_θ ⟨(b:M3 K),hb⟩
        have hcomm_v:(θ ⟨(b:M3 K),hb⟩:M3 K)*(v:M3 K) =
            (v:M3 K)*(θ ⟨(b:M3 K),hb⟩:M3 K) :=
          L125 T' _ _ (L122 T' le_top (θ ⟨_,hb⟩).2) hv_top
        calc _=((v⁻¹ : GL (Fin 3) K):M3 K) *
              ((h0:M3 K)*(b:M3 K).map τ * ((h0⁻¹ : GL (Fin 3) K):M3 K)) *
              (v:M3 K):=by simp only [ma]
          _=((v⁻¹ : GL (Fin 3) K):M3 K)*((v:M3 K)*(θ ⟨_,hb⟩).1):=by rw [hmid,ma,hcomm_v]
          _=(θ ⟨_,hb⟩).1:=by rw [← ma,← uvm,inv_mul_cancel,uvo,one_mul]
      exact sgsc (Or.inl ⟨h*galGL τ b*h⁻¹,by rw [hval];exact (θ ⟨_,hb⟩).2,rfl⟩)
    · change (MulAut.conj (elt h τ)) (elt g σ)∈(Entry.comm F σ T' g').toSubgroup
      rw [L68]
      have hh0_gal:galGL σ h0=h0:=Units.ext (by rw [L126];exact hh0_fix)
      have hσv_top:(galGL σ v:M3 K)∈T'.ring ⊤ := by
        rw [L126];exact L65 F hV'.2.1 σ (fun a ha => by rw [hσ_eq];exact (L9 F a).mpr ha) hv_top
      have hrel_g:h*galGL τ g*(galGL σ h)⁻¹=L129 μ * (b'gl*g'):=by
        dsimp [h];rw [map_mul,L123,hh0_gal,_root_.mul_inv_rev,inv_inv]
        have h1:v⁻¹*h0*galGL τ g*(h0⁻¹*galGL σ v)=v⁻¹*g1*galGL σ v:=by dsimp [g1];group
        rw [h1,show g1=u*(L129 μ * b'gl*g') by dsimp [u];group,
          show u=v*(galGL σ v)⁻¹ by rw [hσ_eq];exact hv_eq]
        have hcomm_σv:(L129 μ * b'gl*g')*galGL σ v=galGL σ v*(L129 μ * b'gl*g') :=
          Units.ext (L125 T' _ _ hdenom_top hσv_top)
        calc v⁻¹*(v*(galGL σ v)⁻¹*(L129 μ * b'gl*g'))*galGL σ v
            = (v⁻¹*v)*(galGL σ v)⁻¹*((L129 μ * b'gl*g')*galGL σ v):=by group
          _=(galGL σ v)⁻¹*(galGL σ v*(L129 μ * b'gl*g')):=by rw [inv_mul_cancel,one_mul,hcomm_σv]
          _=L129 μ * (b'gl*g'):=by group
      have helt_eq:elt (h*galGL τ g*(galGL σ h)⁻¹) σ = elt b'gl 1*elt g' σ := by
        rw [hrel_g,L131,L90,one_mul,L118]
        exact ⟨rfl,μ,by rw [uvm,L102,L40]⟩
      rw [helt_eq];exact mul_mem (sgsc (Or.inl ⟨b'gl,hb'gl_ring,rfl⟩)) (sgsc (Or.inr rfl))
  exact le_antisymm (hA'max.2 (L15 hV').1 hle) hle
lemma L50 [Finite K] {F F':Subfield K} {σ σ':RingAut K} {T T':Shape K} {g g':GL (Fin 3) K}
    (hV:(Entry.comm F σ T g).Valid) (hV':(Entry.comm F' σ' T' g').Valid) :
    IsConjSubgroup (Entry.comm F σ T g).toSubgroup (Entry.comm F' σ' T' g').toSubgroup ↔
      (Entry.comm F σ T g).Rel (Entry.comm F' σ' T' g') :=
  ⟨L61 hV hV',L56 hV hV'⟩
lemma isConjSubgroup_iff_rel [Finite K] (e e':Entry K) (hV:e.Valid) (hV':e'.Valid) :
    IsConjSubgroup e.toSubgroup e'.toSubgroup↔e.Rel e':=by
  cases e with
  | comm F σ T g =>
    cases e' with
    | comm F' σ' T' g' => exact L50 hV hV'
    | heis σ' w' s' d' => exact ⟨fun h => L43 hV hV' h,False.elim⟩
  | heis σ w s d =>
    cases e' with
    | comm F' σ' T' g' =>
      refine ⟨fun ⟨x,hx⟩ => L43 hV' hV ⟨x⁻¹,?_⟩,False.elim⟩
      ext z;simp only [Subgroup.mem_map,MulEquiv.coe_toMonoidHom,MulAut.conj_apply]
      rw [hx];constructor
      · intro hz;exact ⟨(MulAut.conj x) z,⟨z,hz,rfl⟩,by simp only [MulEquiv.coe_toMonoidHom,MulAut.conj_apply];group⟩
      · rintro ⟨_,⟨a,ha,rfl⟩,hza⟩
        have:a=z:=by simp only [MulEquiv.coe_toMonoidHom,MulAut.conj_apply] at hza;rw [← hza];group
        rwa [← this]
    | heis σ' w' s' d' => exact L59 hV hV'
end Claim3
end OMA.P_mo_378037
theorem OMA.solution:type_of% @OMA.S_mo_378037.main:=by
  intro K _ _
  exact ⟨fun e hV => OMA.P_mo_378037.entry_valid_isMaxAbelian e hV,
    fun A hA => OMA.P_mo_378037.isMaxAbelian_exists_entry A hA,
    fun e e' hV hV' => OMA.P_mo_378037.isConjSubgroup_iff_rel e e' hV hV'⟩

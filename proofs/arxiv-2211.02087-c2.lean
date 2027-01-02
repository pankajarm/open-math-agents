import OMAStatements.S_arxiv_2211_02087_c2
open OMA.S_arxiv_2211_02087_c2
noncomputable section
open scoped Pointwise
variable {L : Type} [Field L]

private lemma selfAt (K : Subfield L) (x : L) : x ∈ atLevel K x :=
  Subfield.subset_closure (Set.mem_insert _ _)

private lemma baseAt (K : Subfield L) (x : L) : K ≤ atLevel K x :=
  fun _ hy => Subfield.subset_closure (Set.mem_insert_of_mem _ hy)

private lemma atLe {K F : Subfield L} {x : L} (h : K ≤ F) (hx : x ∈ F) :
    atLevel K x ≤ F := Subfield.closure_le.mpr (Set.insert_subset hx h)

private lemma atEq {K : Subfield L} {x : L} (hx : x ∈ K) :
    atLevel K x = K := le_antisymm (atLe le_rfl hx) (baseAt _ _)

private lemma uniquePair (E : Subfield L) (w : L) (hw : w ∉ E)
    (a : L) (ha : a ∈ E) (b : L) (hb : b ∈ E)
    (c : L) (hc : c ∈ E) (d : L) (hd : d ∈ E)
    (h : a+b*w = c+d*w) : a = c ∧ b = d := by
  have eq : b = d := by
    by_contra ne
    have e : w = (c-a)/(b-d) := by
      rw [eq_div_iff (sub_ne_zero.mpr ne)]
      linear_combination h
    exact hw (e.symm ▸ E.div_mem (E.sub_mem hc ha) (E.sub_mem hb hd))
  rw [eq] at h
  exact ⟨add_right_cancel h,eq⟩

private lemma expands {K E : Subfield L} {w : L}
    (hk : K ≤ E) (hw : w ∉ E) (hs : w^2 ∈ E) (x : L) (hx : x ∈ atLevel K w) :
    ∃ a ∈ E, ∃ b ∈ E, x = a+b*w := by
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ⟨0,E.zero_mem,1,E.one_mem,by simp⟩
    · exact ⟨x,hk hx,0,E.zero_mem,by simp⟩
  | one => exact ⟨1,E.one_mem,0,E.zero_mem,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    obtain ⟨c,hc,d,hd,rfl⟩ := hy
    exact ⟨_,E.add_mem ha hc,_,E.add_mem hb hd,by ring⟩
  | neg x _ hx =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    exact ⟨_,E.neg_mem ha,_,E.neg_mem hb,by ring⟩
  | inv x _ hx =>
    by_cases hz : x = 0
    · exact ⟨0,E.zero_mem,0,E.zero_mem,by simp [hz]⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    have hc : a-b*w ≠ 0 := by
      intro eq
      have e : a+0*w = 0+b*w := by simpa using sub_eq_zero.mp eq
      obtain ⟨rfl,eb⟩ := uniquePair E w hw _ ha _ E.zero_mem _ E.zero_mem _ hb e
      exact hz (by simp [← eb])
    have d := E.sub_mem (E.pow_mem ha 2) (E.mul_mem (E.pow_mem hb 2) hs)
    refine ⟨_,E.div_mem ha d,_,E.div_mem (E.neg_mem hb) d,?_⟩
    have hd : a^2 - b^2*w^2 ≠ 0 := by
      rw [show a^2 - b^2*w^2 = (a+b*w)*(a-b*w) by ring]
      exact mul_ne_zero hz hc
    field_simp
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    obtain ⟨c,hc,d,hd,rfl⟩ := hy
    exact ⟨_,E.add_mem (E.mul_mem ha hc) (E.mul_mem (E.mul_mem hb hd) hs),
      _,E.add_mem (E.mul_mem ha hd) (E.mul_mem hb hc),by ring⟩

private lemma parity (k j : ℤ) : (2:ℝ)*k ≠ 2*j+1 := by
  intro e
  have f : 2*k = 2*j+1 := by exact_mod_cast e
  omega

private lemma step {V : OrderData L} {E : Subfield L} {s : ℝ} {w : L}
    (h : integralScale V E s) (hw : w ≠ 0) (hw2 : w^2 ∈ E) (val : s*2*V.v w = 1) :
    quadraticStep E (atLevel E w) w ∧ integralScale V (atLevel E w) (s*2) := by
  have hwe : w ∉ E := by
    intro hm
    obtain ⟨z,hz⟩ := h w hm hw
    exact parity z 0 (by push_cast; linarith)
  have exp := expands (K:=E) (E:=E) le_rfl hwe hw2
  refine ⟨⟨lt_of_le_not_ge (baseAt E w) (fun hle => hwe (hle (selfAt _ _))),
    selfAt _ _,hw2,exp,uniquePair E w hwe⟩,?_⟩
  intro x hx hx0
  obtain ⟨a,ha,b,hb,rfl⟩ := exp x hx
  by_cases hb0 : b = 0
  · simp only [hb0,zero_mul,add_zero] at hx0 ⊢
    obtain ⟨z,hz⟩ := h a ha hx0
    exact ⟨2*z,by push_cast; rw [← hz]; ring⟩
  obtain ⟨z,hz⟩ := h b hb hb0
  have bz : s*2*V.v (b*w) = 2*z+1 := by
    rw [V.mul b w hb0 hw,← hz]
    linarith
  by_cases ha0 : a = 0
  · simp only [ha0,zero_add]
    exact ⟨2*z+1,by push_cast; exact bz⟩
  obtain ⟨j,hj⟩ := h a ha ha0
  have aj : s*2*V.v a = 2*j := by rw [← hj]; ring
  have ne : V.v a ≠ V.v (b*w) := by
    intro eq
    rw [eq] at aj
    exact parity j z (aj.symm.trans bz)
  rw [V.add _ _ ha0 (mul_ne_zero hb0 hw) ne]
  rcases min_choice (V.v a) (V.v (b*w)) with hmin | hmin
  · exact ⟨2*j,by rw [hmin]; push_cast; exact aj⟩
  · exact ⟨2*z+1,by rw [hmin]; push_cast; exact bz⟩

private lemma valPow (V : OrderData L) {x : L} (hx : x ≠ 0) (m : ℕ) :
    V.v (x^m) = m * V.v x := by
  induction m with
  | zero => simp [V.one]
  | succ m ih =>
    rw [pow_succ,V.mul _ _ (pow_ne_zero _ hx) hx,ih]
    push_cast
    ring


variable {V : OrderData L} {K : Subfield L} {c b : L} {a w : ℕ → L}

private lemma valBranch {k : ℕ} (hc : c = 0 ∨ 0 ≤ V.v c)
    (hb : b ≠ 0) (hk : V.v b = -(2*k+1:ℝ)) (ha : branch c b a) (n : ℕ) :
    a n ≠ 0 ∧ (2:ℝ)^n * V.v (a n) = -(2*k+1:ℝ) := by
  induction n with
  | zero => simpa [ha.1,hk] using hb
  | succ n ih =>
    have neg : V.v (a n) < 0 := by
      by_contra! le
      have h := mul_nonneg (by positivity : (0:ℝ) ≤ 2^n) le
      linarith [ih.2,Nat.cast_nonneg (α:=ℝ) k]
    have val : a n - c ≠ 0 ∧ V.v (a n - c) = V.v (a n) := by
      rcases hc with rfl|hp
      · simpa using ih.1
      refine ⟨sub_ne_zero.mpr (fun e => neg.not_ge (e.symm ▸ hp)),?_⟩
      by_cases hz : c = 0
      · simp [hz]
      rw [sub_eq_add_neg,V.add _ _ ih.1 (neg_ne_zero.mpr hz)
        (by rw [V.neg]; linarith),V.neg,min_eq_left (by linarith)]
    have sq' : (a (n+1))^2 = a n - c := eq_sub_of_add_eq (ha.2 n)
    have nz : a (n+1) ≠ 0 := fun e => val.1 (by rw [← sq',e]; norm_num)
    refine ⟨nz,?_⟩
    rw [pow_succ,← ih.2,← val.2,← sq',valPow V nz]
    push_cast
    ring

private lemma levels (hc : c ∈ K) (ha : branch c b a) (n : ℕ) :
    atLevel K (a n) ≤ atLevel K (a (n+1)) := by
  apply atLe (baseAt K (a (n+1)))
  rw [← ha.2 n]
  exact (atLevel K (a (n+1))).add_mem
    ((atLevel K (a (n+1))).pow_mem (selfAt K _) _) (baseAt _ _ hc)

private lemma initTower {π : L} {k : ℕ} (hπ : π ∈ K) (hn : π ≠ 0)
    (hv : V.v π = 1) (hc : c ∈ K) (ha : branch c b a)
    (h : ∀ n, a n ≠ 0 ∧ (2:ℝ)^n * V.v (a n) = -(2*k+1:ℝ)) :
    ∃ w : ℕ → L, (∀ n, w n ∈ atLevel K (a n) ∧ w n ≠ 0 ∧ (2:ℝ)^n * V.v (w n) = 1) ∧
      ∀ n, w (n+1) = a (n+1) * (w n)^(k+1) := by
  let w : ℕ → L := Nat.rec π (fun i z => a (i+1)*z^(k+1))
  refine ⟨w,?_,fun _ => rfl⟩
  intro n
  induction n with
  | zero => exact ⟨baseAt _ _ hπ,hn,by change (2:ℝ)^0 * V.v π = 1; rw [hv,pow_zero,mul_one]⟩
  | succ n ih =>
    have hpow := pow_ne_zero (k+1) ih.2.1
    have hw : w (n+1) = a (n+1) * (w n)^(k+1) := rfl
    rw [hw]
    refine ⟨(atLevel K _).mul_mem (selfAt _ _) ((atLevel K _).pow_mem
      (levels hc ha n ih.1) _),mul_ne_zero (h _).1 hpow,?_⟩
    rw [V.mul _ _ (h _).1 hpow,valPow V ih.2.1]
    push_cast
    have e := (h (n+1)).2
    rw [pow_succ] at e ⊢
    linear_combination e + (2 * ((k:ℝ)+1)) * ih.2.2

private lemma tower (hK : integralScale V K 1) (hc : c ∈ K) (hb : b ∈ K)
    (ha : branch c b a) {k : ℕ}
    (hw : ∀ n, w n ∈ atLevel K (a n) ∧ w n ≠ 0 ∧ (2:ℝ)^n * V.v (w n) = 1)
    (hs : ∀ n, w (n+1) = a (n+1) * (w n)^(k+1)) (n : ℕ) :
    integralScale V (atLevel K (a n)) (2^n) ∧
      quadraticStep (atLevel K (a n)) (atLevel K (a (n+1))) (w (n+1)) := by
  have one (m : ℕ) (h : integralScale V (atLevel K (a m)) (2^m)) :
      quadraticStep (atLevel K (a m)) (atLevel K (a (m+1))) (w (m+1)) ∧
      integralScale V (atLevel K (a (m+1))) (2^(m+1)) := by
    let E := atLevel K (a m)
    let F := atLevel K (a (m+1))
    let J := atLevel E (w (m+1))
    have sq' : a (m+1)^2 = a m - c := eq_sub_of_add_eq (ha.2 m)
    have old : w (m+1)^2 ∈ E := by
      rw [hs,mul_pow,sq']
      exact E.mul_mem (E.sub_mem (selfAt _ _) (baseAt _ _ hc))
        (E.pow_mem (E.pow_mem (hw m).1 _) _)
    have eq : J = F := by
      apply le_antisymm (atLe (levels hc ha m) (hw (m+1)).1)
      apply atLe ((baseAt K (a m)).trans (baseAt E _))
      have recov : a (m+1) = w (m+1) / w m ^ (k+1) :=
        (eq_div_iff (pow_ne_zero _ (hw m).2.1)).mpr (hs m).symm
      rw [recov]
      exact J.div_mem (selfAt E _) (J.pow_mem (baseAt E _ (hw m).1) _)
    have st := step h (hw (m+1)).2.1 old (by rw [← pow_succ]; exact (hw (m+1)).2.2)
    rw [← pow_succ,show atLevel E (w (m+1)) = F from eq] at st
    exact st
  have all (m : ℕ) : integralScale V (atLevel K (a m)) (2^m) := by
    induction m with
    | zero => simpa [ha.1,atEq hb]
    | succ m ih => exact (one m ih).2
  exact ⟨all n,(one n (all n)).1⟩

private lemma fixesBase (σ : AG K) {z : L} (hz : z ∈ K) : σ z = z :=
  σ.commutes (⟨z,hz⟩ : K)

private lemma fixesLevel (σ : AG K) (z : L) :
    fixes (atLevel K z) σ ↔ σ z = z := by
  refine ⟨fun h => h _ (selfAt _ _),fun h x hx => ?_⟩
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact h
    exact fixesBase σ hx
  | one => exact map_one _
  | add x y _ _ h₁ h₂ => rw [map_add,h₁,h₂]
  | neg x _ h₁ => rw [map_neg,h₁]
  | inv x _ h₁ => rw [map_inv₀,h₁]
  | mul x y _ _ h₁ h₂ => rw [map_mul,h₁,h₂]

private lemma agreeDown (hc : c ∈ K) (ha : branch c b a) {σ τ : AG K} {n : ℕ}
    (h : σ (a (n+1)) = τ (a (n+1))) : σ (a n) = τ (a n) := by
  rw [← ha.2 n,phi,map_add,map_add,map_pow,map_pow,h,fixesBase _ hc,fixesBase _ hc]

private lemma fixesAll (σ : AG K) (a : ℕ → L) :
    σ ∈ whole K a ↔ ∀ n, σ (a n) = a n := by
  rw [whole,IntermediateField.mem_fixingSubgroup_iff]
  change (∀ x ∈ IntermediateField.adjoin (↥K) (Set.range a), σ • x = x) ↔ _
  rw [IntermediateField.forall_mem_adjoin_smul_eq_self_iff]
  simp only [Set.forall_mem_range,AlgEquiv.smul_def]

private def breakAt (e : ℝ) (n : ℕ) : ℝ := (2:ℝ)^n * 2 * e

private def upper (t e : ℝ) : ℕ → ℝ
  | 0 => t
  | n+1 => max (upper t e n) (2 * upper t e n - breakAt e n)

private lemma upperPos {t e : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 ≤ upper t e n := by
  induction n with
  | zero => exact ht
  | succ n ih => exact ih.trans (le_max_left _ _)

private lemma upperCut {e : ℝ} (he : 0 < e) (t : ℝ) (n : ℕ) :
    (upper t e n ≤ breakAt e n ↔ t ≤ ((n:ℝ)+2)*e) ∧
    (breakAt e n < upper t e n → upper t e n = (2:ℝ)^n * (t - n * e)) := by
  induction n with
  | zero => simp [upper,breakAt]
  | succ n ih =>
    by_cases h : upper t e n ≤ breakAt e n
    · have a : upper t e (n+1) ≤ breakAt e (n+1) := by
        rw [upper,max_eq_left (by linarith)]
        unfold breakAt at *
        rw [pow_succ]
        have h0 : 0 ≤ (2:ℝ)^n * e := by positivity
        linarith
      have b := ih.1.mp h
      exact ⟨iff_of_true a (by push_cast; linarith),fun no => (a.not_gt no).elim⟩
    have z : upper t e (n+1) = (2:ℝ)^(n+1) * (t - (↑(n+1):ℝ)*e) := by
      rw [upper,max_eq_right (by linarith),ih.2 (lt_of_not_ge h)]
      unfold breakAt
      push_cast
      ring
    refine ⟨?_,fun _ => z⟩
    rw [z,breakAt,mul_assoc ((2:ℝ)^(n+1)) 2 e,mul_le_mul_iff_right₀ (by positivity)]
    constructor <;> intro h' <;> linarith

private lemma jumpEq [CharZero L] (n : ℕ) {z : L} (hz : z ≠ 0)
    (hv : (2:ℝ)^(n+1)*V.v z = 1) : jump V (2^n) z = breakAt (V.v 2) n := by
  rw [jump,sub_neg_eq_add,← two_mul,V.mul _ _ (by norm_num) hz,breakAt]
  rw [pow_succ] at hv
  linarith

variable {R : Subfield L → ℝ → Subgroup (AG K)}

private lemma cutoff [CharZero L] (laws : LocalLaws V K R) (he : 0 < V.v 2)
    (hc : c ∈ K) (hb : b ∈ K) (ha : branch c b a)
    (towerData : ∀ n, integralScale V (atLevel K (a n)) (2^n) ∧
        w n ∈ atLevel K (a n) ∧ w n ≠ 0 ∧ (2:ℝ)^n * V.v (w n) = 1 ∧
        quadraticStep (atLevel K (a n)) (atLevel K (a (n+1))) (w (n+1)))
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (∃ σ ∈ R K t, σ (a n) = a n ∧ σ (a (n+1)) ≠ a (n+1)) ↔
      t ≤ ((n:ℝ)+2)*V.v 2 := by
  let E := fun n => atLevel K (a n)
  let r := upper t (V.v 2)
  have finiteRule (i : ℕ) :
      (∀ σ, σ ∈ R (E (i+1)) (r (i+1)) ↔ σ ∈ R (E i) (r i) ∧ fixes (E (i+1)) σ) ∧
      ((∃ σ ∈ R (E i) (r i), ¬ fixes (E (i+1)) σ) ↔ r i ≤ breakAt (V.v 2) i) := by
    have wi := towerData (i+1)
    have z := laws.quadratic (E i) (E (i+1)) ((2:ℝ)^i) (w (i+1)) ⟨_,rfl⟩ (by positivity)
      (towerData i).1 (towerData i).2.2.2.2 wi.2.2.1
      (by rw [← pow_succ]; exact wi.2.2.2.1) (r i) (upperPos ht _)
    rw [jumpEq i wi.2.2.1 wi.2.2.2.1] at z
    exact z
  have identification (i : ℕ) (σ : AG K) :
      σ ∈ R (E i) (r i) ↔ σ ∈ R K t ∧ σ (a i) = a i := by
    induction i with
    | zero =>
      have e0 : E 0 = K := by unfold E; rw [ha.1,atEq hb]
      simp [e0,ha.1,fixesBase _ hb,r,upper]
    | succ i ih =>
      rw [(finiteRule i).1,ih,show fixes (E (i+1)) σ ↔ _ from fixesLevel σ _]
      refine ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,?_⟩,z.2⟩⟩
      exact agreeDown hc ha (σ:=σ) (τ:=1) z.2
  rw [← (upperCut he t n).1,← (finiteRule n).2]
  constructor
  · rintro ⟨σ,hσ,hf,hm⟩
    exact ⟨σ,(identification n σ).mpr ⟨hσ,hf⟩,fun e => hm ((fixesLevel σ _).mp e)⟩
  rintro ⟨σ,hσ,hm⟩
  have h := (identification n σ).mp hσ
  exact ⟨σ,h.1,h.2,fun e => hm ((fixesLevel σ _).mpr e)⟩

private lemma invMatch (σ τ : AG K) (x : L) : (τ⁻¹ * σ) x = x ↔ τ x = σ x := by
  change τ.symm (σ x) = x ↔ _
  constructor
  · intro h
    exact (congrArg τ h).symm.trans (τ.apply_symm_apply _)
  intro h
  rw [← h,τ.symm_apply_apply]

private lemma stageProduct (H : Subgroup (AG K)) (σ : AG K) (x : L) :
    σ ∈ (H : Set (AG K)) * (stage K x : Set (AG K)) ↔ ∃ τ ∈ H, τ x = σ x := by
  constructor
  · intro h
    obtain ⟨τ,hτ,ν,hν,rfl⟩ := Set.mem_mul.mp h
    change ν x = x at hν
    exact ⟨τ,hτ,by rw [AlgEquiv.mul_apply,hν]⟩
  rintro ⟨τ,hτ,he⟩
  exact Set.mem_mul.mpr ⟨τ,hτ,τ⁻¹ * σ,(invMatch σ τ x).mpr he,by simp⟩

private lemma branchProduct (H : Subgroup (AG K)) (σ : AG K) (a : ℕ → L) :
    σ ∈ (H : Set (AG K)) * (whole K a : Set (AG K)) ↔ ∃ τ ∈ H, ∀ i, τ (a i) = σ (a i) := by
  constructor
  · intro h
    obtain ⟨τ,hτ,ν,hν,rfl⟩ := Set.mem_mul.mp h
    exact ⟨τ,hτ,fun i => by rw [AlgEquiv.mul_apply,(fixesAll ν a).mp hν i]⟩
  rintro ⟨τ,hτ,he⟩
  exact Set.mem_mul.mpr ⟨τ,hτ,τ⁻¹ * σ,
    (fixesAll _ _).mpr (fun i => (invMatch σ τ _).mpr (he i)),by simp⟩

private lemma sqMatch (hc : c ∈ K) (ha : branch c b a) {σ τ : AG K} {n : ℕ}
    (h : τ (a n) = σ (a n)) : τ (a (n+1))^2 = σ (a (n+1))^2 := by
  rw [← ha.2 n,phi,map_add,map_add,map_pow,map_pow,fixesBase _ hc,fixesBase _ hc] at h
  exact add_right_cancel h

private lemma oneMore (hc : c ∈ K) (ha : branch c b a) {H : Subgroup (AG K)} {n : ℕ}
    (move : ∃ ρ ∈ H, ρ (a n) = a n ∧ ρ (a (n+1)) ≠ a (n+1))
    (σ : AG K) (eq : ∃ τ ∈ H, τ (a n) = σ (a n)) :
    ∃ τ ∈ H, τ (a (n+1)) = σ (a (n+1)) := by
  obtain ⟨τ,hτ,ht⟩ := eq
  by_cases h : τ (a (n+1)) = σ (a (n+1))
  · exact ⟨τ,hτ,h⟩
  obtain ⟨ρ,hρ,hf,hm⟩ := move
  have ne : (τ * ρ) (a (n+1)) ≠ τ (a (n+1)) := fun e => hm (τ.injective e)
  have ha' : (τ * ρ) (a n) = σ (a n) := by rw [AlgEquiv.mul_apply,hf,ht]
  have e := (sq_eq_sq_iff_eq_or_eq_neg.mp (sqMatch hc ha ht)).resolve_left h
  refine ⟨τ * ρ,H.mul_mem hτ hρ,?_⟩
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (sqMatch hc ha ha')).resolve_right
    (fun ee => ne (ee.trans e.symm))

private lemma compactMatch [Algebra.IsIntegral (↥K) L] {H : Subgroup (AG K)}
    (hH : IsCompact (H : Set (AG K))) (σ : AG K) (x : L) :
    IsCompact {τ : AG K | τ ∈ H ∧ τ x = σ x} := by
  have hs : IsClosed (stage K x : Set (AG K)) :=
    (⟨stage K x,stabilizer_isOpen_of_isIntegral (K:=↥K) x⟩ : OpenSubgroup (AG K)).isClosed
  have h : Continuous (fun τ : AG K => σ⁻¹ * τ) := continuous_const.mul continuous_id
  have eq : {τ : AG K | τ ∈ H ∧ τ x = σ x} =
      (H : Set (AG K)) ∩ (fun τ : AG K => σ⁻¹ * τ) ⁻¹' (stage K x : Set (AG K)) := by
    ext τ
    change (τ ∈ H ∧ τ x = σ x) ↔ (τ ∈ H ∧ (σ⁻¹ * τ) x = x)
    rw [invMatch]
    exact and_congr_right fun _ => eq_comm
  rw [eq]
  exact hH.inter_right (hs.preimage h)

private lemma allMatches [Algebra.IsIntegral (↥K) L] (hc : c ∈ K) (ha : branch c b a)
    {H : Subgroup (AG K)} (hH : IsCompact (H : Set (AG K))) (N : ℕ)
    (moves : ∀ n, N ≤ n → ∃ ρ ∈ H, ρ (a n) = a n ∧ ρ (a (n+1)) ≠ a (n+1))
    (σ : AG K) (matchN : ∃ τ ∈ H, τ (a N) = σ (a N)) :
    ∃ τ ∈ H, ∀ i, τ (a i) = σ (a i) := by
  let : T2Space (AG K) := krullTopology_t2
  let A := fun i => {τ : AG K | τ ∈ H ∧ τ (a i) = σ (a i)}
  have down (i : ℕ) : A (i+1) ⊆ A i :=
    fun _ h => ⟨h.1,agreeDown hc ha h.2⟩
  have later (i : ℕ) (hi : N ≤ i) : (A i).Nonempty := by
    induction i,hi using Nat.le_induction with
    | base =>
      obtain ⟨τ,hτ,eq⟩ := matchN
      exact ⟨τ,hτ,eq⟩
    | succ i hi ih =>
      obtain ⟨τ,hτ,eq⟩ := ih
      obtain ⟨ν,hν,eq'⟩ := oneMore hc ha (moves i hi) σ ⟨τ,hτ,eq⟩
      exact ⟨ν,hν,eq'⟩
  have all (i : ℕ) : (A i).Nonempty :=
    (later (max i N) (le_max_right _ _)).mono ((antitone_nat_of_succ_le down) (le_max_left _ _))
  have comp (i : ℕ) : IsCompact (A i) := compactMatch hH σ _
  obtain ⟨τ,hτ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    A down all (comp 0) (fun i => (comp i).isClosed)
  exact ⟨τ,(Set.mem_iInter.mp hτ 0).1,fun i => (Set.mem_iInter.mp hτ i).2⟩

private lemma fixedEarlier (hc : c ∈ K) (ha : branch c b a) (σ : AG K)
    (i j : ℕ) (h : i ≤ j) (hf : σ (a j) = a j) : σ (a i) = a i := by
  induction j,h using Nat.le_induction with
  | base => exact hf
  | succ j _ ih => exact ih (agreeDown hc ha (σ:=σ) (τ:=1) hf)

private lemma infinitelyMany (hc : c ∈ K) (ha : branch c b a) (H : Subgroup (AG K)) (N : ℕ)
    (moves : ∀ n, N ≤ n → ∃ ρ ∈ H, ρ (a n) = a n ∧ ρ (a (n+1)) ≠ a (n+1)) :
    Set.Infinite ((fun σ : AG K => fun i => σ (a i)) '' (H : Set (AG K))) := by
  choose σ hs hf hm using fun i : ℕ => moves (N+i) (by omega)
  let f := fun i n => σ i (a n)
  have ne (i j : ℕ) (h : i < j) : f i ≠ f j := by
    intro eq
    exact hm i ((congrFun eq (N+i+1)).trans
      (fixedEarlier hc ha (σ j) _ (N+j) (by omega) (hf j)))
  have inj : Function.Injective f := by
    intro i j eq
    by_contra hn
    rcases lt_or_gt_of_ne hn with lt|gt
    · exact ne i j lt eq
    exact ne j i gt eq.symm
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨i,rfl⟩
  exact ⟨σ i,hs i,rfl⟩

private lemma reach [Algebra.IsIntegral (↥K) L] (hc : c ∈ K) (ha : branch c b a)
    {H : Subgroup (AG K)} (hH : IsCompact (H : Set (AG K))) {e t : ℝ} (he : 0 < e)
    (sep : ∀ n, ∃ ρ : AG K, ρ (a n) = a n ∧ ρ (a (n+1)) ≠ a (n+1))
    (cut : ∀ n : ℕ, (∃ ρ ∈ H, ρ (a n) = a n ∧ ρ (a (n+1)) ≠ a (n+1)) ↔
      t ≤ ((n:ℝ)+2)*e) (N : ℕ) :
    (H : Set (AG K)) * (whole K a : Set (AG K)) =
      (H : Set (AG K)) * (stage K (a N) : Set (AG K)) ↔ t ≤ ((N:ℝ)+2)*e := by
  constructor
  · intro eq
    by_contra bad
    obtain ⟨ρ,hf,hm⟩ := sep N
    have mem : ρ ∈ (H : Set (AG K)) * (stage K (a N) : Set (AG K)) :=
      (stageProduct _ _ _).mpr ⟨1,H.one_mem,hf.symm⟩
    rw [← eq] at mem
    obtain ⟨τ,hτ,h⟩ := (branchProduct _ _ _).mp mem
    exact bad ((cut N).mp ⟨τ,hτ,(h N).trans hf,fun e => hm ((h _).symm.trans e)⟩)
  intro bound
  ext σ
  rw [branchProduct,stageProduct]
  refine ⟨?_,allMatches hc ha hH N ?_ σ⟩
  · rintro ⟨τ,hτ,h⟩
    exact ⟨τ,hτ,h N⟩
  intro n hn
  apply (cut n).mpr
  apply bound.trans
  apply mul_le_mul_of_nonneg_right _ he.le
  have : (N:ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_02087_c2.main := by
  intro L _ _ _ K _ V R laws he hK uniformizer c hc hc0 b hb hb0 k hk
  constructor
  · choose root hroot using fun x : L =>
      IsAlgClosed.exists_pow_nat_eq (x-c) (by decide : 0 < 2)
    let a : ℕ → L := Nat.rec b (fun _ x => root x)
    exact ⟨a,rfl,fun n => (congrArg (· + c) (hroot (a n))).trans (sub_add_cancel _ _)⟩
  intro a ha
  obtain ⟨π,hπ,hπ0,hv⟩ := uniformizer
  obtain ⟨w,hw,hs⟩ := initTower hπ hπ0 hv hc ha (valBranch hc0 hb0 hk ha)
  have q := tower hK hc hb ha hw hs
  have data (n : ℕ) : integralScale V (atLevel K (a n)) (2^n) ∧
        w n ∈ atLevel K (a n) ∧ w n ≠ 0 ∧ (2:ℝ)^n * V.v (w n) = 1 ∧
        quadraticStep (atLevel K (a n)) (atLevel K (a (n+1))) (w (n+1)) :=
    ⟨(q n).1,(hw n).1,(hw n).2.1,(hw n).2.2,(q n).2⟩
  refine ⟨?_,⟨w,data⟩,?_⟩
  · intro n
    induction n with
    | zero => exact ha.1
    | succ n ih => rw [Function.iterate_succ_apply,ha.2 n,ih]
  intro t ht
  have cut := cutoff laws he hc hb ha data t ht
  have sep (n : ℕ) : ∃ σ : AG K, σ (a n) = a n ∧ σ (a (n+1)) ≠ a (n+1) := by
    obtain ⟨σ,_,h⟩ := (cutoff laws he hc hb ha data 0 le_rfl n).mpr (by positivity)
    exact ⟨σ,h⟩
  have reaches := reach hc ha (laws.compact t ht) he sep cut
  obtain ⟨N,hN⟩ := exists_nat_gt (t/V.v 2)
  have low : t ≤ ((N:ℝ)+2)*V.v 2 := by
    have := (div_lt_iff₀ he).mp hN
    linarith
  refine ⟨infinitelyMany hc ha (R K t) N ?_,?_,?_,reaches⟩
  · intro n hn
    apply (cut n).mpr
    apply low.trans
    apply mul_le_mul_of_nonneg_right _ he.le
    have : (N:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · let : (R K t).Normal := laws.normal t ht
    ext σ
    exact Subgroup.mem_sup_of_normal_left.trans Set.mem_mul.symm
  rw [(reaches N).mpr low]
  exact IsOpen.mul_left (stabilizer_isOpen_of_isIntegral (K:=↥K) (a N))
end

import OMAStatements.S_mo_127043_c2

/-
Stanley's EC2 Exercise 7.63(a) is the source of the identity. The
coefficient formula for the characters is Frobenius's. Instead of
the generating series, use a direct finite sum over colorings. The
signed sum over all exponents reduces to sorted exponents because
repeated entries have zero coefficient and every other tuple has a
unique sorting permutation. For the derangement part the fixed-point
sieve reduces to sums over permutations of subsets. Sorting a word
gives one weakly increasing representative of each orbit.
-/

namespace OMA.P_mo_127043_c2

open OMA.S_mo_127043_c2
open Equiv Finset
open Classical

variable {n N : ℕ}

def weight (x : Fin N → ℚ) (f : Fin n → Fin N) : ℚ := ∏ j, x (f j)

def mon (x : Fin N → ℚ) (a : Exponents n N) : ℚ := ∏ i, x i ^ (a i : ℕ)

def degree (n N : ℕ) : Finset (Exponents n N) :=
  univ.filter (fun a => (∑ i, (a i : ℕ)) = n + ∑ i : Fin N, (i : ℕ))

theorem count_le (f : Fin n → Fin N) (i : Fin N) : count f i ≤ n := by
  simpa [count] using card_filter_le (s := (univ : Finset (Fin n))) (fun j => f j = i)

theorem count_sum (f : Fin n → Fin N) : ∑ i, count f i = n := by
  simp only [count,card_filter]
  rw [sum_comm]
  simp

theorem weight_eq (x : Fin N → ℚ) (f : Fin n → Fin N) :
    weight x f = ∏ i, x i ^ count f i := by
  unfold weight count
  simp_rw [← prod_const]
  rw [← prod_fiberwise_of_maps_to (fun j (_ : j ∈ univ) => mem_univ (f j)) (fun j => x (f j))]
  refine prod_congr rfl (fun i _ => prod_congr rfl ?_)
  intro j hj
  rw [(mem_filter.mp hj).2]

def exponent (f : Fin n → Fin N) (σ : Perm (Fin N)) : Exponents n N :=
  fun i => ⟨count f i + (σ i : ℕ), by
    have h := count_le f i
    have h' := (σ i).isLt
    omega⟩

theorem exponent_degree (f : Fin n → Fin N) (σ : Perm (Fin N)) :
    exponent f σ ∈ degree n N := by
  simp only [degree, mem_filter,mem_univ,true_and,exponent,sum_add_distrib,count_sum]
  rw [Equiv.sum_comp σ (fun i => (i : ℕ))]

theorem exponent_monomial (x : Fin N → ℚ) (f : Fin n → Fin N) (σ : Perm (Fin N)) :
    mon x (exponent f σ) = weight x f * ∏ i, x i ^ (σ i : ℕ) := by
  rw [weight_eq,← prod_mul_distrib]
  exact prod_congr rfl (fun i _ => pow_add (x i) _ _)

theorem eps_mul (σ τ : Perm (Fin N)) : eps (σ*τ) = eps σ * eps τ := by
  simp [eps,Perm.sign_mul]

theorem eps_swap {i j : Fin N} (h : i ≠ j) : eps (swap i j) = -1 := by
  simp [eps, Perm.sign_swap h]

theorem eps_sq (σ : Perm (Fin N)) : eps σ * eps σ = 1 := by
  unfold eps
  norm_cast
  rw [Int.units_mul_self]
  rfl

theorem det_eq (x : Fin N → ℚ) :
    (Matrix.vandermonde x).det = ∑ σ : Perm (Fin N), eps σ * ∏ i, x i ^ (σ i : ℕ) := by
  rw [Matrix.det_apply']
  simp [eps,Matrix.vandermonde_apply]
  apply Fintype.sum_equiv (Equiv.inv (Perm (Fin N)))
  intro σ
  simp only [Equiv.inv_apply,Perm.sign_inv]
  congr 1
  rw [← Equiv.prod_comp σ (fun i => x i ^ (σ⁻¹ i : ℕ))]
  simp

theorem count_perm (f : Fin n → Fin N) (ρ : Perm (Fin N)) (i : Fin N) :
    count (ρ.symm ∘ f) i = count f (ρ i) := by
  simp [count,Equiv.symm_apply_eq]

theorem chi_perm (p : Perm (Fin n)) (a : Exponents n N) (ρ : Perm (Fin N)) :
    chi (a ∘ ρ) p = eps ρ * chi a p := by
  unfold chi
  rw [mul_sum]
  symm
  apply Fintype.sum_equiv (Equiv.mulRight ρ)
  intro σ
  change eps ρ * (eps σ * _) = eps (σ*ρ) * _
  rw [eps_mul, mul_comm (eps σ) (eps ρ),mul_assoc]
  apply congrArg (fun q => eps ρ * (eps σ * q))
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) ρ.symm)
  intro f
  change (if f ∘ p = f ∧ ∀ i, count f i + (σ i : ℕ) = (a i : ℕ) then (1:ℚ) else 0) =
    (if (ρ.symm ∘ f) ∘ p = (ρ.symm ∘ f) ∧
      ∀ i, count (ρ.symm ∘ f) i + (σ (ρ i) : ℕ) = (a (ρ i) : ℕ) then 1 else 0)
  have he : (ρ.symm ∘ f) ∘ p = ρ.symm ∘ f ↔ f ∘ p = f := by
    constructor
    · intro h
      funext j
      exact ρ.symm.injective (congrFun h j)
    · intro h
      rw [Function.comp_assoc,h]
  simp only [he,count_perm]
  exact if_congr (and_congr_right fun _ => (Equiv.forall_congr_right ρ).symm) rfl rfl

theorem chi_zero (p : Perm (Fin n)) (a : Exponents n N) (h : ¬Function.Injective a) :
    chi a p = 0 := by
  obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp h
  have h1 : a ∘ swap i j = a := by
    funext k
    by_cases hk : k = i
    · simp [hk,he]
    by_cases hk' : k = j
    · simp [hk',he]
    simp [swap_apply_of_ne_of_ne hk hk']
  have h2 := chi_perm p a (swap i j)
  rw [h1,eps_swap hne] at h2
  linarith

def reposition (ρ : Perm (Fin N)) : Equiv.Perm (Exponents n N) :=
  Equiv.arrowCongr ρ.symm (Equiv.refl _)

theorem reindex_degree (ρ : Perm (Fin N)) (a : Exponents n N) :
    a ∈ degree n N ↔ reposition ρ a ∈ degree n N := by
  simp only [degree,mem_filter,mem_univ,true_and]
  change _ ↔ (∑ i, (a (ρ i) : ℕ)) = _
  rw [Equiv.sum_comp ρ (fun i => (a i : ℕ))]

theorem sorted_once (a : Exponents n N) (ha : Function.Injective a) :
    ∑ ρ : Perm (Fin N), (if StrictMono (a ∘ ρ) then (1:ℚ) else 0) = 1 := by
  have h : StrictMono (a ∘ Tuple.sort a) :=
    (Tuple.monotone_sort a).strictMono_of_injective (ha.comp (Tuple.sort a).injective)
  rw [sum_eq_single_of_mem (Tuple.sort a) (mem_univ _) (by
    intro ρ _ hne
    rw [if_neg]
    intro hρ
    exact hne (Tuple.eq_sort_iff.mpr ⟨hρ.monotone,fun i j hij he => (hρ hij).ne he |>.elim⟩))]
  exact if_pos h

theorem sorted_expansion (p : Perm (Fin n)) (x : Fin N → ℚ) :
    ∑ a ∈ shapes n N, chi a p * alt x a = ∑ a ∈ degree n N, chi a p * mon x a := by
  have h0 : shapes n N = (degree n N).filter (fun a => StrictMono a) := by
    ext a
    simp [shapes,degree,and_comm]
  unfold alt
  simp_rw [mul_sum]
  rw [sum_comm]
  have h1 (ρ : Perm (Fin N)) :
      ∑ a ∈ shapes n N, chi a p * (eps ρ * ∏ i, x i ^ (a (ρ i) : ℕ)) =
        ∑ a ∈ degree n N, if StrictMono (a ∘ ρ.symm) then chi a p * mon x a else 0 := by
    rw [h0,sum_filter]
    apply sum_equiv (reposition ρ) (reindex_degree ρ)
    intro a _
    change (if StrictMono a then chi a p * (eps ρ * mon x (a ∘ ρ)) else 0) =
      if StrictMono ((a ∘ ρ) ∘ ρ.symm) then chi (a ∘ ρ) p * mon x (a ∘ ρ) else 0
    rw [chi_perm,show (a ∘ ρ) ∘ ρ.symm = a by ext; simp]
    split <;> ring
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : Function.Injective a
  · rw [← Equiv.sum_comp (Equiv.inv (Perm (Fin N)))]
    simp only [Equiv.inv_apply,Perm.inv_def,Equiv.symm_symm]
    have he := congrArg (fun c : ℚ => c * (chi a p * mon x a)) (sorted_once a ha)
    simp only [sum_mul,ite_mul,one_mul,zero_mul] at he
    exact he
  · simp [chi_zero p a ha]

theorem word_expansion (p : Perm (Fin n)) (x : Fin N → ℚ) (f : Fin n → Fin N)
    (σ : Perm (Fin N)) :
    ∑ a ∈ degree n N, (if f ∘ p = f ∧ ∀ i, count f i + (σ i : ℕ) = (a i : ℕ)
      then (1:ℚ) else 0) * mon x a =
    (if f ∘ p = f then weight x f else 0) * ∏ i, x i ^ (σ i : ℕ) := by
  rw [sum_eq_single_of_mem (exponent f σ) (exponent_degree f σ)]
  · simp [exponent_monomial,exponent,ite_mul]
  · intro b _ h
    have ht : ¬∀ i, count f i + (σ i : ℕ) = (b i : ℕ) :=
      fun he => h (funext fun i => Fin.ext (he i).symm)
    simp [ht]

noncomputable def fixedSum (x : Fin N → ℚ) (p : Perm (Fin n)) : ℚ :=
  ∑ f : Fin n → Fin N, if f ∘ p = f then weight x f else 0

theorem expansion (p : Perm (Fin n)) (x : Fin N → ℚ) :
    ∑ a ∈ shapes n N, chi a p * alt x a = fixedSum x p * (Matrix.vandermonde x).det := by
  rw [sorted_expansion,det_eq,mul_sum]
  unfold chi fixedSum
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  simp_rw [mul_assoc, sum_mul]
  rw [← mul_sum,sum_comm,mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [word_expansion]
  ring

theorem frobenius (p : Perm (Fin n)) (x : Fin N → ℚ) (hx : Function.Injective x) :
    ∑ a ∈ shapes n N, chi a p * schur x a = fixedSum x p := by
  unfold schur
  simp_rw [← mul_div_assoc]
  rw [← sum_div, expansion, mul_div_cancel_right₀ _ (Matrix.det_vandermonde_ne_zero_iff.mpr hx)]

theorem char_sum (x : Fin N → ℚ) (hx : Function.Injective x) :
    ∑ a ∈ shapes n N, d a * schur x a = ∑ p : derangements (Fin n), fixedSum x p.val := by
  unfold d
  simp_rw [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => frobenius p.val x hx



theorem fixed_word (x : Fin N → ℚ) (f : Fin n → Fin N) :
    (∑ p : Perm (Fin n), if f ∘ p = f then weight x f else 0) =
      ∑ p : Perm (Fin n), if (f ∘ Tuple.sort f) ∘ p = f then weight x f else 0 := by
  apply Fintype.sum_equiv (Equiv.mulLeft (Tuple.sort f).symm)
  intro p
  change _ = if (f ∘ Tuple.sort f) ∘ ((Tuple.sort f).symm * p) = f then weight x f else 0
  rw [show (f ∘ Tuple.sort f) ∘ ((Tuple.sort f).symm * p) = f ∘ p by ext; simp]

theorem sorted_words (x : Fin N → ℚ) (p : Perm (Fin n)) :
    (∑ f : Fin n → Fin N, if (f ∘ Tuple.sort f) ∘ p = f then weight x f else 0) =
      complete x n := by
  unfold complete
  apply Fintype.sum_equiv (Equiv.arrowCongr p (Equiv.refl (Fin N)))
  intro f
  change _ = if Monotone (f ∘ p.symm) then weight x (f ∘ p.symm) else 0
  have h : (f ∘ Tuple.sort f) ∘ p = f ↔ Monotone (f ∘ p.symm) := by
    constructor
    · intro h
      have he : f ∘ p.symm = f ∘ Tuple.sort f := by
        funext i
        simpa using (congrFun h (p.symm i)).symm
      rw [he]
      exact Tuple.monotone_sort f
    · intro h
      have he := Tuple.comp_sort_eq_comp_iff_monotone.mpr h
      rw [← he]
      exact funext fun i => by simp
  have hw : weight x (f ∘ p.symm) = weight x f := Equiv.prod_comp p.symm (fun i => x (f i))
  rw [hw]
  exact if_congr h rfl rfl

theorem all_perms (x : Fin N → ℚ) :
    ∑ p : Perm (Fin n), fixedSum x p = (n.factorial : ℚ) * complete x n := by
  unfold fixedSum
  rw [sum_comm]
  simp_rw [fixed_word]
  rw [sum_comm]
  simp_rw [sorted_words]
  simp [Fintype.card_perm]

theorem complete_one (x : Fin N → ℚ) : complete x 1 = ∑ i, x i := by
  unfold complete
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin N))
  intro f
  have h : Monotone f := fun i j _ => by rw [Subsingleton.elim i j]
  simp [h,Equiv.funUnique]

theorem derangement_indicator (p : Perm (Fin n)) :
    (if p ∈ derangements (Fin n) then (1:ℚ) else 0) =
      ∏ i, (1 - if p i = i then (1:ℚ) else 0) := by
  by_cases h : p ∈ derangements (Fin n)
  · rw [if_pos h]
    exact (prod_eq_one (fun i _ => by rw [if_neg (h i), sub_zero])).symm
  rw [if_neg h]
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬∀ i, p i ≠ i from h)
  exact (prod_eq_zero (mem_univ i) (by simp [not_ne_iff.mp hi])).symm

theorem derangement_sieve (p : Perm (Fin n)) :
    (if p ∈ derangements (Fin n) then (1:ℚ) else 0) =
      ∑ s : Finset (Fin n), (-1:ℚ)^(n-s.card) * (if ∀ i ∉ s, p i = i then 1 else 0) := by
  rw [derangement_indicator,prod_sub]
  simp only [powerset_univ]
  let e : Equiv.Perm (Finset (Fin n)) := ⟨fun s => sᶜ,fun s => sᶜ,compl_compl,compl_compl⟩
  apply Fintype.sum_equiv e
  intro s
  simp only [e, Equiv.coe_fn_mk,prod_const_one,mul_one,card_compl,Fintype.card_fin,
    mem_compl,not_not]
  rw [Nat.sub_sub_self (show s.card ≤ n by simpa using card_le_univ s)]
  congr 1
  by_cases h : ∀ i ∈ s, p i = i
  · rw [if_pos h]
    exact prod_eq_one (fun i hi => if_pos (h i hi))
  · rw [if_neg h]
    push Not at h
    obtain ⟨i,hi,he⟩ := h
    exact prod_eq_zero hi (if_neg he)



theorem fixed_restrict (x : Fin N → ℚ) (s : Finset (Fin n)) (p : Perm s) :
    fixedSum x (Perm.ofSubtype p) =
      (∑ f : s → Fin N, if f ∘ p = f then ∏ i, x (f i) else 0) *
        (complete x 1)^(n-s.card) := by
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ s) (fun _ => Fin N)
  let F := fun f : s → Fin N => if f ∘ p = f then ∏ i, x (f i) else (0:ℚ)
  let G := fun g : {i // i ∉ s} → Fin N => ∏ i, x (g i)
  have hG : (∑ g, G g) = (complete x 1)^(n-s.card) := by
    rw [complete_one]
    unfold G
    rw [← Fintype.prod_sum]
    simp [prod_const,Fintype.card_subtype_compl]
  rw [← hG,← show ∑ f, F f = ∑ f : s → Fin N, if f ∘ p = f then ∏ i, x (f i) else 0 from rfl]
  rw [sum_mul_sum,← Fintype.sum_prod_type (fun z => F z.1 * G z.2)]
  unfold fixedSum
  apply Fintype.sum_equiv e
  intro f
  have he : f ∘ Perm.ofSubtype p = f ↔ (fun i : s => f i) ∘ p = (fun i : s => f i) := by
    constructor
    · intro h
      funext i
      have h1 := congrFun h i.val
      rw [Function.comp_apply,Perm.ofSubtype_apply_of_mem p i.property] at h1
      exact h1
    · intro h
      funext i
      rw [Function.comp_apply]
      by_cases hi : i ∈ s
      · rw [Perm.ofSubtype_apply_of_mem p hi]
        exact congrFun h ⟨i,hi⟩
      · rw [Perm.ofSubtype_apply_of_not_mem p hi]
  have hw : weight x f = (∏ i : s, x (f i)) * ∏ i : {i // i ∉ s}, x (f i) := by
    unfold weight
    rw [← Equiv.prod_comp (Equiv.sumCompl (fun i => i ∈ s)),Fintype.prod_sum_type]
    rfl
  change _ = F (fun i : s => f i) * G (fun i : {i // i ∉ s} => f i)
  by_cases h : f ∘ Perm.ofSubtype p = f
  · simp only [if_pos h,F,G,if_pos (he.mp h),hw]
  · simp only [if_neg h,F,if_neg (mt he.mpr h),zero_mul]

theorem sub_perms (x : Fin N → ℚ) (s : Finset (Fin n)) :
    (∑ p : Perm s, ∑ f : s → Fin N, if f ∘ p = f then ∏ i, x (f i) else 0) =
      (s.card.factorial : ℚ) * complete x s.card := by
  let e := (s.orderIsoOfFin rfl).toEquiv
  rw [← all_perms]
  symm
  apply Fintype.sum_equiv e.permCongr
  intro p
  unfold fixedSum
  apply Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (Fin N)))
  intro f
  change _ = if (f ∘ e.symm) ∘ e.permCongr p = f ∘ e.symm then
    ∏ i, x (f (e.symm i)) else 0
  have he : f ∘ p = f ↔ (f ∘ e.symm) ∘ e.permCongr p = f ∘ e.symm := by
    constructor
    · intro h
      funext i
      simpa using congrFun h (e.symm i)
    · intro h
      funext i
      simpa using congrFun h (e i)
  have hw : weight x f = ∏ i, x (f (e.symm i)) := (Equiv.prod_comp e.symm (fun i => x (f i))).symm
  rw [hw]
  exact if_congr he rfl rfl

theorem extend_surj (s : Finset (Fin n)) (p : Perm (Fin n)) (hp : ∀ i ∉ s, p i = i) :
    ∃ q : Perm s, Perm.ofSubtype q = p := by
  have h : ∀ i, p i ∈ s ↔ i ∈ s := by
    intro i
    constructor
    · intro hi
      by_contra h
      exact h ((hp i h) ▸ hi)
    · intro hi
      by_contra h
      have he : p i = i := p.injective (hp (p i) h)
      exact h (he.symm ▸ hi)
  refine ⟨p.subtypePerm h,?_⟩
  ext i
  by_cases hi : i ∈ s
  · rw [Perm.ofSubtype_apply_of_mem _ hi]
    rfl
  · rw [Perm.ofSubtype_apply_of_not_mem _ hi,hp i hi]

theorem restricted_sum (x : Fin N → ℚ) (s : Finset (Fin n)) :
    (∑ p : Perm (Fin n), if ∀ i ∉ s, p i = i then fixedSum x p else 0) =
      (s.card.factorial : ℚ) * complete x s.card * (complete x 1)^(n-s.card) := by
  rw [← sum_filter,← sub_perms,sum_mul]
  symm
  apply sum_bij (fun p _ => Perm.ofSubtype p)
  · intro p _
    exact mem_filter.mpr ⟨mem_univ _,fun _ hi => Perm.ofSubtype_apply_of_not_mem p hi⟩
  · exact fun _ _ _ _ hp => Perm.ofSubtype_injective hp
  · intro p hp
    obtain ⟨q,hq⟩ := extend_surj s p (mem_filter.mp hp).2
    exact ⟨q,mem_univ _,hq⟩
  · exact fun p _ => (fixed_restrict x s p).symm

theorem sieve_sum (x : Fin N → ℚ) :
    (∑ p : derangements (Fin n), fixedSum x p.val) =
      ∑ s : Finset (Fin n), (-1:ℚ)^(n-s.card) *
        ((s.card.factorial : ℚ) * complete x s.card * (complete x 1)^(n-s.card)) := by
  have he : (∑ p : derangements (Fin n), fixedSum x p.val) =
      ∑ p : Perm (Fin n), (if p ∈ derangements (Fin n) then (1:ℚ) else 0) * fixedSum x p := by
    simp_rw [ite_mul,one_mul,zero_mul]
    rw [← sum_filter]
    exact (sum_subtype _ (fun p => by simp) _).symm
  rw [he]
  simp_rw [derangement_sieve,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← restricted_sum,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  split <;> simp

theorem collect (x : Fin N → ℚ) (n : ℕ) :
    (∑ s : Finset (Fin n), (-1:ℚ)^(n-s.card) *
      ((s.card.factorial : ℚ) * complete x s.card * (complete x 1)^(n-s.card))) =
      ∑ k ∈ range (n+1), (-1:ℚ)^(n-k) * (n.descFactorial k : ℚ) *
        (complete x 1)^(n-k) * complete x k := by
  rw [← powerset_univ,sum_powerset,card_univ,Fintype.card_fin]
  refine sum_congr rfl fun k _ => ?_
  have h : ∀ s ∈ powersetCard k (univ : Finset (Fin n)), s.card = k :=
    fun _ hs => (mem_powersetCard.mp hs).2
  rw [sum_congr rfl (fun s hs => by rw [h s hs]) (g := fun _ => (-1:ℚ)^(n-k) *
    ((k.factorial : ℚ) * complete x k * (complete x 1)^(n-k)))]
  rw [sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  ring


open PowerSeries



theorem word_count (f : Fin n → Fin N) (i : Fin N) : (List.ofFn f).count i = count f i := by
  rw [List.ofFn_eq_map,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
  let p := fun j => f j == i
  let w := (List.finRange n).filter p
  have h : w.Nodup := (List.nodup_finRange n).filter _
  have h1 : w.toFinset = univ.filter (fun j => f j = i) := by
    ext j
    simp [w,p]
  change w.length = _
  rw [← List.toFinset_card_of_nodup h,h1]
  rfl

theorem counts_inj (f g : Fin n → Fin N) (hf : Monotone f) (hg : Monotone g)
    (h : ∀ i, count f i = count g i) : f = g := by
  apply List.ofFn_injective
  have hp : (List.ofFn f).Perm (List.ofFn g) :=
    List.perm_iff_count.mpr (fun i => by rw [word_count,word_count,h])
  exact hp.eq_of_pairwise' hf.sortedLE_ofFn.pairwise hg.sortedLE_ofFn.pairwise

theorem counts_surj (a : Fin N → ℕ) (ha : ∑ i, a i = n) :
    ∃ f : Fin n → Fin N, Monotone f ∧ ∀ i, count f i = a i := by
  let l := (List.finRange N).flatMap (fun i => List.replicate (a i) i)
  have hl : l.length = n := by
    unfold l
    rw [List.length_flatMap]
    simp only [List.length_replicate]
    rw [← List.sum_toFinset _ (List.nodup_finRange N),List.toFinset_finRange,ha]
  let f : Fin n → Fin N := fun j => l.get (Fin.cast hl.symm j)
  have h : List.ofFn f = l := by
    apply List.ext_get
    · simp [hl]
    · intro i hi hi'
      simp [f]
  refine ⟨f ∘ Tuple.sort f, Tuple.monotone_sort f,fun i => ?_⟩
  rw [← word_count, ((Tuple.sort f).ofFn_comp_perm f).count_eq,h]
  unfold l
  rw [List.count_flatMap,← List.sum_toFinset _ (List.nodup_finRange N), List.toFinset_finRange]
  simp [List.count_replicate]

def geom (c : ℚ) : PowerSeries ℚ := PowerSeries.mk (fun n => c^n)

theorem complete_product (x : Fin N → ℚ) :
    completeSeries x = ∏ i, geom (x i) := by
  ext n
  rw [completeSeries,coeff_mk,coeff_prod,complete,← sum_filter]
  apply sum_bij (fun f _ => Finsupp.equivFunOnFinite.symm (count f))
  · intro f _
    exact mem_finsuppAntidiag.mpr ⟨count_sum f,subset_univ _⟩
  · intro f hf g hg he
    exact counts_inj f g (mem_filter.mp hf).2 (mem_filter.mp hg).2
      (fun i => congrArg (fun a => a i) he)
  · intro a ha
    obtain ⟨f,hf,he⟩ := counts_surj a (mem_finsuppAntidiag.mp ha).1
    exact ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩,Finsupp.ext he⟩
  · intro f _
    change weight x f = _
    rw [weight_eq]
    simp [geom,coeff_mk]

theorem geom_inv (c : ℚ) : (1 - C c * X) * geom c = 1 := by
  ext n
  rw [sub_mul,one_mul,mul_assoc, mul_comm X, map_sub, coeff_C_mul]
  cases n with
  | zero => simp [geom,coeff_mk]
  | succ n =>
    rw [← pow_one (X : PowerSeries ℚ),coeff_mul_X_pow]
    simp [geom,coeff_mk,pow_succ']
    
theorem diff_mul (f g : PowerSeries ℚ) :
    derivative ℚ (f*g) = derivative ℚ f * g + f * derivative ℚ g := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

theorem geom_deriv (c : ℚ) :
    derivative ℚ (geom c) = geom c * (C c * geom c) := by
  have h := congrArg (derivative ℚ) (geom_inv c)
  rw [diff_mul,map_sub,derivative_one,diff_mul,derivative_C,derivative_X,
    zero_mul,mul_one,zero_add,zero_sub,neg_mul] at h
  have he : (1 - C c * X) * derivative ℚ (geom c) = C c * geom c := by
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg,add_comm]; exact h)
  calc
    derivative ℚ (geom c) = (geom c * (1 - C c * X)) * derivative ℚ (geom c) := by
      rw [mul_comm (geom c),geom_inv,one_mul]
    _ = _ := by rw [mul_assoc,he]

theorem complete_deriv (x : Fin N → ℚ) :
    derivative ℚ (completeSeries x) = completeSeries x * ∑ i, C (x i) * geom (x i) := by
  rw [complete_product]
  generalize (univ : Finset (Fin N)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,diff_mul,geom_deriv,ih]
    ring

theorem formalExp_deriv {g : PowerSeries ℚ} (hg : constantCoeff g = 0) :
    derivative ℚ (formalExp g) = formalExp g * derivative ℚ g := by
  unfold formalExp
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hg),derivative_exp]

theorem formalExp_const {g : PowerSeries ℚ} (hg : constantCoeff g = 0) :
    constantCoeff (formalExp g) = 1 := by
  have h := constantCoeff_subst_eq_zero hg (PowerSeries.exp ℚ - 1) (by simp)
  have h1 : subst g (1:PowerSeries ℚ) = 1 := by
    rw [← map_one (C : ℚ →+* PowerSeries ℚ),subst_C,map_one]
    exact (map_one (MvPowerSeries.C : ℚ →+* PowerSeries ℚ)).symm
  rw [subst_sub (HasSubst.of_constantCoeff_zero' hg),h1, map_sub, map_one] at h
  exact sub_eq_zero.mp h

theorem ode_unique {a b d : PowerSeries ℚ} (ha : derivative ℚ a = a * d)
    (hb : derivative ℚ b = b * d) (hc : constantCoeff a = constantCoeff b) : a = b := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using hc
    | succ n =>
      apply mul_right_cancel₀ (show (n:ℚ)+1 ≠ 0 by positivity)
      rw [← coeff_derivative,← coeff_derivative,ha,hb,coeff_mul,coeff_mul]
      apply sum_congr rfl
      intro ij hij
      rw [ih ij.1 (by have h := mem_antidiagonal.mp hij; omega)]


theorem power_deriv (x : Fin N → ℚ) :
    derivative ℚ (powerExponent x) = (∑ i, C (x i) * geom (x i)) - C (complete x 1) := by
  ext n
  rw [coeff_derivative,powerExponent,coeff_mk,map_sub,map_sum,coeff_C,complete_one]
  simp_rw [coeff_C_mul,geom,coeff_mk]
  cases n with
  | zero => simp
  | succ n =>
    rw [if_pos (by omega),if_neg (by omega),sub_zero,Nat.cast_add_one,div_mul_cancel₀ _ (by positivity)]
    simp [pow_succ']

theorem rescale_deriv (a : ℚ) :
    derivative ℚ (rescale a (PowerSeries.exp ℚ)) = rescale a (PowerSeries.exp ℚ) * C a := by
  ext n
  rw [coeff_derivative,mul_comm _ (C a),coeff_C_mul,coeff_rescale,coeff_rescale,coeff_exp,coeff_exp]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ,Algebra.algebraMap_self,RingHom.id_apply]
  have h : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem exponential_identity (x : Fin N → ℚ) :
    rescale (-complete x 1) (PowerSeries.exp ℚ) * completeSeries x = formalExp (powerExponent x) := by
  have h : constantCoeff (powerExponent x) = 0 := by simp [powerExponent]
  apply ode_unique (d := derivative ℚ (powerExponent x))
  · rw [diff_mul,rescale_deriv,complete_deriv,power_deriv,map_neg]
    ring
  · exact formalExp_deriv h
  · rw [formalExp_const h, map_mul,← coeff_zero_eq_constantCoeff,
      coeff_rescale,coeff_exp,completeSeries,coeff_mk]
    simp [complete, Monotone]

theorem degree_formula (x : Fin N → ℚ) (hx : Function.Injective x) (n : ℕ) :
    (∑ a ∈ shapes n N, d a * schur x a) =
      ∑ k ∈ Finset.range (n+1), (-1:ℚ)^(n-k) * (n.descFactorial k : ℚ) *
        (complete x 1)^(n-k) * complete x k := by
  rw [char_sum x hx,sieve_sum,collect]

theorem generating_series (x : Fin N → ℚ) (hx : Function.Injective x) :
    charSeries x = rescale (-complete x 1) (PowerSeries.exp ℚ) * completeSeries x := by
  ext n
  rw [charSeries,coeff_mk,degree_formula x hx,mul_comm,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      coeff i (completeSeries x) * coeff j (rescale (-complete x 1) (PowerSeries.exp ℚ))) n,
    sum_div]
  refine sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [coeff_rescale,coeff_exp,completeSeries,coeff_mk]
  rw [show (-complete x 1)^(n-k) = (-1:ℚ)^(n-k) * (complete x 1)^(n-k) by
    rw [← mul_pow]; simp]
  have he := congrArg (fun a : ℕ => (a:ℚ)) (Nat.factorial_mul_descFactorial hk')
  simp only [Nat.cast_mul] at he
  have hp : (n.factorial:ℚ) ≠ 0 := by positivity
  have hp' : ((n-k).factorial:ℚ) ≠ 0 := by positivity
  simp only [Algebra.algebraMap_self,RingHom.id_apply]
  field_simp
  linear_combination (complete x 1)^(n-k) * complete x k * he

theorem main' :
    (∀ (n N : ℕ), n ≤ N → ∀ (x : Fin N → ℚ), Function.Injective x →
      (∑ a ∈ shapes n N, d a * schur x a) =
        ∑ k ∈ Finset.range (n+1), (-1:ℚ)^(n-k) * (n.descFactorial k : ℚ) *
          (complete x 1)^(n-k) * complete x k) ∧
    (∀ (N : ℕ) (x : Fin N → ℚ), Function.Injective x →
      charSeries x = PowerSeries.rescale (-complete x 1) (PowerSeries.exp ℚ) * completeSeries x ∧
      charSeries x = formalExp (powerExponent x)) := by
  constructor
  · exact fun n N _ x hx => degree_formula x hx n
  · intro N x hx
    have h := generating_series x hx
    exact ⟨h,h.trans (exponential_identity x)⟩

end OMA.P_mo_127043_c2

theorem OMA.solution : type_of% @OMA.S_mo_127043_c2.main := OMA.P_mo_127043_c2.main'

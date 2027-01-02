import OMAStatements.S_mo_353368_c2

open OMA.S_mo_353368_c2 Finset
open scoped Classical
noncomputable section

variable {A : Type} [Fintype A] {F : Fusion A} {X : A}

private lemma assocPath {a b c y z : A} (hab : F.N a b z = 1) (hzy : F.N z c y = 1) :
    ∃ t, F.N b c t = 1 ∧ F.N a t y = 1 := by
  have hp : 0 < ∑ t, F.N a b t * F.N t c y :=
    sum_pos' (by intro t _;exact Nat.zero_le _) ⟨z,mem_univ _,by rw [hab,hzy];decide⟩
  rw [F.assoc] at hp
  obtain ⟨t,_,ht⟩ := (sum_pos_iff_of_nonneg (fun t _ => Nat.zero_le _)).mp hp
  have h₁ : F.N b c t ≠ 0 := by intro h;simp [h] at ht
  have h₂ : F.N a t y ≠ 0 := by intro h;simp [h] at ht
  exact ⟨t,by have := F.thin b c t;omega,by have := F.thin a t y;omega⟩

private def edge (F : Fusion A) (X : A) : Bool × A → Bool × A → ℕ
  | (false,a),(true,b) => F.N X a b
  | (true,b),(false,a) => F.N X a b
  | _,_ => 0

private def wt (F : Fusion A) (v : Bool × A) := F.dim v.2

private lemma symmetric (F : Fusion A) (X : A) (u v : Bool × A) : edge F X u v = edge F X v u := by
  rcases u with ⟨_|_,a⟩ <;> rcases v with ⟨_|_,b⟩ <;> rfl

private lemma flipSide {u v : Bool × A} (h : edge F X u v = 1) : v.1 = !u.1 := by
  rcases u with ⟨_|_,a⟩ <;> rcases v with ⟨_|_,b⟩ <;> simp_all [edge]

private lemma simpleEdge (F : Fusion A) (X : A) (u v : Bool × A) : edge F X u v ≤ 1 := by
  rcases u with ⟨_|_,a⟩ <;> rcases v with ⟨_|_,b⟩ <;> simp [edge,F.thin]

private lemma eigen (F : Fusion A) (X : A) (v : Bool × A) :
    F.dim X * wt F v = ∑ u, (edge F X v u : ℝ) * wt F u := by
  rw [← univ_product_univ,sum_product,Fintype.univ_bool,sum_pair (by decide)]
  rcases v with ⟨_|_,a⟩
  · simpa [edge,wt] using F.fp X a
  · simp only [edge,wt,Nat.cast_zero,zero_mul,sum_const_zero,zero_add]
    rw [← F.star X,F.fp]
    exact sum_congr rfl fun b _ => by rw [F.recip X b a]

private lemma nonunit (hX : 1 < F.dim X) : ∃ a, a ≠ F.e ∧ F.N (F.dual X) X a = 1 := by
  by_contra! h
  have hs : F.N (F.dual X) X F.e = 1 := by
    rw [← F.recip]
    exact (F.unitR X X).mpr rfl
  have hp := F.fp (F.dual X) X
  rw [F.star,sum_eq_single F.e,hs,Nat.cast_one,F.norm,one_mul] at hp
  · nlinarith
  · intro a _ ha
    have hn := h a ha
    have ht := F.thin (F.dual X) X a
    rw [show F.N (F.dual X) X a = 0 by omega,Nat.cast_zero,zero_mul]
  · simp

private lemma spanLeft (hX : 1 < F.dim X) (V : Bool × A → Prop)
    (he : V (false,F.e))
    (hc : ∀ u v, V u → edge F X u v = 1 → V v) (a : A) : V (false,a) := by
  let S : Set A := {y | ∀ z w, F.N y z w = 1 → (V (false,z) ↔ V (false,w))}
  have hu : F.e ∈ S := by
    intro z w h
    rw [(F.unitL z w).mp h]
  have hd : ∀ y ∈ S, F.dual y ∈ S := by
    intro y hy z w h
    exact (hy w z (by rwa [F.recip])).symm
  have hm : ∀ y ∈ S, ∀ z ∈ S, ∀ t, F.N y z t = 1 → t ∈ S := by
    intro y hy z hz t ht l r h
    obtain ⟨u,h₁,h₂⟩ := assocPath ht h
    exact (hz l u h₁).trans (hy u r h₂)
  obtain ⟨y,hy,hxy⟩ := nonunit hX
  have hmem : y ∈ S := by
    intro z w h
    obtain ⟨u,h₁,h₂⟩ := assocPath hxy h
    rw [← F.recip] at h₂
    exact ⟨fun hz => hc (true,u) _ (hc _ _ hz h₁) h₂,
      fun hw => hc (true,u) _ (hc _ _ hw h₂) h₁⟩
  rcases F.simple S hu hd hm with h|h
  · exact (hy (h _ hmem)).elim
  exact ((h a) F.e a ((F.unitR a a).mpr rfl)).mp he

private def walks (F : Fusion A) (X : A) (v : Bool × A) (n : ℕ) :=
  ∃ p : ℕ → Bool × A, p 0 = (false,F.e) ∧ p n = v ∧
    ∀ i, i < n → edge F X (p i) (p (i+1)) = 1

private lemma reach (hX : 1 < F.dim X) : ∃ n, walks F X (true,F.e) n := by
  let V := fun v => ∃ n, walks F X v n
  have he : V (false,F.e) := ⟨0,fun _ => (false,F.e),rfl,rfl,by intro i hi;omega⟩
  have hc : ∀ u v, V u → edge F X u v = 1 → V v := by
    rintro u v ⟨n,p,hp,he,h⟩ hv
    refine ⟨n+1,(fun i => if i ≤ n then p i else v),by simp [hp],by simp,?_⟩
    intro i hi
    simp only [if_pos (show i ≤ n by omega)]
    by_cases h' : i = n
    · subst i
      simpa [he] using hv
    · rw [if_pos (by omega)]
      exact h i (by omega)
  refine hc (false,F.dual X) _ (spanLeft hX V he hc _) ?_
  change F.N X (F.dual X) F.e = 1
  rw [F.recip]
  exact (F.unitR _ _).mpr rfl

private structure Path (F : Fusion A) (X : A) (p : ℕ → Bool × A) (n : ℕ) : Prop where
  start : p 0 = (false,F.e)
  finish : p n = (true,F.e)
  step : ∀ i, i < n → edge F X (p i) (p (i+1)) = 1
  inj : ∀ i j, i < j → j ≤ n → p i ≠ p j

private lemma shortest (hX : 1 < F.dim X) : ∃ n p, Path F X p n := by
  have hex := reach hX
  obtain ⟨p,hp,he,h⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex,p,hp,he,h,?_⟩
  intro i j hij hj heq
  let q := fun k => if k < i then p k else p (k + (j-i))
  apply Nat.find_min hex (show Nat.find hex - (j-i) < Nat.find hex by omega)
  refine ⟨q,?_,?_,?_⟩
  · unfold q
    split
    · exact hp
    · rw [show 0 + (j-i) = j by omega,← heq,show i = 0 by omega,hp]
  · simp only [q,if_neg (show ¬ Nat.find hex - (j-i) < i by omega),
      Nat.sub_add_cancel (show j-i ≤ Nat.find hex by omega),he]
  · intro k hk
    by_cases hki : k+1 < i
    · simp only [q,if_pos hki,if_pos (show k < i by omega)]
      exact h k (by omega)
    by_cases hki' : k < i
    · have : k+1 = i := by omega
      simp only [q,if_pos hki',if_neg hki,show k+1+(j-i) = j by omega,← heq]
      rw [← this]
      exact h k (by omega)
    · simp only [q,if_neg hki',if_neg hki,show k+1+(j-i) = k+(j-i)+1 by omega]
      exact h _ (by omega)

variable {n : ℕ} {p : ℕ → Bool × A}

private lemma parity (h : Path F X p n) (i : ℕ) (hi : i ≤ n) :
    ((p i).1 = false ↔ i%2 = 0) := by
  induction i with
  | zero => simp [h.start]
  | succ i ih =>
    have ih' := ih (by omega)
    rw [flipSide (h.step i hi)]
    cases hh : (p i).1 <;> simp [hh] at ih' ⊢ <;> omega

private lemma lengthOdd (h : Path F X p n) : n % 2 = 1 := by
  have hh := parity h n le_rfl
  simp [h.finish] at hh
  omega

private lemma wtPos (F : Fusion A) (v : Bool × A) : 0 < wt F v := F.pos v.2

private lemma weight_subset (F : Fusion A) (X : A) (v : Bool × A) (S : Finset (Bool × A))
    (hs : ∀ u ∈ S, edge F X v u = 1) :
    (∑ u ∈ S, wt F u) ≤ F.dim X * wt F v := by
  rw [eigen]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ S) ?_)
  · exact sum_congr rfl fun u hu => by rw [hs u hu,Nat.cast_one,one_mul]
  · intro u _ _
    exact mul_nonneg (Nat.cast_nonneg _) (wtPos F u).le

private lemma weight_exact (F : Fusion A) (X : A) (v : Bool × A) (S : Finset (Bool × A))
    (hs : ∀ u, edge F X v u = 1 ↔ u ∈ S) :
    F.dim X * wt F v = ∑ u ∈ S, wt F u := by
  rw [eigen,← sum_subset (subset_univ S)]
  · exact sum_congr rfl fun u hu => by rw [(hs u).mpr hu,Nat.cast_one,one_mul]
  · intro u _ hu
    have := (hs u).not.mpr hu
    have := simpleEdge F X v u
    rw [show edge F X v u = 0 by omega,Nat.cast_zero,zero_mul]

private lemma neighborComp (hX : F.dim X < 2) {v w : Bool × A} (h : edge F X v w = 1) :
    wt F v < 2 * wt F w := by
  have h' := weight_subset F X w {v} (by
    intro u hu
    rw [mem_singleton] at hu
    rw [hu,symmetric,h])
  rw [sum_singleton] at h'
  exact h'.trans_lt (mul_lt_mul_of_pos_right hX (wtPos F w))

private lemma noThird (hX : F.dim X < 2) {v a b : Bool × A}
    (ha : edge F X v a = 1) (hb : edge F X v b = 1) (hne : a ≠ b)
    (hw : wt F v ≤ wt F b) (u : Bool × A) :
    edge F X v u = 1 ↔ u ∈ ({a,b} : Finset _) := by
  simp only [mem_insert,mem_singleton]
  refine ⟨fun hu => ?_,?_⟩
  · by_contra! hn
    have hs := weight_subset F X v {u,a,b} (by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> assumption)
    rw [sum_insert (by simp [hn.1,hn.2]),sum_pair hne] at hs
    have ht := mul_lt_mul_of_pos_right hX (wtPos F v)
    linarith [neighborComp hX ha,neighborComp hX hu]
  · rintro (rfl|rfl) <;> assumption

private def Concave (n : ℕ) (r : ℕ → ℝ) :=
  ∀ i, i+2 ≤ n → r i + r (i+2) < 2*r (i+1)

private lemma concavePath (h : Path F X p n) (hX : F.dim X < 2) :
    Concave n (fun i => wt F (p i)) := by
  intro i hi
  have hne := h.inj i (i+2) (by omega) hi
  have hs := weight_subset F X (p (i+1)) {p i,p (i+2)} (by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · rw [symmetric]
      exact h.step _ (by omega)
    · exact h.step _ (by omega))
  rw [sum_pair hne] at hs
  exact hs.trans_lt (mul_lt_mul_of_pos_right hX (wtPos F _))

private lemma concaveRev {r : ℕ → ℝ} (h : Concave n r) : Concave n (fun i => r (n-i)) := by
  intro i hi
  have hh := h (n-(i+2)) (by omega)
  rw [show n-(i+2)+2 = n-i by omega,show n-(i+2)+1 = n-(i+1) by omega,add_comm] at hh
  exact hh

private lemma noFall {r : ℕ → ℝ} (h : Concave n r) {i j : ℕ}
    (hij : i < j) (hj : j ≤ n) (he : r i = r j) : r i ≤ r (i+1) := by
  by_contra! hn
  have h₀ : ∀ k, i ≤ k → k < n → r (k+1) < r k ∧ r (k+1) < r i := by
    intro k hk
    induction k,hk using Nat.le_induction with
    | base => exact fun _ => ⟨hn,hn⟩
    | succ k hk ih =>
      intro hh
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      have h₃ := h k hh
      constructor <;> linarith
  have h' := (h₀ (j-1) (by omega) (by omega)).2
  rw [show j-1+1 = j by omega,he] at h'
  exact (lt_irrefl _ h')

private lemma strictRise {r : ℕ → ℝ} (h : Concave n r) {i j : ℕ}
    (hij : i+1 < j) (hj : j ≤ n) (he : r i = r j) : r i < r (i+1) := by
  have hle := noFall h (by omega : i < j) hj he
  by_contra! hn
  have hl := noFall h hij hj ((le_antisymm hn hle).trans he)
  linarith [h i (by omega)]

private lemma hasTwo (h : Path F X p n) (hX : F.dim X < 2) {i : ℕ}
    (hi : i+2 ≤ n)
    (hw : wt F (p (i+1)) ≤ wt F (p (i+2)) ∨ wt F (p (i+1)) ≤ wt F (p i)) (u : Bool × A) :
    edge F X (p (i+1)) u = 1 ↔ u ∈ ({p i,p (i+2)} : Finset _) := by
  have hne := h.inj i (i+2) (by omega) hi
  have h₁ : edge F X (p (i+1)) (p i) = 1 := by rw [symmetric];exact h.step _ (by omega)
  have h₂ : edge F X (p (i+1)) (p (i+2)) = 1 := h.step _ (by omega)
  rcases hw with hw|hw
  · exact noThird hX h₁ h₂ hne hw u
  · rw [Finset.pair_comm]
    exact noThird hX h₂ h₁ hne.symm hw u

private lemma hasTwoWt (h : Path F X p n) (hX : F.dim X < 2) {i : ℕ}
    (hi : i+2 ≤ n)
    (hw : wt F (p (i+1)) ≤ wt F (p (i+2)) ∨ wt F (p (i+1)) ≤ wt F (p i)) :
    F.dim X * wt F (p (i+1)) = wt F (p i) + wt F (p (i+2)) := by
  rw [weight_exact F X _ _ (hasTwo h hX hi hw),sum_pair (h.inj i _ (by omega) hi)]

private lemma startAdj (h : Path F X p n) (hn : 1 ≤ n) : p 1 = (true,X) := by
  have ht := h.step 0 hn
  rw [h.start] at ht
  change edge F X (false,F.e) (p 1) = 1 at ht
  cases h' : p 1 with
  | mk t a =>
    rw [h'] at ht
    cases t
    · simp [edge] at ht
    · rw [(F.unitR _ _).mp ht]

private lemma finishAdj (h : Path F X p n) (hn : 1 ≤ n) : p (n-1) = (false,F.dual X) := by
  have ht := h.step (n-1) (by omega)
  rw [show n-1+1 = n by omega,h.finish] at ht
  cases h' : p (n-1) with
  | mk t a =>
    rw [h'] at ht
    cases t
    · change F.N X a F.e = 1 at ht
      rw [F.recip] at ht
      rw [(F.unitR _ _).mp ht]
    · simp [edge] at ht

private lemma mirror (h : Path F X p n) (hX : F.dim X < 2) (i : ℕ) (hi : 2*i < n) :
    wt F (p i) = wt F (p (n-i)) ∧ wt F (p (i+1)) = wt F (p (n-(i+1))) := by
  induction i with
  | zero =>
    simp [h.start,h.finish,startAdj h (by omega),finishAdj h (by omega),wt,F.star]
  | succ i ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    have co := concavePath h hX
    have hw := noFall co (by omega : i+1 < n-(i+1)) (by omega) hb
    have h' : wt F (p (n-(i+1))) = wt F (p (n-(n-(i+1)))) := by
      rw [show n-(n-(i+1)) = i+1 by omega,hb]
    have hv := noFall (concaveRev co) (by omega : i+1 < n-(i+1)) (by omega) h'
    have ha' := hasTwoWt h hX (i:=i) (by omega) (.inl hw)
    have hb' := hasTwoWt h hX (i:=n-(i+2)) (by omega) (.inr (by
      rw [show n-(i+2)+1 = n-(i+1) by omega]
      exact hv))
    rw [show n-(i+2)+1 = n-(i+1) by omega,show n-(i+2)+2 = n-i by omega] at hb'
    rw [ha,hb] at ha'
    exact ⟨hb,by linarith⟩

private lemma long (h : Path F X p n) (hX : 1 < F.dim X) : 1 < n := by
  have odd := lengthOdd h
  by_contra hn
  have he := startAdj h (by omega)
  rw [show 1 = n by omega,h.finish] at he
  have he' := congrArg Prod.snd he
  change F.e = X at he'
  rw [← he',F.norm] at hX
  exact (lt_irrefl _ hX)

private lemma symmetryWt (h : Path F X p n) (hX : F.dim X < 2) (i : ℕ) (hi : i ≤ n) :
    wt F (p i) = wt F (p (n-i)) := by
  by_cases h' : 2*i < n
  · exact (mirror h hX i h').1
  · have ho := lengthOdd h
    have hh := (mirror h hX (n-i) (by omega)).1
    rw [show n-(n-i) = i by omega] at hh
    exact hh.symm

private lemma interior (h : Path F X p n) (hX : F.dim X < 2)
    {i : ℕ} (hi : i+2 ≤ n) (u : Bool × A) :
    edge F X (p (i+1)) u = 1 ↔ u ∈ ({p i,p (i+2)} : Finset _) := by
  apply hasTwo h hX hi
  have ho := lengthOdd h
  by_cases h' : 2*(i+1) < n
  · exact Or.inl (noFall (concavePath h hX) (by omega : i+1 < n-(i+1)) (by omega)
      (symmetryWt h hX (i+1) (by omega)))
  · have h₀ := symmetryWt h hX (i+1) (by omega)
    have h₁ := noFall (concaveRev (concavePath h hX)) (by omega : n-(i+1) < i+1) (by omega)
      (by rw [show n-(n-(i+1)) = i+1 by omega,h₀])
    rw [show n-(n-(i+1)) = i+1 by omega,show n-(n-(i+1)+1) = i by omega] at h₁
    exact Or.inr h₁

private lemma covered (h : Path F X p n) (hX : 1 < F.dim X) (hX' : F.dim X < 2) (a : A) :
    ∃ i, i ≤ n ∧ p i = (false,a) := by
  have hn := long h hX
  let V := fun u => ∃ i, i ≤ n ∧ p i = u
  refine spanLeft hX V ⟨0,by omega,h.start⟩ ?_ a
  rintro u v ⟨i,hi,rfl⟩ he
  by_cases hz : i = 0
  · refine ⟨1,by omega,?_⟩
    rw [hz,h.start] at he
    rw [startAdj h (by omega)]
    rcases v with ⟨_|_,b⟩
    · simp [edge] at he
    · exact Prod.ext rfl ((F.unitR X b).mp he)
  by_cases hl : i = n
  · refine ⟨n-1,by omega,?_⟩
    rw [hl,h.finish] at he
    rw [finishAdj h (by omega)]
    rcases v with ⟨_|_,b⟩
    · change F.N X b F.e = 1 at he
      rw [F.recip] at he
      exact Prod.ext rfl ((F.unitR _ _).mp he)
    · simp [edge] at he
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
  have hm := (interior h hX' (i:=j) (by omega) v).mp he
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl
  · exact ⟨j,by omega,rfl⟩
  · exact ⟨j+2,by omega,rfl⟩

private lemma increasing (h : Path F X p n) (hX : F.dim X < 2) {i j : ℕ}
    (hij : i < j) (hj : 2*j < n) : wt F (p i) < wt F (p j) := by
  induction j,hij using Nat.le_induction with
  | base =>
    exact strictRise (concavePath h hX) (by omega : i+1 < n-i) (by omega)
      (symmetryWt h hX i (by omega))
  | succ j hij ih =>
    exact lt_trans (ih (by omega)) (strictRise (concavePath h hX)
      (by omega : j+1 < n-j) (by omega) (symmetryWt h hX j (by omega)))

private lemma halfInjective (h : Path F X p n) (hX : F.dim X < 2) {i j : ℕ}
    (hi : 2*i < n) (hj : 2*j < n) (he : wt F (p i) = wt F (p j)) : i = j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact ((increasing h hX lt hj).ne he).elim
  · exact eq
  · exact ((increasing h hX gt hi).ne he.symm).elim

private lemma folded (h : Path F X p n) (hX : F.dim X < 2) (i : ℕ) (hi : i ≤ n) :
    wt F (p i) = wt F (p (min i (n-i))) := by
  rcases le_total i (n-i) with h'|h'
  · rw [min_eq_left h']
  · rw [min_eq_right h',symmetryWt h hX i hi]

private lemma dimUnique (h : Path F X p n) (hX : 1 < F.dim X) (hX' : F.dim X < 2) :
    Function.Injective F.dim := by
  intro a b hab
  obtain ⟨i,hi,he⟩ := covered h hX hX' a
  obtain ⟨j,hj,hf⟩ := covered h hX hX' b
  have hi' := (parity h i hi).mp (by rw [he])
  have hj' := (parity h j hj).mp (by rw [hf])
  have ho := lengthOdd h
  have hd : wt F (p i) = wt F (p j) := by rw [he,hf];exact hab
  rw [folded h hX' i hi,folded h hX' j hj] at hd
  have hh := halfInjective h hX' (by omega) (by omega) hd
  have heq : i = j := by omega
  rw [heq,hf] at he
  exact (congrArg Prod.snd he).symm

variable {m : ℕ}

private def toRing (p : ℕ → Bool × A) (k : ℕ) := (p k).2

private lemma labels (h : Path F X p (2*m+1)) (hX : 1 < F.dim X) (hX' : F.dim X < 2) :
    Function.Bijective (fun i : Fin (m+1) => toRing p i.val) := by
  constructor
  · intro i j hij
    apply Fin.ext
    apply halfInjective h hX' (by omega) (by omega)
    exact congrArg F.dim hij
  · intro a
    obtain ⟨i,hi,he⟩ := covered h hX hX' a
    refine ⟨⟨min i (2*m+1-i),by omega⟩,?_⟩
    apply dimUnique h hX hX'
    have ht := folded h hX' i hi
    rw [he] at ht
    exact ht.symm

private lemma selfDual (h : Path F X p n) (hX : 1 < F.dim X) (hX' : F.dim X < 2)
    (a : A) : F.dual a = a := dimUnique h hX hX' (F.star _)

private lemma edgeForget (h : Path F X p n) (hX : 1 < F.dim X) (hX' : F.dim X < 2)
    {u v : Bool × A} (he : edge F X u v = 1) : F.N X u.2 v.2 = 1 := by
  rcases u with ⟨_|_,a⟩ <;> rcases v with ⟨_|_,b⟩ <;> simp only [edge] at he ⊢
  · contradiction
  · exact he
  · rw [F.recip,selfDual h hX hX']
    exact he
  · contradiction

private lemma rowNeighbors (h : Path F X p (2*m+1)) (hX : 1 < F.dim X) (hX' : F.dim X < 2)
    {i : ℕ} (hi : i < m) (a : A) :
    F.N X (toRing p (i+1)) a = 1 ↔ a = toRing p i ∨ a = toRing p (min (i+2) m) := by
  have hfold : toRing p (min (i+2) m) = toRing p (i+2) := by
    by_cases hle : i+2 ≤ m
    · rw [min_eq_left hle]
    · rw [min_eq_right (by omega)]
      apply dimUnique h hX hX'
      have hw := symmetryWt h hX' m (by omega)
      rw [show 2*m+1-m = i+2 by omega] at hw
      exact hw
  rw [hfold]
  constructor
  · intro he
    have hu : edge F X (p (i+1)) (!(p (i+1)).1,a) = 1 := by
      unfold toRing at he
      cases hp : p (i+1) with
      | mk t b =>
        rw [hp] at he
        cases t
        · exact he
        · change F.N X a b = 1
          rw [F.recip,selfDual h hX hX']
          exact he
    have hh := (interior h hX' (i:=i) (by omega) _).mp hu
    simp only [mem_insert,mem_singleton] at hh
    exact hh.imp (congrArg Prod.snd) (congrArg Prod.snd)
  · rintro (rfl|rfl)
    · exact edgeForget h hX hX' (by rw [symmetric];exact h.step i (by omega))
    · exact edgeForget h hX hX' (h.step (i+1) (by omega))

private lemma label_ne (h : Path F X p (2*m+1)) (hX : F.dim X < 2)
    {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) (hne : i ≠ j) : toRing p i ≠ toRing p j := by
  intro h'
  exact hne (halfInjective h hX (i:=i) (j:=j) (by omega) (by omega) (congrArg F.dim h'))

private lemma fusionStep (h : Path F X p (2*m+1)) (hX : 1 < F.dim X) (hX' : F.dim X < 2)
    {i : ℕ} (hi : i ≤ m) (f : A → ℕ) :
    (∑ a, F.N X (toRing p i) a * f a) =
      f (toRing p (min (i+1) m)) + if i = 0 then 0 else f (toRing p (i-1)) := by
  cases i with
  | zero =>
    have hm := long h hX
    have he : toRing p 0 = F.e := by rw [toRing,h.start]
    have he' : toRing p 1 = X := by rw [toRing,startAdj h (by omega)]
    rw [he,min_eq_left (by omega),he',if_pos rfl,add_zero,sum_eq_single X]
    · rw [(F.unitR X X).mpr rfl,one_mul]
    · intro b _ hb
      have := (F.unitR X b).not.mpr (Ne.symm hb)
      have := F.thin X F.e b
      rw [show F.N X F.e b = 0 by omega,zero_mul]
    · simp
  | succ i =>
    let u := toRing p i
    let v := toRing p (min (i+2) m)
    have hne : v ≠ u := label_ne h hX' (by omega) (by omega) (by omega)
    have hv : F.N X (toRing p (i+1)) v = 1 :=
      (rowNeighbors h hX hX' hi v).mpr (.inr rfl)
    have hu : F.N X (toRing p (i+1)) u = 1 :=
      (rowNeighbors h hX hX' hi u).mpr (.inl rfl)
    rw [if_neg (by omega),← sum_subset (subset_univ ({v,u} : Finset A)),sum_pair hne,
      hv,hu,one_mul,one_mul]
    · rfl
    intro b _ hb
    simp only [mem_insert,mem_singleton] at hb
    have hn : F.N X (toRing p (i+1)) b ≠ 1 := by
      intro hn
      exact hb ((rowNeighbors h hX hX' hi b).mp hn).symm
    have := F.thin X (toRing p (i+1)) b
    rw [show F.N X (toRing p (i+1)) b = 0 by omega,zero_mul]

private lemma structureRec (h : Path F X p (2*m+1)) (hX : 1 < F.dim X) (hX' : F.dim X < 2)
    {i j : ℕ} (hi : i < m) (hj : j ≤ m) (y : A) :
    F.N (toRing p (i+1)) y (toRing p j) +
      (if i = 0 then 0 else F.N (toRing p (i-1)) y (toRing p j)) =
    F.N (toRing p i) y (toRing p (min (j+1) m)) +
      (if j = 0 then 0 else F.N (toRing p i) y (toRing p (j-1))) := by
  have he := F.assoc X (toRing p i) y (toRing p j)
  have hr : (∑ z, F.N (toRing p i) y z * F.N X z (toRing p j)) =
      ∑ z, F.N X (toRing p j) z * F.N (toRing p i) y z := by
    apply sum_congr rfl
    intro z _
    rw [F.recip X,selfDual h hX hX',mul_comm]
  rw [hr,fusionStep h hX hX' hi.le (fun z => F.N z y (toRing p j)),
    fusionStep h hX hX' hj (F.N (toRing p i) y),min_eq_left hi] at he
  exact he

private def rule (m a b c : ℤ) : ℕ :=
  if (a+b+c) % 2 = 0 then
    if a ≤ b+c ∧ b ≤ a+c ∧ c ≤ a+b then 1 else 0
  else if 2*m+1 ≤ a+b+c then 1 else 0

private lemma ruleRec (m a b c : ℤ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    rule m (a+1) b c + rule m (a-1) b c = rule m a b (c+1) + rule m a b (c-1) := by
  unfold rule
  by_cases h : (a+b+c)%2 = 0
  · rw [if_neg (show (a+1+b+c)%2 ≠ 0 by omega),if_neg (show (a-1+b+c)%2 ≠ 0 by omega),
        if_neg (show (a+b+(c+1))%2 ≠ 0 by omega),if_neg (show (a+b+(c-1))%2 ≠ 0 by omega)]
    rw [show a+1+b+c = a+b+(c+1) by omega,show a-1+b+c = a+b+(c-1) by omega]
  · rw [if_pos (show (a+1+b+c)%2 = 0 by omega),if_pos (show (a-1+b+c)%2 = 0 by omega),
        if_pos (show (a+b+(c+1))%2 = 0 by omega),if_pos (show (a+b+(c-1))%2 = 0 by omega)]
    split_ifs <;> omega

private lemma ruleOf (m a b c : ℕ) : rule m a b c = evenTable m a b c := by
  unfold rule evenTable
  split_ifs <;> omega

private lemma ruleUp (m a b c : ℕ) (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) :
    rule m a b ((c:ℤ)+1) = evenTable m a b (min (c+1) m) := by
  by_cases h : c < m
  · rw [min_eq_left h,← ruleOf,Nat.cast_add,Nat.cast_one]
  · have he : c = m := by omega
    subst c
    rw [min_eq_right (by omega)]
    unfold rule evenTable
    split_ifs <;> omega

private lemma ruleDown (m a b c : ℕ) (hb : b ≤ m) (hc : c ≤ m) :
    rule m ((a:ℤ)-1) b c = if a = 0 then 0 else evenTable m (a-1) b c := by
  by_cases h : a = 0
  · rw [if_pos h]
    unfold rule
    split_ifs <;> omega
  · rw [if_neg h,← ruleOf,Nat.cast_sub (by omega),Nat.cast_one]

private lemma ruleSwap (m a b c : ℤ) : rule m a b c = rule m c b a := by
  unfold rule
  rw [show a+b+c = c+b+a by omega]
  split_ifs <;> omega

private lemma evenRec (m a b c : ℕ) (ha : a < m) (hb : b ≤ m) (hc : c ≤ m) :
    evenTable m (a+1) b c + (if a = 0 then 0 else evenTable m (a-1) b c) =
      evenTable m a b (min (c+1) m) + (if c = 0 then 0 else evenTable m a b (c-1)) := by
  have h := ruleRec m a b c (by omega) (by omega)
  have h' : rule m a b ((c:ℤ)-1) = if c = 0 then 0 else evenTable m a b (c-1) := by
    rw [ruleSwap,ruleDown m c b a hb ha.le,← ruleOf,ruleSwap _ (↑(c-1):ℤ),ruleOf]
  rw [ruleDown m a b c hb hc,ruleUp m a b c ha.le hb hc,h',
    ← Nat.cast_one (R:=ℤ),← Nat.cast_add,ruleOf] at h
  exact h

private lemma table (h : Path F X p (2*m+1)) (hX : 1 < F.dim X) (hX' : F.dim X < 2)
    (b : ℕ) (hb : b ≤ m) (i : ℕ) (hi : i ≤ m) (j : ℕ) (hj : j ≤ m) :
    F.N (toRing p i) (toRing p b) (toRing p j) = evenTable m i b j := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    cases i with
    | zero =>
      rw [show toRing p 0 = F.e by rw [toRing,h.start]]
      by_cases he : b = j
      · subst j
        rw [(F.unitL _ _).mpr rfl]
        unfold evenTable
        split_ifs <;> omega
      · have hn := (F.unitL _ _).not.mpr (label_ne h hX' hb hj he)
        have ht := F.thin F.e (toRing p b) (toRing p j)
        unfold evenTable
        split_ifs <;> omega
    | succ i =>
      have hr := structureRec h hX hX' hi hj (toRing p b)
      rw [ih i (by omega) (by omega) (min (j+1) m) (by omega),
        ih i (by omega) (by omega) (j-1) (by omega),
        ih (i-1) (by omega) (by omega) j hj,← evenRec m i b j hi hb hj] at hr
      exact Nat.add_right_cancel hr

theorem OMA.solution : type_of% @OMA.S_mo_353368_c2.main := by
  intro A _ F X hx hx'
  obtain ⟨n,p,h⟩ := shortest hx
  have hn := long h hx
  have ho := lengthOdd h
  obtain ⟨m,rfl⟩ : ∃ m, n = 2*m+1 := ⟨n/2,by omega⟩
  let f := Equiv.ofBijective (fun i : Fin (m+1) => toRing p i.val) (labels h hx hx')
  refine ⟨m,by omega,f,?_,?_,selfDual h hx hx',?_⟩
  · change toRing p 0 = F.e
    rw [toRing,h.start]
  · intro k hk
    change toRing p k.val = X
    rw [hk,toRing,startAdj h (by omega)]
  · intro i j k
    exact table h hx hx' j.val (by omega) i.val (by omega) k.val (by omega)
end

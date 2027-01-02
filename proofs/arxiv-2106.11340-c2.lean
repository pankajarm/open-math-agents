import OMAStatements.S_arxiv_2106_11340_c2
open OMA.S_arxiv_2106_11340_c2
open Finset

private theorem tailBox (Z : ℕ) (hz : 0 < Z) (S : Finset (ℕ × ℕ))
    (h : ∀ p ∈ S, 0 < p.1 ∧ Z < p.2 ∧ p.1 * p.2 ^ 3 ≤ Z^4) :
    S.card ≤ Z^2 := by
  let f := fun p : ℕ × ℕ => Z^3 / p.2 + p.1
  have upper (p) (hp : p ∈ S) : f p ≤ Z^3 / (p.2-1) := by
    obtain ⟨_,hb,hr⟩ := h p hp
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p.2 by omega)
    have bd : p.1 * p.2^2 ≤ Z^3 := by
      apply Nat.le_of_mul_le_mul_right _ hz
      calc
        _ ≤ p.1 * p.2^2 * p.2 := Nat.mul_le_mul_left _ hb.le
        _ = p.1 * p.2^3 := by ring
        _ ≤ Z^4 := hr
        _ = _ := by ring
    have hq := Nat.mul_le_mul_right (p.2-1) (Nat.div_mul_le_self (Z^3) p.2)
    have he : p.2 - 1 + 1 = p.2 := by omega
    dsimp only [f]
    calc
      _ = Z^3/p.2*p.2*(p.2-1) + p.1*p.2*(p.2-1) := by ring
      _ ≤ Z^3*(p.2-1) + p.1*p.2*p.2 :=
        Nat.add_le_add hq (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ ≤ Z^3*(p.2-1) + Z^3 := Nat.add_le_add_left (by rw [mul_assoc,← pow_two]; exact bd) _
      _ = Z^3 * p.2 := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,he]
  have sep (p q) (hp : p ∈ S) (hq : q ∈ S) (hlt : p.2 < q.2) : f q < f p := by
    have pb := (h p hp).2.1
    exact lt_of_le_of_lt ((upper q hq).trans (Nat.div_le_div_left (by omega) (by omega)))
      (Nat.lt_add_of_pos_right (h p hp).1)
  rw [← card_range (Z^2)]
  apply card_le_card_of_injOn (fun p => f p - 1)
  · intro p hp
    have pb := (h p hp).2.1
    have bound : f p ≤ Z^2 := by
      have div : Z^3 / Z = Z^2 := by rw [pow_succ, Nat.mul_div_cancel _ hz]
      exact (upper p hp).trans ((Nat.div_le_div_left (by omega) hz).trans div.le)
    exact mem_range.mpr (by change f p - 1 < Z^2; have : 0 < Z^2 := Nat.pow_pos hz; omega)
  · intro p hp q hq eq
    have one : 0 < f p := Nat.add_pos_right _ (h p hp).1
    have two : 0 < f q := Nat.add_pos_right _ (h q hq).1
    change f p - 1 = f q - 1 at eq
    have same : f p = f q := by omega
    rcases lt_trichotomy p.2 q.2 with lt | e | lt
    · exact False.elim ((sep p q hp hq lt).ne same.symm)
    · dsimp only [f] at same
      rw [e] at same
      exact Prod.ext (Nat.add_left_cancel same) e
    · exact False.elim ((sep q p hq hp lt).ne same)

private theorem countBox (Z : ℕ) (hz : 0 < Z) (S : Finset (ℕ × ℕ))
    (h : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ p.1*p.2*(max p.1 p.2)^2 ≤ Z^4) :
    S.card ≤ 4 * Z^2 := by
  let R := (range Z).image Nat.succ
  let A := S.filter (fun p => Z < p.2)
  let B := (S.filter (fun p => Z < p.1)).image Prod.swap
  have ca : A.card ≤ Z^2 := by
    apply tailBox Z hz
    intro p hp
    obtain ⟨hs,ht⟩ := mem_filter.mp hp
    obtain ⟨ha,_,he⟩ := h p hs
    refine ⟨ha, ht, ?_⟩
    calc
      _ = p.1*p.2*p.2^2 := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right _ _) 2)).trans he
  have cb : B.card ≤ Z^2 := by
    apply tailBox Z hz
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hs,ht⟩ := mem_filter.mp hq
    obtain ⟨_,hb,he⟩ := h q hs
    refine ⟨hb,ht,?_⟩
    calc
      q.2*q.1^3 = q.1*q.2*q.1^2 := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_left _ _) 2)).trans he
  have sub : S ⊆ (R ×ˢ R) ∪ (A ∪ B.image Prod.swap) := by
    intro p hp
    obtain ⟨ha,hb,_⟩ := h p hp
    by_cases hb' : Z < p.2
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp,hb'⟩))
    by_cases ha' : Z < p.1
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨p.swap,mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,ha'⟩,rfl⟩,rfl⟩))
    exact mem_union_left _ (mem_product.mpr
      ⟨mem_image.mpr ⟨p.1-1,mem_range.mpr (by omega),by omega⟩,
       mem_image.mpr ⟨p.2-1,mem_range.mpr (by omega),by omega⟩⟩)
  have hr : R.card = Z := (card_image_of_injective _ Nat.succ_injective).trans (card_range Z)
  have hc := (card_le_card sub).trans (card_union_le _ _)
  rw [card_product,hr,← pow_two] at hc
  have hi : (B.image Prod.swap).card ≤ Z^2 := card_image_le.trans cb
  have hu := card_union_le A (B.image Prod.swap)
  omega

private theorem cost {a d x m : ℕ} (ha : 0 < a) (hx : 0 < x) (hm : 0 < m)
    (ht : light a) (eq : a*d = x^m) : a^(m-1) ≤ (64^2)^m * d := by
  obtain ⟨v,w,hw,hv⟩ := Nat.sq_mul_squarefree a
  have small : w ≤ 64 := ht w ⟨v,hw.symm⟩
  have vd : v ∣ x^m := dvd_trans (show v ∣ a from hw ▸ dvd_mul_left _ _) ⟨d,eq.symm⟩
  have vl : v ≤ x := Nat.le_of_dvd hx ((hv.dvd_pow_iff_dvd hm.ne').mp vd)
  have ab : a ≤ 64^2 * x := hw ▸ Nat.mul_le_mul (Nat.pow_le_pow_left small 2) vl
  apply Nat.le_of_mul_le_mul_right _ ha
  calc
    _ = a^m := by rw [← pow_succ, Nat.sub_add_cancel hm]
    _ ≤ (64^2*x)^m := Nat.pow_le_pow_left ab _
    _ = _ := by rw [mul_pow,← eq]; ring

private theorem shape (m X : ℕ) (hm : 2 ≤ m) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (la : light a) (lb : light b) (lc : light (a+b)) (hh : bounded m X a b) :
    a*b*(max a b)^2 ≤ (2*64^3*X)^4 := by
  obtain ⟨d,e,f,x,y,z,hx,hy,hz,dx,ey,fz,ht⟩ := hh
  let M := max a b
  have pa : a ≤ 64^4*d := by simpa using (cost ha hx (by decide) la dx)
  have pb : b ≤ 64^4*e := by simpa using (cost hb hy (by decide) lb ey)
  have pc : M^m ≤ (64^2)^m*f*M := by
    have hc : M ≤ a+b := max_le (by omega) (by omega)
    have hs := (Nat.pow_le_pow_left hc (m-1)).trans
      (cost (by omega : 0 < a+b) hz (by omega) lc fz)
    calc
      _ = M^(m-1)*M := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
      _ ≤ _ := Nat.mul_le_mul_right M hs
  have pq : a*b ≤ 64^8*(d*e) :=
    (Nat.mul_le_mul pa pb).trans (by ring_nf; exact le_rfl)
  have bound : (a*b*M^2)^m ≤ ((2*64^3*X)^4)^m := by
    calc
      _ = (a*b)^m * (M^m)^2 := by rw [mul_pow,← pow_mul,← pow_mul, Nat.mul_comm 2 m]
      _ ≤ (64^8*(d*e))^m * ((64^2)^m*f*M)^2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left pq _) (Nat.pow_le_pow_left pc _)
      _ = (64^12)^m * ((d*e)^m*f^2*M^2) := by
        rw [mul_pow (64^8),mul_pow _ M,mul_pow _ f,← pow_mul (64^2),Nat.mul_comm m 2,
          pow_mul (64^2),show (64:ℕ)^12 = 64^8*(64^2)^2 by decide, mul_pow (64^8) ((64^2)^2)]
        ring
      _ ≤ (64^12)^m * (2*X^2)^(2*m) := Nat.mul_le_mul_left _ ht
      _ ≤ _ := by
        rw [pow_mul,← mul_pow]
        apply Nat.pow_le_pow_left
        ring_nf
        exact Nat.mul_le_mul_left _ (by decide)
  exact le_of_not_gt (fun h => (Nat.pow_lt_pow_left h (by omega : m ≠ 0)).not_ge bound)

private theorem smallBox {m X a b : ℕ} (hm : 2 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (ua : a ≤ X) (ub : b ≤ X) : bounded m X a b := by
  let c := a+b
  have hc : c ≤ 2*X := by dsimp [c]; omega
  have hm' : m-1+1=m := by omega
  refine ⟨a,b,c^(m-1),a,b,c,ha,hb,by dsimp [c]; omega,by ring,by ring,?_,?_⟩
  · change c * c^(m-1) = c^m
    rw [mul_comm,← pow_succ,hm']
  · have h : c^(m-1) * max a b ≤ (2*X)^m := by
      have hmab : max a b ≤ 2*X := max_le (by omega) (by omega)
      exact (Nat.mul_le_mul (Nat.pow_le_pow_left hc _) hmab).trans
        (by rw [← pow_succ,hm'])
    calc
      _ = (a*b)^m * (c^(m-1)*max a b)^2 := by rw [mul_pow _ (max a b),mul_assoc]
      _ ≤ (X*X)^m * ((2*X)^m)^2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul ua ub) _) (Nat.pow_le_pow_left h _)
      _ = _ := by
        rw [← pow_mul (2*X),Nat.mul_comm m 2,pow_mul,pow_mul,← mul_pow]
        congr 1
        ring
open Finset

-- Telescope floor(Y / k) over the forbidden divisors k+1.
private theorem sieveCover (Y m N : ℕ) (hm : 0 < m) (F : ℕ → Finset (ℕ × ℕ))
    (bound : ∀ d, (F d).card * d^2 ≤ Y) :
    ∃ U : Finset (ℕ × ℕ), U.card + Y / (m+N) ≤ Y / m ∧
      ∀ d, m < d → d ≤ m+N → F d ⊆ U := by
  induction N with
  | zero =>
    exact ⟨∅, by simp, fun d hd hd' => by omega⟩
  | succ N ih =>
    obtain ⟨U, hu, sub⟩ := ih
    let k := m + N
    have hk : 0 < k := by omega
    have b : (F (k+1)).card * (k+1) ≤ Y / (k+1) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < k+1), Nat.mul_assoc, ← Nat.pow_two]
      exact bound _
    have step : (F (k+1)).card + Y / (k+1) ≤ Y / k := by
      rw [Nat.le_div_iff_mul_le hk, Nat.add_mul]
      have e := Nat.div_mul_le_self Y (k+1)
      rw [Nat.mul_succ] at b e
      omega
    refine ⟨U ∪ F (k+1), ?_, ?_⟩
    · have := card_union_le U (F (k+1))
      change _ + Y / (k+1) ≤ _
      change U.card + Y / k ≤ _ at hu
      omega
    · intro d hd hd'
      by_cases l : d ≤ m+N
      · exact Subset.trans (sub d hd l) subset_union_left
      · rw [show d = k+1 by omega]
        exact subset_union_right

private def sieveBox (A B : ℕ) := Icc 1 A ×ˢ Icc 1 B

private theorem sieveBoxCard (A B : ℕ) : (sieveBox A B).card = A * B := by
  simp [sieveBox, card_product, Nat.card_Icc]

private theorem sieveQuot {a d X : ℕ} (ha : 0 < a) (hx : a ≤ X) (hd : 0 < d)
    (dv : d ∣ a) : a / d ∈ Icc 1 (X/d) :=
  mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha dv) hd, Nat.div_le_div_right hx⟩

private theorem sieve (X : ℕ) (_h : 0 < X) :
    ∃ S : Finset (ℕ × ℕ), X^2 ≤ 8 * S.card ∧
      ∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ X ∧ 0 < p.2 ∧ p.2 ≤ X ∧ Nat.Coprime p.1 p.2 ∧
        light p.1 ∧ light p.2 ∧ light (p.1 + p.2) := by
  let F := fun d : ℕ => (sieveBox (X/d) (X/d)).image (fun p => (d*p.1, d*p.2))
  have fb : ∀ d, (F d).card * d^2 ≤ X*X := by
    intro d
    unfold F
    refine (Nat.mul_le_mul_right _ card_image_le).trans ?_
    rw [sieveBoxCard, Nat.pow_two, Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul (Nat.div_mul_le_self X d) (Nat.div_mul_le_self X d)
  obtain ⟨U, hu, sub⟩ := sieveCover (X*X) 2 X (by decide) F fb
  -- For a+b divisible by d², use parameters (a,(a+b)/d²).
  let A := fun d : ℕ => (sieveBox (X/d^2) X).image (fun p => (d^2*p.1, p.2))
  let B := fun d : ℕ => (sieveBox X (X/d^2)).image (fun p => (p.1, d^2*p.2))
  let C := fun d : ℕ => (sieveBox X ((2*X)/d^2)).image (fun p => (p.1, d^2*p.2-p.1))
  let G := fun d : ℕ => A d ∪ B d ∪ C d
  have gb : ∀ d, (G d).card * d^2 ≤ 4*(X*X) := by
    intro d
    have ba : (A d).card * d^2 ≤ X*X := by
      unfold A
      refine (Nat.mul_le_mul_right _ card_image_le).trans ?_
      rw [sieveBoxCard, Nat.mul_comm (X / d^2), Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    have bb : (B d).card * d^2 ≤ X*X := by
      unfold B
      refine (Nat.mul_le_mul_right _ card_image_le).trans ?_
      rw [sieveBoxCard, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    have bc : (C d).card * d^2 ≤ 2*(X*X) := by
      unfold C
      refine (Nat.mul_le_mul_right _ card_image_le).trans ?_
      rw [sieveBoxCard, Nat.mul_assoc, Nat.mul_left_comm 2 X X]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    have c : (G d).card ≤ (A d).card + (B d).card + (C d).card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    refine (Nat.mul_le_mul_right _ c).trans ?_
    rw [Nat.add_mul, Nat.add_mul]
    omega
  obtain ⟨V, hv, subV⟩ := sieveCover _ 64 (2*X) (by decide) G gb
  let W := U ∪ F 2 ∪ V
  let T := sieveBox X X
  refine ⟨T \ W, ?_, ?_⟩
  · have c := card_sdiff_add_card_inter T W
    have e : (T ∩ W).card ≤ U.card + (F 2).card + V.card :=
      (card_le_card inter_subset_right).trans
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have j : (F 2).card * 4 ≤ X*X := fb 2
    rw [show T.card = X*X from sieveBoxCard X X] at c
    rw [Nat.pow_two]
    have bu : U.card * 2 ≤ X*X :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp ((Nat.le_add_right _ _).trans hu)
    have bv : V.card * 64 ≤ 4*(X*X) :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mp ((Nat.le_add_right _ _).trans hv)
    have lim : (T ∩ W).card * 16 ≤ 13*(X*X) := by
      have r := Nat.mul_le_mul_right 16 e
      rw [Nat.add_mul, Nat.add_mul] at r
      omega
    omega
  · rintro ⟨a,b⟩ hp
    obtain ⟨mem, out⟩ := mem_sdiff.mp hp
    obtain ⟨ma, mb⟩ := mem_product.mp mem
    obtain ⟨ha, ax⟩ := mem_Icc.mp ma
    obtain ⟨hb, bx⟩ := mem_Icc.mp mb
    have ban : ∀ d, 64 < d → d ≤ 2*X → (a,b) ∉ G d := by
      intro d hd dx m
      exact out (mem_union.mpr (.inr (subV d hd (by omega) m)))
    refine ⟨ha, ax, hb, bx, ?_, ?_, ?_, ?_⟩
    · let d := Nat.gcd a b
      have hd : 0 < d := Nat.gcd_pos_of_pos_left _ ha
      have da : d ∣ a := Nat.gcd_dvd_left _ _
      have db : d ∣ b := Nat.gcd_dvd_right _ _
      have mf : (a,b) ∈ F d := by
        refine mem_image.mpr ⟨(a/d,b/d), mem_product.mpr
          ⟨sieveQuot ha ax hd da, sieveQuot hb bx hd db⟩, ?_⟩
        exact Prod.ext (Nat.mul_div_cancel' da) (Nat.mul_div_cancel' db)
      change d = 1
      by_contra ne
      apply out
      apply mem_union.mpr
      left
      apply mem_union.mpr
      by_cases t : d = 2
      · exact .inr (t ▸ mf)
      · have := Nat.le_of_dvd ha da
        exact .inl (sub d (by omega) (by omega) mf)
    · intro d dv
      by_contra nd
      have de := (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans (Nat.le_of_dvd ha dv)
      apply ban d (by omega) (by omega)
      refine mem_union.mpr (.inl (mem_union.mpr (.inl ?_)))
      exact mem_image.mpr ⟨(a/d^2,b), mem_product.mpr
        ⟨sieveQuot ha ax (Nat.pow_pos (by omega : 0 < d)) dv, mb⟩, Prod.ext (Nat.mul_div_cancel' dv) rfl⟩
    · intro d dv
      by_contra nd
      have de := (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans (Nat.le_of_dvd hb dv)
      apply ban d (by omega) (by omega)
      refine mem_union.mpr (.inl (mem_union.mpr (.inr ?_)))
      exact mem_image.mpr ⟨(a,b/d^2), mem_product.mpr
        ⟨ma, sieveQuot hb bx (Nat.pow_pos (by omega : 0 < d)) dv⟩, Prod.ext rfl (Nat.mul_div_cancel' dv)⟩
    · intro d dv
      by_contra nd
      have pos : 0 < a+b := by omega
      have de := (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans (Nat.le_of_dvd pos dv)
      apply ban d (by omega) (by omega)
      refine mem_union.mpr (.inr (mem_image.mpr ⟨(a,(a+b)/d^2), mem_product.mpr
        ⟨ma, sieveQuot pos (by omega) (Nat.pow_pos (by omega : 0 < d)) dv⟩, ?_⟩))
      change (a, d^2 * ((a+b)/d^2) - a) = (a,b)
      change d^2 ∣ a+b at dv
      rw [Nat.mul_div_cancel' dv, Nat.add_sub_cancel_left]

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_11340_c2.main := by
  intro m X hm hx
  constructor
  · obtain ⟨S,hc,hs⟩ := sieve X hx
    refine ⟨S,hc,?_⟩
    intro p hp
    obtain ⟨ha,ua,hb,ub,hab,la,lb,lc⟩ := hs p hp
    exact ⟨ha,hb,hab,la,lb,lc,smallBox hm ha hb ua ub⟩
  · intro S hs
    apply countBox _ (Nat.mul_pos (by decide) hx)
    intro p hp
    obtain ⟨ha,hb,_,la,lb,lc,ht⟩ := hs p hp
    exact ⟨ha,hb,shape m X hm _ _ ha hb la lb lc ht⟩

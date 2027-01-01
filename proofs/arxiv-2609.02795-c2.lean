import OMAStatements.S_arxiv_2609_02795_c2

open OMA.S_arxiv_2609_02795_c2

private lemma improve {F : ℝ → ℝ} {r s d β : ℝ} (hs : 0 ≤ s) (rs : s < r)
    (hp : 0 < F r) (hb : 0 < β) (sec : upperSlope F r d) (dec : d ≤ -β*F r) :
    ∃ v, s ≤ v ∧ v ≤ r ∧ (1+β*(r-s))*F r < (1+β*(v-s))*F v := by
  let a := (s+r)/2
  have sa : s < a := by unfold a; linarith
  have ar : a < r := by unfold a; linarith
  have gt : 1 < 1+β*(a-s) := by linarith [mul_pos hb (sub_pos.mpr sa)]
  have pos : 0 < 1+β*(a-s) := by linarith
  let m := (-β*F r)/(1+β*(a-s))
  have neg : m < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hb) hp) pos
  have eq : (1+β*(a-s))*m = -β*F r := by
    unfold m
    rw [mul_div_cancel₀ _ pos.ne']
  have dm : d < m := by linarith [mul_lt_mul_of_neg_right gt neg]
  obtain ⟨v,av,vr,sl⟩ := sec m dm a (hs.trans sa.le) ar
  have sv := sa.trans av
  have gt' : 1+β*(a-s) < 1+β*(v-s) := by linarith [mul_pos hb (sub_pos.mpr av)]
  have low : (1+β*(v-s))*m < -β*F r := by
    rw [← eq]
    exact mul_lt_mul_of_neg_right gt' neg
  refine ⟨v,sv.le,vr.le,?_⟩
  linarith only [mul_le_mul_of_nonneg_left sl (pos.le.trans gt'.le),
    mul_lt_mul_of_pos_right low (sub_pos.mpr vr)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_02795_c2.main := by
  intro J F D U V H A B β K η h₀ hb hk hh _ times seg comp small nn cmp slope blow
  have bound (s t : ℝ) (hs : 0 ≤ s) (st : s ≤ t) (jt : J t)
      (hist : ∀ v, 0 ≤ v → v ≤ t → F v ≤ η) :
      (1+β*(t-s))*F t ≤ F s := by
    obtain ⟨r,sr,rt,top⟩ := comp.2 s t hs st jt
    apply (top t st le_rfl).trans
    have jr := seg t jt r (hs.trans sr) rt
    rcases sr.eq_or_lt with e|lt
    · rw [← e,sub_self,mul_zero,add_zero,one_mul]
    obtain ⟨fr,dr⟩ := nn r jr
    rcases fr.eq_or_lt with z|p
    · rw [← z,mul_zero]
      exact (nn _ (seg _ jt s hs st)).1
    obtain ⟨_,_,a,b⟩ := cmp r jr (hist _ (hs.trans sr) rt)
    obtain ⟨d,sec,h⟩ := slope r jr (hs.trans_lt lt)
      (fun v hv vr => hist _ hv (vr.trans rt))
    have dec : d ≤ -β*F r := by
      linarith only [h,mul_nonneg (sub_nonneg.mpr a) dr,mul_le_mul_of_nonneg_right b fr]
    obtain ⟨v,sv,vr,better⟩ := improve hs lt p hb sec dec
    exact (better.not_ge (top v sv (vr.trans rt))).elim
  have protect (t) (jt : J t) : F t < η := by
    apply lt_of_not_ge
    intro hi
    obtain ⟨r,hr,rt,eq,hist⟩ := comp.1 t jt hi
    have jr := seg _ jt r hr rt
    have b := bound 0 r le_rfl hr jr hist
    linarith only [b,eq,small,mul_nonneg (mul_nonneg hb.le hr) (nn _ jr).1]
  have globalTime : ∀ t, 0 ≤ t → J t := by
    apply Classical.byContradiction
    intro h
    rcases blow h with low|high
    · obtain ⟨u,ju,lt⟩ := low h₀ hh
      exact lt.not_ge (cmp u ju (protect _ ju).le).1
    · obtain ⟨u,ju,lt⟩ := high (K*η)
      have hu := (protect u ju).le
      exact lt.not_ge ((cmp u ju hu).2.1.trans (mul_le_mul_of_nonneg_left hu hk.le))
  have step (s t : ℝ) (hs : 0 ≤ s) (st : s ≤ t) :=
    bound s t hs st (globalTime t (hs.trans st))
      (fun v hv _ => (protect v (globalTime v hv)).le)
  have chain (h : ℝ) (ph : 0 ≤ h) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
      (le : (n:ℝ)*h ≤ t) : (1+β*h)^n * F t ≤ F 0 := by
    induction n generalizing t with
    | zero =>
      rw [pow_zero,one_mul]
      linarith only [step 0 t le_rfl ht,mul_nonneg (mul_nonneg hb.le ht) (nn t (globalTime _ ht)).1]
    | succ n ih =>
      rw [Nat.cast_succ] at le
      have tl : (n:ℝ)*h ≤ t-h := by linarith
      have pt : 0 ≤ t-h := (mul_nonneg (Nat.cast_nonneg n) ph).trans tl
      have localStep := step (t-h) t pt (by linarith)
      rw [show t-(t-h) = h by ring] at localStep
      rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left localStep
        (pow_nonneg (by linarith [mul_nonneg hb.le ph]) _)).trans (ih _ pt tl)
  intro t ht
  have jt := globalTime t ht
  obtain ⟨safe,uv,_⟩ := cmp t jt (protect _ jt).le
  refine ⟨jt,safe,?_⟩
  intro h ph n le
  have est := chain h ph n t ht le
  refine ⟨est,?_⟩
  have pos : 0 ≤ (1+β*h)^n := pow_nonneg (by linarith [mul_nonneg hb.le ph]) _
  linarith only [mul_le_mul_of_nonneg_left uv pos,mul_le_mul_of_nonneg_left est hk.le]

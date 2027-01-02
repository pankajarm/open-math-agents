import OMAStatements.S_arxiv_2307_01561_c2
open OMA.S_arxiv_2307_01561_c2 Finset
variable {A R : Type} [Ring A] [Ring R] (M : Model A R)

private def res (u : R) := M.omega + M.D u + u*u

private def filtration (k : ℕ) (u : R) :=
  ∀ e r, e+r < k → M.c e r u = 0

private def degree (n j : ℕ) (u : R) :=
  ∀ e r, M.grade (r*(n-1)+j) (M.c e r u)

include M in
private lemma two (u : R) : u+u=0 := by
  apply M.ext
  intro e r
  rw [map_add, map_zero, M.charTwo]

private lemma bianchi (u : R) :
    M.D (res M u) = u*res M u + res M u*u := by
  unfold res
  rw [map_add, map_add, M.closed, zero_add, M.square, M.leibniz]
  simp only [add_mul, mul_add, mul_assoc]
  conv_lhs => rw [← add_zero (_ + _), ← two M (u*(u*u))]
  abel

variable {M} {u v : R} {n k l : ℕ}

private lemma filtMul (hu : filtration M k u) (hv : filtration M l v) :
    filtration M (k+l) (u*v) := by
  intro e r h
  rw [M.cMul]
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  rw [mem_range] at hi hj
  by_cases hij : i+j < k
  · rw [hu _ _ hij, zero_mul]
  · rw [hv _ _ (by omega), mul_zero]

private lemma leading (hu : filtration M k u) {e r : ℕ} (he : e+r ≤ k) :
    M.c e r (M.D u) = M.d 0 (M.c e r u) := by
  rw [M.cD, sum_eq_single 0]
  · rw [Nat.sub_zero]
  · intro i hi hn
    rw [mem_range] at hi
    rw [hu _ _ (by omega), map_zero]
  · intro hi
    simp at hi

private lemma filtD (hu : filtration M k u) : filtration M k (M.D u) := by
  intro e r h
  rw [leading hu h.le, hu _ _ h, map_zero]

private lemma filtAdd (hu : filtration M k u) (hv : filtration M k v) :
    filtration M k (u+v) := by
  intro e r h
  rw [map_add, hu _ _ h, hv _ _ h, zero_add]

private lemma filtWeak (hu : filtration M k u) (h : l ≤ k) : filtration M l u :=
  fun e r he => hu e r (he.trans_le h)

private lemma sumGrade {j : ℕ} (s : Finset ℕ) (f : ℕ → A)
    (h : ∀ i ∈ s, M.grade j (f i)) : M.grade j (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ hx hy => M.addGrade hx hy) (M.zeroGrade j) h

private lemma resDegree (hu : degree M n 1 u) : degree M n 2 (res M u) := by
  intro e r
  unfold res
  rw [map_add, map_add, M.cMul, M.cD]
  refine M.addGrade (M.addGrade ?_ ?_) ?_
  · cases r with
    | zero => simpa only [zero_mul, zero_add] using M.curvatureDegree e
    | succ r => rw [M.independent]; exact M.zeroGrade _
  · exact sumGrade _ _ fun i _ => M.dGrade i (hu _ _)
  · refine sumGrade _ _ fun i _ => sumGrade _ _ fun j hj => ?_
    have hle : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
    have he : r*(n-1)+2 = j*(n-1)+1+((r-j)*(n-1)+1) := by
      rw [Nat.sub_mul]
      have h := Nat.mul_le_mul_right (n-1) hle
      omega
    rw [he]
    exact M.mulGrade (hu _ _) (hu _ _)

private lemma cocycle (hu : filtration M 1 u) (hZ : filtration M k (res M u))
    {e r : ℕ} (he : e+r = k) : M.d 0 (M.c e r (res M u)) = 0 := by
  rw [← leading hZ he.le, bianchi, map_add, filtMul hu hZ _ _ (by omega),
    filtMul hZ hu _ _ (by omega), zero_add]

private structure Approx (M : Model A R) (n : ℕ) (x : A) (b : ℕ → A) (k : ℕ) where
  f : R
  pos : filtration M 1 f
  graded : degree M n 1 f
  top : M.c 0 1 f = x
  acc : filtration M (k+1) (res M f)
  pin : bounding M b → ∀ e, M.c e 0 f = b e

variable {x : A} {b : ℕ → A}

private lemma initApprox (hn : 3 ≤ n) (H : SphereReduction M n x) :
    Nonempty (Approx M n x b 0) := by
  classical
  obtain ⟨f,h⟩ := M.complete fun e r =>
    if r = 0 ∧ bounding M b then b e else if e = 0 ∧ r = 1 then x else 0
  have hpos : filtration M 1 f := by
    intro e r hlt
    rw [h]
    split
    · rename_i hh
      rw [show e=0 by omega, hh.2.1]
    · rw [if_neg (by omega)]
  refine ⟨f, hpos, ?_, by simp [h], ?_, ?_⟩
  · intro e r
    rw [h]
    split
    · rename_i hr
      rw [hr.1, zero_mul, zero_add]
      exact hr.2.2.1 e
    · split
      · rename_i hr
        rw [show r*(n-1)+1 = n by rw [hr.2, one_mul]; omega]
        exact H.top
      · exact M.zeroGrade _
  · intro e r he
    have he0 : e=0 := by omega
    have hr0 : r=0 := by omega
    subst e r
    unfold res
    rw [map_add, map_add, M.positive, filtD hpos _ _ he, filtMul hpos hpos _ _ (by omega)]
    simp
  · intro hb e
    rw [h, if_pos ⟨rfl,hb⟩]

private lemma fixedRes (p : Approx M n x b k) (hb : bounding M b) (e : ℕ) :
    M.c e 0 (res M p.f) = 0 := by
  simp only [res, map_add, M.cMul, M.cD, Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, p.pin hb]
  exact hb.2.2 e

private lemma leadingTop (H : SphereReduction M n x) (p : Approx M n x b k) :
    M.c 0 1 (res M p.f) = 0 := by
  unfold res
  rw [map_add, map_add, M.independent, leading p.pos (by decide), p.top, H.cycle,
    filtMul p.pos p.pos _ _ (by decide)]
  simp

private lemma noObstruction (hn : 3 ≤ n) (r : ℕ) : r*(n-1)+1+1 ≠ n := by
  by_cases hr : r=0
  · rw [hr, zero_mul]
    omega
  · have h := Nat.mul_le_mul_right (n-1) (show 1 ≤ r by omega)
    rw [one_mul] at h
    omega

private lemma fill (hn : 3 ≤ n) (H : SphereReduction M n x) (p : Approx M n x b k)
    (e r : ℕ) :
    ∃ a : A, M.grade (r*(n-1)+1) a ∧
      (e+r ≠ k+1 → a = 0) ∧ (M.c e r (res M p.f) = 0 → a=0) ∧
      (e+r = k+1 → M.d 0 a = M.c e r (res M p.f)) := by
  by_cases h : e+r = k+1
  · by_cases ht : M.c e r (res M p.f) = 0
    · exact ⟨0, M.zeroGrade _, fun _ => rfl, fun _ => rfl,
        fun _ => (map_zero _).trans ht.symm⟩
    · obtain ⟨y,hy,hdy⟩ := H.vanishing _ _ (noObstruction hn r)
        (resDegree p.graded e r) (cocycle p.pos p.acc h)
      exact ⟨y,hy,fun he => False.elim (he h),fun h₁ => False.elim (ht h₁),fun _ => hdy⟩
  · exact ⟨0,M.zeroGrade _,fun _ => rfl,fun _ => rfl,fun he => False.elim (h he)⟩

private lemma correction (hn : 3 ≤ n) (H : SphereReduction M n x) (p : Approx M n x b k) :
    ∃ t, degree M n 1 t ∧ filtration M (k+1) t ∧ M.c 0 1 t = 0 ∧
    (bounding M b → ∀ e, M.c e 0 t = 0) ∧
    ∀ e r, e+r = k+1 → M.d 0 (M.c e r t) = M.c e r (res M p.f) := by
  obtain ⟨t,ht⟩ := M.complete fun e r => (fill hn H p e r).choose
  refine ⟨t,?_,?_,?_,?_,?_⟩
  · intro e r
    rw [ht]
    exact (fill hn H p e r).choose_spec.1
  · intro e r h
    rw [ht]
    exact (fill hn H p e r).choose_spec.2.1 h.ne
  · rw [ht]
    exact (fill hn H p 0 1).choose_spec.2.2.1 (leadingTop H p)
  · intro hb e
    rw [ht]
    exact (fill hn H p e 0).choose_spec.2.2.1 (fixedRes p hb e)
  · intro e r h
    rw [ht]
    exact (fill hn H p e r).choose_spec.2.2.2 h

private lemma liftResidual (p : Approx M n x b k) (ht : filtration M (k+1) v)
    (hc : ∀ e r, e+r = k+1 → M.d 0 (M.c e r v) = M.c e r (res M p.f)) :
    filtration M (k+2) (res M (p.f + v)) := by
  have hmix : filtration M (k+2) (p.f*v + v*p.f + v*v) := by
    refine filtAdd (filtAdd (filtWeak (filtMul p.pos ht) ?_)
      (filtWeak (filtMul ht p.pos) ?_)) (filtWeak (filtMul ht ht) ?_) <;> omega
  have eq : res M (p.f+v) = res M p.f + M.D v + (p.f*v + v*p.f + v*v) := by
    simp only [res, map_add, add_mul, mul_add]
    abel
  intro e r h
  rw [eq, map_add, hmix e r h, add_zero, map_add]
  rcases (show e+r ≤ k+1 by omega).eq_or_lt with he | he
  · rw [leading ht he.le, hc _ _ he, M.charTwo]
  · rw [p.acc _ _ he, filtD ht _ _ he, zero_add]

private lemma advance (hn : 3 ≤ n) (H : SphereReduction M n x) (p : Approx M n x b k) :
    ∃ q : Approx M n x b (k+1), ∀ e r, e+r ≤ k → M.c e r q.f = M.c e r p.f := by
  obtain ⟨t,hd,ht,h0,hpin,hc⟩ := correction hn H p
  have hp := filtAdd p.pos (filtWeak ht (by omega))
  have hg : degree M n 1 (p.f+t) := by
    intro e r
    rw [map_add]
    exact M.addGrade (p.graded _ _) (hd _ _)
  have h1 : M.c 0 1 (p.f+t) = x := by rw [map_add, p.top, h0, add_zero]
  have pin (hb : bounding M b) (e : ℕ) : M.c e 0 (p.f+t) = b e := by
    rw [map_add,p.pin hb,hpin hb,add_zero]
  refine ⟨⟨p.f+t,hp,hg,h1,liftResidual p ht hc,pin⟩,?_⟩
  intro e r h
  change M.c e r (p.f+t) = _
  rw [map_add, ht _ _ (by omega), add_zero]

private noncomputable def steps (hn : 3 ≤ n) (H : SphereReduction M n x) (b : ℕ → A) :
    (k : ℕ) → Approx M n x b k
  | 0 => Classical.choice (initApprox hn H)
  | k+1 => (advance hn H (steps hn H b k)).choose

private lemma stable (hn : 3 ≤ n) (H : SphereReduction M n x) (b : ℕ → A)
    (e r : ℕ) (h : e+r ≤ k) :
    M.c e r (steps hn H b k).f = M.c e r (steps hn H b (e+r)).f := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    exact ((advance hn H (steps hn H b k)).choose_spec e r hk).trans ih

private lemma localRes {e r : ℕ} (he : e+r ≤ k)
    (h : ∀ i j, i+j ≤ k → M.c i j u = M.c i j v) :
    M.c e r (res M u) = M.c e r (res M v) := by
  simp only [res, map_add, M.cD, M.cMul]
  congr 1
  · congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [h _ _ (by omega)]
  · refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [mem_range] at hi hj
    rw [h _ _ (by omega), h _ _ (by omega)]

private lemma limitMap (hn : 3 ≤ n) (H : SphereReduction M n x) (b : ℕ → A) :
    ∃ f, M.c 0 0 f = 0 ∧ M.c 0 1 f = x ∧ degree M n 1 f ∧ res M f = 0 ∧
    (bounding M b → ∀ e, M.c e 0 f = b e) := by
  obtain ⟨f,h⟩ := M.complete fun e r => M.c e r (steps hn H b (e+r)).f
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · rw [h]
    exact (steps hn H b _).pos 0 0 (by decide)
  · rw [h]
    exact (steps hn H b _).top
  · intro e r
    rw [h]
    exact (steps hn H b _).graded e r
  · apply M.ext
    intro e r
    have he (i j : ℕ) (hij : i+j ≤ e+r) :
        M.c i j f = M.c i j (steps hn H b (e+r)).f :=
      (h i j).trans (stable hn H b i j hij).symm
    rw [localRes le_rfl he, (steps hn H b (e+r)).acc e r (by omega), map_zero]

  · intro hb e
    rw [h]
    exact (steps hn H b _).pin hb e

private lemma toSphereMap {f : R} (H : SphereReduction M n x)
    (h0 : M.c 0 0 f = 0) (ht : M.c 0 1 f = x)
    (hd : degree M n 1 f) (hz : res M f = 0) : sphereMap M n x f := by
  have eqn (e r : ℕ) : equations M f e r := by
    have he := congrArg (M.c e r) hz
    simpa only [res, map_add, M.cMul, M.cD, map_zero, equations] using he
  refine ⟨h0,ht,hd,eqn,by rw [ht]; exact H.cycle,by rw [ht]; exact H.basis,?_,?_⟩
  swap
  · refine ⟨h0,fun e => by simpa using hd e 0,?_⟩
    intro e
    simpa only [equations, Nat.zero_add, Finset.sum_range_one, Nat.sub_zero] using eqn e 0
  have h := eqn 0 2
  change M.c 0 (1+1) M.omega + _ + _ = 0 at h
  rw [M.independent] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.reduceSub, h0, ht, zero_mul, mul_zero, add_zero] at h
  exact add_right_cancel (h.trans (M.charTwo (x*x)).symm)

private lemma existence (hn : 3 ≤ n) (H : SphereReduction M n x) :
    ∃ f, sphereMap M n x f := by
  obtain ⟨f,h0,ht,hd,hz,_⟩ := limitMap hn H (fun _ => 0)
  exact ⟨f,toSphereMap H h0 ht hd hz⟩

private lemma extensions (hn : 3 ≤ n) (H : SphereReduction M n x) :
    extendAll M n x := by
  intro b hb
  obtain ⟨f,h0,ht,hd,hz,hpin⟩ := limitMap hn H b
  exact ⟨f,toSphereMap H h0 ht hd hz,hpin hb⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_01561_c2.main := by
  intro K U L W _ _ _ _ CF CFSQ n x y hn hF hS
  obtain ⟨f,hf⟩ := existence hn hF
  obtain ⟨g,hg⟩ := existence hn hS
  exact ⟨f,g,hf,hg,extensions hn hF,extensions hn hS⟩

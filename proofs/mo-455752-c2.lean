import OMAStatements.S_mo_455752_c2
open OMA.S_mo_455752_c2

variable {R : Type} [CommRing R] {D : Line R} {S : R → Prop}
  {u v : ℕ → R} {x y : R}

private lemma reverseBall {k} (h : ball D k x y) : ball D k y x := ⟨h.2,h.1⟩

private lemma constant (A : Ambient D) (x : R) : tends D (fun _ => x) x :=
  fun k => ⟨0, fun _ _ => A.center k x⟩

private lemma convergent (A : Ambient D) (h : tends D u x) : cauchy D u := by
  intro k
  obtain ⟨N, hN⟩ := h (k+1)
  exact ⟨N, fun i j hi hj => A.split k (hN i hi) (reverseBall (hN j hj))⟩

private lemma unique (A : Ambient D) (h : tends D u x) (g : tends D u y) : x = y := by
  apply A.separate
  intro k
  obtain ⟨m,hm⟩ := h (k+1)
  obtain ⟨n,hn⟩ := g (k+1)
  exact A.split k (reverseBall (hm _ (Nat.le_max_left m n))) (hn _ (Nat.le_max_right m n))

private lemma companion (A : Ambient D) (h : tends D u x)
    (he : ∀ k, ∃ N, ∀ n : ℕ, N ≤ n → ball D k (u n) (v n)) : tends D v x := by
  intro k
  obtain ⟨m,hm⟩ := h (k+1)
  obtain ⟨n,hn⟩ := he (k+1)
  refine ⟨max m n, fun i hi => A.split k (y := u i) ?_ ?_⟩
  · exact reverseBall (hn i (Nat.le_trans (Nat.le_max_right m n) hi))
  · exact hm i (Nat.le_trans (Nat.le_max_left m n) hi)

private lemma realize (A : Ambient D) (S : R → Prop) : realizesStep D S := by
  let val (s : Seq D S) : Subtype (successor D S) :=
    ⟨A.lim s.val s.property.2, s.val, s.property.1, A.limSpec _ _⟩
  have hv (s : Seq D S) : tends D s.val (val s).val := A.limSpec _ _
  have respects (s t : Seq D S) (e : equivSeq D S s t) : val s = val t :=
    Subtype.ext (unique A (companion A (hv s) e) (hv t))
  refine ⟨Quot.lift val respects, ⟨?_, ?_⟩, hv⟩
  · intro a b
    induction a using Quot.ind with
    | _ s =>
      induction b using Quot.ind with
      | _ t =>
        intro h
        have he : (val s).val = (val t).val := congrArg Subtype.val h
        apply Quot.sound
        intro k
        obtain ⟨m,hm⟩ := hv s (k+1)
        obtain ⟨n,hn⟩ := hv t (k+1)
        rw [he] at hm
        exact ⟨max m n, fun i hi => A.split k (hm i (Nat.le_trans (Nat.le_max_left m n) hi))
          (reverseBall (hn i (Nat.le_trans (Nat.le_max_right m n) hi)))⟩
  · rintro ⟨x,u,hu,hx⟩
    let s : Seq D S := ⟨u,hu,convergent A hx⟩
    exact ⟨Quot.mk _ s, Subtype.ext (unique A (hv s) hx)⟩

private lemma extend (A : Ambient D) (h : S x) : successor D S x :=
  ⟨fun _ => x, fun _ => h, constant A x⟩

private lemma stepOps (A : Ambient D) (h : closedOps D S) :
    closedOps D (successor D S) := by
  obtain ⟨hQ,hadd,hneg,hmul,hinv⟩ := h
  refine ⟨fun a => extend A (hQ a), ?_, ?_, ?_, ?_⟩
  · rintro x y ⟨u,hu,tu⟩ ⟨v,hv,tv⟩
    exact ⟨_,fun n => hadd _ _ (hu n) (hv n),A.addCont tu tv⟩
  · rintro x ⟨u,hu,tu⟩
    exact ⟨_,fun n => hneg _ (hu n),A.negCont tu⟩
  · rintro x y ⟨u,hu,tu⟩ ⟨v,hv,tv⟩
    exact ⟨_,fun n => hmul _ _ (hu n) (hv n),A.mulCont tu tv⟩
  · rintro x ⟨u,hu,tu⟩ hx
    obtain ⟨N,hs,ts⟩ := A.invCont tu hx
    exact ⟨_, fun n => hinv _ (hu (N+n)) (hs n), ts⟩

private lemma stageOps (A : Ambient D) (n : ℕ) : closedOps D (stage D n) := by
  induction n with
  | zero =>
    refine ⟨fun a => ⟨a,rfl⟩, ?_, ?_, ?_, ?_⟩
    · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact A.ratAdd a b
    · rintro _ ⟨a,rfl⟩
      exact A.ratNeg a
    · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact A.ratMul a b
    · rintro _ ⟨a,rfl⟩ h
      exact A.ratInv a h
  | succ n ih => exact stepOps A ih

private lemma move (A : Ambient D) {n m : ℕ} (h : stage D n x) (hm : n ≤ m) :
    ∃ h' : stage D m x, Quot.mk (arrow D) ⟨n,x,h⟩ = Quot.mk (arrow D) ⟨m,x,h'⟩ := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨h,rfl⟩
  | succ j _ ih =>
    obtain ⟨hj,ej⟩ := ih
    have ht : stage D (j+1) x := extend A hj
    exact ⟨ht,ej.trans (Quot.sound (show arrow D ⟨j,x,hj⟩ ⟨j+1,x,ht⟩ from ⟨rfl,rfl⟩))⟩

private lemma sequential (A : Ambient D) : realizesUnion D := by
  let val (x : Staged D) : Subtype (union D) := ⟨x.2.val,x.1,x.2.property⟩
  refine ⟨Quot.lift val (fun _ _ h => Subtype.ext h.2), ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro a b
    induction a using Quot.ind with
    | _ s =>
      induction b using Quot.ind with
      | _ t =>
        obtain ⟨n,x,hx⟩ := s
        obtain ⟨m,y,hy⟩ := t
        intro e
        have eq : x = y := congrArg Subtype.val e
        subst y
        obtain ⟨_,en⟩ := move A hx (Nat.le_max_left n m)
        obtain ⟨_,em⟩ := move A hy (Nat.le_max_right n m)
        exact en.trans em.symm
  · rintro ⟨x,n,hx⟩
    exact ⟨Quot.mk (arrow D) ⟨n,x,hx⟩,rfl⟩

private lemma unionOps (A : Ambient D) : closedOps D (union D) := by
  refine ⟨fun a => ⟨0,a,rfl⟩, ?_, ?_, ?_, ?_⟩
  · rintro x y ⟨n,hx⟩ ⟨m,hy⟩
    obtain ⟨hn,_⟩ := move A hx (Nat.le_max_left n m)
    obtain ⟨hm,_⟩ := move A hy (Nat.le_max_right n m)
    exact ⟨max n m,(stageOps A _).2.1 x y hn hm⟩
  · rintro x ⟨n,hx⟩
    exact ⟨n,(stageOps A _).2.2.1 x hx⟩
  · rintro x y ⟨n,hx⟩ ⟨m,hy⟩
    obtain ⟨hn,_⟩ := move A hx (Nat.le_max_left n m)
    obtain ⟨hm,_⟩ := move A hy (Nat.le_max_right n m)
    exact ⟨max n m,(stageOps A _).2.2.2.1 x y hn hm⟩
  · rintro x ⟨n,hx⟩ h
    exact ⟨n,(stageOps A _).2.2.2.2 x hx h⟩

private lemma below (A : Ambient D) (n : ℕ) : ∀ x, stage D n x → least D x := by
  induction n with
  | zero =>
    rintro _ ⟨a,rfl⟩ B hB _
    exact hB.1 a
  | succ n ih =>
    rintro x ⟨u,hu,hx⟩ B hB cB
    obtain ⟨y,hy,ty⟩ := cB u (fun i => ih _ (hu i) B hB cB) (convergent A hx)
    exact unique A ty hx ▸ hy

private lemma unionLeast (A : Ambient D) : ∀ x, union D x → least D x := by
  rintro x ⟨n,hx⟩
  exact below A n x hx

private lemma leastOps (D : Line R) : closedOps D (least D) :=
  ⟨fun a _ hb _ => hb.1 a,
    fun x y hx hy B hb cb => hb.2.1 x y (hx B hb cb) (hy B hb cb),
    fun x hx B hb cb => hb.2.2.1 x (hx B hb cb),
    fun x y hx hy B hb cb => hb.2.2.2.1 x y (hx B hb cb) (hy B hb cb),
    fun x hx h B hb cb => hb.2.2.2.2 x (hx B hb cb) h⟩

private lemma leastComplete (A : Ambient D) : complete D (least D) := by
  intro u hu h
  refine ⟨A.lim u h, ?_, A.limSpec u h⟩
  intro B hb cb
  obtain ⟨x,hx,tx⟩ := cb u (fun n => hu n B hb cb) h
  exact unique A tx (A.limSpec u h) ▸ hx

private lemma forced (A : Ambient D) (hs : closedOps D S)
    {B : R → Prop} {g : Subtype S → Subtype B} (hg : embedding D g)
    (x : Subtype S) : (g x).val = x.val := by
  apply A.tight
  · intro h
    obtain ⟨r,h₁,h₂⟩ := A.dense h
    let w : Subtype S := ⟨D.q r,hs.1 r⟩
    have smaller := (hg.2.1 w x).mp h₂
    rw [hg.1 w r rfl] at smaller
    exact A.irrefl _ (A.trans h₁ smaller)
  · intro h
    obtain ⟨r,h₁,h₂⟩ := A.dense h
    let w : Subtype S := ⟨D.q r,hs.1 r⟩
    have smaller := (hg.2.1 x w).mp h₁
    rw [hg.1 w r rfl] at smaller
    exact A.irrefl _ (A.trans h₂ smaller)

private lemma initial (A : Ambient D) (hs : closedOps D S)
    (h : ∀ x, S x → least D x) : universal D S := by
  intro B hb cb
  let f (x : Subtype S) : Subtype B := ⟨x.val,h x.val x.property B hb cb⟩
  refine ⟨f, ⟨fun _ _ e => e, fun _ _ => Iff.rfl, fun _ _ _ e => e, fun _ _ _ e => e⟩, ?_⟩
  intro g hg
  exact funext fun x => Subtype.ext (forced A hs hg x)

theorem OMA.solution : type_of% @OMA.S_mo_455752_c2.main := by
  intro R inst D A
  refine ⟨fun n => ⟨realize A _, stageOps A n⟩, sequential A, unionOps A,
    initial A (unionOps A) (unionLeast A), leastOps D, leastComplete A,
    initial A (leastOps D) (fun _ h => h), ?_⟩
  constructor
  · intro h x
    exact ⟨fun hx => hx _ (unionOps A) h, unionLeast A x⟩
  · intro h u hu hc
    obtain ⟨x,hx,tx⟩ := leastComplete A u (fun n => (h _).mpr (hu n)) hc
    exact ⟨x,(h _).mp hx,tx⟩

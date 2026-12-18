import OMAStatements.S_mo_319308

namespace MO319308Proof

open OMA.S_mo_319308

-- Basic algebraic helpers for CDGA and DGModule.
section Helpers

private lemma cdga_add_neg_cancel (S : CDGA) (a : S.carrier) :
    S.add a (S.neg a) = S.zero := by
  rw [S.add_comm, S.neg_add_cancel]

private lemma cdga_add_left_cancel (S : CDGA) {a b c : S.carrier}
    (h : S.add a b = S.add a c) : b = c := by
  calc b = S.add S.zero b := (S.zero_add b).symm
    _ = S.add (S.add (S.neg a) a) b := by rw [S.neg_add_cancel]
    _ = S.add (S.neg a) (S.add a b) := S.add_assoc _ _ _
    _ = S.add (S.neg a) (S.add a c) := by rw [h]
    _ = S.add (S.add (S.neg a) a) c := (S.add_assoc _ _ _).symm
    _ = S.add S.zero c := by rw [S.neg_add_cancel]
    _ = c := S.zero_add c

private lemma cdga_neg_eq_of_add_eq_zero (S : CDGA) {a b : S.carrier}
    (h : S.add a b = S.zero) : S.neg a = b :=
  cdga_add_left_cancel S (by rw [cdga_add_neg_cancel, h])

private lemma cdga_neg_zero (S : CDGA) : S.neg S.zero = S.zero :=
  cdga_neg_eq_of_add_eq_zero S (S.zero_add S.zero)

private lemma cdga_neg_neg (S : CDGA) (a : S.carrier) : S.neg (S.neg a) = a :=
  cdga_neg_eq_of_add_eq_zero S (S.neg_add_cancel a)

private lemma cdga_zero_mul (S : CDGA) (a : S.carrier) : S.mul S.zero a = S.zero := by
  apply cdga_add_left_cancel S (a := S.mul S.zero a)
  rw [← S.right_distrib, S.zero_add, S.add_zero]

private lemma cdga_mul_zero (S : CDGA) (a : S.carrier) : S.mul a S.zero = S.zero := by
  apply cdga_add_left_cancel S (a := S.mul a S.zero)
  rw [← S.left_distrib, S.zero_add, S.add_zero]

private lemma cdga_neg_mul (S : CDGA) (a b : S.carrier) :
    S.mul (S.neg a) b = S.neg (S.mul a b) := by
  symm
  apply cdga_neg_eq_of_add_eq_zero S
  rw [← S.right_distrib, cdga_add_neg_cancel, cdga_zero_mul]

private lemma cdga_mul_neg (S : CDGA) (a b : S.carrier) :
    S.mul a (S.neg b) = S.neg (S.mul a b) := by
  symm
  apply cdga_neg_eq_of_add_eq_zero S
  rw [← S.left_distrib, cdga_add_neg_cancel, cdga_mul_zero]

private lemma cdga_d_zero (S : CDGA) : S.d S.zero = S.zero := by
  apply cdga_add_left_cancel S (a := S.d S.zero)
  rw [← S.d_add, S.zero_add, S.add_zero]

private lemma cdga_d_one (S : CDGA) : S.d S.one = S.zero := by
  have h := S.leibniz S.one S.one
  rw [S.one_mul, S.mul_one, S.eps_one, S.one_mul] at h
  apply cdga_add_left_cancel S (a := S.d S.one)
  rw [S.add_zero]
  exact h.symm

private lemma cdga_d_neg (S : CDGA) (a : S.carrier) : S.d (S.neg a) = S.neg (S.d a) := by
  symm
  apply cdga_neg_eq_of_add_eq_zero S
  rw [← S.d_add, cdga_add_neg_cancel, cdga_d_zero]

private lemma cdga_eps_neg (S : CDGA) (a : S.carrier) : S.eps (S.neg a) = S.neg (S.eps a) := by
  symm
  apply cdga_neg_eq_of_add_eq_zero S
  rw [← S.eps_add, cdga_add_neg_cancel, S.eps_zero]

private lemma mod_add_neg_cancel {S : CDGA} (M : DGModule S) (x : M.carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.neg_add_cancel]

private lemma mod_add_left_cancel {S : CDGA} (M : DGModule S) {x y z : M.carrier}
    (h : M.add x y = M.add x z) : y = z := by
  calc y = M.add M.zero y := (M.zero_add y).symm
    _ = M.add (M.add (M.neg x) x) y := by rw [M.neg_add_cancel]
    _ = M.add (M.neg x) (M.add x y) := M.add_assoc _ _ _
    _ = M.add (M.neg x) (M.add x z) := by rw [h]
    _ = M.add (M.add (M.neg x) x) z := (M.add_assoc _ _ _).symm
    _ = M.add M.zero z := by rw [M.neg_add_cancel]
    _ = z := M.zero_add z

private lemma mod_neg_eq_of_add_eq_zero {S : CDGA} (M : DGModule S) {x y : M.carrier}
    (h : M.add x y = M.zero) : M.neg x = y :=
  mod_add_left_cancel M (by rw [mod_add_neg_cancel, h])

private lemma mod_zero_smul {S : CDGA} (M : DGModule S) (x : M.carrier) :
    M.smul S.zero x = M.zero := by
  apply mod_add_left_cancel M (x := M.smul S.zero x)
  rw [← M.add_smul, S.zero_add, M.add_zero]

private lemma mod_smul_zero {S : CDGA} (M : DGModule S) (r : S.carrier) :
    M.smul r M.zero = M.zero := by
  apply mod_add_left_cancel M (x := M.smul r M.zero)
  rw [← M.smul_add, M.zero_add, M.add_zero]

private lemma mod_neg_smul {S : CDGA} (M : DGModule S) (r : S.carrier) (x : M.carrier) :
    M.smul (S.neg r) x = M.neg (M.smul r x) := by
  symm
  apply mod_neg_eq_of_add_eq_zero M
  rw [← M.add_smul, cdga_add_neg_cancel, mod_zero_smul]

private lemma mod_smul_neg {S : CDGA} (M : DGModule S) (r : S.carrier) (x : M.carrier) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  symm
  apply mod_neg_eq_of_add_eq_zero M
  rw [← M.smul_add, mod_add_neg_cancel, mod_smul_zero]

private lemma hom_map_zero {S : CDGA} {M N : DGModule S} (f : DGModHom M N) :
    f.toFun M.zero = N.zero := by
  apply mod_add_left_cancel N (x := f.toFun M.zero)
  rw [← f.map_add, M.zero_add, N.add_zero]

private lemma hom_map_neg {S : CDGA} {M N : DGModule S} (f : DGModHom M N) (x : M.carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  symm
  apply mod_neg_eq_of_add_eq_zero N
  rw [← f.map_add, mod_add_neg_cancel, hom_map_zero]

private lemma cdga_eps_homog (S : CDGA) (n : Nat) (a : S.carrier) (ha : S.IsHomog n a) :
    S.IsHomog n (S.eps a) := by
  by_cases h : n % 2 = 0
  · rw [S.eps_homog_even n a h ha]; exact ha
  · have h1 : n % 2 = 1 := by omega
    rw [S.eps_homog_odd n a h1 ha]; exact S.neg_homog n a ha

end Helpers

-- Part 1: Cohomology functor
private theorem part1 (S : CDGA) (M N : DGModule S) (f : DGModHom M N) (n : Nat) :
    (∀ x, IsModCocycle M n x → IsModCocycle N n (f.toFun x)) ∧
    (∀ x, IsModCoboundary M n x → IsModCoboundary N n (f.toFun x)) ∧
    (∀ x y, ModCohomologous M n x y → ModCohomologous N n (f.toFun x) (f.toFun y)) := by
  have hcoc : ∀ x, IsModCocycle M n x → IsModCocycle N n (f.toFun x) := by
    intro x ⟨hx, hdx⟩
    exact ⟨f.map_homog n x hx, by rw [← f.map_d, hdx, hom_map_zero]⟩
  have hcob : ∀ x, IsModCoboundary M n x → IsModCoboundary N n (f.toFun x) := by
    intro x ⟨hx, h⟩
    refine ⟨f.map_homog n x hx, ?_⟩
    rcases h with ⟨hn, hx0⟩ | ⟨k, hk, y, hy, hdy⟩
    · left; exact ⟨hn, by rw [hx0, hom_map_zero]⟩
    · right; exact ⟨k, hk, f.toFun y, f.map_homog k y hy, by rw [← f.map_d, hdy]⟩
  refine ⟨hcoc, hcob, fun x y ⟨hx, hy, hxy⟩ => ?_⟩
  refine ⟨hcoc x hx, hcoc y hy, ?_⟩
  have h := hcob _ hxy
  rw [f.map_add, hom_map_neg] at h
  exact h

-- Part 2: H*(S)-module action on H*(M)
private lemma mod_coboundary_add {S : CDGA} (M : DGModule S) (n : Nat) (x y : M.carrier)
    (hx : IsModCoboundary M n x) (hy : IsModCoboundary M n y) :
    IsModCoboundary M n (M.add x y) := by
  rcases hx with ⟨hxh, hx'⟩
  rcases hy with ⟨hyh, hy'⟩
  refine ⟨M.add_homog n x y hxh hyh, ?_⟩
  rcases hx' with ⟨hn, hx0⟩ | ⟨k, hk, u, hu, hdu⟩
  · rcases hy' with ⟨_, hy0⟩ | ⟨k, hk, _, _, _⟩
    · left; exact ⟨hn, by rw [hx0, hy0, M.zero_add]⟩
    · omega
  · rcases hy' with ⟨hn, _⟩ | ⟨k', hk', v, hv, hdv⟩
    · omega
    · have hkk : k' = k := by omega
      subst k'
      right
      exact ⟨k, hk, M.add u v, M.add_homog k u v hu hv, by rw [M.d_add, hdu, hdv]⟩

private theorem part2 (S : CDGA) (M : DGModule S) (p q : Nat)
    (a a' : S.carrier) (x x' : M.carrier)
    (ha : CDGACohomologous S p a a') (hx : ModCohomologous M q x x') :
    ModCohomologous M (p + q) (M.smul a x) (M.smul a' x') := by
  rcases ha with ⟨⟨hah, hda⟩, ⟨ha'h, hda'⟩, ⟨_, hcob_a⟩⟩
  rcases hx with ⟨⟨hxh, hdx⟩, ⟨hx'h, hdx'⟩, ⟨_, hcob_x⟩⟩
  refine ⟨⟨M.smul_homog p q a x hah hxh, by rw [M.leibniz, hda, hdx, mod_zero_smul, mod_smul_zero, M.zero_add]⟩,
    ⟨M.smul_homog p q a' x' ha'h hx'h, by rw [M.leibniz, hda', hdx', mod_zero_smul, mod_smul_zero, M.zero_add]⟩, ?_⟩
  -- Rewrite a • x - a' • x' = (a - a') • x + a' • (x - x')
  have hsplit : M.add (M.smul a x) (M.neg (M.smul a' x')) =
      M.add (M.smul (S.add a (S.neg a')) x) (M.smul a' (M.add x (M.neg x'))) := by
    rw [M.add_smul, mod_neg_smul, M.smul_add, mod_smul_neg]
    calc M.add (M.smul a x) (M.neg (M.smul a' x'))
        = M.add (M.smul a x) (M.add M.zero (M.neg (M.smul a' x'))) := by rw [M.zero_add]
      _ = M.add (M.smul a x) (M.add (M.add (M.neg (M.smul a' x)) (M.smul a' x))
            (M.neg (M.smul a' x'))) := by rw [M.neg_add_cancel]
      _ = M.add (M.add (M.smul a x) (M.neg (M.smul a' x)))
            (M.add (M.smul a' x) (M.neg (M.smul a' x'))) := by
            rw [M.add_assoc, M.add_assoc]
  rw [hsplit]
  apply mod_coboundary_add
  · refine ⟨M.smul_homog p q _ x (S.add_homog p a (S.neg a') hah (S.neg_homog p a' ha'h)) hxh, ?_⟩
    rcases hcob_a with ⟨hp, h0⟩ | ⟨k, hk, b, hb, hdb⟩
    · rw [h0, mod_zero_smul]
      by_cases hq : q = 0
      · left; exact ⟨by omega, rfl⟩
      · right
        refine ⟨p + q - 1, by omega, M.zero, M.zero_homog _, ?_⟩
        -- M.d M.zero = M.zero
        have hd0 : M.d M.zero = M.zero := by
          apply mod_add_left_cancel M (x := M.d M.zero)
          rw [← M.d_add, M.zero_add, M.add_zero]
        exact hd0
    · right
      refine ⟨k + q, by omega, M.smul b x, M.smul_homog k q b x hb hxh, ?_⟩
      rw [M.leibniz, hdb, hdx, mod_smul_zero, M.add_zero]
  · refine ⟨M.smul_homog p q a' _ ha'h (M.add_homog q x (M.neg x') hxh (M.neg_homog q x' hx'h)), ?_⟩
    rcases hcob_x with ⟨hq, h0⟩ | ⟨l, hl, y, hy, hdy⟩
    · rw [h0, mod_smul_zero]
      by_cases hp : p = 0
      · left; exact ⟨by omega, rfl⟩
      · right
        refine ⟨p + q - 1, by omega, M.zero, M.zero_homog _, ?_⟩
        have hd0 : M.d M.zero = M.zero := by
          apply mod_add_left_cancel M (x := M.d M.zero)
          rw [← M.d_add, M.zero_add, M.add_zero]
        exact hd0
    · right
      refine ⟨p + l, by omega, M.smul (S.eps a') y,
        M.smul_homog p l (S.eps a') y (cdga_eps_homog S p a' ha'h) hy, ?_⟩
      rw [M.leibniz, S.d_eps, hda', S.eps_zero, cdga_neg_zero, mod_zero_smul, M.zero_add,
        S.eps_invol, hdy]

-- Part 3: Maurer-Cartan criterion and twisted S^1-bundle DGModule
private lemma twistedS1Diff_sq (S : CDGA) (e : S.carrier) (x : S.carrier × S.carrier) :
    twistedS1Diff S e (twistedS1Diff S e x) = (S.mul x.2 (S.d e), S.zero) := by
  unfold twistedS1Diff
  simp only [S.d_sq, S.d_add, S.leibniz, S.d_eps, S.eps_invol, cdga_neg_mul]
  congr 1
  rw [S.zero_add, S.add_comm (S.neg (S.mul (S.eps (S.d x.2)) e)), S.add_assoc,
    S.add_comm (S.neg (S.mul (S.eps (S.d x.2)) e)), cdga_add_neg_cancel, S.add_zero]

private def twistedS1Module (S : CDGA) (e : S.carrier)
    (he : S.IsHomog 2 e) (hde : S.d e = S.zero) : DGModule S where
  carrier := S.carrier × S.carrier
  zero := (S.zero, S.zero)
  add x y := (S.add x.1 y.1, S.add x.2 y.2)
  neg x := (S.neg x.1, S.neg x.2)
  smul r x := (S.mul r x.1, S.mul r x.2)
  d := twistedS1Diff S e
  IsHomog := twistedS1Homog S
  add_assoc x y z := by ext <;> exact S.add_assoc _ _ _
  zero_add x := by ext <;> exact S.zero_add _
  add_zero x := by ext <;> exact S.add_zero _
  add_comm x y := by ext <;> exact S.add_comm _ _
  neg_add_cancel x := by ext <;> exact S.neg_add_cancel _
  smul_add r x y := by ext <;> exact S.left_distrib _ _ _
  add_smul r s x := by ext <;> exact S.right_distrib _ _ _
  mul_smul r s x := by ext <;> exact S.mul_assoc _ _ _
  one_smul x := by ext <;> exact S.one_mul _
  d_add x y := by
    unfold twistedS1Diff
    ext
    · simp only [S.d_add, S.eps_add, S.right_distrib]
      rw [S.add_assoc, S.add_assoc]
      congr 1
      rw [← S.add_assoc (S.d y.1), S.add_comm (S.d y.1), S.add_assoc]
    · exact S.d_add _ _
  d_sq x := by
    rw [twistedS1Diff_sq, hde, cdga_mul_zero]
  leibniz r x := by
    unfold twistedS1Diff
    ext
    · simp only [S.leibniz, S.eps_mul, S.left_distrib, S.mul_assoc]
      rw [S.add_assoc]
    · exact S.leibniz r x.2
  zero_homog n := by
    unfold twistedS1Homog
    refine ⟨S.zero_homog n, ?_⟩
    cases n with
    | zero => left; exact ⟨rfl, rfl⟩
    | succ k => right; exact ⟨k, rfl, S.zero_homog k⟩
  add_homog n x y hx hy := by
    unfold twistedS1Homog at hx hy ⊢
    refine ⟨S.add_homog n x.1 y.1 hx.1 hy.1, ?_⟩
    rcases hx.2 with ⟨hn, hx2⟩ | ⟨k, hk, hxk⟩
    · rcases hy.2 with ⟨_, hy2⟩ | ⟨k, hk, _⟩
      · left; exact ⟨hn, by rw [hx2, hy2, S.zero_add]⟩
      · omega
    · rcases hy.2 with ⟨hn, _⟩ | ⟨k', hk', hyk⟩
      · omega
      · have hkk : k' = k := by omega
        subst k'
        right; exact ⟨k, hk, S.add_homog k x.2 y.2 hxk hyk⟩
  neg_homog n x hx := by
    unfold twistedS1Homog at hx ⊢
    refine ⟨S.neg_homog n x.1 hx.1, ?_⟩
    rcases hx.2 with ⟨hn, hx2⟩ | ⟨k, hk, hxk⟩
    · left; exact ⟨hn, by rw [hx2, cdga_neg_zero]⟩
    · right; exact ⟨k, hk, S.neg_homog k x.2 hxk⟩
  smul_homog p q r x hr hx := by
    unfold twistedS1Homog at hx ⊢
    refine ⟨S.mul_homog p q r x.1 hr hx.1, ?_⟩
    rcases hx.2 with ⟨hq, hx2⟩ | ⟨k, hk, hxk⟩
    · rw [hx2, cdga_mul_zero]
      by_cases hp : p = 0
      · left; exact ⟨by omega, rfl⟩
      · right; exact ⟨p + q - 1, by omega, S.zero_homog _⟩
    · right; exact ⟨p + k, by omega, S.mul_homog p k r x.2 hr hxk⟩
  d_homog n x hx := by
    unfold twistedS1Homog at hx ⊢
    unfold twistedS1Diff
    refine ⟨?_, ?_⟩
    · apply S.add_homog (n + 1) _ _ (S.d_homog n x.1 hx.1)
      rcases hx.2 with ⟨hn, hx2⟩ | ⟨k, hk, hxk⟩
      · rw [hx2, S.eps_zero, cdga_zero_mul]
        exact S.zero_homog _
      · have hmul := S.mul_homog k 2 (S.eps x.2) e (cdga_eps_homog S k x.2 hxk) he
        have hdeg : k + 2 = n + 1 := by omega
        rwa [hdeg] at hmul
    · right
      refine ⟨n, rfl, ?_⟩
      rcases hx.2 with ⟨hn, hx2⟩ | ⟨k, hk, hxk⟩
      · rw [hx2, cdga_d_zero]; exact S.zero_homog n
      · have hd := S.d_homog k x.2 hxk
        rwa [← hk] at hd

private lemma isTwistedS1Bundle_self (S : CDGA) (e : S.carrier)
    (he : S.IsHomog 2 e) (hde : S.d e = S.zero) :
    IsTwistedS1Bundle S e (twistedS1Module S e he hde) :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩

private theorem part3 (S : CDGA) (e : S.carrier) (he : S.IsHomog 2 e) :
    ((∀ x, twistedS1Diff S e (twistedS1Diff S e x) = (S.zero, S.zero)) ↔ S.d e = S.zero) ∧
    (S.d e = S.zero → ∃ M : DGModule S, IsTwistedS1Bundle S e M) := by
  constructor
  · constructor
    · intro h
      have h1 := h (S.zero, S.one)
      rw [twistedS1Diff_sq, S.one_mul] at h1
      exact congrArg Prod.fst h1
    · intro hde x
      rw [twistedS1Diff_sq, hde, cdga_mul_zero]
  · intro hde
    exact ⟨twistedS1Module S e he hde, isTwistedS1Bundle_self S e he hde⟩

-- Part 4: Euler-class gauge classification
private theorem part4 (S : CDGA) (e1 e2 : S.carrier)
    (he1 : IsCDGACocycle S 2 e1) (he2 : IsCDGACocycle S 2 e2) :
    ((∃ c, S.IsHomog 1 c ∧
        ∀ x, twistedS1Diff S e2 (gaugeMap S c x) = gaugeMap S c (twistedS1Diff S e1 x)) ↔
      CDGACohomologous S 2 e1 e2) := by
  constructor
  · rintro ⟨c, hc, hgauge⟩
    refine ⟨he1, he2, S.add_homog 2 e1 (S.neg e2) he1.1 (S.neg_homog 2 e2 he2.1), ?_⟩
    right
    refine ⟨1, rfl, c, hc, ?_⟩
    have h1 := congrArg Prod.fst (hgauge (S.zero, S.one))
    unfold twistedS1Diff gaugeMap at h1
    simp only [S.one_mul, S.zero_add, S.eps_one, cdga_d_zero, cdga_d_one, cdga_zero_mul,
      S.add_zero] at h1
    -- h1 : S.add (S.d c) e2 = e1
    calc S.d c = S.add (S.d c) S.zero := (S.add_zero _).symm
      _ = S.add (S.d c) (S.add e2 (S.neg e2)) := by rw [cdga_add_neg_cancel]
      _ = S.add (S.add (S.d c) e2) (S.neg e2) := (S.add_assoc _ _ _).symm
      _ = S.add e1 (S.neg e2) := by rw [h1]
  · rintro ⟨_, _, _, hcob⟩
    rcases hcob with ⟨h0, _⟩ | ⟨k, hk, c, hc, hdc⟩
    · omega
    · have hk1 : k = 1 := by omega
      subst hk1
      refine ⟨c, hc, fun x => ?_⟩
      unfold twistedS1Diff gaugeMap
      ext
      · simp only [S.d_add, S.leibniz]
        have hsum : S.add (S.d c) e2 = e1 := by
          rw [hdc, S.add_assoc, S.neg_add_cancel, S.add_zero]
        calc S.add (S.add (S.d x.1) (S.add (S.mul (S.d x.2) c) (S.mul (S.eps x.2) (S.d c))))
              (S.mul (S.eps x.2) e2)
            = S.add (S.d x.1) (S.add (S.mul (S.d x.2) c)
                (S.add (S.mul (S.eps x.2) (S.d c)) (S.mul (S.eps x.2) e2))) := by
                rw [S.add_assoc, S.add_assoc]
          _ = S.add (S.d x.1) (S.add (S.mul (S.d x.2) c)
                (S.mul (S.eps x.2) (S.add (S.d c) e2))) := by rw [← S.left_distrib]
          _ = S.add (S.d x.1) (S.add (S.mul (S.d x.2) c) (S.mul (S.eps x.2) e1)) := by rw [hsum]
          _ = S.add (S.d x.1) (S.add (S.mul (S.eps x.2) e1) (S.mul (S.d x.2) c)) := by
                rw [S.add_comm (S.mul (S.d x.2) c)]
          _ = S.add (S.add (S.d x.1) (S.mul (S.eps x.2) e1)) (S.mul (S.d x.2) c) :=
                (S.add_assoc _ _ _).symm
      · rfl

-- Part 5: Hopf fibration S^1 → S^3 → S^2 vs trivial bundle S^2 × S^1
private def s2CDGA : CDGA where
  carrier := Int × Int
  zero := (0, 0)
  one := (1, 0)
  add a b := (a.1 + b.1, a.2 + b.2)
  neg a := (-a.1, -a.2)
  mul a b := (a.1 * b.1, a.1 * b.2 + a.2 * b.1)
  d _ := (0, 0)
  eps a := a
  IsHomog n a := (n = 0 ∧ a.2 = 0) ∨ (n = 2 ∧ a.1 = 0) ∨ (a.1 = 0 ∧ a.2 = 0)
  add_assoc a b c := by ext <;> dsimp only <;> omega
  zero_add a := by ext <;> dsimp only <;> omega
  add_zero a := by ext <;> dsimp only <;> omega
  add_comm a b := by ext <;> dsimp only <;> omega
  neg_add_cancel a := by ext <;> dsimp only <;> omega
  mul_assoc a b c := by
    ext
    · exact Int.mul_assoc a.1 b.1 c.1
    · dsimp only
      rw [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.add_assoc]
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by
    ext
    · exact Int.mul_add a.1 b.1 c.1
    · dsimp only
      rw [Int.mul_add, Int.mul_add, Int.add_assoc, Int.add_assoc]
      congr 1
      rw [← Int.add_assoc (a.1 * c.2), Int.add_comm (a.1 * c.2), Int.add_assoc]
  right_distrib a b c := by
    ext
    · exact Int.add_mul a.1 b.1 c.1
    · dsimp only
      rw [Int.add_mul, Int.add_mul, Int.add_assoc, Int.add_assoc]
      congr 1
      rw [← Int.add_assoc (b.1 * c.2), Int.add_comm (b.1 * c.2), Int.add_assoc]
  eps_zero := rfl
  eps_one := rfl
  eps_add _ _ := rfl
  eps_mul _ _ := rfl
  eps_invol _ := rfl
  d_add _ _ := rfl
  d_sq _ := rfl
  d_eps _ := rfl
  leibniz _ _ := by ext <;> simp
  zero_homog _ := Or.inr (Or.inr ⟨rfl, rfl⟩)
  one_homog := Or.inl ⟨rfl, rfl⟩
  add_homog n a b ha hb := by
    rcases ha with ⟨rfl, ha2⟩ | ⟨rfl, ha1⟩ | ⟨ha1, ha2⟩
    · rcases hb with ⟨_, hb2⟩ | ⟨h02, _⟩ | ⟨_, hb2⟩
      · left; exact ⟨rfl, by dsimp only; omega⟩
      · omega
      · left; exact ⟨rfl, by dsimp only; omega⟩
    · rcases hb with ⟨h20, _⟩ | ⟨_, hb1⟩ | ⟨hb1, _⟩
      · omega
      · right; left; exact ⟨rfl, by dsimp only; omega⟩
      · right; left; exact ⟨rfl, by dsimp only; omega⟩
    · rcases hb with ⟨rfl, hb2⟩ | ⟨rfl, hb1⟩ | ⟨hb1, hb2⟩
      · left; exact ⟨rfl, by dsimp only; omega⟩
      · right; left; exact ⟨rfl, by dsimp only; omega⟩
      · right; right; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  neg_homog n a ha := by
    rcases ha with ⟨rfl, ha2⟩ | ⟨rfl, ha1⟩ | ⟨ha1, ha2⟩
    · left; exact ⟨rfl, by dsimp only; omega⟩
    · right; left; exact ⟨rfl, by dsimp only; omega⟩
    · right; right; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  mul_homog p q a b ha hb := by
    rcases ha with ⟨rfl, ha2⟩ | ⟨rfl, ha1⟩ | ⟨ha1, ha2⟩
    · rcases hb with ⟨rfl, hb2⟩ | ⟨rfl, hb1⟩ | ⟨hb1, hb2⟩
      · left; exact ⟨rfl, by simp [ha2, hb2]⟩
      · right; left; exact ⟨rfl, by simp [hb1]⟩
      · right; right; exact ⟨by simp [hb1], by simp [hb1, hb2]⟩
    · rcases hb with ⟨rfl, hb2⟩ | ⟨rfl, hb1⟩ | ⟨hb1, hb2⟩
      · right; left; exact ⟨rfl, by simp [ha1]⟩
      · right; right; exact ⟨by simp [ha1], by simp [ha1, hb1]⟩
      · right; right; exact ⟨by simp [ha1], by simp [ha1, hb1, hb2]⟩
    · right; right; exact ⟨by simp [ha1], by simp [ha1, ha2]⟩
  d_homog _ _ _ := Or.inr (Or.inr ⟨rfl, rfl⟩)
  eps_homog_even _ _ _ _ := rfl
  eps_homog_odd n a hodd ha := by
    rcases ha with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨ha1, ha2⟩
    · omega
    · omega
    · ext <;> simp [ha1, ha2]
  graded_comm p q a b ha hb := by
    have hcomm : (a.1 * b.1, a.1 * b.2 + a.2 * b.1) = (b.1 * a.1, b.1 * a.2 + b.2 * a.1) := by
      ext
      · exact Int.mul_comm a.1 b.1
      · rw [Int.mul_comm a.1 b.2, Int.mul_comm a.2 b.1, Int.add_comm]
    split
    · exact hcomm
    · rename_i hodd
      have hne : (p * q) % 2 ≠ 0 := by simpa using hodd
      have hp : p % 2 ≠ 0 := by
        intro hp0
        have : (p * q) % 2 = 0 := by rw [Nat.mul_mod, hp0, Nat.zero_mul, Nat.zero_mod]
        exact hne this
      rcases ha with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨ha1, ha2⟩
      · omega
      · omega
      · ext <;> simp [ha1, ha2]

private theorem part5 :
    ∃ (S : CDGA) (x : S.carrier) (M0 Mx : DGModule S),
      IsCDGACocycle S 2 x ∧
      IsTwistedS1Bundle S S.zero M0 ∧
      IsTwistedS1Bundle S x Mx ∧
      (∀ m, IsModCocycle Mx 2 m → IsModCoboundary Mx 2 m) ∧
      (∃ m0, IsModCocycle M0 2 m0 ∧ ¬ IsModCoboundary M0 2 m0) ∧
      (∀ f : DGModHom M0 Mx,
        ∃ m0, IsModCocycle M0 2 m0 ∧ ¬ IsModCoboundary M0 2 m0 ∧
          IsModCoboundary Mx 2 (f.toFun m0)) := by
  let x : s2CDGA.carrier := (0, 1)
  have hx_homog : s2CDGA.IsHomog 2 x := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hx_coc : IsCDGACocycle s2CDGA 2 x := ⟨hx_homog, rfl⟩
  let M0 : DGModule s2CDGA := twistedS1Module s2CDGA s2CDGA.zero (s2CDGA.zero_homog 2) rfl
  let Mx : DGModule s2CDGA := twistedS1Module s2CDGA x hx_homog rfl
  have hMx_all : ∀ m, IsModCocycle Mx 2 m → IsModCoboundary Mx 2 m := by
    intro m ⟨hmh, _⟩
    refine ⟨hmh, Or.inr ⟨1, rfl, ?_⟩⟩
    rcases m with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    rcases hmh with ⟨h1, h2⟩
    have ha : a = 0 := by
      rcases h1 with ⟨h20, _⟩ | ⟨_, ha0⟩ | ⟨ha0, _⟩
      · omega
      · exact ha0
      · exact ha0
    have hcd : c = 0 ∧ d = 0 := by
      rcases h2 with ⟨h20, _⟩ | ⟨k, hk, hcd'⟩
      · omega
      · have hk1 : k = 1 := by omega
        subst hk1
        rcases hcd' with ⟨h10, _⟩ | ⟨h12, _⟩ | h0
        · omega
        · omega
        · exact h0
    refine ⟨((0, 0), (b, 0)), ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inr ⟨0, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩, ?_⟩
    subst ha
    rcases hcd with ⟨rfl, rfl⟩
    show ((0 + (b * 0), 0 + (b * 1 + 0 * 0)), (0, 0)) = ((0, b), (0, 0))
    ext <;> simp
  let m0 : M0.carrier := ((0, 1), (0, 0))
  have hm0_coc : IsModCocycle M0 2 m0 :=
    ⟨⟨Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr ⟨1, rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩⟩, rfl⟩
  have hm0_not_cob : ¬ IsModCoboundary M0 2 m0 := by
    rintro ⟨_, ⟨h20, _⟩ | ⟨k, _, ⟨⟨a, b⟩, ⟨c, d⟩⟩, _, hdy⟩⟩
    · omega
    · have h0 : ((0, 0), (0, 0)) = m0 := by
        simpa [M0, twistedS1Module, twistedS1Diff, s2CDGA] using hdy
      have h1 : (0 : Int) = 1 := congrArg (fun p => p.1.2) h0
      exact absurd h1 (by decide)
  refine ⟨s2CDGA, x, M0, Mx, hx_coc,
    isTwistedS1Bundle_self s2CDGA s2CDGA.zero (s2CDGA.zero_homog 2) rfl,
    isTwistedS1Bundle_self s2CDGA x hx_homog rfl,
    hMx_all,
    ⟨m0, hm0_coc, hm0_not_cob⟩,
    fun f => ⟨m0, hm0_coc, hm0_not_cob, hMx_all (f.toFun m0) ((part1 s2CDGA M0 Mx f 2).1 m0 hm0_coc)⟩⟩

theorem main_proof : type_of% @OMA.S_mo_319308.main :=
  ⟨part1, part2, part3, part4, part5⟩

end MO319308Proof

theorem OMA.solution : type_of% @OMA.S_mo_319308.main := MO319308Proof.main_proof

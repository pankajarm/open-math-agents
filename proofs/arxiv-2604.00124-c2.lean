import OMAStatements.S_arxiv_2604_00124_c2

open OMA.S_arxiv_2604_00124_c2

private def cop {T : Type} [CommRing T] (x y : T) : Prop :=
  ∃ p q : T, p*x + q*y = 1

private theorem switch {T : Type} [CommRing T] {x y : T} (h : cop x y) : cop y x := by
  obtain ⟨p,q,e⟩ := h
  exact ⟨q,p, (add_comm _ _).trans e⟩

private theorem combine {T : Type} [CommRing T] {x z y : T}
    (h : cop x y) (k : cop z y) : cop (x*z) y := by
  obtain ⟨p,q,hp⟩ := h
  obtain ⟨r,s,hr⟩ := k
  refine ⟨p*r, p*x*s + q, ?_⟩
  rw [mul_mul_mul_comm p r x z, add_mul, mul_assoc (p*x) s y, ← add_assoc,
    ← mul_add, hr, mul_one, hp]

private theorem allFactors {K T : Type} [CommRing T] (f : K → T) (w : List K)
    (y : T) (hc : ∀ a ∈ w, cop (f a) y) : cop (factors f w) y := by
  induction w with
  | nil => exact ⟨1, 0, by rw [factors, one_mul, zero_mul, add_zero]⟩
  | cons a w ih =>
    apply combine (hc a (List.mem_cons_self ..))
    exact ih (fun b h => hc b (List.mem_cons_of_mem _ h))

private theorem oneFactor {K T : Type} [CommRing T] (f : K → T) (w : List K)
    (a : K) (ha : a ∈ w) : ∃ r, factors f w = r * f a := by
  induction w with
  | nil => cases ha
  | cons b w ih =>
    rw [factors]
    rcases List.mem_cons.mp ha with rfl | hw
    · exact ⟨factors f w, mul_comm _ _⟩
    obtain ⟨r, hr⟩ := ih hw
    exact ⟨f b * r, by rw [hr, mul_assoc]⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_00124_c2.main := by
  intro K _ h w
  constructor
  · intro hall a ha b hb
    obtain ⟨P,Q,eq⟩ := hall K (AddMonoidHom.id K) rfl (fun _ _ => rfl) 0 a 1
    change 1 = P * factors (fun u => a - 0 - u) w +
      Q * factors (fun u => 0 - a - (h-u)) w at eq
    obtain ⟨r,er⟩ := oneFactor (fun u => a - 0 - u) w a ha
    obtain ⟨s,es⟩ := oneFactor (fun u => 0 - a - (h-u)) w b hb
    rw [er, es, sub_zero, sub_self, mul_zero, mul_zero, zero_add, zero_sub,
      sub_eq_add_neg (-a), ← neg_add, ← mul_assoc, mul_neg] at eq
    exact ⟨-(Q*s), by rw [neg_mul]; exact eq.symm⟩
  · intro sep T _ c one mult x y E
    let F (a) := y - x - c a
    let G (b) := x - y - c (h-b)
    have cp : cop (factors F w) (factors G w) := by
      apply allFactors
      intro a ha
      apply switch
      apply allFactors
      intro b hb
      apply switch
      obtain ⟨d,hd⟩ := sep a ha b hb
      have sum : F a + G b = -c (a + (h-b)) := by
        unfold F G
        rw [map_add, ← neg_sub y x, sub_eq_add_neg (y-x), sub_eq_add_neg (-(y-x)),
          add_add_add_comm, add_neg_cancel, zero_add, neg_add]
      refine ⟨-c d, -c d, ?_⟩
      rw [← mul_add, sum, neg_mul_neg, ← mult, hd, one]
    obtain ⟨p,q,eh⟩ := cp
    refine ⟨E*p, E*q, ?_⟩
    change E = E*p*factors F w + E*q*factors G w
    rw [mul_assoc, mul_assoc, ← mul_add, eh, mul_one]

import OMAStatements.S_mo_104535_c2

open OMA.S_mo_104535_c2

private lemma powerUnit {q x : ℤ} (h : unitMod q x) (n : ℕ) : unitMod (q^(n+1)) x := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    obtain ⟨r,hr⟩ := h
    obtain ⟨s,hs⟩ := ih
    refine ⟨s - r*(s*x-1), ?_⟩
    rw [show (s-r*(s*x-1))*x-1 = -((s*x-1)*(r*x-1)) by ring, pow_succ q (n+1)]
    exact dvd_neg.mpr (mul_dvd_mul hs hr)

private lemma uniqueRoot {q t : ℤ} (h : unitMod q t) (u v : ℕ → ℤ)
    (hu : compatibleRoot q t u) (hv : compatibleRoot q t v) (j : ℕ) :
    q^(j+1) ∣ v j-u j := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨cu,pu⟩ := hu.2 j
  obtain ⟨cv,pv⟩ := hv.2 j
  have d : unitMod q (u j + v j - t) := by
    refine ⟨r,?_⟩
    rw [show r*(u j+v j-t)-1 = r*((u j-t)+(v j-t))+(r*t-1) by ring]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_add cu cv) _) hr
  obtain ⟨s,hs⟩ := powerUnit d j
  rw [show v j-u j = s*((v j^2-t*v j+q)-(u j^2-t*u j+q)) -
    (s*(u j+v j-t)-1)*(v j-u j) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_sub pv pu) _) (dvd_mul_of_dvd_left hs _)

private def rootSeq (q t r : ℤ) : ℕ → ℤ
  | 0 => t
  | n+1 =>
    let x := rootSeq q t r n
    x-r*(x^2-t*x+q)

private lemma rootProperty {q t r : ℤ} (hr : q ∣ r*t-1) :
    compatibleRoot q t (rootSeq q t r) := by
  let u := rootSeq q t r
  have update (n) : u (n+1) = u n - r*((u n)^2-t*u n+q) := by
    unfold u
    rw [rootSeq]
  have good (n) : q ∣ u n-t ∧ q^(n+1) ∣ (u n)^2-t*u n+q := by
    induction n with
    | zero =>
      have e : u 0 = t := rfl
      rw [e,show t^2-t*t+q = q by ring]
      simp
    | succ n ih =>
      let g := (u n)^2-t*u n+q
      have qg : q ∣ g := dvd_trans (dvd_pow_self q (Nat.succ_ne_zero n)) ih.2
      rw [update]
      constructor
      · rw [sub_right_comm]
        exact dvd_sub ih.1 (dvd_mul_of_dvd_right qg _)
      change q^(n+1+1) ∣ (u n-r*g)^2-t*(u n-r*g)+q
      rw [show (u n-r*g)^2-t*(u n-r*g)+q =
        g*(r^2*g-2*r*(u n-t)-(r*t-1)) by unfold g; ring, pow_succ q (n+1)]
      exact mul_dvd_mul ih.2 (dvd_sub (dvd_sub (dvd_mul_of_dvd_right qg _)
        (dvd_mul_of_dvd_right ih.1 _)) hr)
  refine ⟨?_,good⟩
  intro j n le
  induction le with
  | refl => simp
  | @step n le ih =>
    change q^(j+1) ∣ u (n+1)-u j
    rw [update,sub_right_comm]
    exact dvd_sub ih (dvd_mul_of_dvd_right
      (dvd_trans (pow_dvd_pow q (Nat.succ_le_succ le)) (good n).2) _)

private lemma ratio {q t : ℤ} {u a : ℕ → ℤ} (hu : compatibleRoot q t u) (ha : ASD q t a)
    (n : ℕ) : q^(n+1) ∣ a (n+1)-u n*a n := by
  induction n with
  | zero =>
    rw [Nat.zero_add,pow_one,show a 1-u 0*a 0 = (a 1-t*a 0)-(u 0-t)*a 0 by ring]
    exact dvd_sub ha.1 (dvd_mul_of_dvd_left (hu.2 0).1 _)
  | succ n ih =>
    let x := u (n+1)
    have d : q^(n+1) ∣ a (n+1)-x*a n := by
      rw [show a (n+1)-x*a n = a (n+1)-u n*a n-(x-u n)*a n by ring]
      exact dvd_sub ih (dvd_mul_of_dvd_left (hu.1 n (n+1) (Nat.le_succ _)) _)
    have e : q^(n+2) ∣ (a (n+1)-x*a n)*(x-t) := by
      rw [pow_succ q (n+1)]
      exact mul_dvd_mul d (hu.2 (n+1)).1
    change q^(n+2) ∣ a (n+2)-x*a (n+1)
    rw [show a (n+2)-x*a (n+1) = (a (n+2)-t*a (n+1)+q*a n) -
      (a (n+1)-x*a n)*(x-t) - (x^2-t*x+q)*a n by ring]
    exact dvd_sub (dvd_sub (ha.2 n) e) (dvd_mul_of_dvd_left (hu.2 (n+1)).2 _)

theorem OMA.solution : type_of% @OMA.S_mo_104535_c2.main := by
  intro p w _ _ q t ht
  obtain ⟨r,hr⟩ := ht
  let u := rootSeq q t r
  have hu : compatibleRoot q t u := rootProperty hr
  refine ⟨u,hu,fun v hv => uniqueRoot ⟨r,hr⟩ u v hu hv,?_⟩
  intro a ha h0 n
  have units (i) : unitMod q (a i) := by
    induction i with
    | zero => exact h0
    | succ i ih =>
      obtain ⟨s,hs⟩ := ih
      have close : q ∣ a (i+1)-t*a i := by
        rw [show a (i+1)-t*a i = a (i+1)-u i*a i+(u i-t)*a i by ring]
        exact dvd_add (dvd_trans (dvd_pow_self q (Nat.succ_ne_zero _)) (ratio hu ha i))
          (dvd_mul_of_dvd_left (hu.2 i).1 _)
      refine ⟨r*s,?_⟩
      rw [show r*s*a (i+1)-1 = r*s*(a (i+1)-t*a i) + (r*t-1)*(s*a i) + (s*a i-1) by ring]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right close _) (dvd_mul_of_dvd_left hr _)) hs
  refine ⟨powerUnit (units n) n,?_⟩
  intro j le
  rw [show a (n+1)-u j*a n = a (n+1)-u n*a n+(u n-u j)*a n by ring]
  exact dvd_add (dvd_trans (pow_dvd_pow q (Nat.succ_le_succ le)) (ratio hu ha n))
    (dvd_mul_of_dvd_left (hu.1 j n le) _)

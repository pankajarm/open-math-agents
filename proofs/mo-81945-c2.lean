import OMAStatements.S_mo_81945_c2
import Mathlib.Tactic.Ring

open OMA.S_mo_81945_c2

variable {K G : Type} [Field K] [Group G] {A B : G → Mat K}

private lemma conjugateTrace (hA : representation A) (g h : G) :
    tr (A (h*g*h⁻¹)) = tr (A g) := by
  have cyclic (X Y : Mat K) : tr (mm X Y) = tr (mm Y X) := by
    simp only [tr, mm]
    ring
  rw [hA.2, cyclic, ← hA.2, ← mul_assoc, inv_mul_cancel, one_mul]

private lemma diagonals {u v : K} {z : G}
    (hA : representation A) (hB : representation B)
    (ht : ∀ g, tr (A g) = tr (B g))
    (h : u ≠ v) (az : A z = diag u v) (bz : B z = diag u v) (g : G) :
    (A g).a = (B g).a ∧ (A g).d = (B g).d := by
  have e := ht g
  unfold tr at e
  have f := ht (z*g)
  rw [hA.2,hB.2,az,bz] at f
  simp only [tr,mm,diag,zero_mul,zero_add,add_zero] at f
  have a : (A g).a = (B g).a := by
    apply sub_eq_zero.mp
    suffices eq : (u-v) * ((A g).a-(B g).a) = 0 from
      (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr h)
    calc
      _ = (u*(A g).a + v*(A g).d) - (u*(B g).a + v*(B g).d) -
          v * (((A g).a + (A g).d) - ((B g).a + (B g).d)) := by ring
      _ = 0 := by rw [e,f]; ring
  rw [a] at e
  exact ⟨a,add_left_cancel e⟩

private lemma matchEntries (ha : balanced A) (hb : balanced B)
    (prod : ∀ g h, (A g).b * (A h).c = (B g).b * (B h).c) :
    ∃ r : K, r ≠ 0 ∧ ∀ g, r * (A g).b = (B g).b ∧ (A g).c = r * (B g).c := by
  by_cases zero : ∀ g, (A g).b = 0
  · have zc := ha.mp zero
    have zero' (g : G) : (B g).b = 0 := by
      by_contra hg
      have hc (h : G) : (B h).c = 0 := by
        have e := prod g h
        rw [zero,zero_mul] at e
        exact (mul_eq_zero.mp e.symm).resolve_left hg
      exact hg (hb.mpr hc g)
    exact ⟨1,one_ne_zero,fun g => by simp [zero g,zc g,zero' g,hb.mp zero' g]⟩
  obtain ⟨x,hx⟩ := Classical.not_forall.mp zero
  obtain ⟨y,hy⟩ := Classical.not_forall.mp (mt ha.mpr zero)
  have hn : (B x).b * (B y).c ≠ 0 := by
    rw [← prod]
    exact mul_ne_zero hx hy
  have nx : (B x).b ≠ 0 := left_ne_zero_of_mul hn
  have ny : (B y).c ≠ 0 := right_ne_zero_of_mul hn
  let r := (B x).b / (A x).b
  have er : (A x).b * r = (B x).b := mul_div_cancel₀ _ hx
  have ec (g : G) : (A g).c = r * (B g).c := by
    apply mul_left_cancel₀ hx
    rw [prod,← mul_assoc,er]
  refine ⟨r,div_ne_zero nx hx,fun g => ⟨?_,ec g⟩⟩
  apply mul_right_cancel₀ ny
  rw [mul_comm r, mul_assoc, ← ec, prod]

theorem OMA.solution : type_of% @OMA.S_mo_81945_c2.main := by
  intro K G _ _ _ _ _ A B S hA hB ba bb ca cb dense localTr z u v h az bz
  have traceGlobal : tr ∘ A = tr ∘ B := by
    apply Continuous.ext_on dense ca cb
    rintro _ ⟨g,hg,k,rfl⟩
    exact (conjugateTrace hA g k).trans ((localTr _ hg).trans (conjugateTrace hB g k).symm)
  have ht : ∀ g, tr (A g) = tr (B g) := fun g => congrFun traceGlobal g
  have hd := diagonals hA hB ht h az bz
  have products (g y : G) : (A g).b * (A y).c = (B g).b * (B y).c := by
    have e := (hd (g*y)).1
    rw [hA.2,hB.2] at e
    simp only [mm,(hd g).1,(hd y).1] at e
    exact add_left_cancel e
  obtain ⟨r,hr,off⟩ := matchEntries ba bb products
  refine ⟨ht,r,hr,?_⟩
  intro g
  simp only [mm,diag,zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,
    (hd g).1,(hd g).2,(off g).1,(off g).2]
  simp only [mul_comm]

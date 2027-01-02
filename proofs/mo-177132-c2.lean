import OMAStatements.S_mo_177132_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

open OMA.S_mo_177132_c2

theorem OMA.solution : type_of% @OMA.S_mo_177132_c2.main := by
  intro g T X d r L p hr h0 tri small cover same
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨r-d x, sub_pos.mpr hx, ?_⟩
    intro y hy
    have a := tri (y - x) (0 - x)
    rw [show y - x - (0 - x) = y by abel] at a
    change d x < r at hx
    change d y < r
    linarith [tri 0 x]
  · intro q
    obtain ⟨t,x,e⟩ := cover q
    exact ⟨t,x,0,by rwa [h0],by simpa [chart] using e⟩
  · intro t x v w hv hw eq
    have z := ((same t t (x+v) (x+w)).mp eq).2
    rw [show x + v - (x+w) = v - w by abel] at z
    exact sub_eq_zero.mp (small _ z (by linarith [tri v w]))
  · intro t x P op v hv
    obtain ⟨ε,he,hh⟩ := op t (x+v) hv
    refine ⟨ε,he,?_⟩
    intro w hw
    apply hh (x+w)
    rwa [show x+w - (x+v) = w-v by abel]
  · intro t x P op u a ha
    obtain ⟨v,hv,eq⟩ := ha
    obtain ⟨e,z⟩ := (same t u (x+v) a).mp eq
    obtain ⟨ε,he,hh⟩ := op v hv
    refine ⟨ε,he,?_⟩
    intro b hb
    refine ⟨v + (b-a), hh _ ?_, (same t u _ _).mpr ⟨e, ?_⟩⟩
    · rwa [show v + (b-a) - v = b-a by abel]
    · rwa [show x + (v+(b-a)) - b = x+v-a by abel]
  · intro t u x y v w hv hw eq a b ha hb
    obtain ⟨e,z⟩ := (same t u (x+v) (y+w)).mp eq
    constructor
    · intro g'
      have z' := ((same t u (x+a) (y+b)).mp g').2
      have m := L.sub_mem z' z
      rw [show x+a-(y+b)-(x+v-(y+w)) = (a-v)-(b-w) by abel] at m
      have h := sub_eq_zero.mp (small _ m
        (by linarith [tri (a-v) (b-w), tri a v, tri b w]))
      calc
        b = (b-w)+w := by abel
        _ = a+(w-v) := by rw [← h]; abel
    · intro eb
      apply (same t u _ _).mpr
      refine ⟨e, ?_⟩
      rwa [eb, show x+a-(y+(a+(w-v))) = x+v-(y+w) by abel]

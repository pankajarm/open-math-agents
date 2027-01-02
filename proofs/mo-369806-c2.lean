import OMAStatements.S_mo_369806_c2
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_369806_c2

theorem OMA.solution : type_of% @OMA.S_mo_369806_c2.main := by
  intro G X B Y Z _ _ _ p f q inv torsor equiv onto orbit
  have fixed (g : G) (y : Y) : q (g • y) = q y :=
    ((orbit y _).mpr ⟨g,rfl⟩).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · let r := fun z => Classical.choose (onto z)
    have rep (z : Z) : q (r z) = z := Classical.choose_spec (onto z)
    refine ⟨fun z => p (f (r z)), ?_, ?_⟩
    · intro y
      obtain ⟨g,hg⟩ := (orbit y (r (q y))).mp (rep (q y)).symm
      change p (f (r (q y))) = p (f y)
      rw [← hg, equiv, inv]
    · intro d hd
      funext z
      exact (congrArg d (rep z).symm).trans (hd (r z))
  · intro d hd
    have lift (x : X) (z : Z) (h : p x = d z) : ∃! y, f y = x ∧ q y = z := by
      obtain ⟨v,rfl⟩ := onto z
      obtain ⟨g,hg,uniq⟩ := torsor (f v) x ((hd v).symm.trans h.symm)
      refine ⟨g • v, ⟨(equiv g v).trans hg, fixed g v⟩, ?_⟩
      rintro y ⟨a,b⟩
      obtain ⟨k,rfl⟩ := (orbit v y).mp b.symm
      have kg := uniq k ((equiv k v).symm.trans a)
      rw [kg]
    exact ⟨lift, fun s hs z => lift (s (d z)) z (hs (d z))⟩
  · intro s t hs ht
    have each (i : B) := torsor (s i) (t i) ((hs i).trans (ht i).symm)
    refine ⟨fun i => Classical.choose (each i).exists,
      fun i => Classical.choose_spec (each i).exists, ?_⟩
    intro b hb
    funext i
    exact (each i).unique (hb i) (Classical.choose_spec (each i).exists)
  · intro s t u a b c ha hb hc
    constructor
    · intro i
      have e : p (s i) = p (u i) := by rw [← hc i, inv]
      apply (torsor _ _ e).unique (hc i)
      rw [mul_smul, ha i, hb i]
    · intro i y eq
      exact ⟨by rw [equiv, eq, ha i], fixed _ _⟩

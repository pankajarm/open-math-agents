import OMAStatements.S_mo_71384_c2
import Mathlib.Data.Fintype.Prod
open OMA.S_mo_71384_c2
namespace FreeOrbit
variable {G : Type} [Group G] [Fintype G]
def free (G : Type) [Group G] [Fintype G] : FinG G :=
  ⟨regular G, inferInstanceAs (Fintype G)⟩
def point (G : Type) [Group G] : FinG G :=
  ⟨⟨Unit, fun _ x => x, fun _ => rfl, fun _ _ _ => rfl⟩, inferInstanceAs (Fintype Unit)⟩
def pair (G : Type) [Group G] [Fintype G] : FinG G :=
  ⟨⟨G × G, fun g x => (g*x.1,g*x.2), fun _ => Prod.ext (one_mul _) (one_mul _),
    fun _ _ _ => Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)⟩, inferInstanceAs (Fintype (G × G))⟩

def constant0 (X : GSet G) (n : ℤ) : H0 (discrete X) :=
  ⟨fun _ => n, fun _ _ => rfl, fun _ => rfl⟩

def onFree (G : Type) [Group G] [Fintype G] (n : ℤ) : Values (free G) :=
  Quot.mk _ ⟨fun _ => 0, fun _ _ => rfl, fun _ => zero_add _, constant0 (regular G) n,
    fun g (x : G) h e => False.elim (h (mul_right_cancel (show g*x = 1*x from
      e.trans (one_mul x).symm)))⟩

omit [Fintype G] in
lemma vanished [Nontrivial G] (u : Values (point G)) :
    ∀ x, readVertex u x = 0 := by
  refine Quot.inductionOn u ?_
  obtain ⟨g,hg⟩ := exists_ne (1:G)
  exact fun c x => c.rel g x hg rfl

def forget (G : Type) [Group G] [Fintype G] : Arrow (free G) (point G) :=
  ⟨fun _ => (), fun _ _ => rfl⟩

def p1 (G : Type) [Group G] [Fintype G] : Arrow (pair G) (free G) :=
  ⟨Prod.fst, fun _ _ => rfl⟩
def p2 (G : Type) [Group G] [Fintype G] : Arrow (pair G) (free G) :=
  ⟨Prod.snd, fun _ _ => rfl⟩

def translate (g : G) : Arrow (free G) (free G) :=
  ⟨fun (x : G) => x*g, fun a (x : G) => mul_assoc a x g⟩
def tile (g : G) : Arrow (free G) (pair G) :=
  ⟨fun (x : G) => (x,x*g), fun a (x : G) => Prod.ext rfl (mul_assoc a x g)⟩

lemma decomposition (p : (pair G).carrier) :
    ∃! z : G × (free G).carrier, (tile z.1).fn z.2 = p := by
  change ∃! z : G × G, (z.2,z.2*z.1) = p
  rcases p with ⟨x,y⟩
  refine ⟨(x⁻¹*y,x), Prod.ext rfl (mul_inv_cancel_left x y), ?_⟩
  rintro ⟨g,k⟩ h
  change (k,k*g) = (x,y) at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  exact Prod.ext (inv_mul_cancel_left _ _).symm rfl

lemma contradictionSpan [Nontrivial G] (A : SpanAction G) : False := by
  let u := onFree G 1
  let a := trivialMap (free G).toGSet
  let q := forget G
  have pull := A.comp a q q a (p1 G) (p2 G) (p1 G) (p2 G)
    (fun _ => rfl) (fun i j _ =>
      ⟨(i,j), ⟨rfl,rfl⟩, fun _ h => Prod.ext h.1 h.2⟩)
    (fun _ => rfl) (fun _ => rfl) u
  have hz : readVertex (A.run (p1 G) (p2 G) u) (1 : G) = 0 := by
    rw [← pull]
    exact (A.graph q (A.run q a u) (1:G)).trans (vanished _ _)
  have add := A.sum (p1 G) (p2 G) tile (fun _ : G => a) translate
    decomposition (fun _ _ => rfl) (fun _ _ => rfl) u (1 : G)
  have one (i : G) :
      readVertex (A.run a (translate i) u) (1:G) = 1 :=
    A.graph (translate i) u (1:G)
  rw [hz] at add
  simp only [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at add
  exact (ne_of_gt Fintype.card_pos) (Int.ofNat_inj.mp add.symm)

end FreeOrbit

open FreeOrbit

theorem OMA.solution : type_of% @OMA.S_mo_71384_c2.main := by
  intro G _ _ _
  refine ⟨⟨constant0 (regular G) 0, constant0 (regular G) 1, ?_⟩,
    ⟨onFree G 0, onFree G 1, ?_⟩, ⟨contradictionSpan⟩⟩
  · intro e
    exact zero_ne_one (α := ℤ) (congrArg (fun v => v.val (1:G)) e)
  · intro e
    exact zero_ne_one (α := ℤ) (congrArg (fun v : Values (free G) => readVertex v (1:G)) e)

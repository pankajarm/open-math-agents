import OMAStatements.S_oeis_a305312_c2
import Mathlib

namespace F4P.A305312

open OMA.S_oeis_a305312_c2

/-- The bound on the largest member. -/
def N : ℕ := 10 ^ 10

/-- All sorted Markoff triples with largest member at most N. -/
def L : List (ℕ × ℕ × ℕ) :=
  [(1, 1, 1), (1, 1, 2), (1, 2, 5), (1, 5, 13), (2, 5, 29), (1, 13, 34), (1, 34, 89), (2, 29, 169),
   (5, 13, 194), (1, 89, 233), (5, 29, 433), (1, 233, 610), (2, 169, 985), (13, 34, 1325),
   (1, 610, 1597), (5, 194, 2897), (1, 1597, 4181), (2, 985, 5741), (5, 433, 6466),
   (13, 194, 7561), (34, 89, 9077), (1, 4181, 10946), (29, 169, 14701), (1, 10946, 28657),
   (2, 5741, 33461), (29, 433, 37666), (5, 2897, 43261), (13, 1325, 51641), (89, 233, 62210),
   (1, 28657, 75025), (5, 6466, 96557), (34, 1325, 135137), (2, 33461, 195025), (1, 75025, 196418),
   (13, 7561, 294685), (233, 610, 426389), (169, 985, 499393), (1, 196418, 514229),
   (5, 43261, 646018), (34, 9077, 925765), (2, 195025, 1136689), (29, 14701, 1278818),
   (1, 514229, 1346269), (5, 96557, 1441889), (194, 2897, 1686049), (13, 51641, 2012674),
   (89, 9077, 2423525), (610, 1597, 2922509), (29, 37666, 3276509), (1, 1346269, 3524578),
   (194, 7561, 4400489), (2, 1136689, 6625109), (169, 14701, 7453378), (433, 6466, 8399329),
   (1, 3524578, 9227465), (5, 646018, 9647009), (13, 294685, 11485154), (34, 135137, 13782649),
   (89, 62210, 16609837), (985, 5741, 16964653), (1597, 4181, 20031170), (5, 1441889, 21531778),
   (1, 9227465, 24157817), (2, 6625109, 38613965), (233, 62210, 43484701), (433, 37666, 48928105),
   (1, 24157817, 63245986), (13, 2012674, 78442645), (34, 925765, 94418953),
   (29, 1278818, 111242465), (4181, 10946, 137295677), (5, 9647009, 144059117),
   (1, 63245986, 165580141), (1325, 51641, 205272962), (2, 38613965, 225058681),
   (169, 499393, 253191266), (29, 3276509, 285018617), (233, 426389, 298045301),
   (5, 21531778, 321534781), (2897, 43261, 375981346), (1, 165580141, 433494437),
   (13, 11485154, 447626321), (1325, 135137, 537169541), (5741, 33461, 576298801),
   (89, 2423525, 647072098), (610, 426389, 780291637), (10946, 28657, 941038565),
   (194, 1686049, 981277621), (1, 433494437, 1134903170), (2, 225058681, 1311738121),
   (34, 13782649, 1405695061), (985, 499393, 1475706146), (6466, 96557, 1873012681),
   (5, 144059117, 2151239746), (194, 4400489, 2561077037), (1, 1134903170, 2971215073),
   (13, 78442645, 3057250481), (169, 7453378, 3778847945), (89, 16609837, 4434764269),
   (5, 321534781, 4801489937), (610, 2922509, 5348189873), (28657, 75025, 6449974274),
   (7561, 294685, 6684339842), (2, 1311738121, 7645370045), (1, 2971215073, 7778742049),
   (34, 94418953, 9629807441), (29, 111242465, 9676815637)]

/-- The two forward moves of (a, b, c) stay in L while the new largest member is at most N. -/
def closedB : Bool :=
  L.all (fun t => match t with
    | (a, b, c) =>
      (!decide (3 * b * c - a ≤ N) || decide ((b, c, 3 * b * c - a) ∈ L)) &&
      (!decide (3 * a * c - b ≤ N) || decide ((a, c, 3 * a * c - b) ∈ L)))

/-- Distinct members of L have distinct largest members. -/
def uniqB : Bool :=
  L.all (fun t => L.all (fun s => match t, s with
    | (a, b, c), (a', b', c') => !decide (c = c') || (decide (a = a') && decide (b = b'))))

lemma closedB_true : closedB = true := by decide +kernel

lemma uniqB_true : uniqB = true := by decide +kernel

lemma closed1 (a b c : ℕ) (h : (a, b, c) ∈ L) (hN : 3 * b * c - a ≤ N) :
    (b, c, 3 * b * c - a) ∈ L := by
  have := List.all_eq_true.mp closedB_true (a, b, c) h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at this
  obtain ⟨h1, _⟩ := this
  rcases h1 with h1 | h1
  · exact absurd hN h1
  · exact h1

lemma closed2 (a b c : ℕ) (h : (a, b, c) ∈ L) (hN : 3 * a * c - b ≤ N) :
    (a, c, 3 * a * c - b) ∈ L := by
  have := List.all_eq_true.mp closedB_true (a, b, c) h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at this
  obtain ⟨_, h2⟩ := this
  rcases h2 with h2 | h2
  · exact absurd hN h2
  · exact h2

lemma uniq (a b c a' b' : ℕ) (h : (a, b, c) ∈ L) (h' : (a', b', c) ∈ L) : a = a' ∧ b = b' := by
  have := List.all_eq_true.mp (List.all_eq_true.mp uniqB_true (a, b, c) h) (a', b', c) h'
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true,
    decide_eq_true_eq] at this
  rcases this with h1 | h1
  · exact (h1 trivial).elim
  · exact h1

/-- Vieta descent. -/
lemma descent (x y m : ℕ) (hx : 0 < x) (hxy : x ≤ y) (hym : y ≤ m) (h3 : 3 ≤ m)
    (hM : x ^ 2 + y ^ 2 + m ^ 2 = 3 * x * y * m) :
    ∃ m' : ℕ, 0 < m' ∧ m' ≤ y ∧ y < m ∧ m' + m = 3 * x * y ∧
      x ^ 2 + y ^ 2 + m' ^ 2 = 3 * x * y * m' := by
  have hMz : (x:ℤ) ^ 2 + (y:ℤ) ^ 2 + (m:ℤ) ^ 2 = 3 * x * y * m := by exact_mod_cast hM
  have hxz : (1:ℤ) ≤ x := by exact_mod_cast hx
  have hxyz : (x:ℤ) ≤ y := by exact_mod_cast hxy
  have hymz : (y:ℤ) ≤ m := by exact_mod_cast hym
  have h3z : (3:ℤ) ≤ m := by exact_mod_cast h3
  have hle : m ≤ 3 * x * y := by
    by_contra hc
    push Not at hc
    have hcz : (3 * x * y : ℤ) < m := by exact_mod_cast hc
    nlinarith
  refine ⟨3 * x * y - m, ?_, ?_, ?_, by omega, ?_⟩
  · have hprod : ((3 * x * y - m : ℕ) : ℤ) * m = (x:ℤ) ^ 2 + (y:ℤ) ^ 2 := by
      push_cast [hle]; nlinarith
    by_contra hc
    have h0 : 3 * x * y - m = 0 := by omega
    rw [h0] at hprod
    push_cast at hprod
    nlinarith
  · have hylt : (y:ℤ) < m := by
      by_contra hc
      have hyeq : (y:ℤ) = m := by linarith
      rw [hyeq] at hMz
      nlinarith
    have key : ((y:ℤ) - (3 * x * y - m)) * ((y:ℤ) - m) = 2 * y ^ 2 + x ^ 2 - 3 * x * y ^ 2 := by
      nlinarith
    have hneg : 2 * (y:ℤ) ^ 2 + x ^ 2 - 3 * x * y ^ 2 ≤ 0 := by nlinarith
    have : ((3 * x * y - m : ℕ) : ℤ) ≤ y := by
      push_cast [hle]
      nlinarith
    exact_mod_cast this
  · by_contra hc
    have hyeq : y = m := by omega
    have hyz : (y:ℤ) = m := by exact_mod_cast hyeq
    rw [hyz] at hMz
    nlinarith
  · have : ((x ^ 2 + y ^ 2 + (3 * x * y - m) ^ 2 : ℕ) : ℤ) = ((3 * x * y * (3 * x * y - m) : ℕ) : ℤ) := by
      push_cast [hle]
      nlinarith
    exact_mod_cast this

lemma small (x y m : ℕ) (hx : 0 < x) (hxy : x ≤ y) (hym : y ≤ m) (h2 : m ≤ 2)
    (hM : x ^ 2 + y ^ 2 + m ^ 2 = 3 * x * y * m) : (x, y, m) ∈ L := by
  have hx2 : x ≤ 2 := by omega
  have hy2 : y ≤ 2 := by omega
  interval_cases m <;> interval_cases y <;> interval_cases x <;> simp_all [L]

lemma complete : ∀ m x y : ℕ, 0 < x → x ≤ y → y ≤ m → m ≤ N →
    x ^ 2 + y ^ 2 + m ^ 2 = 3 * x * y * m → (x, y, m) ∈ L := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x y hx hxy hym hmN hM
    rcases Nat.lt_or_ge m 3 with h | h
    · exact small x y m hx hxy hym (by omega) hM
    · obtain ⟨m', hm'0, hm'y, hym', hsum, hM'⟩ := descent x y m hx hxy hym h hM
      have hm : m = 3 * x * y - m' := by omega
      rcases Nat.le_total m' x with hc | hc
      · have hP : (m', x, y) ∈ L := ih y hym' m' x hm'0 hc hxy (by omega) (by
          have := hM'; ring_nf at this ⊢; linarith)
        have := closed1 m' x y hP (by omega)
        rw [← hm] at this
        exact this
      · have hP : (x, m', y) ∈ L := ih y hym' x m' hx hc hm'y (by omega) (by
          have := hM'; ring_nf at this ⊢; linarith)
        have := closed2 x m' y hP (by omega)
        rw [← hm] at this
        exact this

end F4P.A305312

theorem OMA.solution : type_of% @OMA.S_oeis_a305312_c2.main := by
  intro x y x' y' m hmN hx hxy hym hM hx' hxy' hym' hM'
  have h1 := F4P.A305312.complete m x y hx hxy hym hmN hM
  have h2 := F4P.A305312.complete m x' y' hx' hxy' hym' hmN hM'
  exact F4P.A305312.uniq x y m x' y' h1 h2

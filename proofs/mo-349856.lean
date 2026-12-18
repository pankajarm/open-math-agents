import OMAStatements.S_mo_349856
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_349856

theorem finSum_eq : ∀ (b : Nat) (v : Fin b → Nat), finSum b v = ∑ i, v i
  | 0, v => by simp [finSum]
  | b + 1, v => by
    rw [finSum, finSum_eq, Fin.sum_univ_castSucc]
    rfl

def ev (b c : Nat) : Fin b → Nat := fun i => if i.val = 0 then c else 0

theorem finSum_ev (b c : Nat) (hb : 1 ≤ b) : finSum b (ev b c) = c := by
  rw [finSum_eq]
  unfold ev
  rw [Finset.sum_eq_single ⟨0, hb⟩]
  · simp
  · intro j _ hj
    have : j.val ≠ 0 := fun e => hj (Fin.ext e)
    simp [this]
  · simp

/-! Pillar 1 -/

theorem p1a (b : Nat) (x : FockMonomial b) :
    orbToFock (fockToOrb x) = x ∧
    (fockToOrb x).sector.symDeg = x.tDegree ∧
    (fockToOrb x).sector.numCycles = x.order := by
  refine ⟨?_, rfl, rfl⟩
  cases x; rfl

theorem p1b (b : Nat) (y : OrbBasisElem b) :
    fockToOrb (orbToFock y) = y ∧
    (orbToFock y).tDegree = y.sector.symDeg ∧
    (orbToFock y).order = y.sector.numCycles := by
  obtain ⟨⟨mults, nt⟩, cohom, hlen, hdeg⟩ := y
  have h : cohom.map (finSum b) = mults := by
    apply List.ext_getElem
    · simp [hlen]
    · intro j h1 h2
      simp only [List.getElem_map]
      exact hdeg j (by simpa using h1)
  subst h
  exact ⟨rfl, rfl, rfl⟩

theorem sd0 (b : Nat) : symDim b 0 = 1 := by cases b <;> simp [symDim]

theorem sd1 : ∀ b : Nat, symDim b 1 = b
  | 0 => by simp [symDim]
  | b + 1 => by
    rw [symDim, sd1 b, sd0]

theorem sd2 : ∀ b : Nat, 2 * symDim b 2 = b * (b + 1)
  | 0 => by simp [symDim]
  | b + 1 => by
    rw [symDim, sd1, Nat.mul_add, sd2 b]
    ring

theorem sd3 : ∀ b : Nat, 6 * symDim b 3 = b * (b + 1) * (b + 2)
  | 0 => by simp [symDim]
  | b + 1 => by
    rw [symDim]
    have h2 := sd2 (b + 1)
    rw [Nat.mul_add, sd3 b]
    nlinarith [h2]

theorem p1c (b : Nat) :
    sectorDim b [] = 1 ∧
    sectorDim b [1] = b ∧
    2 * (sectorDim b [2] + sectorDim b [0, 1]) = b * (b + 3) ∧
    6 * (sectorDim b [3] + sectorDim b [1, 1] + sectorDim b [0, 0, 1]) =
      b * (b + 1) * (b + 2) + 6 * b * b + 6 * b := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [sectorDim, sd1, Nat.mul_one]
  · simp only [sectorDim, sd0, sd1, Nat.mul_one, Nat.one_mul]
    nlinarith [sd2 b]
  · simp only [sectorDim, sd0, sd1, Nat.mul_one, Nat.one_mul]
    nlinarith [sd3 b]

/-! Pillar 2 -/

theorem natFact_pos : ∀ m, 0 < natFact m
  | 0 => by decide
  | m + 1 => Nat.mul_pos (Nat.succ_pos m) (natFact_pos m)

theorem cp_pos : ∀ (s : Nat) (l : List Nat), 1 ≤ s → 0 < centralizerProd s l
  | _, [], _ => Nat.one_pos
  | s, m :: rest, hs => by
    unfold centralizerProd
    exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hs) (natFact_pos m))
      (cp_pos (s + 1) rest (by omega))

theorem ws_ls : ∀ (o : Nat) (l : List Nat),
    weightedSum (o + 1) l = ageDoubleAux 1 o l + listSum l
  | _, [] => rfl
  | o, m :: rest => by
    unfold weightedSum ageDoubleAux listSum
    rw [ws_ls (o + 1) rest]
    ring

theorem age_n : ∀ (n o : Nat) (l : List Nat), ageDoubleAux n o l = n * ageDoubleAux 1 o l
  | _, _, [] => rfl
  | n, o, m :: rest => by
    unfold ageDoubleAux
    rw [age_n n (o + 1) rest]
    ring

theorem ws_rep : ∀ (n s : Nat) (l : List Nat),
    weightedSum s (List.replicate n 0 ++ l) = weightedSum (s + n) l
  | 0, s, l => rfl
  | n + 1, s, l => by
    rw [List.replicate_succ, List.cons_append, weightedSum, ws_rep n (s + 1) l]
    rw [Nat.mul_zero, Nat.zero_add, Nat.add_assoc, Nat.add_comm 1 n]

theorem ls_rep : ∀ (n : Nat) (l : List Nat),
    listSum (List.replicate n 0 ++ l) = listSum l
  | 0, l => rfl
  | n + 1, l => by
    rw [List.replicate_succ, List.cons_append, listSum, ls_rep n l, Nat.zero_add]

theorem cp_rep : ∀ (n s : Nat) (l : List Nat),
    centralizerProd s (List.replicate n 0 ++ l) = centralizerProd (s + n) l
  | 0, s, l => rfl
  | n + 1, s, l => by
    rw [List.replicate_succ, List.cons_append, centralizerProd, cp_rep n (s + 1) l]
    rw [pow_zero, Nat.add_assoc, Nat.add_comm 1 n]
    show 1 * 1 * _ = _
    rw [Nat.one_mul, Nat.one_mul]

theorem age_rep : ∀ (k n o : Nat) (l : List Nat),
    ageDoubleAux n o (List.replicate k 0 ++ l) = ageDoubleAux n (o + k) l
  | 0, n, o, l => rfl
  | k + 1, n, o, l => by
    rw [List.replicate_succ, List.cons_append, ageDoubleAux, age_rep k n (o + 1) l]
    rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_add, Nat.add_assoc, Nat.add_comm 1 k]

theorem ws1 (l : List Nat) : weightedSum 1 l = ageDoubleAux 1 0 l + listSum l := ws_ls 0 l

theorem age_id (n : Nat) (lam : CycleProfile) :
    lam.ageDouble n = n * (lam.symDeg - lam.numCycles) := by
  unfold CycleProfile.ageDouble CycleProfile.symDeg CycleProfile.numCycles
  rw [age_n, ws1]
  congr 1
  omega

theorem p2 :
    (∀ lam : CycleProfile, 0 < lam.centralizerOrder)
      ∧ (∀ (r : Nat), 1 ≤ r →
          (singleCycleProfile r).symDeg = r ∧
          (singleCycleProfile r).numCycles = 1 ∧
          (singleCycleProfile r).centralizerOrder = r ∧
          ∀ n : Nat, (singleCycleProfile r).ageDouble n = n * (r - 1))
      ∧ (∀ (m : Nat) (hm : 1 ≤ m),
          (untwistedProfile m hm).symDeg = m ∧
          (untwistedProfile m hm).numCycles = m ∧
          (untwistedProfile m hm).centralizerOrder = natFact m)
      ∧ (∀ (n : Nat) (lam : CycleProfile),
          lam.ageDouble n = n * (lam.symDeg - lam.numCycles))
      ∧ (∀ (n : Nat), 1 ≤ n → ∀ lam : CycleProfile,
          lam.ageDouble n = 0 ↔ lam.symDeg = lam.numCycles) := by
  refine ⟨fun lam => cp_pos 1 _ le_rfl, ?_, ?_, age_id, ?_⟩
  · intro r hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · show weightedSum 1 (List.replicate (r - 1) 0 ++ [1]) = r
      rw [ws_rep]
      show (1 + (r - 1)) * 1 + 0 = r
      omega
    · show listSum (List.replicate (r - 1) 0 ++ [1]) = 1
      rw [ls_rep]; rfl
    · show centralizerProd 1 (List.replicate (r - 1) 0 ++ [1]) = r
      rw [cp_rep]
      show (1 + (r - 1)) ^ 1 * natFact 1 * 1 = r
      rw [pow_one]
      show (1 + (r - 1)) * 1 * 1 = r
      omega
    · intro n
      show ageDoubleAux n 0 (List.replicate (r - 1) 0 ++ [1]) = n * (r - 1)
      rw [age_rep]
      show n * ((0 + (r - 1)) * 1) + 0 = n * (r - 1)
      rw [Nat.zero_add, Nat.mul_one, Nat.add_zero]
  · intro m hm
    refine ⟨?_, ?_, ?_⟩
    · show 1 * m + 0 = m
      omega
    · show m + 0 = m
      omega
    · show 1 ^ m * natFact m * 1 = natFact m
      rw [one_pow, Nat.one_mul, Nat.mul_one]
  · intro n hn lam
    have hws := ws1 lam.mults
    rw [age_id]
    unfold CycleProfile.symDeg CycleProfile.numCycles
    rw [hws]
    constructor
    · intro h
      rcases Nat.mul_eq_zero.mp h with h | h
      · omega
      · omega
    · intro h
      have : ageDoubleAux 1 0 lam.mults = 0 := by omega
      rw [this]; simp

/-! Pillar 4 -/

theorem ls_zero : ∀ (l : List Nat), listSum l = 0 → ∀ a ∈ l, a = 0
  | [], _ => by simp
  | m :: rest, h => by
    unfold listSum at h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · exact ls_zero rest (by omega) a ha

theorem age1_zero : ∀ (o : Nat) (l : List Nat), 1 ≤ o → ageDoubleAux 1 o l = 0 →
    ∀ a ∈ l, a = 0
  | _, [], _, _ => by simp
  | o, m :: rest, ho, h => by
    unfold ageDoubleAux at h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · have : o * a = 0 := by omega
      rcases Nat.mul_eq_zero.mp this with h' | h'
      · omega
      · exact h'
    · exact age1_zero (o + 1) rest (by omega) (by omega) a ha

theorem order_eq (b : Nat) (x : FockMonomial b) :
    x.tDegree = ageDoubleAux 1 0 (x.rows.map (finSum b)) + x.order := ws1 _

theorem p4a (b : Nat) (x : FockMonomial b) :
    x.order ≤ x.tDegree ∧ (x.order = x.tDegree ↔ x.rows.length ≤ 1) := by
  rw [order_eq]
  refine ⟨by omega, ?_⟩
  obtain ⟨rows, nt⟩ := x
  simp only
  rcases List.eq_nil_or_concat rows with h | ⟨L, z, h⟩
  · subst h; simp [ageDoubleAux]
  · rw [List.concat_eq_append] at h
    subst h
    have hz := nt z (List.getLast?_concat)
    cases L with
    | nil =>
      simp [ageDoubleAux]
    | cons r0 L' =>
      simp only [List.cons_append, List.length_cons, List.length_append]
      constructor
      · intro h
        exfalso
        have h0 : ageDoubleAux 1 0 ((r0 :: (L' ++ [z])).map (finSum b)) = 0 := by omega
        rw [List.map_cons, ageDoubleAux, Nat.zero_mul, Nat.mul_zero, Nat.zero_add] at h0
        have h1 := age1_zero 1 ((L' ++ [z]).map (finSum b)) le_rfl h0 (finSum b z) (by simp)
        exact hz h1
      · intro h; omega

theorem p4b (b k d : Nat) (hb : 1 ≤ b) (hk : 1 ≤ k) (hkd : k ≤ d) :
    ∃ x : FockMonomial b, x.order = k ∧ x.tDegree = d := by
  rcases Nat.eq_or_lt_of_le hkd with h | h
  · subst h
    refine ⟨⟨[ev b k], ?_⟩, ?_, ?_⟩
    · intro last hl
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl
      rw [finSum_ev b k hb]; omega
    · show listSum ([ev b k].map (finSum b)) = k
      simp [listSum, finSum_ev b k hb]
    · show weightedSum 1 ([ev b k].map (finSum b)) = k
      simp [weightedSum, finSum_ev b k hb]
  · refine ⟨⟨ev b (k - 1) :: (List.replicate (d - k - 1) (ev b 0) ++ [ev b 1]), ?_⟩, ?_, ?_⟩
    · intro last hl
      rw [← List.cons_append, List.getLast?_concat] at hl
      simp only [Option.some.injEq] at hl
      subst hl
      rw [finSum_ev b 1 hb]; omega
    · show listSum ((ev b (k - 1) :: (List.replicate (d - k - 1) (ev b 0) ++ [ev b 1])).map
        (finSum b)) = k
      rw [List.map_cons, List.map_append, List.map_replicate, finSum_ev b _ hb, finSum_ev b _ hb,
        List.map_singleton, finSum_ev b _ hb, listSum, ls_rep]
      show k - 1 + (1 + 0) = k
      omega
    · show weightedSum 1 ((ev b (k - 1) :: (List.replicate (d - k - 1) (ev b 0) ++ [ev b 1])).map
        (finSum b)) = d
      rw [List.map_cons, List.map_append, List.map_replicate, finSum_ev b _ hb, finSum_ev b _ hb,
        List.map_singleton, finSum_ev b _ hb, weightedSum, ws_rep]
      show 1 * (k - 1) + ((1 + 1 + (d - k - 1)) * 1 + 0) = d
      omega

/-! Pillar 3 -/

theorem p3a (b d : Nat) (hb : 1 ≤ b) :
    ∃ inj : Nat → FockWithZero b,
      (∀ m, (inj m).tDegree = d) ∧ (∀ m1 m2, inj m1 = inj m2 → m1 = m2) := by
  have hx : ∃ x : FockMonomial b, x.tDegree = d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exact ⟨fockEmpty b, by rw [h]; rfl⟩
    · obtain ⟨x, _, hx⟩ := p4b b 1 d hb le_rfl h
      exact ⟨x, hx⟩
  obtain ⟨x, hx⟩ := hx
  refine ⟨fun m => ⟨fun _ => m, x⟩, fun m => hx, ?_⟩
  intro m1 m2 h
  have := congrArg (fun z : FockWithZero b => z.zeroExp ⟨0, hb⟩) h
  exact this

theorem p3b (b : Nat) (x : FockMonomial b) (h : x.tDegree = 0) : x = fockEmpty b := by
  rw [order_eq] at h
  obtain ⟨rows, nt⟩ := x
  have h0 : listSum (rows.map (finSum b)) = 0 := by
    have : FockMonomial.order ⟨rows, nt⟩ = listSum (rows.map (finSum b)) := rfl
    omega
  rcases List.eq_nil_or_concat rows with hr | ⟨L, z, hr⟩
  · subst hr; rfl
  · exfalso
    rw [List.concat_eq_append] at hr
    subst hr
    have hz := nt z (List.getLast?_concat)
    exact hz (ls_zero _ h0 (finSum b z) (by simp))

theorem solution' : type_of% @OMA.S_mo_349856.main :=
  ⟨⟨p1a, p1b, p1c⟩, p2, ⟨p3a, p3b⟩, ⟨p4a, p4b⟩⟩

end OMA.S_mo_349856

theorem OMA.solution : type_of% @OMA.S_mo_349856.main := OMA.S_mo_349856.solution'

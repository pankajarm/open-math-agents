import OMAStatements.S_arxiv_2607_17547_c2
import Mathlib

namespace OMAProof.S_arxiv_2607_17547_c2

open OMA.S_arxiv_2607_17547_c2

theorem miss2 (h : ℕ) (hh : 0 < h) (L : Fin (2*h) → Fin (2*h) → Fin (2*h)) (δ : ℕ → ℕ → ℤ)
    (hL : ∀ a b, ∃ q : ℤ, ((L a b : ℕ) : ℤ) = (a : ℕ) + (b : ℕ) + δ a b + 2 * h * q)
    (T : Fin (2*h) → Fin (2*h)) (hT : IsTransversal L T) (hi lo : ℕ → ℤ)
    (h1 : ∀ r : Fin (2*h), δ r (T r) ≤ hi r) (h2 : ∀ r : Fin (2*h), lo r ≤ δ r (T r))
    (s1 : ∑ a ∈ Finset.range (2*h), hi a < h) (s2 : -(h:ℤ) < ∑ a ∈ Finset.range (2*h), lo a) : False := by
  choose q hq using fun r => hL r (T r)
  have e1 : ∑ r, ((L r (T r) : ℕ) : ℤ) = ∑ r : Fin (2*h), ((r : ℕ) : ℤ) :=
    Equiv.sum_comp (Equiv.ofBijective _ hT.2) (fun r : Fin (2*h) => ((r : ℕ) : ℤ))
  have e2 : ∑ r, ((T r : ℕ) : ℤ) = ∑ r : Fin (2*h), ((r : ℕ) : ℤ) :=
    Equiv.sum_comp (Equiv.ofBijective _ hT.1) (fun r : Fin (2*h) => ((r : ℕ) : ℤ))
  have e3 : 2 * ∑ r : Fin (2*h), ((r : ℕ) : ℤ) = 2 * h * (2 * h - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℤ)) (2*h)]
    have := Finset.sum_range_id_mul_two (2*h)
    have h' : ((∑ i ∈ Finset.range (2*h), i : ℕ) : ℤ) * 2 = ((2*h*(2*h-1) : ℕ) : ℤ) := by exact_mod_cast this
    push_cast [Nat.cast_sub (show 1 ≤ 2*h by omega)] at h'
    linarith
  simp_rw [hq] at e1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, e2, ← Finset.mul_sum] at e1
  have b1 : ∑ r : Fin (2*h), δ r (T r) ≤ ∑ a ∈ Finset.range (2*h), hi a := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_le_sum fun r _ => h1 r
  have b2 : ∑ a ∈ Finset.range (2*h), lo a ≤ ∑ r : Fin (2*h), δ r (T r) := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_le_sum fun r _ => h2 r
  set Q := ∑ r, q r
  set D := ∑ r : Fin (2*h), δ r (T r)
  have hD : D = h * (1 - 2 * h - 2 * Q) := by linarith
  have hh' : (0:ℤ) < h := by exact_mod_cast hh
  have k1 : (1 - 2 * (h:ℤ) - 2 * Q) < 1 := by nlinarith
  have k2 : -1 < (1 - 2 * (h:ℤ) - 2 * Q) := by nlinarith
  omega

/-- what has to be shown for one order -/
def Good (n : ℕ) : Prop := ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ (∃ T, IsTransversal L T) ∧
    (∀ T T', IsTransversal L T → IsTransversal L T' → ∃ r, T r = T' r) ∧
    ¬ ∃ r c, ∀ T, IsTransversal L T → T r = c

theorem finish {n : ℕ} (L : Fin n → Fin n → Fin n) (hL : IsLatin L) (r c : Fin 3 → Fin n)
    (hm : ∀ T, IsTransversal L T → ∀ i j, i ≠ j → T (r i) ≠ c i → T (r j) ≠ c j → False)
    (T0 T1 T2 : Fin n → Fin n) (t0 : IsTransversal L T0) (t1 : IsTransversal L T1) (t2 : IsTransversal L T2)
    (hc : ∀ x, T0 x = T1 x → T0 x = T2 x → False) : Good n := by
  refine ⟨L, hL, ⟨T0, t0⟩, ?_, ?_⟩
  · intro T T' h h'
    by_contra hne
    push Not at hne
    have a1 := hm T h
    have a2 := hm T' h'
    have hx : ∀ i, T (r i) ≠ c i ∨ T' (r i) ≠ c i := by
      intro i; by_contra hh; push Not at hh; exact hne (r i) (hh.1.trans hh.2.symm)
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    have a01 := a1 0 1 (by decide); have a02 := a1 0 2 (by decide); have a12 := a1 1 2 (by decide)
    have b01 := a2 0 1 (by decide); have b02 := a2 0 2 (by decide); have b12 := a2 1 2 (by decide)
    tauto
  · rintro ⟨x, y, h⟩
    exact hc x ((h T0 t0).trans (h T1 t1).symm) ((h T0 t0).trans (h T2 t2).symm)

/-! ### the four small orders -/

def dg (code : List ℕ) (a b : ℕ) : ℕ := code.getD a 0 / 8 ^ b % 8

def LS (h : ℕ) (hh : 2 ≤ h) (code : List ℕ) (a b : Fin (2*h)) : Fin (2*h) :=
  ⟨(a.val + b.val + dg code a b + (2*h-3)) % (2*h), Nat.mod_lt _ (by omega)⟩

/-- helper for inverting a row or a column -/
def IS (h : ℕ) (hh : 2 ≤ h) (code : List ℕ) (a s : Fin (2*h)) : Fin (2*h) :=
  ⟨(s.val + 4*h + dg code a s - a.val - 3) % (2*h), Nat.mod_lt _ (by omega)⟩

theorem small (h : ℕ) (hh : 2 ≤ h) (code cr cc : List ℕ) (r c : Fin 3 → Fin (2*h)) (hi : Fin 3 → Fin 3 → List ℕ) (lo : List ℕ)
    (l1 : ∀ a s : Fin (2*h), LS h hh code a (IS h hh cr a s) = s)
    (l2 : ∀ b s : Fin (2*h), LS h hh code (IS h hh cc b s) b = s)
    (hhi : ∀ i j, i ≠ j → ∀ a b : Fin (2*h), ¬ (a = r i ∧ b = c i) → ¬ (a = r j ∧ b = c j) →
      dg code a b ≤ (hi i j).getD a 0)
    (hlo : ∀ a b : Fin (2*h), lo.getD a 0 ≤ dg code a b)
    (shi : ∀ i j, i ≠ j → ∑ a ∈ Finset.range (2*h), (hi i j).getD a 0 < 7 * h)
    (slo : 5 * h < ∑ a ∈ Finset.range (2*h), lo.getD a 0)
    (T0 T1 T2 : Fin (2*h) → Fin (2*h))
    (t0 : (∀ x y, T0 x = T0 y → x = y) ∧ ∀ x y, LS h hh code x (T0 x) = LS h hh code y (T0 y) → x = y)
    (t1 : (∀ x y, T1 x = T1 y → x = y) ∧ ∀ x y, LS h hh code x (T1 x) = LS h hh code y (T1 y) → x = y)
    (t2 : (∀ x y, T2 x = T2 y → x = y) ∧ ∀ x y, LS h hh code x (T2 x) = LS h hh code y (T2 y) → x = y)
    (hc : ∀ x, T0 x = T1 x → T0 x = T2 x → False) : Good (2*h) := by
  have bij : ∀ f : Fin (2*h) → Fin (2*h), (∀ x y, f x = f y → x = y) → Function.Bijective f := fun f hf =>
    Finite.injective_iff_bijective.1 fun x y => hf x y
  refine finish (LS h hh code) ⟨fun a => Finite.surjective_iff_bijective.1 fun s => ⟨_, l1 a s⟩,
    fun b => Finite.surjective_iff_bijective.1 fun s => ⟨_, l2 b s⟩⟩ r c ?_ T0 T1 T2
    ⟨bij _ t0.1, bij _ t0.2⟩ ⟨bij _ t1.1, bij _ t1.2⟩ ⟨bij _ t2.1, bij _ t2.2⟩ hc
  intro T hT i j hij hi1 hj1
  refine miss2 h (by omega) (LS h hh code) (fun a b => (dg code a b : ℤ) - 3) ?_ T hT
    (fun a => ((hi i j).getD a 0 : ℤ) - 3) (fun a => (lo.getD a 0 : ℤ) - 3) ?_ ?_ ?_ ?_
  · intro a b
    have := Nat.div_add_mod (a.val + b.val + dg code a b + (2*h-3)) (2*h)
    refine ⟨1 - ((a.val + b.val + dg code a b + (2*h-3)) / (2*h) : ℕ), ?_⟩
    have e : ((LS h hh code a b : ℕ) : ℤ) = ((a.val + b.val + dg code a b + (2*h-3)) % (2*h) : ℕ) := rfl
    rw [e]
    have h3 : ((2*h-3 : ℕ) : ℤ) = 2*h - 3 := by omega
    have := congrArg (Nat.cast : ℕ → ℤ) this
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_add, h3] at this
    push_cast at this ⊢
    linarith
  · intro x
    have := hhi i j hij x (T x) (by rintro ⟨rfl, h⟩; exact hi1 h) (by rintro ⟨rfl, h⟩; exact hj1 h)
    try simp only
    omega
  · intro x
    have := hlo x (T x)
    try simp only
    omega
  · have := shi i j hij
    rw [Finset.sum_sub_distrib]; simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : ((∑ a ∈ Finset.range (2*h), (hi i j).getD a 0 : ℕ) : ℤ) < 7 * h := by exact_mod_cast this
    push_cast at this ⊢; linarith
  · rw [Finset.sum_sub_distrib]; simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (5 * h : ℤ) < ((∑ a ∈ Finset.range (2*h), lo.getD a 0 : ℕ) : ℤ) := by exact_mod_cast slo
    push_cast at this ⊢; linarith

def toF (n : ℕ) (hn : 0 < n) (l : List ℕ) (x : Fin n) : Fin n := ⟨l.getD x 0 % n, Nat.mod_lt _ hn⟩
def code28 : List ℕ := [13202237522140712034846451, 13202237522140712257313059, 3377316575431345100593291, 3377316575431345113473739, 13202237522139801870875371, 13202237522140713094101739, 3377316575431773391467211, 3377316575431826149782219, 13202237522144560547805931, 8289777048782180335859419, 3377316575431344996004555, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635]

def cr28 : List ℕ := [3377316575431336628389579, 7675719489616693185815641, 13202237522140713093617899, 8903834607955371598403421, 3377316435046061138817739, 7675719489836105872021081, 13202237536175007523060459, 8903834734086939972327261, 3377833084265408863449803, 8289260539951964759111387, 13202237522140712257108715, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635, 8289777048786028626556635]

def cc28 : List ℕ := [8289777048786028626556635, 8289777048786011677951339, 8289777048786028626553051, 8289777048784943916340955, 8289777048786028622599899, 8289777048716547013392091, 8289777048785968482334427, 8289777044347985266063067, 8289777048719620949522139, 8289776764250983280522971, 8289777048539738021934811, 8289758854796743017346779, 8289776635017812861892315, 8289129268406603070944987, 8289260539951964759111387, 8215236310158475745146587, 8289777048786028626556635, 3519169776622644216313563, 8289777048786028626556635, 12455921451674495095781067, 8289777048786028626556635, 4123635239970947522736873, 8289777048786028626556635, 12456084878297773116275277, 8289777048786028626556635, 4134094543860740834366313, 8289777048786028626556635, 13125480327244545060559437]

def hi28 (i j : Fin 3) : List ℕ := if i.val + j.val = 1 then [6, 5, 3, 3, 6, 5, 3, 3, 5, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] else if i.val + j.val = 2 then [6, 5, 3, 3, 6, 5, 4, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
  else [6, 5, 4, 3, 6, 5, 3, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]

def lo28 : List ℕ := [3, 3, 1, 1, 3, 3, 1, 1, 3, 2, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]

def tr28_0 : List ℕ := [8, 21, 14, 26, 5, 11, 7, 6, 9, 13, 20, 24, 15, 12, 1, 23, 17, 19, 16, 18, 25, 0, 10, 27, 2, 3, 22, 4]

def tr28_1 : List ℕ := [1, 11, 3, 12, 9, 23, 4, 6, 19, 13, 14, 17, 15, 24, 7, 10, 20, 16, 0, 21, 25, 18, 26, 27, 2, 22, 5, 8]

def tr28_2 : List ℕ := [1, 19, 3, 22, 12, 17, 7, 0, 5, 24, 8, 2, 11, 16, 26, 15, 10, 27, 21, 9, 18, 6, 14, 25, 13, 20, 23, 4]

theorem good28 : Good 28 :=
  small 14 (by omega) code28 cr28 cc28 ![2, 6, 9] ![3, 7, 13] hi28 lo28
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (toF 28 (by omega) tr28_0) (toF 28 (by omega) tr28_1) (toF 28 (by omega) tr28_2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def code30 : List ℕ := [844943201417005584232695539, 844943201417005584455162147, 216148260827606079848880267, 216148260827606079861760715, 844943201417004674068724459, 844943201417005585291950827, 216148260827606508139754187, 216148260827606560898069195, 848268559275891476608805622, 530545731122301983808927451, 216148260827606079744291531, 527220373263423788236474064, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667]

def cr30 : List ℕ := [216148260827606071376676555, 491246047335468363068286041, 844943201417005585291466987, 569845414909143308662069085, 216148260687220795887104715, 491246047335687775754491481, 844943201431039879720909547, 569845415035274877035992925, 60460614933813436795879624, 530545214613471768232179419, 844943201417005584454957803, 686233893524932538915481822, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667, 530545731122305832099624667]

def cc30 : List ℕ := [530545731122305806380152539, 530545731122305634762392939, 530545731122305832099621083, 530545731122304747389408987, 530545731122200485137831643, 530545731121497478672594651, 530545731122305771955402459, 530545731117867788739131099, 530545730690738285125154523, 530545727811351837160617691, 530545731122059541495002843, 530545712928316546490414811, 530543963279871054038546139, 530545083341926406544013019, 530433648705313972864005851, 529677832814556178822313691, 530545731122305832099624667, 525775123850142447689381595, 67224910754999200893482715, 689454380435866832931239640, 530545731122305832099624667, 797178972907167686129989323, 530545731122305832099623134, 263912655358140641455212777, 530545731122305832099624667, 797189432211057479445690957, 530545731122305832093345499, 264582050807087413616087913, 530545731122305832099624667, 840030740943650900559583821]

def hi30 (i j : Fin 3) : List ℕ := if i.val + j.val = 1 then [6, 5, 3, 3, 6, 5, 3, 3, 6, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] else if i.val + j.val = 2 then [6, 5, 3, 3, 6, 5, 4, 3, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
  else [6, 5, 4, 3, 6, 5, 3, 3, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]

def lo30 : List ℕ := [3, 3, 1, 1, 3, 3, 1, 1, 3, 2, 1, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]

def tr30_0 : List ℕ := [1, 27, 24, 2, 12, 15, 7, 22, 9, 13, 8, 10, 0, 18, 23, 26, 20, 16, 6, 28, 25, 19, 17, 5, 3, 21, 29, 11, 4, 14]

def tr30_1 : List ℕ := [8, 21, 3, 28, 12, 25, 4, 2, 27, 13, 16, 17, 6, 0, 20, 1, 9, 10, 11, 23, 24, 14, 15, 29, 26, 5, 7, 18, 19, 22]

def tr30_2 : List ℕ := [5, 19, 3, 18, 9, 23, 7, 26, 15, 1, 8, 21, 17, 4, 10, 24, 12, 2, 13, 16, 25, 22, 20, 27, 29, 0, 11, 14, 6, 28]

theorem good30 : Good 30 :=
  small 15 (by omega) code30 cr30 cc30 ![2, 6, 9] ![3, 7, 13] hi30 lo30
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (toF 30 (by omega) tr30_0) (toF 30 (by omega) tr30_1) (toF 30 (by omega) tr30_2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def code32 : List ℕ := [54076364890688357404895037171, 54076364890688357405117503779, 13833488692966789103739246731, 13833488692966789103752127179, 54076364890688356494731066091, 54076364890688357405954292459, 13833488692966789532030120651, 13833488692966789584788435659, 54076364890688361253407996651, 33954926791827569406085281499, 13833488692966789103634657995, 54076364890688357405117299435, 33954926791827573254375978715, 13833488692966789103634657995, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715]

def cr32 : List ℕ := [13833488692966789095267043019, 31439747029469975235546391641, 54076364890688357405953808619, 36470106554185171280736671581, 13833488692826403819777471179, 31439747029470194648232597081, 54076364890702391700383251179, 36470106554311302849110595421, 13833489209475623167502103243, 33954926275318739190508533467, 54076364890688357405117299435, 31439747029469975235533313625, 33954926791827573254375978715, 36470106554185171273218643805, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715, 33954926791827573254375978715]

def cc32 : List ℕ := [33954926791827573254375978715, 33954926791827564578773304683, 33954926791827573254375975131, 33954926791827018015805363931, 33954926791827573254372021979, 33954926791792037925697271515, 33954926791827573194231756507, 33954926789553320998820755163, 33954926791827506846698944219, 33954926646274928628567226075, 33954926791827326963771356891, 33954917476474570819152754395, 33954926791413805038611314395, 33954331125870352253523441371, 33954926275318739190508533467, 33916771087771084882491324123, 33954926791827573254375978715, 31512961732212317453758084827, 33954926791827573254375978715, 36125488004979877201918670553, 33954926791827573254375978715, 14414519405046350710020355677, 33954926791827573254375978715, 51019454266058731912319309643, 33954926791827573254375978715, 16890409942921001053133853417, 33954926791827573254375978715, 51020123661507678684495264333, 33954926791827573254375978715, 16933251251653594472394953577, 33954926791827573254375978715, 53761967420393657517205674573]

def hi32 (i j : Fin 3) : List ℕ := if i.val + j.val = 1 then [6, 5, 3, 3, 6, 5, 3, 3, 5, 4, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] else if i.val + j.val = 2 then [6, 5, 3, 3, 6, 5, 4, 3, 5, 3, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
  else [6, 5, 4, 3, 6, 5, 3, 3, 5, 3, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]

def lo32 : List ℕ := [3, 3, 1, 1, 3, 3, 1, 1, 3, 2, 1, 3, 3, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]

def tr32_0 : List ℕ := [8, 17, 30, 12, 5, 1, 7, 2, 9, 13, 28, 21, 19, 20, 15, 3, 6, 11, 24, 18, 25, 14, 4, 16, 29, 23, 10, 22, 31, 27, 0, 26]

def tr32_1 : List ℕ := [5, 21, 3, 28, 9, 11, 14, 30, 29, 13, 24, 15, 7, 0, 12, 10, 16, 26, 18, 25, 22, 6, 27, 31, 17, 4, 20, 8, 19, 1, 23, 2]

def tr32_2 : List ℕ := [1, 25, 3, 30, 5, 17, 7, 14, 19, 16, 6, 29, 18, 4, 26, 11, 31, 22, 23, 13, 0, 10, 12, 20, 27, 2, 28, 8, 9, 21, 15, 24]

theorem good32 : Good 32 :=
  small 16 (by omega) code32 cr32 cc32 ![2, 6, 9] ![3, 7, 13] hi32 lo32
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (toF 32 (by omega) tr32_0) (toF 32 (by omega) tr32_1) (toF 32 (by omega) tr32_2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def code34 : List ℕ := [3460887353004054873913282127715, 1609715047908862732066941154965, 1609715047908862732066941154979, 2012143809886078415073086113489, 3460887353004054815661759019755, 1609715047908862763334302782740, 1609715047908862763334302840084, 2012143809886078410789885908569, 3460887353003816217423108815595, 1609715047908990834447530149140, 1609715047908990834447765030164, 2012143809886060866801846556249, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787]

def cr34 : List ℕ := [885343276349874502097087338123, 2736515581445066644561903596322, 1609715047908862732547977488596, 3460887353004054873913282128107, 885343276340889787169820685003, 2736515581446091463600038881442, 1609715047917061284920705500436, 3460887353003816217429685484267, 885192537837856610240829371083, 2736532775056455171515718707362, 1609852596801105855284595737876, 3460883349012441116079106734827, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787, 2173115314676964688280062637787]

def cc34 : List ℕ := [2173115314676964688270665102059, 2173115314676964688264086825123, 2173115314676964687678620408091, 2173115314676964687257610860251, 2173115314676964649780237952731, 2173115314676964622798051718875, 2173115314676962225246241142491, 2173115314676960501336569132763, 2173115314676680856156580460251, 2173115314675940119364835849947, 2173115314674820973211388065499, 2173115314676910750637650458331, 2173115312909535983234859251419, 2173115314676964622859120785115, 2173115314649346152458980538075, 2173114409753483221444019992283, 2173115314031171019713270363867, 2173115313579115451716515772123, 2172651952525802593374150964955, 2173115244414613548213063235291, 2162280694162351161293541324507, 2154696459802121692402976405211, 1479699601741698961142698587867, 994308602687012952146543752923, 3429931295036216605370078836434, 2788521761013817665537046329036, 1479699643062405686252094207147, 994308672932214384832516305699, 3429933939561447012371398470354, 2788526256706709357439289706700, 1479868892677151734336550778027, 994596397277282666576092476195, 3440765914905194089776619006674, 2806940614791079389028164618444]

def hi34 (i j : Fin 3) : List ℕ := if i.val + j.val = 1 then [6, 4, 4, 3, 6, 4, 4, 3, 6, 5, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] else if i.val + j.val = 2 then [6, 4, 4, 3, 6, 5, 4, 3, 6, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
  else [6, 5, 4, 3, 6, 4, 4, 3, 6, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]

def lo34 : List ℕ := [3, 2, 2, 0, 3, 2, 2, 0, 3, 2, 2, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]

def tr34_0 : List ℕ := [10, 20, 1, 27, 14, 4, 16, 29, 15, 8, 26, 33, 3, 28, 0, 13, 17, 12, 21, 24, 11, 30, 2, 23, 18, 25, 6, 7, 31, 32, 5, 9, 22, 19]

def tr34_1 : List ℕ := [7, 0, 32, 6, 14, 28, 5, 15, 12, 8, 4, 27, 21, 18, 26, 13, 31, 1, 11, 22, 16, 33, 17, 9, 2, 20, 24, 3, 23, 19, 29, 30, 10, 25]

def tr34_2 : List ℕ := [10, 0, 16, 25, 8, 4, 2, 31, 18, 32, 30, 5, 14, 11, 7, 12, 19, 23, 21, 17, 24, 13, 3, 28, 9, 6, 22, 29, 26, 1, 27, 15, 20, 33]

theorem good34 : Good 34 :=
  small 17 (by omega) code34 cr34 cc34 ![1, 5, 9] ![0, 4, 8] hi34 lo34
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (toF 34 (by omega) tr34_0) (toF 34 (by omega) tr34_1) (toF 34 (by omega) tr34_2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-! ### the family for orders at least 36 -/

def g0 (a b : ℕ) : ℕ :=
  if a % 5 = 0 then (if 4*(a/5)+1 ≤ b ∧ b ≤ 4*(a/5)+4 then a+1 else if b % 4 = 1 then a+4 else a)
  else if a % 5 = 1 then (if b = 4*(a/5)+1 then a+3 else if 4*(a/5)+2 ≤ b ∧ b ≤ 4*(a/5)+4 then a-1 else a)
  else if a % 5 = 4 then (if b % 4 = 1 then a-4 else a)
  else a

def g2 (a b : ℕ) : ℕ :=
  if a % 5 = 0 then (if b = 4*(a/5)+3 ∨ b = 4*(a/5)+4 then a+1
    else if (b % 4 = 1 ∧ 4*(a/5)+5 ≤ b) ∨ (b % 4 = 3 ∧ b < 4*(a/5)+3) then a+4 else a)
  else if a % 5 = 1 then (if b = 4*(a/5)+2 then a+3 else if 4*(a/5)+3 ≤ b ∧ b ≤ 4*(a/5)+5 then a-1 else a)
  else if a % 5 = 4 then (if b = 4*(a/5)+2 ∨ b = 4*(a/5)+5 then a-3
    else if (b % 4 = 1 ∧ 4*(a/5)+9 ≤ b) ∨ (b % 4 = 3 ∧ b < 4*(a/5)+3) then a-4 else a)
  else a

def red (b : ℕ) : ℕ := if b < 17 then b else 17 + (b - 17) % 4

theorem g0_red (a b : ℕ) (ha : a < 15) : g0 a b = g0 a (red b) := by
  unfold red
  split_ifs with h
  · rfl
  · interval_cases a <;> simp only [g0] <;> norm_num <;> split_ifs <;> omega

theorem g2_red (a b : ℕ) (ha : a < 15) : g2 a b = g2 a (red b) := by
  unfold red
  split_ifs with h
  · rfl
  · interval_cases a <;> simp only [g2] <;> norm_num <;> split_ifs <;> omega

theorem red_lt (b : ℕ) : red b < 21 := by unfold red; split_ifs <;> omega

/-- the row permutation of column `b` -/
def sg (g : ℕ → ℕ → ℕ) (D h a b : ℕ) : ℕ :=
  if a < 15 then g a b else if b % 2 = 0 then (if a = h-3 then 2*h-D else if a = 2*h-D then h-3 else a) else a

/-- the properties of the core that are used -/
structure Core (g : ℕ → ℕ → ℕ) (D : ℕ) (s : ℕ → ℕ) : Prop where
  redu : ∀ a b, a < 15 → g a b = g a (red b)
  fin : ∀ b < 21, ∀ a < 15, g a b < 15 ∧ ∀ a' < 15, g a b = g a' b → a = a'
  up : ∀ b < 21, ∀ a < 15, g a b ≤ a + (if a = 0 ∨ a = 5 ∨ a = 10 then 4 else if a = 1 ∨ a = 6 ∨ a = 11 then
      (if b = s (a/5) then 3 else 0) else 0) ∧ a ≤ g a b + (if a % 5 = 1 then 1 else if a % 5 = 4 then 4 else 0)
  sl : ∀ i < 3, s i < 17
  hD : D = 20 ∨ D = 21

theorem core0 : Core g0 21 (fun i => 4*i+1) := by
  refine ⟨g0_red, by decide +kernel, by decide +kernel, by intro i hi; omega, by omega⟩

theorem core2 : Core g2 20 (fun i => 4*i+2) := by
  refine ⟨g2_red, by decide +kernel, by decide +kernel, by intro i hi; omega, by omega⟩

theorem modeq {n x y : ℕ} (hx : x < 2*n) (hy : y < 2*n) (h : x % n = y % n) : x = y ∨ x = y + n ∨ y = x + n := by
  have e : ∀ x, x < 2*n → x % n = if x < n then x else x - n := by
    intro x hx
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [e x hx, e y hy] at h
  split_ifs at h <;> omega

theorem modval {n x : ℕ} (hx : x < 2*n) : x % n = if x < n then x else x - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem g_lt {g D s} (C : Core g D s) {a b : ℕ} (ha : a < 15) : g a b < 15 := by
  rw [C.redu a b ha]; exact (C.fin _ (red_lt b) a ha).1

theorem sg_lt {g D s} (C : Core g D s) {h a b : ℕ} (hh : 18 ≤ h) (ha : a < 2*h) : sg g D h a b < 2*h := by
  unfold sg
  have := C.hD
  split_ifs with h1
  · have := g_lt C (b := b) h1; omega
  all_goals omega

theorem sg_inj {g D s} (C : Core g D s) {h a a' b : ℕ} (hh : 18 ≤ h) (_ha : a < 2*h) (_ha' : a' < 2*h)
    (e : sg g D h a b = sg g D h a' b) : a = a' := by
  have hD := C.hD
  by_cases h1 : a < 15 <;> by_cases h2 : a' < 15
  · simp only [sg, h1, h2, if_true] at e
    rw [C.redu a b h1, C.redu a' b h2] at e
    exact (C.fin _ (red_lt b) a h1).2 a' h2 e
  · have := g_lt C (b := b) h1
    simp only [sg, h1, h2, if_true, if_false] at e
    split_ifs at e <;> omega
  · have := g_lt C (b := b) h2
    simp only [sg, h1, h2, if_true, if_false] at e
    split_ifs at e <;> omega
  · simp only [sg, h1, h2, if_false] at e
    split_ifs at e <;> omega

def LL (g : ℕ → ℕ → ℕ) (D h : ℕ) (hh : 18 ≤ h) (a b : Fin (2*h)) : Fin (2*h) :=
  ⟨(sg g D h a b + b) % (2*h), Nat.mod_lt _ (by omega)⟩

theorem big_row {g D s} (C : Core g D s) {h a b b' : ℕ} (hh : 18 ≤ h) (hp : (h + D) % 2 = 1) (h1 : ¬ a < 15)
    (hb : b < 2*h) (hb' : b' < 2*h)
    (e : sg g D h a b + b = sg g D h a b' + b' ∨ sg g D h a b + b = sg g D h a b' + b' + 2*h ∨
      sg g D h a b' + b' = sg g D h a b + b + 2*h) : b = b' := by
  have hD := C.hD
  simp only [sg, h1, if_false] at e
  split_ifs at e <;> omega

theorem row0 {h a b b' : ℕ} (hh : 18 ≤ h) (hp : h % 2 = 0) (h1 : a < 15) (hb : b < 2*h) (hb' : b' < 2*h)
    (e : g0 a b + b = g0 a b' + b' ∨ g0 a b + b = g0 a b' + b' + 2*h ∨
      g0 a b' + b' = g0 a b + b + 2*h) : b = b' := by
  interval_cases a <;> simp only [g0] at e <;> norm_num at e <;> (try split_ifs at e) <;> omega

theorem row2 {h a b b' : ℕ} (hh : 18 ≤ h) (hp : h % 2 = 1) (h1 : a < 15) (hb : b < 2*h) (hb' : b' < 2*h)
    (e : g2 a b + b = g2 a b' + b' ∨ g2 a b + b = g2 a b' + b' + 2*h ∨
      g2 a b' + b' = g2 a b + b + 2*h) : b = b' := by
  interval_cases a <;> simp only [g2] at e <;> norm_num at e <;> (try split_ifs at e) <;> omega

/-- row property of the core, depending on the order -/
def RowOK (g : ℕ → ℕ → ℕ) (h : ℕ) : Prop := ∀ a b b', a < 15 → b < 2*h → b' < 2*h →
  (g a b + b = g a b' + b' ∨ g a b + b = g a b' + b' + 2*h ∨ g a b' + b' = g a b + b + 2*h) → b = b'

theorem LL_latin {g D s} (C : Core g D s) {h : ℕ} (hh : 18 ≤ h) (hp : (h + D) % 2 = 1) (hr : RowOK g h) :
    IsLatin (LL g D h hh) := by
  constructor
  · intro a
    refine Finite.injective_iff_bijective.1 fun b b' e => Fin.ext ?_
    have e := congrArg Fin.val e
    have h1 := sg_lt C (b := b) hh a.2
    have h2 := sg_lt C (b := b') hh a.2
    have e := modeq (by omega) (by omega) e
    by_cases h15 : a.val < 15
    · refine hr a b b' h15 b.2 b'.2 ?_
      simpa only [sg, h15, if_true] using e
    · exact big_row C hh hp h15 b.2 b'.2 e
  · intro b
    refine Finite.injective_iff_bijective.1 fun a a' e => Fin.ext ?_
    have e := congrArg Fin.val e
    have h1 := sg_lt C (b := b) hh a.2
    have h2 := sg_lt C (b := b) hh a'.2
    have e := modeq (by omega) (by omega) e
    exact sg_inj C (b := b) hh a.2 a'.2 (by omega)

theorem sum_core (n : ℕ) (hn : 15 ≤ n) (t : ℕ → ℤ) (p : ℕ) (hp : p < n) (d : ℤ) :
    ∑ a ∈ Finset.range n, ((if a < 15 then t a else 0) + if a = p then d else 0) = ∑ a ∈ Finset.range 15, t a + d := by
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_filter]
    congr 1
    ext a; simp; omega
  · rw [Finset.sum_ite_eq' (Finset.range n) p]; simp [hp]

theorem LL_miss {g D s} (C : Core g D s) {h : ℕ} (hh : 18 ≤ h) (T : Fin (2*h) → Fin (2*h))
    (hT : IsTransversal (LL g D h hh) T) (i j : ℕ) (hi : i < 3) (hj : j < 3) (hij : i ≠ j)
    (h1 : (T ⟨5*i+1, by omega⟩).val ≠ s i) (h2 : (T ⟨5*j+1, by omega⟩).val ≠ s j) : False := by
  have hD := C.hD
  have red_ne : ∀ i < 3, ∀ b, b ≠ s i → red b ≠ s i := by
    intro i hi b hb
    have := C.sl i hi
    unfold red; split_ifs <;> omega
  refine miss2 h (by omega) (LL g D h hh) (fun a b => (sg g D h a b : ℤ) - a) ?_ T hT
    (fun a => (if a < 15 then (if a = 0 ∨ a = 5 ∨ a = 10 then 4 else if a = 5*(3-i-j)+1 then 3 else 0) else 0) +
      if a = h-3 then (h:ℤ)-D+3 else 0)
    (fun a => (if a < 15 then (if a % 5 = 1 then -1 else if a % 5 = 4 then -4 else 0) else 0) +
      if a = 2*h-D then -((h:ℤ)-D+3) else 0) ?_ ?_ ?_ ?_
  · intro a b
    have := Nat.div_add_mod (sg g D h a b + b.val) (2*h)
    refine ⟨-((sg g D h a b + b.val) / (2*h) : ℕ), ?_⟩
    have e : ((LL g D h hh a b : ℕ) : ℤ) = ((sg g D h a b + b.val) % (2*h) : ℕ) := rfl
    rw [e]
    have := congrArg (Nat.cast : ℕ → ℤ) this
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add] at this
    push_cast at this ⊢
    linarith
  · intro r
    by_cases h15 : r.val < 15
    · have hu := (C.up _ (red_lt (T r)) r h15).1
      rw [← C.redu r _ h15] at hu
      have hne : r.val ≠ h - 3 := by omega
      simp only [sg, h15, if_true, hne, if_false]
      by_cases a0 : r.val = 0 ∨ r.val = 5 ∨ r.val = 10
      · simp only [a0, if_true] at hu ⊢; omega
      · simp only [a0, if_false] at hu ⊢
        by_cases a1 : r.val = 1 ∨ r.val = 6 ∨ r.val = 11
        · simp only [a1, if_true] at hu
          by_cases ek : r.val = 5*(3-i-j)+1
          · rw [if_pos ek]; split_ifs at hu <;> omega
          · rw [if_neg ek]
            have : r.val = 5*i+1 ∨ r.val = 5*j+1 := by omega
            have hne' : ¬ red (T r) = s (r.val/5) := by
              rcases this with hq | hq
              · have e : r = ⟨5*i+1, by omega⟩ := Fin.ext hq
                have e5 : r.val / 5 = i := by omega
                rw [e5]; rw [← e] at h1; exact red_ne i hi _ h1
              · have e : r = ⟨5*j+1, by omega⟩ := Fin.ext hq
                have e5 : r.val / 5 = j := by omega
                rw [e5]; rw [← e] at h2; exact red_ne j hj _ h2
            simp only [hne', if_false] at hu; omega
        · simp only [a1, if_false] at hu
          have : ¬ r.val = 5*(3-i-j)+1 := by omega
          simp only [this, if_false]; omega
    · simp only [sg, h15, if_false]
      split_ifs <;> omega
  · intro r
    by_cases h15 : r.val < 15
    · have hu := (C.up _ (red_lt (T r)) r h15).2
      rw [← C.redu r _ h15] at hu
      simp only [sg, h15, if_true]
      split_ifs at hu ⊢ <;> omega
    · simp only [sg, h15, if_false]
      split_ifs <;> omega
  · rw [sum_core (2*h) (by omega) _ (h-3) (by omega)]
    have : ∑ a ∈ Finset.range 15, (if a = 0 ∨ a = 5 ∨ a = 10 then (4:ℤ) else if a = 5*(3-i-j)+1 then 3 else 0) = 15 := by
      interval_cases i <;> interval_cases j <;> first | omega | decide
    rw [this]; omega
  · rw [sum_core (2*h) (by omega) _ (2*h-D) (by omega)]
    have : ∑ a ∈ Finset.range 15, (if a % 5 = 1 then (-1:ℤ) else if a % 5 = 4 then -4 else 0) = -15 := by decide
    rw [this]; omega

/-- `t` describes a transversal of the square of order `2 h` -/
def Tr (g : ℕ → ℕ → ℕ) (D h : ℕ) (t : ℕ → ℕ) : Prop :=
  (∀ a < 2*h, t a < 2*h) ∧ (∀ a < 2*h, ∀ a' < 2*h, t a = t a' → a = a') ∧
  ∀ a < 2*h, ∀ a' < 2*h, (sg g D h a (t a) + t a) % (2*h) = (sg g D h a' (t a') + t a') % (2*h) → a = a'

theorem fam {g D s} (C : Core g D s) {h : ℕ} (hh : 18 ≤ h) (hp : (h + D) % 2 = 1) (hr : RowOK g h) (t0 t1 t2 : ℕ → ℕ)
    (T0 : Tr g D h t0) (T1 : Tr g D h t1) (T2 : Tr g D h t2)
    (hc : ∀ x < 2*h, t0 x = t1 x → t0 x = t2 x → False) : Good (2*h) := by
  have conv : ∀ t (ht : Tr g D h t), IsTransversal (LL g D h hh) (fun x => ⟨t x, ht.1 x x.2⟩) := by
    intro t ht
    constructor
    · exact Finite.injective_iff_bijective.1 fun x y e => Fin.ext (ht.2.1 x x.2 y y.2 (congrArg Fin.val e))
    · exact Finite.injective_iff_bijective.1 fun x y e => Fin.ext (ht.2.2 x x.2 y y.2 (congrArg Fin.val e))
  refine finish _ (LL_latin C hh hp hr) (fun i => ⟨5*i.val+1, by omega⟩) (fun i => ⟨s i.val, by have := C.sl i i.2; omega⟩) ?_
    _ _ _ (conv t0 T0) (conv t1 T1) (conv t2 T2) ?_
  · intro T hT i j hij h1 h2
    exact LL_miss C hh T hT i j i.2 j.2 (fun e => hij (Fin.ext e)) (fun e => h1 (Fin.ext e)) (fun e => h2 (Fin.ext e))
  · intro x e1 e2
    exact hc x x.2 (congrArg Fin.val e1) (congrArg Fin.val e2)

/-! ### stretching a transversal of order `m` to order `m + 2 k` -/

/-- new position of an old column or row: cut after `u` and after `v` -/
def Ec (u v k c : ℕ) : ℕ := if c ≤ u then c else if c ≤ v then c + k else c + 2*k

def Es (p q k s : ℕ) : ℕ := if s % 2 = p % 2 then (if s ≤ p then s else s + 2*k) else (if s ≤ q then s else s + 2*k)

/-- number of units of shift -/
def un (u v c : ℕ) : ℕ := if c ≤ u then 0 else if c ≤ v then 1 else 2

def us (p q s : ℕ) : ℕ := if s % 2 = p % 2 then (if s ≤ p then 0 else 2) else (if s ≤ q then 0 else 2)

def St (t : ℕ → ℕ) (x y u v k a : ℕ) : ℕ :=
  if a ≤ x then Ec u v k (t a) else if a ≤ x + k then a + u - x else if a ≤ y + k then Ec u v k (t (a - k))
  else if a ≤ y + 2*k then a + v - y else Ec u v k (t (a - 2*k))

/-- finite conditions on the transversal `t` of order `2 H` -/
structure Chk (g : ℕ → ℕ → ℕ) (D H x y u v p q : ℕ) (t : ℕ → ℕ) : Prop where
  num : 22 ≤ H ∧ 14 ≤ x ∧ x < H - 3 ∧ H - 3 ≤ y ∧ y + 1 < 2*H ∧ 10 ≤ u ∧ u < v ∧ v < 2*H ∧ x + u = p ∧ y + v = q + 2*H ∧
    (p + q) % 2 = 1 ∧ (D + v + y) % 2 = 1 ∧ 17 ≤ v ∧ p < 2*H ∧ v + x + 1 = u + y ∧ x + 1 < 2*H - D ∧ 2*H - D ≤ y
  lt : ∀ a < 2*H, t a < 2*H
  inj : ∀ a < 2*H, ∀ a' < 2*H, t a = t a' → a = a'
  sinj : ∀ a < 2*H, ∀ a' < 2*H, (sg g D H a (t a) + t a) % (2*H) = (sg g D H a' (t a') + t a') % (2*H) → a = a'
  sh : ∀ a < 2*H, (sg g D H a (t a) + t a < 2*H ∧
      (if a = H-3 then 2 else un x y a) + un u v (t a) = us p q (sg g D H a (t a) + t a)) ∨
    (2*H ≤ sg g D H a (t a) + t a ∧
      (if a = H-3 then 2 else un x y a) + un u v (t a) = 2 + us p q (sg g D H a (t a) + t a - 2*H))
  core : ∀ a < 15, t a ≤ u ∨ v < t a
  big : t (H-3) % 2 = 0
  par : ∀ a < 2*H, 2*H - D ≤ a → a ≤ y → (a + D) % 2 = 0 → t a % 2 = 1

theorem Ec_un (u v k c : ℕ) : Ec u v k c = c + un u v c * k := by
  unfold Ec un; split_ifs <;> ring

theorem Es_us (p q k s : ℕ) : Es p q k s = s + us p q s * k := by
  unfold Es us; split_ifs <;> ring

theorem shift_val {p q n0 k w s r : ℕ} (hr : r < n0) (hs : w = us p q r + (if s < n0 then 0 else 2)) 
    (hsr : s = if s < n0 then r else r + n0) (hus : us p q r = 0 ∨ us p q r = 2) :
    (s + w * k) % (n0 + 2*k) = Es p q k r := by
  rw [Es_us]
  have hlt : r + us p q r * k < n0 + 2*k := by rcases hus with h | h <;> rw [h] <;> omega
  split_ifs at hs hsr with h
  · rw [hs, hsr, Nat.add_zero]; exact Nat.mod_eq_of_lt hlt
  · have : s + w * k = (r + us p q r * k) + (n0 + 2*k) := by rw [hs, hsr]; ring
    rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hlt

theorem us_cases (p q r : ℕ) : us p q r = 0 ∨ us p q r = 2 := by unfold us; split_ifs <;> simp

theorem mod_split {n0 s : ℕ} (hs : s < 2*n0) : s % n0 < n0 ∧ s = if s < n0 then s % n0 else s % n0 + n0 := by
  rw [modval hs]; split_ifs <;> omega

/-- the symbol in a stretched row that comes from the old row `a` -/
theorem sym_old {g D s} (C : Core g D s) {H x y u v p q : ℕ} {t : ℕ → ℕ} (K : Chk g D H x y u v p q t) (k : ℕ)
    (hk : k % 2 = 0) (a : ℕ) (ha : a < 2*H) :
    (sg g D (H+k) (Ec x y k a) (Ec u v k (t a)) + Ec u v k (t a)) % (2*(H+k)) =
      Es p q k ((sg g D H a (t a) + t a) % (2*H)) := by
  have hD := C.hD
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17⟩ := K.num
  have hlt := K.lt a ha
  have hst : sg g D H a (t a) < 2*H := sg_lt C (by omega) ha
  have key : sg g D (H+k) (Ec x y k a) (Ec u v k (t a)) =
      sg g D H a (t a) + (if a = H-3 then 2 else un x y a) * k := by
    by_cases h15 : a < 15
    · have e1 : Ec x y k a = a := by unfold Ec; rw [if_pos (by omega)]
      have e2 : un x y a = 0 := by unfold un; rw [if_pos (by omega)]
      have e3 : a ≠ H - 3 := by omega
      rw [e1, e2, if_neg e3]
      simp only [sg, h15, if_true]
      rw [C.redu a _ h15, C.redu a (t a) h15]
      have : red (Ec u v k (t a)) = red (t a) := by
        rcases K.core a h15 with h | h
        · unfold Ec; rw [if_pos h]
        · unfold Ec red; split_ifs <;> omega
      rw [this]; ring
    · by_cases hb : a = H - 3
      · have e1 : Ec x y k a = H + k - 3 := by unfold Ec; split_ifs <;> omega
        have e0 := K.big
        rw [← hb] at e0
        have e2 : Ec u v k (t a) % 2 = 0 := by unfold Ec; split_ifs <;> omega
        have h15' : ¬ (H + k - 3 < 15) := by omega
        rw [e1]
        unfold sg
        rw [if_neg h15', if_pos e2, if_pos rfl, if_neg h15, if_pos e0, if_pos hb, if_pos hb]; omega
      · rw [if_neg hb]
        have e3 : sg g D H a (t a) = a := by
          simp only [sg, h15, hb, if_false]
          by_cases hh : a = 2*H - D
          · have := K.par a ha (by omega) (by omega) (by omega)
            rw [if_neg (show ¬ t a % 2 = 0 by omega)]
          · simp [hh]
        rw [e3, ← Ec_un]
        have h15' : ¬ (Ec x y k a < 15) := by unfold Ec; split_ifs <;> omega
        have hb' : ¬ (Ec x y k a = H + k - 3) := by unfold Ec; split_ifs <;> omega
        simp only [sg, h15', hb', if_false]
        by_cases hh : Ec x y k a = 2*(H+k) - D
        · have h2 : 2*H - D ≤ a ∧ a ≤ y ∧ (a + D) % 2 = 0 := by
            unfold Ec at hh; split_ifs at hh <;> omega
          have h3 := K.par a ha h2.1 h2.2.1 h2.2.2
          have h4 : Ec u v k (t a) % 2 = 1 := by unfold Ec; split_ifs <;> omega
          rw [if_neg (show ¬ Ec u v k (t a) % 2 = 0 by omega)]
        · simp [hh]
  obtain ⟨m1, m2⟩ := mod_split (n0 := 2*H) (s := sg g D H a (t a) + t a) (by omega)
  rw [key, Ec_un u v]
  have e : sg g D H a (t a) + (if a = H-3 then 2 else un x y a) * k + (t a + un u v (t a) * k) =
      (sg g D H a (t a) + t a) + ((if a = H-3 then 2 else un x y a) + un u v (t a)) * k := by ring
  rw [e, show 2*(H+k) = 2*H + 2*k by ring]
  refine shift_val m1 ?_ m2 (us_cases _ _ _)
  rcases K.sh a ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, if_pos h1, Nat.mod_eq_of_lt h1, Nat.add_zero]
  · rw [h2, if_neg (by omega), Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega), Nat.add_comm]

theorem zones {g D s} (C : Core g D s) {H x y u v p q : ℕ} {t : ℕ → ℕ} (K : Chk g D H x y u v p q t) (k : ℕ)
    (hk : k % 2 = 0) (a : ℕ) (ha : a < 2*(H+k)) :
    (∃ a0 < 2*H, a = Ec x y k a0 ∧ St t x y u v k a = Ec u v k (t a0) ∧
      (sg g D (H+k) a (St t x y u v k a) + St t x y u v k a) % (2*(H+k)) =
        Es p q k ((sg g D H a0 (t a0) + t a0) % (2*H))) ∨
    (x < a ∧ a ≤ x + k ∧ St t x y u v k a = a + u - x ∧
      (sg g D (H+k) a (St t x y u v k a) + St t x y u v k a) % (2*(H+k)) = a + (a + u - x)) ∨
    (y + k < a ∧ a ≤ y + 2*k ∧ St t x y u v k a = a + v - y ∧
      (sg g D (H+k) a (St t x y u v k a) + St t x y u v k a) % (2*(H+k)) = a + (a + v - y) - 2*(H+k)) := by
  have hD := C.hD
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17⟩ := K.num
  have old : ∀ a0 < 2*H, a = Ec x y k a0 → St t x y u v k a = Ec u v k (t a0) → (∃ a0 < 2*H, a = Ec x y k a0 ∧ St t x y u v k a = Ec u v k (t a0) ∧
      (sg g D (H+k) a (St t x y u v k a) + St t x y u v k a) % (2*(H+k)) =
        Es p q k ((sg g D H a0 (t a0) + t a0) % (2*H))) := by
    intro a0 h0 e1 e2
    refine ⟨a0, h0, e1, e2, ?_⟩
    rw [e2, e1]; exact sym_old C K k hk a0 h0
  by_cases c1 : a ≤ x
  · exact Or.inl (old a (by omega) (by unfold Ec; rw [if_pos c1]) (by unfold St; rw [if_pos c1]))
  by_cases c2 : a ≤ x + k
  · refine Or.inr (Or.inl ⟨by omega, c2, ?_, ?_⟩)
    · unfold St; rw [if_neg c1, if_pos c2]
    · have e : St t x y u v k a = a + u - x := by unfold St; rw [if_neg c1, if_pos c2]
      have e' : sg g D (H+k) a (a + u - x) = a := by
        unfold sg; split_ifs <;> omega
      rw [e, e']; exact Nat.mod_eq_of_lt (by omega)
  by_cases c3 : a ≤ y + k
  · exact Or.inl (old (a-k) (by omega) (by unfold Ec; split_ifs <;> omega) (by unfold St; rw [if_neg c1, if_neg c2, if_pos c3]))
  by_cases c4 : a ≤ y + 2*k
  · refine Or.inr (Or.inr ⟨by omega, c4, ?_, ?_⟩)
    · unfold St; rw [if_neg c1, if_neg c2, if_neg c3, if_pos c4]
    · have e : St t x y u v k a = a + v - y := by unfold St; rw [if_neg c1, if_neg c2, if_neg c3, if_pos c4]
      have e' : sg g D (H+k) a (a + v - y) = a := by
        unfold sg; split_ifs <;> omega
      rw [e, e', modval (by omega), if_neg (by omega)]
  · exact Or.inl (old (a-2*k) (by omega) (by unfold Ec; split_ifs <;> omega)
      (by unfold St; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4]))

theorem Ec_inj {u v k c c' : ℕ} (h : Ec u v k c = Ec u v k c') : c = c' := by
  unfold Ec at h; split_ifs at h <;> omega

theorem Es_inj {p q k c c' : ℕ} (h : Es p q k c = Es p q k c') : c = c' := by
  unfold Es at h; split_ifs at h <;> omega

theorem stretch {g D s} (C : Core g D s) {H x y u v p q : ℕ} {t : ℕ → ℕ} (K : Chk g D H x y u v p q t) (k : ℕ)
    (hk : k % 2 = 0) : Tr g D (H+k) (St t x y u v k) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17⟩ := K.num
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rcases zones C K k hk a ha with ⟨a0, h0, -, e, -⟩ | ⟨h1, h2, e, -⟩ | ⟨h1, h2, e, -⟩
    · rw [e]; have := K.lt a0 h0; unfold Ec; split_ifs <;> omega
    · omega
    · omega
  · intro a ha b hb hab
    rcases zones C K k hk a ha with ⟨a0, h0, d0, e, -⟩ | ⟨h1, h2, e, -⟩ | ⟨h1, h2, e, -⟩ <;>
    rcases zones C K k hk b hb with ⟨b0, h0', d0', e', -⟩ | ⟨h1', h2', e', -⟩ | ⟨h1', h2', e', -⟩ <;>
    rw [e, e'] at hab
    · rw [d0, d0', K.inj a0 h0 b0 h0' (Ec_inj hab)]
    all_goals first | omega | (exfalso; unfold Ec at hab; split_ifs at hab <;> omega)
  · intro a ha b hb hab
    rcases zones C K k hk a ha with ⟨a0, h0, d0, -, e⟩ | ⟨h1, h2, -, e⟩ | ⟨h1, h2, -, e⟩ <;>
    rcases zones C K k hk b hb with ⟨b0, h0', d0', -, e'⟩ | ⟨h1', h2', -, e'⟩ | ⟨h1', h2', -, e'⟩ <;>
    rw [e, e'] at hab
    · rw [d0, d0', K.sinj a0 h0 b0 h0' (Es_inj hab)]
    all_goals first | omega | (exfalso; unfold Es at hab; split_ifs at hab <;> omega)

/-- two stretched transversals agree only where the old ones do -/
theorem agree {x y u v u' v' H k : ℕ} {t t' : ℕ → ℕ} (hu : u ≠ u') (hv : v ≠ v') (hx : x < y)
    (hx' : 11 ≤ x)
    (h : ∀ a < 2*H, a ≠ 11 → t a ≠ t' a ∧ (un u v (t a) < un u' v' (t' a) → t a < t' a) ∧
      (un u' v' (t' a) < un u v (t a) → t' a < t a))
    (a : ℕ) (ha : a < 2*(H+k)) (hy : y < 2*H)
    (e : St t x y u v k a = St t' x y u' v' k a) : a = 11 := by
  have main : ∀ a0 < 2*H, Ec u v k (t a0) = Ec u' v' k (t' a0) → a0 = 11 := by
    intro a0 h0 e
    by_contra hne
    obtain ⟨h1, h2, h3⟩ := h a0 h0 hne
    rw [Ec_un, Ec_un] at e
    rcases lt_trichotomy (un u v (t a0)) (un u' v' (t' a0)) with h | h | h
    · have := h2 h
      have := Nat.mul_le_mul_right k h.le
      omega
    · rw [h] at e; omega
    · have := h3 h
      have := Nat.mul_le_mul_right k h.le
      omega
  unfold St at e
  split_ifs at e with c1 c2 c3 c4
  · exact main a (by omega) e
  · omega
  · have := main (a-k) (by omega) e; omega
  · omega
  · have := main (a-2*k) (by omega) e; omega

def b00 (a : ℕ) : ℕ := ([41, 42, 0, 10, 43, 1, 5, 4, 11, 8, 13, 9, 3, 12, 7, 22, 16, 14, 18, 6, 20, 28, 19, 15, 24, 17, 26, 23, 25, 27, 21, 29, 30, 31, 32, 33, 34, 35, 36, 39, 37, 38, 2, 40] : List ℕ).getD a 0

theorem chk00 : Chk g0 21 22 14 37 13 35 27 28 b00 :=
  ⟨by omega, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def b01 (a : ℕ) : ℕ := ([37, 1, 40, 0, 7, 41, 3, 10, 43, 6, 5, 9, 2, 8, 11, 14, 18, 15, 12, 4, 16, 24, 21, 17, 20, 13, 22, 19, 26, 23, 27, 25, 28, 29, 30, 31, 32, 33, 34, 36, 39, 42, 35, 38] : List ℕ).getD a 0

theorem chk01 : Chk g0 21 22 14 37 11 33 25 26 b01 :=
  ⟨by omega, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def b02 (a : ℕ) : ℕ := ([37, 1, 43, 8, 3, 41, 5, 2, 9, 12, 13, 4, 7, 10, 11, 15, 20, 18, 14, 6, 22, 16, 24, 17, 23, 19, 26, 21, 28, 25, 27, 29, 30, 31, 32, 33, 34, 35, 39, 36, 38, 42, 40, 0] : List ℕ).getD a 0

theorem chk02 : Chk g0 21 22 14 37 13 35 27 28 b02 :=
  ⟨by omega, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem big0 (k : ℕ) (hk : k % 2 = 0) : Good (2*(22+k)) := by
  refine fam core0 (by omega) (by omega) (fun a b b' h1 h2 h3 e => row0 (by omega) (by omega) h1 h2 h3 e)
    (St b00 14 37 13 35 k) (St b01 14 37 11 33 k) (St b02 14 37 13 35 k)
    (stretch core0 chk00 k hk) (stretch core0 chk01 k hk) (stretch core0 chk02 k hk) ?_
  intro a ha e1 e2
  have h11 : a = 11 := agree (H := 22) (by omega) (by omega) (by omega) (by omega) (by decide +kernel) a ha (by omega) e1
  subst h11
  have t0 : b00 11 = 9 := by decide
  have t2 : b02 11 = 4 := by decide
  simp [St, Ec, t0, t2] at e2

def b20 (a : ℕ) : ℕ := ([41, 3, 42, 43, 0, 45, 6, 9, 44, 1, 7, 10, 2, 5, 8, 11, 12, 18, 14, 15, 4, 19, 20, 16, 24, 22, 17, 26, 13, 28, 21, 27, 23, 30, 25, 31, 29, 32, 33, 34, 35, 36, 37, 40, 38, 39] : List ℕ).getD a 0

theorem chk20 : Chk g2 20 23 16 42 12 37 28 33 b20 :=
  ⟨by omega, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def b21 (a : ℕ) : ℕ := ([45, 2, 44, 5, 6, 3, 9, 11, 14, 7, 13, 10, 8, 15, 16, 17, 18, 19, 22, 23, 12, 20, 21, 24, 26, 28, 25, 30, 27, 32, 29, 34, 31, 36, 33, 37, 35, 38, 39, 40, 41, 42, 43, 1, 4, 0] : List ℕ).getD a 0

theorem chk21 : Chk g2 20 23 16 42 18 43 34 39 b21 :=
  ⟨by omega, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def b22 (a : ℕ) : ℕ := ([5, 2, 3, 1, 4, 9, 6, 7, 8, 11, 13, 12, 14, 15, 16, 17, 18, 24, 20, 21, 10, 25, 26, 22, 32, 28, 23, 30, 19, 29, 33, 34, 27, 36, 37, 35, 31, 38, 39, 40, 41, 42, 43, 0, 44, 45] : List ℕ).getD a 0

theorem chk22 : Chk g2 20 23 16 42 18 43 34 39 b22 :=
  ⟨by omega, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem big2 (k : ℕ) (hk : k % 2 = 0) : Good (2*(23+k)) := by
  refine fam core2 (by omega) (by omega) (fun a b b' h1 h2 h3 e => row2 (by omega) (by omega) h1 h2 h3 e)
    (St b20 16 42 12 37 k) (St b21 16 42 18 43 k) (St b22 16 42 18 43 k)
    (stretch core2 chk20 k hk) (stretch core2 chk21 k hk) (stretch core2 chk22 k hk) ?_
  intro a ha e1 e2
  have h11 : a = 11 := agree (H := 23) (by omega) (by omega) (by omega) (by omega) (by decide +kernel) a ha (by omega) e1
  subst h11
  have t0 : b20 11 = 10 := by decide
  have t2 : b22 11 = 12 := by decide
  simp [St, Ec, t0, t2] at e2

def d360 (a : ℕ) : ℕ := ([25, 14, 4, 29, 7, 17, 5, 23, 28, 15, 21, 9, 13, 30, 32, 1, 24, 20, 31, 12, 2, 35, 26, 11, 33, 16, 19, 27, 0, 34, 3, 8, 6, 22, 10, 18] : List ℕ).getD a 0

def d361 (a : ℕ) : ℕ := ([17, 1, 28, 25, 27, 13, 23, 18, 12, 0, 5, 9, 22, 14, 2, 24, 8, 34, 30, 31, 29, 26, 32, 3, 20, 10, 16, 19, 15, 11, 6, 7, 21, 4, 35, 33] : List ℕ).getD a 0

def d362 (a : ℕ) : ℕ := ([25, 1, 28, 23, 27, 33, 5, 21, 12, 8, 13, 14, 20, 10, 4, 19, 32, 29, 34, 30, 31, 26, 0, 17, 9, 35, 18, 11, 15, 16, 6, 24, 7, 2, 3, 22] : List ℕ).getD a 0

theorem good36 : Good 36 :=
  fam (h := 18) core0 (by omega) (by omega) (fun a b b' h1 h2 h3 e => row0 (by omega) (by omega) h1 h2 h3 e)
    d360 d361 d362 ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel)

def d380 (a : ℕ) : ℕ := ([9, 4, 26, 28, 31, 21, 6, 16, 13, 20, 25, 10, 14, 36, 18, 35, 22, 8, 37, 33, 0, 27, 24, 34, 30, 19, 11, 29, 17, 5, 3, 12, 15, 32, 7, 1, 2, 23] : List ℕ).getD a 0

def d381 (a : ℕ) : ℕ := ([13, 2, 21, 24, 28, 9, 8, 31, 14, 16, 7, 10, 33, 17, 5, 26, 32, 22, 35, 30, 20, 12, 15, 25, 23, 27, 0, 4, 18, 29, 36, 3, 11, 34, 1, 19, 6, 37] : List ℕ).getD a 0

def d382 (a : ℕ) : ℕ := ([9, 2, 8, 17, 26, 25, 6, 16, 31, 7, 33, 11, 23, 36, 4, 22, 20, 19, 27, 0, 35, 10, 3, 37, 18, 15, 24, 5, 13, 14, 34, 21, 1, 29, 12, 32, 30, 28] : List ℕ).getD a 0

theorem good38 : Good 38 :=
  fam (h := 19) core2 (by omega) (by omega) (fun a b b' h1 h2 h3 e => row2 (by omega) (by omega) h1 h2 h3 e)
    d380 d381 d382 ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel)

def d400 (a : ℕ) : ℕ := ([29, 16, 27, 28, 30, 21, 5, 3, 14, 0, 33, 9, 13, 22, 10, 36, 12, 26, 34, 19, 38, 35, 31, 32, 2, 18, 1, 17, 20, 8, 11, 15, 7, 39, 6, 25, 23, 24, 4, 37] : List ℕ).getD a 0

def d401 (a : ℕ) : ℕ := ([21, 1, 29, 30, 28, 37, 14, 19, 11, 15, 13, 9, 36, 17, 7, 24, 20, 38, 25, 39, 35, 32, 34, 31, 18, 27, 23, 8, 22, 0, 10, 16, 2, 5, 3, 33, 26, 4, 6, 12] : List ℕ).getD a 0

def d402 (a : ℕ) : ℕ := ([25, 1, 20, 37, 2, 29, 5, 16, 19, 15, 33, 39, 3, 12, 6, 18, 36, 22, 31, 17, 11, 0, 35, 21, 10, 23, 13, 32, 28, 24, 7, 4, 26, 9, 38, 8, 34, 14, 30, 27] : List ℕ).getD a 0

theorem good40 : Good 40 :=
  fam (h := 20) core0 (by omega) (by omega) (fun a b b' h1 h2 h3 e => row0 (by omega) (by omega) h1 h2 h3 e)
    d400 d401 d402 ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel)

def d420 (a : ℕ) : ℕ := ([21, 4, 33, 31, 32, 13, 6, 0, 23, 14, 29, 10, 16, 17, 12, 40, 26, 28, 38, 37, 24, 11, 41, 39, 30, 36, 27, 25, 9, 22, 8, 19, 1, 15, 5, 34, 35, 3, 20, 2, 7, 18] : List ℕ).getD a 0

def d421 (a : ℕ) : ℕ := ([9, 2, 30, 28, 24, 33, 7, 18, 27, 12, 25, 10, 26, 5, 22, 14, 34, 41, 4, 32, 3, 38, 39, 20, 40, 19, 31, 13, 6, 16, 23, 15, 17, 29, 35, 21, 36, 0, 37, 8, 1, 11] : List ℕ).getD a 0

def d422 (a : ℕ) : ℕ := ([29, 2, 19, 34, 28, 17, 6, 31, 32, 35, 41, 12, 23, 7, 4, 10, 36, 37, 20, 22, 38, 9, 5, 8, 21, 24, 33, 26, 1, 14, 16, 39, 15, 3, 0, 30, 25, 13, 18, 27, 11, 40] : List ℕ).getD a 0

theorem good42 : Good 42 :=
  fam (h := 21) core2 (by omega) (by omega) (fun a b b' h1 h2 h3 e => row2 (by omega) (by omega) h1 h2 h3 e)
    d420 d421 d422 ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel)


theorem aux : type_of% @OMA.S_arxiv_2607_17547_c2.main := by
  intro n hn he
  change Good n
  obtain ⟨m, rfl⟩ := he
  by_cases h : 22 ≤ m
  · rcases Nat.even_or_odd' m with ⟨j, hj | hj⟩
    · have := big0 (m - 22) (by omega)
      rwa [show 2*(22 + (m-22)) = m + m by omega] at this
    · have := big2 (m - 23) (by omega)
      rwa [show 2*(23 + (m-23)) = m + m by omega] at this
  · have : m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [good28, good30, good32, good34, good36, good38, good40, good42]

end OMAProof.S_arxiv_2607_17547_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_17547_c2.main := OMAProof.S_arxiv_2607_17547_c2.aux

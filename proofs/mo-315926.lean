import OMAStatements.S_mo_315926
import Mathlib.Tactic.Ring

namespace OMA.S_mo_315926_Proof

open OMA.S_mo_315926

private def cringToCommRing (R : CRingData) : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : One R.Carrier := ⟨R.one⟩
  { add_assoc := R.add_assoc
    add_comm := R.add_comm
    zero_add := R.zero_add
    add_zero := R.add_zero
    neg_add_cancel := fun a => (R.add_comm (R.neg a) a).trans (R.add_neg a)
    nsmul := nsmulRec
    zsmul := zsmulRec
    mul_assoc := R.mul_assoc
    mul_comm := R.mul_comm
    one_mul := R.one_mul
    mul_one := R.mul_one
    left_distrib := R.mul_add
    right_distrib := fun a b c => by
      change R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
      rw [R.mul_comm, R.mul_add, R.mul_comm c a, R.mul_comm c b]
    zero_mul := fun a => by
      change R.mul R.zero a = R.zero
      have h : R.add (R.mul R.zero a) (R.mul R.zero a) = R.mul R.zero a := by
        rw [R.mul_comm, ← R.mul_add, R.add_zero, R.mul_comm]
      have h2 := congrArg (fun z => R.add z (R.neg (R.mul R.zero a))) h
      rwa [R.add_assoc, R.add_neg, R.add_zero] at h2
    mul_zero := fun a => by
      change R.mul a R.zero = R.zero
      have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
        rw [← R.mul_add, R.add_zero]
      have h2 := congrArg (fun z => R.add z (R.neg (R.mul a R.zero))) h
      rwa [R.add_assoc, R.add_neg, R.add_zero] at h2 }

private lemma part1 (R : CRingData) (a u x : R.Carrier) :
    ∃ (toBl : HeckePoint R a u x → BlPoint R a u x)
      (ofBl : BlPoint R a u x → HeckePoint R a u x),
      (∀ p, ProjEq R (ofBl (toBl p)).pair p.pair) ∧
      (∀ q, ProjEq R (toBl (ofBl q)).pair q.pair) ∧
      (∀ p₁ p₂, ProjEq R p₁.pair p₂.pair ↔ ProjEq R (toBl p₁).pair (toBl p₂).pair) := by
  letI : CommRing R.Carrier := cringToCommRing R
  let negMu : UnimodPair R → UnimodPair R := fun p =>
    { lam := p.lam
      mu := -p.mu
      cofR := p.cofR
      cofS := -p.cofS
      unimod := by
        change p.cofR * p.lam + (-p.cofS) * (-p.mu) = 1
        have hp : p.cofR * p.lam + p.cofS * p.mu = 1 := p.unimod
        calc
          p.cofR * p.lam + (-p.cofS) * (-p.mu) = p.cofR * p.lam + p.cofS * p.mu := by ring
          _ = 1 := hp }
  let toBl : HeckePoint R a u x → BlPoint R a u x := fun h =>
    { pair := negMu h.pair
      rel := by
        change h.pair.lam * (x + -a) = (-h.pair.mu) * u
        have hrel : h.pair.lam * (x + -a) + h.pair.mu * u = 0 := h.rel
        calc
          h.pair.lam * (x + -a) = (h.pair.lam * (x + -a) + h.pair.mu * u) + (-h.pair.mu) * u := by ring
          _ = 0 + (-h.pair.mu) * u := by rw [hrel]
          _ = (-h.pair.mu) * u := zero_add _ }
  let ofBl : BlPoint R a u x → HeckePoint R a u x := fun b =>
    { pair := negMu b.pair
      rel := by
        change b.pair.lam * (x + -a) + (-b.pair.mu) * u = 0
        have hrel : b.pair.lam * (x + -a) = b.pair.mu * u := b.rel
        rw [hrel]; ring }
  refine ⟨toBl, ofBl, ?_, ?_, ?_⟩
  · intro p
    refine ⟨1, 1, by change (1 : R.Carrier) * 1 = 1; ring, ?_, ?_⟩
    · change p.pair.lam = 1 * p.pair.lam; ring
    · change p.pair.mu = 1 * (-(-p.pair.mu)); ring
  · intro q
    refine ⟨1, 1, by change (1 : R.Carrier) * 1 = 1; ring, ?_, ?_⟩
    · change q.pair.lam = 1 * q.pair.lam; ring
    · change q.pair.mu = 1 * (-(-q.pair.mu)); ring
  · intro p₁ p₂
    constructor
    · rintro ⟨c, c', hcc, hlam, hmu⟩
      refine ⟨c, c', hcc, hlam, ?_⟩
      change -p₂.pair.mu = c * (-p₁.pair.mu)
      change p₂.pair.mu = c * p₁.pair.mu at hmu
      rw [hmu]; ring
    · rintro ⟨c, c', hcc, hlam, hmu⟩
      refine ⟨c, c', hcc, hlam, ?_⟩
      change -p₂.pair.mu = c * (-p₁.pair.mu) at hmu
      change p₂.pair.mu = c * p₁.pair.mu
      calc
        p₂.pair.mu = -(-p₂.pair.mu) := by ring
        _ = -(c * (-p₁.pair.mu)) := by rw [hmu]
        _ = c * p₁.pair.mu := by ring

private lemma part4 (R : CRingData) (a u x : R.Carrier) (W : InvertibleIdealWitness R a u x) :
    ∃ p : HeckePoint R a u x,
      ∀ q : HeckePoint R a u x, ProjEq R p.pair q.pair := by
  letI : CommRing R.Carrier := cringToCommRing R
  let pPair : UnimodPair R :=
    { lam := -W.cof.lam
      mu := W.cof.mu
      cofR := -W.cof.cofR
      cofS := W.cof.cofS
      unimod := by
        change (-W.cof.cofR) * (-W.cof.lam) + W.cof.cofS * W.cof.mu = 1
        have hw : W.cof.cofR * W.cof.lam + W.cof.cofS * W.cof.mu = 1 := W.cof.unimod
        calc
          (-W.cof.cofR) * (-W.cof.lam) + W.cof.cofS * W.cof.mu
              = W.cof.cofR * W.cof.lam + W.cof.cofS * W.cof.mu := by ring
          _ = 1 := hw }
  let p : HeckePoint R a u x :=
    { pair := pPair
      rel := by
        change (-W.cof.lam) * (R.sub x a) + W.cof.mu * u = 0
        have hu : u = W.cof.lam * W.gen := W.eq_u
        have hxa : R.sub x a = W.cof.mu * W.gen := W.eq_xa
        calc
          (-W.cof.lam) * (R.sub x a) + W.cof.mu * u
              = (-W.cof.lam) * (W.cof.mu * W.gen) + W.cof.mu * (W.cof.lam * W.gen) := by
            exact congrArg₂ (· + ·) (congrArg _ hxa) (congrArg _ hu)
          _ = 0 := by ring }
  refine ⟨p, fun q => ?_⟩
  have hrel0 : q.pair.lam * W.cof.mu + q.pair.mu * W.cof.lam = 0 := by
    apply W.nzd
    change (q.pair.lam * W.cof.mu + q.pair.mu * W.cof.lam) * W.gen = 0
    have hq : q.pair.lam * (R.sub x a) + q.pair.mu * u = 0 := q.rel
    have hu : u = W.cof.lam * W.gen := W.eq_u
    have hxa : R.sub x a = W.cof.mu * W.gen := W.eq_xa
    calc
      (q.pair.lam * W.cof.mu + q.pair.mu * W.cof.lam) * W.gen
          = q.pair.lam * (W.cof.mu * W.gen) + q.pair.mu * (W.cof.lam * W.gen) := by ring
      _ = q.pair.lam * (R.sub x a) + q.pair.mu * u := by
        exact congrArg₂ (· + ·) (congrArg _ hxa.symm) (congrArg _ hu.symm)
      _ = 0 := hq
  let c : R.Carrier := (-W.cof.cofR) * q.pair.lam + W.cof.cofS * q.pair.mu
  let c' : R.Carrier := q.pair.cofR * (-W.cof.lam) + q.pair.cofS * W.cof.mu
  have hw : W.cof.cofR * W.cof.lam + W.cof.cofS * W.cof.mu = 1 := W.cof.unimod
  have hq : q.pair.cofR * q.pair.lam + q.pair.cofS * q.pair.mu = 1 := q.pair.unimod
  have hlam : q.pair.lam = c * (-W.cof.lam) := by
    dsimp only [c]
    calc
      q.pair.lam = 1 * q.pair.lam := (one_mul _).symm
      _ = (W.cof.cofR * W.cof.lam + W.cof.cofS * W.cof.mu) * q.pair.lam := by rw [hw]
      _ = ((-W.cof.cofR) * q.pair.lam + W.cof.cofS * q.pair.mu) * (-W.cof.lam) +
            W.cof.cofS * (q.pair.lam * W.cof.mu + q.pair.mu * W.cof.lam) := by ring
      _ = ((-W.cof.cofR) * q.pair.lam + W.cof.cofS * q.pair.mu) * (-W.cof.lam) +
            W.cof.cofS * 0 := by rw [hrel0]
      _ = ((-W.cof.cofR) * q.pair.lam + W.cof.cofS * q.pair.mu) * (-W.cof.lam) := by ring
  have hmu : q.pair.mu = c * W.cof.mu := by
    dsimp only [c]
    calc
      q.pair.mu = 1 * q.pair.mu := (one_mul _).symm
      _ = (W.cof.cofR * W.cof.lam + W.cof.cofS * W.cof.mu) * q.pair.mu := by rw [hw]
      _ = ((-W.cof.cofR) * q.pair.lam + W.cof.cofS * q.pair.mu) * W.cof.mu +
            W.cof.cofR * (q.pair.lam * W.cof.mu + q.pair.mu * W.cof.lam) := by ring
      _ = ((-W.cof.cofR) * q.pair.lam + W.cof.cofS * q.pair.mu) * W.cof.mu +
            W.cof.cofR * 0 := by rw [hrel0]
      _ = ((-W.cof.cofR) * q.pair.lam + W.cof.cofS * q.pair.mu) * W.cof.mu := by ring
  have hcc : c * c' = 1 := by
    dsimp only [c']
    calc
      c * (q.pair.cofR * (-W.cof.lam) + q.pair.cofS * W.cof.mu)
          = q.pair.cofR * (c * (-W.cof.lam)) + q.pair.cofS * (c * W.cof.mu) := by ring
      _ = q.pair.cofR * q.pair.lam + q.pair.cofS * q.pair.mu := by rw [← hlam, ← hmu]
      _ = 1 := hq
  exact ⟨c, c', hcc, hlam, hmu⟩

private lemma part2 (K : FieldData) (a u x : K.Carrier) (hne : u ≠ K.zero ∨ x ≠ a) :
    ∃ p : HeckePoint K.toCRingData a u x,
      ∀ q : HeckePoint K.toCRingData a u x, ProjEq K.toCRingData p.pair q.pair := by
  letI : CommRing K.Carrier := cringToCommRing K.toCRingData
  have hcof : ∃ cof : UnimodPair K.toCRingData,
      cof.lam = u ∧ cof.mu = K.toCRingData.sub x a := by
    rcases hne with hu | hxa
    · refine ⟨{ lam := u
                mu := K.toCRingData.sub x a
                cofR := K.inv u
                cofS := K.zero
                unimod := by
                  change K.inv u * u + 0 * (x + -a) = 1
                  have hinv : u * K.inv u = 1 := K.mul_inv u hu
                  calc
                    K.inv u * u + 0 * (x + -a) = u * K.inv u := by ring
                    _ = 1 := hinv }, rfl, rfl⟩
    · have hsub : K.toCRingData.sub x a ≠ K.zero := by
        intro h0
        apply hxa
        change x + -a = 0 at h0
        calc
          x = (x + -a) + a := by ring
          _ = 0 + a := by rw [h0]
          _ = a := zero_add _
      refine ⟨{ lam := u
                mu := K.toCRingData.sub x a
                cofR := K.zero
                cofS := K.inv (K.toCRingData.sub x a)
                unimod := by
                  change 0 * u + K.inv (K.toCRingData.sub x a) * (K.toCRingData.sub x a) = 1
                  have hinv : K.toCRingData.sub x a * K.inv (K.toCRingData.sub x a) = 1 :=
                    K.mul_inv _ hsub
                  calc
                    0 * u + K.inv (K.toCRingData.sub x a) * (K.toCRingData.sub x a)
                        = K.toCRingData.sub x a * K.inv (K.toCRingData.sub x a) := by ring
                    _ = 1 := hinv }, rfl, rfl⟩
  rcases hcof with ⟨cof, hlam, hmu⟩
  exact part4 K.toCRingData a u x
    { gen := K.one
      nzd := fun z hz => by
        change z * 1 = 0 at hz
        change z = 0
        simpa using hz
      cof := cof
      eq_u := by
        change u = cof.lam * 1
        rw [hlam, mul_one]
      eq_xa := by
        change K.toCRingData.sub x a = cof.mu * 1
        rw [hmu, mul_one] }

private lemma part3 (R : CRingData) (a u x : R.Carrier) (h : InCenter R a u x)
    (p : UnimodPair R) : ∃ hp : HeckePoint R a u x, hp.pair = p := by
  letI : CommRing R.Carrier := cringToCommRing R
  rcases h with ⟨hu, hx⟩
  refine ⟨{ pair := p
            rel := by
              change p.lam * (x + -a) + p.mu * u = 0
              rw [hu, hx]
              change p.lam * (a + -a) + p.mu * 0 = 0
              ring }, rfl⟩

end OMA.S_mo_315926_Proof

theorem OMA.solution : type_of% @OMA.S_mo_315926.main :=
  ⟨OMA.S_mo_315926_Proof.part1,
   OMA.S_mo_315926_Proof.part2,
   OMA.S_mo_315926_Proof.part3,
   OMA.S_mo_315926_Proof.part4⟩

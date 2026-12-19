import OMAStatements.S_mo_135738
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_135738

namespace OMA.P135738

theorem rp0 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (r : Reparam a b) :
    r.toFun ⟨0, le_rfl, ha⟩ = ⟨0, le_rfl, hb⟩ := by
  rcases r.bijective_toFun.2 ⟨0, le_rfl, hb⟩ with ⟨x, hx⟩
  have hle : (r.toFun ⟨0, le_rfl, ha⟩).1 ≤ (r.toFun x).1 := r.monotone_toFun x.2.1
  rw [hx] at hle
  exact Subtype.ext (le_antisymm hle (r.toFun ⟨0, le_rfl, ha⟩).2.1)

theorem rp1 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (r : Reparam a b) :
    r.toFun ⟨a, ha, le_rfl⟩ = ⟨b, hb, le_rfl⟩ := by
  rcases r.bijective_toFun.2 ⟨b, hb, le_rfl⟩ with ⟨x, hx⟩
  have hle : (r.toFun x).1 ≤ (r.toFun ⟨a, ha, le_rfl⟩).1 := r.monotone_toFun x.2.2
  rw [hx] at hle
  exact Subtype.ext (le_antisymm (r.toFun ⟨a, ha, le_rfl⟩).2.2 hle)

theorem unitPath_ext {X : Type} [TopologicalSpace X] {a b : UnitPath X}
    (h : a.toFun = b.toFun) : a = b := by
  cases a; cases b; cases h; rfl

theorem mp_eq {X : Type} [TopologicalSpace X] (P Q : MoorePath X) (hl : P.len = Q.len)
    (hf : ∀ (s : ℝ) (h1 : s ∈ Set.Icc 0 P.len) (h2 : s ∈ Set.Icc 0 Q.len),
      P.toFun ⟨s, h1⟩ = Q.toFun ⟨s, h2⟩) : P = Q := by
  cases P; cases Q
  simp only at hl
  subst hl
  congr
  funext t
  exact hf t.1 t.2 t.2

theorem mhom_ext {X Y : MooreDSpace} {f g : MooreDSpaceHom X Y} (h : f.toFun = g.toFun) :
    f = g := by
  cases f; cases g; cases h; rfl

theorem fhom_ext {X Y : Flow} (f g : FlowHom X Y) (hs : f.mapState = g.mapState)
    (hp : ∀ α β (p : X.Path α β), HEq (f.mapPath p) (g.mapPath p)) : f = g := by
  cases f with
  | mk ms mp cm mc =>
    cases g with
    | mk ms' mp' cm' mc' =>
      simp only at hs
      subst hs
      have : @mp = @mp' := by
        funext α β p
        exact eq_of_heq (hp α β p)
      subst this
      rfl

noncomputable def toA (X : MooreDSpace) (Y : MultipointedDSpace) (f : DSpaceHom (normalize X) Y) :
    MooreDSpaceHom X (denormalize Y) where
  toFun := f.toFun
  continuous_toFun := f.continuous_toFun
  map_states := f.map_states
  map_paths := by
    intro p hp
    refine ⟨@UnitPath.postcomp X.Carrier Y.Carrier X.top Y.top
      (@MoorePath.toUnit X.Carrier X.top p (Reparam.scale one_pos p.len_pos)) f.toFun
        f.continuous_toFun,
      f.map_paths _ ⟨p, hp, _, rfl⟩, Reparam.scale p.len_pos one_pos, ?_⟩
    funext t
    show f.toFun (p.toFun t) = f.toFun (p.toFun _)
    congr 1
    congr 1
    apply Subtype.ext
    show t.1 = p.len / 1 * (1 / p.len * t.1)
    have := p.len_pos.ne'
    field_simp

def fromA (X : MooreDSpace) (Y : MultipointedDSpace) (g : MooreDSpaceHom X (denormalize Y)) :
    DSpaceHom (normalize X) Y where
  toFun := g.toFun
  continuous_toFun := g.continuous_toFun
  map_states := g.map_states
  map_paths := by
    rintro q ⟨p, hp, r, rfl⟩
    obtain ⟨q', hq', r', hfun⟩ := g.map_paths p hp
    have : @UnitPath.postcomp X.Carrier Y.Carrier X.top Y.top
        (@MoorePath.toUnit X.Carrier X.top p r) g.toFun g.continuous_toFun =
        @UnitPath.reparam Y.Carrier Y.top q' (r.comp r') := by
      apply @unitPath_ext _ Y.top
      funext t
      exact congrFun hfun (r.toFun t)
    convert Y.reparam_closed q' hq' (r.comp r') using 1
    exact this

def Ulift : ForgetfulFlowLift where
  pathTop := fun _ _ _ => ⊤
  continuous_concat := fun _ _ _ _ => continuous_top
  continuous_map := fun _ _ _ => continuous_top

theorem part1 :
    (∃ (toAdj : ∀ (X : MooreDSpace) (Y : MultipointedDSpace),
          DSpaceHom (normalize X) Y → MooreDSpaceHom X (denormalize Y))
       (fromAdj : ∀ (X : MooreDSpace) (Y : MultipointedDSpace),
          MooreDSpaceHom X (denormalize Y) → DSpaceHom (normalize X) Y),
      (∀ X Y f, fromAdj X Y (toAdj X Y f) = f) ∧
      (∀ X Y g, toAdj X Y (fromAdj X Y g) = g) ∧
      (∀ {X₁ X₂ : MooreDSpace} {Y₁ Y₂ : MultipointedDSpace}
          (u : MooreDSpaceHom X₁ X₂) (v : DSpaceHom Y₁ Y₂) (f : DSpaceHom (normalize X₂) Y₁),
        toAdj X₁ Y₂ (DSpaceHom.comp (DSpaceHom.comp (normalizeMap u) f) v) =
          MooreDSpaceHom.comp (MooreDSpaceHom.comp u (toAdj X₂ Y₁ f)) (denormalizeMap v))) :=
  ⟨toA, fromA, fun _ _ f => by cases f; rfl, fun _ _ g => by cases g; rfl,
    fun _ _ _ => rfl⟩

end OMA.P135738

namespace OMA.P135738

abbrev BC : Type := Bool × Set.Icc (0:ℝ) 1
abbrev QC : Type := Set.Icc (0:ℝ) 2

def ridR : Reparam 1 1 where
  toFun := id
  continuous_toFun := continuous_id
  monotone_toFun := monotone_id
  bijective_toFun := Function.bijective_id

def Bsp : MooreDSpace where
  Carrier := BC
  top := inferInstance
  states := {x | x.2.1 = 0 ∨ x.2.1 = 1}
  paths := {p | p.len = 1 ∧ ∃ (s : Bool) (r : Reparam p.len 1), ∀ t, p.toFun t = (s, r.toFun t)}
  endpoints_mem := by
    rintro p ⟨-, s, r, hr⟩
    constructor
    · left
      show (p.toFun _).2.1 = 0
      rw [hr, rp0 p.len_pos.le zero_le_one r]
    · right
      show (p.toFun _).2.1 = 1
      rw [hr, rp1 p.len_pos.le zero_le_one r]
  reparam_closed := by
    rintro p ⟨hl, s, r, hr⟩ r'
    exact ⟨hl, s, r'.comp r, fun t => hr (r'.toFun t)⟩
  concat_closed := by
    rintro p ⟨-, s, r, hr⟩ q ⟨-, s', r', hr'⟩ h
    exfalso
    have h1 : (p.finish).2.1 = 1 := by
      show (p.toFun _).2.1 = 1
      rw [hr, rp1 p.len_pos.le zero_le_one r]
    have h2 : (q.start).2.1 = 0 := by
      show (q.toFun _).2.1 = 0
      rw [hr', rp0 q.len_pos.le zero_le_one r']
    rw [h] at h1
    rw [h1] at h2
    exact one_ne_zero h2

def Asp : MooreDSpace where
  Carrier := Unit
  top := inferInstance
  states := Set.univ
  paths := ∅
  endpoints_mem := fun _ hp => (show False from hp).elim
  reparam_closed := fun _ hp => (show False from hp).elim
  concat_closed := fun _ hp => (show False from hp).elim

def fA : MooreDSpaceHom Asp Bsp where
  toFun := fun _ => ((false, ⟨1, zero_le_one, le_rfl⟩) : BC)
  continuous_toFun := continuous_const
  map_states := fun _ _ => Or.inr rfl
  map_paths := fun _ hp => (show False from hp).elim

def gA : MooreDSpaceHom Asp Bsp where
  toFun := fun _ => ((true, ⟨0, le_rfl, zero_le_one⟩) : BC)
  continuous_toFun := continuous_const
  map_states := fun _ _ => Or.inl rfl
  map_paths := fun _ hp => (show False from hp).elim

def qmap (x : BC) : QC :=
  bif x.1 then ⟨1 + x.2.1, by linarith [x.2.2.1], by linarith [x.2.2.2]⟩
  else ⟨x.2.1, x.2.2.1, by linarith [x.2.2.2]⟩

theorem qcont : Continuous qmap := by
  apply continuous_prod_of_discrete_left.2
  intro s
  cases s
  · exact (continuous_subtype_val).subtype_mk _
  · exact (continuous_const.add continuous_subtype_val).subtype_mk _

def QS : Set QC := {z | z.1 = 0 ∨ z.1 = 1 ∨ z.1 = 2}

inductive QP : MoorePath QC → Prop
  | base (p : MoorePath BC) (hp : p ∈ Bsp.paths) : QP (p.postcomp qmap qcont)
  | rep (p : MoorePath QC) (hp : QP p) (r : Reparam p.len p.len) : QP (p.reparam r)
  | cat (p q : MoorePath QC) (hp : QP p) (hq : QP q) (h : p.finish = q.start) :
      QP (concatMoorePath p q h)

theorem concat_start {X : Type} [TopologicalSpace X] (p q : MoorePath X) (h : p.finish = q.start) :
    (concatMoorePath p q h).start = p.start := by
  change (if (0 : ℝ) ≤ p.len then p.toFun _ else _) = p.toFun _
  rw [if_pos p.len_pos.le]
  exact congrArg p.toFun (Subtype.ext (min_eq_left p.len_pos.le))

theorem concat_finish {X : Type} [TopologicalSpace X] (p q : MoorePath X) (h : p.finish = q.start) :
    (concatMoorePath p q h).finish = q.finish := by
  change (if p.len + q.len ≤ p.len then _ else q.toFun _) = q.toFun _
  rw [if_neg (not_le.mpr (lt_add_of_pos_right p.len q.len_pos))]
  refine congrArg q.toFun (Subtype.ext ?_)
  change max (p.len + q.len - p.len) 0 = q.len
  rw [add_sub_cancel_left, max_eq_left q.len_pos.le]

theorem qmap_state (x : BC) (hx : x.2.1 = 0 ∨ x.2.1 = 1) : qmap x ∈ QS := by
  obtain ⟨s, t⟩ := x
  cases s <;> rcases hx with hx | hx <;> simp only at hx <;>
    simp [qmap, QS, hx] <;> norm_num

theorem QP_inv (p : MoorePath QC) (hp : QP p) :
    p.start ∈ QS ∧ p.finish ∈ QS ∧ 1 ≤ p.len := by
  induction hp with
  | base p hp =>
    have he := Bsp.endpoints_mem p hp
    exact ⟨qmap_state _ he.1, qmap_state _ he.2, le_of_eq hp.1.symm⟩
  | rep p hp r ih =>
    refine ⟨?_, ?_, ih.2.2⟩
    · show p.toFun (r.toFun ⟨0, le_rfl, p.len_pos.le⟩) ∈ QS
      rw [rp0 p.len_pos.le p.len_pos.le r]
      exact ih.1
    · show p.toFun (r.toFun ⟨p.len, p.len_pos.le, le_rfl⟩) ∈ QS
      rw [rp1 p.len_pos.le p.len_pos.le r]
      exact ih.2.1
  | cat p q hp hq h ih1 ih2 =>
    refine ⟨?_, ?_, ?_⟩
    · rw [concat_start]; exact ih1.1
    · rw [concat_finish]; exact ih2.2.1
    · show 1 ≤ p.len + q.len
      linarith [ih1.2.2, ih2.2.2]

def Qsp : MooreDSpace where
  Carrier := QC
  top := inferInstance
  states := QS
  paths := {p | QP p}
  endpoints_mem := fun p hp => ⟨(QP_inv p hp).1, (QP_inv p hp).2.1⟩
  reparam_closed := fun p hp r => QP.rep p hp r
  concat_closed := fun p hp q hq h => QP.cat p q hp hq h

def qhom : MooreDSpaceHom Bsp Qsp where
  toFun := qmap
  continuous_toFun := qcont
  map_states := fun x hx => qmap_state x hx
  map_paths := fun p hp => QP.base p hp

end OMA.P135738

namespace OMA.P135738

theorem postcomp_concat {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p q : MoorePath X) (h : p.finish = q.start) (F : X → Y) (hF : Continuous F) :
    (concatMoorePath p q h).postcomp F hF =
      concatMoorePath (p.postcomp F hF) (q.postcomp F hF) (congrArg F h) := by
  refine mp_eq _ _ rfl ?_
  intro s h1 h2
  change F (if s ≤ p.len then p.toFun _ else q.toFun _) =
    (if s ≤ p.len then F (p.toFun _) else F (q.toFun _))
  split_ifs <;> rfl

noncomputable def uFun (Z : MooreDSpace) (h : MooreDSpaceHom Bsp Z) : QC → Z.Carrier := fun z =>
  if z.1 ≤ 1 then h.toFun ((false, ⟨min z.1 1, le_min z.2.1 zero_le_one, min_le_right _ _⟩) : BC)
  else h.toFun ((true, ⟨max (z.1 - 1) 0, le_max_right _ _,
    max_le (by linarith [z.2.2]) zero_le_one⟩) : BC)

theorem uFun_cont (Z : MooreDSpace) (h : MooreDSpaceHom Bsp Z)
    (e : h.toFun ((false, ⟨1, zero_le_one, le_rfl⟩) : BC) = h.toFun ((true, ⟨0, le_rfl, zero_le_one⟩) : BC)) :
    Continuous (uFun Z h) := by
  have hc : Continuous (fun x : BC => h.toFun x) := h.continuous_toFun
  refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const ?_
  · exact hc.comp (Continuous.prodMk continuous_const
      ((continuous_subtype_val.min continuous_const).subtype_mk _))
  · exact hc.comp (Continuous.prodMk continuous_const
      (((continuous_subtype_val.sub continuous_const).max continuous_const).subtype_mk _))
  · intro z hz
    have h1 : (⟨min z.1 1, le_min z.2.1 zero_le_one, min_le_right _ _⟩ : Set.Icc (0:ℝ) 1) =
        ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext (by simp [hz])
    have h2 : (⟨max (z.1 - 1) 0, le_max_right _ _, max_le (by linarith [z.2.2]) zero_le_one⟩ :
        Set.Icc (0:ℝ) 1) = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext (by simp [hz])
    simp only [h1, h2]
    exact e

theorem uFun_q (Z : MooreDSpace) (h : MooreDSpaceHom Bsp Z)
    (e : h.toFun ((false, ⟨1, zero_le_one, le_rfl⟩) : BC) = h.toFun ((true, ⟨0, le_rfl, zero_le_one⟩) : BC))
    (x : BC) : uFun Z h (qmap x) = h.toFun x := by
  obtain ⟨s, t⟩ := x
  cases s
  · have ht : (qmap (false, t)).1 ≤ 1 := t.2.2
    simp only [uFun, if_pos ht]
    congr 2
    apply Subtype.ext
    exact min_eq_left t.2.2
  · by_cases ht : (qmap (true, t)).1 ≤ 1
    · simp only [uFun, if_pos ht]
      have ht0 : t.1 = 0 := by
        have : 1 + t.1 ≤ 1 := ht
        linarith [t.2.1]
      have h1 : (⟨min (qmap (true, t)).1 1, le_min (qmap (true, t)).2.1 zero_le_one,
          min_le_right _ _⟩ : Set.Icc (0:ℝ) 1) = ⟨1, zero_le_one, le_rfl⟩ :=
        Subtype.ext (min_eq_right (by show (1:ℝ) ≤ 1 + t.1; linarith))
      have h2 : t = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext ht0
      rw [h1, e, h2]
    · simp only [uFun, if_neg ht]
      congr 2
      apply Subtype.ext
      show max (1 + t.1 - 1) 0 = t.1
      rw [add_sub_cancel_left, max_eq_left t.2.1]

theorem qsurj (z : QC) : ∃ x : BC, qmap x = z ∧ (z ∈ QS → x ∈ Bsp.states) := by
  by_cases hz : z.1 ≤ 1
  · refine ⟨(false, ⟨z.1, z.2.1, hz⟩), rfl, ?_⟩
    rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; linarith
  · refine ⟨(true, ⟨z.1 - 1, by linarith, by linarith [z.2.2]⟩), Subtype.ext ?_, ?_⟩
    · show 1 + (z.1 - 1) = z.1
      ring
    · rintro (h | h | h)
      · exfalso; linarith
      · exfalso; linarith
      · exact Or.inr (show z.1 - 1 = 1 by linarith)

noncomputable def uHom (Z : MooreDSpace) (h : MooreDSpaceHom Bsp Z)
    (e : h.toFun ((false, ⟨1, zero_le_one, le_rfl⟩) : BC) = h.toFun ((true, ⟨0, le_rfl, zero_le_one⟩) : BC)) :
    MooreDSpaceHom Qsp Z where
  toFun := uFun Z h
  continuous_toFun := uFun_cont Z h e
  map_states := by
    intro z hz
    obtain ⟨x, rfl, hx⟩ := qsurj z
    show uFun Z h (qmap x) ∈ Z.states
    rw [uFun_q Z h e]
    exact h.map_states x (hx hz)
  map_paths := by
    intro p hp
    have hp' : QP p := hp
    clear hp
    induction hp' with
    | base p hp =>
      have : @MoorePath.postcomp QC Z.Carrier _ Z.top (p.postcomp qmap qcont) (uFun Z h)
          (uFun_cont Z h e) = @MoorePath.postcomp BC Z.Carrier _ Z.top p h.toFun h.continuous_toFun := by
        refine @mp_eq _ Z.top _ _ rfl ?_
        intro s h1 h2
        exact uFun_q Z h e _
      convert h.map_paths p hp using 1
      exact this
    | rep p hp r ih =>
      exact Z.reparam_closed _ ih r
    | cat p q hp hq hh ih1 ih2 =>
      have := @postcomp_concat QC Z.Carrier _ Z.top p q hh (uFun Z h) (uFun_cont Z h e)
      convert Z.concat_closed _ ih1 _ ih2 (congrArg (uFun Z h) hh) using 1
      exact this

theorem coeq : IsCoequalizerMoore fA gA qhom := by
  refine ⟨mhom_ext (funext fun _ => Subtype.ext (show (1:ℝ) = 1 + 0 by ring)), ?_⟩
  intro Z h hfg
  have e : h.toFun ((false, ⟨1, zero_le_one, le_rfl⟩) : BC) =
      h.toFun ((true, ⟨0, le_rfl, zero_le_one⟩) : BC) :=
    congrFun (congrArg MooreDSpaceHom.toFun hfg) ()
  refine ⟨uHom Z h e, mhom_ext (funext fun x => uFun_q Z h e x), ?_⟩
  intro u' hu'
  apply mhom_ext
  funext z
  obtain ⟨x, rfl, -⟩ := qsurj z
  show u'.toFun (qmap x) = uFun Z h (qmap x)
  rw [uFun_q Z h e]
  exact congrFun (congrArg MooreDSpaceHom.toFun hu') x

end OMA.P135738

namespace OMA.P135738

def Zp : Flow where
  States := Unit
  Path := fun _ _ => Prop
  top := fun _ _ => ⊤
  comp := fun _ _ => True
  continuous_comp := continuous_top
  comp_assoc := fun _ _ _ => rfl

def Dc (P : MoorePath QC) : Prop :=
  ∃ (p1 p2 : MoorePath QC) (hh : p1.finish = p2.start), QP p1 ∧ QP p2 ∧ concatMoorePath p1 p2 hh = P

def u1 (U : ForgetfulFlowLift) : FlowHom (U.obj Qsp) Zp where
  mapState := fun _ => ()
  mapPath := fun p => Dc p.1
  continuous_mapPath := continuous_top
  map_comp := fun p q => propext ⟨fun _ => trivial, fun _ =>
    ⟨p.1, q.1, p.2.2.2.trans q.2.2.1.symm, p.2.1, q.2.1, rfl⟩⟩

def u2 (U : ForgetfulFlowLift) : FlowHom (U.obj Qsp) Zp where
  mapState := fun _ => ()
  mapPath := fun p => Dc p.1 ∨ p.1.len = 1 + 1
  continuous_mapPath := continuous_top
  map_comp := fun p q => propext ⟨fun _ => trivial, fun _ =>
    Or.inl ⟨p.1, q.1, p.2.2.2.trans q.2.2.1.symm, p.2.1, q.2.1, rfl⟩⟩

def γa : MoorePath BC where
  len := 1
  len_pos := one_pos
  toFun := fun t => (false, t)
  continuous_toFun := continuous_const.prodMk continuous_id

def γb : MoorePath BC where
  len := 1
  len_pos := one_pos
  toFun := fun t => (true, t)
  continuous_toFun := continuous_const.prodMk continuous_id

theorem γa_mem : γa ∈ Bsp.paths := ⟨rfl, false, ridR, fun _ => rfl⟩
theorem γb_mem : γb ∈ Bsp.paths := ⟨rfl, true, ridR, fun _ => rfl⟩

def cA : MoorePath QC := γa.postcomp qmap qcont
def cB : MoorePath QC := γb.postcomp qmap qcont

theorem cAB : cA.finish = cB.start := Subtype.ext (show (1:ℝ) = 1 + 0 by ring)

noncomputable def cc : MoorePath QC := concatMoorePath cA cB cAB

def rcast {a b b' : ℝ} (h : b = b') (r : Reparam a b) : Reparam a b' := h ▸ r

theorem rcast_val {a b b' : ℝ} (h : b = b') (r : Reparam a b) (t : Set.Icc (0:ℝ) a) :
    ((rcast h r).toFun t).1 = (r.toFun t).1 := by
  subst h; rfl

noncomputable def ρ0 : Reparam (1 + 1) (1 / 2 + 3 / 2) :=
  Reparam.concat one_pos one_pos (by norm_num) (by norm_num)
    (Reparam.scale one_pos (by norm_num : (0:ℝ) < 1 / 2))
    (Reparam.scale one_pos (by norm_num : (0:ℝ) < 3 / 2))

noncomputable def ρ : Reparam (1 + 1) (1 + 1) := rcast (by norm_num) ρ0

theorem ρ_val : (ρ.toFun ⟨1, zero_le_one, by norm_num⟩).1 = 1 / 2 := by
  rw [ρ, rcast_val]
  dsimp only [ρ0, Reparam.concat]
  rw [if_pos le_rfl]
  show 1 / 2 / 1 * min (1:ℝ) 1 = 1 / 2
  norm_num

noncomputable def ww : MoorePath QC := cc.reparam ρ

theorem ww_mem : QP ww := QP.rep _ (QP.cat _ _ (QP.base _ γa_mem) (QP.base _ γb_mem) cAB) ρ

noncomputable def evalAt (P : MoorePath QC) (s : ℝ) : QC :=
  if hs : 0 ≤ s ∧ s ≤ P.len then P.toFun ⟨s, hs⟩ else ⟨0, le_rfl, by norm_num⟩

theorem cc_val (τ : Set.Icc (0:ℝ) cc.len) (hτ : τ.1 ≤ 1) : (cc.toFun τ).1 = τ.1 := by
  show ((if τ.1 ≤ 1 then cA.toFun _ else cB.toFun _ : QC)).1 = τ.1
  rw [if_pos hτ]
  show min τ.1 1 = τ.1
  exact min_eq_left hτ

theorem ww_eval : (evalAt ww 1).1 = 1 / 2 := by
  have h1 : (0:ℝ) ≤ 1 ∧ (1:ℝ) ≤ ww.len := ⟨zero_le_one, by show (1:ℝ) ≤ 1 + 1; norm_num⟩
  simp only [evalAt, dif_pos h1]
  show (cc.toFun (ρ.toFun ⟨1, zero_le_one, by norm_num⟩)).1 = 1 / 2
  have key := cc_val (ρ.toFun ⟨1, zero_le_one, by norm_num⟩) (by rw [ρ_val]; norm_num)
  rw [ρ_val] at key
  exact key

theorem concat_eval (p1 p2 : MoorePath QC) (hh : p1.finish = p2.start) (hl : p1.len = 1) :
    evalAt (concatMoorePath p1 p2 hh) 1 = p1.finish := by
  have h1 : (0:ℝ) ≤ 1 ∧ (1:ℝ) ≤ (concatMoorePath p1 p2 hh).len :=
    ⟨zero_le_one, by show (1:ℝ) ≤ p1.len + p2.len; linarith [p2.len_pos]⟩
  rw [evalAt, dif_pos h1]
  show (if (1:ℝ) ≤ p1.len then p1.toFun _ else p2.toFun _) = p1.toFun _
  rw [if_pos (le_of_eq hl.symm)]
  exact congrArg p1.toFun (Subtype.ext (show min (1:ℝ) p1.len = p1.len by rw [hl, min_self]))

theorem not_Dc_ww : ¬ Dc ww := by
  rintro ⟨p1, p2, hh, h1, h2, heq⟩
  have hl : p1.len + p2.len = 1 + 1 := congrArg MoorePath.len heq
  have i1 := QP_inv p1 h1
  have i2 := QP_inv p2 h2
  have hl1 : p1.len = 1 := by linarith [i1.2.2, i2.2.2]
  have he : (evalAt (concatMoorePath p1 p2 hh) 1).1 = (evalAt ww 1).1 :=
    congrArg (fun P => (evalAt P 1).1) heq
  rw [concat_eval p1 p2 hh hl1, ww_eval] at he
  rcases i1.2.1 with h | h | h <;> rw [h] at he <;> norm_num at he

theorem flow_fail (U : ForgetfulFlowLift) :
    ¬ (∀ {Z : Flow} (h : FlowHom (U.obj Bsp) Z),
      FlowHom.comp (U.map fA) h = FlowHom.comp (U.map gA) h →
      ∃ (u : FlowHom (U.obj Qsp) Z),
        FlowHom.comp (U.map qhom) u = h ∧
        ∀ (u' : FlowHom (U.obj Qsp) Z), FlowHom.comp (U.map qhom) u' = h → u' = u) := by
  intro H
  have hfg : FlowHom.comp (U.map fA) (FlowHom.comp (U.map qhom) (u1 U)) =
      FlowHom.comp (U.map gA) (FlowHom.comp (U.map qhom) (u1 U)) := by
    refine fhom_ext _ _ rfl ?_
    intro α β p
    exact (show False from p.2.1).elim
  obtain ⟨u, -, huniq⟩ := H (FlowHom.comp (U.map qhom) (u1 U)) hfg
  have e1 := huniq (u1 U) rfl
  have e2 : u2 U = u := by
    apply huniq
    refine fhom_ext _ _ rfl ?_
    intro α β p
    apply heq_of_eq
    show (Dc _ ∨ p.1.len = 1 + 1) = Dc _
    have hl : p.1.len = 1 := p.2.1.1
    apply propext
    constructor
    · rintro (h | h)
      · exact h
      · exfalso; rw [hl] at h; norm_num at h
    · exact Or.inl
  have e3 : u1 U = u2 U := e1.trans e2.symm
  let wB : MoorePathBetween Qsp ⟨ww.start, (QP_inv ww ww_mem).1⟩
      ⟨ww.finish, (QP_inv ww ww_mem).2.1⟩ := ⟨ww, ww_mem, rfl, rfl⟩
  have e4 : Dc ww = (Dc ww ∨ ww.len = 1 + 1) :=
    congrArg (fun F : FlowHom (U.obj Qsp) Zp => (F.mapPath wB : Prop)) e3
  have : Dc ww := by rw [e4]; exact Or.inr rfl
  exact not_Dc_ww this

theorem noRA (U : ForgetfulFlowLift) : ¬ HasRightAdjoint U := by
  rintro ⟨R, toAdj, fromAdj, hft, htf, hnat⟩
  apply flow_fail U
  intro Z h hfg
  have inj : ∀ {X : MooreDSpace} (a b : FlowHom (U.obj X) Z), toAdj X Z a = toAdj X Z b → a = b := by
    intro X a b hab
    rw [← hft X Z a, ← hft X Z b, hab]
  set k := toAdj Bsp Z h with hk
  have hk' : MooreDSpaceHom.comp fA k = MooreDSpaceHom.comp gA k := by
    rw [hk, ← hnat, ← hnat, hfg]
  obtain ⟨u, hu, huniq⟩ := coeq.2 k hk'
  refine ⟨fromAdj Qsp Z u, ?_, ?_⟩
  · apply inj
    rw [hnat, htf, hu]
  · intro v hv
    have : toAdj Qsp Z v = u := by
      apply huniq
      rw [← hnat, hv]
    rw [← this, hft]

end OMA.P135738

theorem OMA.solution : type_of% @OMA.S_mo_135738.main :=
  ⟨OMA.P135738.part1, fun U => ⟨⟨OMA.P135738.Asp, OMA.P135738.Bsp, OMA.P135738.Qsp,
    OMA.P135738.fA, OMA.P135738.gA, OMA.P135738.qhom, OMA.P135738.coeq,
    fun H => OMA.P135738.flow_fail U H.2⟩, OMA.P135738.noRA U⟩, ⟨OMA.P135738.Ulift⟩⟩

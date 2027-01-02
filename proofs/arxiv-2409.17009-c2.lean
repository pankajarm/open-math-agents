import OMAStatements.S_arxiv_2409_17009_c2
open OMA.S_arxiv_2409_17009_c2

namespace Stretched

variable {K : Type} [Field K] {r : ℕ}

private def axis (v : C K) : V K r := (0, topRow v.1, v.2)

private def expand (h : Params K r) : Directions K r :=
  ⟨(0,h.t), (0,h.u), (0,h.v), axis h.p, axis h.q, axis h.s⟩

private theorem injAxis (hr : 2 ≤ r) : Function.Injective (axis (K:=K) (r:=r)) := by
  intro u v h
  have hh := congrArg (fun x : V K r => x.2.1 ⟨r-1, by omega⟩) h
  have eq : r-1+1 = r := by omega
  simp only [axis, topRow, eq, if_true] at hh
  exact Prod.ext hh (congrArg (fun x => x.2.2) h)

private theorem inj (hr : 2 ≤ r) : Function.Injective (expand (K:=K) (r:=r)) := by
  rintro ⟨t,u,v,p,q,s⟩ ⟨t',u',v',p',q',s'⟩ h
  simp only [expand, Six.mk.injEq, Prod.mk.injEq, true_and] at h
  obtain ⟨rfl,rfl,rfl,hp,hq,hs⟩ := h
  rw [injAxis hr hp, injAxis hr hq, injAxis hr hs]

private theorem combineAxis (c : K) (u v : C K) :
    axis (r:=r) (combC c u v) = comb c (axis u) (axis v) := by
  simp only [axis,comb,combM,combC,mul_zero,add_zero,Prod.mk.injEq,true_and,and_true]
  funext i
  unfold topRow
  split <;> simp

private theorem xaxis (v : C K) : Xpow 1 (axis (r:=r) v) = 0 := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i
  have hn : i.val - 1 + 1 ≠ r ∨ i.val = 0 := by omega
  by_cases h : i.val = 0
  · simp [axis, Xpow,h]
  · have hh := hn.resolve_right h
    simp [axis,Xpow,topRow,hh]

private theorem xr (hr : 2 ≤ r) (m : M K r) : Xpow r (0,m) = 0 := by
  cases r with
  | zero => omega
  | succ n =>
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i
    have hi : ¬ n < i.val := by omega
    simp [Xpow,hi]

private theorem Yzero (a : K) (u : V K r) (h : u.1=0) (hy : a*u.2.2.1 = 0) :
    Y a u = 0 := by
  simp [Y, h, hy]
  funext i
  simp [topRow]

private theorem Zzero (b : K) (u : V K r) (h : u.1=0) (hz : b*u.2.2.2 = 0) :
    Z b u = 0 := by
  simp [Z, h, hz]
  funext i
  simp [topRow]

private theorem cz (u v : V K r) : comb 0 u v = v := by
  simp [comb,combM]

private theorem build (hr : 2 ≤ r) : excess r (0 : K) 0 := by
  refine ⟨expand, inj hr, ?_, ?_⟩
  · intro c h k
    simp only [expand,sixComb,combineAxis]
    simp [comb,combM]
  · intro h
    have hx (i : ℕ) (m : M K r) : (Xpow i (0,m)).1 = 0 := by cases i <;> rfl
    have hy (i : ℕ) (m : M K r) : Y 0 (Xpow i (0,m)) = 0 :=
      Yzero _ _ (hx i m) (zero_mul _)
    have hz (i : ℕ) (m : M K r) : Z 0 (Xpow i (0,m)) = 0 :=
      Zzero _ _ (hx i m) (zero_mul _)
    have hya (v : C K) : Y 0 (axis (r:=r) v) = 0 := Yzero _ _ rfl (zero_mul _)
    have hza (v : C K) : Z 0 (axis (r:=r) v) = 0 := Zzero _ _ rfl (zero_mul _)
    have hym (m : M K r) : Y 0 (0,m) = 0 := hy 0 m
    have hzm (m : M K r) : Z 0 (0,m) = 0 := hz 0 m
    simp only [tangent,expand, xr hr,xaxis,cz,hy,hz,hya,hza,hym,hzm]
    simp

open scoped Classical

private noncomputable def radical (a b : K) : V K r :=
  (0,0,if a = 0 then 1 else 0,if b = 0 then 1 else 0)

private theorem powers {a b : K} {v : V K r} (h : line (radical a b) v) (i : Fin r) :
    v.2.1 i = 0 := by
  obtain ⟨c,rfl⟩ := h
  simp [comb,combM,radical]

private theorem extract (hr : 2 ≤ r) {a b : K} {v : V K r}
    (hx : line (radical a b) (Xpow 1 v)) (hy : line (radical a b) (Y a v))
    (hz : line (radical a b) (Z b v)) :
    v.1 = 0 ∧ (∀ i : Fin r, i.val + 1 < r → v.2.1 i = 0) ∧
    a*v.2.2.1 = 0 ∧ b*v.2.2.2 = 0 := by
  have he : r-1+1 = r := by omega
  refine ⟨powers hx ⟨0,by omega⟩,?_,?_,?_⟩
  · intro i hi
    have h := powers hx ⟨i.val+1,hi⟩
    simpa [Xpow] using h
  · simpa [Y,topRow,he] using powers hy ⟨r-1,by omega⟩
  · simpa [Z,topRow,he] using powers hz ⟨r-1,by omega⟩

private theorem flag (hr : 2 ≤ r) {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) :
    broken r a b := by
  let w : V K r := axis (1,0,0)
  have he : r-1+1 = r := by omega
  have hxe : Xpow 1 (radical (r:=r) a b) = 0 := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i
    simp [Xpow,radical]
  refine ⟨radical a b,hxe, Yzero _ _ rfl ?_,Zzero _ _ rfl ?_,?_,
    xaxis (1,0,0),Yzero _ w rfl (mul_zero _),Zzero _ w rfl (mul_zero _),?_⟩
  · by_cases h : a = 0 <;> simp [radical,h]
  · by_cases h : b = 0 <;> simp [radical,h]
  · intro hw
    have h := powers hw ⟨r-1,by omega⟩
    simp [topRow,he] at h
  · intro v hx hy hz
    obtain ⟨h0,hx',ha,hb⟩ := extract hr hx hy hz
    let j : Fin r := ⟨r-1, by omega⟩
    refine ⟨v.2.1 j,v.2.2.1+v.2.2.2,Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · simp [comb,h0,radical]
    · funext i
      by_cases hi : i.val+1=r
      · have hij : i = j := Fin.ext (by unfold j; simp; omega)
        simp [comb,combM,radical,topRow,hij,show j.val+1=r from he]
      · simp [comb,combM,radical,topRow,hi,hx' i (by omega)]
    · by_cases ha' : a = 0
      · have hb' := hab.resolve_left (not_not.mpr ha')
        have hv := (mul_eq_zero.mp hb).resolve_left hb'
        apply Prod.ext <;> simp [comb,combM,radical,ha',hb',hv]
      · have hu := (mul_eq_zero.mp ha).resolve_left ha'
        by_cases hb' : b = 0
        · apply Prod.ext <;> simp [comb,combM,radical,ha',hb',hu]
        · have hv := (mul_eq_zero.mp hb).resolve_left hb'
          apply Prod.ext <;> simp [comb,combM,radical,ha',hb',hu,hv]

end Stretched

open Stretched

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_17009_c2.main := by
  intro K _ r hr
  refine ⟨build hr,?_⟩
  intro a b h
  apply flag hr
  by_cases ha : a = 0
  · right
    intro hb
    subst a b
    exact h (build hr)
  · exact Or.inl ha

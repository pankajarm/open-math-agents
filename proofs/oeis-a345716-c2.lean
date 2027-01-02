import OMAStatements.S_oeis_a345716_c2

-- Problem: OEIS A345716 edition. The site asks to prove a(n) = C(n+1,3,2) for all even n, where a(n) is
-- the least number of nonattacking rooks covering the size-n right tetrahedral board and C(v,3,2) is
-- the covering number. Statement: statements/oeis-a345716-c2.lean (declaration OMA.S_oeis_a345716_c2.main).
-- Credit: conjunct (i) is the merged parent proof by @my-other-github-account (PR #48730), copied
-- verbatim in namespace Rook. Changes made so it compiles under full Mathlib: a space after some
-- comparison signs (Mathlib declares the infix tokens for matroid minors and order segments), two
-- simp-then-close steps joined with <;>, and heartbeat options on the decide_cbv base cases.
-- Its closing theorem is renamed Rook.parent_main and stated on this edition's copied definitions.
--
-- The rest (namespace A345716c2Cov) proves C(2k+1,3,2) = ((2k)(2k+1)+5)/6 for k >= 1 (Fort and
-- Hedlund 1958). Lower bound: there are C(2k+1,2) pairs and each triple holds three of them.
-- Upper bound: explicit coverings. Points are layers G x ZMod 3 plus at most two extra points.
-- For every 2-subset {x,y} of G and layer j there is the block {(x,j),(y,j),(phi(x+y),j+1)}.
-- v = 6t+3, G = ZMod(2t+1), phi = halving, plus the 2t+1 vertical triples {(x,0),(x,1),(x,2)} (Bose).
-- v = 6t+1, G = ZMod(2t), phi = the half-idempotent relabelling psi, one extra point (Skolem).
-- v = 6t+5, G = ZMod(2t+1), phi(s) = -s/2, two extra points and four triples on the five points
-- {inl 0, inl 1, (0,0), (0,1), (0,2)}; the pairs (x,j),(-x,j+1) go to the extra points.
-- Each construction is checked by algebra in ZMod, not by evaluation.


-- Credit: @my-other-github-account. Single-file port of our independently checked proof:
-- https://github.com/my-other-github-account/oeis-a345716-proof/tree/b7b9490576ec80e43c6aea6de7da440193c65a32

-- Geometry.lean
namespace Rook
abbrev Pt := Nat × Nat × Nat
def board (n : Nat) (p : Pt) := p.1+p.2.1+p.2.2<n
def line (p q : Pt) := (p.1=q.1 ∧ p.2.1=q.2.1) ∨ (p.1=q.1 ∧ p.2.2=q.2.2) ∨ (p.2.1=q.2.1 ∧ p.2.2=q.2.2)
def shift (m : Nat) (p : Pt) : Pt := (m+p.1,m+p.2.1,m+p.2.2)
def covers (S : List Pt) (p : Pt) := ∃ q ∈ S, line q p
instance (p q : Pt) : Decidable (line p q) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))
instance (n : Nat) (p : Pt) : Decidable (board n p) := inferInstanceAs (Decidable (_ < _))
instance (S : List Pt) (p : Pt) : Decidable (covers S p) := List.decidableBEx _ _
 lemma shiftedCoverage {S : List Pt} {c m x y z : Nat}
    (seed : ∀ p, board (2*c) p → covers S p)
    (hx : m ≤ x) (hy : m ≤ y) (hz : m ≤ z) (h : x+y+z < 3*m+2*c) :
    covers (S.map (shift m)) (x,y,z) := by
  obtain ⟨q,hq,hl⟩ := seed (x-m,y-m,z-m) (by simp [board]; omega)
  refine ⟨shift m q, List.mem_map.mpr ⟨q,hq,rfl⟩, ?_⟩
  simp only [line,shift] at hl ⊢
  rcases hl with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega,by omega⟩)

-- Seeds.lean
def checked (n : Nat) (S : List Pt) := ∀ x ∈ List.range n, ∀ y ∈ List.range n, ∀ z ∈ List.range n, board n (x,y,z) → covers S (x,y,z)
instance (n : Nat) (S : List Pt) : Decidable (checked n S) := List.decidableBAll _ _
lemma fromCheck {n S} (hc : checked n S) (p : Pt) (hp : board n p) : covers S p := by
  obtain ⟨x,y,z⟩ := p
  have h : x+y+z<n := hp
  exact hc x (List.mem_range.mpr (by omega)) y (List.mem_range.mpr (by omega)) z (List.mem_range.mpr (by omega)) hp
def S3 : List Pt := [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0), (0, 2, 2), (2, 0, 2), (2, 2, 0)]
set_option maxHeartbeats 1000000 in
lemma seed3 : checked 6 S3 := by decide_cbv
def S4 : List Pt := [(0, 0, 2), (0, 1, 1), (0, 2, 0), (1, 0, 1), (1, 1, 0), (2, 0, 0), (1, 2, 2), (2, 1, 2), (2, 2, 1), (0, 3, 3), (3, 0, 3), (3, 3, 0)]
set_option maxHeartbeats 1000000 in
lemma seed4 : checked 8 S4 := by decide_cbv
def S5 : List Pt := [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0), (0, 2, 2), (2, 0, 2), (2, 2, 0), (0, 3, 3), (1, 2, 3), (1, 3, 2), (2, 1, 3), (2, 3, 1), (3, 0, 3), (3, 1, 2), (3, 2, 1), (3, 3, 0), (0, 4, 4), (4, 0, 4), (4, 4, 0)]
set_option maxHeartbeats 1000000 in
lemma seed5 : checked 10 S5 := by decide_cbv
def plus (m i k : Nat) := if i+k< m then i+k else i+k-m
def diff (m i j : Nat) := if i≤j then j-i else m+j-i
def A (a k : Nat) := if k<a then 2*k else 2*(k-a)+1
def Ai (v : Nat) (a : Nat) := if v%2=0 then v/2 else a+v/2
def B (a k : Nat) := if k<a then k else if k+1<2*a then k+1 else a
def Bi (a v : Nat) := if v<a then v else if v=a then 2*a-1 else v-1
lemma plus_lt {m i k} (hi : i< m) (hk : k< m) : plus m i k < m := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma diff_lt {m i j} (hi : i< m) (hj : j< m) : diff m i j < m := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma plus_diff {m i j} (hi : i< m) (hj : j< m) : plus m i (diff m i j) = j := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma diff_plus {m i k} (hi : i< m) (hk : k< m) : diff m i (plus m i k) = k := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma A_lt {a k} (hk : k<2*a) : A a k < 2*a := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma Ai_lt {a v} (hv : v<2*a) : Ai v a < 2*a := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma A_Ai {a v} (hv : v<2*a) : A a (Ai v a) = v := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma Ai_A {a k} (hk : k<2*a) : Ai (A a k) a = k := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma B_lt {a k} (hk : k<2*a) : B a k < 2*a := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma Bi_lt {a v} (hv : v<2*a) : Bi a v < 2*a := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma B_Bi {a v} (hv : v<2*a) : B a (Bi a v) = v := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma Bi_B {a k} (hk : k<2*a) : Bi a (B a k) = k := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma link {a k i} (hk : k+1<2*a) (hi : i<2*a) :
 plus (2*a) (plus (2*a) i k) (B a k) = plus (2*a) i (A a k) := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)

-- Grid.lean
-- Tail transposition in [0,m+c); exchange the final c inner positions with the outer c.
def swap (m c i : Nat) := if i< m-c then i else if i< m then i+c else i-c
lemma swap_lt {m c i} (hc : c≤ m) (hi : i< m+c) : swap m c i< m+c := by unfold swap; grind
 lemma swap_inv {m c i} (hc : c≤ m) (hi : i< m+c) : swap m c (swap m c i) = i := by unfold swap; grind +splitIte
-- Identity extension of a permutation; each row/column on an inner axis has this form.
def ext (m : Nat) (f : Nat → Nat) (i : Nat) := if i< m then f i else i
 lemma ext_lt {m c i f} (hf : ∀ j, j< m → f j< m) (hi : i< m+c) : ext m f i< m+c := by unfold ext; split <;> grind
 lemma ext_inv {m i f g} (hf : ∀ j, j< m → f j< m) (hg : ∀ j, j< m → g (f j)=j) : ext m g (ext m f i)=i := by unfold ext; grind +splitIte
 lemma readCol {m i j} (hi : i< m) (hj : j< m) : diff m (diff m i j) j=i := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
def permute (m c : Nat) (key sym : Nat → Nat) (j : Nat) := ext m sym (swap m c (ext m key j))
lemma permute_inv {m c i f g h l} (hc : c≤ m) (hi : i< m+c)
    (hf : ∀ j, j< m → f j< m) (hg : ∀ j, j< m → g (f j)=j)
    (hh : ∀ j, j< m → h j< m) (hl : ∀ j, j< m → l (h j)=j) :
    permute m c l g (permute m c f h i)=i := by
  unfold permute
  rw [ext_inv hh hl, swap_inv hc (ext_lt hf hi), ext_inv hf hg]

-- Latin.lean
def row (a c x y : Nat) := permute (2*a) c (diff (2*a) x) (fun k => plus (2*a) x (A a k)) y
def col (a c x y : Nat) := permute (2*a) c (fun i => diff (2*a) i y) (fun k => plus (2*a) y (B a k)) x
-- Both descriptions of the same interior cell.
lemma agree {a c x y} (hc : 0< c) (hx : x<2*a) (hy : y<2*a) : row a c x y=col a c x y := by
  let k := diff (2*a) x y
  have hk : k<2*a := diff_lt hx hy
  have eqy : plus (2*a) x k=y := plus_diff hx hy
  simp only [row,col,permute,ext,if_pos hx,if_pos hy]
  change (if swap (2*a) c k < 2*a then _ else _) = _
  by_cases h : k<2*a-c
  · have hs : swap (2*a) c k=k := by simp [swap,h]
    have hh := link (i:=x) (a:=a) (k:=k) (by omega) hx
    rw [eqy] at hh
    change (if swap (2*a) c k < 2*a then _ else _) = (if swap (2*a) c k < 2*a then _ else _)
    change (if swap (2*a) c k < 2*a then plus (2*a) x (A a (swap (2*a) c k)) else swap (2*a) c k) = (if swap (2*a) c k < 2*a then plus (2*a) y (B a (swap (2*a) c k)) else swap (2*a) c k)
    simp only [hs,if_pos hk]; exact hh.symm
  · have hh : ¬ k+c<2*a := by omega
    change (if swap (2*a) c k < 2*a then _ else _) = (if swap (2*a) c k < 2*a then _ else _)
    simp [swap,h,hk,hh]
def rowInv (a c x : Nat) := permute (2*a) c (fun z => Ai (diff (2*a) x z) a) (plus (2*a) x)
def colInv (a c y : Nat) := permute (2*a) c (fun z => Bi a (diff (2*a) y z)) (fun k => diff (2*a) k y)
lemma row_left {a c x y} (hc : c≤2*a) (hx : x<2*a) (hy : y<2*a+c) : rowInv a c x (row a c x y)=y := by
  apply permute_inv hc hy (fun j hj => diff_lt hx hj) (fun j hj => plus_diff hx hj) (fun j hj => plus_lt hx (A_lt hj))
  intro j hj; simp only [diff_plus hx (A_lt hj),Ai_A hj]
lemma row_right {a c x z} (hc : c≤2*a) (hx : x<2*a) (hz : z<2*a+c) : row a c x (rowInv a c x z)=z := by
  apply permute_inv hc hz (fun j hj => Ai_lt (diff_lt hx hj)) _ (fun j hj => plus_lt hx hj) (fun j hj => diff_plus hx hj)
  intro j hj; simp only [A_Ai (diff_lt hx hj),plus_diff hx hj]
lemma col_left {a c x y} (hc : c≤2*a) (hx : x<2*a+c) (hy : y<2*a) : colInv a c y (col a c x y)=x := by
  apply permute_inv hc hx (fun j hj => diff_lt hj hy) (fun j hj => readCol hj hy) (fun j hj => plus_lt hy (B_lt hj))
  intro j hj; simp only [diff_plus hy (B_lt hj),Bi_B hj]
lemma col_right {a c y z} (hc : c≤2*a) (hy : y<2*a) (hz : z<2*a+c) : col a c (colInv a c y z) y=z := by
  apply permute_inv hc hz (fun j hj => Bi_lt (diff_lt hy hj)) _ (fun j hj => diff_lt hj hy) (fun j hj => readCol hj hy)
  intro j hj; simp only [B_Bi (diff_lt hy hj),plus_diff hy hj]

-- Exterior.lean
lemma pBound {m c i f g} (hc : c≤ m) (hi : i< m+c) (hf : ∀ j, j< m → f j< m) (hg : ∀ j, j< m → g j< m) : permute m c f g i< m+c := ext_lt hg (swap_lt hc (ext_lt hf hi))
lemma row_bound {a c x y} (hc : c≤2*a) (hx : x<2*a) (hy : y<2*a+c) : row a c x y<2*a+c := pBound hc hy (fun j h => diff_lt hx h) (fun j h => plus_lt hx (A_lt h))
lemma rowInv_bound {a c x y} (hc : c≤2*a) (hx : x<2*a) (hy : y<2*a+c) : rowInv a c x y<2*a+c := pBound hc hy (fun j h => Ai_lt (diff_lt hx h)) (fun j h => plus_lt hx h)
lemma colInv_bound {a c x y} (hc : c≤2*a) (hx : x<2*a) (hy : y<2*a+c) : colInv a c x y<2*a+c := pBound hc hy (fun j h => Bi_lt (diff_lt hx h)) (fun j h => diff_lt h hx)
lemma row_outer {a c x y} (hx : x<2*a) (hy : 2*a≤y) (hd : y<2*a+c) : row a c x y = plus (2*a) x (A a (y-c)) := by
  have h : y-c<2*a := by omega
  simp [row,permute,ext,swap,show ¬y<2*a-c by omega,show ¬y<2*a by omega,h]
lemma col_outer {a c x y} (hx : x<2*a) (hy : 2*a≤y) (hd : y<2*a+c) : col a c y x = plus (2*a) x (B a (y-c)) := by
  have h : y-c<2*a := by omega
  simp [col,permute,ext,swap,show ¬y<2*a-c by omega,show ¬y<2*a by omega,h]
def val (a c x y : Nat) := if x<2*a then row a c x y else col a c x y
def width (a c x : Nat) := if x<2*a then 2*a+c else 2*a
def Q1 (a c : Nat) : List Pt := (List.range (2*a+c)).flatMap fun x => (List.range (width a c x)).map fun y => (x,y,val a c x y)
lemma xy {a c x y z} : (x,y,z) ∈ Q1 a c ↔ x<2*a+c ∧ y<2*a+c ∧ (x<2*a ∨ y<2*a) ∧ val a c x y=z := by
  simp only [Q1,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq,width]; grind +splitIte
lemma useRow {a c x y} (hx : x<2*a) : val a c x y=row a c x y := if_pos hx
lemma useCol {a c x y} (hc : 0< c) (hy : y<2*a) : val a c x y=col a c x y := by unfold val; split <;> first | apply agree hc ‹_› hy | rfl

-- Projection.lean
def key (a c i j : Nat) := i<2*a+c ∧ j<2*a+c ∧ (i<2*a ∨ j<2*a)
lemma bounds {a c x y z} (hc : 0< c) (hd : c≤2*a) (h : (x,y,z) ∈ Q1 a c) : key a c x y ∧ key a c x z ∧ key a c y z := by
  obtain ⟨hx,hy,hxy,e⟩ := xy.mp h
  by_cases h1 : x<2*a
  · rw [useRow h1] at e
    have hz := row_bound hd h1 hy
    by_cases h2 : y<2*a
    · unfold key; omega
    · rw [row_outer h1 (by omega) hy] at e
      have := plus_lt h1 (A_lt (show y-c<2*a by omega)); unfold key; omega
  · have h2 : y<2*a := by omega
    rw [useCol hc h2,col_outer h2 (by omega) hx] at e
    have := plus_lt h2 (B_lt (show x-c<2*a by omega)); unfold key; omega
 lemma projXY {a c x y} : (∃ z, (x,y,z) ∈ Q1 a c) ↔ key a c x y := by simp [xy,key]
lemma solveShift {m k z} (hk : k< m) (hz : z< m) : plus m (diff m k z) k=z := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma projXZ {a c x z} (hc : 0< c) (hd : c≤2*a) : (∃ y, (x,y,z) ∈ Q1 a c) ↔ key a c x z := by
  constructor
  · rintro ⟨_,h⟩; exact (bounds hc hd h).2.1
  rintro ⟨hi,hz,hor⟩
  by_cases hx : x<2*a
  · let t := rowInv a c x z
    have ht : t<2*a+c := rowInv_bound hd hx hz
    refine ⟨t,xy.mpr ⟨by omega,by omega,by omega,?_⟩⟩
    rw [useRow hx]; exact row_right hd hx hz
  · have hzi : z<2*a := by omega
    have hk := B_lt (show x-c<2*a by omega)
    let t := diff (2*a) (B a (x-c)) z
    have ht : t<2*a := diff_lt hk hzi
    refine ⟨t,xy.mpr ⟨by omega,by omega,by omega,?_⟩⟩
    rw [useCol hc ht,col_outer ht (by omega) hi]; exact solveShift hk hzi
lemma projYZ {a c y z} (hc : 0< c) (hd : c≤2*a) : (∃ x, (x,y,z) ∈ Q1 a c) ↔ key a c y z := by
  constructor
  · rintro ⟨_,h⟩; exact (bounds hc hd h).2.2
  rintro ⟨hi,hz,hor⟩
  by_cases hx : y<2*a
  · let t := colInv a c y z
    have ht : t<2*a+c := colInv_bound hd hx hz
    refine ⟨t,xy.mpr ⟨by omega,by omega,by omega,?_⟩⟩
    rw [useCol hc hx]; exact col_right hd hx hz
  · have hzi : z<2*a := by omega
    have hk := A_lt (show y-c<2*a by omega)
    let t := diff (2*a) (A a (y-c)) z
    have ht : t<2*a := diff_lt hk hzi
    refine ⟨t,xy.mpr ⟨by omega,by omega,by omega,?_⟩⟩
    rw [useRow ht,row_outer ht (by omega) hi]; exact solveShift hk hzi

-- Joined.lean
def tx (d : Nat) (p : Pt) : Pt := (p.1,d+p.2.1,d+p.2.2)
def ty (d : Nat) (p : Pt) : Pt := (d+p.1,p.2.1,d+p.2.2)
def tz (d : Nat) (p : Pt) : Pt := (d+p.1,d+p.2.1,p.2.2)
def joined (a c : Nat) (S H : List Pt) :=
 let d := 2*a+c
 Q1 a c ++ S.map (shift (2*a)) ++ H.map (tx d) ++ H.map (ty d) ++ H.map (tz d)
lemma liftCov {f : Pt → Pt} {H p} (hf : ∀ q r, line q r → line (f q) (f r)) (h : covers H p) : covers (H.map f) (f p) := by
 obtain ⟨q,hq,hl⟩ := h; exact ⟨_,List.mem_map.mpr ⟨q,hq,rfl⟩,hf _ _ hl⟩
lemma includeCov {A B : List Pt} {p} (inc : ∀ t ∈ A,t ∈ B) (h : covers A p) : covers B p := by obtain ⟨q,hq,hl⟩ := h; exact ⟨_,inc _ hq,hl⟩
lemma joinedCoverage {a c : Nat} {S H : List Pt} (hc : 0< c) (hd : c≤2*a)
 (seed : ∀ p,board (2*c) p → covers S p) (child : ∀ p,board (2*a) p → covers H p)
 (p : Pt) (hp : board (6*a+2*c) p) : covers (joined a c S H) p := by
 obtain ⟨x,y,z⟩ := p
 change x+y+z<6*a+2*c at hp
 let d := 2*a+c
 by_cases hXY : key a c x y
 · obtain ⟨z₀,h⟩ := (projXY).mpr hXY
   exact ⟨(x,y,z₀),by simp [joined,h],Or.inl ⟨rfl,rfl⟩⟩
 by_cases hXZ : key a c x z
 · obtain ⟨y₀,h⟩ := (projXZ hc hd).mpr hXZ
   exact ⟨(x,y₀,z),by simp [joined,h],Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
 by_cases hYZ : key a c y z
 · obtain ⟨x₀,h⟩ := (projYZ hc hd).mpr hYZ
   exact ⟨(x₀,y,z),by simp [joined,h],Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
 by_cases htx : d≤y ∧ d≤z
 · have h := child (x,y-d,z-d) (by simp [board,d] at *; omega)
   have t := liftCov (f:=tx d) (fun _ _ l => by simpa [tx,line] using l) h
   have e : tx d (x,y-d,z-d)=(x,y,z) := by simp [tx] <;> omega
   rw [e] at t
   exact includeCov (fun _ ht => by simp only [joined,List.mem_append,d] at *; solve_by_elim (maxDepth := 6) [Or.inl, Or.inr]) t
 by_cases hty : d≤x ∧ d≤z
 · have h := child (x-d,y,z-d) (by simp [board,d] at *; omega)
   have t := liftCov (f:=ty d) (fun _ _ l => by simpa [ty,line] using l) h
   have e : ty d (x-d,y,z-d)=(x,y,z) := by simp [ty] <;> omega
   rw [e] at t
   exact includeCov (fun _ ht => by simp only [joined,List.mem_append,d] at *; solve_by_elim (maxDepth := 6) [Or.inl, Or.inr]) t
 by_cases htz : d≤x ∧ d≤y
 · have h := child (x-d,y-d,z) (by simp [board,d] at *; omega)
   have t := liftCov (f:=tz d) (fun _ _ l => by simpa [tz,line] using l) h
   have e : tz d (x-d,y-d,z)=(x,y,z) := by simp [tz] <;> omega
   rw [e] at t
   exact includeCov (fun _ ht => by simp only [joined,List.mem_append,d] at *; solve_by_elim (maxDepth := 6) [Or.inl, Or.inr]) t
 unfold key at hXY hXZ hYZ
 dsimp [d] at htx hty htz
 have t := shiftedCoverage seed (x:=x) (y:=y) (z:=z) (m:=2*a) (by omega) (by omega) (by omega) (by omega)
 exact includeCov (fun _ ht => by simp only [joined,List.mem_append]; solve_by_elim (maxDepth := 6) [Or.inl, Or.inr]) t

-- Cost.lean
lemma rowsLength {a c} (n : Nat) : ((List.range n).flatMap fun x => (List.range (width a c x)).map fun y => (x,y,val a c x y)).length = n*(2*a) + min n (2*a)*c := by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [List.range_succ,List.flatMap_append,List.length_append,ih]; simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_map,List.length_range]
   by_cases h : n<2*a
   · simp only [width,h,ite_true,ite_false, Nat.min_eq_left (Nat.le_of_lt h),Nat.min_eq_left (show n+1≤2*a by omega)]; grind
   · simp only [width,h,ite_true,ite_false, Nat.min_eq_right (show 2*a≤n by omega),Nat.min_eq_right (show 2*a≤n+1 by omega)]; grind
 lemma extLength (a c : Nat) : (Q1 a c).length = (2*a+c)*(2*a)+(2*a)*c := by unfold Q1; rw [rowsLength,Nat.min_eq_right (by omega)]
 lemma joinedLength (a c S H) : (joined a c S H).length = (2*a+c)*(2*a)+(2*a)*c+S.length+3*H.length := by simp [joined,extLength]; omega

-- CostResidues.lean
def F (n : Nat) := (n*(n+1)+5)/6
 lemma cost6 (n : Nat) : F (n+6)=F n+2*n+7 := by
  have e : (n+6)*(n+6+1)+5 = n*(n+1)+5+(2*n+7)*6 := by grind
  simp [F,e,Nat.add_mul_div_right]; omega
 lemma cost18 (n : Nat) : F (n+18)=F n+6*n+57 := by
  rw [show n+18=n+6+6+6 by omega,cost6,cost6,cost6]; omega
 lemma propagateCost {d h n E : Nat} (hn : n=2*d+h) (start : d*d+3*F h=F n+E) : ∀ k : Nat, (d+6*k)*(d+6*k)+3*F (h+6*k)=F (n+18*k)+E := by
  intro k; induction k with
  | zero => simpa using start
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc h,←Nat.add_assoc n,cost6,cost18]; grind
lemma cost18res (k : Nat) : (6+6*k)*(6+6*k)+3*F (6+6*k)=F (18+18*k)+0 := propagateCost (by decide) (by decide) k
lemma cost20res (k : Nat) : (7+6*k)*(7+6*k)+3*F (6+6*k)=F (20+18*k)+0 := propagateCost (by decide) (by decide) k
lemma cost22res (k : Nat) : (8+6*k)*(8+6*k)+3*F (6+6*k)=F (22+18*k)+0 := propagateCost (by decide) (by decide) k
lemma cost24res (k : Nat) : (8+6*k)*(8+6*k)+3*F (8+6*k)=F (24+18*k)+0 := propagateCost (by decide) (by decide) k
lemma cost26res (k : Nat) : (9+6*k)*(9+6*k)+3*F (8+6*k)=F (26+18*k)+0 := propagateCost (by decide) (by decide) k
lemma cost28res (k : Nat) : (10+6*k)*(10+6*k)+3*F (8+6*k)=F (28+18*k)+0 := propagateCost (by decide) (by decide) k
lemma cost30res (k : Nat) : (11+6*k)*(11+6*k)+3*F (8+6*k)=F (30+18*k)+2 := propagateCost (by decide) (by decide) k
lemma cost32res (k : Nat) : (12+6*k)*(12+6*k)+3*F (8+6*k)=F (32+18*k)+4 := propagateCost (by decide) (by decide) k
lemma cost34res (k : Nat) : (13+6*k)*(13+6*k)+3*F (8+6*k)=F (34+18*k)+6 := propagateCost (by decide) (by decide) k

-- Unique.lean
lemma shiftCancel {m i j k} (hi : i< m) (hj : j< m) (hk : k< m) (e : plus m i k=plus m j k) : i=j := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma rowUnique {a c x z j k} (hc : 0< c) (hd : c≤2*a) (h : (x,j,z) ∈ Q1 a c) (l : (x,k,z) ∈ Q1 a c) : j=k := by
 obtain ⟨x₁,y₁,u₁,e₁⟩ := xy.mp h
 obtain ⟨x₂,y₂,u₂,e₂⟩ := xy.mp l
 by_cases hi : x<2*a
 · rw [useRow hi] at e₁ e₂
   have e := congrArg (rowInv a c x) (e₁.trans e₂.symm)
   rwa [row_left hd hi y₁,row_left hd hi y₂] at e
 · have hj : j<2*a := by omega
   have hk : k<2*a := by omega
   rw [useCol hc hj,col_outer hj (by omega) x₁] at e₁
   rw [useCol hc hk,col_outer hk (by omega) x₂] at e₂
   exact shiftCancel hj hk (B_lt (by omega)) (e₁.trans e₂.symm)
lemma colUnique {a c y z j k} (hc : 0< c) (hd : c≤2*a) (h : (j,y,z) ∈ Q1 a c) (l : (k,y,z) ∈ Q1 a c) : j=k := by
 obtain ⟨x₁,y₁,u₁,e₁⟩ := xy.mp h
 obtain ⟨x₂,y₂,u₂,e₂⟩ := xy.mp l
 by_cases hi : y<2*a
 · rw [useCol hc hi] at e₁ e₂
   have e := congrArg (colInv a c y) (e₁.trans e₂.symm)
   rwa [col_left hd x₁ hi,col_left hd x₂ hi] at e
 · have hj : j<2*a := by omega
   have hk : k<2*a := by omega
   rw [useRow hj,row_outer hj (by omega) y₁] at e₁
   rw [useRow hk,row_outer hk (by omega) y₂] at e₂
   exact shiftCancel hj hk (A_lt (by omega)) (e₁.trans e₂.symm)
lemma exteriorUnique {a c} (hc : 0< c) (hd : c≤2*a) {p q : Pt} (hp : p ∈ Q1 a c) (hq : q ∈ Q1 a c) (hl : line p q) : p=q := by
 obtain ⟨x,y,z⟩ := p; obtain ⟨u,v,w⟩ := q
 rcases hl with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 · have := (xy.mp hp).2.2.2.symm.trans (xy.mp hq).2.2.2; congr
 · have := rowUnique hc hd hp hq; congr
 · have := colUnique hc hd hp hq; congr

-- ExteriorIndependent.lean
 lemma exteriorNodup (a c : Nat) : (Q1 a c).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _; apply List.pairwise_map.mpr; exact List.nodup_range.imp (fun h e => h (congrArg (fun p : Pt => p.2.1) e))
  · apply List.nodup_range.imp; intro x y h p hp q hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
    intro e; exact h (congrArg Prod.fst e)
 lemma exteriorIndependent {a c} (hc : 0< c) (hd : c≤2*a) : (Q1 a c).Pairwise (fun p q => ¬line p q) := (exteriorNodup a c).imp_of_mem (fun hp hq ne hl => ne (exteriorUnique hc hd hp hq hl))

-- Parts.lean
def indep (S : List Pt) := S.Pairwise fun p q => ¬line p q
def cube (d : Nat) (p : Pt) := p.1<d ∧ p.2.1<d ∧ p.2.2<d
def parts (d : Nat) (C H : List Pt) := C ++ H.map (tx d) ++ H.map (ty d) ++ H.map (tz d)
lemma partsIndependent {d C H} (ci : indep C) (hi : indep H) (cc : ∀ p ∈ C,cube d p) (ch : ∀ p ∈ H,cube d p) : indep (parts d C H) := by
 let X := H.map (tx d); let Y := H.map (ty d); let Z := H.map (tz d)
 have iX : indep X := List.pairwise_map.mpr (hi.imp (fun h l => h (by simpa [tx,line] using l)))
 have bX : ∀ p ∈ X, p.1<d ∧ d≤p.2.1 ∧ d≤p.2.2 := by
   intro p hp; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp; have b := ch q hq; simp only [tx]; unfold cube at b; omega
 have iY : indep Y := List.pairwise_map.mpr (hi.imp (fun h l => h (by simpa [ty,line] using l)))
 have bY : ∀ p ∈ Y, d≤p.1 ∧ p.2.1<d ∧ d≤p.2.2 := by
   intro p hp; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp; have b := ch q hq; simp only [ty]; unfold cube at b; omega
 have iZ : indep Z := List.pairwise_map.mpr (hi.imp (fun h l => h (by simpa [tz,line] using l)))
 have bZ : ∀ p ∈ Z, d≤p.1 ∧ d≤p.2.1 ∧ p.2.2<d := by
   intro p hp; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp; have b := ch q hq; simp only [tz]; unfold cube at b; omega
 change indep (((C++X)++Y)++Z)
 unfold indep; simp only [List.pairwise_append,List.mem_append,or_imp,forall_and]
 refine ⟨⟨⟨ci,iX,?_⟩,iY,?_⟩,iZ,?_⟩
 all_goals repeat' apply And.intro
 all_goals intro p hp q hq hl
 all_goals first | have b := cc p hp; unfold cube at b | have b := bX p hp | have b := bY p hp
 all_goals first | have t := bX q hq | have t := bY q hq | have t := bZ q hq
 all_goals unfold line at hl; omega

-- JoinValid.lean
lemma joinedIndependent {a c S H} (hc : 0< c) (hd : c≤2*a) (si : indep S) (sc : ∀ p ∈ S,cube c p) (hi : indep H) (hb : ∀ p ∈ H,board (2*a) p) : indep (joined a c S H) := by
 apply partsIndependent (C:=Q1 a c ++ S.map (shift (2*a))) (H:=H)
 · apply List.pairwise_append.mpr
   refine ⟨exteriorIndependent hc hd,List.pairwise_map.mpr (si.imp (fun h l => h (by simpa [line,shift] using l))),?_⟩
   intro ⟨x,y,z⟩ hp t ht; obtain ⟨q,_,rfl⟩ := List.mem_map.mp ht
   obtain ⟨b₁,b₂,b₃⟩ := bounds hc hd hp
   unfold key at *; simp only [line,shift]; omega
 · exact hi
 · intro p hp; rcases List.mem_append.mp hp with he | hs
   · obtain ⟨x,y,z⟩ := p; obtain ⟨b₁,b₂,b₃⟩ := bounds hc hd he; unfold key at *; change x<_ ∧ y<_ ∧ z<_; omega
   · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs; have b := sc q hq; unfold cube at *; simp [shift]; omega
 · intro p hp; have b := hb p hp; unfold board at b; unfold cube; omega
lemma joinedBoard {a c S H} (hc : 0< c) (hd : c≤2*a) (sb : ∀ p ∈ S,board (2*c) p) (hb : ∀ p ∈ H,board (2*a) p) : ∀ p ∈ joined a c S H,board (6*a+2*c) p := by
 intro p hp; simp only [joined,List.mem_append] at hp
 rcases hp with (((he|hs)|hx)|hy)|hz
 · obtain ⟨x,y,z⟩ := p; obtain ⟨b₁,b₂,b₃⟩ := bounds hc hd he; unfold key at *; change x+y+z<_; omega
 all_goals obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (by assumption)
 all_goals first | have b := sb q hq | have b := hb q hq
 all_goals simp only [board,shift,tx,ty,tz] at *; omega

-- Cyclic.lean
def cyclic (d : Nat) := (List.range d).flatMap fun x => (List.range d).map fun y => (x,y,plus d x y)
lemma cyclicMem {d x y z} : (x,y,z) ∈ cyclic d ↔ x<d ∧ y<d ∧ plus d x y=z := by simp [cyclic] <;> grind
lemma cyclicCube {d p} (hp : p ∈ cyclic d) : cube d p := by obtain ⟨x,y,z⟩ := p; obtain ⟨hx,hy,rfl⟩ := cyclicMem.mp hp; exact ⟨hx,hy,plus_lt hx hy⟩
lemma cyclicIndependent (d : Nat) : indep (cyclic d) := by
 apply List.pairwise_flatMap.mpr; constructor
 · intro x hx; apply List.pairwise_map.mpr; apply List.nodup_range.imp_of_mem
   intro i j hi hj ne hl; simp only [List.mem_range] at *; simp only [line] at hl; (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
 · apply List.nodup_range.imp_of_mem; intro x y hx hy ne p hp q hq
   obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
   simp only [List.mem_range] at *; intro hl; simp only [line] at hl; (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
lemma cyclicLength (d : Nat) : (cyclic d).length=d*d := by
 have h : ∀ n : Nat, ((List.range n).flatMap fun x => (List.range d).map fun y => (x,y,plus d x y)).length=n*d := by
  intro n; induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.flatMap_append,List.length_append,ih]; simp [Nat.succ_mul]
 exact h d

-- Ordinary.lean
def good (n : Nat) (S : List Pt) := (∀ p,board n p → covers S p) ∧ indep S ∧ (∀ p ∈ S,board n p) ∧ S.length=F n
def existsGood (n : Nat) := ∃ S,good n S
lemma ordinary_liftCov {f : Pt → Pt} {H p} (hf : ∀ q r, line q r → line (f q) (f r)) (h : covers H p) : covers (H.map f) (f p) := by
 obtain ⟨q,hq,hl⟩ := h; exact ⟨_,List.mem_map.mpr ⟨q,hq,rfl⟩,hf _ _ hl⟩
lemma ordinary_includeCov {A B : List Pt} {p} (inc : ∀ t ∈ A,t ∈ B) (h : covers A p) : covers B p := by obtain ⟨q,hq,hl⟩ := h; exact ⟨_,inc _ hq,hl⟩
lemma ordinary {d h : Nat} (hh : h≤d) (hn : 3*d≤2*d+h+2) (count : d*d+3*F h=F (2*d+h)) (ih : existsGood h) : existsGood (2*d+h) := by
 obtain ⟨H,cov,ind,bd,sz⟩ := ih
 refine ⟨parts d (cyclic d) H,?_,partsIndependent (cyclicIndependent d) ind (fun _ => cyclicCube) (fun p hp => by have b := bd p hp; unfold board at b; unfold cube; omega),?_,?_⟩
 · intro ⟨x,y,z⟩ hp; change x+y+z<2*d+h at hp
   by_cases hxy : x<d ∧ y<d
   · have hm := cyclicMem.mpr ⟨hxy.1,hxy.2,rfl⟩; exact ⟨(x,y,plus d x y),by simp [parts,hm],Or.inl ⟨rfl,rfl⟩⟩
   by_cases hxz : x<d ∧ z<d
   · have hm := cyclicMem.mpr ⟨hxz.1,diff_lt hxz.1 hxz.2,plus_diff hxz.1 hxz.2⟩; exact ⟨(x,diff d x z,z),by simp [parts,hm],Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
   by_cases hyz : y<d ∧ z<d
   · have eq : plus d (diff d y z) y=z := by (simp only [plus,diff,A,Ai,B,Bi] at *; grind (splits := 16) +splitIte)
     have hm := cyclicMem.mpr ⟨diff_lt hyz.1 hyz.2,hyz.1,eq⟩; exact ⟨(diff d y z,y,z),by simp [parts,hm],Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
   by_cases htx : d≤y ∧ d≤z
   · have h := cov (x,y-d,z-d) (by simp [board] at *; omega)
     have t := ordinary_liftCov (f:=tx d) (fun _ _ l => by simpa [tx,line] using l) h
     have e : tx d (x,y-d,z-d)=(x,y,z) := by simp [tx] <;> omega
     rw [e] at t
     exact ordinary_includeCov (fun _ ht => by simp only [parts,List.mem_append] at *; solve_by_elim (maxDepth := 6) [Or.inl, Or.inr]) t
   by_cases hty : d≤x ∧ d≤z
   · have h := cov (x-d,y,z-d) (by simp [board] at *; omega)
     have t := ordinary_liftCov (f:=ty d) (fun _ _ l => by simpa [ty,line] using l) h
     have e : ty d (x-d,y,z-d)=(x,y,z) := by simp [ty] <;> omega
     rw [e] at t
     exact ordinary_includeCov (fun _ ht => by simp only [parts,List.mem_append] at *; solve_by_elim (maxDepth := 6) [Or.inl, Or.inr]) t
   by_cases htz : d≤x ∧ d≤y
   · have h := cov (x-d,y-d,z) (by simp [board] at *; omega)
     have t := ordinary_liftCov (f:=tz d) (fun _ _ l => by simpa [tz,line] using l) h
     have e : tz d (x-d,y-d,z)=(x,y,z) := by simp [tz] <;> omega
     rw [e] at t
     exact ordinary_includeCov (fun _ ht => by simp only [parts,List.mem_append] at *; solve_by_elim (maxDepth := 6) [Or.inl, Or.inr]) t
   omega
 · intro p hp; simp only [parts,List.mem_append] at hp; rcases hp with ((he|hx)|hy)|hz
   · have b := cyclicCube he; unfold cube at b; unfold board; omega
   all_goals obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (by assumption); have b := bd q hq; simp only [board,tx,ty,tz] at *; omega
 · simp [parts,cyclicLength,sz]; omega

-- Base2.lean
def b2 : List Pt := [(0, 0, 0)]
set_option maxHeartbeats 1000000 in
lemma base2 : (∀ p, board 2 p → covers b2 p) ∧ (b2.Pairwise (fun p q => ¬ line p q)) ∧ (∀ p ∈ b2, board 2 p) ∧ b2.length = 1 := by
  refine ⟨fromCheck ?_, ?_⟩ <;> decide_cbv

-- Base4.lean
def b4 : List Pt := [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)]
set_option maxHeartbeats 1000000 in
lemma base4 : (∀ p, board 4 p → covers b4 p) ∧ (b4.Pairwise (fun p q => ¬ line p q)) ∧ (∀ p ∈ b4, board 4 p) ∧ b4.length = 4 := by
  refine ⟨fromCheck ?_, ?_⟩ <;> decide_cbv

-- Base6.lean
abbrev b6 := S3
set_option maxHeartbeats 1000000 in
lemma base6 : (∀ p, board 6 p → covers b6 p) ∧ (b6.Pairwise (fun p q => ¬ line p q)) ∧ (∀ p ∈ b6, board 6 p) ∧ b6.length = 7 := by
  refine ⟨fromCheck ?_, ?_⟩ <;> decide_cbv

-- Base8.lean
abbrev b8 := S4
set_option maxHeartbeats 1000000 in
lemma base8 : (∀ p, board 8 p → covers b8 p) ∧ (b8.Pairwise (fun p q => ¬ line p q)) ∧ (∀ p ∈ b8, board 8 p) ∧ b8.length = 12 := by
  refine ⟨fromCheck ?_, ?_⟩ <;> decide_cbv

-- Base10.lean
abbrev b10 := S5
set_option maxHeartbeats 1000000 in
lemma base10 : (∀ p, board 10 p → covers b10 p) ∧ (b10.Pairwise (fun p q => ¬ line p q)) ∧ (∀ p ∈ b10, board 10 p) ∧ b10.length = 19 := by
  refine ⟨fromCheck ?_, ?_⟩ <;> decide_cbv

-- Base12.lean
def b12 : List Pt := [(0, 0, 0), (0, 1, 4), (0, 2, 3), (0, 3, 2), (0, 4, 1), (1, 0, 4), (1, 1, 3), (1, 2, 2), (1, 3, 1), (1, 4, 0), (2, 0, 3), (2, 1, 2), (2, 2, 1), (2, 3, 0), (3, 0, 2), (3, 1, 1), (3, 2, 0), (4, 0, 1), (4, 1, 0), (3, 3, 3), (0, 5, 5), (2, 4, 4), (4, 2, 4), (4, 4, 2), (5, 0, 5), (5, 5, 0)]
set_option maxHeartbeats 1000000 in
lemma base12 : (∀ p, board 12 p → covers b12 p) ∧ (b12.Pairwise (fun p q => ¬ line p q)) ∧ (∀ p ∈ b12, board 12 p) ∧ b12.length = 26 := by
  refine ⟨fromCheck ?_, ?_⟩ <;> decide_cbv

-- Base14.lean
def b14 : List Pt := [(0, 0, 0), (0, 1, 5), (0, 2, 4), (0, 3, 3), (0, 4, 2), (0, 5, 1), (1, 0, 5), (1, 1, 4), (1, 2, 3), (1, 3, 2), (1, 4, 1), (1, 5, 0), (2, 0, 4), (2, 1, 3), (2, 2, 2), (2, 3, 1), (2, 4, 0), (3, 0, 3), (3, 1, 2), (3, 2, 1), (3, 3, 0), (4, 0, 2), (4, 1, 1), (4, 2, 0), (5, 0, 1), (5, 1, 0), (3, 4, 4), (4, 3, 4), (4, 4, 3), (0, 6, 6), (2, 5, 5), (5, 2, 5), (5, 5, 2), (6, 0, 6), (6, 6, 0)]
set_option maxHeartbeats 1000000 in
lemma base14 : (∀ p, board 14 p → covers b14 p) ∧ (b14.Pairwise (fun p q => ¬ line p q)) ∧ (∀ p ∈ b14, board 14 p) ∧ b14.length = 35 := by
  refine ⟨fromCheck ?_, ?_⟩
  · intro x hx
    have hxlt := List.mem_range.mp hx
    have hs : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 := by omega
    rcases hs with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs <;> subst x <;> decide_cbv
  · decide_cbv

-- Base16.lean
def b16 : List Pt := [(0, 0, 1), (0, 1, 0), (1, 0, 0), (0, 2, 4), (0, 3, 3), (0, 4, 2), (1, 1, 4), (1, 2, 3), (1, 3, 2), (1, 4, 1), (2, 0, 4), (2, 1, 3), (2, 2, 2), (2, 3, 1), (2, 4, 0), (3, 0, 3), (3, 1, 2), (3, 2, 1), (3, 3, 0), (4, 0, 2), (4, 1, 1), (4, 2, 0), (0, 5, 5), (5, 0, 5), (5, 5, 0), (3, 4, 4), (4, 3, 4), (4, 4, 3), (0, 6, 6), (1, 5, 6), (1, 6, 5), (5, 1, 6), (5, 6, 1), (6, 0, 6), (6, 1, 5), (6, 5, 1), (6, 6, 0), (0, 7, 7), (2, 5, 7), (2, 7, 5), (5, 2, 7), (5, 7, 2), (7, 0, 7), (7, 2, 5), (7, 5, 2), (7, 7, 0)]
set_option maxHeartbeats 1000000 in
lemma base16 : (∀ p, board 16 p → covers b16 p) ∧ (b16.Pairwise (fun p q => ¬ line p q)) ∧ (∀ p ∈ b16, board 16 p) ∧ b16.length = 46 := by
  refine ⟨fromCheck ?_, ?_⟩
  · intro x hx
    have hxlt := List.mem_range.mp hx
    have hs : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 := by omega
    rcases hs with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs <;> subst x <;> decide_cbv
  · decide_cbv

-- Induction.lean
lemma shifted {a c S} (hc : 0< c) (hd : c≤2*a) (sg : good (2*c) S) (sc : ∀ p ∈ S,cube c p) (count : (2*a+c)*(2*a)+(2*a)*c+F (2*c)+3*F (2*a)=F (6*a+2*c)) (ih : existsGood (2*a)) : existsGood (6*a+2*c) := by
 obtain ⟨H,cov,hi,hb,sz⟩ := ih
 refine ⟨_,joinedCoverage hc hd sg.1 cov,joinedIndependent hc hd sg.2.1 sc hi hb,joinedBoard hc hd sg.2.2.1 hb,?_⟩
 rw [joinedLength,sg.2.2.2,sz,count]
set_option maxHeartbeats 1000000 in
lemma validS3 : good 6 S3 := by refine ⟨fromCheck seed3,?_⟩; change (S3.Pairwise _) ∧ _; decide_cbv
lemma cubeS3 : ∀ p ∈ S3,cube 3 p := by intro p hp; simp only [S3,List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold cube <;> decide
set_option maxHeartbeats 1000000 in
lemma validS4 : good 8 S4 := by refine ⟨fromCheck seed4,?_⟩; change (S4.Pairwise _) ∧ _; decide_cbv
lemma cubeS4 : ∀ p ∈ S4,cube 4 p := by intro p hp; simp only [S4,List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold cube <;> decide
set_option maxHeartbeats 1000000 in
lemma validS5 : good 10 S5 := by refine ⟨fromCheck seed5,?_⟩; change (S5.Pairwise _) ∧ _; decide_cbv
lemma cubeS5 : ∀ p ∈ S5,cube 5 p := by intro p hp; simp only [S5,List.mem_cons,List.not_mem_nil,or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold cube <;> decide
lemma allEven (k : Nat) (hk : 0<k) : existsGood (2*k) := by
 induction k using Nat.strongRecOn with
 | ind k ih =>
   by_cases b1 : k=1
   · subst k; exact ⟨b2,base2⟩
   by_cases b2 : k=2
   · subst k; exact ⟨b4,base4⟩
   by_cases b3 : k=3
   · subst k; exact ⟨b6,base6⟩
   by_cases b4 : k=4
   · subst k; exact ⟨b8,base8⟩
   by_cases b5 : k=5
   · subst k; exact ⟨b10,base10⟩
   by_cases b6 : k=6
   · subst k; exact ⟨b12,base12⟩
   by_cases b7 : k=7
   · subst k; exact ⟨b14,base14⟩
   by_cases b8 : k=8
   · subst k; exact ⟨b16,base16⟩
   let t := (k-9)/9
   by_cases r0 : (k-9)%9=0
   · have child := ih (3+3*t) (by dsimp [t]; omega) (by omega)
     have cost := cost18res t
     have e : 2*(6+6*t)+2*(3+3*t)=18+18*t := by omega
     have out := ordinary (d:=6+6*t) (h:=2*(3+3*t)) (by omega) (by omega) (by rw [e,show 2*(3+3*t)=6+6*t by omega]; simpa using cost) child
     exact (show 2*(6+6*t)+2*(3+3*t)=2*k by dsimp [t]; omega) ▸ out
   by_cases r1 : (k-9)%9=1
   · have child := ih (3+3*t) (by dsimp [t]; omega) (by omega)
     have cost := cost20res t
     have e : 2*(7+6*t)+2*(3+3*t)=20+18*t := by omega
     have out := ordinary (d:=7+6*t) (h:=2*(3+3*t)) (by omega) (by omega) (by rw [e,show 2*(3+3*t)=6+6*t by omega]; simpa using cost) child
     exact (show 2*(7+6*t)+2*(3+3*t)=2*k by dsimp [t]; omega) ▸ out
   by_cases r2 : (k-9)%9=2
   · have child := ih (3+3*t) (by dsimp [t]; omega) (by omega)
     have cost := cost22res t
     have e : 2*(8+6*t)+2*(3+3*t)=22+18*t := by omega
     have out := ordinary (d:=8+6*t) (h:=2*(3+3*t)) (by omega) (by omega) (by rw [e,show 2*(3+3*t)=6+6*t by omega]; simpa using cost) child
     exact (show 2*(8+6*t)+2*(3+3*t)=2*k by dsimp [t]; omega) ▸ out
   by_cases r3 : (k-9)%9=3
   · have child := ih (4+3*t) (by dsimp [t]; omega) (by omega)
     have cost := cost24res t
     have e : 2*(8+6*t)+2*(4+3*t)=24+18*t := by omega
     have out := ordinary (d:=8+6*t) (h:=2*(4+3*t)) (by omega) (by omega) (by rw [e,show 2*(4+3*t)=8+6*t by omega]; simpa using cost) child
     exact (show 2*(8+6*t)+2*(4+3*t)=2*k by dsimp [t]; omega) ▸ out
   by_cases r4 : (k-9)%9=4
   · have child := ih (4+3*t) (by dsimp [t]; omega) (by omega)
     have cost := cost26res t
     have e : 2*(9+6*t)+2*(4+3*t)=26+18*t := by omega
     have out := ordinary (d:=9+6*t) (h:=2*(4+3*t)) (by omega) (by omega) (by rw [e,show 2*(4+3*t)=8+6*t by omega]; simpa using cost) child
     exact (show 2*(9+6*t)+2*(4+3*t)=2*k by dsimp [t]; omega) ▸ out
   by_cases r5 : (k-9)%9=5
   · have child := ih (4+3*t) (by dsimp [t]; omega) (by omega)
     have cost := cost28res t
     have e : 2*(10+6*t)+2*(4+3*t)=28+18*t := by omega
     have out := ordinary (d:=10+6*t) (h:=2*(4+3*t)) (by omega) (by omega) (by rw [e,show 2*(4+3*t)=8+6*t by omega]; simpa using cost) child
     exact (show 2*(10+6*t)+2*(4+3*t)=2*k by dsimp [t]; omega) ▸ out
   by_cases r6 : (k-9)%9=6
   · have child := ih (4+3*t) (by dsimp [t]; omega) (by omega)
     have cost := cost30res t
     have out := shifted (a:=4+3*t) (c:=3) (by decide) (by omega) validS3 cubeS3 (by rw [show 6*(4+3*t)+2*3=30+18*t by omega,show 2*(4+3*t)=8+6*t by omega,show F (2*3)=7 by decide]; grind) child
     exact (show 6*(4+3*t)+2*3=2*k by dsimp [t]; omega) ▸ out
   by_cases r7 : (k-9)%9=7
   · have child := ih (4+3*t) (by dsimp [t]; omega) (by omega)
     have cost := cost32res t
     have out := shifted (a:=4+3*t) (c:=4) (by decide) (by omega) validS4 cubeS4 (by rw [show 6*(4+3*t)+2*4=32+18*t by omega,show 2*(4+3*t)=8+6*t by omega,show F (2*4)=12 by decide]; grind) child
     exact (show 6*(4+3*t)+2*4=2*k by dsimp [t]; omega) ▸ out
   have r8 : (k-9)%9=8 := by omega
   have child := ih (4+3*t) (by dsimp [t]; omega) (by omega)
   have cost := cost34res t
   have out := shifted (a:=4+3*t) (c:=5) (by decide) (by omega) validS5 cubeS5 (by rw [show 6*(4+3*t)+2*5=34+18*t by omega,show 2*(4+3*t)=8+6*t by omega,show F (2*5)=19 by decide]; grind) child
   exact (show 6*(4+3*t)+2*5=2*k by dsimp [t]; omega) ▸ out


-- Minimum.lean
def facet (n : Nat) := (List.range n).flatMap fun i => (List.range (i+1)).map fun x => (i,x)
lemma facetMem {n i x} : (i,x) ∈ facet n ↔ i<n ∧ x≤ i := by simp [facet] <;> omega
lemma facetNodup (n : Nat) : (facet n).Nodup := by
 apply List.pairwise_flatMap.mpr; constructor
 · intro i _; apply List.pairwise_map.mpr; exact List.nodup_range.imp (fun h e => h (congrArg Prod.snd e))
 · apply List.nodup_range.imp; intro i j h p hp q hq; obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp; obtain ⟨y,_,rfl⟩ := List.mem_map.mp hq; exact fun e => h (congrArg Prod.fst e)
lemma facetLength (n : Nat) : 2*(facet n).length=n*(n+1) := by
 induction n with
 | zero => rfl
 | succ n ih =>
   have e : (facet (n+1)).length=(facet n).length+(n+1) := by simp [facet,List.range_succ, List.flatMap_append]
   rw [e]; grind
def hits (n : Nat) (q : Pt) : List (Nat × Nat) := [(q.1+q.2.1,q.1),(n-1-q.2.2,q.1),(n-1-q.2.2,n-1-q.2.2-q.2.1)]
lemma lowerBound {n S} (hc : ∀ p,board n p → covers S p) : F n ≤ S.length := by
 have sub : facet n ⊆ S.flatMap (hits n) := by
  intro ⟨i,x⟩ hp; obtain ⟨hi,hx⟩ := facetMem.mp hp
  obtain ⟨q,hq,hl⟩ := hc (x,i-x,n-1-i) (by change x+(i-x)+(n-1-i)<n; omega)
  apply List.mem_flatMap.mpr; refine ⟨q,hq,?_⟩
  simp only [hits,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]; change (_ ∧ _) ∨ (_ ∧ _) ∨ (_ ∧ _)
  change (q.1=x ∧ q.2.1=i-x) ∨ (q.1=x ∧ q.2.2=n-1-i) ∨ (q.2.1=i-x ∧ q.2.2=n-1-i) at hl; omega
 have h := (facetNodup n).length_le_of_subset sub
 have e : ∀ T : List Pt,(T.flatMap (hits n)).length=3*T.length := by
  intro T; induction T with
  | nil => rfl
  | cons t ts ih => simp [hits,List.flatMap_cons] at *; omega
 rw [e] at h; have := facetLength n; unfold F; omega
 lemma exactMinimum (k : Nat) (hk : 0<k) : ∃ S : List Pt, good (2*k) S ∧ ∀ T : List Pt, (∀ p, board (2*k) p → covers T p) → S.length ≤ T.length := by
  obtain ⟨S,hs⟩ := allEven k hk; exact ⟨S,hs,fun _ ht => hs.2.2.2 ▸ lowerBound ht⟩

end Rook

theorem Rook.parent_main : ∀ k : Nat, 0 < k → ∃ s : List OMA.S_oeis_a345716_c2.Cell,
    OMA.S_oeis_a345716_c2.placement (2*k) s ∧ s.length = ((2*k)*(2*k+1)+5)/6 ∧
    ∀ t : List OMA.S_oeis_a345716_c2.Cell, OMA.S_oeis_a345716_c2.placement (2*k) t →
      s.length ≤ t.length := by
  intro k hk
  obtain ⟨s, ⟨hc, hi, hb, hs⟩, hmin⟩ := Rook.exactMinimum k hk
  exact ⟨s, ⟨hb, hi, hc⟩, hs, fun t ht => hmin t ht.2.2⟩


namespace A345716c2Cov
open Finset

open OMA.S_oeis_a345716_c2 (IsCovering coveringNumber)

/-! Lower bound: every pair lies in a block, and a block holds three pairs. -/
theorem lower {v : ℕ} {B : Finset (Finset (Fin v))} (h : IsCovering v 3 2 B) :
    v.choose 2 ≤ 3 * B.card := by
  have hsub : (univ : Finset (Fin v)).powersetCard 2 ⊆ B.biUnion (fun b => b.powersetCard 2) := by
    intro p hp
    rw [mem_powersetCard] at hp
    obtain ⟨b, hb, hpb⟩ := h.2 p hp.2
    exact mem_biUnion.mpr ⟨b, hb, mem_powersetCard.mpr ⟨hpb, hp.2⟩⟩
  have h1 := card_le_card hsub
  rw [card_powersetCard, card_univ, Fintype.card_fin] at h1
  calc v.choose 2 ≤ _ := h1
    _ ≤ ∑ b ∈ B, (b.powersetCard 2).card := card_biUnion_le
    _ = ∑ _b ∈ B, 3 := by
        refine sum_congr rfl fun b hb => ?_
        rw [card_powersetCard, h.1 b hb]; rfl
    _ = 3 * B.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-! Transfer a covering on any finite type with v elements to `Fin v`. -/
theorem transfer {α : Type*} [Fintype α] [DecidableEq α] {v : ℕ} (hv : Fintype.card α = v)
    (B : Finset (Finset α)) (h3 : ∀ b ∈ B, b.card = 3)
    (hc : ∀ x y : α, x ≠ y → ∃ b ∈ B, x ∈ b ∧ y ∈ b) :
    ∃ B' : Finset (Finset (Fin v)), IsCovering v 3 2 B' ∧ B'.card = B.card := by
  let e := Fintype.equivFinOfCardEq hv
  let f : Finset α ↪ Finset (Fin v) :=
    ⟨fun b => b.map e.toEmbedding, fun b c h => Finset.map_injective _ h⟩
  refine ⟨B.map f, ⟨?_, ?_⟩, card_map _⟩
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := mem_map.mp hb
    change (c.map e.toEmbedding).card = 3
    rw [card_map]; exact h3 c hc
  · intro p hp
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hp
    obtain ⟨b, hb, hx, hy⟩ := hc (e.symm x) (e.symm y) (by simpa using hxy)
    refine ⟨f b, mem_map_of_mem _ hb, ?_⟩
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    change z ∈ b.map e.toEmbedding
    rw [mem_map_equiv]
    rcases hz with rfl | rfl
    · exact hx
    · exact hy

theorem cover_le {α : Type*} [Fintype α] [DecidableEq α] {v N : ℕ} (hv : Fintype.card α = v)
    (B : Finset (Finset α)) (h3 : ∀ b ∈ B, b.card = 3)
    (hc : ∀ x y : α, x ≠ y → ∃ b ∈ B, x ∈ b ∧ y ∈ b) (hN : B.card ≤ N) :
    ∃ B' : Finset (Finset (Fin v)), IsCovering v 3 2 B' ∧ B'.card ≤ N := by
  obtain ⟨B', h1, h2⟩ := transfer hv B h3 hc
  exact ⟨B', h1, h2 ▸ hN⟩

/-! Layers `ZMod 3`. -/
theorem layer_ne (j : ZMod 3) : j + 1 ≠ j := by revert j; decide
theorem layer_cases (j l : ZMod 3) : l = j ∨ l = j + 1 ∨ j = l + 1 := by revert j l; decide
theorem layer_sub (j : ZMod 3) : j - 1 + 1 = j := by ring

/-! The quasigroup blocks: for a 2-subset s of G and a layer j, the block
s × {j} together with (φ (sum of s), j+1). -/
section T
variable {G α : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq α]

def tblk (ι : G × ZMod 3 → α) (φ : G → G) (sj : Finset G × ZMod 3) : Finset α :=
  insert (ι (φ (sj.1.sum id), sj.2 + 1)) (sj.1.image (fun a => ι (a, sj.2)))

def tset (ι : G × ZMod 3 → α) (φ : G → G) : Finset (Finset α) :=
  ((univ : Finset G).powersetCard 2 ×ˢ (univ : Finset (ZMod 3))).image (tblk ι φ)

theorem tset_card (ι : G × ZMod 3 → α) (φ : G → G) :
    (tset ι φ).card ≤ (Fintype.card G).choose 2 * 3 := by
  unfold tset
  refine card_image_le.trans ?_
  rw [card_product, card_powersetCard, card_univ, card_univ, ZMod.card]

theorem tset_three {ι : G × ZMod 3 → α} (hι : Function.Injective ι) (φ : G → G) :
    ∀ b ∈ tset ι φ, b.card = 3 := by
  intro b hb
  obtain ⟨⟨s, j⟩, hs, rfl⟩ := mem_image.mp hb
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp (mem_product.mp hs).1).2
  simp only [tblk, image_insert, image_singleton]
  apply card_eq_three.mpr
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · intro h; have := congrArg Prod.snd (hι h); exact layer_ne j this
  · intro h; have := congrArg Prod.snd (hι h); exact layer_ne j this
  · intro h; exact hxy (congrArg Prod.fst (hι h))

theorem tset_same (ι : G × ZMod 3 → α) (φ : G → G) {a b : G} (h : a ≠ b) (j : ZMod 3) :
    ∃ blk ∈ tset ι φ, ι (a, j) ∈ blk ∧ ι (b, j) ∈ blk := by
  refine ⟨tblk ι φ ({a, b}, j), mem_image_of_mem _ (mem_product.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _, card_pair h⟩, mem_univ _⟩), ?_, ?_⟩ <;>
    simp [tblk]

theorem tset_cross (ι : G × ZMod 3 → α) (φ : G → G) {a c : G} (h : a ≠ c) (j : ZMod 3) :
    ∃ blk ∈ tset ι φ, ι (a, j) ∈ blk ∧ ι (φ (a + c), j + 1) ∈ blk := by
  refine ⟨tblk ι φ ({a, c}, j), mem_image_of_mem _ (mem_product.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _, card_pair h⟩, mem_univ _⟩), ?_, ?_⟩
  · simp [tblk]
  · simp [tblk, sum_pair h]

end T

theorem layer3 (j : ZMod 3) : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
theorem h01 : (0 : ZMod 3) ≠ 1 := by decide
theorem h02 : (0 : ZMod 3) ≠ 2 := by decide
theorem h12 : (1 : ZMod 3) ≠ 2 := by decide

/-! Halving in `ZMod (2n+1)`. -/
section Half
variable (n : ℕ)

def hlf : ZMod (2*n+1) := ((n+1 : ℕ) : ZMod (2*n+1))

theorem two_hlf : (2 : ZMod (2*n+1)) * hlf n = 1 := by
  unfold hlf
  have h : ((2*n+1 : ℕ) : ZMod (2*n+1)) = 0 := ZMod.natCast_self _
  push_cast at h ⊢
  linear_combination h

theorem two_cancel {x y : ZMod (2*n+1)} (h : 2*x = 2*y) : x = y := by
  linear_combination (hlf n) * h - (x - y) * two_hlf n

/-- The positive representatives 1..n of `ZMod (2n+1)`. -/
def D (d : Fin n) : ZMod (2*n+1) := (((d : ℕ) + 1 : ℕ) : ZMod (2*n+1))

theorem rep (x : ZMod (2*n+1)) (hx : x ≠ 0) : ∃ d : Fin n, x = D n d ∨ x = -D n d := by
  have hv := ZMod.val_lt x
  have h0 : x.val ≠ 0 := fun h => hx ((ZMod.val_eq_zero x).mp h)
  by_cases h : x.val ≤ n
  · refine ⟨⟨x.val - 1, by omega⟩, Or.inl ?_⟩
    simp only [D]
    rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]
  · refine ⟨⟨2*n - x.val, by omega⟩, Or.inr ?_⟩
    simp only [D]
    have e : ((2*n - x.val + 1 : ℕ) : ZMod (2*n+1)) + ((x.val : ℕ) : ZMod (2*n+1)) = 0 := by
      rw [← Nat.cast_add, show 2*n - x.val + 1 + x.val = 2*n+1 by omega, ZMod.natCast_self]
    rw [ZMod.natCast_zmod_val] at e
    linear_combination e

end Half

/-! Bose: v = 3(2n+1). -/
section Bose
variable (n : ℕ)

def boseV : Finset (Finset (ZMod (2*n+1) × ZMod 3)) :=
  (univ : Finset (ZMod (2*n+1))).image (fun x => {(x, 0), (x, 1), (x, 2)})

def boseB : Finset (Finset (ZMod (2*n+1) × ZMod 3)) :=
  tset id (fun s => s * hlf n) ∪ boseV n

theorem boseV_mem (x : ZMod (2*n+1)) (j : ZMod 3) : (x, j) ∈ ({(x, 0), (x, 1), (x, 2)} : Finset _) := by
  rcases layer3 j with rfl | rfl | rfl <;> simp

theorem bose_three : ∀ b ∈ boseB n, b.card = 3 := by
  intro b hb
  rcases mem_union.mp hb with hb | hb
  · exact tset_three Function.injective_id _ b hb
  · obtain ⟨x, _, rfl⟩ := mem_image.mp hb
    exact card_eq_three.mpr ⟨_, _, _, by simp [h01], by simp [h02], by simp [h12], rfl⟩

theorem bose_cross (a b : ZMod (2*n+1)) (j : ZMod 3) :
    ∃ blk ∈ boseB n, (a, j) ∈ blk ∧ (b, j + 1) ∈ blk := by
  by_cases hab : a = b
  · subst hab
    exact ⟨_, mem_union_right _ (mem_image_of_mem _ (mem_univ a)), boseV_mem n a j, boseV_mem n a _⟩
  · have hc : a ≠ 2*b - a := fun h => hab (two_cancel n (by linear_combination h))
    obtain ⟨blk, hm, h1, h2⟩ := tset_cross id (fun s => s * hlf n) hc j
    refine ⟨blk, mem_union_left _ hm, h1, ?_⟩
    have e : 2 * b * hlf n = b := by linear_combination b * two_hlf n
    simpa [e] using h2

theorem bose_cover (x y : ZMod (2*n+1) × ZMod 3) (hxy : x ≠ y) :
    ∃ blk ∈ boseB n, x ∈ blk ∧ y ∈ blk := by
  obtain ⟨a, j⟩ := x
  obtain ⟨b, l⟩ := y
  rcases layer_cases j l with h | h | h
  · rw [h] at hxy ⊢
    obtain ⟨blk, hm, h1, h2⟩ := tset_same id (fun s => s * hlf n) (a := a) (b := b)
      (fun h => hxy (by rw [h])) j
    exact ⟨blk, mem_union_left _ hm, h1, h2⟩
  · rw [h]; exact bose_cross n a b j
  · rw [h]
    obtain ⟨blk, hm, h1, h2⟩ := bose_cross n b a l
    exact ⟨blk, hm, h2, h1⟩

theorem bose_card : (boseB n).card ≤ (2*n+1).choose 2 * 3 + (2*n+1) := by
  refine (card_union_le _ _).trans (add_le_add ?_ ?_)
  · have := tset_card (G := ZMod (2*n+1)) (α := ZMod (2*n+1) × ZMod 3) id (fun s => s * hlf n)
    rwa [ZMod.card] at this
  · exact card_image_le.trans (by rw [card_univ, ZMod.card])

end Bose

/-! Skolem: v = 3(2n)+1, with the half-idempotent relabelling psi of `ZMod (2n)`. -/
section Skolem
variable (n : ℕ) [NeZero n]

instance neZeroTwoMul : NeZero (2*n) := ⟨by have := NeZero.ne n; omega⟩

def psi (s : ZMod (2*n)) : ZMod (2*n) :=
  ((s.val / 2 + if s.val % 2 = 0 then 0 else n : ℕ) : ZMod (2*n))

theorem psi_val (s : ZMod (2*n)) : (psi n s).val = s.val / 2 + if s.val % 2 = 0 then 0 else n := by
  unfold psi
  apply ZMod.val_cast_of_lt
  have := ZMod.val_lt s
  split <;> omega

theorem psi_inj : Function.Injective (psi n) := by
  intro s t h
  have h' := congrArg ZMod.val h
  rw [psi_val, psi_val] at h'
  apply ZMod.val_injective
  have := ZMod.val_lt s
  have := ZMod.val_lt t
  split_ifs at h' <;> omega

theorem psi_surj : Function.Surjective (psi n) := Finite.surjective_of_injective (psi_inj n)

theorem val_two (a : ZMod (2*n)) :
    (a + a).val = if a.val < n then 2 * a.val else 2 * a.val - 2 * n := by
  rw [ZMod.val_add]
  have := ZMod.val_lt a
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

def lo (i : Fin n) : ZMod (2*n) := ((i : ℕ) : ZMod (2*n))
def hi (i : Fin n) : ZMod (2*n) := (((i : ℕ) + n : ℕ) : ZMod (2*n))

theorem psi_lo (a : ZMod (2*n)) (h : a.val < n) : psi n (a + a) = lo n ⟨a.val, h⟩ := by
  apply ZMod.val_injective
  rw [psi_val, val_two, if_pos h, if_pos (by omega), lo, ZMod.val_cast_of_lt (by simp; omega)]
  simp only [Fin.val_mk]
  omega

theorem psi_hi (a : ZMod (2*n)) (h : ¬ a.val < n) :
    psi n (a + a) = lo n ⟨a.val - n, by have := ZMod.val_lt a; omega⟩ := by
  apply ZMod.val_injective
  have := ZMod.val_lt a
  rw [psi_val, val_two, if_neg h, if_pos (by omega), lo, ZMod.val_cast_of_lt (by simp; omega)]
  simp only
  omega

theorem lo_eq (a : ZMod (2*n)) (h : a.val < n) : lo n ⟨a.val, h⟩ = a := ZMod.natCast_zmod_val a

theorem hi_eq (a : ZMod (2*n)) (h : ¬ a.val < n) :
    hi n ⟨a.val - n, by have := ZMod.val_lt a; omega⟩ = a := by
  simp only [hi]
  rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]

abbrev SP := Option (ZMod (2*n) × ZMod 3)

def skV : Finset (Finset (SP n)) :=
  (univ : Finset (Fin n)).image
    (fun i => {some (lo n i, 0), some (lo n i, 1), some (lo n i, 2)})

def skI : Finset (Finset (SP n)) :=
  (univ : Finset (Fin n × ZMod 3)).image
    (fun ij => {none, some (hi n ij.1, ij.2), some (lo n ij.1, ij.2 + 1)})

def skB : Finset (Finset (SP n)) := tset some (psi n) ∪ skV n ∪ skI n

theorem sk_three : ∀ b ∈ skB n, b.card = 3 := by
  intro b hb
  rcases mem_union.mp hb with hb | hb
  · rcases mem_union.mp hb with hb | hb
    · exact tset_three (Option.some_injective _) _ b hb
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hb
      exact card_eq_three.mpr ⟨_, _, _, by simp [h01], by simp [h02], by simp [h12], rfl⟩
  · obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp hb
    refine card_eq_three.mpr ⟨_, _, _, by simp, by simp, ?_, rfl⟩
    intro h
    have := congrArg Prod.snd (Option.some_injective _ h)
    exact layer_ne j this.symm

theorem skV_mem (i : Fin n) (j : ZMod 3) :
    some (lo n i, j) ∈ ({some (lo n i, 0), some (lo n i, 1), some (lo n i, 2)} : Finset (SP n)) := by
  rcases layer3 j with rfl | rfl | rfl <;> simp

theorem sk_none (z : ZMod (2*n)) (l : ZMod 3) :
    ∃ blk ∈ skB n, none ∈ blk ∧ some (z, l) ∈ blk := by
  by_cases h : z.val < n
  · obtain ⟨i, rfl⟩ : ∃ i, lo n i = z := ⟨_, lo_eq n z h⟩
    exact ⟨_, mem_union_right _ (mem_image_of_mem _ (mem_univ (i, l - 1))), by simp,
      by simp [layer_sub]⟩
  · obtain ⟨i, rfl⟩ : ∃ i, hi n i = z := ⟨_, hi_eq n z h⟩
    exact ⟨_, mem_union_right _ (mem_image_of_mem _ (mem_univ (i, l))), by simp, by simp⟩

theorem sk_cross (a b : ZMod (2*n)) (j : ZMod 3) :
    ∃ blk ∈ skB n, some (a, j) ∈ blk ∧ some (b, j + 1) ∈ blk := by
  by_cases hb : b = psi n (a + a)
  · by_cases h : a.val < n
    · obtain ⟨i, rfl, rfl⟩ : ∃ i, lo n i = a ∧ lo n i = b :=
        ⟨_, lo_eq n a h, (hb.trans (psi_lo n a h)).symm⟩
      exact ⟨_, mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))),
        skV_mem n _ _, skV_mem n _ _⟩
    · obtain ⟨i, rfl, rfl⟩ : ∃ i, hi n i = a ∧ lo n i = b :=
        ⟨_, hi_eq n a h, (hb.trans (psi_hi n a h)).symm⟩
      exact ⟨_, mem_union_right _ (mem_image_of_mem _ (mem_univ (i, j))), by simp, by simp⟩
  · obtain ⟨s, hs⟩ := psi_surj n b
    have hc : a ≠ s - a := by
      intro h
      apply hb
      rw [← hs]
      congr 1
      calc s = a + (s - a) := by abel
        _ = a + a := by rw [← h]
    obtain ⟨blk, hm, h1, h2⟩ := tset_cross some (psi n) hc j
    refine ⟨blk, mem_union_left _ (mem_union_left _ hm), h1, ?_⟩
    rw [show a + (s - a) = s by abel, hs] at h2
    exact h2

theorem sk_cover (x y : SP n) (hxy : x ≠ y) : ∃ blk ∈ skB n, x ∈ blk ∧ y ∈ blk := by
  rcases x with _ | ⟨a, j⟩ <;> rcases y with _ | ⟨b, l⟩
  · exact absurd rfl hxy
  · exact sk_none n b l
  · obtain ⟨blk, hm, h1, h2⟩ := sk_none n a j
    exact ⟨blk, hm, h2, h1⟩
  · rcases layer_cases j l with h | h | h
    · rw [h] at hxy ⊢
      obtain ⟨blk, hm, h1, h2⟩ := tset_same some (psi n) (a := a) (b := b)
        (fun h => hxy (by rw [h])) j
      exact ⟨blk, mem_union_left _ (mem_union_left _ hm), h1, h2⟩
    · rw [h]; exact sk_cross n a b j
    · rw [h]
      obtain ⟨blk, hm, h1, h2⟩ := sk_cross n b a l
      exact ⟨blk, hm, h2, h1⟩

theorem sk_card : (skB n).card ≤ (2*n).choose 2 * 3 + n + n * 3 := by
  refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · have := tset_card (G := ZMod (2*n)) (α := SP n) some (psi n)
    rwa [ZMod.card] at this
  · exact card_image_le.trans (by rw [card_univ, Fintype.card_fin])
  · exact card_image_le.trans (by rw [card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card])

end Skolem

/-! v = 3(2n+1)+2: two extra points inl 0, inl 1; the relabelling is x ↦ -x. -/
section Five
variable (n : ℕ)

abbrev FP := Fin 2 ⊕ (ZMod (2*n+1) × ZMod 3)

def phi5 (s : ZMod (2*n+1)) : ZMod (2*n+1) := -(s * hlf n)

def fI1 : Finset (Finset (FP n)) :=
  (univ : Finset (Fin n × ZMod 3)).image
    (fun dj => {Sum.inl 0, Sum.inr (D n dj.1, dj.2), Sum.inr (-D n dj.1, dj.2 + 1)})

def fI2 : Finset (Finset (FP n)) :=
  (univ : Finset (Fin n × ZMod 3)).image
    (fun dj => {Sum.inl 1, Sum.inr (-D n dj.1, dj.2), Sum.inr (D n dj.1, dj.2 + 1)})

def fF : Finset (Finset (FP n)) :=
  {{Sum.inl 0, Sum.inl 1, Sum.inr (0, 0)}, {Sum.inl 0, Sum.inr (0, 1), Sum.inr (0, 2)},
   {Sum.inl 1, Sum.inr (0, 1), Sum.inr (0, 2)}, {Sum.inr (0, 0), Sum.inr (0, 1), Sum.inr (0, 2)}}

def fB : Finset (Finset (FP n)) := tset Sum.inr (phi5 n) ∪ fI1 n ∪ fI2 n ∪ fF n

theorem f_three : ∀ b ∈ fB n, b.card = 3 := by
  intro b hb
  rcases mem_union.mp hb with hb | hb
  · rcases mem_union.mp hb with hb | hb
    · rcases mem_union.mp hb with hb | hb
      · exact tset_three Sum.inr_injective _ b hb
      · obtain ⟨⟨d, j⟩, _, rfl⟩ := mem_image.mp hb
        refine card_eq_three.mpr ⟨_, _, _, by simp, by simp, ?_, rfl⟩
        intro h
        exact layer_ne j (congrArg Prod.snd (Sum.inr_injective h)).symm
    · obtain ⟨⟨d, j⟩, _, rfl⟩ := mem_image.mp hb
      refine card_eq_three.mpr ⟨_, _, _, by simp, by simp, ?_, rfl⟩
      intro h
      exact layer_ne j (congrArg Prod.snd (Sum.inr_injective h)).symm
  · simp only [fF, mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl <;>
      exact card_eq_three.mpr ⟨_, _, _, by simp [h01, h02, h12], by simp [h01, h02, h12],
        by simp [h01, h02, h12], rfl⟩

theorem fF_sub {b : Finset (FP n)} (h : b ∈ fF n) : b ∈ fB n := mem_union_right _ h
theorem fI1_sub {b : Finset (FP n)} (h : b ∈ fI1 n) : b ∈ fB n :=
  mem_union_left _ (mem_union_left _ (mem_union_right _ h))
theorem fI2_sub {b : Finset (FP n)} (h : b ∈ fI2 n) : b ∈ fB n :=
  mem_union_left _ (mem_union_right _ h)

theorem f0mem (j : ZMod 3) :
    (Sum.inr (0, j) : FP n) ∈ ({Sum.inr (0, 0), Sum.inr (0, 1), Sum.inr (0, 2)} : Finset (FP n)) := by
  rcases layer3 j with rfl | rfl | rfl <;> simp

theorem f_inl (p : Fin 2) (x : ZMod (2*n+1)) (l : ZMod 3) :
    ∃ blk ∈ fB n, Sum.inl p ∈ blk ∧ Sum.inr (x, l) ∈ blk := by
  by_cases hx : x = 0
  · subst hx
    fin_cases p <;> rcases layer3 l with rfl | rfl | rfl
    · exact ⟨{Sum.inl 0, Sum.inl 1, Sum.inr (0, 0)}, fF_sub n (by simp [fF]), by simp, by simp⟩
    · exact ⟨{Sum.inl 0, Sum.inr (0, 1), Sum.inr (0, 2)}, fF_sub n (by simp [fF]), by simp, by simp⟩
    · exact ⟨{Sum.inl 0, Sum.inr (0, 1), Sum.inr (0, 2)}, fF_sub n (by simp [fF]), by simp, by simp⟩
    · exact ⟨{Sum.inl 0, Sum.inl 1, Sum.inr (0, 0)}, fF_sub n (by simp [fF]), by simp, by simp⟩
    · exact ⟨{Sum.inl 1, Sum.inr (0, 1), Sum.inr (0, 2)}, fF_sub n (by simp [fF]), by simp, by simp⟩
    · exact ⟨{Sum.inl 1, Sum.inr (0, 1), Sum.inr (0, 2)}, fF_sub n (by simp [fF]), by simp, by simp⟩
  · obtain ⟨d, hd | hd⟩ := rep n x hx <;> subst hd <;> fin_cases p
    · exact ⟨_, fI1_sub n (mem_image_of_mem _ (mem_univ (d, l))), by simp, by simp⟩
    · exact ⟨_, fI2_sub n (mem_image_of_mem _ (mem_univ (d, l - 1))), by simp, by simp [layer_sub]⟩
    · exact ⟨_, fI1_sub n (mem_image_of_mem _ (mem_univ (d, l - 1))), by simp, by simp [layer_sub]⟩
    · exact ⟨_, fI2_sub n (mem_image_of_mem _ (mem_univ (d, l))), by simp, by simp⟩

theorem f_cross (a b : ZMod (2*n+1)) (j : ZMod 3) :
    ∃ blk ∈ fB n, Sum.inr (a, j) ∈ blk ∧ Sum.inr (b, j + 1) ∈ blk := by
  by_cases hb : b = -a
  · subst hb
    by_cases ha : a = 0
    · subst ha
      rw [neg_zero]
      exact ⟨{Sum.inr (0, 0), Sum.inr (0, 1), Sum.inr (0, 2)}, fF_sub n (by simp [fF]),
        f0mem n j, f0mem n _⟩
    · obtain ⟨d, hd | hd⟩ := rep n a ha <;> subst hd
      · exact ⟨_, fI1_sub n (mem_image_of_mem _ (mem_univ (d, j))), by simp, by simp⟩
      · exact ⟨_, fI2_sub n (mem_image_of_mem _ (mem_univ (d, j))), by simp, by simp⟩
  · have hc : a ≠ -(2*b) - a := by
      intro h
      apply hb
      have : a = -b := two_cancel n (by linear_combination h)
      rw [this, neg_neg]
    obtain ⟨blk, hm, h1, h2⟩ := tset_cross (Sum.inr : ZMod (2*n+1) × ZMod 3 → FP n) (phi5 n) hc j
    refine ⟨blk, mem_union_left _ (mem_union_left _ (mem_union_left _ hm)), h1, ?_⟩
    have e : phi5 n (a + (-(2*b) - a)) = b := by
      unfold phi5; linear_combination b * two_hlf n
    rw [e] at h2
    exact h2

theorem f_cover (x y : FP n) (hxy : x ≠ y) : ∃ blk ∈ fB n, x ∈ blk ∧ y ∈ blk := by
  rcases x with p | ⟨a, j⟩ <;> rcases y with q | ⟨b, l⟩
  · refine ⟨_, fF_sub n (by simp [fF] : ({Sum.inl 0, Sum.inl 1, Sum.inr (0, 0)} : Finset (FP n)) ∈ fF n), ?_, ?_⟩ <;>
      fin_cases p <;> fin_cases q <;> simp_all
  · exact f_inl n p b l
  · obtain ⟨blk, hm, h1, h2⟩ := f_inl n q a j
    exact ⟨blk, hm, h2, h1⟩
  · rcases layer_cases j l with h | h | h
    · rw [h] at hxy ⊢
      obtain ⟨blk, hm, h1, h2⟩ := tset_same (Sum.inr : ZMod (2*n+1) × ZMod 3 → FP n) (phi5 n) (a := a) (b := b)
        (fun h => hxy (by rw [h])) j
      exact ⟨blk, mem_union_left _ (mem_union_left _ (mem_union_left _ hm)), h1, h2⟩
    · rw [h]; exact f_cross n a b j
    · rw [h]
      obtain ⟨blk, hm, h1, h2⟩ := f_cross n b a l
      exact ⟨blk, hm, h2, h1⟩

theorem f_card : (fB n).card ≤ (2*n+1).choose 2 * 3 + n * 3 + n * 3 + 4 := by
  refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add
    ((card_union_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · have := tset_card (G := ZMod (2*n+1)) (α := FP n) Sum.inr (phi5 n)
    rwa [ZMod.card] at this
  · exact card_image_le.trans (by rw [card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card])
  · exact card_image_le.trans (by rw [card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card])
  · exact card_le_four

end Five

theorem choose_odd (n : ℕ) : (2*n+1).choose 2 = n * (2*n+1) := by
  rw [Nat.choose_two_right, show (2*n+1) * (2*n+1-1) = 2 * (n * (2*n+1)) by
    rw [Nat.add_sub_cancel]; ring]
  omega

theorem choose_even (n : ℕ) : (2*(n+1)).choose 2 = (n+1) * (2*n+1) := by
  rw [Nat.choose_two_right, show 2*(n+1) * (2*(n+1)-1) = 2 * ((n+1) * (2*n+1)) by
    rw [show 2*(n+1)-1 = 2*n+1 by omega]; ring]
  omega

theorem div6 {X Y r : ℕ} (h : X = 6*Y + r) (hr : r < 6) : X / 6 = Y := by omega

/-- Every odd v = 2k+1 ≥ 3 has a covering by ((2k)(2k+1)+5)/6 triples. -/
theorem upper (k : ℕ) (hk : 0 < k) :
    ∃ B : Finset (Finset (Fin (2*k+1))), IsCovering (2*k+1) 3 2 B ∧ B.card ≤ ((2*k)*(2*k+1)+5)/6 := by
  obtain ⟨t, rfl | rfl | rfl⟩ : ∃ t, k = 3*t ∨ k = 3*t+1 ∨ k = 3*t+2 := ⟨k/3, by omega⟩
  · -- v = 6t+1, Skolem with n = t
    obtain ⟨n, rfl⟩ : ∃ n, t = n+1 := ⟨t-1, by omega⟩
    have e : ((2*(3*(n+1)))*(2*(3*(n+1))+1)+5)/6 = (2*(n+1)).choose 2 * 3 + (n+1) + (n+1) * 3 := by
      rw [choose_even]; exact div6 (r := 5) (by ring) (by norm_num)
    rw [e]
    refine cover_le ?_ (skB (n+1)) (sk_three (n+1)) (sk_cover (n+1)) (sk_card (n+1))
    rw [Fintype.card_option, Fintype.card_prod, ZMod.card, ZMod.card]; ring
  · -- v = 6t+3, Bose with n = t
    have e : ((2*(3*t+1))*(2*(3*t+1)+1)+5)/6 = (2*t+1).choose 2 * 3 + (2*t+1) := by
      rw [choose_odd]; exact div6 (r := 5) (by ring) (by norm_num)
    rw [e]
    refine cover_le ?_ (boseB t) (bose_three t) (bose_cover t) (bose_card t)
    rw [Fintype.card_prod, ZMod.card, ZMod.card]; ring
  · -- v = 6t+5, two extra points with n = t
    have e : ((2*(3*t+2))*(2*(3*t+2)+1)+5)/6 = (2*t+1).choose 2 * 3 + t * 3 + t * 3 + 4 := by
      rw [choose_odd]; exact div6 (r := 1) (by ring) (by norm_num)
    rw [e]
    refine cover_le ?_ (fB t) (f_three t) (f_cover t) (f_card t)
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card, ZMod.card]; ring

theorem covering_formula (k : ℕ) (hk : 0 < k) :
    coveringNumber (2*k+1) 3 2 = ((2*k)*(2*k+1)+5)/6 := by
  obtain ⟨B, hB, hcard⟩ := upper k hk
  unfold coveringNumber
  have mem : B.card ∈ {c | ∃ B : Finset (Finset (Fin (2*k+1))), IsCovering (2*k+1) 3 2 B ∧ B.card = c} :=
    ⟨B, hB, rfl⟩
  apply le_antisymm
  · exact (Nat.sInf_le mem).trans hcard
  · apply le_csInf ⟨_, mem⟩
    rintro c ⟨B', hB', rfl⟩
    have h := lower hB'
    have h2 : (2*k+1).choose 2 = k*(2*k+1) := choose_odd k
    rw [h2] at h
    rw [show (2*k)*(2*k+1) = 2*(k*(2*k+1)) by ring]
    generalize k*(2*k+1) = Y at *
    omega

end A345716c2Cov

namespace A345716c2Final
open OMA.S_oeis_a345716_c2

theorem rook_even (k : ℕ) (hk : 0 < k) : rookNumber (2*k) = ((2*k)*(2*k+1)+5)/6 := by
  obtain ⟨s, hs, hlen, hmin⟩ := Rook.parent_main k hk
  unfold rookNumber
  have mem : s.length ∈ {m | ∃ s : List Cell, placement (2*k) s ∧ s.length = m} := ⟨s, hs, rfl⟩
  rw [← hlen]
  apply le_antisymm (Nat.sInf_le mem)
  apply le_csInf ⟨_, mem⟩
  rintro m ⟨t, ht, rfl⟩
  exact hmin t ht

theorem solution_main : type_of% @OMA.S_oeis_a345716_c2.main := by
  refine ⟨Rook.parent_main, ?_, ?_, A345716c2Cov.covering_formula⟩
  · intro n hn h2
    obtain ⟨k, rfl⟩ : ∃ k, n = 2*k := ⟨n/2, by omega⟩
    rw [rook_even k (by omega), A345716c2Cov.covering_formula k (by omega)]
  · intro n hn h6
    obtain ⟨k, rfl⟩ : ∃ k, n = 2*k := ⟨n/2, by omega⟩
    rw [rook_even k (by omega)]
    obtain ⟨q, hq | hq⟩ : ∃ q, k = 3*q ∨ k = 3*q+1 := ⟨k/3, by omega⟩ <;> subst hq
    · rw [show 2*(3*q)*(2*(3*q)+1) = 6*(q*(6*q+1)) by ring]
      generalize q*(6*q+1) = X; omega
    · rw [show 2*(3*q+1)*(2*(3*q+1)+1) = 6*((3*q+1)*(2*q+1)) by ring]
      generalize (3*q+1)*(2*q+1) = X; omega

end A345716c2Final

theorem OMA.solution : type_of% @OMA.S_oeis_a345716_c2.main := A345716c2Final.solution_main

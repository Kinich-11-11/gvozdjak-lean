module

public import Lean

@[expose] public section


namespace Gvozdjak.BranchB

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def order (h s r e : Int) : Int := 4*h+4*s+2*r+e
def firstLabel (h s : Int) : Int := 2*h+s
def zlabel (h s r : Int) : Int := 2*h+s+r

def lowParameters (h s r e : Int) : Prop :=
  0 ≤ h ∧ 0 ≤ s ∧ 1 ≤ r ∧ r ≤ h ∧ h ≤ s+e-1 ∧
  0 ≤ e ∧ e ≤ 1 ∧ (e = 0 → 1 ≤ s) ∧ 21 ≤ order h s r e

def highParameters (h s r e : Int) : Prop :=
  0 ≤ h ∧ 0 ≤ s ∧ 0 ≤ r ∧ r ≤ h ∧ h ≤ s+e-2 ∧
  1 ≤ e ∧ e ≤ 2 ∧ (e = 1 → 1 ≤ s) ∧ 21 ≤ order h s r e

def rankValid (k d : Int) : Prop :=
  0 ≤ d ∧ 2*d < k ∧ (d = 0 ∨ k ≠ 4*d+1)

def residualValid (c x y : Int) : Prop :=
  1 < c ∧ 0 ≤ x ∧ x < c ∧ 0 ≤ y ∧ y < c ∧
  x ≠ y ∧ x-y ≤ c/2 ∧ y-x ≤ c/2 ∧
  c/2 ≤ x+y ∧ x+y ≤ 2*(c-1)-c/2 ∧
  (x-y-c/2)%2 = 0

/-- All endpoint and interval formulas of the four-segment construction.
    The orientation of O is explicit in each of the six rows. -/
structure Data where
  n : Int
  a : Int
  b : Int
  z : Int
  D : Int
  eta : Int
  Z : Int
  j : Int
  l : Int
  k : Int
  w : Int
  L : Int
  c : Int
  x : Int
  y : Int
  Aend : Int
  Ofirst : Int
  Olast : Int
  Bfirst : Int

def mkData (high firstLow : Bool) (h s r e D eta shift j : Int) : Data :=
  let n := order h s r e
  let a := firstLabel h s
  let z := zlabel h s r
  let b := if high then n-1-z else z
  let Z := z+shift
  let l := (z+D)/2
  let k := 2*(Z-l)-eta
  let w := if firstLow then Z-l else 2*l-Z+eta-1
  let L := Z + (if !high || j == 2 then 1 else 0)
  let c := n-2*Z+eta-j
  let Aend := if eta == 0 then n-Z+a-l else l+Z-1-a
  let Ofirst := if firstLow then w else n-l+w
  let Olast := if firstLow then n-l+w else w
  let Bfirst := if j == 1 then b else if high then Z else n-1-Z+eta
  let x := Aend+(if eta == 0 then -c else c)-L
  let y := if firstLow then Ofirst+c+j-L else Ofirst-c-j-L
  ⟨n,a,b,z,D,eta,Z,j,l,k,w,L,c,x,y,Aend,Ofirst,Olast,Bfirst⟩

/-- Pure arithmetic certificate: labels, sizes, candidate ranks, reserved
    interval ends, endpoint feasibility, and all oriented joins.  The
    alternating paths and the residual path are not constructed here. -/
def Checked (d : Data) : Prop :=
  (d.z+d.D)%2 = 0 ∧
  1 ≤ d.l ∧ d.l ≤ d.a ∧ d.a < d.Z ∧
  0 ≤ d.eta ∧ d.eta ≤ 1 ∧
  1 ≤ d.j ∧ d.j ≤ 2 ∧
  0 < d.k ∧ d.k < d.n-2*d.l ∧
  d.k = 2*(d.Z-d.l)-d.eta ∧
  (d.k+1)/2 = d.Z-d.l ∧ d.k/2 = d.Z-d.l-d.eta ∧
  rankValid d.k (d.a-d.l) ∧ rankValid (2*d.l) d.w ∧
  0 ≤ d.w ∧ d.w < d.l ∧
  1 < d.c ∧ d.c < d.n ∧ d.c+d.k+2*d.l+d.j = d.n ∧
  d.c = d.n-2*d.Z+d.eta-d.j ∧
  d.Z ≤ d.L ∧ d.L+d.c-1 ≤ d.n-1-d.Z+d.eta ∧
  (d.b = d.Z ∨ d.b = d.n-1-d.Z+d.eta) ∧
  (d.Bfirst = d.Z ∨ d.Bfirst = d.n-1-d.Z+d.eta) ∧
  (d.L = d.Z+1 ∨ d.L = d.Z) ∧
  (d.L+d.c = d.n-d.Z+d.eta ∨ d.L+d.c = d.n-d.Z+d.eta-1) ∧
  (d.eta=0 → d.Aend-(d.L+d.x)=d.c) ∧
  (d.eta=1 → d.L+d.x-d.Aend=d.c) ∧
  (d.Bfirst=d.Z → d.L+d.y-d.Ofirst=d.c+d.j ∧ d.Olast-d.Bfirst=d.n-2*d.l) ∧
  (d.Bfirst=d.n-1-d.Z+d.eta → d.Ofirst-(d.L+d.y)=d.c+d.j ∧ d.Bfirst-d.Olast=d.n-2*d.l) ∧
  (d.j=1 → d.Bfirst=d.b ∧
    ((d.b=d.Z ∧ d.L=d.Z+1 ∧ d.L+d.c=d.n-d.Z+d.eta) ∨
     (d.b=d.n-1-d.Z+d.eta ∧ d.L=d.Z ∧ d.L+d.c=d.n-1-d.Z+d.eta))) ∧
  (d.j=2 → (d.Bfirst-d.b=d.c+1 ∨ d.b-d.Bfirst=d.c+1) ∧
    d.L=d.Z+1 ∧ d.L+d.c=d.n-1-d.Z+d.eta ∧
    ((d.Bfirst=d.Z ∧ d.b=d.n-1-d.Z+d.eta) ∨
     (d.b=d.Z ∧ d.Bfirst=d.n-1-d.Z+d.eta))) ∧
  (d.eta=0 → d.k%2=0 ∧
    d.Aend=d.n-1-d.l-((d.k-1)/2-(d.a-d.l))) ∧
  (d.eta=1 → d.k%2=1 ∧
    d.Aend=d.l+((d.k-1)/2-(d.a-d.l))) ∧
  (d.Bfirst=d.Z → d.Ofirst=d.w ∧ d.Olast=d.n-d.l+d.w) ∧
  (d.Bfirst=d.n-1-d.Z+d.eta → d.Olast=d.w ∧ d.Ofirst=d.n-d.l+d.w) ∧
  residualValid d.c d.x d.y

def defaultD (z : Int) : Int := if z%2=0 then 2 else 1

theorem defaultD_spec (z : Int) :
  1 ≤ defaultD z ∧ defaultD z ≤ 2 ∧ (z+defaultD z)%2=0 := by
  unfold defaultD
  split <;> omega

def DL2 (z r : Int) : Int :=
  let D := defaultD z
  if r+D=3 then D+2 else D

def DH1 (z r : Int) : Int :=
  let D := defaultD z
  if r+D=2 then D+2 else D

def DH3 (z : Int) : Int := if z%2=0 then 2 else 5

theorem DL2_spec (z r : Int) (_hr : 1 ≤ r) :
  1 ≤ DL2 z r ∧ DL2 z r ≤ 4 ∧ (z+DL2 z r)%2=0 ∧
    r+DL2 z r ≠ 3 := by
  have hd := defaultD_spec z
  simp only [DL2]
  split <;> omega

theorem DH1_spec (z r : Int) (hr : 1 ≤ r) :
  1 ≤ DH1 z r ∧ DH1 z r ≤ 3 ∧ (z+DH1 z r)%2=0 ∧
    r+DH1 z r ≠ 2 := by
  have hd := defaultD_spec z
  simp only [DH1]
  split <;> omega

theorem DH3_spec (z : Int) :
  (DH3 z = 2 ∨ DH3 z = 5) ∧ (z+DH3 z)%2=0 := by
  unfold DH3
  split <;> omega

def tableL3 (d : Data) (h : Int) : Prop :=
  d.c=2*h ∧ d.x=h-2 ∧ d.y=2*h-2 ∧ d.x+d.y=3*h-4 ∧ d.x-d.y= -h

def tableL2 (d : Data) (s e r : Int) : Prop :=
  d.c=2*s+e-2 ∧ d.c=d.a-1 ∧ d.x=d.a-d.l+1 ∧ d.y=d.l-2 ∧
  d.x+d.y=d.c ∧ d.x-d.y=3-r-d.D

def tableL1 (d : Data) (h s r e : Int) : Prop :=
  d.c=2*s+e-1 ∧ d.x=d.a-d.l ∧ d.y=d.c-d.l ∧
  d.x+d.y=d.c-r-d.D ∧ d.x-d.y=2*h-s-e+1

def tableH1 (d : Data) (s r e : Int) : Prop :=
  d.c=2*s+e-1 ∧ d.x=d.a-d.l+1 ∧ d.y=d.l-1 ∧
  d.x+d.y=d.a ∧ d.x-d.y=2-r-d.D

def tableH3 (d : Data) (s e : Int) : Prop :=
  d.c=2*s+e-3 ∧ d.c=d.z-1 ∧ d.x=d.l-3 ∧ d.y=d.z-d.l ∧
  d.x+d.y=d.c-2 ∧ d.x-d.y=d.D-3

def tableH2 (d : Data) (h s e : Int) : Prop :=
  d.c=2*s+e-2 ∧ d.x=d.l+d.c-d.z-1 ∧ d.y=d.l-1 ∧
  d.x+d.y=d.c+d.D-2 ∧ d.x-d.y=s+e-2-2*h

theorem L3_checked (h s r e : Int) (p : lowParameters h s r e)
    (hs : h=s) (hr : s=r) :
    Checked (mkData false false h s r e 0 1 0 2) ∧
    tableL3 (mkData false false h s r e 0 1 0 2) h := by
  unfold lowParameters order at p
  rcases p with ⟨hh, hs0, hr0, hrh, hbound, e0,e1, es, hn⟩
  have he : e=1 := by omega
  subst r
  subst s
  subst e
  simp [Checked, mkData, order, firstLabel, zlabel, rankValid, residualValid, tableL3]
  repeat' apply And.intro
  all_goals omega

theorem DH1_large (z r : Int) (hr : 1 ≤ r) : DH1 z r = 3 → r = 1 := by
  have hd := defaultD_spec z
  simp only [DH1]
  split <;> omega

theorem L2_checked (h s r e : Int) (p : lowParameters h s r e)
    (_notL3 : ¬ (h=s ∧ s=r)) (hs : 2*h=s+e-1) :
    Checked (mkData false false h s r e (DL2 (zlabel h s r) r) 0 0 2) ∧
    tableL2 (mkData false false h s r e (DL2 (zlabel h s r) r) 0 0 2) s e r := by
  unfold lowParameters order at p
  rcases p with ⟨hh, hs0, hr0, hrh, hbound, e0,e1, es, hn⟩
  have hd := DL2_spec (2*h+s+r) r hr0
  simp [Checked, mkData, order, firstLabel, zlabel, rankValid, residualValid, tableL2]
  repeat' apply And.intro
  all_goals omega

theorem L1_checked (h s r e : Int) (p : lowParameters h s r e)
    (notL3 : ¬ (h=s ∧ s=r)) (notL2 : 2*h ≠ s+e-1) :
    Checked (mkData false true h s r e (defaultD (zlabel h s r)) 0 0 1) ∧
    tableL1 (mkData false true h s r e (defaultD (zlabel h s r)) 0 0 1) h s r e := by
  unfold lowParameters order at p
  rcases p with ⟨hh, hs0, hr0, hrh, hbound, e0,e1, es, hn⟩
  have hd := defaultD_spec (2*h+s+r)
  have hsr : s ≥ r + defaultD (2*h+s+r) := by
    have hgt : r < s := by omega
    by_cases heq : s = r+1
    · have hodd : (2*h+s+r)%2=1 := by omega
      omega
    · omega
  have hl : 2*((2*h+s+r+defaultD (2*h+s+r))/2)=2*h+s+r+defaultD (2*h+s+r) := by omega
  simp [Checked, mkData, order, firstLabel, zlabel, rankValid, residualValid, tableL1]
  repeat' apply And.intro
  all_goals omega

theorem H1_checked (h s r e : Int) (p : highParameters h s r e)
    (hr : 1 ≤ r) :
    Checked (mkData true false h s r e (DH1 (zlabel h s r) r) 0 0 1) ∧
    tableH1 (mkData true false h s r e (DH1 (zlabel h s r) r) 0 0 1) s r e := by
  unfold highParameters order at p
  rcases p with ⟨hh, hs0, hr0, hrh, hbound, e0,e1, es, hn⟩
  have hd := DH1_spec (2*h+s+r) r hr
  have hD3 := DH1_large (2*h+s+r) r hr
  simp [Checked, mkData, order, firstLabel, zlabel, rankValid, residualValid, tableH1]
  repeat' apply And.intro
  all_goals omega

theorem H3_checked (h s r e : Int) (p : highParameters h s r e)
    (hr : r=0) (hs : 2*h=s+e-2) :
    Checked (mkData true true h s r e (DH3 (zlabel h s r)) 1 1 2) ∧
    tableH3 (mkData true true h s r e (DH3 (zlabel h s r)) 1 1 2) s e := by
  subst r
  unfold highParameters order at p
  rcases p with ⟨hh, hs0, hr0, hrh, hbound, e0,e1, es, hn⟩
  have hd := DH3_spec (2*h+s)
  simp [Checked, mkData, order, firstLabel, zlabel, rankValid, residualValid, tableH3]
  repeat' apply And.intro
  all_goals omega

theorem H2_checked (h s r e : Int) (p : highParameters h s r e)
    (hr : r=0) (hs : 2*h ≠ s+e-2) :
    Checked (mkData true false h s r e (defaultD (zlabel h s r)) 1 1 1) ∧
    tableH2 (mkData true false h s r e (defaultD (zlabel h s r)) 1 1 1) h s e := by
  subst r
  unfold highParameters order at p
  rcases p with ⟨hh, hs0, hr0, hrh, hbound, e0,e1, es, hn⟩
  have hd := defaultD_spec (2*h+s)
  simp [Checked, mkData, order, firstLabel, zlabel, rankValid, residualValid, tableH2]
  repeat' apply And.intro
  all_goals omega

/-- Normalized large-instance endpoint criterion in integer arithmetic. -/
def Normalized (n a b : Int) : Prop :=
  21 ≤ n ∧ 0 ≤ a ∧ a < b ∧ b < n ∧ a+b ≤ n-1 ∧
  b-a ≤ n/2 ∧ (a-b-n/2)%2=0 ∧
  n/2 ≤ a+b ∧ a+b ≤ 2*(n-1)-n/2

/-- The branch hypotheses in the six rows follow from normalized admissible
    low endpoints once both earlier low constructions have been excluded. -/
theorem lowParameters_of_normalized (n a b : Int)
    (p : Normalized n a b) (hb : 2*b ≤ n-1)
    (afterDirect : b-a ≤ (a+b-n/2)/2)
    (afterTriple : (a+b-n/2)/2 < n/2-b+(n-2*(n/2))) :
    let q := n/2
    let h := (a+b-q)/2
    let s := q-b
    let r := b-a
    let e := n-2*q
    lowParameters h s r e ∧ order h s r e=n ∧
      firstLabel h s=a ∧ zlabel h s r=b := by
  unfold Normalized at p
  rcases p with ⟨hn, ha,hab,hb0,hsum, hdiff, hpar, hsumlo, hsumhi⟩
  dsimp
  simp [lowParameters, order, firstLabel, zlabel]
  repeat' apply And.intro
  all_goals omega

/-- The high-end analogue.  The residual high cases satisfy h < s+e-1
    because the boundary and general triple constructions have priority. -/
theorem highParameters_of_normalized (n a b : Int)
    (p : Normalized n a b) (hb : n-1 < 2*b)
    (afterDirect : n-1-b-a ≤ (a-b+n/2)/2)
    (afterBoundaryAndTriple : (a-b+n/2)/2 < (b-n/2)+(n-2*(n-1-n/2))-1) :
    let q := n/2
    let h := (a-b+q)/2
    let s := b-q
    let r := n-1-b-a
    let e := n-2*(n-1-q)
    highParameters h s r e ∧ order h s r e=n ∧
      firstLabel h s=a ∧ zlabel h s r=n-1-b := by
  unfold Normalized at p
  rcases p with ⟨hn, ha,hab,hb0,hsum, hdiff, hpar, hsumlo, hsumhi⟩
  dsimp
  simp [highParameters, order, firstLabel, zlabel]
  repeat' apply And.intro
  all_goals omega

/-- The disjoint, ordered rows used for the low case. -/
def lowData (h s r e : Int) : Data :=
  if h=s ∧ s=r then mkData false false h s r e 0 1 0 2
  else if 2*h=s+e-1 then mkData false false h s r e (DL2 (zlabel h s r) r) 0 0 2
  else mkData false true h s r e (defaultD (zlabel h s r)) 0 0 1

/-- The disjoint, ordered rows used for the high case. -/
def highData (h s r e : Int) : Data :=
  if 1≤r then mkData true false h s r e (DH1 (zlabel h s r) r) 0 0 1
  else if 2*h=s+e-2 then mkData true true h s r e (DH3 (zlabel h s r)) 1 1 2
  else mkData true false h s r e (defaultD (zlabel h s r)) 1 1 1

theorem lowData_checked (h s r e : Int) (p : lowParameters h s r e) :
    Checked (lowData h s r e) := by
  unfold lowData
  split
  · rename_i hL3
    exact (L3_checked h s r e p hL3.1 hL3.2).1
  · rename_i notL3
    split
    · rename_i hL2
      exact (L2_checked h s r e p notL3 hL2).1
    · rename_i notL2
      exact (L1_checked h s r e p notL3 notL2).1

theorem highData_checked (h s r e : Int) (p : highParameters h s r e) :
    Checked (highData h s r e) := by
  unfold highData
  split
  · rename_i hH1
    exact (H1_checked h s r e p hH1).1
  · rename_i notH1
    have hr : r=0 := by
      unfold highParameters at p
      omega
    split
    · rename_i hH3
      exact (H3_checked h s r e p hr hH3).1
    · rename_i notH3
      exact (H2_checked h s r e p hr notH3).1

#print axioms lowParameters_of_normalized
#print axioms highParameters_of_normalized
#print axioms lowData_checked
#print axioms highData_checked
#print axioms L3_checked
#print axioms L2_checked
#print axioms L1_checked
#print axioms H1_checked
#print axioms H3_checked
#print axioms H2_checked

end Gvozdjak.BranchB

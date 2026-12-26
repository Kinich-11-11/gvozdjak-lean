module

public import Lean

@[expose] public section


set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

namespace BranchA

/-- Feasibility of the endpoint pair in an interval of length n. -/
def Admiss (n x y : Int) : Prop :=
  (n = 1 ∧ x = 0 ∧ y = 0) ∨
  (2 ≤ n ∧ 0 ≤ x ∧ x < n ∧ 0 ≤ y ∧ y < n ∧ x ≠ y ∧
    x-y ≤ n/2 ∧ y-x ≤ n/2 ∧
    (x-y-n/2)%2 = 0 ∧ n/2 ≤ x+y ∧ x+y ≤ 2*(n-1)-n/2)

/-- Arithmetical hypothesis of the alternating-rank lemma. -/
def RankOK (m d : Int) : Prop :=
  0 < m ∧ 0 ≤ d ∧ 2*d < m ∧ (d = 0 ∨ m ≠ 4*d+1)

/-- Direct prefix: the residual interval has lower bound (k+1)/2.
The last prefix label and first residual label are expressed in the
correct orientation; their signed gap equals the required difference. -/
def DirectOK (n a b k : Int) : Prop :=
  0 < k ∧ k < n ∧ RankOK k a ∧
  let c := n-k
  let L := (k+1)/2
  let x := if k%2=0 then a else c-1-a
  let y := b-L
  let Aend := if k%2=0 then n-1-((k-1)/2-a) else (k-1)/2-a
  Admiss c x y ∧
    ((k%2=0 ∧ Aend - (L+x) = c) ∨
      (k%2≠0 ∧ (L+x) - Aend = c)) ∧
    L+y=b ∧ L+c=n-k/2

theorem lowDirect (h s r e : Int)
    (hh : 0 ≤ h) (hs : 0 ≤ s) (hr : h < r)
    (he : e=0 ∨ e=1) (hs0 : e=0 → 1≤s)
    (hn : 21 ≤ 4*h+4*s+2*r+e) :
    let n := 4*h+4*s+2*r+e
    let a := 2*h+s
    let b := 2*h+s+r
    DirectOK n a b (2*a+1) ∨ DirectOK n a b (2*a+2) := by
  dsimp
  have hp1 : (2*(2*h+s)+1)%2≠0 := by omega
  have hp2 : (2*(2*h+s)+2)%2=0 := by omega
  by_cases hex : 2*h+s = 2*s+r+e-1
  · right
    simp only [DirectOK, hp2, if_true, ne_eq, not_true_eq_false,
      false_and, or_false, true_and, RankOK, Admiss]
    rcases he with he|he
    · have hs1 := hs0 he
      omega
    · omega
  · left
    simp only [DirectOK, hp1, if_false, false_and, false_or, RankOK, Admiss]
    rcases he with he|he
    · have hs1 := hs0 he
      omega
    · omega

theorem highDirect (h s r e : Int)
    (hh : 0 ≤ h) (hs : 0 ≤ s) (hr : h < r)
    (he : e=1 ∨ e=2) (hs1 : e=1 → 1≤s)
    (hn : 21 ≤ 4*h+4*s+2*r+e) :
    let n := 4*h+4*s+2*r+e
    let a := 2*h+s
    let b := n-1-(2*h+s+r)
    DirectOK n a b (2*a+1) ∨ DirectOK n a b (2*a+2) ∨
      DirectOK n a b (2*a+3) := by
  dsimp
  have hp1 : (2*(2*h+s)+1)%2≠0 := by omega
  have hp2 : (2*(2*h+s)+2)%2=0 := by omega
  have hp3 : (2*(2*h+s)+3)%2≠0 := by omega
  by_cases hex : 2*h+s = r
  · right
    by_cases hey : 2*h+s = 2*s+r+e-2
    · right
      simp only [DirectOK, hp3, if_false, false_and, false_or, RankOK, Admiss]
      rcases he with he|he
      · have hs2 := hs1 he
        omega
      · have : s=0 := by omega
        omega
    · left
      simp only [DirectOK, hp2, if_true, ne_eq, not_true_eq_false,
        false_and, or_false, true_and, RankOK, Admiss]
      rcases he with he|he
      · have hs2 := hs1 he
        omega
      · omega
  · left
    simp only [DirectOK, hp1, if_false, false_and, false_or, RankOK, Admiss]
    rcases he with he|he
    · have hs2 := hs1 he
      omega
    · omega

/-- The exact arithmetic interface of a triple A,O,C. Boolean firstLow
specifies whether O begins at its low endpoint. The seam lengths are
signed as absolute differences by using either orientation. -/
def TripleOK (n a b eta Z ell w x y : Int) (firstLow : Bool) : Prop :=
  let c := n-2*Z+eta
  let m := 2*(Z-ell)-eta
  let Aend := if eta=0 then n-Z+a-ell else ell+Z-1-a
  let Ostart := if firstLow then w else n-ell+w
  let Oend := if firstLow then n-ell+w else w
  1≤ell ∧ ell≤a ∧ a<Z ∧ 0≤w ∧ w<ell ∧
  (eta=0 ∨ eta=1) ∧ 0<c ∧ c<n ∧ 0<m ∧ m≤n-2*ell ∧
  RankOK (2*ell) w ∧ RankOK m (a-ell) ∧ Admiss c x y ∧
  (Aend-Ostart=c ∨ Ostart-Aend=c) ∧
  (Oend-(Z+x)=n-2*ell ∨ (Z+x)-Oend=n-2*ell) ∧
  Z+y=b ∧ 2*ell+m+c=n

theorem highBoundary (h s r e : Int)
    (hh : 0≤h) (hs : 0≤s) (hr : 0≤r) (hhr : r≤h)
    (he : e=1 ∨ e=2) (hs1 : e=1 → 1≤s)
    (hcase : h=s+e-1 ∨ (r=0 ∧ s+e-1≤h))
    (hn : 21≤4*h+4*s+2*r+e) :
    let n := 4*h+4*s+2*r+e
    let a := 2*h+s
    let z := 2*h+s+r
    let b := n-1-z
    TripleOK n a b 1 (z+1) (h+2*s+e-1) (h+r)
      (s+e-2) (2*s+e-2) true := by
  dsimp
  simp only [TripleOK, RankOK, Admiss, Int.reduceEq, if_false, if_true,
    Bool.true_eq, true_or, false_or, and_true, true_and]
  rcases he with he|he
  · have hs2 := hs1 he
    rcases hcase with hcase|⟨hr0,hcase⟩ <;> (repeat' apply And.intro) <;> omega
  · rcases hcase with hcase|⟨hr0,hcase⟩ <;> (repeat' apply And.intro) <;> omega

-- The generic triple uses u=max(1,r-h+s+e), with a possible increment
-- in the high case. We verify the individual arithmetic invariant
-- lemmas and then the original formula with its deterministic choice.

theorem genericLowCore (h s r e u : Int)
    (hh : 0≤h) (hs : 0≤s) (hr : 1≤r) (hhr : r≤h)
    (he : e=0 ∨ e=1) (hs0 : e=0 → 1≤s)
    (hcase : s+e≤h)
    (hu : u=1 ∧ r-h+s+e≤1 ∨ u=r-h+s+e ∧ 1≤r-h+s+e)
    (hn : 21≤4*h+4*s+2*r+e) :
    let n := 4*h+4*s+2*r+e
    let a := 2*h+s
    let z := 2*h+s+r
    let lam := 2*h+2*s+r
    let Z := a+u
    let ell := n-Z-(h+s+r)
    let w := n+a-3*Z
    TripleOK n a z 0 Z ell w (z+lam-2*Z) (z-Z) false := by
  dsimp
  simp only [TripleOK, RankOK, Admiss, Int.reduceEq, if_true, if_false,
    Bool.false_eq_true, true_or, false_or, and_true, true_and]
  rcases he with he|he
  · have hs1 := hs0 he
    rcases hu with ⟨hu,hu'⟩|⟨hu,hu'⟩ <;> (repeat' apply And.intro) <;> omega
  · rcases hu with ⟨hu,hu'⟩|⟨hu,hu'⟩ <;> (repeat' apply And.intro) <;> omega

theorem genericHighCore (h s r e u0 u : Int)
    (hh : 0≤h) (hs : 0≤s) (hr : 1≤r) (hhr : r≤h)
    (he : e=1 ∨ e=2) (hs1 : e=1 → 1≤s)
    (hcase : s+e≤h)
    (hu0 : u0=1 ∧ r-h+s+e≤1 ∨ u0=r-h+s+e ∧ 1≤r-h+s+e)
    (hu : (u0=r-s-e/2 ∧ u=u0+1) ∨ (u0≠r-s-e/2 ∧ u=u0))
    (hn : 21≤4*h+4*s+2*r+e) :
    let n := 4*h+4*s+2*r+e
    let a := 2*h+s
    let z := 2*h+s+r
    let b := n-1-z
    let lam := 2*h+2*s+r
    let Z := a+u
    let ell := n-Z-(h+s+r)
    let w := n+a-3*Z
    TripleOK n a b 0 Z ell w (z+lam-2*Z) (b-Z) false := by
  dsimp
  simp only [TripleOK, RankOK, Admiss, Int.reduceEq, if_true, if_false,
    Bool.false_eq_true, true_or, false_or, and_true, true_and]
  rcases he with he|he
  · have hs2 := hs1 he
    rcases hu0 with ⟨hu0,hu0'⟩|⟨hu0,hu0'⟩ <;>
      rcases hu with ⟨hu,hu'⟩|⟨hu,hu'⟩ <;> (repeat' apply And.intro) <;> omega
  · rcases hu0 with ⟨hu0,hu0'⟩|⟨hu0,hu0'⟩ <;>
      rcases hu with ⟨hu,hu'⟩|⟨hu,hu'⟩ <;> (repeat' apply And.intro) <;> omega

/-- The deterministic choice of u in the low generic triple. -/
theorem genericLow (h s r e : Int)
    (hh : 0≤h) (hs : 0≤s) (hr : 1≤r) (hhr : r≤h)
    (he : e=0 ∨ e=1) (hs0 : e=0 → 1≤s)
    (hcase : s+e≤h)
    (hn : 21≤4*h+4*s+2*r+e) :
    let n := 4*h+4*s+2*r+e
    let a := 2*h+s
    let z := 2*h+s+r
    let lam := 2*h+2*s+r
    let u := max 1 (r-h+s+e)
    let Z := a+u
    let ell := n-Z-(h+s+r)
    let w := n+a-3*Z
    TripleOK n a z 0 Z ell w (z+lam-2*Z) (z-Z) false := by
  dsimp
  apply genericLowCore h s r e (max 1 (r-h+s+e)) hh hs hr hhr he hs0 hcase _ hn
  by_cases hu : r-h+s+e≤1
  · exact Or.inl ⟨Int.max_eq_left hu, hu⟩
  · have hu' : 1≤r-h+s+e := by omega
    exact Or.inr ⟨Int.max_eq_right hu', hu'⟩

/-- The deterministic high generic formula, assuming the preceding boundary
case does not apply. This hypothesis also guarantees r≥1. -/
theorem genericHigh (h s r e : Int)
    (hh : 0≤h) (hs : 0≤s) (hr : 0≤r) (hhr : r≤h)
    (he : e=1 ∨ e=2) (hs1 : e=1 → 1≤s)
    (hcase : s+e≤h)
    (hnoboundary : ¬ (h=s+e-1 ∨ (r=0 ∧ s+e-1≤h)))
    (hn : 21≤4*h+4*s+2*r+e) :
    let n := 4*h+4*s+2*r+e
    let a := 2*h+s
    let z := 2*h+s+r
    let b := n-1-z
    let lam := 2*h+2*s+r
    let u0 := max 1 (r-h+s+e)
    let u := if u0=r-s-e/2 then u0+1 else u0
    let Z := a+u
    let ell := n-Z-(h+s+r)
    let w := n+a-3*Z
    TripleOK n a b 0 Z ell w (z+lam-2*Z) (b-Z) false := by
  dsimp
  have hpos : 1≤r := by omega
  apply genericHighCore h s r e (max 1 (r-h+s+e))
    (if max 1 (r-h+s+e)=r-s-e/2 then max 1 (r-h+s+e)+1
      else max 1 (r-h+s+e)) hh hs hpos hhr he hs1 hcase _ _ hn
  · by_cases hu : r-h+s+e≤1
    · exact Or.inl ⟨Int.max_eq_left hu, hu⟩
    · have hu' : 1≤r-h+s+e := by omega
      exact Or.inr ⟨Int.max_eq_right hu', hu'⟩
  · by_cases heq : max 1 (r-h+s+e)=r-s-e/2
    · exact Or.inl ⟨heq, if_pos heq⟩
    · exact Or.inr ⟨heq, if_neg heq⟩

/-- Normalization parameters for the low endpoint, including the extra
restriction when the order n is even. -/
def LowParams (n a b h s r e : Int) : Prop :=
  0≤h ∧ 0≤s ∧ 1≤r ∧ (e=0 ∨ e=1) ∧ (e=0 → 1≤s) ∧
  n=4*h+4*s+2*r+e ∧ a=2*h+s ∧ b=2*h+s+r ∧ n/2=2*h+2*s+r

/-- Normalization parameters for the high endpoint. -/
def HighParams (n a b h s r e : Int) : Prop :=
  0≤h ∧ 0≤s ∧ 0≤r ∧ (e=1 ∨ e=2) ∧ (e=1 → 1≤s) ∧
  n=4*h+4*s+2*r+e ∧ a=2*h+s ∧ n-1-b=2*h+s+r ∧ n-1-n/2=2*h+2*s+r

theorem lowParameters (n a b : Int)
    (ha : Admiss n a b) (hab : a<b) (hsum : a+b≤n-1)
    (hlow : 2*b≤n-1) :
    let q := n/2
    let h := (a+b-q)/2
    let s := q-b
    let r := b-a
    let e := n-2*q
    LowParams n a b h s r e := by
  simp only [LowParams]
  unfold Admiss at ha
  rcases ha with ⟨hn,ha,hb⟩|ha
  · omega
  · repeat' apply And.intro
    all_goals omega

theorem highParameters (n a b : Int)
    (ha : Admiss n a b) (hab : a<b) (hsum : a+b≤n-1)
    (hhigh : n-1<2*b) :
    let q := n/2
    let z := n-1-b
    let lam := n-1-q
    let h := (a+z-lam)/2
    let s := lam-z
    let r := z-a
    let e := n-2*lam
    HighParams n a b h s r e := by
  simp only [HighParams]
  unfold Admiss at ha
  rcases ha with ⟨hn,ha,hb⟩|ha
  · omega
  · repeat' apply And.intro
    all_goals omega

theorem remainingLow (h s e : Int) (hnot : ¬ s+e≤h) :
    h≤s+e-1 := by omega

theorem remainingHigh (h s r e : Int)
    (hnotboundary : ¬ (h=s+e-1 ∨ (r=0 ∧ s+e-1≤h)))
    (hnotgeneric : ¬ s+e≤h) :
    h≤s+e-2 := by omega

end BranchA

#print axioms BranchA.lowDirect
#print axioms BranchA.highDirect
#print axioms BranchA.highBoundary
#print axioms BranchA.genericLowCore
#print axioms BranchA.genericHighCore

#print axioms BranchA.genericLow
#print axioms BranchA.genericHigh
#print axioms BranchA.lowParameters
#print axioms BranchA.highParameters
#print axioms BranchA.remainingLow
#print axioms BranchA.remainingHigh

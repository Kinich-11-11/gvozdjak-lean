module

public import Core
public import BranchA

@[expose] public section

set_option maxRecDepth 2000
set_option maxHeartbeats 1000000

namespace BranchA

/-- The signed-integer criterion used for the arithmetic proof agrees with
the natural-number criterion used to specify actual graceful permutations. -/
theorem admissNat_iff (n x y : Nat) :
    Admiss (n:Int) (x:Int) (y:Int) ↔ Gvozdjak.Admissible n x y := by
  unfold Admiss Gvozdjak.Admissible Gvozdjak.gap
  constructor <;> intro h <;> rcases h with h|h
  · left
    omega
  · right
    repeat' apply And.intro
    all_goals omega
  · left
    omega
  · right
    repeat' apply And.intro
    all_goals omega

/-- A signed absolute-difference certificate can be consumed by the 
natural-number list-seam lemmas. -/
theorem gap_of_signed (x y d : Nat)
    (h : (x:Int)-(y:Int)=(d:Int) ∨ (y:Int)-(x:Int)=(d:Int)) :
    Gvozdjak.gap x y=d := by
  unfold Gvozdjak.gap
  omega

end BranchA

#print axioms BranchA.admissNat_iff
#print axioms BranchA.gap_of_signed

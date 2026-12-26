module

public import Lean

@[expose] public section

set_option autoImplicit false
namespace Gvozdjak
/-- Absolute difference of two natural labels. -/
def gap (a b : Nat) : Nat := max a b - min a b

/-- Differences along consecutive positions of a vertex-label word. -/
def diffs : List Nat → List Nat
  | a :: b :: xs => gap a b :: diffs (b :: xs)
  | _ => []

/-- A graceful permutation uses every label and every positive difference exactly once. -/
def Graceful (n : Nat) (xs : List Nat) : Prop :=
  xs.Perm (List.range n) ∧ (diffs xs).Perm (List.range' 1 (n - 1))

/-- The endpoint specification, without any assumption of existence. -/
def HasEndpoints (n a b : Nat) : Prop :=
  ∃ xs : List Nat, Graceful n xs ∧ xs.head? = some a ∧ xs.getLast? = some b

/-- The conjectured criterion, with the singleton case separated. -/
def Admissible (n a b : Nat) : Prop :=
  (n = 1 ∧ a = 0 ∧ b = 0) ∨
  (2 ≤ n ∧ a < n ∧ b < n ∧
   (a + b) % 2 = (n / 2) % 2 ∧
   1 ≤ gap a b ∧ gap a b ≤ n / 2 ∧
   n / 2 ≤ a + b ∧ a + b ≤ 2 * (n - 1) - n / 2)

end Gvozdjak

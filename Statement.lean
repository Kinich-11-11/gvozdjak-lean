module

public import Core

@[expose] public section

set_option autoImplicit false
namespace Gvozdjak

/-- The textbook one-based endpoint inequalities, written without any
    rounding ambiguities by doubling the rational bounds. -/
def ThesisCriterion (n A B : Nat) : Prop :=
  1≤A ∧ A≤n ∧ 1≤B ∧ B≤n ∧ A≠B ∧
  (((A:Int)-(B:Int)) % 2 = ((n/2:Nat):Int)%2) ∧
  2*gap A B ≤ n ∧ n+3≤2*(A+B) ∧ 2*(A+B)≤3*n+1

theorem thesis_criterion_iff (n a b : Nat) (hn : 2≤n) :
    Admissible n a b ↔ ThesisCriterion n (a+1) (b+1) := by
  unfold Admissible ThesisCriterion gap
  omega

/-- The zero-based definition enforces exactly the prescribed length. -/
theorem graceful_length {n : Nat} {xs : List Nat} (h : Graceful n xs) :
    xs.length = n := by
  simpa using h.1.length_eq

theorem graceful_labels_nodup {n : Nat} {xs : List Nat} (h : Graceful n xs) :
    xs.Nodup := h.1.nodup_iff.mpr List.nodup_range

theorem graceful_label_iff {n x : Nat} {xs : List Nat} (h : Graceful n xs) :
    x ∈ xs ↔ x<n := h.1.mem_iff.trans List.mem_range

#print axioms thesis_criterion_iff
end Gvozdjak

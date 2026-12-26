module
public import Lean
@[expose] public section

/-! Independent mathematical specifications. This challenge imports only Lean.
No solution implementation or theorem is imported. Four theorem holes are
intentional and exist only in the challenge, never the solution. -/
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

/-- The textbook one-based endpoint inequalities, written without any
    rounding ambiguities by doubling the rational bounds. -/
def ThesisCriterion (n A B : Nat) : Prop :=
  1≤A ∧ A≤n ∧ 1≤B ∧ B≤n ∧ A≠B ∧
  (((A:Int)-(B:Int)) % 2 = ((n/2:Nat):Int)%2) ∧
  2*gap A B ≤ n ∧ n+3≤2*(A+B) ∧ 2*(A+B)≤3*n+1


/-- Full endpoint classification, including the singleton case. -/
theorem endpoint_classification (n a b : Nat) :
    HasEndpoints n a b ↔ Admissible n a b := by
  sorry

/-- Equivalent one-based endpoint inequalities from the thesis. -/
theorem thesis_endpoint_classification (n A B : Nat)
    (hn : 2≤n) (hA : 1≤A) (hB : 1≤B) :
    HasEndpoints n (A-1) (B-1) ↔ ThesisCriterion n A B := by
  sorry

end Gvozdjak

namespace SpiderArithmetic

/-- The absolute difference of natural labels, expressed by truncated subtraction. -/
def gap (x y : Nat) : Nat := (x - y) + (y - x)

end SpiderArithmetic

namespace SpiderFormal
open SpiderArithmetic

/-- Conventional vertex set for a spider: a single center and k legs
    whose vertex positions j = 0,...,t-1 are distances j+1 from center. -/
inductive BasicVertex where
  | center
  | leg (i j : Nat)
  deriving DecidableEq

/-- The edge (i,j) leads to position j in leg i. -/
abbrev BasicEdge := Nat × Nat

/-- The center is always valid; leg vertices must lie on one of the k legs and in its t positions. -/
def validBasicVertex (k t : Nat) : BasicVertex → Prop
  | .center => True
  | .leg i j => i<k ∧ j<t

/-- An edge is indexed by a valid leg and a valid position along that leg. -/
def validBasicEdge (k t : Nat) (e : BasicEdge) : Prop := e.1<k ∧ e.2<t

/-- The endpoints are the preceding vertex (or the center at position zero) and the indexed vertex. -/
def basicEndpoints (e : BasicEdge) : BasicVertex × BasicVertex :=
  (if e.2=0 then .center else .leg e.1 (e.2-1), .leg e.1 e.2)

/-- The weight of an edge is the absolute difference between its endpoint labels. -/
def basicWeight (f : BasicVertex → Nat) (e : BasicEdge) : Nat :=
  gap (f (basicEndpoints e).1) (f (basicEndpoints e).2)

/-- The valid vertices are bijectively labelled 0 through kt and valid edges are bijectively weighted 1 through kt. -/
structure GracefulSpider (k t : Nat) (f : BasicVertex → Nat) : Prop where
  vb : ∀ v, validBasicVertex k t v → f v ≤ t*k
  vs : ∀ x, x≤t*k → ∃ v, validBasicVertex k t v ∧ f v=x
  vi : ∀ u v, validBasicVertex k t u → validBasicVertex k t v → f u=f v → u=v
  eb : ∀ e, validBasicEdge k t e → 0<basicWeight f e ∧ basicWeight f e≤t*k
  es : ∀ w, 0<w → w≤t*k → ∃ e, validBasicEdge k t e ∧ basicWeight f e=w
  ei : ∀ e g, validBasicEdge k t e → validBasicEdge k t g →
    basicWeight f e=basicWeight f g → e=g

/-- Every equal-legged spider has a graceful labelling with any specified
valid vertex labelled zero. -/
theorem equal_legged_spider_zero_rotatable (k t : Nat)
    (hk : 1≤k) (ht : 1≤t) (v : BasicVertex)
    (hv : validBasicVertex k t v) :
    ∃ f : BasicVertex → Nat, GracefulSpider k t f ∧ f v=0 := by
  sorry

/-- Attach s new leaves at the specified old vertex u. -/
inductive ExtendedVertex where
  | old (v : BasicVertex)
  | leaf (i : Nat)
  deriving DecidableEq

/-- An extended edge is either an original edge or the edge to one of the new leaves. -/
inductive ExtendedEdge where
  | old (e : BasicEdge)
  | leaf (i : Nat)
  deriving DecidableEq

/-- An original vertex must be valid in the spider; a leaf index must be less than s. -/
def validExtendedVertex (k t s : Nat) : ExtendedVertex → Prop
  | .old v => validBasicVertex k t v
  | .leaf i => i<s

/-- An original edge must be valid in the spider; a leaf edge index must be less than s. -/
def validExtendedEdge (k t s : Nat) : ExtendedEdge → Prop
  | .old e => validBasicEdge k t e
  | .leaf i => i<s

/-- An original edge keeps its original endpoints; the new leaf edge joins the attachment vertex to the leaf. -/
def extendedEndpoints (u : BasicVertex) : ExtendedEdge → ExtendedVertex × ExtendedVertex
  | .old e => (.old (basicEndpoints e).1, .old (basicEndpoints e).2)
  | .leaf i => (.old u,.leaf i)

/-- The weight is the absolute difference of labels at the extended edge endpoints. -/
def extendedWeight (u : BasicVertex) (f : ExtendedVertex → Nat) (e : ExtendedEdge) :=
  gap (f (extendedEndpoints u e).1) (f (extendedEndpoints u e).2)

/-- The extended graph has bijective vertex labels 0 through kt+s and bijective edge weights 1 through kt+s. -/
structure GracefulExtended (k t s : Nat) (u : BasicVertex) (f : ExtendedVertex → Nat) : Prop where
  vb : ∀ v, validExtendedVertex k t s v → f v≤t*k+s
  vs : ∀ x, x≤t*k+s → ∃ v, validExtendedVertex k t s v ∧ f v=x
  vi : ∀ v w, validExtendedVertex k t s v → validExtendedVertex k t s w → f v=f w → v=w
  eb : ∀ e, validExtendedEdge k t s e → 0<extendedWeight u f e ∧ extendedWeight u f e≤t*k+s
  es : ∀ x, 0<x → x≤t*k+s → ∃ e, validExtendedEdge k t s e ∧ extendedWeight u f e=x
  ei : ∀ e g, validExtendedEdge k t s e → validExtendedEdge k t s g →
    extendedWeight u f e=extendedWeight u f g → e=g

/-- Attaching an arbitrary number of leaves at the prescribed old vertex
preserves the existence of a graceful labelling that gives it label zero. -/
theorem zero_rotatable_spider_attach_leaves (k t s : Nat) (hk : 1≤k) (ht : 1≤t)
    (u : BasicVertex) (hu : validBasicVertex k t u) :
    ∃ f : ExtendedVertex → Nat, GracefulExtended k t s u f ∧ f (.old u)=0 := by
  sorry

end SpiderFormal

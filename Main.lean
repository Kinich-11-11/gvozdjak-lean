module

public import Sufficiency
public import Statement
public import SpiderLeaves

@[expose] public section


set_option autoImplicit false

/- Gvozdjak's conjecture in the one-based endpoint convention.
    The word itself uses zero-based labels, so the endpoints are A-1 and B-1. -/
namespace Gvozdjak

theorem thesis_endpoint_classification (n A B : Nat)
    (hn : 2≤n) (hA : 1≤A) (hB : 1≤B) :
    HasEndpoints n (A-1) (B-1) ↔ ThesisCriterion n A B := by
  rw [endpoint_classification]
  have h := thesis_criterion_iff n (A-1) (B-1) hn
  simpa only [show A-1+1=A by omega, show B-1+1=B by omega] using h

end Gvozdjak

#check Gvozdjak.endpoint_classification
#check Gvozdjak.thesis_endpoint_classification
#check SpiderFormal.equal_legged_spider_zero_rotatable
#print axioms Gvozdjak.endpoint_classification
#print axioms Gvozdjak.thesis_endpoint_classification
#print axioms SpiderFormal.equal_legged_spider_zero_rotatable
#print axioms SpiderFormal.zero_rotatable_spider_attach_leaves

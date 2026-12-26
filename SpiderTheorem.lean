module

public import SpiderCenter
public import SpiderOne
public import SpiderOrdinary

@[expose] public section

set_option autoImplicit false
namespace SpiderFormal

/-- Full 0-rotatability theorem for the equal-legged spider with k
    positive-length legs. Every valid vertex can receive the label zero. -/
theorem equal_legged_spider_zero_rotatable (k t : Nat)
    (hk : 1≤k) (ht : 1≤t) (v : BasicVertex)
    (hv : validBasicVertex k t v) :
    ∃ f : BasicVertex → Nat, GracefulSpider k t f ∧ f v=0 := by
  cases v with
  | center => exact SpiderCenter.spider_center_zero k t ht
  | leg i j =>
    by_cases h : k=1
    · subst k
      exact spider_one_zero t ht (.leg i j) hv
    · exact zero_noncenter (by omega) hv.1 hv.2

#print axioms equal_legged_spider_zero_rotatable
end SpiderFormal

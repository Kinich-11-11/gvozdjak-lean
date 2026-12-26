module

public import SpiderTheorem

@[expose] public section

set_option autoImplicit false
namespace SpiderFormal
open SpiderArithmetic

/-- Attach s new leaves at the specified old vertex u. -/
inductive ExtendedVertex where
  | old (v : BasicVertex)
  | leaf (i : Nat)
  deriving DecidableEq

inductive ExtendedEdge where
  | old (e : BasicEdge)
  | leaf (i : Nat)
  deriving DecidableEq

def validExtendedVertex (k t s : Nat) : ExtendedVertex → Prop
  | .old v => validBasicVertex k t v
  | .leaf i => i<s

def validExtendedEdge (k t s : Nat) : ExtendedEdge → Prop
  | .old e => validBasicEdge k t e
  | .leaf i => i<s

def extendedEndpoints (u : BasicVertex) : ExtendedEdge → ExtendedVertex × ExtendedVertex
  | .old e => (.old (basicEndpoints e).1, .old (basicEndpoints e).2)
  | .leaf i => (.old u,.leaf i)

def extendedWeight (u : BasicVertex) (f : ExtendedVertex → Nat) (e : ExtendedEdge) :=
  gap (f (extendedEndpoints u e).1) (f (extendedEndpoints u e).2)

structure GracefulExtended (k t s : Nat) (u : BasicVertex) (f : ExtendedVertex → Nat) : Prop where
  vb : ∀ v, validExtendedVertex k t s v → f v≤t*k+s
  vs : ∀ x, x≤t*k+s → ∃ v, validExtendedVertex k t s v ∧ f v=x
  vi : ∀ v w, validExtendedVertex k t s v → validExtendedVertex k t s w → f v=f w → v=w
  eb : ∀ e, validExtendedEdge k t s e → 0<extendedWeight u f e ∧ extendedWeight u f e≤t*k+s
  es : ∀ x, 0<x → x≤t*k+s → ∃ e, validExtendedEdge k t s e ∧ extendedWeight u f e=x
  ei : ∀ e g, validExtendedEdge k t s e → validExtendedEdge k t s g →
    extendedWeight u f e=extendedWeight u f g → e=g

def extendLabel (k t : Nat) (f : BasicVertex → Nat) : ExtendedVertex → Nat
  | .old v => f v
  | .leaf i => t*k+1+i

theorem old_weight_ext (k t : Nat) (u : BasicVertex) (f : BasicVertex → Nat) (e : BasicEdge) :
    extendedWeight u (extendLabel k t f) (.old e)=basicWeight f e := rfl

theorem leaf_weight_ext (k t : Nat) (u : BasicVertex) (f : BasicVertex → Nat)
    (hz : f u=0) (i : Nat) :
    extendedWeight u (extendLabel k t f) (.leaf i)=t*k+1+i := by
  unfold extendedWeight extendedEndpoints extendLabel gap
  simp [hz]

theorem graceful_extend {k t s : Nat} {u : BasicVertex} {f : BasicVertex → Nat}
    (hf : GracefulSpider k t f) (hz : f u=0) :
    GracefulExtended k t s u (extendLabel k t f) where
  vb v hv := by
    cases v with
    | old v => have h := hf.vb v hv; change f v≤t*k+s; omega
    | leaf i => change i<s at hv; change t*k+1+i≤t*k+s; omega
  vs x hx := by
    by_cases h : x≤t*k
    · obtain ⟨v,hv,he⟩ := hf.vs x h
      exact ⟨.old v,hv,he⟩
    · exact ⟨.leaf (x-(t*k+1)),by change x-(t*k+1)<s; omega,
        by change t*k+1+(x-(t*k+1))=x; omega⟩
  vi v w hv hw he := by
    cases v with
    | old v =>
      cases w with
      | old w =>
        have h := hf.vi v w hv hw he
        rw [h]
      | leaf i =>
        have h := hf.vb v hv
        change f v=t*k+1+i at he
        omega
    | leaf i =>
      cases w with
      | old v =>
        have h := hf.vb v hw
        change t*k+1+i=f v at he
        omega
      | leaf j =>
        change t*k+1+i=t*k+1+j at he
        have h : i=j := by omega
        rw [h]
  eb e he := by
    cases e with
    | old e =>
      rw [old_weight_ext]
      have h := hf.eb e he
      omega
    | leaf i =>
      rw [leaf_weight_ext k t u f hz]
      change i<s at he
      omega
  es x hx hxu := by
    by_cases h : x≤t*k
    · obtain ⟨e,he,hxe⟩ := hf.es x hx h
      exact ⟨.old e,he,by rw [old_weight_ext,hxe]⟩
    · refine ⟨.leaf (x-(t*k+1)),by change x-(t*k+1)<s; omega,?_⟩
      rw [leaf_weight_ext k t u f hz]
      omega
  ei e g he hg hh := by
    cases e with
    | old e =>
      rw [old_weight_ext] at hh
      cases g with
      | old g =>
        rw [old_weight_ext] at hh
        have h := hf.ei e g he hg hh
        rw [h]
      | leaf i =>
        rw [leaf_weight_ext k t u f hz] at hh
        have h := (hf.eb e he).2
        omega
    | leaf i =>
      rw [leaf_weight_ext k t u f hz] at hh
      cases g with
      | old g =>
        rw [old_weight_ext] at hh
        have h := (hf.eb g hg).2
        omega
      | leaf j =>
        rw [leaf_weight_ext k t u f hz] at hh
        have h : i=j := by omega
        rw [h]

/-- The paper's leaf-attachment corollary, in the same coordinate graph. -/
theorem zero_rotatable_spider_attach_leaves (k t s : Nat) (hk : 1≤k) (ht : 1≤t)
    (u : BasicVertex) (hu : validBasicVertex k t u) :
    ∃ f : ExtendedVertex → Nat, GracefulExtended k t s u f ∧ f (.old u)=0 := by
  obtain ⟨f,hf,hz⟩ := equal_legged_spider_zero_rotatable k t hk ht u hu
  exact ⟨extendLabel k t f,graceful_extend hf hz,hz⟩

#print axioms zero_rotatable_spider_attach_leaves
end SpiderFormal

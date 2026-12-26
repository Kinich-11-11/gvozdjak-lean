module

public import SpiderFormal
public import Rank

@[expose] public section


namespace SpiderFormal
open SpiderArithmetic

theorem gap_compat (x y : Nat) : SpiderArithmetic.gap x y = Gvozdjak.gap x y := by
  unfold SpiderArithmetic.gap Gvozdjak.gap
  omega

/-- Convert the common graceful-function certificate to an edge-count
    path certificate, including exact positive edge differences. -/
def ofGracefulF (m : Nat) (f : Nat → Nat)
    (hf : GvozRank.GracefulF (m+1) f) : PathCertificate m where
  label := f
  label_bound i hi := by have h := hf.vertices.bound i (by omega); omega
  label_inj i j hi hj h := hf.vertices.inj i j (by omega) (by omega) h
  label_surj x hx := by
    obtain ⟨i,hi,he⟩ := hf.vertices.surj x (by omega)
    exact ⟨i,by omega,he⟩
  edge_bound i hi := by
    have h := hf.edges.bound i (by omega)
    have hp := hf.edge_pos i (by omega)
    rw [gap_compat]
    omega
  edge_inj i j hi hj he := by
    apply hf.edges.inj i j (by omega) (by omega)
    rw [gap_compat, gap_compat] at he
    rw [he]
  edge_surj d hd hdm := by
    obtain ⟨i,hi,he⟩ := hf.edges.surj (d-1) (by omega)
    have hp := hf.edge_pos i hi
    exact ⟨i,by omega,by rw [gap_compat]; omega⟩

/-- Conventional vertex set for a spider: a single center and k legs
    whose vertex positions j = 0,...,t-1 are distances j+1 from center. -/
inductive BasicVertex where
  | center
  | leg (i j : Nat)
  deriving DecidableEq

/-- The edge (i,j) leads to position j in leg i. -/
abbrev BasicEdge := Nat × Nat

def validBasicVertex (k t : Nat) : BasicVertex → Prop
  | .center => True
  | .leg i j => i<k ∧ j<t

def validBasicEdge (k t : Nat) (e : BasicEdge) : Prop := e.1<k ∧ e.2<t

def basicEndpoints (e : BasicEdge) : BasicVertex × BasicVertex :=
  (if e.2=0 then .center else .leg e.1 (e.2-1), .leg e.1 e.2)

def basicWeight (f : BasicVertex → Nat) (e : BasicEdge) : Nat :=
  gap (f (basicEndpoints e).1) (f (basicEndpoints e).2)

structure GracefulSpider (k t : Nat) (f : BasicVertex → Nat) : Prop where
  vb : ∀ v, validBasicVertex k t v → f v ≤ t*k
  vs : ∀ x, x≤t*k → ∃ v, validBasicVertex k t v ∧ f v=x
  vi : ∀ u v, validBasicVertex k t u → validBasicVertex k t v → f u=f v → u=v
  eb : ∀ e, validBasicEdge k t e → 0<basicWeight f e ∧ basicWeight f e≤t*k
  es : ∀ w, 0<w → w≤t*k → ∃ e, validBasicEdge k t e ∧ basicWeight f e=w
  ei : ∀ e g, validBasicEdge k t e → validBasicEdge k t g →
    basicWeight f e=basicWeight f g → e=g

/-- Complementation preserves absolute edge differences. -/
theorem complement_gap {M x y : Nat} (hx : x≤M) (hy : y≤M) :
    gap (M-x) (M-y)=gap x y := by unfold gap; omega

theorem endpoint_valid {k t : Nat} {e : BasicEdge} (he : validBasicEdge k t e) :
    validBasicVertex k t (basicEndpoints e).1 ∧ validBasicVertex k t (basicEndpoints e).2 := by
  rcases e with ⟨i,j⟩
  simp only [validBasicEdge] at he
  by_cases h : j=0
  · simp [basicEndpoints,validBasicVertex,h]
    exact ⟨he.1, by omega⟩
  · simp [basicEndpoints,validBasicVertex,h]
    omega

theorem weight_complement {k t : Nat} {f : BasicVertex → Nat} (h : GracefulSpider k t f)
    {e : BasicEdge} (he : validBasicEdge k t e) :
    basicWeight (fun v => t*k-f v) e = basicWeight f e := by
  unfold basicWeight
  exact complement_gap (h.vb _ (endpoint_valid he).1) (h.vb _ (endpoint_valid he).2)

theorem graceful_complement {k t : Nat} {f : BasicVertex → Nat} (h : GracefulSpider k t f) :
    GracefulSpider k t (fun v => t*k-f v) where
  vb v hv := by omega
  vs x hx := by
    obtain ⟨v,hv,he⟩ := h.vs (t*k-x) (by omega)
    exact ⟨v,hv,by omega⟩
  vi u v hu hv hh := h.vi u v hu hv (by
    have ha := h.vb u hu
    have hb := h.vb v hv
    omega)
  eb e he := by rw [weight_complement h he]; exact h.eb e he
  es w hw hwb := by
    obtain ⟨e,he,hh⟩ := h.es w hw hwb
    exact ⟨e,he,by rw [weight_complement h he,hh]⟩
  ei e g he hg hh := by
    rw [weight_complement h he,weight_complement h hg] at hh
    exact h.ei e g he hg hh

end SpiderFormal

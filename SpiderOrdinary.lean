module

public import SpiderSpec
public import SpiderOuter
public import RankOrdinary

@[expose] public section


namespace SpiderFormal
open SpiderArithmetic

/-- The canonical isomorphism to the spine representation for k=z+2. -/
def toVertex (t : Nat) : BasicVertex → Vertex
  | .center => .spine t
  | .leg i j => if i=0 then .spine (t-1-j)
    else if i=1 then .spine (t+1+j) else .extra (i-2) j

def fromVertex (t : Nat) : Vertex → BasicVertex
  | .spine j => if j<t then .leg 0 (t-1-j)
    else if j=t then .center else .leg 1 (j-t-1)
  | .extra i j => .leg (i+2) j

theorem to_vertex_valid {t z : Nat} {v : BasicVertex} (hv : validBasicVertex (z+2) t v) :
    validVertex t z (toVertex t v) := by
  cases v with
  | center => simp [toVertex,validVertex]; omega
  | leg i j =>
    simp only [validBasicVertex] at hv
    unfold toVertex
    by_cases hi : i=0
    · simp [hi,validVertex]; omega
    · by_cases h₁ : i=1
      · simp [hi,h₁,validVertex]; omega
      · simp [hi,h₁,validVertex]; omega

theorem from_vertex_valid {t z : Nat} {v : Vertex} (hv : validVertex t z v) :
    validBasicVertex (z+2) t (fromVertex t v) := by
  cases v with
  | spine j =>
    unfold fromVertex
    by_cases hj : j<t
    · simp [hj,validBasicVertex]; omega
    · by_cases h₁ : j=t
      · simp [hj,h₁,validBasicVertex]
      · simp [hj,h₁,validBasicVertex]; simp only [validVertex] at hv; omega
  | extra i j => simp only [fromVertex,validBasicVertex,validVertex] at *; omega

theorem from_to_vertex {t z : Nat} {v : BasicVertex}
    (hv : validBasicVertex (z+2) t v) : fromVertex t (toVertex t v)=v := by
  cases v with
  | center => simp [toVertex,fromVertex]
  | leg i j =>
    simp only [validBasicVertex] at hv
    by_cases hi : i=0
    · subst i
      simp [toVertex,fromVertex,show t-1-j<t by omega,show t-1-(t-1-j)=j by omega]
    · by_cases h₁ : i=1
      · subst i
        simp [toVertex,fromVertex,show ¬t+1+j<t by omega,
          show ¬t+1+j=t by omega,show t+1+j-t-1=j by omega]
      · simp [toVertex,fromVertex,hi,h₁,show i-2+2=i by omega]

theorem to_from_vertex {t z : Nat} {v : Vertex}
    (hv : validVertex t z v) : toVertex t (fromVertex t v)=v := by
  cases v with
  | spine j =>
    simp only [validVertex] at hv
    by_cases hj : j<t
    · simp [toVertex,fromVertex,hj,show t-1-(t-1-j)=j by omega]
    · by_cases h₁ : j=t
      · simp [toVertex,fromVertex,hj,h₁]
      · simp [toVertex,fromVertex,hj,h₁,show t+1+(j-t-1)=j by omega]
  | extra i j => simp [toVertex,fromVertex,show ¬i+2=0 by omega,show ¬i+2=1 by omega]

def toEdge (t : Nat) (e : BasicEdge) : Edge :=
  if e.1=0 then .spine (t-1-e.2)
  else if e.1=1 then .spine (t+e.2)
  else if e.2=0 then .root (e.1-2)
  else .inner (e.1-2) (e.2-1)

def fromEdge (t : Nat) : Edge → BasicEdge
  | .spine j => if j<t then (0,t-1-j) else (1,j-t)
  | .root i => (i+2,0)
  | .inner i j => (i+2,j+1)

theorem to_edge_valid {t z : Nat} {e : BasicEdge} (he : validBasicEdge (z+2) t e) :
    validEdge t z (toEdge t e) := by
  rcases e with ⟨i,j⟩
  simp only [validBasicEdge] at he
  unfold toEdge
  simp only
  by_cases hi : i=0
  · simp [hi,validEdge]; omega
  · by_cases h₁ : i=1
    · simp [hi,h₁,validEdge]; omega
    · by_cases hj : j=0
      · simp [hi,h₁,hj,validEdge]; omega
      · simp [hi,h₁,hj,validEdge]; omega

theorem from_edge_valid {t z : Nat} (ht : 0<t) {e : Edge} (he : validEdge t z e) :
    validBasicEdge (z+2) t (fromEdge t e) := by
  cases e with
  | spine j =>
    simp only [validEdge] at he
    by_cases hj : j<t
    · simp [fromEdge,hj,validBasicEdge]; omega
    · simp [fromEdge,hj,validBasicEdge]; omega
  | root i => simp [fromEdge,validBasicEdge,validEdge] at *; omega
  | inner i j => simp [fromEdge,validBasicEdge,validEdge] at *; omega

theorem from_to_edge {t z : Nat} {e : BasicEdge} (he : validBasicEdge (z+2) t e) :
    fromEdge t (toEdge t e)=e := by
  rcases e with ⟨i,j⟩
  simp only [validBasicEdge] at he
  by_cases hi : i=0
  · subst i
    simp [toEdge,fromEdge,show t-1-j<t by omega,show t-1-(t-1-j)=j by omega]
  · by_cases h₁ : i=1
    · subst i
      simp [toEdge,fromEdge,show ¬ t+j<t by omega,show t+j-t=j by omega]
    · by_cases hj : j=0
      · subst j
        simp [toEdge,fromEdge,hi,h₁,show i-2+2=i by omega]
      · simp [toEdge,fromEdge,hi,h₁,hj,show i-2+2=i by omega,show j-1+1=j by omega]

theorem to_from_edge {t z : Nat} {e : Edge} (he : validEdge t z e) :
    toEdge t (fromEdge t e)=e := by
  cases e with
  | spine j =>
    simp only [validEdge] at he
    by_cases hj : j<t
    · simp [toEdge,fromEdge,hj,show t-1-(t-1-j)=j by omega]
    · simp [toEdge,fromEdge,hj,show t+(j-t)=j by omega]
  | root i => simp [toEdge,fromEdge,show ¬i+2=0 by omega,show ¬i+2=1 by omega]
  | inner i j => simp [toEdge,fromEdge,show ¬i+2=0 by omega,show ¬i+2=1 by omega]

/-- Actual edge incidences in the two vertex models agree, except that
    the left spine is traversed in the opposite direction. -/
theorem endpoint_compat {t z : Nat} {e : BasicEdge}
    (he : validBasicEdge (z+2) t e) :
    let (u,v) := basicEndpoints e
    let (a,b) := endpoints t (toEdge t e)
    (toVertex t u=a ∧ toVertex t v=b) ∨ (toVertex t u=b ∧ toVertex t v=a) := by
  rcases e with ⟨i,j⟩
  simp only [validBasicEdge] at he
  by_cases hi : i=0
  · subst i
    by_cases hj : j=0
    · subst j
      simp [basicEndpoints,toVertex,toEdge,endpoints]
      omega
    · simp [basicEndpoints,toVertex,toEdge,endpoints,hj,
        show t-1-(j-1)=t-1-j+1 by omega]
  · by_cases h₁ : i=1
    · subst i
      by_cases hj : j=0
      · subst j
        simp [basicEndpoints,toVertex,toEdge,endpoints]
      · simp [basicEndpoints,toVertex,toEdge,endpoints,hj,
          show t+1+(j-1)=t+j by omega,
          show t+1+j=t+j+1 by omega]
    · by_cases hj : j=0
      · subst j
        simp [basicEndpoints,toVertex,toEdge,endpoints,hi,h₁]
      · simp [basicEndpoints,toVertex,toEdge,endpoints,hi,h₁,hj,
          show j-1+1=j by omega]

theorem weight_compat {t z p : Nat} (H : PathCertificate (2*t)) (F : PathCertificate (t-1))
    {e : BasicEdge} (he : validBasicEdge (z+2) t e) :
    basicWeight (fun v => label H F p z (toVertex t v)) e =
      weight H F p z (toEdge t e) := by
  obtain hh := endpoint_compat he
  unfold basicWeight weight
  rcases h : basicEndpoints e with ⟨u,v⟩
  rcases h' : endpoints t (toEdge t e) with ⟨a,b⟩
  rw [h,h'] at hh
  dsimp at hh ⊢
  rcases hh with hh|hh
  · rw [hh.1,hh.2]
  · rw [hh.1,hh.2,gap_symm]

theorem ordinary_conditional {t z p a : Nat}
    (H : PathCertificate (2*t)) (F : PathCertificate (t-1))
    (hcut : alphaCut H p) (hp : p≤2*t+1) (ha : a<p) (hta : a<t)
    (hH : H.label t=p-1-a) (hF : F.label 0=a) :
    GracefulSpider (z+2) t (fun v => label H F p z (toVertex t v)) := by
  have ht : 0<t := by omega
  have hmul : t*(z+2)=2*t+t*z := by
    rw [Nat.mul_add, Nat.mul_comm t 2, Nat.add_comm]
  obtain ⟨vb,vs,vi,eb,es,ei⟩ := conditional_graceful_spider H F hcut hp ha hta hH hF
  constructor
  · intro v hv
    rw [hmul]
    exact vb _ (to_vertex_valid hv)
  · intro x hx
    rw [hmul] at hx
    obtain ⟨v,hv,h⟩ := vs x hx
    exact ⟨fromVertex t v, from_vertex_valid hv, by rw [to_from_vertex hv,h]⟩
  · intro u v hu hv he
    have h := vi _ _ (to_vertex_valid hu) (to_vertex_valid hv) he
    rw [←from_to_vertex hu, ←from_to_vertex hv, h]
  · intro e he
    rw [weight_compat H F he,hmul]
    exact eb _ (to_edge_valid he)
  · intro w hw hwb
    rw [hmul] at hwb
    obtain ⟨e,he,h⟩ := es w hw hwb
    refine ⟨fromEdge t e,from_edge_valid ht he,?_⟩
    rw [weight_compat H F (from_edge_valid ht he),to_from_edge he,h]
  · intro e g he hg hh
    rw [weight_compat H F he,weight_compat H F hg] at hh
    have h := ei _ _ (to_edge_valid he) (to_edge_valid hg) hh
    rw [←from_to_edge he,←from_to_edge hg,h]

/-- The leg transposition taking an arbitrary requested leg to leg 0. -/
def legSwap (a i : Nat) : Nat :=
  if i=a then 0 else if i=0 then a else i

theorem leg_swap_range {k a i : Nat} (ha : a<k) (hi : i<k) : legSwap a i<k := by
  unfold legSwap
  split
  · omega
  · split <;> omega

theorem leg_swap_inv (a i : Nat) : legSwap a (legSwap a i)=i := by
  by_cases hi : i=a
  · subst i
    by_cases h : a=0
    · subst a; simp [legSwap]
    · simp [legSwap,h,show ¬0=a by omega]
  · by_cases h₀ : i=0
    · subst i; simp [legSwap,hi]
    · simp [legSwap,hi,h₀]

def swapVertex (a : Nat) : BasicVertex → BasicVertex
  | .center => .center
  | .leg i j => .leg (legSwap a i) j

def swapEdge (a : Nat) (e : BasicEdge) : BasicEdge := (legSwap a e.1,e.2)

theorem swap_vertex_range {k t a : Nat} (ha : a<k)
    {v : BasicVertex} (hv : validBasicVertex k t v) :
    validBasicVertex k t (swapVertex a v) := by
  cases v with
  | center => trivial
  | leg i j => exact ⟨leg_swap_range ha hv.1,hv.2⟩

theorem swap_vertex_inv (a : Nat) (v : BasicVertex) :
    swapVertex a (swapVertex a v)=v := by
  cases v <;> simp [swapVertex,leg_swap_inv]

theorem swap_edge_range {k t a : Nat} (ha : a<k)
    {e : BasicEdge} (he : validBasicEdge k t e) :
    validBasicEdge k t (swapEdge a e) := ⟨leg_swap_range ha he.1,he.2⟩

theorem swap_edge_inv (a : Nat) (e : BasicEdge) :
    swapEdge a (swapEdge a e)=e := by
  rcases e with ⟨i,j⟩
  simp [swapEdge,leg_swap_inv]

theorem swap_weight (a : Nat) (f : BasicVertex → Nat) (e : BasicEdge) :
    basicWeight (fun v => f (swapVertex a v)) e = basicWeight f (swapEdge a e) := by
  rcases e with ⟨i,j⟩
  by_cases h : j=0
  · simp [basicWeight,basicEndpoints,swapVertex,swapEdge,h]
  · simp [basicWeight,basicEndpoints,swapVertex,swapEdge,h]

theorem graceful_swap {k t a : Nat} {f : BasicVertex → Nat}
    (h : GracefulSpider k t f) (ha : a<k) :
    GracefulSpider k t (fun v => f (swapVertex a v)) where
  vb v hv := h.vb _ (swap_vertex_range ha hv)
  vs x hx := by
    obtain ⟨v,hv,hh⟩ := h.vs x hx
    exact ⟨swapVertex a v,swap_vertex_range ha hv,by rw [swap_vertex_inv,hh]⟩
  vi u v hu hv hh := by
    have he := h.vi _ _ (swap_vertex_range ha hu) (swap_vertex_range ha hv) hh
    rw [←swap_vertex_inv a u,←swap_vertex_inv a v,he]
  eb e he := by rw [swap_weight]; exact h.eb _ (swap_edge_range ha he)
  es w hw hwb := by
    obtain ⟨e,he,hh⟩ := h.es w hw hwb
    exact ⟨swapEdge a e,swap_edge_range ha he,by rw [swap_weight,swap_edge_inv,hh]⟩
  ei e g he hg hh := by
    rw [swap_weight,swap_weight] at hh
    have h' := h.ei _ _ (swap_edge_range ha he) (swap_edge_range ha hg) hh
    rw [←swap_edge_inv a e,←swap_edge_inv a g,h']

/-- An arbitrary noncentral vertex of leg 0 can be assigned zero, for
    any number z of further legs added to the two-leg spine. -/
theorem zero_first_leg (t z j : Nat) (hj : j<t) :
    ∃ f : BasicVertex → Nat, GracefulSpider (z+2) t f ∧ f (.leg 0 j)=0 := by
  have ht : 0<t := by omega
  let h := t-1-j
  have hh : h<t := by dsimp [h]; omega
  obtain ⟨f,p,gf,hp,hpb,hc,hs,he,hcut⟩ := GvozRank.spider_outer_low t h hh
  let a := p-1-f t
  have ha : a<p := by dsimp [a]; omega
  have hta : a<t := hs
  obtain ⟨g,gg,hg⟩ := GvozRank.ordinary_first_fun t a hta
  let H := ofGracefulF (2*t) f gf
  have gg' : GvozRank.GracefulF (t-1+1) g := by
    rw [show t-1+1=t by omega]
    exact gg
  let F := ofGracefulF (t-1) g gg'
  have hH : H.label t = p-1-a := by
    change f t = p-1-a
    dsimp [a]
    omega
  have hF : F.label 0=a := hg
  have hcut' : alphaCut H p := hcut
  let L := fun v => label H F p z (toVertex t v)
  have hL : GracefulSpider (z+2) t L :=
    ordinary_conditional H F hcut' hpb ha hta hH hF
  have heq : L (.leg 0 j)=label H F p z (.spine h) := by simp [L,toVertex,h]
  rcases he with hzero|hmax
  · exact ⟨L,hL,heq.trans (retain_zero H F hp hzero)⟩
  · have hpp : p≤2*t := by
      have hq := hcut t (by omega)
      have hb := gf.vertices.bound (t+1) (by omega)
      have hb' := gf.vertices.bound t (by omega)
      omega
    refine ⟨fun v => t*(z+2)-L v, graceful_complement hL,?_⟩
    change t*(z+2)-L (.leg 0 j)=0
    rw [heq,retain_max H F hpp hmax,Nat.mul_add,Nat.mul_comm t 2]
    omega

/-- All noncentral vertices of all regular spiders with at least two
    legs are 0-rotatable. The outer and one-leg path existence theorems
    have been supplied by the independent rank constructions. -/
theorem zero_noncenter {k t i j : Nat} (hk : 2≤k) (hi : i<k) (hj : j<t) :
    ∃ f : BasicVertex→Nat, GracefulSpider k t f ∧ f (.leg i j)=0 := by
  let z := k-2
  obtain ⟨f,hf,h⟩ := zero_first_leg t z j hj
  have hk' : z+2=k := by dsimp [z]; omega
  rw [hk'] at hf
  refine ⟨fun v => f (swapVertex i v), graceful_swap hf hi,?_⟩
  simp [swapVertex,legSwap,h]

end SpiderFormal
#print axioms SpiderFormal.ordinary_conditional

#print axioms SpiderFormal.zero_first_leg
#print axioms SpiderFormal.zero_noncenter

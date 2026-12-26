module

public import SpiderSpec
public import PathZero

@[expose] public section


namespace SpiderFormal
open GvozRank

/-- Index along a one-legged spider viewed as a path. -/
def oneIndex : BasicVertex → Nat
  | .center => 0
  | .leg _ j => j+1

theorem one_index_bound {t : Nat} {v : BasicVertex} (hv : validBasicVertex 1 t v) :
    oneIndex v≤t := by
  cases v with
  | center => simp [oneIndex]
  | leg i j => simp only [validBasicVertex] at hv; simp [oneIndex]; omega

theorem one_index_inj {t : Nat} {u v : BasicVertex}
    (hu : validBasicVertex 1 t u) (hv : validBasicVertex 1 t v)
    (he : oneIndex u=oneIndex v) : u=v := by
  cases u <;> cases v <;> simp [oneIndex,validBasicVertex] at *
  all_goals omega

theorem one_index_surj {t j : Nat} (hj : j≤t) :
    ∃ v : BasicVertex, validBasicVertex 1 t v ∧ oneIndex v=j := by
  by_cases h : j=0
  · exact ⟨.center,by simp [validBasicVertex],by simp [oneIndex,h]⟩
  · refine ⟨.leg 0 (j-1),?_,?_⟩
    · simp [validBasicVertex]; omega
    · simp [oneIndex]; omega

theorem one_weight (f : Nat → Nat) (e : BasicEdge) :
    basicWeight (fun v => f (oneIndex v)) e =
      Gvozdjak.gap (f e.2) (f (e.2+1)) := by
  rcases e with ⟨i,j⟩
  by_cases h : j=0
  · subst j
    simp [basicWeight,basicEndpoints,oneIndex,gap_compat]
  · simp [basicWeight,basicEndpoints,oneIndex,gap_compat,h,show j-1+1=j by omega]

theorem one_graceful {t : Nat} {f : Nat → Nat} (hf : GracefulF (t+1) f) :
    GracefulSpider 1 t (fun v => f (oneIndex v)) := by
  constructor
  · intro v hv
    have h := hf.vertices.bound (oneIndex v) (by have h:=one_index_bound hv; omega)
    simp; omega
  · intro x hx
    obtain ⟨j,hj,he⟩ := hf.vertices.surj x (by simp at hx; omega)
    obtain ⟨v,hv,h⟩ := one_index_surj (show j≤t by omega)
    exact ⟨v,hv,by rw [h,he]⟩
  · intro u v hu hv he
    apply one_index_inj hu hv
    exact hf.vertices.inj _ _ (by have h:=one_index_bound hu; omega) (by have h:=one_index_bound hv; omega) he
  · intro e he
    rw [one_weight]
    have hb := hf.edges.bound e.2 (by unfold validBasicEdge at he; omega)
    have hp := hf.edge_pos e.2 (by unfold validBasicEdge at he; omega)
    simp
    constructor
    · exact hp
    · change Gvozdjak.gap (f e.2) (f (e.2+1))-1<t+1-1 at hb
      omega
  · intro w hw hwb
    obtain ⟨j,hj,he⟩ := hf.edges.surj (w-1) (by simp at hwb; omega)
    have hp := hf.edge_pos j hj
    refine ⟨(0,j),by simp [validBasicEdge]; omega,?_⟩
    rw [one_weight]
    change Gvozdjak.gap (f j) (f (j+1))-1=w-1 at he
    simp
    omega
  · intro e g he hg heq
    rw [one_weight,one_weight] at heq
    have hj := hf.edges.inj e.2 g.2 (by unfold validBasicEdge at he; omega)
      (by unfold validBasicEdge at hg; omega) (by rw [heq])
    rcases e with ⟨i,j⟩
    rcases g with ⟨i',j'⟩
    simp only [validBasicEdge] at he hg
    simp only at hj
    have hi : i=i' := by omega
    subst i'
    subst j'
    rfl

theorem spider_one_zero (t : Nat) (ht : 0<t) (v : BasicVertex)
    (hv : validBasicVertex 1 t v) : ∃ f, GracefulSpider 1 t f ∧ f v=0 := by
  obtain ⟨f,hf,hz⟩ := path_zero_rotatable t (oneIndex v) (one_index_bound hv)
  exact ⟨_,one_graceful hf,hz⟩

#print axioms spider_one_zero
end SpiderFormal

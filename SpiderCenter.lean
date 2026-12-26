module

public import SpiderSpec
public import SpiderFormal
public import RankOrdinary

@[expose] public section

set_option autoImplicit false
namespace SpiderCenter
open SpiderArithmetic

/-- In the center-zero case all noncentral vertices use the inserted
    blocks, with lower bound 1. The root in each copy has rank zero. -/
def legLabel {t : Nat} (F : SpiderFormal.PathCertificate (t-1))
    (k i j : Nat) : Nat :=
  newLabel 1 t (vertexBlock k i (SpiderFormal.oddDepth j)) (F.label j)

theorem leg_label_range {k t i j : Nat} (F : SpiderFormal.PathCertificate (t-1))
    (hi : i<k) (hj : j<t) :
    1≤legLabel F k i j ∧ legLabel F k i j≤k*t := by
  have hg : F.label j<t := by have h:=F.label_bound j (by omega); omega
  have h := newLabel_range (p:=1) (vertexBlock_range hi (SpiderFormal.oddDepth j)) hg
  unfold legLabel
  rw [Nat.mul_comm k t]
  omega

theorem leg_label_surj {k t x : Nat} (F : SpiderFormal.PathCertificate (t-1))
    (ht : 0<t) (hx : 1≤x) (hu : x≤k*t) :
    ∃ i j, i<k ∧ j<t ∧ legLabel F k i j=x := by
  rw [Nat.mul_comm k t] at hu
  obtain ⟨b,g,hb,hg,he⟩ := newLabel_surj (p:=1) ht hx (by omega : x<1+t*k)
  obtain ⟨j,hj,hF⟩ := F.label_surj g (by omega)
  refine ⟨vertexBlock k b (SpiderFormal.oddDepth j),j,
    vertexBlock_range hb _,by omega,?_⟩
  unfold legLabel
  rw [vertexBlock_involution hb,hF,he]

theorem leg_label_inj {k t i j i' j' : Nat} (F : SpiderFormal.PathCertificate (t-1))
    (hi : i<k) (hj : j<t) (hi' : i'<k) (hj' : j'<t)
    (he : legLabel F k i j=legLabel F k i' j') : i=i' ∧ j=j' := by
  have hg : F.label j<t := by have h:=F.label_bound j (by omega); omega
  have hg' : F.label j'<t := by have h:=F.label_bound j' (by omega); omega
  unfold legLabel at he
  obtain ⟨hb,h⟩ := newLabel_injective (show 0<t by omega) hg hg' he
  have je : j=j' := F.label_inj j j' (by omega) (by omega) h
  subst j'
  have he := congrArg (fun v => vertexBlock k v (SpiderFormal.oddDepth j)) hb
  change vertexBlock k (vertexBlock k i (SpiderFormal.oddDepth j)) (SpiderFormal.oddDepth j) = vertexBlock k (vertexBlock k i' (SpiderFormal.oddDepth j)) (SpiderFormal.oddDepth j) at he
  rw [vertexBlock_involution hi,vertexBlock_involution hi'] at he
  exact ⟨he,rfl⟩

/-- All edges are identified by the new vertex farther from the center. -/
def legWeight {t : Nat} (F : SpiderFormal.PathCertificate (t-1))
    (k i j : Nat) : Nat :=
  gap (legLabel F k i j) (if j=0 then 0 else legLabel F k i (j-1))

noncomputable def edgeCoord {t : Nat} (F : SpiderFormal.PathCertificate (t-1))
    (i j : Nat) : EdgeIndex :=
  if j=0 then .root i else .internal i (SpiderFormal.pathGap F (j-1))

theorem edge_coord_valid {k t i j : Nat} (F : SpiderFormal.PathCertificate (t-1))
    (hi : i<k) (hj : j<t) : validEdge 0 t k (edgeCoord F i j) := by
  unfold edgeCoord
  split
  · exact hi
  · have h := F.edge_bound (j-1) (by omega)
    exact ⟨hi,h.1,by unfold SpiderFormal.pathGap; omega⟩

theorem edge_coord_surj {k t : Nat} (F : SpiderFormal.PathCertificate (t-1))
    (ht : 0<t) {e : EdgeIndex} (he : validEdge 0 t k e) :
    ∃ i j, i<k ∧ j<t ∧ edgeCoord F i j=e := by
  cases e with
  | old d => simp [validEdge] at he; omega
  | root i => exact ⟨i,0,he,ht,by simp [edgeCoord]⟩
  | internal i d =>
    simp only [validEdge] at he
    obtain ⟨j,hj,hgap⟩ := F.edge_surj d he.2.1 (by omega)
    refine ⟨i,j+1,he.1,by omega,?_⟩
    simp [edgeCoord,SpiderFormal.pathGap,hgap]

theorem edge_coord_inj {k t i j i' j' : Nat} (F : SpiderFormal.PathCertificate (t-1))
    (hi : i<k) (hj : j<t) (hi' : i'<k) (hj' : j'<t)
    (he : edgeCoord F i j=edgeCoord F i' j') : i=i' ∧ j=j' := by
  unfold edgeCoord at he
  by_cases hz : j=0 <;> by_cases hz' : j'=0 <;> simp [hz,hz'] at he
  · exact ⟨he,by omega⟩
  · obtain ⟨hi,hd⟩ := he
    have he' : j-1=j'-1 := F.edge_inj _ _ (by omega) (by omega) hd
    exact ⟨hi,by omega⟩

theorem leg_weight_eq {k t i j : Nat} (F : SpiderFormal.PathCertificate (t-1))
    (ht : 0<t) (hz : F.label 0=0) (hi : i<k) (hj : j<t) :
    legWeight F k i j =
      edgeValue 1 t k 0 (SpiderFormal.evenLabel F) (SpiderFormal.oddLabel F) (edgeCoord F i j) := by
  by_cases h : j=0
  · subst j
    simp [legWeight,legLabel,edgeCoord,edgeValue,SpiderFormal.oddDepth,vertexBlock,hz]
  · rw [edgeCoord,if_neg h]
    unfold legWeight
    rw [if_neg h]
    let l := j-1
    have hl : j=l+1 := by dsimp [l]; omega
    have hlt : l<t-1 := by omega
    obtain ⟨hd,hdt⟩ := F.edge_bound l hlt
    have hdt' : SpiderFormal.pathGap F l < t := by unfold SpiderFormal.pathGap; omega
    have hd' : 0 < SpiderFormal.pathGap F l := hd
    obtain ⟨hpos,hdiff⟩ := SpiderFormal.legPosition_spec F hd' hdt'
    have hposj : SpiderFormal.legPosition F (SpiderFormal.pathGap F l) = l :=
      F.edge_inj _ _ hpos hlt hdiff
    change gap (legLabel F k i j) (legLabel F k i l) =
      indexedInternalWeight 1 t k (SpiderFormal.evenLabel F) (SpiderFormal.oddLabel F) i (SpiderFormal.pathGap F l)
    rw [hl,gap_symm]
    unfold legLabel indexedInternalWeight SpiderFormal.evenLabel SpiderFormal.oddLabel actualWeight
    dsimp
    rw [hposj]
    by_cases hpar : l%2=0
    · have h₀ : ¬l%2=1 := by omega
      have h₁ : (l+1)%2=1 := by omega
      simp [SpiderFormal.oddDepth,h₀,h₁,hpar,vertexBlock]
    · have h₀ : l%2=1 := by omega
      have h₁ : ¬(l+1)%2=1 := by omega
      simp [SpiderFormal.oddDepth,h₀,h₁,hpar,vertexBlock,gap_symm]

theorem leg_weight_range {k t i j : Nat} (F : SpiderFormal.PathCertificate (t-1))
    (ht : 0<t) (hz : F.label 0=0) (hi : i<k) (hj : j<t) :
    1≤legWeight F k i j ∧ legWeight F k i j≤k*t := by
  rw [leg_weight_eq F ht hz hi hj,Nat.mul_comm k t]
  have h := edge_value_range (b:=0) (a:=0) (p:=1) (SpiderFormal.leg_data F)
    (by decide : 0<1) ht (edge_coord_valid F hi hj)
  simp at h
  exact ⟨by omega, h.2⟩

theorem leg_weight_surj {k t x : Nat} (F : SpiderFormal.PathCertificate (t-1))
    (ht : 0<t) (hz : F.label 0=0) (hx : 1≤x) (hu : x≤k*t) :
    ∃ i j, i<k ∧ j<t ∧ legWeight F k i j=x := by
  rw [Nat.mul_comm k t] at hu
  obtain ⟨e,he,hw⟩ := edge_value_surj (b:=0) (a:=0) (p:=1) (SpiderFormal.leg_data F)
    (by decide : 0<1) ht hx (by omega : x≤0+t*k)
  obtain ⟨i,j,hi,hj,hcoord⟩ := edge_coord_surj F ht he
  exact ⟨i,j,hi,hj,by rw [leg_weight_eq F ht hz hi hj,hcoord,hw]⟩

theorem leg_weight_inj {k t i j i' j' : Nat} (F : SpiderFormal.PathCertificate (t-1))
    (ht : 0<t) (hz : F.label 0=0)
    (hi : i<k) (hj : j<t) (hi' : i'<k) (hj' : j'<t)
    (he : legWeight F k i j=legWeight F k i' j') : i=i' ∧ j=j' := by
  rw [leg_weight_eq F ht hz hi hj,leg_weight_eq F ht hz hi' hj'] at he
  exact edge_coord_inj F hi hj hi' hj'
    (edge_value_injective (SpiderFormal.leg_data F) (by decide : 0<1) ht
      (edge_coord_valid F hi hj) (edge_coord_valid F hi' hj') he)

#print axioms leg_label_range
#print axioms leg_label_surj
#print axioms leg_label_inj
#print axioms leg_weight_range
#print axioms leg_weight_surj
#print axioms leg_weight_inj
end SpiderCenter

namespace SpiderCenter
open SpiderFormal SpiderArithmetic

def centered {t : Nat} (F : PathCertificate (t-1)) (k : Nat) :
    BasicVertex → Nat
  | .center => 0
  | .leg i j => legLabel F k i j

theorem centered_weight_eq {t k i j : Nat} (F : PathCertificate (t-1)) :
    basicWeight (centered F k) (i,j) = legWeight F k i j := by
  unfold basicWeight basicEndpoints legWeight
  dsimp
  by_cases h : j=0
  · simp [h,centered,gap_symm]
  · simp [h,centered,gap_symm]

/-- The center of every positive-length equal-legged spider can receive zero. -/
theorem spider_center_zero (k t : Nat) (ht : 0<t) :
    ∃ f : BasicVertex → Nat, GracefulSpider k t f ∧ f .center=0 := by
  obtain ⟨g,hg,hz⟩ := GvozRank.ordinary_first_fun t 0 ht
  let F : PathCertificate (t-1) := ofGracefulF (t-1) g (by
    rw [show t-1+1=t by omega]; exact hg)
  have hF : F.label 0=0 := hz
  refine ⟨centered F k,?_,rfl⟩
  constructor
  · intro v hv
    cases v with
    | center => simp [centered]
    | leg i j =>
      obtain ⟨_,h⟩ := leg_label_range F hv.1 hv.2
      simpa [centered,Nat.mul_comm] using h
  · intro x hx
    by_cases h : x=0
    · exact ⟨.center,True.intro,by simp [centered,h]⟩
    · obtain ⟨i,j,hi,hj,he⟩ := leg_label_surj (k:=k) (x:=x) F ht (by omega) (by rwa [Nat.mul_comm k t])
      exact ⟨.leg i j,⟨hi,hj⟩,he⟩
  · intro u v hu hv he
    cases u with
    | center =>
      cases v with
      | center => rfl
      | leg i j =>
        have h := (leg_label_range F hv.1 hv.2).1
        simp only [centered] at he
        omega
    | leg i j =>
      cases v with
      | center =>
        have h := (leg_label_range F hu.1 hu.2).1
        simp only [centered] at he
        omega
      | leg i' j' =>
        obtain ⟨hi,hj⟩ := leg_label_inj F hu.1 hu.2 hv.1 hv.2 he
        simp [hi,hj]
  · intro e he
    rcases e with ⟨i,j⟩
    rw [centered_weight_eq F]
    have h := leg_weight_range F ht hF he.1 he.2
    exact ⟨Nat.lt_of_lt_of_le (by decide : 0 < 1) h.1, by simpa [Nat.mul_comm] using h.2⟩
  · intro w hw hw'
    obtain ⟨i,j,hi,hj,he⟩ := leg_weight_surj (k:=k) (x:=w) F ht hF hw (by rwa [Nat.mul_comm k t])
    exact ⟨(i,j),⟨hi,hj⟩,by rw [centered_weight_eq F,he]⟩
  · intro e g he hg h
    rcases e with ⟨i,j⟩
    rcases g with ⟨i',j'⟩
    rw [centered_weight_eq F,centered_weight_eq F] at h
    obtain ⟨hi,hj⟩ := leg_weight_inj F ht hF he.1 he.2 hg.1 hg.2 h
    simpa using And.intro hi hj

#print axioms spider_center_zero
end SpiderCenter

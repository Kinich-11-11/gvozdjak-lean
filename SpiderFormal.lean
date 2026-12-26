module

public import SpiderArithmetic

@[expose] public section


/-! A full conditional insertion theorem for the equal-leg spider, with
    actual endpoints and vertex and edge bijections. The hypotheses are
    explicit graceful path certificates for the outer path and one extra
    leg, together with the alpha cut and the prescribed attachment rank.
    Existence of those path certificates is the separate construction. -/
namespace SpiderFormal
open SpiderArithmetic

structure PathCertificate (m : Nat) where
  label : Nat → Nat
  label_bound : ∀ i, i ≤ m → label i ≤ m
  label_inj : ∀ i j, i ≤ m → j ≤ m → label i = label j → i = j
  label_surj : ∀ x, x ≤ m → ∃ i, i ≤ m ∧ label i = x
  edge_bound : ∀ i, i < m → 0 < gap (label i) (label (i+1)) ∧ gap (label i) (label (i+1)) ≤ m
  edge_inj : ∀ i j, i < m → j < m →
    gap (label i) (label (i+1)) = gap (label j) (label (j+1)) → i = j
  edge_surj : ∀ d, 0 < d → d ≤ m →
    ∃ i, i < m ∧ gap (label i) (label (i+1)) = d

def pathGap {m : Nat} (P : PathCertificate m) (i : Nat) : Nat :=
  gap (P.label i) (P.label (i+1))

def alphaCut {m : Nat} (P : PathCertificate m) (p : Nat) : Prop :=
  ∀ i, i < m →
    (P.label i < p ∧ p ≤ P.label (i+1)) ∨
    (P.label (i+1) < p ∧ p ≤ P.label i)

def shiftLabel (p s x : Nat) : Nat := if x < p then x else x+s

theorem shiftLabel_bound {p s b x : Nat} (hx : x ≤ b) :
    shiftLabel p s x ≤ b+s := by
  unfold shiftLabel
  split <;> omega

theorem shiftLabel_ranges (p s x : Nat) :
    shiftLabel p s x < p ∨ p+s ≤ shiftLabel p s x := by
  unfold shiftLabel
  split <;> omega

theorem shiftLabel_inj {p s x y : Nat} (he : shiftLabel p s x = shiftLabel p s y) :
    x = y := by
  unfold shiftLabel at he
  by_cases hx : x < p
  · rw [if_pos hx] at he
    split at he <;> omega
  · rw [if_neg hx] at he
    split at he <;> omega

theorem shiftLabel_surj {p s b v : Nat} (hv : v ≤ b+s)
    (h : v < p ∨ p+s ≤ v) (hp : p ≤ b+1) :
    ∃ x, x ≤ b ∧ shiftLabel p s x = v := by
  rcases h with h|h
  · exact ⟨v, by omega, by simp [shiftLabel, h]⟩
  · have h₁ : ¬ v-s < p := by omega
    refine ⟨v-s, by omega, ?_⟩
    simp [shiftLabel,h₁]
    omega

theorem shifted_edge {m p s i : Nat} (P : PathCertificate m)
    (hcut : alphaCut P p) (hi : i < m) :
    gap (shiftLabel p s (P.label i)) (shiftLabel p s (P.label (i+1))) =
    pathGap P i + s := by
  rcases hcut i hi with h|h
  · rw [shiftLabel, if_pos h.1, shiftLabel, if_neg (show ¬ P.label (i+1) < p by omega)]
    exact old_edge_shift (show P.label i ≤ P.label (i+1) by omega)
  · rw [shiftLabel, if_neg (show ¬ P.label i < p by omega), shiftLabel, if_pos h.1,
        gap_symm (P.label i+s)]
    unfold pathGap
    rw [gap_symm (P.label i)]
    exact old_edge_shift (show P.label (i+1) ≤ P.label i by omega)

-- The outer spinelike path is the union of two complete spider legs.
inductive Vertex where
  | spine (j : Nat)
  | extra (i j : Nat)
  deriving DecidableEq

inductive Edge where
  | spine (j : Nat)
  | root (i : Nat)
  | inner (i j : Nat)
  deriving DecidableEq

def validVertex (t z : Nat) : Vertex → Prop
  | .spine j => j ≤ 2*t
  | .extra i j => i < z ∧ j < t

def validEdge (t z : Nat) : Edge → Prop
  | .spine j => j < 2*t
  | .root i => i < z
  | .inner i j => i < z ∧ j+1 < t

/-- Endpoints in the actual graph. Each new leg is a path from the old
    spine midpoint to the new vertices 0,...,t-1 of that copy. -/
def endpoints (t : Nat) : Edge → Vertex × Vertex
  | .spine j => (.spine j, .spine (j+1))
  | .root i => (.spine t, .extra i 0)
  | .inner i j => (.extra i j, .extra i (j+1))

def oddDepth (j : Nat) : Bool := decide (j % 2 = 1)

def label {t : Nat} (H : PathCertificate (2*t)) (F : PathCertificate (t-1))
    (p z : Nat) : Vertex → Nat
  | .spine j => shiftLabel p (t*z) (H.label j)
  | .extra i j => newLabel p t (vertexBlock z i (oddDepth j)) (F.label j)

def weight {t : Nat} (H : PathCertificate (2*t)) (F : PathCertificate (t-1))
    (p z : Nat) (e : Edge) : Nat :=
  let (u,v) := endpoints t e
  gap (label H F p z u) (label H F p z v)

theorem label_range {t z p : Nat} (H : PathCertificate (2*t)) (F : PathCertificate (t-1))
    (hp : p ≤ 2*t+1) (ht : 0 < t) {v : Vertex} (hv : validVertex t z v) :
    label H F p z v ≤ 2*t+t*z := by
  cases v with
  | spine j =>
    exact shiftLabel_bound (H.label_bound j hv)
  | extra i j =>
    have hj : j ≤ t-1 := by simp only [validVertex] at hv; omega
    have hi : i < z := hv.1
    have hg : F.label j < t := by have hh := F.label_bound j hj; omega
    have hh := newLabel_range (p := p) (vertexBlock_range hi (oddDepth j)) hg
    change newLabel p t (vertexBlock z i (oddDepth j)) (F.label j) ≤ 2*t+t*z
    omega

theorem label_surj {t z p : Nat} (H : PathCertificate (2*t)) (F : PathCertificate (t-1))
    (hp : p ≤ 2*t+1) (ht : 0 < t) {x : Nat} (hx : x ≤ 2*t+t*z) :
    ∃ v : Vertex, validVertex t z v ∧ label H F p z v = x := by
  by_cases hr : p ≤ x ∧ x < p+t*z
  · obtain ⟨j,g,hj,hg,hh⟩ := newLabel_surj ht hr.1 hr.2
    obtain ⟨u,hu,hgu⟩ := F.label_surj g (by omega)
    let i := vertexBlock z j (oddDepth u)
    have hi : i < z := vertexBlock_range hj (oddDepth u)
    refine ⟨.extra i u, ⟨hi,by omega⟩,?_⟩
    change newLabel p t (vertexBlock z i (oddDepth u)) (F.label u) = x
    dsimp [i]
    rw [vertexBlock_involution hj, hgu, hh]
  · obtain ⟨g,hg,hh⟩ := shiftLabel_surj hx (by omega) hp
    obtain ⟨j,hj,he⟩ := H.label_surj g hg
    exact ⟨.spine j, hj, by change shiftLabel p (t*z) (H.label j) = x; rw [he,hh]⟩

theorem label_inj {t z p : Nat} (H : PathCertificate (2*t)) (F : PathCertificate (t-1))
    (ht : 0 < t) {u v : Vertex} (hu : validVertex t z u) (hv : validVertex t z v)
    (he : label H F p z u = label H F p z v) : u = v := by
  cases u with
  | spine i =>
    cases v with
    | spine j =>
      change shiftLabel p (t*z) (H.label i) = shiftLabel p (t*z) (H.label j) at he
      have h := H.label_inj i j hu hv (shiftLabel_inj he)
      rw [h]
    | extra j r =>
      simp only [validVertex] at hv
      have hg : F.label r < t := by have hh := F.label_bound r (by omega); omega
      have hh := newLabel_range (p := p) (vertexBlock_range hv.1 (oddDepth r)) hg
      have hs := shiftLabel_ranges p (t*z) (H.label i)
      change shiftLabel p (t*z) (H.label i) = newLabel p t (vertexBlock z j (oddDepth r)) (F.label r) at he
      omega
  | extra i r =>
    cases v with
    | spine j =>
      simp only [validVertex] at hu
      have hg : F.label r < t := by have hh := F.label_bound r (by omega); omega
      have hh := newLabel_range (p := p) (vertexBlock_range hu.1 (oddDepth r)) hg
      have hs := shiftLabel_ranges p (t*z) (H.label j)
      change newLabel p t (vertexBlock z i (oddDepth r)) (F.label r) = shiftLabel p (t*z) (H.label j) at he
      omega
    | extra j s =>
      simp only [validVertex] at hu hv
      have hr : F.label r < t := by have hh := F.label_bound r (by omega); omega
      have hs : F.label s < t := by have hh := F.label_bound s (by omega); omega
      change newLabel p t (vertexBlock z i (oddDepth r)) (F.label r) =
        newLabel p t (vertexBlock z j (oddDepth s)) (F.label s) at he
      obtain ⟨hb,hg⟩ := newLabel_injective ht hr hs he
      have h := F.label_inj r s (by omega) (by omega) hg
      subst s
      have hh := congrArg (fun x : Nat => vertexBlock z x (oddDepth r)) hb
      change vertexBlock z (vertexBlock z i (oddDepth r)) (oddDepth r) =
        vertexBlock z (vertexBlock z j (oddDepth r)) (oddDepth r) at hh
      rw [vertexBlock_involution hu.1, vertexBlock_involution hv.1] at hh
      rw [hh]

/-- Choose the unique original leg edge with a given positive difference. -/
noncomputable def legPosition {t : Nat} (F : PathCertificate (t-1)) (d : Nat) : Nat :=
  if h : 0 < d ∧ d ≤ t-1 then Classical.choose (F.edge_surj d h.1 h.2) else 0

theorem legPosition_spec {t d : Nat} (F : PathCertificate (t-1))
    (hd : 0 < d) (hdt : d < t) :
    legPosition F d < t-1 ∧ pathGap F (legPosition F d) = d := by
  have hh : 0 < d ∧ d ≤ t-1 := ⟨hd, by omega⟩
  unfold legPosition
  rw [dif_pos hh]
  exact Classical.choose_spec (F.edge_surj d hd hh.2)

noncomputable def evenLabel {t : Nat} (F : PathCertificate (t-1)) (d : Nat) : Nat :=
  let j := legPosition F d
  if j%2 = 0 then F.label j else F.label (j+1)

noncomputable def oddLabel {t : Nat} (F : PathCertificate (t-1)) (d : Nat) : Nat :=
  let j := legPosition F d
  if j%2 = 0 then F.label (j+1) else F.label j

theorem leg_data {t : Nat} (F : PathCertificate (t-1)) :
    LegEdgeData t (evenLabel F) (oddLabel F) := by
  intro d hd hdt
  obtain ⟨hp, he⟩ := legPosition_spec F hd hdt
  have h₁ := F.label_bound (legPosition F d) (by omega)
  have h₂ := F.label_bound (legPosition F d+1) (by omega)
  unfold pathGap at he
  unfold evenLabel oddLabel
  dsimp
  by_cases hh : legPosition F d % 2 = 0
  · rw [if_pos hh, if_pos hh]
    exact ⟨by omega,by omega,he⟩
  · rw [if_neg hh, if_neg hh]
    exact ⟨by omega,by omega,(gap_symm _ _).trans he⟩

/-- Index the actual edges by their original graceful differences. -/
def edgeIndex {t : Nat} (H : PathCertificate (2*t)) (F : PathCertificate (t-1)) :
    Edge → EdgeIndex
  | .spine j => .old (pathGap H j)
  | .root i => .root i
  | .inner i j => .internal i (pathGap F j)

theorem edge_index_valid {t z : Nat} (H : PathCertificate (2*t)) (F : PathCertificate (t-1))
    {e : Edge} (he : validEdge t z e) :
    SpiderArithmetic.validEdge (2*t) t z (edgeIndex H F e) := by
  cases e with
  | spine j => exact H.edge_bound j he
  | root i => exact he
  | inner i j =>
    have hb := F.edge_bound j (by simp only [validEdge] at he; omega)
    exact ⟨he.1,hb.1,by unfold pathGap; omega⟩

theorem edge_index_surj {t z : Nat} (H : PathCertificate (2*t)) (F : PathCertificate (t-1))
    {E : EdgeIndex} (hE : SpiderArithmetic.validEdge (2*t) t z E) :
    ∃ e : Edge, validEdge t z e ∧ edgeIndex H F e = E := by
  cases E with
  | old d =>
    obtain ⟨j,hj,he⟩ := H.edge_surj d hE.1 hE.2
    exact ⟨.spine j,hj,by simp [edgeIndex,pathGap,he]⟩
  | root i => exact ⟨.root i,hE,rfl⟩
  | internal i d =>
    obtain ⟨j,hj,he⟩ := F.edge_surj d hE.2.1 (by have hh := hE.2.2; omega)
    exact ⟨.inner i j,⟨hE.1,by omega⟩,by simp [edgeIndex,pathGap,he]⟩

theorem edge_index_inj {t z : Nat} (H : PathCertificate (2*t)) (F : PathCertificate (t-1))
    {e f : Edge} (he : validEdge t z e) (hf : validEdge t z f)
    (h : edgeIndex H F e = edgeIndex H F f) : e = f := by
  cases e <;> cases f <;> simp [edgeIndex] at h
  all_goals try contradiction
  · rename_i i j
    have hh := H.edge_inj i j he hf h
    rw [hh]
  · rename_i i j
    rw [h]
  · rename_i i j k l
    obtain ⟨hi,hj⟩ := h
    have hh := F.edge_inj j l (by simp only [validEdge] at he; omega)
      (by simp only [validEdge] at hf; omega) hj
    rw [hi,hh]

/-- Equality of the actual graph edge difference and the certified weight
    indexed by its original graceful difference. -/
theorem weight_eq {t z p a : Nat} (H : PathCertificate (2*t)) (F : PathCertificate (t-1))
    (hcut : alphaCut H p) (ha : a < p) (hta : a < t)
    (hH : H.label t = p-1-a) (hF : F.label 0 = a) {e : Edge}
    (he : validEdge t z e) :
    weight H F p z e = edgeValue p t z a (evenLabel F) (oddLabel F) (edgeIndex H F e) := by
  cases e with
  | spine j =>
    exact shifted_edge H hcut he
  | root i =>
    change gap (shiftLabel p (t*z) (H.label t))
      (newLabel p t (vertexBlock z i (oddDepth 0)) (F.label 0)) =
      gap (newLabel p t i a) (p-1-a)
    rw [hH,hF]
    have hh : p-1-a < p := by omega
    simp [shiftLabel, hh, oddDepth, vertexBlock, gap_symm]
  | inner i j =>
    have hj : j < t-1 := by simp only [validEdge] at he; omega
    obtain ⟨hd,hdt⟩ := F.edge_bound j hj
    have hdt' : pathGap F j < t := by unfold pathGap; omega
    have hd' : 0 < pathGap F j := hd
    obtain ⟨hpos,hdiff⟩ := legPosition_spec F hd' hdt'
    have hposj : legPosition F (pathGap F j) = j :=
      F.edge_inj _ _ hpos hj hdiff
    change gap (newLabel p t (vertexBlock z i (oddDepth j)) (F.label j))
      (newLabel p t (vertexBlock z i (oddDepth (j+1))) (F.label (j+1))) =
      indexedInternalWeight p t z (evenLabel F) (oddLabel F) i (pathGap F j)
    unfold indexedInternalWeight evenLabel oddLabel actualWeight
    dsimp
    rw [hposj]
    by_cases h : j % 2 = 0
    · have h₀ : ¬j % 2 = 1 := by omega
      have h₁ : (j+1)%2=1 := by omega
      simp [oddDepth, h₀,h₁,h,vertexBlock]
    · have h₀ : j % 2 = 1 := by omega
      have h₁ : ¬(j+1)%2=1 := by omega
      simp [oddDepth, h₀,h₁,h,vertexBlock, gap_symm]

/-- The spine-plus-extra graph is gracefully labeled under the path
    certificate hypotheses. Every label and every edge weight has
    exactly one preimage in the valid vertex/edge index sets. -/
theorem conditional_graceful_spider {t z p a : Nat}
    (H : PathCertificate (2*t)) (F : PathCertificate (t-1))
    (hcut : alphaCut H p) (hp : p ≤ 2*t+1) (ha : a < p) (hta : a < t)
    (hH : H.label t = p-1-a) (hF : F.label 0 = a) :
    (∀ v, validVertex t z v → label H F p z v ≤ 2*t+t*z) ∧
    (∀ x, x ≤ 2*t+t*z → ∃ v, validVertex t z v ∧ label H F p z v = x) ∧
    (∀ u v, validVertex t z u → validVertex t z v →
      label H F p z u = label H F p z v → u = v) ∧
    (∀ e, validEdge t z e → 0 < weight H F p z e ∧ weight H F p z e ≤ 2*t+t*z) ∧
    (∀ w, 0 < w → w ≤ 2*t+t*z → ∃ e, validEdge t z e ∧ weight H F p z e = w) ∧
    (∀ e f, validEdge t z e → validEdge t z f →
      weight H F p z e = weight H F p z f → e = f) := by
  have ht : 0 < t := by omega
  refine ⟨fun _ hv => label_range H F hp ht hv,
    fun _ hx => label_surj H F hp ht hx,
    fun _ _ hu hv he => label_inj H F ht hu hv he,
    ?_, ?_, ?_⟩
  · intro e he
    rw [weight_eq H F hcut ha hta hH hF he]
    exact edge_value_range (leg_data F) ha hta (edge_index_valid H F he)
  · intro w hw hwb
    obtain ⟨E,hE,hv⟩ := edge_value_surj (leg_data F) ha hta hw hwb
    obtain ⟨e,he,hidx⟩ := edge_index_surj H F hE
    exact ⟨e,he,by rw [weight_eq H F hcut ha hta hH hF he,hidx,hv]⟩
  · intro e f he hf hh
    rw [weight_eq H F hcut ha hta hH hF he,weight_eq H F hcut ha hta hH hF hf] at hh
    exact edge_index_inj H F he hf (edge_value_injective (leg_data F) ha hta
      (edge_index_valid H F he) (edge_index_valid H F hf) hh)

/-- Any original zero label remains zero. -/
theorem retain_zero {t z p j : Nat} (H : PathCertificate (2*t)) (F : PathCertificate (t-1))
    (hp : 0 < p) (h : H.label j = 0) :
    label H F p z (.spine j) = 0 := by
  simp [label,shiftLabel,h,hp]

/-- Any original maximal label remains maximal if the high block is
    nonempty (otherwise the only old vertex is the special degenerate case). -/
theorem retain_max {t z p j : Nat} (H : PathCertificate (2*t)) (F : PathCertificate (t-1))
    (hp : p ≤ 2*t) (h : H.label j = 2*t) :
    label H F p z (.spine j) = 2*t+t*z := by
  simp [label,shiftLabel,h,show ¬2*t < p by omega]

end SpiderFormal
#print axioms SpiderFormal.conditional_graceful_spider

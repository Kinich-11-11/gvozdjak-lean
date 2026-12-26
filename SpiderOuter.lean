module

public import Rank

@[expose] public section

set_option autoImplicit false
namespace GvozRank
set_option maxHeartbeats 2000000

/-- The row containing the midpoint has maximum rank t for even t, and
    t-1 for odd t. This is the exact parameter needed for the inserted leg. -/
def centerSlack (t : Nat) (r : Nat → Nat) : Nat :=
  (if t%2=0 then t else t-1) - r t

theorem outer_join {t h m d : Nat} {r s : Nat → Nat}
    (ht : 0<t) (hm : 0<m) (hmt : m≤t) (hh : h<m)
    (hr : Rank m d r) (hs : Rank (2*t+1-m) d s)
    (hz : r h=0) :
    ∃ q, Rank (2*t+1) d q ∧ q h=0 ∧ centerSlack t q<t := by
  have p := rank_join hr hs
  rw [show m+(2*t+1-m)=2*t+1 by omega] at p
  refine ⟨rankJoin m r s,p,?_,?_⟩
  · simp [rankJoin,hh,hz]
  · unfold centerSlack
    split
    · have he : t%2=0 := by assumption
      simp only [rankJoin,if_neg (show ¬t<m by omega),if_pos he]
      omega
    · omega

/-- The isolated exceptional outer path in the manuscript. -/
def exceptionalOuter (i : Nat) : Nat :=
  ([3,1,0,0,2,3,4,2,1] : List Nat)[i]?.getD 0

theorem exceptionalRank : Rank 9 3 exceptionalOuter := by
  constructor
  · decide
  · decide
  · decide
  · constructor
    · intro i hi
      have h : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
      rcases h with h|h|h|h|h <;> subst i <;> decide
    · intro i j hi hj he
      have h : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
      have h' : j=0∨j=1∨j=2∨j=3∨j=4 := by omega
      rcases h with h|h|h|h|h <;> rcases h' with h'|h'|h'|h'|h' <;>
        subst i <;> subst j <;> simp [exceptionalOuter] at *
    · intro x hx
      have h : x=0∨x=1∨x=2∨x=3∨x=4 := by omega
      rcases h with h|h|h|h|h <;> subst x
      · exact ⟨1,by decide,by decide⟩
      · exact ⟨4,by decide,by decide⟩
      · exact ⟨2,by decide,by decide⟩
      · exact ⟨0,by decide,by decide⟩
      · exact ⟨3,by decide,by decide⟩
  · constructor
    · intro i hi
      have h : i=0∨i=1∨i=2∨i=3 := by omega
      rcases h with h|h|h|h <;> subst i <;> decide
    · intro i j hi hj he
      have h : i=0∨i=1∨i=2∨i=3 := by omega
      have h' : j=0∨j=1∨j=2∨j=3 := by omega
      rcases h with h|h|h|h <;> rcases h' with h'|h'|h'|h' <;>
        subst i <;> subst j <;> simp [exceptionalOuter] at *
    · intro x hx
      have h : x=0∨x=1∨x=2∨x=3 := by omega
      rcases h with h|h|h|h <;> subst x
      · exact ⟨1,by decide,by decide⟩
      · exact ⟨0,by decide,by decide⟩
      · exact ⟨3,by decide,by decide⟩
      · exact ⟨2,by decide,by decide⟩
  · constructor
    · intro i hi
      have h : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7 := by omega
      rcases h with h|h|h|h|h|h|h|h <;> subst i <;> decide
    · intro i j hi hj he
      have h : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7 := by omega
      have h' : j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6∨j=7 := by omega
      rcases h with h|h|h|h|h|h|h|h <;> rcases h' with h'|h'|h'|h'|h'|h'|h'|h' <;>
        subst i <;> subst j <;> simp [exceptionalOuter] at *
    · intro x hx
      have h : x=0∨x=1∨x=2∨x=3∨x=4∨x=5∨x=6∨x=7 := by omega
      rcases h with h|h|h|h|h|h|h|h <;> subst x
      · exact ⟨2,by decide,by decide⟩
      · exact ⟨1,by decide,by decide⟩
      · exact ⟨3,by decide,by decide⟩
      · exact ⟨7,by decide,by decide⟩
      · exact ⟨0,by decide,by decide⟩
      · exact ⟨4,by decide,by decide⟩
      · exact ⟨6,by decide,by decide⟩
      · exact ⟨5,by decide,by decide⟩

/-- Exact universal outer-path lemma used by the equal-legged-spider proof. -/
theorem spider_outer_rank (t h : Nat) (hh : h<t) :
    ∃ d r, Rank (2*t+1) d r ∧ r h=0 ∧ centerSlack t r<t := by
  let d := h/2
  let m := h+1
  let p := rankFlip m (fun i => i/2)
  have rp := rank_flip (rank_zero m (by dsimp [m]; omega))
  have he : (m-1)/2-0 = d := by dsimp [m,d]
  rw [he] at rp
  have hp : p h=0 := by
    have rlast := rp.last
    dsimp [p,d,m] at rlast ⊢
    simpa using rlast
  by_cases hexc : d≠0 ∧ 2*t-h=4*d+1
  · have hodd : h=2*d+1 := by dsimp [d] at *; omega
    have ht : t=3*d+1 := by omega
    by_cases hd : d=1
    · have h4 : t=4 := by omega
      have h3 : h=3 := by omega
      rw [h4,h3]
      exact ⟨3,exceptionalOuter,exceptionalRank,by decide,by decide⟩
    · let m' := h+2
      let p' := rankFlip m' (fun i => i/2)
      have rp' := rank_flip (rank_zero m' (by dsimp [m']; omega))
      have he' : (m'-1)/2-0=d+1 := by dsimp [m']; omega
      rw [he'] at rp'
      have hzero : p' h=0 := by
        dsimp [p',m',rankFlip]
        split <;> omega
      obtain ⟨s,hs⟩ := rank_exists (2*t+1-m') (d+1) (by dsimp [m']; omega) (by dsimp [m']; omega)
      obtain ⟨q,hq,hqh,hqs⟩ := outer_join (by omega) (by dsimp [m']; omega)
        (by dsimp [m']; omega) (by dsimp [m']; omega) rp' hs hzero
      exact ⟨d+1,q,hq,hqh,hqs⟩
  · obtain ⟨s,hs⟩ := rank_exists (2*t+1-m) d (by dsimp [m,d]; omega) (by dsimp [m] at *; omega)
    obtain ⟨q,hq,hqh,hqs⟩ := outer_join (by omega) (by dsimp [m]; omega)
      (by dsimp [m]; omega) (by dsimp [m]; omega) rp hs hp
    exact ⟨d,q,hq,hqh,hqs⟩

#print axioms spider_outer_rank
end GvozRank

namespace GvozRank
/-- Choose the center's parity row as the low row. The path has a
    prescribed extreme label and the appropriate attachment slack. -/
theorem spider_outer_low (t h : Nat) (ht : h<t) :
    ∃ f : Nat → Nat, ∃ p : Nat,
      GracefulF (2*t+1) f ∧ 0<p ∧ p≤2*t+1 ∧ f t<p ∧
      p-1-f t<t ∧ (f h=0 ∨ f h=2*t) ∧
      (∀ i, i<2*t → (f i<p ∧ p≤f (i+1)) ∨ (f (i+1)<p ∧ p≤f i)) := by
  obtain ⟨d,r,hr,hzero,hslack⟩ := spider_outer_rank t h ht
  have rb0 : ∀ i, i<2*t+1 → i%2=0 → r i<t+1 := by
    intro i hi hp
    have h := hr.even.bound (i/2) (by omega)
    change r (2*(i/2)) < (2*t+1+1)/2 at h
    rw [show 2*(i/2)=i by omega] at h
    omega
  have rb1 : ∀ i, i<2*t+1 → i%2≠0 → r i<t := by
    intro i hi hp
    have h := hr.odd.bound (i/2) (by omega)
    change r (2*(i/2)+1) < (2*t+1)/2 at h
    rw [show 2*(i/2)+1=i by omega] at h
    omega
  have gf := rank_label_graceful hr
  by_cases hp : t%2=0
  · refine ⟨labelOfRank (2*t+1) r,t+1,gf,by omega,by omega,?_,?_,?_,?_⟩
    · simp only [labelOfRank,if_pos hp]
      exact rb0 t (by omega) hp
    · simp only [centerSlack,if_pos hp] at hslack
      simpa [labelOfRank,hp] using hslack
    · unfold labelOfRank
      rw [hzero]
      split <;> omega
    · intro i hi
      by_cases he : i%2=0
      · have h0 := rb0 i (by omega) he
        have h1 := rb1 (i+1) (by omega) (by omega)
        left; simp only [labelOfRank,if_pos he,if_neg (show (i+1)%2≠0 by omega)]
        omega
      · have h0 := rb1 i (by omega) he
        have h1 := rb0 (i+1) (by omega) (by omega)
        right; simp only [labelOfRank,if_neg he,if_pos (show (i+1)%2=0 by omega)]
        omega
  · let f := fun i => (2*t+1)-1-labelOfRank (2*t+1) r i
    refine ⟨f,t,gf.flip,by omega,by omega,?_,?_,?_,?_⟩
    · have hb := rb1 t (by omega) hp
      simp only [f,labelOfRank,if_neg hp]
      omega
    · have hb := rb1 t (by omega) hp
      simp only [centerSlack,if_neg hp] at hslack
      simp only [f,labelOfRank,if_neg hp]
      omega
    · simp only [f,labelOfRank,hzero]
      split <;> omega
    · intro i hi
      by_cases he : i%2=0
      · have h0 := rb0 i (by omega) he
        have h1 := rb1 (i+1) (by omega) (by omega)
        right
        simp only [f,labelOfRank,if_pos he,if_neg (show (i+1)%2≠0 by omega)]
        omega
      · have h0 := rb1 i (by omega) he
        have h1 := rb0 (i+1) (by omega) (by omega)
        left
        simp only [f,labelOfRank,if_neg he,if_pos (show (i+1)%2=0 by omega)]
        omega

#print axioms spider_outer_low
end GvozRank

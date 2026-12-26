module

public import Core
public import Std

@[expose] public section


namespace GvozRank

/-- A bijection of the natural-number interval [0,n). -/
structure RangeBij (n : Nat) (f : Nat → Nat) : Prop where
  bound : ∀ i, i < n → f i < n
  inj : ∀ i j, i < n → j < n → f i = f j → i = j
  surj : ∀ x, x < n → ∃ i, i < n ∧ f i = x

theorem RangeBij.congr {n : Nat} {f g : Nat → Nat}
    (hf : RangeBij n f) (heq : ∀ i, i < n → g i = f i) : RangeBij n g where
  bound i hi := by rw [heq i hi]; exact hf.bound i hi
  inj i j hi hj h := hf.inj i j hi hj (by rwa [heq i hi, heq j hj] at h)
  surj x hx := by
    obtain ⟨i, hi, h⟩ := hf.surj x hx
    exact ⟨i, hi, (heq i hi).trans h⟩

theorem RangeBij.identity (n : Nat) : RangeBij n (fun i => i) where
  bound := by intro i hi; exact hi
  inj := by intro i j hi hj h; exact h
  surj := by intro x hx; exact ⟨x,hx,rfl⟩

theorem RangeBij.rev {n : Nat} {f : Nat → Nat} (hf : RangeBij n f) :
    RangeBij n (fun i => n-1-f i) where
  bound := by
    intro i hi
    have h := hf.bound i hi
    omega
  inj := by
    intro i j hi hj h
    have hi' := hf.bound i hi
    have hj' := hf.bound j hj
    exact hf.inj i j hi hj (by omega)
  surj := by
    intro x hx
    have hb : n-1-x<n := by omega
    obtain ⟨i, hi, h⟩ := hf.surj (n-1-x) hb
    exact ⟨i, hi, by omega⟩

theorem RangeBij.glue {m n : Nat} {f g : Nat → Nat}
    (hf : RangeBij m f) (hg : RangeBij n g) :
    RangeBij (m+n) (fun i => if i<m then f i else m+g (i-m)) where
  bound := by
    intro i hi
    split
    · have hb := hf.bound i (by assumption)
      omega
    · have hb := hg.bound (i-m) (by omega)
      omega
  inj := by
    intro i j hi hj h
    by_cases h1 : i<m <;> by_cases h2 : j<m
    · simp [h1,h2] at h
      exact hf.inj i j h1 h2 h
    · simp only [if_pos h1, if_neg h2] at h
      have hb := hf.bound i h1
      omega
    · simp only [if_neg h1, if_pos h2] at h
      have hb := hf.bound j h2
      omega
    · simp only [if_neg h1, if_neg h2] at h
      have heq := hg.inj (i-m) (j-m) (by omega) (by omega) (by omega)
      omega
  surj := by
    intro x hx
    by_cases h : x<m
    · obtain ⟨i,hi,hf⟩ := hf.surj x h
      exact ⟨i,by omega,by simp [hi,hf]⟩
    · obtain ⟨i,hi,hg⟩ := hg.surj (x-m) (by omega)
      exact ⟨i+m,by omega,by simp only [if_neg (show ¬i+m<m by omega)]; rw [show i+m-m=i by omega,hg]; omega⟩

/-- A rotation of a contiguous range. -/
theorem RangeBij.rotate (n k : Nat) (hk : k ≤ n) :
    RangeBij n (fun i => if i<n-k then k+i else i-(n-k)) where
  bound := by intro i hi; split <;> omega
  inj := by
    intro i j hi hj h
    by_cases hi' : i<n-k <;> by_cases hj' : j<n-k <;> simp [hi',hj'] at h <;> omega
  surj := by
    intro x hx
    by_cases h : k≤x
    · refine ⟨x-k,by omega,?_⟩
      rw [if_pos (by omega)]
      omega
    · refine ⟨n-k+x,by omega,?_⟩
      rw [if_neg (by omega)]
      omega

/-- An alternating rank sequence, specified by exact bijections on the
two parity rows and on all adjacent sums; endpoint values included. -/
structure Rank (n d : Nat) (r : Nat → Nat) : Prop where
  admissible : 2*d<n
  first : r 0=d
  last : r (n-1) = (n-1)/2-d
  even : RangeBij ((n+1)/2) (fun i => r (2*i))
  odd : RangeBij (n/2) (fun i => r (2*i+1))
  edges : RangeBij (n-1) (fun i => r i + r (i+1))

theorem rank_zero (n : Nat) (hn : 0<n) : Rank n 0 (fun i => i/2) where
  admissible := by omega
  first := rfl
  last := by omega
  even := (RangeBij.identity ((n+1)/2)).congr (by intro i hi; omega)
  odd := (RangeBij.identity (n/2)).congr (by intro i hi; omega)
  edges := (RangeBij.identity (n-1)).congr (by intro i hi; omega)

def rankFlip (n : Nat) (r : Nat → Nat) (i : Nat) : Nat :=
  (if i%2=0 then (n+1)/2 else n/2)-1-r i

theorem rank_flip {n d : Nat} {r : Nat → Nat} (hr : Rank n d r) :
    Rank n ((n-1)/2-d) (rankFlip n r) where
  admissible := by have h:=hr.admissible; omega
  first := by simp [rankFlip,hr.first]; omega
  last := by
    have ha := hr.admissible
    have h := hr.last
    have h2 : (if (n-1)%2=0 then (n+1)/2 else n/2)-1=(n-1)/2 := by split <;> omega
    rw [rankFlip,h2,h]
  even := hr.even.rev.congr (by intro i hi; unfold rankFlip; rw [if_pos (by omega)])
  odd := hr.odd.rev.congr (by intro i hi; unfold rankFlip; rw [if_neg (by omega)])
  edges := by
    apply hr.edges.rev.congr
    intro i hi
    have heven := fun j hj => hr.even.bound j hj
    have hodd := fun j hj => hr.odd.bound j hj
    have h := hr.admissible
    by_cases hp : i%2=0
    · have h0 := heven (i/2) (by omega)
      have h1 := hodd (i/2) (by omega)
      change r (2*(i/2)) < (n+1)/2 at h0
      change r (2*(i/2)+1) < n/2 at h1
      rw [show 2*(i/2)=i by omega] at h0
      rw [show 2*(i/2)+1=i+1 by omega] at h1
      simp only [rankFlip,if_pos hp,if_neg (show ¬(i+1)%2=0 by omega)]
      omega
    · have h0 := hodd (i/2) (by omega)
      have h1 := heven ((i+1)/2) (by omega)
      change r (2*(i/2)+1) < n/2 at h0
      change r (2*((i+1)/2)) < (n+1)/2 at h1
      rw [show 2*(i/2)+1=i by omega] at h0
      rw [show 2*((i+1)/2)=i+1 by omega] at h1
      simp only [rankFlip,if_neg hp,if_pos (show (i+1)%2=0 by omega)]
      omega

def rankJoin (m : Nat) (r s : Nat → Nat) (i : Nat) : Nat :=
  if i<m then r i else s (i-m)+(if i%2=0 then (m+1)/2 else m/2)

theorem rank_join {m n d : Nat} {r s : Nat → Nat}
    (hr : Rank m d r) (hs : Rank n d s) :
    Rank (m+n) d (rankJoin m r s) where
  admissible := by have h:=hr.admissible; omega
  first := by
    have h:=hr.admissible
    simp [rankJoin, hr.first,show 0<m by omega]
  last := by
    have ham := hr.admissible
    have han := hs.admissible
    unfold rankJoin
    rw [if_neg (show ¬m+n-1<m by omega), show m+n-1-m=n-1 by omega, hs.last]
    split <;> omega
  even := by
    by_cases hp : m%2=0
    · have e : (m+n+1)/2 = (m+1)/2+(n+1)/2 := by omega
      rw [e]
      apply (hr.even.glue hs.even).congr
      intro i hi
      unfold rankJoin
      by_cases h : i<(m+1)/2
      · simp [h,if_pos (show 2*i<m by omega)]
      · simp only [if_neg h,if_neg (show ¬2*i<m by omega),if_pos (show (2*i)%2=0 by omega)]
        rw [show 2*i-m=2*(i-(m+1)/2) by omega]
        omega
    · have e : (m+n+1)/2 = (m+1)/2+n/2 := by omega
      rw [e]
      apply (hr.even.glue hs.odd).congr
      intro i hi
      unfold rankJoin
      by_cases h : i<(m+1)/2
      · simp [h,if_pos (show 2*i<m by omega)]
      · simp only [if_neg h,if_neg (show ¬2*i<m by omega),if_pos (show (2*i)%2=0 by omega)]
        rw [show 2*i-m=2*(i-(m+1)/2)+1 by omega]
        omega
  odd := by
    by_cases hp : m%2=0
    · have e : (m+n)/2 = m/2+n/2 := by omega
      rw [e]
      apply (hr.odd.glue hs.odd).congr
      intro i hi
      unfold rankJoin
      by_cases h : i<m/2
      · simp [h,if_pos (show 2*i+1<m by omega)]
      · simp only [if_neg h,if_neg (show ¬2*i+1<m by omega),if_neg (show ¬(2*i+1)%2=0 by omega)]
        rw [show 2*i+1-m=2*(i-m/2)+1 by omega]
        omega
    · have e : (m+n)/2 = m/2+(n+1)/2 := by omega
      rw [e]
      apply (hr.odd.glue hs.even).congr
      intro i hi
      unfold rankJoin
      by_cases h : i<m/2
      · simp [h,if_pos (show 2*i+1<m by omega)]
      · simp only [if_neg h,if_neg (show ¬2*i+1<m by omega),if_neg (show ¬(2*i+1)%2=0 by omega)]
        rw [show 2*i+1-m=2*(i-m/2) by omega]
        omega
  edges := by
    have ham:=hr.admissible
    have han:=hs.admissible
    have e : m+n-1 = (m-1)+(1+(n-1)) := by omega
    rw [e]
    apply (hr.edges.glue ((RangeBij.identity 1).glue hs.edges)).congr
    intro i hi
    by_cases h1 : i<m-1
    · simp [rankJoin, if_pos h1, if_pos (show i<m by omega), if_pos (show i+1<m by omega)]
    · by_cases h2 : i=m-1
      · subst i
        simp only [rankJoin,if_neg h1, if_pos (show m-1<m by omega), if_neg (show ¬m-1+1<m by omega)]
        rw [hr.last,show m-1+1-m=0 by omega,hs.first]
        simp only [Nat.sub_self, show 0 < 1 by decide, if_true, Nat.zero_add]
        split <;> omega
      · have h3 : m≤i := by omega
        simp only [rankJoin, if_neg h1,if_neg (show ¬i<m by omega),if_neg (show ¬i+1<m by omega),
          if_neg (show ¬i-(m-1)<1 by omega)]
        rw [show i-(m-1)-1=i-m by omega, show i+1-m=i-m+1 by omega]
        by_cases hp : i%2=0
        · simp only [if_pos hp,if_neg (show ¬(i+1)%2=0 by omega)]; omega
        · simp only [if_neg hp,if_pos (show (i+1)%2=0 by omega)]; omega

/-- Explicit midpoint word of length 4d+2. -/
def rankMiddle (d i : Nat) : Nat :=
  if i%2=0 then
    if i/2<d+1 then d+i/2 else i/2-(d+1)
  else
    if i/2<d then d+1+i/2 else i/2-d

theorem rank_middle (d : Nat) : Rank (4*d+2) d (rankMiddle d) where
  admissible := by omega
  first := by simp [rankMiddle]
  last := by
    rw [rankMiddle,if_neg (show ¬(4*d+2-1)%2=0 by omega)]
    split <;> omega
  even := by
    rw [show (4*d+2+1)/2=2*d+1 by omega]
    apply (RangeBij.rotate (2*d+1) d (by omega)).congr
    intro i hi
    rw [rankMiddle,if_pos (show (2*i)%2=0 by omega),show 2*i/2=i by omega,show 2*d+1-d=d+1 by omega]
  odd := by
    rw [show (4*d+2)/2=2*d+1 by omega]
    apply (RangeBij.rotate (2*d+1) (d+1) (by omega)).congr
    intro i hi
    rw [rankMiddle,if_neg (show ¬(2*i+1)%2=0 by omega),show (2*i+1)/2=i by omega,show 2*d+1-(d+1)=d by omega]
  edges := by
    rw [show 4*d+2-1=4*d+1 by omega]
    have hf : RangeBij (4*d+1) (fun i => if i<2*d then 2*d+1+i else if i=2*d then 2*d else i-(2*d+1)) := by
      constructor
      · intro i hi
        split
        · omega
        · split <;> omega
      · intro i j hi hj h
        by_cases hi' : i<2*d <;> by_cases hj' : j<2*d <;> by_cases hii : i=2*d <;> by_cases hjj : j=2*d <;> simp [hi',hj',hii,hjj] at h <;> omega
      · intro x hx
        by_cases h : x>2*d
        · refine ⟨x-(2*d+1),by omega,?_⟩
          rw [if_pos (by omega)]
          omega
        · by_cases h' : x=2*d
          · refine ⟨2*d,by omega,?_⟩
            rw [if_neg (by omega),if_pos rfl,h']
          · refine ⟨2*d+1+x,by omega,?_⟩
            rw [if_neg (by omega),if_neg (by omega)]
            omega
    apply hf.congr
    intro i hi
    by_cases hp : i%2=0
    · simp only [rankMiddle,if_pos hp,if_neg (show ¬(i+1)%2=0 by omega)]
      by_cases h1 : i<2*d <;> by_cases h2 : i=2*d <;> simp [h1,h2] <;> (try split) <;> (try split) <;> omega
    · simp only [rankMiddle,if_neg hp,if_pos (show (i+1)%2=0 by omega)]
      by_cases h1 : i<2*d <;> by_cases h2 : i=2*d <;> simp [h1,h2] <;> (try split) <;> (try split) <;> omega

/-- Existence for every allowable length and starting rank. -/
theorem rank_exists (n d : Nat) (ha : 2*d<n) (hx : d=0 ∨ n≠4*d+1) :
    ∃ r, Rank n d r := by
  induction n using Nat.strongRecOn generalizing d with
  | ind n ih =>
    have lower : ∀ d', 2*d'<n → (d'=0 ∨ n≠4*d'+1) →
      2*d'≤(n-1)/2 → ∃ r, Rank n d' r := by
      intro d' hd hx' hlow
      by_cases hz : d'=0
      · subst d'
        exact ⟨_,rank_zero n (by omega)⟩
      · by_cases he : 2*d'=(n-1)/2
        · have hlen : n=4*d'+2 := by omega
          rw [hlen]
          exact ⟨_,rank_middle d'⟩
        · by_cases hbad : n=6*d'+3
          · obtain ⟨r,hr⟩ := ih (2*d'+4) (by omega) d' (by omega) (by omega)
            obtain ⟨s,hs⟩ := ih (4*d'-1) (by omega) d' (by omega) (by omega)
            have hsum : (2*d'+4)+(4*d'-1)=n := by omega
            rw [←hsum]
            exact ⟨_,rank_join hr hs⟩
          · obtain ⟨r,hr⟩ := ih (2*d'+2) (by omega) d' (by omega) (by omega)
            obtain ⟨s,hs⟩ := ih (n-2*d'-2) (by omega) d' (by omega) (by omega)
            have hsum : (2*d'+2)+(n-2*d'-2)=n := by omega
            rw [←hsum]
            exact ⟨_,rank_join hr hs⟩
    by_cases hlow : 2*d≤(n-1)/2
    · exact lower d ha hx hlow
    · have dleg : (n-1)/2-d=0 ∨ n≠4*((n-1)/2-d)+1 := by omega
      obtain ⟨s,hs⟩ := lower ((n-1)/2-d) (by omega) dleg (by omega)
      have hh : (n-1)/2-((n-1)/2-d)=d := by omega
      exact ⟨_,hh ▸ rank_flip hs⟩

#print axioms rank_zero
#print axioms rank_flip
#print axioms rank_join
#print axioms rank_middle
#print axioms rank_exists


def labelOfRank (n : Nat) (r : Nat → Nat) (i : Nat) : Nat :=
  if i%2=0 then r i else n-1-r i

theorem rank_label_vertices {n d : Nat} {r : Nat → Nat} (hr : Rank n d r) :
    RangeBij n (labelOfRank n r) := by
  constructor
  · intro i hi
    have ham:=hr.admissible
    unfold labelOfRank
    split
    · have h := hr.even.bound (i/2) (by omega)
      change r (2*(i/2)) < (n+1)/2 at h
      rw [show 2*(i/2)=i by omega] at h
      omega
    · omega
  · intro i j hi hj h
    have hi0 : i%2=0 → r i < (n+1)/2 := by
      intro hp
      have hb := hr.even.bound (i/2) (by omega)
      simpa only [show 2*(i/2)=i by omega] using hb
    have hj0 : j%2=0 → r j < (n+1)/2 := by
      intro hp
      have hb := hr.even.bound (j/2) (by omega)
      simpa only [show 2*(j/2)=j by omega] using hb
    have hi1 : i%2≠0 → r i<n/2 := by
      intro hp
      have hb := hr.odd.bound (i/2) (by omega)
      simpa only [show 2*(i/2)+1=i by omega] using hb
    have hj1 : j%2≠0 → r j<n/2 := by
      intro hp
      have hb := hr.odd.bound (j/2) (by omega)
      simpa only [show 2*(j/2)+1=j by omega] using hb
    by_cases h1 : i%2=0 <;> by_cases h2 : j%2=0
    · simp [labelOfRank,h1,h2] at h
      have he := hr.even.inj (i/2) (j/2) (by omega) (by omega) (by simpa only [show 2*(i/2)=i by omega,show 2*(j/2)=j by omega] using h)
      omega
    · simp [labelOfRank,h1,h2] at h
      have h0:=hi0 h1
      have h3:=hj1 h2
      omega
    · simp [labelOfRank,h1,h2] at h
      have h0:=hi1 h1
      have h3:=hj0 h2
      omega
    · simp [labelOfRank,h1,h2] at h
      have h0:=hi1 h1
      have h3:=hj1 h2
      have he := hr.odd.inj (i/2) (j/2) (by omega) (by omega) (by
        rw [show 2*(i/2)+1=i by omega,show 2*(j/2)+1=j by omega]
        omega)
      omega
  · intro x hx
    by_cases h : x<(n+1)/2
    · obtain ⟨i,hi,he⟩ := hr.even.surj x h
      exact ⟨2*i,by omega, by simpa [labelOfRank,show (2*i)%2=0 by omega] using he⟩
    · obtain ⟨i,hi,he⟩ := hr.odd.surj (n-1-x) (by omega)
      refine ⟨2*i+1,by omega,?_⟩
      simp only [labelOfRank,if_neg (show ¬(2*i+1)%2=0 by omega)]
      change r (2*i+1)=n-1-x at he
      omega

theorem rank_label_gap {n d : Nat} {r : Nat → Nat} (hr : Rank n d r)
    (i : Nat) (hi : i<n-1) :
    Gvozdjak.gap (labelOfRank n r i) (labelOfRank n r (i+1)) = n-1-(r i+r (i+1)) := by
  have e := hr.edges.bound i hi
  change r i+r (i+1)<n-1 at e
  by_cases hp : i%2=0
  · simp only [labelOfRank,if_pos hp,if_neg (show ¬(i+1)%2=0 by omega)]
    unfold Gvozdjak.gap
    rw [Nat.max_eq_right (by omega),Nat.min_eq_left (by omega)]
    omega
  · simp only [labelOfRank,if_neg hp,if_pos (show (i+1)%2=0 by omega)]
    unfold Gvozdjak.gap
    rw [Nat.max_eq_left (by omega),Nat.min_eq_right (by omega)]
    omega

/-- Graceful permutation expressed by exact interval bijections; edge values
are offset by one and hence have range [0,n-1). -/
structure GracefulF (n : Nat) (f : Nat → Nat) : Prop where
  vertices : RangeBij n f
  edges : RangeBij (n-1) (fun i => Gvozdjak.gap (f i) (f (i+1))-1)

theorem GracefulF.edge_pos {n : Nat} {f : Nat → Nat} (hf : GracefulF n f) (i : Nat) (hi : i<n-1) :
    0<Gvozdjak.gap (f i) (f (i+1)) := by
  by_cases h : 0 < Gvozdjak.gap (f i) (f (i+1))
  · exact h
  · exfalso
    have h' : f i=f (i+1) := by
      unfold Gvozdjak.gap at h
      rcases Nat.le_total (f i) (f (i+1)) with he|he
      · rw [Nat.max_eq_right he,Nat.min_eq_left he] at h
        omega
      · rw [Nat.max_eq_left he,Nat.min_eq_right he] at h
        omega
    have he := hf.vertices.inj i (i+1) (by omega) (by omega) h'
    omega

theorem rank_label_graceful {n d : Nat} {r : Nat → Nat} (hr : Rank n d r) :
    GracefulF n (labelOfRank n r) where
  vertices := rank_label_vertices hr
  edges := by
    apply hr.edges.rev.congr
    intro i hi
    rw [rank_label_gap hr i hi]
    omega

theorem GracefulF.flip {n : Nat} {f : Nat → Nat} (hf : GracefulF n f) :
    GracefulF n (fun i => n-1-f i) where
  vertices := hf.vertices.rev
  edges := by
    apply hf.edges.congr
    intro i hi
    have h0 := hf.vertices.bound i (by omega)
    have h1 := hf.vertices.bound (i+1) (by omega)
    have h : Gvozdjak.gap (n-1-f i) (n-1-f (i+1)) = Gvozdjak.gap (f i) (f (i+1)) := by
      unfold Gvozdjak.gap
      rcases Nat.le_total (f i) (f (i+1)) with he|he
      · rw [Nat.max_eq_left (by omega),Nat.min_eq_right (by omega),Nat.max_eq_right he,Nat.min_eq_left he]
        omega
      · rw [Nat.max_eq_right (by omega),Nat.min_eq_left (by omega),Nat.max_eq_left he,Nat.min_eq_right he]
        omega
    rw [h]
end GvozRank

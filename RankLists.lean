module

public import Rank

@[expose] public section

namespace GvozRank

def word (n : Nat) (f : Nat → Nat) : List Nat := List.ofFn (fun i : Fin n => f i.val)

theorem word_len (n : Nat) (f : Nat → Nat) : (word n f).length=n := List.length_ofFn

theorem word_get {n : Nat} {f : Nat → Nat} (i : Nat) (hi : i<(word n f).length) :
    (word n f)[i] = f i := by
  simp [word]

theorem word_mem {n : Nat} {f : Nat → Nat} {x : Nat} :
    x∈word n f ↔ ∃ i, i<n ∧ f i=x := by
  rw [word,List.mem_ofFn]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i.val,i.isLt,h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨⟨i,hi⟩,h⟩

theorem nodup_count_le_one {xs : List Nat} (h : xs.Nodup) (x : Nat) : xs.count x≤1 := by
  induction xs with
  | nil => simp
  | cons a ys ih =>
    obtain ⟨ha,hy⟩ := List.nodup_cons.mp h
    by_cases he : a=x
    · subst a
      simpa [List.count_eq_zero_of_not_mem ha]
    · rw [List.count_cons_of_ne he]
      exact ih hy

theorem perm_of_nodup_mem {xs ys : List Nat} (hx : xs.Nodup) (hy : ys.Nodup)
    (hm : ∀ x, x∈xs ↔ x∈ys) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro x
  by_cases h : x∈xs
  · have h1:=nodup_count_le_one hx x
    have h2:=nodup_count_le_one hy x
    have h3:=List.count_pos_iff.mpr h
    have h4:=List.count_pos_iff.mpr ((hm x).mp h)
    omega
  · rw [List.count_eq_zero_of_not_mem h,List.count_eq_zero_of_not_mem (by intro k; exact h ((hm x).mpr k))]

theorem RangeBij.word_perm {n : Nat} {f : Nat → Nat} (hf : RangeBij n f) :
    (word n f).Perm (List.range n) := by
  apply perm_of_nodup_mem
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij h
    rw [word_get i hi,word_get j hj] at h
    rw [word_len] at hi hj
    have he := hf.inj i j hi hj h
    omega
  · exact List.nodup_range
  · intro x
    rw [word_mem,List.mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact hf.bound i hi
    · exact hf.surj x

theorem word_map (n : Nat) (f g : Nat → Nat) : (word n f).map g = word n (fun i => g (f i)) := by
  apply List.ext_getElem
  · simp [word]
  · intro i hi hj
    rw [List.getElem_map,word_get,word_get i hj]

theorem word_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i<n → f i=g i) :
    word n f=word n g := by
  apply List.ext_getElem
  · simp [word]
  · intro i hi hj
    rw [word_get i hi,word_get i hj]
    apply h
    rwa [word_len] at hi

theorem word_singleton (f : Nat → Nat) : word 1 f = [f 0] := by
  simp [word,List.ofFn_succ]

theorem word_succ (n : Nat) (f : Nat → Nat) : word (n+1) f = f 0 :: word n (fun i => f (i+1)) := by
  simp [word,List.ofFn_succ,Fin.succ]

theorem diffs_word (n : Nat) (f : Nat → Nat) :
    Gvozdjak.diffs (word n f) = word (n-1) (fun i => Gvozdjak.gap (f i) (f (i+1))) := by
  induction n generalizing f with
  | zero => simp [word,Gvozdjak.diffs]
  | succ n ih =>
    cases n with
    | zero => simp [word_singleton,word,Gvozdjak.diffs,List.ofFn_succ]
    | succ k =>
      rw [word_succ,word_succ]
      change Gvozdjak.gap (f 0) (f 1) :: Gvozdjak.diffs (f 1 :: word k (fun i => f (i+1+1))) =
        word (k+1+1-1) (fun i => Gvozdjak.gap (f i) (f (i+1)))
      rw [show k+1+1-1=k+1 by omega, word_succ]
      simp only [Nat.zero_add,List.cons.injEq,true_and]
      have h := word_succ k (fun i => f (i+1))
      change word (k+1) (fun i => f (i+1)) = f 1 :: word k (fun i => f (i+1+1)) at h
      rw [←h,ih]
      rfl

theorem GracefulF.word_graceful {n : Nat} {f : Nat → Nat} (hf : GracefulF n f) :
    Gvozdjak.Graceful n (word n f) := by
  constructor
  · exact hf.vertices.word_perm
  · rw [diffs_word,List.range'_eq_map_range]
    have hp := hf.edges.word_perm.map (fun x => 1+x)
    rw [word_map] at hp
    apply List.Perm.trans _ hp
    apply List.Perm.of_eq
    apply word_congr
    intro i hi
    have h := hf.edge_pos i hi
    omega


/-- Rank path in a wider interval [L,U], using its extreme labels. -/
def wideLabel (L U : Nat) (r : Nat → Nat) (i : Nat) : Nat :=
  if i%2=0 then L+r i else U-r i

def liftLabel (m L U x : Nat) : Nat :=
  if x<(m+1)/2 then L+x else U+1-m+x

theorem lift_label_eq {m d L U : Nat} {r : Nat → Nat} (hr : Rank m d r) (hm : m≤U-L+1)
    (hLU : L≤U) (i : Nat) (hi : i<m) :
    liftLabel m L U (labelOfRank m r i) = wideLabel L U r i := by
  by_cases hp : i%2=0
  · have hb := hr.even.bound (i/2) (by omega)
    change r (2*(i/2)) < (m+1)/2 at hb
    rw [show 2*(i/2)=i by omega] at hb
    simp [liftLabel,labelOfRank,wideLabel,hp,hb]
  · have hb := hr.odd.bound (i/2) (by omega)
    change r (2*(i/2)+1)<m/2 at hb
    rw [show 2*(i/2)+1=i by omega] at hb
    simp only [liftLabel,labelOfRank,wideLabel, if_neg hp,if_neg (show ¬m-1-r i<(m+1)/2 by omega)]
    omega

theorem lift_label_range (m L U : Nat) (hm : m≤U-L+1) (hLU : L≤U) :
    (List.range m).map (liftLabel m L U) =
      List.range' L ((m+1)/2) ++ List.range' (U+1-m/2) (m/2) := by
  apply List.ext_getElem
  · rw [List.length_map,List.length_range,List.length_append,List.length_range',List.length_range']
    omega
  · intro i hi hj
    rw [List.getElem_map,List.getElem_range]
    unfold liftLabel
    by_cases h : i<(m+1)/2
    · rw [if_pos h,List.getElem_append_left (by simpa using h),List.getElem_range']
      omega
    · rw [if_neg h,List.getElem_append_right (by simp; omega),List.getElem_range',List.length_range']
      omega

theorem wide_label_perm {m d L U : Nat} {r : Nat → Nat} (hr : Rank m d r)
    (hm : m≤U-L+1) (hLU : L≤U) :
    (word m (wideLabel L U r)).Perm
      (List.range' L ((m+1)/2) ++ List.range' (U+1-m/2) (m/2)) := by
  have hp := (rank_label_vertices hr).word_perm.map (liftLabel m L U)
  rw [word_map,lift_label_range m L U hm hLU] at hp
  apply List.Perm.trans _ hp
  apply List.Perm.of_eq
  apply word_congr
  intro i hi
  exact (lift_label_eq hr hm hLU i hi).symm

theorem wide_label_gap {m d L U : Nat} {r : Nat → Nat} (hr : Rank m d r)
    (hm : m≤U-L+1) (hLU : L≤U) (i : Nat) (hi : i<m-1) :
    Gvozdjak.gap (wideLabel L U r i) (wideLabel L U r (i+1)) = U-L-(r i+r (i+1)) := by
  have e := hr.edges.bound i hi
  change r i+r (i+1)<m-1 at e
  by_cases hp : i%2=0
  · simp only [wideLabel,if_pos hp,if_neg (show ¬(i+1)%2=0 by omega)]
    unfold Gvozdjak.gap
    rw [Nat.max_eq_right (by omega),Nat.min_eq_left (by omega)]
    omega
  · simp only [wideLabel,if_neg hp,if_pos (show (i+1)%2=0 by omega)]
    unfold Gvozdjak.gap
    rw [Nat.max_eq_left (by omega),Nat.min_eq_right (by omega)]
    omega

theorem wide_label_diffs {m d L U : Nat} {r : Nat → Nat} (hr : Rank m d r)
    (hm : m≤U-L+1) (hLU : L≤U) :
    (Gvozdjak.diffs (word m (wideLabel L U r))).Perm
      (List.range' (U+2-L-m) (m-1)) := by
  have hp := hr.edges.rev.word_perm.map (fun x => U+2-L-m+x)
  rw [word_map,←List.range'_eq_map_range] at hp
  rw [diffs_word]
  apply List.Perm.trans _ hp
  apply List.Perm.of_eq
  apply word_congr
  intro i hi
  rw [wide_label_gap hr hm hLU i hi]
  have hb := hr.edges.bound i hi
  change r i+r (i+1)<m-1 at hb
  omega

/-- Wide interval construction with proved list permutation, edge differences,
and exact endpoints. Nat subtraction is ordered to avoid underflow. -/
theorem wide_rank_path (m d L U : Nat) (ha : 2*d<m) (hx : d=0 ∨ m≠4*d+1)
    (hm : m≤U-L+1) (hLU : L≤U) :
    ∃ xs : List Nat,
      xs.Perm (List.range' L ((m+1)/2) ++ List.range' (U+1-m/2) (m/2)) ∧
      (Gvozdjak.diffs xs).Perm (List.range' (U+2-L-m) (m-1)) ∧
      xs.head? = some (L+d) ∧
      xs.getLast? = some (if m%2=0 then U-((m-1)/2-d) else L+((m-1)/2-d)) := by
  obtain ⟨r,hr⟩ := rank_exists m d ha hx
  refine ⟨word m (wideLabel L U r),wide_label_perm hr hm hLU,wide_label_diffs hr hm hLU,?_,?_⟩
  · simp [word,List.head?_eq_getElem?,List.getElem?_ofFn,show 0<m by omega,wideLabel,hr.first]
  · simp only [List.getLast?_eq_getElem?,word_len,word,List.getElem?_ofFn,dif_pos (show m-1<m by omega),wideLabel,hr.last]
    by_cases hp : m%2=0
    · simp [hp,show ¬(m-1)%2=0 by omega,show m-1<m by omega,hr.last]
    · simp [hp,show (m-1)%2=0 by omega,show m-1<m by omega,hr.last]

#print axioms wide_rank_path
#print axioms GracefulF.word_graceful
end GvozRank

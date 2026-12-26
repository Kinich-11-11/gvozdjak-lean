module

public import RankLists

@[expose] public section


namespace GvozRank

def ordinaryExtra (d : Nat) (s : Nat → Nat) (i : Nat) : Nat :=
  if i<2*d+1 then wideLabel 0 (4*d) (fun j => (2*d-j)/2) i else d+1+s (i-(2*d+1))

theorem ordinary_extra_vertices (d : Nat) {s : Nat → Nat} (hs : GracefulF (2*d) s) :
    RangeBij (4*d+1) (ordinaryExtra d s) := by
  constructor
  · intro i hi
    unfold ordinaryExtra
    split
    · unfold wideLabel
      split <;> (simp only [Nat.zero_add] at *) <;> omega
    · have h := hs.vertices.bound (i-(2*d+1)) (by omega)
      omega
  · intro i j hi hj he
    by_cases h1 : i<2*d+1 <;> by_cases h2 : j<2*d+1
    · simp only [ordinaryExtra,if_pos h1,if_pos h2,wideLabel,Nat.zero_add] at he
      by_cases h3 : i%2=0 <;> by_cases h4 : j%2=0 <;> simp [h3,h4] at he <;> omega
    · have h := hs.vertices.bound (j-(2*d+1)) (by omega)
      simp only [ordinaryExtra,if_pos h1,if_neg h2,wideLabel,Nat.zero_add] at he
      split at he <;> omega
    · have h := hs.vertices.bound (i-(2*d+1)) (by omega)
      simp only [ordinaryExtra,if_neg h1,if_pos h2,wideLabel,Nat.zero_add] at he
      split at he <;> omega
    · simp only [ordinaryExtra,if_neg h1,if_neg h2] at he
      have h:=hs.vertices.inj (i-(2*d+1)) (j-(2*d+1)) (by omega) (by omega) (by omega)
      omega
  · intro x hx
    by_cases h : x≤d
    · refine ⟨2*(d-x),by omega,?_⟩
      simp [ordinaryExtra, if_pos (show 2*(d-x)<2*d+1 by omega),wideLabel,show (2*(d-x))%2=0 by omega]
      omega
    · by_cases h' : 3*d<x
      · refine ⟨2*(x-(3*d+1))+1,by omega,?_⟩
        rw [ordinaryExtra,if_pos (show 2*(x-(3*d+1))+1<2*d+1 by omega),wideLabel,if_neg (show (2*(x-(3*d+1))+1)%2≠0 by omega)]
        omega
      · obtain ⟨i,hi,hee⟩ := hs.vertices.surj (x-(d+1)) (by omega)
        refine ⟨2*d+1+i,by omega,?_⟩
        rw [ordinaryExtra,if_neg (by omega),show 2*d+1+i-(2*d+1)=i by omega,hee]
        omega

theorem ordinary_prefix_gap (d i : Nat) (hi : i<2*d) (s : Nat → Nat) :
    Gvozdjak.gap (ordinaryExtra d s i) (ordinaryExtra d s (i+1))=2*d+1+i := by
  simp only [ordinaryExtra,if_pos (show i<2*d+1 by omega),if_pos (show i+1<2*d+1 by omega),wideLabel,Nat.zero_add]
  unfold Gvozdjak.gap
  by_cases hp : i%2=0
  · simp only [if_pos hp,if_neg (show ¬(i+1)%2=0 by omega)]
    rw [Nat.max_eq_right (by omega),Nat.min_eq_left (by omega)]
    omega
  · simp only [if_neg hp,if_pos (show (i+1)%2=0 by omega)]
    rw [Nat.max_eq_left (by omega),Nat.min_eq_right (by omega)]
    omega

theorem ordinary_extra_graceful (d : Nat) (hd : 0<d) {s : Nat → Nat}
    (hs : GracefulF (2*d) s) (hfirst : s 0=d-1) :
    GracefulF (4*d+1) (ordinaryExtra d s) where
  vertices := ordinary_extra_vertices d hs
  edges := by
    have hb : RangeBij (4*d) (fun i => if i<2*d then 2*d+i else if i=2*d then 2*d-1 else Gvozdjak.gap (s (i-(2*d+1))) (s (i-(2*d+1)+1))-1) := by
      constructor
      · intro i hi
        split
        · omega
        · split
          · omega
          · have he := hs.edges.bound (i-(2*d+1)) (by omega)
            omega
      · intro i j hi hj he
        by_cases h1 : i<2*d <;> by_cases h2 : j<2*d <;> by_cases h3 : i=2*d <;> by_cases h4 : j=2*d
        all_goals try simp [h1,h2,h3,h4] at he
        all_goals try omega
        all_goals try
          have he' := hs.edges.bound (i-(2*d+1)) (by omega)
          omega
        all_goals try
          have he' := hs.edges.bound (j-(2*d+1)) (by omega)
          omega
        have he' := hs.edges.inj (i-(2*d+1)) (j-(2*d+1)) (by omega) (by omega) he
        omega
      · intro x hx
        by_cases h : 2*d≤x
        · refine ⟨x-2*d,by omega,?_⟩
          rw [if_pos (by omega)]
          omega
        · by_cases h' : x=2*d-1
          · refine ⟨2*d,by omega,?_⟩
            rw [if_neg (by omega),if_pos rfl,h']
          · obtain ⟨i,hi,he⟩ := hs.edges.surj x (by omega)
            refine ⟨2*d+1+i,by omega,?_⟩
            rw [if_neg (by omega),if_neg (by omega),show 2*d+1+i-(2*d+1)=i by omega]
            exact he
    rw [show 4*d+1-1=4*d by omega]
    apply hb.congr
    intro i hi
    by_cases h : i<2*d
    · rw [if_pos h,ordinary_prefix_gap d i h s]
      omega
    · rw [if_neg h]
      by_cases h' : i=2*d
      · subst i
        rw [if_pos rfl]
        simp only [ordinaryExtra,if_pos (show 2*d<2*d+1 by omega),if_neg (show ¬2*d+1<2*d+1 by omega),wideLabel,if_pos (show (2*d)%2=0 by omega),show 2*d-2*d=0 by omega,show 2*d+1-(2*d+1)=0 by omega,hfirst]
        unfold Gvozdjak.gap
        omega
      · rw [if_neg h']
        simp only [ordinaryExtra,if_neg (show ¬i<2*d+1 by omega),if_neg (show ¬i+1<2*d+1 by omega),show i+1-(2*d+1)=i-(2*d+1)+1 by omega]
        unfold Gvozdjak.gap
        rcases Nat.le_total (s (i-(2*d+1))) (s (i-(2*d+1)+1)) with he|he
        · rw [Nat.max_eq_right (by omega), Nat.min_eq_left (by omega), Nat.max_eq_right he, Nat.min_eq_left he]
          omega
        · rw [Nat.max_eq_left (by omega), Nat.min_eq_right (by omega), Nat.max_eq_left he, Nat.min_eq_right he]
          omega

theorem ordinary_first_fun (n d : Nat) (hd : d<n) :
    ∃ f : Nat → Nat, GracefulF n f ∧ f 0=d := by
  have direct : ∀ a, 2*a<n → ∃ f : Nat → Nat, GracefulF n f ∧ f 0=a := by
    intro a ha
    by_cases h : a=0 ∨ n≠4*a+1
    · obtain ⟨r,hr⟩ := rank_exists n a ha h
      exact ⟨_,rank_label_graceful hr,by simp [labelOfRank,hr.first]⟩
    · have hpos : 0<a := by omega
      have hn : n=4*a+1 := by omega
      obtain ⟨r,hr⟩ := rank_exists (2*a) (a-1) (by omega) (by omega)
      have hf : (labelOfRank (2*a) r) 0=a-1 := by simp [labelOfRank,hr.first]
      rw [hn]
      exact ⟨_, ordinary_extra_graceful a hpos (rank_label_graceful hr) hf, by simp [ordinaryExtra,wideLabel]⟩
  by_cases h : 2*d<n
  · exact direct d h
  · obtain ⟨f,hf,he⟩ := direct (n-1-d) (by omega)
    exact ⟨_,hf.flip,by rw [he]; omega⟩

theorem ordinary_first (n d : Nat) (hd : d<n) :
    ∃ xs : List Nat, Gvozdjak.Graceful n xs ∧ xs.head?=some d := by
  obtain ⟨f,hf,he⟩ := ordinary_first_fun n d hd
  refine ⟨word n f,hf.word_graceful,?_⟩
  simp [word,List.head?_eq_getElem?,List.getElem?_ofFn,show 0<n by omega,he]

#print axioms ordinary_first
end GvozRank

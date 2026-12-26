module

public import RankOrdinary

@[expose] public section

namespace GvozRank

def nearZero (t h : Nat) (s : Nat → Nat) (i : Nat) : Nat :=
  if i≤h then
    if i%2=h%2 then (h-i)/2 else t-(h-i)/2
  else t-(h+1)/2-s (i-(h+1))

theorem near_zero_vertices (t h : Nat) (hh : h≤t) {s : Nat → Nat}
    (hs : GracefulF (t-h) s) : RangeBij (t+1) (nearZero t h s) := by
  constructor
  · intro i hi
    unfold nearZero
    split
    · split <;> omega
    · omega
  · intro i j hi hj he
    by_cases h1 : i≤h <;> by_cases h2 : j≤h
    · simp only [nearZero,if_pos h1,if_pos h2] at he
      by_cases h3 : i%2=h%2 <;> by_cases h4 : j%2=h%2 <;> simp [h3,h4] at he <;> omega
    · have hb := hs.vertices.bound (j-(h+1)) (by omega)
      simp only [nearZero,if_pos h1,if_neg h2] at he
      split at he <;> omega
    · have hb := hs.vertices.bound (i-(h+1)) (by omega)
      simp only [nearZero,if_neg h1,if_pos h2] at he
      split at he <;> omega
    · have hb := hs.vertices.bound (i-(h+1)) (by omega)
      have hc := hs.vertices.bound (j-(h+1)) (by omega)
      simp only [nearZero,if_neg h1,if_neg h2] at he
      have he' := hs.vertices.inj (i-(h+1)) (j-(h+1)) (by omega) (by omega) (by omega)
      omega
  · intro x hx
    by_cases h1 : x≤h/2
    · refine ⟨h-2*x,by omega,?_⟩
      rw [nearZero,if_pos (by omega),if_pos (by omega)]
      omega
    · by_cases h2 : t-(h+1)/2<x
      · refine ⟨h-(2*(t-x)+1),by omega,?_⟩
        rw [nearZero,if_pos (by omega),if_neg (by omega)]
        omega
      · obtain ⟨i,hi,he⟩ := hs.vertices.surj (t-(h+1)/2-x) (by omega)
        refine ⟨h+1+i,by omega,?_⟩
        rw [nearZero,if_neg (by omega),show h+1+i-(h+1)=i by omega,he]
        omega

theorem near_zero_prefix_gap (t h i : Nat) (hh : h≤t) (hi : i<h) (s : Nat → Nat) :
    Gvozdjak.gap (nearZero t h s i) (nearZero t h s (i+1)) = t-h+1+i := by
  simp only [nearZero,if_pos (show i≤h by omega),if_pos (show i+1≤h by omega)]
  unfold Gvozdjak.gap
  by_cases hp : i%2=h%2
  · simp only [if_pos hp,if_neg (show ¬(i+1)%2=h%2 by omega)]
    rw [Nat.max_eq_right (by omega),Nat.min_eq_left (by omega)]
    omega
  · simp only [if_neg hp,if_pos (show (i+1)%2=h%2 by omega)]
    rw [Nat.max_eq_left (by omega),Nat.min_eq_right (by omega)]
    omega

theorem near_zero_graceful (t h : Nat) (hh : h<t) {s : Nat → Nat} (hs : GracefulF (t-h) s)
    (hfirst : s 0=h/2) :
    GracefulF (t+1) (nearZero t h s) where
  vertices := near_zero_vertices t h (by omega) hs
  edges := by
    have hb : RangeBij t (fun i =>
        if i<h then t-h+i else if i=h then t-h-1
        else Gvozdjak.gap (s (i-(h+1))) (s (i-(h+1)+1))-1) := by
      constructor
      · intro i hi
        split
        · omega
        · split
          · omega
          · have hb := hs.edges.bound (i-(h+1)) (by omega)
            omega
      · intro i j hi hj he
        by_cases h1 : i<h <;> by_cases h2 : j<h <;> by_cases h3 : i=h <;> by_cases h4 : j=h
        all_goals try simp [h1,h2,h3,h4] at he
        all_goals try omega
        all_goals try
          have hb := hs.edges.bound (i-(h+1)) (by omega)
          omega
        all_goals try
          have hb := hs.edges.bound (j-(h+1)) (by omega)
          omega
        have he' := hs.edges.inj (i-(h+1)) (j-(h+1)) (by omega) (by omega) he
        omega
      · intro x hx
        by_cases h1 : t-h≤x
        · refine ⟨x-(t-h),by omega,?_⟩
          rw [if_pos (by omega)]
          omega
        · by_cases h2 : x=t-h-1
          · refine ⟨h,by omega,?_⟩
            rw [if_neg (by omega),if_pos rfl,h2]
          · obtain ⟨i,hi,he⟩ := hs.edges.surj x (by omega)
            refine ⟨h+1+i,by omega,?_⟩
            rw [if_neg (by omega),if_neg (by omega),show h+1+i-(h+1)=i by omega]
            exact he
    rw [show t+1-1=t by omega]
    apply hb.congr
    intro i hi
    by_cases h1 : i<h
    · rw [if_pos h1,near_zero_prefix_gap t h i (by omega) h1 s]
      omega
    · rw [if_neg h1]
      by_cases h2 : i=h
      · subst i
        rw [if_pos rfl]
        simp only [nearZero,if_pos (show h≤h by omega),if_neg (show ¬h+1≤h by omega),if_pos rfl,show h-h=0 by omega,show h+1-(h+1)=0 by omega,hfirst]
        unfold Gvozdjak.gap
        simp only [if_true,Nat.zero_div]
        omega
      · rw [if_neg h2]
        simp only [nearZero,if_neg (show ¬i≤h by omega),if_neg (show ¬i+1≤h by omega),show i+1-(h+1)=i-(h+1)+1 by omega]
        have hb := hs.vertices.bound (i-(h+1)) (by omega)
        have hc := hs.vertices.bound (i-(h+1)+1) (by omega)
        unfold Gvozdjak.gap
        rcases Nat.le_total (s (i-(h+1))) (s (i-(h+1)+1)) with le|le
        · rw [Nat.max_eq_left (by omega),Nat.min_eq_right (by omega),Nat.max_eq_right le,Nat.min_eq_left le]
          omega
        · rw [Nat.max_eq_right (by omega),Nat.min_eq_left (by omega),Nat.max_eq_left le,Nat.min_eq_right le]
          omega

theorem RangeBij.reverseInput {n : Nat} {f : Nat → Nat} (hf : RangeBij n f) :
    RangeBij n (fun i => f (n-1-i)) where
  bound := by intro i hi; exact hf.bound _ (by omega)
  inj := by
    intro i j hi hj he
    have h:=hf.inj (n-1-i) (n-1-j) (by omega) (by omega) he
    omega
  surj := by
    intro x hx
    obtain ⟨i,hi,he⟩ := hf.surj x hx
    exact ⟨n-1-i,by omega,by rw [show n-1-(n-1-i)=i by omega,he]⟩

theorem GracefulF.reverse {n : Nat} {f : Nat → Nat} (hf : GracefulF n f) :
    GracefulF n (fun i => f (n-1-i)) where
  vertices := hf.vertices.reverseInput
  edges := by
    apply hf.edges.reverseInput.congr
    intro i hi
    rw [show n-1-i=(n-1)-1-i+1 by omega,show n-1-(i+1)=(n-1)-1-i by omega]
    unfold Gvozdjak.gap
    rw [Nat.max_comm,Nat.min_comm]

theorem path_zero_rotatable (t h : Nat) (hh : h≤t) : ∃ f, GracefulF (t+1) f ∧ f h=0 := by
  by_cases ht : t=0
  · have hzero : h=0 := by omega
    subst t
    subst h
    exact ⟨labelOfRank 1 (fun i => i/2), rank_label_graceful (rank_zero 1 (by decide)),rfl⟩
  · have near : ∀ h', h'≤t-h' → h'≤t → ∃ f, GracefulF (t+1) f ∧ f h'=0 := by
      intro h' hn hh'
      obtain ⟨s,hs,hf⟩ := ordinary_first_fun (t-h') (h'/2) (by omega)
      exact ⟨nearZero t h' s, near_zero_graceful t h' (by omega) hs hf, by simp [nearZero]⟩
    by_cases hn : h≤t-h
    · exact near h hn hh
    · obtain ⟨f,hf,hzero⟩ := near (t-h) (by omega) (by omega)
      exact ⟨fun i=>f (t+1-1-i),hf.reverse,by simpa using hzero⟩

#print axioms path_zero_rotatable
end GvozRank

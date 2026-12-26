module

public import RankLists

@[expose] public section


namespace GvozRank

theorem outer_rank_path_shifted (L N k d : Nat) (hk : 0<k) (hkn : k≤N) (ha : 2*d<k) (hx : d=0 ∨ k≠4*d+1) :
  ∃ xs : List Nat,
    xs.Perm (List.range' L ((k+1)/2) ++ List.range' (L+N-k/2) (k/2)) ∧
    (Gvozdjak.diffs xs).Perm (List.range' (N-k+1) (k-1)) ∧
    xs.head? = some (L+d) ∧
    xs.getLast? = some (L+(if k%2=0 then N-1-((k-1)/2-d) else (k-1)/2-d)) := by
  obtain ⟨xs,hv,hd,hf,hl⟩ := wide_rank_path k d L (L+N-1) ha hx (by omega) (by omega)
  refine ⟨xs,?_,?_,hf,?_⟩
  · simpa only [show L+N-1+1-k/2=L+N-k/2 by omega] using hv
  · simpa only [show L+N-1+2-L-k=N-k+1 by omega] using hd
  · rw [hl]
    congr 1
    split <;> omega

#print axioms outer_rank_path_shifted
end GvozRank

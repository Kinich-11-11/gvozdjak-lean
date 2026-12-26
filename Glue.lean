module

public import Core

@[expose] public section

set_option autoImplicit false
namespace Gvozdjak

theorem gap_comm (a b : Nat) : gap a b = gap b a := by
  unfold gap
  omega

theorem gap_translate (L a b : Nat) : gap (L+a) (L+b) = gap a b := by
  unfold gap
  omega

theorem gap_reflect (n a b : Nat) (ha : a<n) (hb : b<n) :
    gap (n-1-a) (n-1-b) = gap a b := by
  unfold gap
  omega

theorem diffs_translate (L : Nat) (xs : List Nat) :
    diffs (xs.map (fun x => L+x)) = diffs xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys =>
      simp only [List.map_cons, diffs, gap_translate, List.cons.injEq, true_and]
      exact ih

theorem diffs_reflect (n : Nat) (xs : List Nat) (h : ∀ x ∈ xs, x<n) :
    diffs (xs.map (fun x => n-1-x)) = diffs xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys =>
      have ha := h a (by simp)
      have hb := h b (by simp)
      simp only [List.map_cons, diffs, gap_reflect n a b ha hb, List.cons.injEq, true_and]
      apply ih
      intro x hx
      exact h x (by simp [hx])

/-- Exact seam identity for the difference word of two nonempty paths. -/
theorem diffs_append_seam (xs ys : List Nat) (b c : Nat)
    (hb : xs.getLast? = some b) (hc : ys.head? = some c) :
    diffs (xs ++ ys) = diffs xs ++ [gap b c] ++ diffs ys := by
  obtain ⟨ts,rfl⟩ := List.head?_eq_some_iff.mp hc
  induction xs with
  | nil => simp at hb
  | cons a xs ih =>
    cases xs with
    | nil =>
      have hab : a=b := by simpa using hb
      subst b
      rfl
    | cons x xs =>
      rw [List.getLast?_cons_cons] at hb
      have ihRec := ih hb
      simp only [List.cons_append, diffs] at ihRec ⊢
      rw [ihRec]

/-- Reversing a word reverses its difference list. -/
theorem diffs_reverse (xs : List Nat) :
    diffs xs.reverse = (diffs xs).reverse := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys =>
      have hlast : (b::ys : List Nat).reverse.getLast? = some b := by
        simp [List.getLast?_reverse]
      rw [List.reverse_cons, diffs_append_seam _ [a] b a hlast rfl]
      rw [ih]
      simp only [diffs, List.append_nil, List.reverse_cons, gap_comm b a]

theorem reflect_range (n : Nat) :
    ((List.range n).map (fun x => n-1-x)).Perm (List.range n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have r := @List.range_succ_eq_map n
    have hn : n+1-1=n := by omega
    have hmap : ((List.range n).map (fun x => (n+1)-1-x.succ)) =
          ((List.range n).map (fun x => n-1-x)) := by
      apply List.map_congr_left
      intro x hx
      have hx' := List.mem_range.mp hx
      omega
    have eq : (List.range (n+1)).map (fun x => n+1-1-x) =
        n :: (List.range n).map (fun x => n-1-x) := by
      rw [r]
      simp only [List.map_cons, List.map_map, hn, Nat.sub_zero]
      exact congrArg (List.cons n) (by simpa only [hn, Function.comp_def] using hmap)
    rw [eq]
    exact (ih.cons n).trans ((List.perm_append_singleton n (List.range n)).symm.trans (by rw [List.range_succ]))

theorem endpoints_reverse (n a b : Nat) :
    HasEndpoints n a b → HasEndpoints n b a := by
  rintro ⟨xs, ⟨hp,hd⟩,ha,hb⟩
  refine ⟨xs.reverse, ⟨(List.reverse_perm xs).trans hp, ?_⟩, ?_, ?_⟩
  · rw [diffs_reverse]
    exact (List.reverse_perm (diffs xs)).trans hd
  · simpa [List.head?_reverse] using hb
  · simpa [List.getLast?_reverse] using ha

theorem endpoints_reflect (n a b : Nat) :
    HasEndpoints n a b → HasEndpoints n (n-1-a) (n-1-b) := by
  rintro ⟨xs, ⟨hp,hd⟩,ha,hb⟩
  have hbounds : ∀ x ∈ xs, x<n := by
    intro x hx
    exact List.mem_range.mp (hp.mem_iff.mp hx)
  refine ⟨xs.map (fun x => n-1-x), ⟨(hp.map _).trans (reflect_range n), ?_⟩, ?_, ?_⟩
  · rw [diffs_reflect n xs hbounds]; exact hd
  · simp [List.head?_map,ha]
  · simp [List.getLast?_map,hb]

/-- Translated graceful paths, with their precise label interval and endpoints. -/
theorem translated_path (n a b L : Nat) (h : HasEndpoints n a b) :
    ∃ xs : List Nat, xs.Perm (List.range' L n) ∧
      (diffs xs).Perm (List.range' 1 (n-1)) ∧
      xs.head? = some (L+a) ∧ xs.getLast? = some (L+b) := by
  obtain ⟨xs, ⟨hp,hd⟩,ha,hb⟩ := h
  refine ⟨xs.map (fun x => L+x), ?_, ?_, ?_, ?_⟩
  · rw [List.range'_eq_map_range]; exact hp.map _
  · rw [diffs_translate]; exact hd
  · simp [List.head?_map,ha]
  · simp [List.getLast?_map,hb]

/-- General two-segment gluing theorem: label and edge-difference multisets
    and the single seam suffice to give a graceful concatenation. -/
theorem glue_two (n : Nat) (xs ys labsx labsy edgesx edgesy : List Nat)
    (a b c d : Nat)
    (hx : xs.Perm labsx) (hy : ys.Perm labsy)
    (dx : (diffs xs).Perm edgesx) (dy : (diffs ys).Perm edgesy)
    (ha : xs.head? = some a) (hb : xs.getLast? = some b)
    (hc : ys.head? = some c) (hd : ys.getLast? = some d)
    (hl : (labsx ++ labsy).Perm (List.range n))
    (he : (edgesx ++ [gap b c] ++ edgesy).Perm (List.range' 1 (n-1))) :
    HasEndpoints n a d := by
  refine ⟨xs++ys, ⟨(hx.append hy).trans hl, ?_⟩, ?_, ?_⟩
  · rw [diffs_append_seam xs ys b c hb hc]
    exact ((dx.append (List.Perm.refl [gap b c])).append dy).trans he
  · simp [List.head?_append,ha]
  · simp [List.getLast?_append,hd]

#print axioms diffs_append_seam
#print axioms endpoints_reverse
#print axioms endpoints_reflect
#print axioms translated_path
#print axioms glue_two
end Gvozdjak

namespace Gvozdjak

/-- Exact range concatenation, specialized to consecutive integers. -/
theorem ranges_join (s m n : Nat) :
    List.range' s m ++ List.range' (s+m) n = List.range' s (m+n) := by
  simpa using (@List.range'_append s m n 1)

/-- Complementing and reversing preserve the admissible endpoint criterion. -/
theorem admissible_reverse (n a b : Nat) (h : Admissible n a b) :
    Admissible n b a := by
  rcases h with h|h
  · exact Or.inl ⟨h.1,h.2.2,h.2.1⟩
  · right
    rcases h with ⟨hn,ha,hb,hpar,hpos,hgap,hlo,hhi⟩
    exact ⟨hn,hb,ha,by omega,by rw [gap_comm]; exact hpos,
      by rw [gap_comm]; exact hgap,by omega,by omega⟩

theorem admissible_reflect (n a b : Nat) (h : Admissible n a b) :
    Admissible n (n-1-a) (n-1-b) := by
  rcases h with h|h
  · left
    rcases h with ⟨hn,ha,hb⟩
    exact ⟨hn,by omega,by omega⟩
  · right
    rcases h with ⟨hn,ha,hb,hpar,hpos,hgap,hlo,hhi⟩
    rw [gap_reflect n a b ha hb]
    exact ⟨hn,by omega,by omega,by omega,hpos,hgap,by omega,by omega⟩

/-- Reduction to pairs with a<b and a+b<n, for nonsingleton orders. -/
theorem normalize_endpoint_problem (n : Nat) (hn : 2≤n)
    (hsolve : ∀ a b, a<b → a+b<n → Admissible n a b → HasEndpoints n a b) :
    ∀ a b, Admissible n a b → HasEndpoints n a b := by
  intro a b h
  have hbnd : a<n ∧ b<n ∧ a≠b := by
    rcases h with h|h
    · omega
    · rcases h with ⟨hn,ha,hb,hpar,hpos,hgap,hlo,hhi⟩
      unfold gap at hpos
      exact ⟨ha,hb,by omega⟩
  have hordered : ∀ x y, x<y → Admissible n x y → HasEndpoints n x y := by
    intro x y hxy h
    have hxyb : x<n ∧ y<n := by
      rcases h with h|h
      · omega
      · exact ⟨h.2.1,h.2.2.1⟩
    by_cases hs : x+y<n
    · exact hsolve x y hxy hs h
    · have hr := admissible_reverse n (n-1-x) (n-1-y) (admissible_reflect n x y h)
      have p := hsolve (n-1-y) (n-1-x) (by omega) (by omega) hr
      have pp := endpoints_reflect n (n-1-x) (n-1-y)
        (endpoints_reverse n (n-1-y) (n-1-x) p)
      simpa only [show n-1-(n-1-x)=x by omega,
        show n-1-(n-1-y)=y by omega] using pp
  by_cases hab : a<b
  · exact hordered a b hab h
  · exact endpoints_reverse n b a (hordered b a (by omega) (admissible_reverse n a b h))

/-- The label-set identity needed to place an extreme-label prefix before
    the contiguous central interval. -/
theorem extreme_labels (l c h : Nat) :
    (List.range' 0 l ++ List.range' (l+c) h ++ List.range' l c).Perm
      (List.range (l+c+h)) := by
  rw [List.range_eq_range']
  have p : (List.range' (l+c) h ++ List.range' l c).Perm
      (List.range' l c ++ List.range' (l+c) h) := List.perm_append_comm
  have pp := p.append_left (List.range' 0 l)
  have h1 := ranges_join l c h
  have h2 := ranges_join 0 l (c+h)
  rw [Nat.zero_add] at h2
  rw [h1,h2] at pp
  simpa only [List.append_assoc, Nat.add_assoc] using pp

/-- The difference-set identity of a prefix whose residual interval has c labels. -/
theorem prefix_diffs (k c : Nat) (hk : 0<k) (hc : 0<c) :
    (List.range' (c+1) (k-1) ++ [c] ++ List.range' 1 (c-1)).Perm
      (List.range' 1 (k+c-1)) := by
  have p : (List.range' (c+1) (k-1) ++ [c] ++ List.range' 1 (c-1)).Perm
      (List.range' 1 (c-1) ++ [c] ++ List.range' (c+1) (k-1)) := by
    apply List.Perm.trans (List.perm_append_comm)
    rw [List.append_assoc]
    exact (List.perm_append_comm (l₁:=List.range' (c+1) (k-1)) (l₂:=[c])).append_left _
  have q : List.range' 1 (c-1) ++ [c] = List.range' 1 c := by
    rw [show c=(c-1)+1 by omega, List.range'_1_concat]
    congr 2 <;> omega
  rw [q] at p
  rw [show c+1=1+c by omega, ranges_join] at p
  simpa only [show c+(k-1)=k+c-1 by omega,Nat.add_comm 1 c] using p

end Gvozdjak

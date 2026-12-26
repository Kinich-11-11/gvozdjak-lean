module

public import Core

@[expose] public section

set_option autoImplicit false
namespace Gvozdjak
def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

theorem total_append (xs ys : List Nat) :
    total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, Nat.add_assoc]

theorem total_perm {xs ys : List Nat} (h : xs.Perm ys) : total xs = total ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [total, ih]
  | swap x y l => simp [total]; omega
  | trans _ _ i j => exact i.trans j

def center (n x : Nat) : Nat := gap (2*x) (n-1)

theorem gap_triangle (n x y : Nat) :
    2 * gap x y ≤ center n x + center n y := by
  unfold center gap
  omega

theorem center_sum_triangle (n x y : Nat) :
    2 * gap (x+y) (n-1) ≤ center n x + center n y := by
  unfold center gap
  omega

theorem gap_parity (x y : Nat) : gap x y % 2 = (x+y)%2 := by
  unfold gap
  omega

theorem chain_bound (n a b : Nat) (xs : List Nat)
    (ha : xs.head? = some a) (hb : xs.getLast? = some b) :
    2 * total (diffs xs) + center n a + center n b ≤
        2 * total (xs.map (center n)) := by
  induction xs generalizing a with
  | nil => simp at ha
  | cons x xs ih =>
    have ax : x = a := by simpa using ha
    subst a
    cases xs with
    | nil =>
      have bx : x = b := by simpa using hb
      subst b
      simp [diffs, total] <;> omega
    | cons y ys =>
      have hb' : (y :: ys).getLast? = some b := by simpa [List.getLast?_cons_cons] using hb
      have ihRec := ih y rfl hb'
      have tri := gap_triangle n x y
      simp only [List.map_cons, total, diffs] at ihRec ⊢
      omega

theorem chain_parity (a b : Nat) (xs : List Nat)
    (ha : xs.head? = some a) (hb : xs.getLast? = some b) :
    total (diffs xs) % 2 = (a+b)%2 := by
  induction xs generalizing a with
  | nil => simp at ha
  | cons x xs ih =>
    have ax : x = a := by simpa using ha
    subst a
    cases xs with
    | nil =>
      have bx : x = b := by simpa using hb
      subst b
      simp [diffs, total] <;> omega
    | cons y ys =>
      have hb' : (y :: ys).getLast? = some b := by simpa [List.getLast?_cons_cons] using hb
      have ihRec := ih y rfl hb'
      have gp := gap_parity x y
      simp only [diffs, total]
      omega

/-- Sum of the differences of any graceful word. -/
def differenceTotal (n : Nat) : Nat := total (List.range' 1 (n-1))

/-- Sum of doubled distances from the midpoint. -/
def centerTotal (n : Nat) : Nat := total ((List.range n).map (center n))

theorem center_shift (n x : Nat) (hn : 1 ≤ n) :
    center (n+2) (x+1) = center n x := by
  unfold center gap
  omega

theorem center_first (n : Nat) : center (n+2) 0 = n+1 := by
  unfold center gap
  omega

theorem center_last (n : Nat) : center (n+2) (n+1) = n+1 := by
  unfold center gap
  omega

theorem centerTotal_step (n : Nat) (hn : 1 ≤ n) :
    centerTotal (n+2) = centerTotal n + 2*(n+1) := by
  unfold centerTotal
  have heq : List.range (n+2) = 0 :: (List.range n).map Nat.succ ++ [n+1] := by
    rw [show n+2 = (n+1).succ by omega, List.range_succ, List.range_succ_eq_map]
  rw [heq]
  simp only [List.map_cons, List.map_append, List.map_map, List.map_cons, List.map_nil, total, total_append]
  have hc : (List.range n).map (center (n+2) ∘ Nat.succ) = (List.range n).map (center n) := by
    apply List.map_congr_left
    intro x _
    exact center_shift n x hn
  rw [hc, center_first, center_last]
  omega

theorem differenceTotal_step (n : Nat) (hn : 1 ≤ n) :
    differenceTotal (n+2) = differenceTotal n + 2*n+1 := by
  unfold differenceTotal
  have h1 : n+2-1 = (n-1)+1+1 := by omega
  rw [h1, List.range'_1_concat, List.range'_1_concat]
  simp only [total_append, total]
  omega

theorem totals (n : Nat) : centerTotal n = differenceTotal n + n/2 ∧
    differenceTotal n % 2 = (n/2)%2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst n; decide
    by_cases h1 : n = 1
    · subst n; decide
    by_cases h2 : n = 2
    · subst n; decide
    have hn : 1 ≤ n-2 := by omega
    have e := ih (n-2) (by omega)
    have c := centerTotal_step (n-2) hn
    have d := differenceTotal_step (n-2) hn
    have heq : n-2+2 = n := by omega
    rw [heq] at c d
    have e1 := e.1
    have e2 := e.2
    have q : n/2 = (n-2)/2+1 := by omega
    constructor <;> omega

theorem last_distinct {a b : Nat} {xs : List Nat}
    (hn : 2 ≤ xs.length) (hd : xs.Nodup)
    (ha : xs.head? = some a) (hb : xs.getLast? = some b) : a ≠ b := by
  obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.mp ha
  have hnot := (List.nodup_cons.mp hd).1
  cases ys with
  | nil => simp at hn
  | cons y ys =>
    rw [List.getLast?_cons_cons] at hb
    have hm := List.mem_of_getLast? hb
    intro he
    rw [he] at hnot
    exact hnot hm

/-- Full necessity, for the exact shared endpoint specification. -/
theorem endpoint_necessity (n a b : Nat) (h : HasEndpoints n a b) :
    Admissible n a b := by
  obtain ⟨xs, ⟨hp, hdiff⟩, ha, hb⟩ := h
  have hlen : xs.length = n := by simpa using hp.length_eq
  have ham : a ∈ xs := by
    obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.mp ha
    exact List.mem_cons_self
  have hbm : b ∈ xs := List.mem_of_getLast? hb
  have ha_lt : a < n := List.mem_range.mp (hp.mem_iff.mp ham)
  have hb_lt : b < n := List.mem_range.mp (hp.mem_iff.mp hbm)
  by_cases hn : n = 1
  · exact Or.inl ⟨hn, by omega, by omega⟩
  have hn2 : 2 ≤ n := by omega
  have hnodup : xs.Nodup := hp.nodup_iff.mpr List.nodup_range
  have hne : a ≠ b := last_distinct (by omega) hnodup ha hb
  have hD : total (diffs xs) = differenceTotal n := total_perm hdiff
  have hS : total (xs.map (center n)) = centerTotal n := total_perm (hp.map (center n))
  have ht := totals n
  have hsum := ht.1
  have hpar := ht.2
  have hbnd := chain_bound n a b xs ha hb
  have hparity := chain_parity a b xs ha hb
  rw [hD, hS, hsum] at hbnd
  rw [hD, hpar] at hparity
  have hgap := gap_triangle n a b
  have hcenter := center_sum_triangle n a b
  have hupper : gap (a+b) (n-1) ≤ n/2 := by omega
  have hgap_le : gap a b ≤ n/2 := by omega
  have hgap_pos : 1 ≤ gap a b := by unfold gap; omega
  have hsum_lo : n/2 ≤ a+b := by unfold gap at hupper; omega
  have hsum_hi : a+b ≤ 2*(n-1)-n/2 := by unfold gap at hupper; omega
  exact Or.inr ⟨hn2, ha_lt, hb_lt, hparity.symm, hgap_pos, hgap_le, hsum_lo, hsum_hi⟩

#print axioms endpoint_necessity
end Gvozdjak
